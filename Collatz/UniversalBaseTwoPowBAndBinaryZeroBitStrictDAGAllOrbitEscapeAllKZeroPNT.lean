module

public import Collatz.Basic
public import Collatz.Core
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Phase 25 Pillar 2 Wave 13: Universal Base-`2^b` Digit-Weight Ladder (`s₄, s₈, s₁₆, s₃₂, s₆₄`) & Binary Zero-Bit (`z₂`, Infinite Popcount!) Forward Strict-DAG Global All-Orbit Escape Theorems (ALL `K ≥ 1`, ARBITRARY `v_j ≥ 1`, ZERO `2^{71}`, ZERO Baker, ZERO Sieves, ZERO PNT)

Pure-theory global ALL-`K` (`∀ K ≥ 1`, ARBITRARY `v_j ≥ 1`, ZERO `v` cap!) cycle & all-orbit escape
obstructions for `3x + 1` depending ONLY on committed `Collatz.Basic` and `Collatz.Core` (ZERO valley
sieves, ZERO `2^{71}` cutoff, ZERO Baker/Rhin/PNT, ZERO option overrides), via TWO unified
Carry-Isolation Strict-DAG Rank-Certificate Engines:

1. **§1. `[JN2B]` Universal Base-`2^b` (`∀ b ≥ 2`, `B = 2^b`) Carry-Isolation Engine & FIVE Simultaneous Global Escape Theorems (`s₂(x)` UP TO `12` — `2×` Wave 12!)**:
   - Universal Base-`B` (`B = 2^b ≥ 4`) carry-isolation theorems `b2b_shifted_mul3_carry_isolation` &
     `b2b_syr_carry_isolation` proved ONCE for ALL `b ≥ 2` (`C = 4`, pure `ℕ` lower gap bound
     `lo_gap = min 4 (4 + t + bot - (top + uShift))`!).
   - **Base-`4` (`s₄ ≤ 4`)**: `648` BST nodes, `max 21` steps ⇒ `≤ 22` odd steps escape & `max_j s₄ ≥ 5`!
   - **Base-`8` (`s₈ ≤ 3`)**: `784` BST nodes, `max 22` steps ⇒ `≤ 23` odd steps escape & `max_j s₈ ≥ 4`!
   - **Base-`16` (`s₁₆ ≤ 2`)**: `183` BST nodes, `max 18` steps ⇒ `≤ 19` odd steps escape & `max_j s₁₆ ≥ 3`!
   - **Base-`32` (`s₃₂ ≤ 2`)**: `762` BST nodes, `max 32` steps ⇒ `≤ 33` odd steps escape & `max_j s₃₂ ≥ 3`!
   - **Base-`64` (`s₆₄ ≤ 2`)**: `2,977` BST nodes, `max 60` steps ⇒ `≤ 61` odd steps escape & `max_j s₆₄ ≥ 3`
     (eliminating ALL `3x + 1` orbits/cycles in `{s₆₄ ≤ 2}`, allowing binary popcount `s₂(x)` up to **`12`**!).

2. **§2. `[JM2A]` Binary Zero-Bit `z₂(x)` Forward Strict-DAG (INFINITE POPCOUNT `s₂(x) → ∞`, Near-Mersenne Integers!)**:
   - Exact bitwise-complement duality `w13ZeroBits n = w13Popcount (2 ^ (w13TopBit n + 1) - 1 - n)`
     turning `3x + 1` on near-Mersenne integers into exact chunk-factored carry-isolated `3 * V`
     (`g₀ ≥ 2`) and `syracuseStep V - 1` (`g₀ = 1`) with exact `top_flip` equivalence!
   - **`z₂(x) ≤ 4` (`C = 5`, `456` BST nodes, `max 14` steps)**: `≤ 15` odd steps escape & `max_j z₂ ≥ 5`!
   - **`z₂(x) ≤ 5` (`C = 6`, `4,539` BST nodes, `max 18` steps)**: `≤ 19` odd steps escape & `max_j z₂ ≥ 6`!

3. **§3. Mandatory Double Brutal Falsification (`3x - 1` `{5, 7}` & `{17..91}` + `ℤ_{(2)}`) & Master Capstone**:
   - BOTH `3x - 1` integral cycles `{5, 7}` AND `{17, 25, 37, 55, 41, 61, 91}` simultaneously violate
     ALL SEVEN Wave 13 global escape bounds (`s₄ ≤ 4, s₈ ≤ 3, s₁₆ ≤ 2, s₃₂ ≤ 2, s₆₄ ≤ 2, z₂ ≤ 4, z₂ ≤ 5`),
     while primitive positive `ℤ_{(2)}` cycles `[1, 1, 2, 2, 2]` (`D = 13`) and `[1, 1, 2, 3]` (`D = 47`)
     separate `ℕ`-integrality!
-/

@[expose] public section

namespace UniversalBaseTwoPowBAndZeroBitStrictDAG

/-! ## §0. Compact Rank-Certificate Tree, Binary Popcount / Zero-Bits, & General Base-`B` Primitives -/

section DigitPrimitives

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

-- === Binary Popcount, TopBit, & Zero-Bit Duality ===

def w13PopcountAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n = 0 then 0 else n % 2 + w13PopcountAux fuel (n / 2)

/-- Binary popcount `s₂(n)` (number of `1`-bits in base `2`), early-exit for instant `decide`. -/
def w13Popcount (n : ℕ) : ℕ := w13PopcountAux n n

def w13TopBitAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n ≤ 1 then 0 else 1 + w13TopBitAux fuel (n / 2)

/-- Highest `1`-bit position `⌊log₂ n⌋` (`0 ↦ 0, 1 ↦ 0, 2 ↦ 1, 3 ↦ 1, 4 ↦ 2, ...`). -/
def w13TopBit (n : ℕ) : ℕ := w13TopBitAux n n

/-- Exact binary zero-bit count `z₂(n)` (number of `0`-bits strictly below the MSB, `0` for `n = 0`). -/
def w13ZeroBits (n : ℕ) : ℕ :=
  if n = 0 then 0 else w13TopBit n + 1 - w13Popcount n

private theorem w13PopcountAux_zero (f : ℕ) : w13PopcountAux f 0 = 0 := by
  cases f <;> simp [w13PopcountAux]

private theorem w13PopcountAux_eq {f₁ f₂ n : ℕ} (h₁ : n ≤ f₁) (h₂ : n ≤ f₂) :
    w13PopcountAux f₁ n = w13PopcountAux f₂ n := by
  induction f₁ generalizing f₂ n with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0; exact (w13PopcountAux_zero f₂).symm
  | succ f₁ ih =>
    cases f₂ with
    | zero =>
      have hn0 : n = 0 := by omega
      subst hn0; exact w13PopcountAux_zero (f₁ + 1)
    | succ f₂ =>
      simp only [w13PopcountAux]; split_ifs with h0
      · rfl
      · congr 1; exact ih (by omega) (by omega)

theorem w13Popcount_zero : w13Popcount 0 = 0 := rfl
theorem w13Popcount_one : w13Popcount 1 = 1 := rfl

theorem w13Popcount_rec (n : ℕ) : w13Popcount n = n % 2 + w13Popcount (n / 2) := by
  cases n with
  | zero => rfl
  | succ m =>
    unfold w13Popcount; rw [w13PopcountAux]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    congr 1; exact w13PopcountAux_eq (by omega) le_rfl

theorem w13Popcount_two_mul (n : ℕ) : w13Popcount (2 * n) = w13Popcount n := by
  rw [w13Popcount_rec, Nat.mul_mod_right, Nat.mul_div_right n (by decide), Nat.zero_add]

theorem w13Popcount_mul_two_pow (k n : ℕ) : w13Popcount (2 ^ k * n) = w13Popcount n := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, w13Popcount_two_mul, ih]

theorem w13Popcount_add_mul_two_pow (k a b : ℕ) (ha : a < 2 ^ k) :
    w13Popcount (a + 2 ^ k * b) = w13Popcount a + w13Popcount b := by
  induction k generalizing a with
  | zero =>
    have ha0 : a = 0 := by simpa using ha
    subst ha0; simp [w13Popcount_zero]
  | succ k ih =>
    rw [w13Popcount_rec (a + 2 ^ (k + 1) * b), w13Popcount_rec a]
    have hmod : (a + 2 ^ (k + 1) * b) % 2 = a % 2 := by rw [pow_succ', mul_assoc]; omega
    have hdiv : (a + 2 ^ (k + 1) * b) / 2 = a / 2 + 2 ^ k * b := by rw [pow_succ', mul_assoc]; omega
    have ha' : a / 2 < 2 ^ k := by rw [pow_succ'] at ha; omega
    rw [hmod, hdiv, ih (a / 2) ha']; omega

theorem w13Popcount_pos {n : ℕ} (hn : 0 < n) : 1 ≤ w13Popcount n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [w13Popcount_rec]
    by_cases h1 : n % 2 = 1
    · omega
    · have := ih (n / 2) (by omega) (by omega); omega

theorem w13Popcount_eq_one_iff_pow2 {n : ℕ} (hn : 0 < n) :
    w13Popcount n = 1 ↔ ∃ k, n = 2 ^ k := by
  constructor
  · induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hp
      rw [w13Popcount_rec] at hp
      by_cases hodd : n % 2 = 1
      · have hdiv0 : n / 2 = 0 := by
          by_contra hne
          have := w13Popcount_pos (show 0 < n / 2 by omega); omega
        exact ⟨0, by omega⟩
      · have hdiv_pos : 0 < n / 2 := by omega
        obtain ⟨k, hk⟩ := ih (n / 2) (by omega) hdiv_pos (by omega)
        exact ⟨k + 1, by rw [pow_succ', ← hk]; omega⟩
  · rintro ⟨k, rfl⟩
    have := w13Popcount_mul_two_pow k 1
    simpa [w13Popcount_one] using this

theorem w13Popcount_three_mul_ge_two {A : ℕ} (hA : 0 < A) : 2 ≤ w13Popcount (3 * A) := by
  have hpos : 1 ≤ w13Popcount (3 * A) := w13Popcount_pos (by omega)
  by_contra hlt
  have h1 : w13Popcount (3 * A) = 1 := by omega
  obtain ⟨k, hk⟩ := (w13Popcount_eq_one_iff_pow2 (by omega)).mp h1
  have h2m3 : ∀ t, 2 ^ t % 3 ≠ 0 := by
    intro t; induction t with
    | zero => decide
    | succ t ih => rw [pow_succ, Nat.mul_mod]; omega
  have hmod := congrArg (· % 3) hk
  have h30 : (3 * A) % 3 = 0 := by omega
  exact h2m3 k (by omega)

/-- **Exact Bitwise-Complement Popcount Duality**: for ANY `k` and `n < 2 ^ k`,
`w13Popcount n + w13Popcount (2 ^ k - 1 - n) = k`! -/
theorem w13Popcount_add_complement (k : ℕ) : ∀ n, n < 2 ^ k →
    w13Popcount n + w13Popcount (2 ^ k - 1 - n) = k := by
  induction k with
  | zero =>
    intro n hn
    have hn0 : n = 0 := by simpa using hn
    subst hn0; rfl
  | succ k ih =>
    intro n hn
    have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hn' : n / 2 < 2 ^ k := by rw [pow_succ'] at hn; omega
    have hmod : (2 ^ (k + 1) - 1 - n) % 2 = 1 - n % 2 := by rw [pow_succ']; omega
    have hdiv : (2 ^ (k + 1) - 1 - n) / 2 = 2 ^ k - 1 - n / 2 := by rw [pow_succ']; omega
    rw [w13Popcount_rec n, w13Popcount_rec (2 ^ (k + 1) - 1 - n), hmod, hdiv]
    have hrec := ih (n / 2) hn'
    omega

private theorem w13TopBitAux_le_one (f n : ℕ) (hn : n ≤ 1) : w13TopBitAux f n = 0 := by
  cases f <;> simp [w13TopBitAux, hn]

private theorem w13TopBitAux_eq {f₁ f₂ n : ℕ} (h₁ : n ≤ f₁) (h₂ : n ≤ f₂) :
    w13TopBitAux f₁ n = w13TopBitAux f₂ n := by
  induction f₁ generalizing f₂ n with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0; exact (w13TopBitAux_le_one f₂ 0 (by decide)).symm
  | succ f₁ ih =>
    cases f₂ with
    | zero =>
      have hn0 : n = 0 := by omega
      subst hn0; exact w13TopBitAux_le_one (f₁ + 1) 0 (by decide)
    | succ f₂ =>
      simp only [w13TopBitAux]; split_ifs with h1
      · rfl
      · congr 1; exact ih (by omega) (by omega)

theorem w13TopBit_le_one {n : ℕ} (hn : n ≤ 1) : w13TopBit n = 0 :=
  w13TopBitAux_le_one n n hn

theorem w13TopBit_rec {n : ℕ} (hn : 2 ≤ n) : w13TopBit n = 1 + w13TopBit (n / 2) := by
  cases n with
  | zero => omega
  | succ m =>
    unfold w13TopBit; rw [w13TopBitAux]
    have hnot : ¬ (m + 1 ≤ 1) := by omega
    simp only [hnot, ↓reduceIte]
    congr 1; exact w13TopBitAux_eq (by omega) le_rfl

theorem w13TopBit_bounds {n : ℕ} (hn : 0 < n) :
    2 ^ w13TopBit n ≤ n ∧ n < 2 ^ (w13TopBit n + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h1 : n ≤ 1
    · rw [w13TopBit_le_one h1]; omega
    · rw [w13TopBit_rec (by omega)]
      obtain ⟨hlo, hhi⟩ := ih (n / 2) (by omega) (by omega)
      rw [show 1 + w13TopBit (n / 2) = w13TopBit (n / 2) + 1 by omega, pow_succ', pow_succ']
      omega

theorem w13TopBit_eq_of_bounds {n t : ℕ} (hlo : 2 ^ t ≤ n) (hhi : n < 2 ^ (t + 1)) :
    w13TopBit n = t := by
  have hn : 0 < n := lt_of_lt_of_le (Nat.two_pow_pos t) hlo
  obtain ⟨h1, h2⟩ := w13TopBit_bounds hn
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : 2 ^ (w13TopBit n + 1) ≤ 2 ^ t := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    omega
  · have : 2 ^ (t + 1) ≤ 2 ^ w13TopBit n := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    omega

theorem w13TopBit_mul_two_pow {k n : ℕ} (hn : 0 < n) :
    w13TopBit (2 ^ k * n) = k + w13TopBit n := by
  obtain ⟨hlo, hhi⟩ := w13TopBit_bounds hn
  apply w13TopBit_eq_of_bounds
  · rw [pow_add]; exact Nat.mul_le_mul_left (2 ^ k) hlo
  · rw [show k + w13TopBit n + 1 = k + (w13TopBit n + 1) by omega, pow_add]
    exact Nat.mul_lt_mul_of_pos_left hhi (Nat.two_pow_pos k)

theorem w13TopBit_add_mul_two_pow {k a b : ℕ} (ha : a < 2 ^ k) (hb : 0 < b) :
    w13TopBit (a + 2 ^ k * b) = k + w13TopBit b := by
  obtain ⟨hlo, hhi⟩ := w13TopBit_bounds hb
  apply w13TopBit_eq_of_bounds
  · rw [pow_add]; have := Nat.mul_le_mul_left (2 ^ k) hlo; omega
  · rw [show k + w13TopBit b + 1 = k + (w13TopBit b + 1) by omega, pow_add]
    have h1 : b + 1 ≤ 2 ^ (w13TopBit b + 1) := by omega
    have h2 := Nat.mul_le_mul_left (2 ^ k) h1
    rw [mul_add, mul_one] at h2; omega

/-- **Exact Zero-Bit Complement Identity**: for EVERY `n > 0`,
`w13ZeroBits n = w13Popcount (2 ^ (w13TopBit n + 1) - 1 - n)`! -/
theorem w13ZeroBits_eq_popcount_complement {n : ℕ} (hn : 0 < n) :
    w13ZeroBits n = w13Popcount (2 ^ (w13TopBit n + 1) - 1 - n) := by
  have hne : n ≠ 0 := by omega
  unfold w13ZeroBits; simp only [hne, ↓reduceIte]
  have hcomp := w13Popcount_add_complement (w13TopBit n + 1) n (w13TopBit_bounds hn).2
  omega

-- === General Base-`B` (`B ≥ 2`) Digit-Weight, Top-Digit, Valuation, & Stripping Primitives ===

def baseDigitWeightAux (B : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n =>
    if n = 0 then 0
    else (if n % B = 0 then 0 else 1) + baseDigitWeightAux B fuel (n / B)

/-- Number of nonzero digits `s_B(n)` in base `B` (`B ≥ 2`), early-exit for instant `decide`. -/
def baseDigitWeight (B n : ℕ) : ℕ := baseDigitWeightAux B n n

def baseTopDigitAux (B : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n < B then 0 else 1 + baseTopDigitAux B fuel (n / B)

/-- Highest nonzero base-`B` digit position `⌊log_B n⌋` (`0` for `n < B`). -/
def baseTopDigit (B n : ℕ) : ℕ := baseTopDigitAux B n n

def baseValAux (B : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n = 0 ∨ n % B ≠ 0 then 0 else 1 + baseValAux B fuel (n / B)

/-- Trailing zero base-`B` digit count `v_B(n)`. -/
def baseVal (B n : ℕ) : ℕ := baseValAux B n n

def stripBaseAux (B : ℕ) : ℕ → ℕ → ℕ
  | 0, n => n
  | fuel + 1, n => if n = 0 ∨ n % B ≠ 0 then n else stripBaseAux B fuel (n / B)

/-- `B`-stripped part of `n` (`n = B ^ baseVal B n * stripBase B n`). -/
def stripBase (B n : ℕ) : ℕ := stripBaseAux B n n

private theorem baseDigitWeightAux_zero (B f : ℕ) : baseDigitWeightAux B f 0 = 0 := by
  cases f <;> simp [baseDigitWeightAux]

private theorem baseDigitWeightAux_eq {B f₁ f₂ n : ℕ} (hB : 2 ≤ B) (h₁ : n ≤ f₁) (h₂ : n ≤ f₂) :
    baseDigitWeightAux B f₁ n = baseDigitWeightAux B f₂ n := by
  induction f₁ generalizing f₂ n with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0; exact (baseDigitWeightAux_zero B f₂).symm
  | succ f₁ ih =>
    cases f₂ with
    | zero =>
      have hn0 : n = 0 := by omega
      subst hn0; exact baseDigitWeightAux_zero B (f₁ + 1)
    | succ f₂ =>
      simp only [baseDigitWeightAux]
      by_cases h0 : n = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        congr 1
        have hlt : n / B < n := Nat.div_lt_self (by omega) (by omega)
        exact ih (by omega) (by omega)

theorem baseDigitWeight_zero (B : ℕ) : baseDigitWeight B 0 = 0 := rfl

theorem baseDigitWeight_rec {B : ℕ} (hB : 2 ≤ B) (n : ℕ) :
    baseDigitWeight B n = (if n % B = 0 then 0 else 1) + baseDigitWeight B (n / B) := by
  cases n with
  | zero => simp [baseDigitWeight_zero]
  | succ m =>
    unfold baseDigitWeight; rw [baseDigitWeightAux]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    congr 1
    have hlt : (m + 1) / B < m + 1 := Nat.div_lt_self (by omega) (by omega)
    exact baseDigitWeightAux_eq hB (by omega) le_rfl

theorem baseDigitWeight_mul_base {B : ℕ} (hB : 2 ≤ B) (n : ℕ) :
    baseDigitWeight B (B * n) = baseDigitWeight B n := by
  rw [baseDigitWeight_rec hB, Nat.mul_mod_right, Nat.mul_div_right n (by omega)]
  simp

theorem baseDigitWeight_mul_pow {B : ℕ} (hB : 2 ≤ B) (k n : ℕ) :
    baseDigitWeight B (B ^ k * n) = baseDigitWeight B n := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, baseDigitWeight_mul_base hB, ih]

theorem baseDigitWeight_add_mul_pow {B : ℕ} (hB : 2 ≤ B) (k a y : ℕ) (ha : a < B ^ k) :
    baseDigitWeight B (a + B ^ k * y) = baseDigitWeight B a + baseDigitWeight B y := by
  induction k generalizing a with
  | zero =>
    have ha0 : a = 0 := by simpa using ha
    subst ha0; simp [baseDigitWeight_zero]
  | succ k ih =>
    rw [baseDigitWeight_rec hB (a + B ^ (k + 1) * y), baseDigitWeight_rec hB a]
    have hBpos : 0 < B := by omega
    have hmod : (a + B ^ (k + 1) * y) % B = a % B := by
      rw [pow_succ', mul_assoc, Nat.add_mul_mod_self_left]
    have hdiv : (a + B ^ (k + 1) * y) / B = a / B + B ^ k * y := by
      rw [pow_succ', mul_assoc, Nat.add_mul_div_left _ _ hBpos]
    have ha' : a / B < B ^ k := by
      rw [pow_succ'] at ha; exact Nat.div_lt_of_lt_mul ha
    rw [hmod, hdiv, ih (a / B) ha']; omega

theorem baseDigitWeight_pos {B n : ℕ} (hB : 2 ≤ B) (hn : 0 < n) : 1 ≤ baseDigitWeight B n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [baseDigitWeight_rec hB]
    by_cases h0 : n % B = 0
    · have hdiv_pos : 0 < n / B := by
        have hdm := Nat.div_add_mod n B
        rw [h0, add_zero] at hdm
        exact Nat.pos_of_ne_zero fun hd0 => by rw [hd0, mul_zero] at hdm; omega
      have hdiv_lt : n / B < n := Nat.div_lt_self hn (by omega)
      have := ih (n / B) hdiv_lt hdiv_pos; omega
    · simp only [h0, ↓reduceIte]; omega

private theorem baseTopDigitAux_lt (B f n : ℕ) (hn : n < B) : baseTopDigitAux B f n = 0 := by
  cases f <;> simp [baseTopDigitAux, hn]

private theorem baseTopDigitAux_eq {B f₁ f₂ n : ℕ} (hB : 2 ≤ B) (h₁ : n ≤ f₁) (h₂ : n ≤ f₂) :
    baseTopDigitAux B f₁ n = baseTopDigitAux B f₂ n := by
  induction f₁ generalizing f₂ n with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0; exact (baseTopDigitAux_lt B f₂ 0 (by omega)).symm
  | succ f₁ ih =>
    cases f₂ with
    | zero =>
      have hn0 : n = 0 := by omega
      subst hn0; exact baseTopDigitAux_lt B (f₁ + 1) 0 (by omega)
    | succ f₂ =>
      simp only [baseTopDigitAux]; split_ifs with hlt
      · rfl
      · congr 1
        have hdl : n / B < n := Nat.div_lt_self (by omega) (by omega)
        exact ih (by omega) (by omega)

theorem baseTopDigit_lt {B n : ℕ} (hn : n < B) : baseTopDigit B n = 0 :=
  baseTopDigitAux_lt B n n hn

theorem baseTopDigit_rec {B n : ℕ} (hB : 2 ≤ B) (hn : B ≤ n) :
    baseTopDigit B n = 1 + baseTopDigit B (n / B) := by
  cases n with
  | zero => omega
  | succ m =>
    unfold baseTopDigit; rw [baseTopDigitAux]
    have hnot : ¬ (m + 1 < B) := by omega
    simp only [hnot, ↓reduceIte]
    congr 1
    have hdl : (m + 1) / B < m + 1 := Nat.div_lt_self (by omega) (by omega)
    exact baseTopDigitAux_eq hB (by omega) le_rfl

theorem baseTopDigit_bounds {B n : ℕ} (hB : 2 ≤ B) (hn : 0 < n) :
    B ^ baseTopDigit B n ≤ n ∧ n < B ^ (baseTopDigit B n + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : n < B
    · rw [baseTopDigit_lt hlt]; simpa using ⟨by omega, hlt⟩
    · rw [baseTopDigit_rec hB (by omega)]
      have hdiv_pos : 0 < n / B := Nat.div_pos (by omega) (by omega)
      have hdiv_lt : n / B < n := Nat.div_lt_self hn (by omega)
      obtain ⟨hlo, hhi⟩ := ih (n / B) hdiv_lt hdiv_pos
      rw [show 1 + baseTopDigit B (n / B) = baseTopDigit B (n / B) + 1 by omega, pow_succ', pow_succ']
      have hdm := Nat.div_add_mod n B
      have hmlt := Nat.mod_lt n (show 0 < B by omega)
      have h1 : B * B ^ baseTopDigit B (n / B) ≤ B * (n / B) := Nat.mul_le_mul_left B hlo
      have h2 : n / B + 1 ≤ B ^ (baseTopDigit B (n / B) + 1) := by omega
      have h3 := Nat.mul_le_mul_left B h2
      rw [mul_add, mul_one] at h3
      omega

theorem baseTopDigit_eq_of_bounds {B n t : ℕ} (hB : 2 ≤ B)
    (hlo : B ^ t ≤ n) (hhi : n < B ^ (t + 1)) : baseTopDigit B n = t := by
  have hn : 0 < n := lt_of_lt_of_le (Nat.pow_pos (by omega)) hlo
  obtain ⟨h1, h2⟩ := baseTopDigit_bounds hB hn
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : B ^ (baseTopDigit B n + 1) ≤ B ^ t := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · have : B ^ (t + 1) ≤ B ^ baseTopDigit B n := Nat.pow_le_pow_right (by omega) (by omega)
    omega

theorem baseTopDigit_mul_pow {B k n : ℕ} (hB : 2 ≤ B) (hn : 0 < n) :
    baseTopDigit B (B ^ k * n) = k + baseTopDigit B n := by
  obtain ⟨hlo, hhi⟩ := baseTopDigit_bounds hB hn
  apply baseTopDigit_eq_of_bounds hB
  · rw [pow_add]; exact Nat.mul_le_mul_left (B ^ k) hlo
  · rw [show k + baseTopDigit B n + 1 = k + (baseTopDigit B n + 1) by omega, pow_add]
    exact Nat.mul_lt_mul_of_pos_left hhi (Nat.pow_pos (by omega))

theorem baseTopDigit_add_mul_pow {B k a y : ℕ} (hB : 2 ≤ B) (ha : a < B ^ k) (hy : 0 < y) :
    baseTopDigit B (a + B ^ k * y) = k + baseTopDigit B y := by
  obtain ⟨hlo, hhi⟩ := baseTopDigit_bounds hB hy
  apply baseTopDigit_eq_of_bounds hB
  · rw [pow_add]; have := Nat.mul_le_mul_left (B ^ k) hlo; omega
  · rw [show k + baseTopDigit B y + 1 = k + (baseTopDigit B y + 1) by omega, pow_add]
    have h1 : y + 1 ≤ B ^ (baseTopDigit B y + 1) := by omega
    have h2 := Nat.mul_le_mul_left (B ^ k) h1
    rw [mul_add, mul_one] at h2; omega

private theorem baseValAux_eq {B f₁ f₂ n : ℕ} (hB : 2 ≤ B) (h₁ : n ≤ f₁) (h₂ : n ≤ f₂) :
    baseValAux B f₁ n = baseValAux B f₂ n := by
  induction f₁ generalizing f₂ n with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0; cases f₂ <;> simp [baseValAux]
  | succ f₁ ih =>
    cases f₂ with
    | zero =>
      have hn0 : n = 0 := by omega
      subst hn0; simp [baseValAux]
    | succ f₂ =>
      simp only [baseValAux]; split_ifs with h
      · rfl
      · congr 1
        have hdl : n / B < n := Nat.div_lt_self (by omega) (by omega)
        exact ih (by omega) (by omega)

private theorem stripBaseAux_eq {B f₁ f₂ n : ℕ} (hB : 2 ≤ B) (h₁ : n ≤ f₁) (h₂ : n ≤ f₂) :
    stripBaseAux B f₁ n = stripBaseAux B f₂ n := by
  induction f₁ generalizing f₂ n with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0; cases f₂ <;> simp [stripBaseAux]
  | succ f₁ ih =>
    cases f₂ with
    | zero =>
      have hn0 : n = 0 := by omega
      subst hn0; simp [stripBaseAux]
    | succ f₂ =>
      simp only [stripBaseAux]; split_ifs with h
      · rfl
      · have hdl : n / B < n := Nat.div_lt_self (by omega) (by omega)
        exact ih (by omega) (by omega)

theorem baseVal_mul_stripBase {B : ℕ} (hB : 2 ≤ B) (n : ℕ) :
    B ^ baseVal B n * stripBase B n = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n = 0 ∨ n % B ≠ 0
    · rcases h with rfl | hne
      · rfl
      · have hv0 : baseVal B n = 0 := by
          cases n with | zero => rfl | succ m => unfold baseVal; simp [baseValAux, hne]
        have hs : stripBase B n = n := by
          cases n with | zero => rfl | succ m => unfold stripBase; simp [stripBaseAux, hne]
        rw [hv0, pow_zero, one_mul, hs]
    · push Not at h
      obtain ⟨hne0, hdiv⟩ := h
      have hdl : n / B < n := Nat.div_lt_self (by omega) (by omega)
      have hv : baseVal B n = 1 + baseVal B (n / B) := by
        cases n with
        | zero => contradiction
        | succ m =>
          unfold baseVal; rw [baseValAux]
          have hc : ¬ (m + 1 = 0 ∨ (m + 1) % B ≠ 0) := by omega
          simp only [hc, ↓reduceIte]
          congr 1; exact baseValAux_eq hB (by omega) le_rfl
      have hs : stripBase B n = stripBase B (n / B) := by
        cases n with
        | zero => contradiction
        | succ m =>
          unfold stripBase; rw [stripBaseAux]
          have hc : ¬ (m + 1 = 0 ∨ (m + 1) % B ≠ 0) := by omega
          simp only [hc, ↓reduceIte]
          exact stripBaseAux_eq hB (by omega) le_rfl
      rw [hv, hs, pow_add, pow_one, mul_assoc, ih (n / B) hdl]
      have := Nat.div_add_mod n B; omega

theorem baseVal_pos_of_dvd {B n : ℕ} (hn : 0 < n) (hd : n % B = 0) : 1 ≤ baseVal B n := by
  cases n with
  | zero => omega
  | succ m =>
    unfold baseVal; rw [baseValAux]
    have hc : ¬ (m + 1 = 0 ∨ (m + 1) % B ≠ 0) := by omega
    simp only [hc, ↓reduceIte]; omega

theorem stripBase_mod_ne_zero {B n : ℕ} (hB : 2 ≤ B) (hn : 0 < n) : stripBase B n % B ≠ 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hdiv : n % B = 0
    · have hdl : n / B < n := Nat.div_lt_self hn (by omega)
      have hdp : 0 < n / B := by
        have hdm := Nat.div_add_mod n B
        rw [hdiv, add_zero] at hdm
        exact Nat.pos_of_ne_zero fun hd0 => by rw [hd0, mul_zero] at hdm; omega
      have hs : stripBase B n = stripBase B (n / B) := by
        cases n with
        | zero => omega
        | succ m =>
          unfold stripBase; rw [stripBaseAux]
          have hc : ¬ (m + 1 = 0 ∨ (m + 1) % B ≠ 0) := by omega
          simp only [hc, ↓reduceIte]
          exact stripBaseAux_eq hB (by omega) le_rfl
      rw [hs]; exact ih (n / B) hdl hdp
    · have hs : stripBase B n = n := by
        cases n with | zero => omega | succ m => unfold stripBase; simp [stripBaseAux, hdiv]
      rw [hs]; exact hdiv

theorem baseVal_stripBase_unique {B k₁ k₂ s₁ s₂ : ℕ} (hB : 2 ≤ B)
    (hs1 : s₁ % B ≠ 0) (hs2 : s₂ % B ≠ 0) (heq : B ^ k₁ * s₁ = B ^ k₂ * s₂) :
    k₁ = k₂ ∧ s₁ = s₂ := by
  have hk : k₁ = k₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show k₁ + 1 ≤ k₂ by omega)
      rw [hd, pow_add, pow_succ, mul_assoc, mul_assoc] at heq
      have hc := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (show 0 < B by omega)) heq
      have hm : s₁ % B = (B * (B ^ d * s₂)) % B := by rw [hc]
      rw [Nat.mul_mod_right] at hm; exact hs1 hm
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show k₂ + 1 ≤ k₁ by omega)
      rw [hd, pow_add, pow_succ, mul_assoc, mul_assoc] at heq
      have hc := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (show 0 < B by omega)) heq
      have hm : s₂ % B = (B * (B ^ d * s₁)) % B := by rw [← hc]
      rw [Nat.mul_mod_right] at hm; exact hs2 hm
  subst hk
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (show 0 < B by omega)) heq⟩

theorem baseVal_add_mul_pow {B k a y : ℕ} (hB : 2 ≤ B) (ha_pos : 0 < a) (ha : a < B ^ k) :
    baseVal B (a + B ^ k * y) = baseVal B a ∧
    stripBase B (a + B ^ k * y) = stripBase B a + B ^ (k - baseVal B a) * y := by
  have hmul := baseVal_mul_stripBase hB a
  have hs_ne : stripBase B a % B ≠ 0 := stripBase_mod_ne_zero hB ha_pos
  have hs_pos : 0 < stripBase B a := by
    by_contra h0; have : stripBase B a = 0 := by omega
    rw [this, mul_zero] at hmul; omega
  have hv_lt : baseVal B a < k := by
    by_contra hge
    have hpow : B ^ k ≤ B ^ baseVal B a := Nat.pow_le_pow_right (by omega) (by omega)
    have : B ^ baseVal B a ≤ B ^ baseVal B a * stripBase B a := Nat.le_mul_of_pos_right _ hs_pos
    omega
  have hrhs_ne : (stripBase B a + B ^ (k - baseVal B a) * y) % B ≠ 0 := by
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ k - baseVal B a by omega)
    rw [he, pow_add, pow_one, mul_assoc, Nat.add_mul_mod_self_left]
    exact hs_ne
  have hdecomp : a + B ^ k * y = B ^ baseVal B a * (stripBase B a + B ^ (k - baseVal B a) * y) := by
    rw [mul_add, hmul, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (le_of_lt hv_lt)]
  have hfac := baseVal_mul_stripBase hB (a + B ^ k * y)
  have htot_pos : 0 < a + B ^ k * y := by omega
  have huniq := baseVal_stripBase_unique hB (stripBase_mod_ne_zero hB htot_pos) hrhs_ne
    (by rw [hfac, hdecomp])
  exact huniq

end DigitPrimitives

/-! ## §1. `[JN2B]` Universal Base-`2^b` (`b ≥ 2`) Carry-Isolation Engine & Five Strict-DAG Escape Theorems -/

section BaseTwoPowBDAG

/-- Canonical integer value of a Base-`B` gap chunk `(d₀, ps)`. -/
def baseChunkVal (B d₀ : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => d₀
  | (g, d₁) :: rest => d₀ + B ^ g * baseChunkVal B d₁ rest

/-- Top digit offset `∑ g` of a Base-`B` gap chunk. -/
def baseChunkTop : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (g, _) :: rest => g + baseChunkTop rest

/-- Injective key for a Base-`B` gap state `(d₀, ps)` (`g ∈ 1..C`, `d ∈ 1..B-1`). -/
def keyB2b (B C d₀ : ℕ) (ps : List (ℕ × ℕ)) : ℕ :=
  let M := B - 1
  let base := C * M + 1
  ps.foldl (fun acc gd => acc * base + ((gd.1 - 1) * M + gd.2)) d₀

/-- Inductive realization of a capped Base-`B` gap state `(d₀, ps)` by a `B`-stripped integer `x`. -/
inductive BaseRealizes (B C : ℕ) : ℕ → List (ℕ × ℕ) → ℕ → Prop
  | single (d₀ : ℕ) (hd₀ : 1 ≤ d₀ ∧ d₀ < B) : BaseRealizes B C d₀ [] d₀
  | step (d₀ g d₁ : ℕ) (rest : List (ℕ × ℕ)) (g_real y : ℕ)
      (hd₀ : 1 ≤ d₀ ∧ d₀ < B)
      (hg_pos : 1 ≤ g_real)
      (hg_cap : min g_real C = g)
      (hrest : BaseRealizes B C d₁ rest y) :
      BaseRealizes B C d₀ ((g, d₁) :: rest) (d₀ + B ^ g_real * y)

theorem baseChunkVal_pos {B d₀ : ℕ} (hd : 1 ≤ d₀) (ps : List (ℕ × ℕ)) :
    0 < baseChunkVal B d₀ ps := by
  cases ps <;> simp [baseChunkVal] <;> omega

theorem baseChunkVal_mod {B d₀ : ℕ} (hd : 1 ≤ d₀ ∧ d₀ < B) (ps : List (ℕ × ℕ))
    (hps : ∀ p ∈ ps, 1 ≤ p.1) : baseChunkVal B d₀ ps % B = d₀ := by
  cases ps with
  | nil => exact Nat.mod_eq_of_lt hd.2
  | cons q rest =>
    rcases q with ⟨g, d₁⟩
    have hg : 1 ≤ g := hps (g, d₁) (List.mem_cons_self ..)
    obtain ⟨g', rfl⟩ := Nat.exists_eq_add_of_le hg
    simp only [baseChunkVal]
    rw [pow_add, pow_one, mul_assoc, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt hd.2

theorem baseChunkVal_topDigit {B d₀ : ℕ} (hB : 2 ≤ B) (hd : 1 ≤ d₀ ∧ d₀ < B)
    (ps : List (ℕ × ℕ)) (hps : ∀ p ∈ ps, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.2 < B) :
    baseTopDigit B (baseChunkVal B d₀ ps) = baseChunkTop ps := by
  induction ps generalizing d₀ with
  | nil => exact baseTopDigit_lt hd.2
  | cons q rest ih =>
    rcases q with ⟨g, d₁⟩
    have hq := hps (g, d₁) (List.mem_cons_self ..)
    have hdlt : d₀ < B ^ g := lt_of_lt_of_le hd.2 (by
      have := Nat.pow_le_pow_right (show 0 < B by omega) hq.1; simpa using this)
    simp only [baseChunkVal, baseChunkTop]
    rw [baseTopDigit_add_mul_pow hB hdlt (baseChunkVal_pos hq.2.1 rest),
        ih hq.2 (fun u hu => hps u (List.mem_cons_of_mem _ hu))]

theorem baseRealizes_props {B C d₀ : ℕ} {ps : List (ℕ × ℕ)} {x : ℕ}
    (hB : 2 ≤ B) (h : BaseRealizes B C d₀ ps x) :
    (1 ≤ d₀ ∧ d₀ < B) ∧ 0 < x ∧ x % B = d₀ ∧ baseDigitWeight B x = ps.length + 1 ∧
    (∀ p ∈ ps, p.1 ≤ C ∧ 1 ≤ p.2 ∧ p.2 < B) := by
  induction h with
  | single d₀ hd₀ =>
    refine ⟨hd₀, by omega, Nat.mod_eq_of_lt hd₀.2, ?_, fun _ hm => by simp at hm⟩
    rw [baseDigitWeight_rec hB, Nat.mod_eq_of_lt hd₀.2, Nat.div_eq_of_lt hd₀.2, baseDigitWeight_zero]
    simp [show d₀ ≠ 0 by omega]
  | step d₀ g d₁ rest gr y hd₀ hgr hcap _ ih =>
    have hdlt : d₀ < B ^ gr := lt_of_lt_of_le hd₀.2 (by
      have := Nat.pow_le_pow_right (show 0 < B by omega) hgr; simpa using this)
    obtain ⟨g', rfl⟩ := Nat.exists_eq_add_of_le hgr
    have hmod : (d₀ + B ^ (1 + g') * y) % B = d₀ := by
      rw [pow_add, pow_one, mul_assoc, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt hd₀.2
    have hdw_d0 : baseDigitWeight B d₀ = 1 := by
      rw [baseDigitWeight_rec hB, Nat.mod_eq_of_lt hd₀.2, Nat.div_eq_of_lt hd₀.2, baseDigitWeight_zero]
      simp [show d₀ ≠ 0 by omega]
    have hdw : baseDigitWeight B (d₀ + B ^ (1 + g') * y) = rest.length + 1 + 1 := by
      rw [baseDigitWeight_add_mul_pow hB (1 + g') d₀ y hdlt, hdw_d0, ih.2.2.2.1]; omega
    refine ⟨hd₀, by omega, hmod, by simpa using hdw, ?_⟩
    intro p hp; rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨by rw [← hcap]; exact Nat.min_le_right _ _, ih.1.1, ih.1.2⟩
    · exact ih.2.2.2.2 p hp

theorem baseRealizes_concat {B C d₀ d₂ : ℕ} {p₁ p₂ : List (ℕ × ℕ)} {y₁ y₂ g_real : ℕ}
    (hB : 2 ≤ B) (h₁ : BaseRealizes B C d₀ p₁ y₁) (h₂ : BaseRealizes B C d₂ p₂ y₂) (hg : 1 ≤ g_real) :
    BaseRealizes B C d₀ (p₁ ++ ((min g_real C, d₂) :: p₂)) (y₁ + B ^ (baseTopDigit B y₁ + g_real) * y₂) := by
  induction h₁ with
  | single d₀ hd₀ =>
    have ht0 : baseTopDigit B d₀ = 0 := baseTopDigit_lt hd₀.2
    simpa [ht0] using BaseRealizes.step d₀ (min g_real C) d₂ p₂ g_real y₂ hd₀ hg rfl h₂
  | step d₀ g d₁ rest gr y hd₀ hgr hcap hrest ih =>
    have hdlt : d₀ < B ^ gr := lt_of_lt_of_le hd₀.2 (by
      have := Nat.pow_le_pow_right (show 0 < B by omega) hgr; simpa using this)
    have hypos : 0 < y := (baseRealizes_props hB hrest).2.1
    rw [baseTopDigit_add_mul_pow hB hdlt hypos]
    have heq : d₀ + B ^ gr * y + B ^ (gr + baseTopDigit B y + g_real) * y₂ =
        d₀ + B ^ gr * (y + B ^ (baseTopDigit B y + g_real) * y₂) := by
      rw [show gr + baseTopDigit B y + g_real = gr + (baseTopDigit B y + g_real) by omega, pow_add]; ring
    rw [heq]
    exact BaseRealizes.step d₀ g d₁ (rest ++ (min g_real C, d₂) :: p₂) gr _ hd₀ hgr hcap ih

/-- Fuel-bounded canonical Base-`B` gap extractor `baseGapsOf B C m` for `m > 0, m % B ≠ 0`. -/
def baseGapsOfAux (B C : ℕ) : ℕ → ℕ → ℕ × List (ℕ × ℕ)
  | 0, m => (m % B, [])
  | fuel + 1, m =>
    let d₀ := m % B
    let rem := m - d₀
    if rem = 0 then (d₀, [])
    else
      let g := baseVal B rem
      let y := stripBase B rem
      let res := baseGapsOfAux B C fuel y
      (d₀, (min g C, res.1) :: res.2)

def baseGapsOf (B C m : ℕ) : ℕ × List (ℕ × ℕ) := baseGapsOfAux B C m m

private theorem baseGapsOfAux_eq {B C f₁ f₂ m : ℕ} (hB : 2 ≤ B) (h₁ : m ≤ f₁) (h₂ : m ≤ f₂) :
    baseGapsOfAux B C f₁ m = baseGapsOfAux B C f₂ m := by
  induction f₁ generalizing f₂ m with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0; cases f₂ <;> simp [baseGapsOfAux]
  | succ f₁ ih =>
    cases f₂ with
    | zero =>
      have hm0 : m = 0 := by omega
      subst hm0; simp [baseGapsOfAux]
    | succ f₂ =>
      simp only [baseGapsOfAux]; split_ifs with h0
      · rfl
      · have hrem_pos : 0 < m - m % B := by omega
        have hrem_dB : (m - m % B) % B = 0 := by
          have := Nat.div_add_mod m B
          have : m - m % B = B * (m / B) := by omega
          rw [this, Nat.mul_mod_right]
        have hmul := baseVal_mul_stripBase hB (m - m % B)
        have htv : 1 ≤ baseVal B (m - m % B) := baseVal_pos_of_dvd hrem_pos hrem_dB
        have hBge : B ≤ B ^ baseVal B (m - m % B) := by
          have := Nat.pow_le_pow_right (show 0 < B by omega) htv; simpa using this
        have hlt : stripBase B (m - m % B) < m := by
          have h1 := Nat.mul_le_mul_right (stripBase B (m - m % B)) hBge
          have h2 : 2 * stripBase B (m - m % B) ≤ B * stripBase B (m - m % B) :=
            Nat.mul_le_mul_right _ hB
          omega
        have heq := ih (f₂ := f₂) (m := stripBase B (m - m % B)) (by omega) (by omega)
        rw [heq]

theorem baseGapsOf_sound {B C m : ℕ} (hB : 2 ≤ B) (hC : 1 ≤ C) (hm_pos : 0 < m) (hmB : m % B ≠ 0) :
    let res := baseGapsOf B C m
    (1 ≤ res.1 ∧ res.1 < B) ∧ BaseRealizes B C res.1 res.2 m ∧
    (∀ p ∈ res.2, 1 ≤ p.1 ∧ p.1 ≤ C ∧ 1 ≤ p.2 ∧ p.2 < B) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    dsimp only
    have hd0 : 1 ≤ m % B ∧ m % B < B := ⟨by omega, Nat.mod_lt m (by omega)⟩
    by_cases hrem : m - m % B = 0
    · have hmeq : m = m % B := by have := Nat.mod_le m B; omega
      have hval : baseGapsOf B C m = (m % B, []) := by
        cases m with
        | zero => omega
        | succ k => unfold baseGapsOf; rw [baseGapsOfAux]; simp [hrem]
      rw [hval]
      refine ⟨hd0, ?_, fun _ hm => by simp at hm⟩
      conv_rhs => rw [hmeq]
      exact BaseRealizes.single (m % B) hd0
    · have hrem_pos : 0 < m - m % B := by omega
      have hrem_dB : (m - m % B) % B = 0 := by
        have := Nat.div_add_mod m B
        have : m - m % B = B * (m / B) := by omega
        rw [this, Nat.mul_mod_right]
      have htv : 1 ≤ baseVal B (m - m % B) := baseVal_pos_of_dvd hrem_pos hrem_dB
      have hmul := baseVal_mul_stripBase hB (m - m % B)
      have hBge : B ≤ B ^ baseVal B (m - m % B) := by
        have := Nat.pow_le_pow_right (show 0 < B by omega) htv; simpa using this
      have hy_pos : 0 < stripBase B (m - m % B) := by
        by_contra h0; have : stripBase B (m - m % B) = 0 := by omega
        rw [this, mul_zero] at hmul; omega
      have hy_lt : stripBase B (m - m % B) < m := by
        have h1 := Nat.mul_le_mul_right (stripBase B (m - m % B)) hBge
        have h2 : 2 * stripBase B (m - m % B) ≤ B * stripBase B (m - m % B) :=
          Nat.mul_le_mul_right _ hB
        omega
      have hyB : stripBase B (m - m % B) % B ≠ 0 := stripBase_mod_ne_zero hB hrem_pos
      have hstep : baseGapsOf B C m =
          (m % B, (min (baseVal B (m - m % B)) C, (baseGapsOf B C (stripBase B (m - m % B))).1) ::
            (baseGapsOf B C (stripBase B (m - m % B))).2) := by
        cases m with
        | zero => omega
        | succ k =>
          unfold baseGapsOf; rw [baseGapsOfAux]; simp only [hrem, ↓reduceIte]
          have heq := baseGapsOfAux_eq (B := B) (C := C) (f₁ := k)
            (f₂ := stripBase B (k + 1 - (k + 1) % B)) hB (by omega) le_rfl
          rw [heq]
      obtain ⟨hd1, hry, hpy⟩ := ih (stripBase B (m - m % B)) hy_lt hy_pos hyB
      rw [hstep]
      have hmeq : m = m % B + B ^ baseVal B (m - m % B) * stripBase B (m - m % B) := by omega
      refine ⟨hd0, ?_, ?_⟩
      · conv_rhs => rw [hmeq]
        exact BaseRealizes.step (m % B) (min (baseVal B (m - m % B)) C) _ _
          (baseVal B (m - m % B)) _ hd0 htv rfl hry
      · intro p hp; rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨Nat.le_min.mpr ⟨htv, hC⟩, Nat.min_le_right _ _, hd1.1, hd1.2⟩
        · exact hpy p hp

/-- Split a Base-`B` gap list `ps` at the FIRST occurrence of `g = C`. -/
def baseSplitFirst (C : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ) × Option (ℕ × List (ℕ × ℕ))
  | [] => ([], none)
  | (g, d₁) :: rest =>
    if g = C then ([], some (d₁, rest))
    else
      let p := baseSplitFirst C rest
      ((g, d₁) :: p.1, p.2)

theorem baseSplitFirst_spec {B C : ℕ} {ps : List (ℕ × ℕ)}
    (hps : ∀ p ∈ ps, 1 ≤ p.1 ∧ p.1 ≤ C ∧ 1 ≤ p.2 ∧ p.2 < B) :
    let res := baseSplitFirst C ps
    (∀ p ∈ res.1, 1 ≤ p.1 ∧ p.1 < C ∧ 1 ≤ p.2 ∧ p.2 < B) ∧
    (match res.2 with
      | none => ps = res.1
      | some (d₁, rest) => ps = res.1 ++ ((C, d₁) :: rest) ∧ (1 ≤ d₁ ∧ d₁ < B) ∧
          ∀ p ∈ rest, 1 ≤ p.1 ∧ p.1 ≤ C ∧ 1 ≤ p.2 ∧ p.2 < B) := by
  induction ps with
  | nil => simp [baseSplitFirst]
  | cons q rest ih =>
    rcases q with ⟨g, d₁⟩
    have hq := hps (g, d₁) (List.mem_cons_self ..)
    have hrest := ih (fun x hx => hps x (List.mem_cons_of_mem _ hx))
    dsimp only at hrest ⊢
    unfold baseSplitFirst
    split_ifs with hC
    · subst hC
      exact ⟨fun _ hm => by simp at hm, rfl, ⟨hq.2.2.1, hq.2.2.2⟩,
        fun x hx => hps x (List.mem_cons_of_mem _ hx)⟩
    · refine ⟨?_, ?_⟩
      · intro x hx; rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨hq.1, by omega, hq.2.2.1, hq.2.2.2⟩
        · exact hrest.1 x hx
      · cases h2 : (baseSplitFirst C rest).2 with
        | none =>
          rw [h2] at hrest; simp only at hrest ⊢; conv_lhs => rw [hrest.2]
        | some dr =>
          rcases dr with ⟨d₂, tl⟩
          rw [h2] at hrest; simp only at hrest ⊢
          exact ⟨by simp only [List.cons_append]; conv_lhs => rw [hrest.2.1],
            hrest.2.2.1, hrest.2.2.2⟩

theorem baseRealizes_no_cap {B C d₀ : ℕ} {ps : List (ℕ × ℕ)} {y : ℕ}
    (hps : ∀ p ∈ ps, 1 ≤ p.1 ∧ p.1 < C ∧ 1 ≤ p.2 ∧ p.2 < B) (h : BaseRealizes B C d₀ ps y) :
    y = baseChunkVal B d₀ ps := by
  induction h with
  | single d₀ _ => rfl
  | step d₀ g d₁ rest gr y _ _ hcap _ ih =>
    have hp := hps (g, d₁) (List.mem_cons_self ..)
    have hge : gr = g := by omega
    rw [hge, baseChunkVal, ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))]

theorem baseRealizes_split_cap {B C d₀ d₁ : ℕ} {c rest : List (ℕ × ℕ)} {y : ℕ}
    (hc : ∀ p ∈ c, 1 ≤ p.1 ∧ p.1 < C ∧ 1 ≤ p.2 ∧ p.2 < B)
    (h : BaseRealizes B C d₀ (c ++ (C, d₁) :: rest) y) :
    ∃ g_real ≥ C, ∃ z, BaseRealizes B C d₁ rest z ∧
      y = baseChunkVal B d₀ c + B ^ (baseChunkTop c + g_real) * z := by
  induction c generalizing d₀ y with
  | nil =>
    cases h with
    | step _ _ _ _ gr z _ _ hcap hrest =>
      have hgC : C ≤ gr := by omega
      exact ⟨gr, hgC, z, hrest, by simp [baseChunkVal, baseChunkTop]⟩
  | cons q tl ih =>
    rcases q with ⟨g, dm⟩
    cases h with
    | step _ _ _ _ gr z _ _ hcap hrest =>
      have hq := hc (g, dm) (List.mem_cons_self ..)
      have hge : gr = g := by omega
      obtain ⟨gr2, hgr2, w, hw, hy_eq⟩ := ih (fun u hu => hc u (List.mem_cons_of_mem _ hu)) hrest
      refine ⟨gr2, hgr2, w, hw, ?_⟩
      rw [hge, hy_eq, baseChunkVal, baseChunkTop, mul_add, ← mul_assoc, ← pow_add]
      ring_nf

/-- **Universal Base-`2^b` (`∀ b ≥ 2`) Shifted Upper-Chunk Carry-Isolation Theorem (`C = 4`)**:
for EVERY `b ≥ 2` (`B = 2^b ≥ 4`), shift `r < b` (`S = if r = 0 then 1 else 2^(b - r)`), and
`BaseRealizes B 4 d₀ (c ++ (4, d₁) :: rest) y`:
letting `A = baseChunkVal B d₀ c`, `U = S * (3 * A)`, `botU = baseVal B U`, `topU = baseTopDigit B U`:
1. `topU ≤ baseChunkTop c + 2`,
2. `∃ z, BaseRealizes B 4 d₁ rest z ∧ baseDigitWeight B (S * (3 * y)) = baseDigitWeight B U + baseDigitWeight B (S * (3 * z)) ∧ baseVal B (S * (3 * y)) = botU`,
3. For ANY `(zd, zr)` realizing `stripBase B (S * (3 * z))`, letting `botZ = baseVal B (S * (3 * z))` and
   `lo_g = min 4 (4 + baseChunkTop c + botZ - topU)`:
   `1 ≤ lo_g ∧ ∃ ng, lo_g ≤ ng ∧ ng ≤ 4 ∧ BaseRealizes B 4 (baseGapsOf B 4 (stripBase B U)).1 ((baseGapsOf B 4 (stripBase B U)).2 ++ (ng, zd) :: zr) (stripBase B (S * (3 * y)))`! -/
theorem b2b_shifted_mul3_carry_isolation {b r d₀ d₁ : ℕ} {c rest : List (ℕ × ℕ)} {y : ℕ}
    (hb : 2 ≤ b) (hr : r < b)
    (hd₀ : 1 ≤ d₀ ∧ d₀ < 2 ^ b) (hc : ∀ p ∈ c, 1 ≤ p.1 ∧ p.1 < 4 ∧ 1 ≤ p.2 ∧ p.2 < 2 ^ b)
    (h : BaseRealizes (2 ^ b) 4 d₀ (c ++ (4, d₁) :: rest) y) :
    let B := 2 ^ b
    let S := if r = 0 then 1 else 2 ^ (b - r)
    let A := baseChunkVal B d₀ c
    let U := S * (3 * A)
    baseTopDigit B U ≤ baseChunkTop c + 2 ∧
    ∃ z, BaseRealizes B 4 d₁ rest z ∧
      baseDigitWeight B (S * (3 * y)) = baseDigitWeight B U + baseDigitWeight B (S * (3 * z)) ∧
      baseVal B (S * (3 * y)) = baseVal B U ∧
      (∀ zd zr, BaseRealizes B 4 zd zr (stripBase B (S * (3 * z))) →
        let botZ := baseVal B (S * (3 * z))
        let lo_g := min 4 (4 + baseChunkTop c + botZ - baseTopDigit B U)
        1 ≤ lo_g ∧ ∃ ng, lo_g ≤ ng ∧ ng ≤ 4 ∧
          BaseRealizes B 4 (baseGapsOf B 4 (stripBase B U)).1
            ((baseGapsOf B 4 (stripBase B U)).2 ++ (ng, zd) :: zr)
            (stripBase B (S * (3 * y)))) := by
  dsimp only
  set B := 2 ^ b
  have hB4 : 4 ≤ B := by have := Nat.pow_le_pow_right (by decide : 0 < 2) hb; simpa using this
  have hB2 : 2 ≤ B := by omega
  set S := if r = 0 then 1 else 2 ^ (b - r)
  have hS_pos : 0 < S := by unfold S; split_ifs <;> [decide; exact Nat.two_pow_pos _]
  have hS_lt : S < B := by
    unfold S; split_ifs with hr0
    · omega
    · exact Nat.pow_lt_pow_right (by decide) (by omega)
  obtain ⟨gr, hgr4, z, hz, hy_eq⟩ := baseRealizes_split_cap hc h
  set A := baseChunkVal B d₀ c
  have hA_pos : 0 < A := baseChunkVal_pos hd₀.1 c
  have htopA : baseTopDigit B A = baseChunkTop c :=
    baseChunkVal_topDigit hB2 hd₀ c (fun p hp => ⟨(hc p hp).1, (hc p hp).2.2.1, (hc p hp).2.2.2⟩)
  obtain ⟨_, hA_hi⟩ := baseTopDigit_bounds hB2 hA_pos
  rw [htopA] at hA_hi
  set U := S * (3 * A)
  have hU_pos : 0 < U := Nat.mul_pos hS_pos (by omega)
  have hU_lt3 : U < B ^ (baseChunkTop c + 3) := by
    have h3S : S * 3 < B ^ 2 := by
      have : S * 3 < B * 3 := Nat.mul_lt_mul_of_pos_right hS_lt (by decide)
      have : B * 3 < B * B := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      rw [sq]; omega
    calc S * (3 * A) = (S * 3) * A := by ring
      _ < B ^ 2 * B ^ (baseChunkTop c + 1) := Nat.mul_lt_mul'' h3S hA_hi
      _ = B ^ (baseChunkTop c + 3) := by rw [← pow_add]; congr 1; omega
  have htopU_le : baseTopDigit B U ≤ baseChunkTop c + 2 := by
    obtain ⟨hU_lo, _⟩ := baseTopDigit_bounds hB2 hU_pos
    by_contra hgt
    have : B ^ (baseChunkTop c + 3) ≤ B ^ baseTopDigit B U :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hU_lt_gr : U < B ^ (baseChunkTop c + gr) :=
    lt_of_lt_of_le hU_lt3 (Nat.pow_le_pow_right (by omega) (by omega))
  have hSy_eq : S * (3 * y) = U + B ^ (baseChunkTop c + gr) * (S * (3 * z)) := by
    rw [hy_eq]; ring
  have hdw : baseDigitWeight B (S * (3 * y)) = baseDigitWeight B U + baseDigitWeight B (S * (3 * z)) := by
    rw [hSy_eq]; exact baseDigitWeight_add_mul_pow hB2 _ _ _ hU_lt_gr
  obtain ⟨hval_eq, hstrip_eq⟩ := baseVal_add_mul_pow hB2 hU_pos hU_lt_gr
  rw [← hSy_eq] at hval_eq hstrip_eq
  refine ⟨htopU_le, z, hz, hdw, hval_eq, fun zd zr hzr => ?_⟩
  set botU := baseVal B U
  set stripU := stripBase B U
  set botZ := baseVal B (S * (3 * z))
  set stripZ := stripBase B (S * (3 * z))
  have hU_fac := baseVal_mul_stripBase hB2 U
  have hstripU_pos : 0 < stripU := by
    by_contra h0; have : stripU = 0 := by omega
    dsimp only [stripU] at this; rw [this, mul_zero] at hU_fac; omega
  have htop_stripU : baseTopDigit B U = botU + baseTopDigit B stripU := by
    rw [← hU_fac, baseTopDigit_mul_pow hB2 hstripU_pos]
  have hZ_fac := baseVal_mul_stripBase hB2 (S * (3 * z))
  have hstrip_rew : stripBase B (S * (3 * y)) =
      stripU + B ^ (baseChunkTop c + gr - botU + botZ) * stripZ := by
    rw [hstrip_eq, ← hZ_fac, ← mul_assoc, ← pow_add]
  set g' := baseChunkTop c + gr + botZ - baseTopDigit B U
  have hlo_pos : 1 ≤ min 4 (4 + baseChunkTop c + botZ - baseTopDigit B U) := by omega
  have hg'_ge : min 4 (4 + baseChunkTop c + botZ - baseTopDigit B U) ≤ g' := by omega
  have hg'_pos : 1 ≤ g' := by omega
  have hexp_eq : baseTopDigit B stripU + g' = baseChunkTop c + gr - botU + botZ := by omega
  have hU_real := (baseGapsOf_sound hB2 (C := 4) (by decide) hstripU_pos
    (stripBase_mod_ne_zero hB2 hU_pos)).2.1
  have hcat := baseRealizes_concat hB2 hU_real hzr hg'_pos
  rw [hexp_eq, ← hstrip_rew] at hcat
  exact ⟨hlo_pos, min g' 4, Nat.le_min.mpr ⟨hg'_ge, Nat.min_le_left _ _⟩, Nat.min_le_right _ _, hcat⟩

/-- **Universal Base-`2^b` (`∀ b ≥ 2`) Bottom-Chunk Syracuse Carry-Isolation Theorem (`C = 4`)**:
for EVERY `b ≥ 2` (`B = 2^b ≥ 4`), odd `d₀`, and `BaseRealizes B 4 d₀ (c ++ (4, d₁) :: rest) x`:
letting `A = baseChunkVal B d₀ c`, `v = syracuseVal A`, `sA = syracuseStep A`,
`q = v / b`, `r = v % b`, `uShift = if r = 0 then q else q + 1`, `S = if r = 0 then 1 else 2^(b - r)`:
1. `baseTopDigit B sA + uShift ≤ baseChunkTop c + 2`,
2. `∃ z, BaseRealizes B 4 d₁ rest z ∧ baseDigitWeight B (syracuseStep x) = baseDigitWeight B sA + baseDigitWeight B (S * (3 * z))`,
3. For ANY `(zd, zr)` realizing `stripBase B (S * (3 * z))`, letting `botZ = baseVal B (S * (3 * z))` and
   `lo_g = min 4 (4 + baseChunkTop c + botZ - (baseTopDigit B sA + uShift))`:
   `1 ≤ lo_g ∧ ∃ ng, lo_g ≤ ng ∧ ng ≤ 4 ∧ BaseRealizes B 4 (baseGapsOf B 4 sA).1 ((baseGapsOf B 4 sA).2 ++ (ng, zd) :: zr) (syracuseStep x)`! -/
theorem b2b_syr_carry_isolation {b d₀ d₁ : ℕ} {c rest : List (ℕ × ℕ)} {x : ℕ}
    (hb : 2 ≤ b) (hd₀ : 1 ≤ d₀ ∧ d₀ < 2 ^ b) (_hd₀_odd : d₀ % 2 = 1)
    (hc : ∀ p ∈ c, 1 ≤ p.1 ∧ p.1 < 4 ∧ 1 ≤ p.2 ∧ p.2 < 2 ^ b)
    (h : BaseRealizes (2 ^ b) 4 d₀ (c ++ (4, d₁) :: rest) x) :
    let B := 2 ^ b
    let A := baseChunkVal B d₀ c
    let v := syracuseVal A
    let sA := syracuseStep A
    let q := v / b
    let r := v % b
    let uShift := if r = 0 then q else q + 1
    let S := if r = 0 then 1 else 2 ^ (b - r)
    baseTopDigit B sA + uShift ≤ baseChunkTop c + 2 ∧
    ∃ z, BaseRealizes B 4 d₁ rest z ∧
      baseDigitWeight B (syracuseStep x) = baseDigitWeight B sA + baseDigitWeight B (S * (3 * z)) ∧
      (∀ zd zr, BaseRealizes B 4 zd zr (stripBase B (S * (3 * z))) →
        let botZ := baseVal B (S * (3 * z))
        let lo_g := min 4 (4 + baseChunkTop c + botZ - (baseTopDigit B sA + uShift))
        1 ≤ lo_g ∧ ∃ ng, lo_g ≤ ng ∧ ng ≤ 4 ∧
          BaseRealizes B 4 (baseGapsOf B 4 sA).1
            ((baseGapsOf B 4 sA).2 ++ (ng, zd) :: zr) (syracuseStep x)) := by
  dsimp only
  set B := 2 ^ b
  have hB4 : 4 ≤ B := by have := Nat.pow_le_pow_right (by decide : 0 < 2) hb; simpa using this
  have hB2 : 2 ≤ B := by omega
  obtain ⟨gr, hgr4, z, hz, hx_eq⟩ := baseRealizes_split_cap hc h
  set A := baseChunkVal B d₀ c
  have hA_pos : 0 < A := baseChunkVal_pos hd₀.1 c
  have htopA : baseTopDigit B A = baseChunkTop c :=
    baseChunkVal_topDigit hB2 hd₀ c (fun p hp => ⟨(hc p hp).1, (hc p hp).2.2.1, (hc p hp).2.2.2⟩)
  obtain ⟨_, hA_hi⟩ := baseTopDigit_bounds hB2 hA_pos
  rw [htopA] at hA_hi
  set v := syracuseVal A
  set sA := syracuseStep A
  have hv_mul : 2 ^ v * sA = 3 * A + 1 := syracuseVal_mul_syracuseStep A
  have hsA_pos : 0 < sA := syracuseStep_pos A
  have hsA_odd : sA % 2 = 1 := syracuseStep_mod_two A
  have h3A1_lt : 3 * A + 1 < B ^ (baseChunkTop c + 2) := by
    have h1 : 3 * A + 1 ≤ 3 * B ^ (baseChunkTop c + 1) := by omega
    have h2 : 3 * B ^ (baseChunkTop c + 1) < B * B ^ (baseChunkTop c + 1) :=
      Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
    rw [← pow_succ', show baseChunkTop c + 1 + 1 = baseChunkTop c + 2 by omega] at h2; omega
  have hv_lt_bit : v < b * (baseChunkTop c + 2) := by
    have hpow : 2 ^ v ≤ 3 * A + 1 := by
      have : 2 ^ v * 1 ≤ 2 ^ v * sA := Nat.mul_le_mul_left _ hsA_pos; omega
    have hBpow : B ^ (baseChunkTop c + 2) = 2 ^ (b * (baseChunkTop c + 2)) := by
      simp only [B, ← pow_mul]
    rw [hBpow] at h3A1_lt
    by_contra hge
    have : 2 ^ (b * (baseChunkTop c + 2)) ≤ 2 ^ v := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  set q := v / b
  set r := v % b
  have hqr : b * q + r = v := by
    have := Nat.div_add_mod v b; omega
  have hr_lt : r < b := Nat.mod_lt v (by omega)
  set uShift := if r = 0 then q else q + 1
  set S := if r = 0 then 1 else 2 ^ (b - r)
  have huShift_le : uShift ≤ baseChunkTop c + 2 := by
    unfold uShift; split_ifs with hr0
    · have : b * q < b * (baseChunkTop c + 2) := by omega
      exact le_of_lt (Nat.lt_of_mul_lt_mul_left this)
    · have : b * q < b * (baseChunkTop c + 2) := by omega
      have hqlt : q < baseChunkTop c + 2 := Nat.lt_of_mul_lt_mul_left this
      omega
  have hpow_shift : ∀ k, uShift ≤ k → 2 ^ v * (B ^ (k - uShift) * S) = B ^ k := by
    intro k hk
    have hBk : B ^ k = 2 ^ (b * k) := by simp only [B, ← pow_mul]
    have hBku : B ^ (k - uShift) = 2 ^ (b * (k - uShift)) := by simp only [B, ← pow_mul]
    rw [hBk, hBku]
    dsimp only [uShift, S] at hk ⊢
    split_ifs with hr0
    · simp only [hr0, ↓reduceIte] at hk
      rw [mul_one, ← pow_add]; congr 1
      have : b * q + b * (k - q) = b * k := by rw [← mul_add, Nat.add_sub_of_le hk]
      omega
    · simp only [hr0, ↓reduceIte] at hk
      rw [← pow_add, ← pow_add]; congr 1
      have : b * (q + 1) + b * (k - (q + 1)) = b * k := by rw [← mul_add, Nat.add_sub_of_le hk]
      have : b * (q + 1) = b * q + b := by ring
      omega
  have htop_bound : baseTopDigit B sA + uShift ≤ baseChunkTop c + 2 := by
    obtain ⟨hsA_lo, _⟩ := baseTopDigit_bounds hB2 hsA_pos
    have hS_ge1 : 1 ≤ S := by unfold S; split_ifs <;> [decide; exact Nat.one_le_two_pow]
    by_contra hgt
    have h3 : baseChunkTop c + 3 ≤ baseTopDigit B sA + uShift := by omega
    have h_ex : B ^ (baseChunkTop c + 2 - uShift) * S ≤ B ^ baseTopDigit B sA := by
      have hS_le : S ≤ B := by
        unfold S; split_ifs with hr0
        · omega
        · exact Nat.pow_le_pow_right (by decide) (by omega)
      calc B ^ (baseChunkTop c + 2 - uShift) * S
          ≤ B ^ (baseChunkTop c + 2 - uShift) * B := Nat.mul_le_mul_left _ hS_le
        _ = B ^ (baseChunkTop c + 2 - uShift + 1) := by rw [pow_succ]
        _ ≤ B ^ baseTopDigit B sA := Nat.pow_le_pow_right (by omega) (by omega)
    have h_mul := Nat.mul_le_mul_left (2 ^ v) (le_trans h_ex hsA_lo)
    rw [hpow_shift (baseChunkTop c + 2) huShift_le, hv_mul] at h_mul
    omega
  have hgr_ge_u : uShift + 1 ≤ baseChunkTop c + gr := by omega
  have hsA_lt_pow : sA < B ^ (baseChunkTop c + gr - uShift) := by
    obtain ⟨_, hsA_hi⟩ := baseTopDigit_bounds hB2 hsA_pos
    exact lt_of_lt_of_le hsA_hi (Nat.pow_le_pow_right (by omega) (by omega))
  have hsx_eq : syracuseStep x = sA + B ^ (baseChunkTop c + gr - uShift) * (S * (3 * z)) := by
    have h3x1 : 3 * x + 1 = 2 ^ v * (sA + B ^ (baseChunkTop c + gr - uShift) * (S * (3 * z))) := by
      calc 3 * x + 1 = (3 * A + 1) + B ^ (baseChunkTop c + gr) * (3 * z) := by rw [hx_eq]; ring
        _ = 2 ^ v * sA + 2 ^ v * (B ^ (baseChunkTop c + gr - uShift) * S) * (3 * z) := by
              rw [← hv_mul, hpow_shift (baseChunkTop c + gr) (by omega)]
        _ = 2 ^ v * (sA + B ^ (baseChunkTop c + gr - uShift) * (S * (3 * z))) := by ring
    have hrhs_odd : (sA + B ^ (baseChunkTop c + gr - uShift) * (S * (3 * z))) % 2 = 1 := by
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ baseChunkTop c + gr - uShift by omega)
      have hB_even : 2 ∣ B := by
        obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ b by omega)
        simp only [B, pow_add, pow_one]; exact ⟨2 ^ b', rfl⟩
      obtain ⟨kB, hkB⟩ := hB_even
      rw [he, pow_add, pow_one, hkB, mul_assoc, mul_assoc]; omega
    have hfac := syracuseVal_mul_syracuseStep x
    have hsx_odd := syracuseStep_mod_two x
    have hv_eq : syracuseVal x = v := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show syracuseVal x + 1 ≤ v by omega)
        rw [h3x1, hd, pow_add, pow_succ, mul_assoc, mul_assoc] at hfac
        have hc := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (syracuseVal x)) hfac
        omega
      · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show v + 1 ≤ syracuseVal x by omega)
        rw [h3x1, hd, pow_add, pow_succ, mul_assoc, mul_assoc] at hfac
        have hc := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos v) hfac
        omega
    rw [hv_eq, h3x1] at hfac
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos v) hfac
  have hdw : baseDigitWeight B (syracuseStep x) =
      baseDigitWeight B sA + baseDigitWeight B (S * (3 * z)) := by
    rw [hsx_eq]; exact baseDigitWeight_add_mul_pow hB2 _ _ _ hsA_lt_pow
  refine ⟨htop_bound, z, hz, hdw, fun zd zr hzr => ?_⟩
  set botZ := baseVal B (S * (3 * z))
  set stripZ := stripBase B (S * (3 * z))
  have hZ_fac := baseVal_mul_stripBase hB2 (S * (3 * z))
  have hsx_rew : syracuseStep x = sA + B ^ (baseChunkTop c + gr - uShift + botZ) * stripZ := by
    rw [hsx_eq, ← hZ_fac, ← mul_assoc, ← pow_add]
  set g' := baseChunkTop c + gr + botZ - (baseTopDigit B sA + uShift)
  have hlo_pos : 1 ≤ min 4 (4 + baseChunkTop c + botZ - (baseTopDigit B sA + uShift)) := by omega
  have hg'_ge : min 4 (4 + baseChunkTop c + botZ - (baseTopDigit B sA + uShift)) ≤ g' := by omega
  have hg'_pos : 1 ≤ g' := by omega
  have hexp_eq : baseTopDigit B sA + g' = baseChunkTop c + gr - uShift + botZ := by omega
  have hsA_mB : sA % B ≠ 0 := by
    intro h0
    have hB_even : 2 ∣ B := by
      obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ b by omega)
      simp only [B, pow_add, pow_one]; exact ⟨2 ^ b', rfl⟩
    obtain ⟨kB, hkB⟩ := hB_even
    have := Nat.div_add_mod sA B
    rw [h0, add_zero, hkB, mul_assoc] at this; omega
  have hsA_real := (baseGapsOf_sound hB2 (C := 4) (by decide) hsA_pos hsA_mB).2.1
  have hcat := baseRealizes_concat hB2 hsA_real hzr hg'_pos
  rw [hexp_eq, ← hsx_rew] at hcat
  exact ⟨hlo_pos, min g' 4, Nat.le_min.mpr ⟨hg'_ge, Nat.min_le_left _ _⟩, Nat.min_le_right _ _, hcat⟩

/-- Shared Base-`2^b` orbit-escape and ALL-`K` cycle driver from any one-step strict rank decrease. -/
private theorem b2b_escape_of_step {B C W_max M : ℕ} {tree : RankBst}
    (hB2 : 2 ≤ B) (hB_even : B % 2 = 0) (hC : 1 ≤ C)
    (hmax : tree.maxLe M = true)
    (hstep : ∀ d₀ ps x, (1 ≤ d₀ ∧ d₀ < B) → d₀ % 2 = 1 →
      (∀ p ∈ ps, 1 ≤ p.1 ∧ p.1 ≤ C ∧ 1 ≤ p.2 ∧ p.2 < B) →
      ps.length + 1 ≤ W_max → BaseRealizes B C d₀ ps x →
      1 < x → 1 < syracuseStep x → baseDigitWeight B (syracuseStep x) ≤ W_max →
      ∃ d₀' ps', BaseRealizes B C d₀' ps' (syracuseStep x) ∧
        (1 ≤ d₀' ∧ d₀' < B) ∧ d₀' % 2 = 1 ∧
        (∀ p ∈ ps', 1 ≤ p.1 ∧ p.1 ≤ C ∧ 1 ≤ p.2 ∧ p.2 < B) ∧
        ps'.length + 1 ≤ W_max ∧
        tree.get (keyB2b B C d₀' ps') < tree.get (keyB2b B C d₀ ps))
    {x : ℕ} (hodd : x % 2 = 1) (hgt : 1 < x) :
    ∃ i ≤ M + 1, syracuseIter i x = 1 ∨ W_max + 1 ≤ baseDigitWeight B (syracuseIter i x) := by
  have hind : ∀ n x d₀ ps, 1 < x → x % 2 = 1 →
      (1 ≤ d₀ ∧ d₀ < B) → d₀ % 2 = 1 →
      (∀ p ∈ ps, 1 ≤ p.1 ∧ p.1 ≤ C ∧ 1 ≤ p.2 ∧ p.2 < B) →
      ps.length + 1 ≤ W_max → BaseRealizes B C d₀ ps x →
      (∀ i ≤ n, 1 < syracuseIter i x ∧ baseDigitWeight B (syracuseIter i x) ≤ W_max) →
      n ≤ tree.get (keyB2b B C d₀ ps) := by
    intro n; induction n with
    | zero => intros; exact Nat.zero_le _
    | succ n ih =>
      intro x d₀ ps hgt_x _ hd₀ hd₀_odd hps hlen hreal hstay
      have h1 := hstay 1 (by omega)
      rw [show syracuseIter 1 x = syracuseStep x by rfl] at h1
      obtain ⟨d₀', ps', hr', hd0', hd0'_odd, hps', hlen', hlt⟩ :=
        hstep d₀ ps x hd₀ hd₀_odd hps hlen hreal hgt_x h1.1 h1.2
      have hstay' : ∀ i ≤ n, 1 < syracuseIter i (syracuseStep x) ∧
          baseDigitWeight B (syracuseIter i (syracuseStep x)) ≤ W_max := by
        intro i hi; rw [← syracuseIter_succ]; exact hstay (i + 1) (by omega)
      have hle := ih (syracuseStep x) d₀' ps' h1.1 (syracuseStep_mod_two x) hd0' hd0'_odd hps' hlen' hr' hstay'
      omega
  by_contra hnone
  push Not at hnone
  have hstay : ∀ i ≤ M + 1, 1 < syracuseIter i x ∧ baseDigitWeight B (syracuseIter i x) ≤ W_max := by
    intro i hi
    obtain ⟨hne1, hlt⟩ := hnone i hi
    have hodd_i := syracuseIter_mod_two hodd i
    exact ⟨by omega, by omega⟩
  have hx_mB : x % B ≠ 0 := by
    intro h0; have := Nat.div_add_mod x B; rw [h0, add_zero] at this
    have : (B * (x / B)) % 2 = 0 := by rw [Nat.mul_mod, hB_even]; simp
    omega
  obtain ⟨hd0, hr0, hps0⟩ := baseGapsOf_sound hB2 hC (by omega) hx_mB
  have hd0_odd : (baseGapsOf B C x).1 % 2 = 1 := by
    have hm := (baseRealizes_props hB2 hr0).2.2.1
    have h1 := Nat.div_add_mod x B
    have : (B * (x / B)) % 2 = 0 := by rw [Nat.mul_mod, hB_even]; simp
    omega
  have hlen0 : (baseGapsOf B C x).2.length + 1 ≤ W_max := by
    have h1 := (baseRealizes_props hB2 hr0).2.2.2.1
    have h2 := (hstay 0 (by omega)).2
    rw [syracuseIter_zero] at h2; omega
  have hM1 := hind (M + 1) x _ _ hgt hodd hd0 hd0_odd hps0 hlen0 hr0 hstay
  have hM := RankBst.get_le_of_maxLe hmax (keyB2b B C (baseGapsOf B C x).1 (baseGapsOf B C x).2)
  omega

private theorem all_K_cycle_of_escape {P : ℕ → Prop} {N : ℕ}
    (hesc : ∀ x, x % 2 = 1 → 1 < x → ∃ i ≤ N, syracuseIter i x = 1 ∨ P (syracuseIter i x))
    {K n₀ : ℕ} (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hK : 0 < K) (hcyc : syracuseIter K n₀ = n₀) :
    ∃ j < K, P (syracuseIter j n₀) := by
  have hmod : ∀ t, syracuseIter (t % K) n₀ = syracuseIter t n₀ := by
    intro t
    have hmul : ∀ q, syracuseIter (K * q) n₀ = n₀ := by
      intro q; induction q with
      | zero => simp [syracuseIter]
      | succ q ih => rw [Nat.mul_succ, syracuseIter_add, hcyc, ih]
    conv_rhs => rw [← Nat.div_add_mod t K]
    rw [add_comm, syracuseIter_add, hmul]
  have hgt_all : ∀ j, 1 < syracuseIter j n₀ := by
    intro j
    have hj_odd := syracuseIter_mod_two hodd j
    by_contra hle
    have hj1 : syracuseIter j n₀ = 1 := by omega
    have hback : syracuseIter (K - j % K) (syracuseIter (j % K) n₀) = n₀ := by
      rw [← syracuseIter_add, Nat.sub_add_cancel (le_of_lt (Nat.mod_lt j hK)), hcyc]
    rw [hmod j, hj1, syracuseIter_one] at hback; omega
  obtain ⟨i, _, hi⟩ := hesc n₀ hodd hgt
  rcases hi with h1 | hP
  · exact False.elim (by have := hgt_all i; omega)
  · exact ⟨i % K, Nat.mod_lt i hK, by rw [hmod]; exact hP⟩

-- === Sub-Engine 1A: Universal Base-`2^b` Two-Digit Verifier (`s₁₆ ≤ 2, s₃₂ ≤ 2, s₆₄ ≤ 2`) ===

/-- Check all `1`-digit & `2`-digit transitions for a fixed odd bottom digit `d₀ = 2*j + 1` in Base-`2^b` (`C = 4`). -/
private def checkB2bTwoDigitRow (b : ℕ) (tree : RankBst) (j : ℕ) : Bool :=
  let B := 2 ^ b
  let d₀ := 2 * j + 1
  let s₀ := syracuseStep d₀
  let ok1 :=
    if d₀ ≤ 1 || s₀ ≤ 1 || 2 < baseDigitWeight B s₀ then true
    else
      let g0 := baseGapsOf B 4 s₀
      decide (tree.get (keyB2b B 4 g0.1 g0.2) < tree.get (keyB2b B 4 d₀ []))
  let ok13 := checkRange 1 (B - 1) fun d₁ =>
    let chkG (g : ℕ) :=
      let x := d₀ + B ^ g * d₁
      let y := syracuseStep x
      if y ≤ 1 || 2 < baseDigitWeight B y then true
      else
        let gy := baseGapsOf B 4 y
        decide (tree.get (keyB2b B 4 gy.1 gy.2) < tree.get (keyB2b B 4 d₀ [(g, d₁)]))
    chkG 1 && chkG 2 && chkG 3
  let ok4 :=
    if 1 < baseDigitWeight B s₀ then true
    else
      let v := syracuseVal d₀
      let q := v / b
      let r := v % b
      let uShift := if r = 0 then q else q + 1
      let S := if r = 0 then 1 else 2 ^ (b - r)
      let g0 := baseGapsOf B 4 s₀
      let top0 := baseTopDigit B s₀
      checkRange 1 (B - 1) fun d₁ =>
        let u := S * (3 * d₁)
        if 1 < baseDigitWeight B u then true
        else
          let botZ := baseVal B u
          let stripZ := stripBase B u
          let lo_g := min 4 (4 + botZ - (top0 + uShift))
          let rSrc := tree.get (keyB2b B 4 d₀ [(4, d₁)])
          checkRange lo_g 4 fun ng =>
            decide (tree.get (keyB2b B 4 g0.1 [(ng, stripZ)]) < rSrc)
  ok1 && ok13 && ok4

private theorem checkB2bTwoDigit_sound {b : ℕ} {tree : RankBst}
    (hb : 2 ≤ b)
    (hrows : ∀ j, j < 2 ^ (b - 1) → checkB2bTwoDigitRow b tree j = true) :
    ∀ d₀ ps x, (1 ≤ d₀ ∧ d₀ < 2 ^ b) → d₀ % 2 = 1 →
      (∀ p ∈ ps, 1 ≤ p.1 ∧ p.1 ≤ 4 ∧ 1 ≤ p.2 ∧ p.2 < 2 ^ b) →
      ps.length + 1 ≤ 2 → BaseRealizes (2 ^ b) 4 d₀ ps x →
      1 < x → 1 < syracuseStep x → baseDigitWeight (2 ^ b) (syracuseStep x) ≤ 2 →
      ∃ d₀' ps', BaseRealizes (2 ^ b) 4 d₀' ps' (syracuseStep x) ∧
        (1 ≤ d₀' ∧ d₀' < 2 ^ b) ∧ d₀' % 2 = 1 ∧
        (∀ p ∈ ps', 1 ≤ p.1 ∧ p.1 ≤ 4 ∧ 1 ≤ p.2 ∧ p.2 < 2 ^ b) ∧
        ps'.length + 1 ≤ 2 ∧
        tree.get (keyB2b (2 ^ b) 4 d₀' ps') < tree.get (keyB2b (2 ^ b) 4 d₀ ps) := by
  set B := 2 ^ b
  have hB4 : 4 ≤ B := by have := Nat.pow_le_pow_right (by decide : 0 < 2) hb; simpa using this
  have hB2 : 2 ≤ B := by omega
  have hB_even : B % 2 = 0 := by
    obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ b by omega)
    simp only [B, pow_add, pow_one]; omega
  intro d₀ ps x hd₀ hd₀_odd hps hlen hreal hx_gt hsx_gt hdw_sx
  have hj_lt : d₀ / 2 < 2 ^ (b - 1) := by
    have hBsplit : B = 2 * 2 ^ (b - 1) := by
      change 2 ^ b = 2 * 2 ^ (b - 1)
      conv_lhs => rw [show b = (b - 1) + 1 by omega]
      rw [pow_succ']
    omega
  have hd0_eq : 2 * (d₀ / 2) + 1 = d₀ := by omega
  have hrow := hrows (d₀ / 2) hj_lt
  unfold checkB2bTwoDigitRow at hrow
  dsimp only at hrow
  rw [show (2 : ℕ) ^ b = B from rfl] at hrow
  simp only [hd0_eq, Bool.and_eq_true] at hrow
  obtain ⟨⟨hok1, hok13⟩, hok4⟩ := hrow
  have hsx_mB : syracuseStep x % B ≠ 0 := by
    intro h0; have := Nat.div_add_mod (syracuseStep x) B; rw [h0, add_zero] at this
    have : (B * (syracuseStep x / B)) % 2 = 0 := by rw [Nat.mul_mod, hB_even]; simp
    have := syracuseStep_mod_two x; omega
  cases ps with
  | nil =>
    have hx_eq : x = d₀ := baseRealizes_no_cap (fun _ hm => by simp at hm) hreal
    rw [hx_eq] at hx_gt hsx_gt hdw_sx hsx_mB
    have hnot : (decide (d₀ ≤ 1) || decide (syracuseStep d₀ ≤ 1) ||
        decide (2 < baseDigitWeight B (syracuseStep d₀))) = false := by
      simp [show ¬ d₀ ≤ 1 by omega, show ¬ syracuseStep d₀ ≤ 1 by omega,
            show ¬ 2 < baseDigitWeight B (syracuseStep d₀) by omega]
    simp only [hnot, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hok1
    obtain ⟨hd', hr', hps'⟩ := baseGapsOf_sound hB2 (C := 4) (by decide) (syracuseStep_pos d₀) hsx_mB
    have hd'_odd : (baseGapsOf B 4 (syracuseStep d₀)).1 % 2 = 1 := by
      have hm := (baseRealizes_props hB2 hr').2.2.1
      have h1 := Nat.div_add_mod (syracuseStep d₀) B
      have : (B * (syracuseStep d₀ / B)) % 2 = 0 := by rw [Nat.mul_mod, hB_even]; simp
      have := syracuseStep_mod_two d₀; omega
    have hlen' : (baseGapsOf B 4 (syracuseStep d₀)).2.length + 1 ≤ 2 := by
      have := (baseRealizes_props hB2 hr').2.2.2.1; omega
    rw [← hx_eq] at hr' hd' hd'_odd hps' hlen'
    have hok1' : tree.get (keyB2b B 4 (baseGapsOf B 4 (syracuseStep x)).1 (baseGapsOf B 4 (syracuseStep x)).2) <
        tree.get (keyB2b B 4 d₀ []) := by rwa [hx_eq]
    exact ⟨_, _, hr', hd', hd'_odd, hps', hlen', hok1'⟩
  | cons q tl =>
    cases tl with
    | cons _ _ => simp at hlen
    | nil =>
      rcases q with ⟨g, d₁⟩
      have hq := hps (g, d₁) (List.mem_cons_self ..)
      have hg_cases : g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 := by omega
      rcases hg_cases with rfl | rfl | rfl | rfl
      · -- g = 1, 2, 3 exact direct check
        have hx_eq : x = d₀ + B ^ 1 * d₁ := baseRealizes_no_cap (by intro p hp; simp at hp; subst hp; omega) hreal
        have hd1_ck := checkRange_sound hok13 hq.2.2.1 (by omega)
        simp only [Bool.and_eq_true] at hd1_ck
        have hg1 := hd1_ck.1.1
        rw [← hx_eq] at hg1
        have hnot : (decide (syracuseStep x ≤ 1) || decide (2 < baseDigitWeight B (syracuseStep x))) = false := by
          simp [show ¬ syracuseStep x ≤ 1 by omega, show ¬ 2 < baseDigitWeight B (syracuseStep x) by omega]
        simp only [hnot, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hg1
        obtain ⟨hd', hr', hps'⟩ := baseGapsOf_sound hB2 (C := 4) (by decide) (syracuseStep_pos x) hsx_mB
        have hd'_odd : (baseGapsOf B 4 (syracuseStep x)).1 % 2 = 1 := by
          have hm := (baseRealizes_props hB2 hr').2.2.1
          have h1 := Nat.div_add_mod (syracuseStep x) B
          have : (B * (syracuseStep x / B)) % 2 = 0 := by rw [Nat.mul_mod, hB_even]; simp
          have := syracuseStep_mod_two x; omega
        have hlen' : (baseGapsOf B 4 (syracuseStep x)).2.length + 1 ≤ 2 := by
          have := (baseRealizes_props hB2 hr').2.2.2.1; omega
        exact ⟨_, _, hr', hd', hd'_odd, hps', hlen', hg1⟩
      · have hx_eq : x = d₀ + B ^ 2 * d₁ := baseRealizes_no_cap (by intro p hp; simp at hp; subst hp; omega) hreal
        have hd1_ck := checkRange_sound hok13 hq.2.2.1 (by omega)
        simp only [Bool.and_eq_true] at hd1_ck
        have hg2 := hd1_ck.1.2
        rw [← hx_eq] at hg2
        have hnot : (decide (syracuseStep x ≤ 1) || decide (2 < baseDigitWeight B (syracuseStep x))) = false := by
          simp [show ¬ syracuseStep x ≤ 1 by omega, show ¬ 2 < baseDigitWeight B (syracuseStep x) by omega]
        simp only [hnot, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hg2
        obtain ⟨hd', hr', hps'⟩ := baseGapsOf_sound hB2 (C := 4) (by decide) (syracuseStep_pos x) hsx_mB
        have hd'_odd : (baseGapsOf B 4 (syracuseStep x)).1 % 2 = 1 := by
          have hm := (baseRealizes_props hB2 hr').2.2.1
          have h1 := Nat.div_add_mod (syracuseStep x) B
          have : (B * (syracuseStep x / B)) % 2 = 0 := by rw [Nat.mul_mod, hB_even]; simp
          have := syracuseStep_mod_two x; omega
        have hlen' : (baseGapsOf B 4 (syracuseStep x)).2.length + 1 ≤ 2 := by
          have := (baseRealizes_props hB2 hr').2.2.2.1; omega
        exact ⟨_, _, hr', hd', hd'_odd, hps', hlen', hg2⟩
      · have hx_eq : x = d₀ + B ^ 3 * d₁ := baseRealizes_no_cap (by intro p hp; simp at hp; subst hp; omega) hreal
        have hd1_ck := checkRange_sound hok13 hq.2.2.1 (by omega)
        simp only [Bool.and_eq_true] at hd1_ck
        have hg3 := hd1_ck.2
        rw [← hx_eq] at hg3
        have hnot : (decide (syracuseStep x ≤ 1) || decide (2 < baseDigitWeight B (syracuseStep x))) = false := by
          simp [show ¬ syracuseStep x ≤ 1 by omega, show ¬ 2 < baseDigitWeight B (syracuseStep x) by omega]
        simp only [hnot, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hg3
        obtain ⟨hd', hr', hps'⟩ := baseGapsOf_sound hB2 (C := 4) (by decide) (syracuseStep_pos x) hsx_mB
        have hd'_odd : (baseGapsOf B 4 (syracuseStep x)).1 % 2 = 1 := by
          have hm := (baseRealizes_props hB2 hr').2.2.1
          have h1 := Nat.div_add_mod (syracuseStep x) B
          have : (B * (syracuseStep x / B)) % 2 = 0 := by rw [Nat.mul_mod, hB_even]; simp
          have := syracuseStep_mod_two x; omega
        have hlen' : (baseGapsOf B 4 (syracuseStep x)).2.length + 1 ≤ 2 := by
          have := (baseRealizes_props hB2 hr').2.2.2.1; omega
        exact ⟨_, _, hr', hd', hd'_odd, hps', hlen', hg3⟩
      · -- g = 4: universal carry-isolated chunk theorem!
        have hreal' : BaseRealizes B 4 d₀ ([] ++ (4, d₁) :: []) x := hreal
        obtain ⟨htop_b, z, hz, hdw_eq, hcat⟩ :=
          b2b_syr_carry_isolation hb hd₀ hd₀_odd (fun _ hm => by simp at hm) hreal'
        have hz_eq : z = d₁ := baseRealizes_no_cap (fun _ hm => by simp at hm) hz
        simp only [baseChunkVal, baseChunkTop, Nat.add_zero] at htop_b hdw_eq hcat
        rw [hz_eq] at hdw_eq
        set v := syracuseVal d₀
        set r := v % b
        set S := if r = 0 then 1 else 2 ^ (b - r)
        have hS_pos : 0 < S := by unfold S; split_ifs <;> [decide; exact Nat.two_pow_pos _]
        have hu_pos : 0 < S * (3 * d₁) := Nat.mul_pos hS_pos (by omega)
        have hdw0_pos : 1 ≤ baseDigitWeight B (syracuseStep d₀) := baseDigitWeight_pos hB2 (syracuseStep_pos d₀)
        have hdwu_pos : 1 ≤ baseDigitWeight B (S * (3 * d₁)) := baseDigitWeight_pos hB2 hu_pos
        change baseDigitWeight B (syracuseStep x) = baseDigitWeight B (syracuseStep d₀) + baseDigitWeight B (S * (3 * d₁)) at hdw_eq
        have hdw0_1 : baseDigitWeight B (syracuseStep d₀) = 1 := by omega
        have hdwu_1 : baseDigitWeight B (S * (3 * d₁)) = 1 := by omega
        simp only [show ¬ 1 < baseDigitWeight B (syracuseStep d₀) by omega, ↓reduceIte] at hok4
        have hok_d1 := checkRange_sound hok4 hq.2.2.1 (by omega)
        simp only [show ¬ 1 < baseDigitWeight B (S * (3 * d₁)) by omega, ↓reduceIte] at hok_d1
        -- Since baseDigitWeight B (S * (3 * d₁)) = 1 and stripBase is B-stripped, stripBase < B!
        have hstrip_pos : 0 < stripBase B (S * (3 * d₁)) := by
          have hf := baseVal_mul_stripBase hB2 (S * (3 * d₁))
          by_contra h0; have : stripBase B (S * (3 * d₁)) = 0 := by omega
          rw [this, mul_zero] at hf; omega
        have hstrip_mB : stripBase B (S * (3 * d₁)) % B ≠ 0 := stripBase_mod_ne_zero hB2 hu_pos
        have hstrip_dw : baseDigitWeight B (stripBase B (S * (3 * d₁))) = 1 := by
          have hf := baseVal_mul_stripBase hB2 (S * (3 * d₁))
          rw [← baseDigitWeight_mul_pow hB2 (baseVal B (S * (3 * d₁))), hf]; exact hdwu_1
        have hstrip_lt : stripBase B (S * (3 * d₁)) < B := by
          by_contra hge
          rw [baseDigitWeight_rec hB2] at hstrip_dw
          simp only [hstrip_mB, ↓reduceIte] at hstrip_dw
          have hdp : 0 < stripBase B (S * (3 * d₁)) / B := Nat.div_pos (by omega) (by omega)
          have := baseDigitWeight_pos hB2 hdp; omega
        have hzr : BaseRealizes B 4 (stripBase B (S * (3 * d₁))) [] (stripBase B (S * (3 * z))) := by
          rw [hz_eq]; exact BaseRealizes.single _ ⟨hstrip_pos, hstrip_lt⟩
        obtain ⟨hlo_pos, ng, hng_lo, hng_hi, hreal_out⟩ := hcat _ _ hzr
        rw [hz_eq] at hng_lo hlo_pos
        -- Also baseGapsOf B 4 (syracuseStep d₀) has .2 = [] since baseDigitWeight = 1!
        have hs0_mB : syracuseStep d₀ % B ≠ 0 := by
          intro h0; have := Nat.div_add_mod (syracuseStep d₀) B; rw [h0, add_zero] at this
          have : (B * (syracuseStep d₀ / B)) % 2 = 0 := by rw [Nat.mul_mod, hB_even]; simp
          have := syracuseStep_mod_two d₀; omega
        obtain ⟨hd0', hr0', _⟩ := baseGapsOf_sound hB2 (C := 4) (by decide) (syracuseStep_pos d₀) hs0_mB
        have hg0_nil : (baseGapsOf B 4 (syracuseStep d₀)).2 = [] := by
          have hl := (baseRealizes_props hB2 hr0').2.2.2.1
          cases h2 : (baseGapsOf B 4 (syracuseStep d₀)).2 with
          | nil => rfl
          | cons _ _ => rw [h2] at hl; simp at hl; omega
        rw [hg0_nil, List.nil_append] at hreal_out
        have hrank := checkRange_sound hok_d1 hng_lo hng_hi
        rw [decide_eq_true_eq] at hrank
        have hd0'_odd : (baseGapsOf B 4 (syracuseStep d₀)).1 % 2 = 1 := by
          have hm := (baseRealizes_props hB2 hr0').2.2.1
          have h1 := Nat.div_add_mod (syracuseStep d₀) B
          have : (B * (syracuseStep d₀ / B)) % 2 = 0 := by rw [Nat.mul_mod, hB_even]; simp
          have := syracuseStep_mod_two d₀; omega
        refine ⟨_, [(ng, stripBase B (S * (3 * d₁)))], hreal_out, hd0', hd0'_odd, ?_, by simp, hrank⟩
        intro p hp; simp at hp; subst hp
        exact ⟨by omega, hng_hi, hstrip_pos, hstrip_lt⟩

-- === Sub-Engine 1B: Universal Base-`2^b` Multi-Digit Verifier (`s₄ ≤ 4, s₈ ≤ 3`, `C = 4`) ===

private structure B2bRawChunk where
  d0 : ℕ
  ps : List (ℕ × ℕ)
  w : ℕ
  val : ℕ
  top : ℕ

private structure B2bUpInfo where
  d0 : ℕ
  ps : List (ℕ × ℕ)
  w : ℕ
  wOut : ℕ
  bot : ℕ
  topOut : ℕ
  topIn : ℕ
  outD0 : ℕ
  outPs : List (ℕ × ℕ)

private def b2bUpEq (a b : B2bUpInfo) : Bool :=
  a.d0 == b.d0 && a.ps == b.ps && a.w == b.w && a.wOut == b.wOut &&
  a.bot == b.bot && a.topOut == b.topOut && a.topIn == b.topIn &&
  a.outD0 == b.outD0 && a.outPs == b.outPs

private theorem b2bUpEq_sound {a b : B2bUpInfo} (h : b2bUpEq a b = true) : a = b := by
  cases a; cases b
  simp only [b2bUpEq, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  rfl

private inductive B2bUpBst
  | E : B2bUpBst
  | L : ℕ → B2bUpInfo → B2bUpBst
  | N : ℕ → B2bUpInfo → B2bUpBst → B2bUpBst → B2bUpBst

private def B2bUpBst.all (p : B2bUpInfo → Bool) : B2bUpBst → Bool
  | .E => true
  | .L _ u => p u
  | .N _ u l r => p u && l.all p && r.all p

private def B2bUpBst.has (k : ℕ) (u : B2bUpInfo) : B2bUpBst → Bool
  | .E => false
  | .L k0 v => if k == k0 then b2bUpEq u v else false
  | .N k0 v l r =>
    if k == k0 then b2bUpEq u v
    else if k < k0 then l.has k u
    else r.has k u

private theorem B2bUpBst.all_of_has {t : B2bUpBst} {p : B2bUpInfo → Bool} {k : ℕ} {u : B2bUpInfo}
    (hall : t.all p = true) (hhas : t.has k u = true) : p u = true := by
  induction t with
  | E => simp [B2bUpBst.has] at hhas
  | L k0 v =>
    simp only [B2bUpBst.has] at hhas; split_ifs at hhas
    rw [b2bUpEq_sound hhas]; exact hall
  | N k0 v l r ihl ihr =>
    simp only [B2bUpBst.all, Bool.and_eq_true] at hall
    simp only [B2bUpBst.has] at hhas; split_ifs at hhas
    · rw [b2bUpEq_sound hhas]; exact hall.1.1
    · exact ihl hall.1.2 hhas
    · exact ihr hall.2 hhas

private theorem baseChunk_snoc (B d₀ g d₁ : ℕ) (ps : List (ℕ × ℕ)) :
    baseChunkVal B d₀ (ps ++ [(g, d₁)]) = baseChunkVal B d₀ ps + B ^ (baseChunkTop ps + g) * d₁ ∧
    baseChunkTop (ps ++ [(g, d₁)]) = baseChunkTop ps + g := by
  induction ps generalizing d₀ with
  | nil => simp [baseChunkVal, baseChunkTop]
  | cons q tl ih =>
    rcases q with ⟨g₀, dm⟩
    obtain ⟨h1, h2⟩ := ih dm
    simp only [List.cons_append, baseChunkVal, baseChunkTop, h1, h2]
    refine ⟨?_, by omega⟩
    rw [show g₀ + baseChunkTop tl + g = g₀ + (baseChunkTop tl + g) by omega, pow_add]; ring

/-- Zero-duplication top-down enumerator over Base-`B` chunks with gaps in `1..3` and extra length `≤ rem`. -/
private def b2bAllFrom (B : ℕ) (f : B2bRawChunk → Bool) (d₀ : ℕ) :
    ℕ → List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, ps, w, val, top, _ => f ⟨d₀, ps, w, val, top⟩
  | rem + 1, ps, w, val, top, pB =>
    let go (g m : ℕ) :=
      let pB' := pB * m
      checkRange 1 (B - 1) fun d₁ =>
        b2bAllFrom B f d₀ rem (ps ++ [(g, d₁)]) (w + 1) (val + pB' * d₁) (top + g) pB'
    f ⟨d₀, ps, w, val, top⟩ && go 1 B && go 2 (B * B) && go 3 (B * B * B)

private theorem b2bAllFrom_sound {B : ℕ} {f : B2bRawChunk → Bool} {d₀ : ℕ} :
    ∀ (suf : List (ℕ × ℕ)) (rem : ℕ) (ps : List (ℕ × ℕ)),
      (∀ p ∈ suf, 1 ≤ p.1 ∧ p.1 < 4 ∧ 1 ≤ p.2 ∧ p.2 < B) →
      suf.length ≤ rem →
      b2bAllFrom B f d₀ rem ps (ps.length + 1) (baseChunkVal B d₀ ps) (baseChunkTop ps) (B ^ baseChunkTop ps) = true →
      f ⟨d₀, ps ++ suf, (ps ++ suf).length + 1, baseChunkVal B d₀ (ps ++ suf), baseChunkTop (ps ++ suf)⟩ = true := by
  intro suf
  induction suf with
  | nil =>
    intro rem ps _ _ h
    simp only [List.append_nil]
    cases rem with
    | zero => exact h
    | succ r => simp only [b2bAllFrom, Bool.and_eq_true] at h; exact h.1.1.1
  | cons q rest ih =>
    intro rem ps hsuf hle h
    rcases q with ⟨g, d₁⟩
    cases rem with
    | zero => simp at hle
    | succ r =>
      have hq := hsuf (g, d₁) (List.mem_cons_self ..)
      have hrest_v := fun u hu => hsuf u (List.mem_cons_of_mem _ hu)
      have hcat : ps ++ (g, d₁) :: rest = (ps ++ [(g, d₁)]) ++ rest := by simp [List.append_assoc]
      obtain ⟨hv_snoc, ht_snoc⟩ := baseChunk_snoc B d₀ g d₁ ps
      simp only [b2bAllFrom, Bool.and_eq_true] at h
      rw [hcat]
      have hsub : ∀ m, B ^ g = m →
          checkRange 1 (B - 1) (fun d =>
            b2bAllFrom B f d₀ r (ps ++ [(g, d)]) (ps.length + 1 + 1)
              (baseChunkVal B d₀ ps + B ^ baseChunkTop ps * m * d) (baseChunkTop ps + g)
              (B ^ baseChunkTop ps * m)) = true →
          f ⟨d₀, (ps ++ [(g, d₁)]) ++ rest, ((ps ++ [(g, d₁)]) ++ rest).length + 1,
            baseChunkVal B d₀ ((ps ++ [(g, d₁)]) ++ rest),
            baseChunkTop ((ps ++ [(g, d₁)]) ++ rest)⟩ = true := by
        intro m hm hchk
        have hstep := checkRange_sound hchk hq.2.2.1 (by omega)
        have hgoal := ih r (ps ++ [(g, d₁)]) hrest_v (by simpa using hle)
        rw [List.length_append, List.length_singleton, hv_snoc, ht_snoc, pow_add, hm] at hgoal
        exact hgoal hstep
      have hg_cases : g = 1 ∨ g = 2 ∨ g = 3 := by omega
      rcases hg_cases with rfl | rfl | rfl
      · exact hsub B (by rw [pow_one]) h.1.1.2
      · exact hsub (B * B) (by rw [sq]) h.1.2
      · exact hsub (B * B * B) (by rw [pow_succ, sq]) h.2

private theorem b2bAllChunks_sound {B : ℕ} {f : B2bRawChunk → Bool} {d₀ rem : ℕ} {c : List (ℕ × ℕ)}
    (hc : ∀ p ∈ c, 1 ≤ p.1 ∧ p.1 < 4 ∧ 1 ≤ p.2 ∧ p.2 < B) (hle : c.length ≤ rem)
    (h : b2bAllFrom B f d₀ rem [] 1 d₀ 0 1 = true) :
    f ⟨d₀, c, c.length + 1, baseChunkVal B d₀ c, baseChunkTop c⟩ = true := by
  simpa [baseChunkVal, baseChunkTop] using b2bAllFrom_sound c rem [] hc hle h

private def b2bMakeUpInfo (b W_max r : ℕ) (raw : B2bRawChunk) : Option B2bUpInfo :=
  let B := 2 ^ b
  let S := if r = 0 then 1 else 2 ^ (b - r)
  let u := S * (3 * raw.val)
  let wo := baseDigitWeight B u
  if wo < W_max then
    let bot := baseVal B u
    let st := stripBase B u
    let g := baseGapsOf B 4 st
    some ⟨raw.d0, raw.ps, raw.w, wo, bot, baseTopDigit B u, raw.top, g.1, g.2⟩
  else none

private def b2bCheckUpIn (b W_max r : ℕ) (ups : B2bUpBst) (raw : B2bRawChunk) : Bool :=
  match b2bMakeUpInfo b W_max r raw with
  | none => true
  | some u => ups.has (keyB2b (2 ^ b) 4 u.d0 u.ps) u

/-- Single-pass multi-chunk Base-`2^b` verifier (`W_max ∈ {3, 4}`, `C = 4`). -/
private def checkB2bMultiBot (b W_max : ℕ) (tree : RankBst) (upsOf : ℕ → B2bUpBst)
    (checkR4 : Bool) (raw : B2bRawChunk) : Bool :=
  let B := 2 ^ b
  let sA := syracuseStep raw.val
  let w0 := baseDigitWeight B sA
  if W_max < w0 then true
  else
    let g0 := baseGapsOf B 4 sA
    let ok1 :=
      if raw.val ≤ 1 || sA ≤ 1 then true
      else decide (tree.get (keyB2b B 4 g0.1 g0.2) < tree.get (keyB2b B 4 raw.d0 raw.ps))
    let v := syracuseVal raw.val
    let q := v / b
    let r := v % b
    let uShift := if r = 0 then q else q + 1
    let top0 := baseTopDigit B sA
    let ups := upsOf r
    let ok2 :=
      if W_max ≤ raw.w || W_max ≤ w0 then true
      else ups.all fun u =>
        if W_max < raw.w + u.w || W_max < w0 + u.wOut then true
        else
          let rSrc := tree.get (keyB2b B 4 raw.d0 (raw.ps ++ (4, u.d0) :: u.ps))
          let lo1 := min 4 (4 + raw.top + u.bot - (top0 + uShift))
          checkRange lo1 4 fun ng1 =>
            decide (tree.get (keyB2b B 4 g0.1 (g0.2 ++ (ng1, u.outD0) :: u.outPs)) < rSrc)
    let ok3 :=
      if W_max - 1 ≤ raw.w || W_max - 1 ≤ w0 then true
      else ups.all fun u1 =>
        if W_max ≤ raw.w + u1.w || W_max ≤ w0 + u1.wOut then true
        else ups.all fun u2 =>
          if W_max < raw.w + u1.w + u2.w || W_max < w0 + u1.wOut + u2.wOut then true
          else
            let rSrc := tree.get (keyB2b B 4 raw.d0
              (raw.ps ++ (4, u1.d0) :: u1.ps ++ (4, u2.d0) :: u2.ps))
            let lo1 := min 4 (4 + raw.top + u1.bot - (top0 + uShift))
            let lo2 := min 4 (4 + u1.topIn + u2.bot - u1.topOut)
            checkRange lo1 4 fun ng1 =>
              checkRange lo2 4 fun ng2 =>
                decide (tree.get (keyB2b B 4 g0.1
                  (g0.2 ++ (ng1, u1.outD0) :: u1.outPs ++ (ng2, u2.outD0) :: u2.outPs)) < rSrc)
    let ok4 :=
      if !checkR4 then true
      else if W_max - 2 ≤ raw.w || W_max - 2 ≤ w0 then true
      else ups.all fun u1 =>
        if W_max - 1 ≤ raw.w + u1.w || W_max - 1 ≤ w0 + u1.wOut then true
        else ups.all fun u2 =>
          if W_max ≤ raw.w + u1.w + u2.w || W_max ≤ w0 + u1.wOut + u2.wOut then true
          else ups.all fun u3 =>
            if W_max < raw.w + u1.w + u2.w + u3.w || W_max < w0 + u1.wOut + u2.wOut + u3.wOut then true
            else
              let rSrc := tree.get (keyB2b B 4 raw.d0
                (raw.ps ++ (4, u1.d0) :: u1.ps ++ (4, u2.d0) :: u2.ps ++ (4, u3.d0) :: u3.ps))
              let lo1 := min 4 (4 + raw.top + u1.bot - (top0 + uShift))
              let lo2 := min 4 (4 + u1.topIn + u2.bot - u1.topOut)
              let lo3 := min 4 (4 + u2.topIn + u3.bot - u2.topOut)
              checkRange lo1 4 fun ng1 =>
                checkRange lo2 4 fun ng2 =>
                  checkRange lo3 4 fun ng3 =>
                    decide (tree.get (keyB2b B 4 g0.1
                      (g0.2 ++ (ng1, u1.outD0) :: u1.outPs ++
                        (ng2, u2.outD0) :: u2.outPs ++ (ng3, u3.outD0) :: u3.outPs)) < rSrc)
    ok1 && ok2 && ok3 && ok4

private theorem b2b_has_up {b W_max r d : ℕ} {ups : B2bUpBst} {c : List (ℕ × ℕ)}
    (hups : ∀ d', 1 ≤ d' → d' < 2 ^ b →
      b2bAllFrom (2 ^ b) (b2bCheckUpIn b W_max r ups) d' (W_max - 2) [] 1 d' 0 1 = true)
    (hd : 1 ≤ d ∧ d < 2 ^ b) (hc : ∀ p ∈ c, 1 ≤ p.1 ∧ p.1 < 4 ∧ 1 ≤ p.2 ∧ p.2 < 2 ^ b)
    (hlen : c.length ≤ W_max - 2)
    (hwo : baseDigitWeight (2 ^ b) ((if r = 0 then 1 else 2 ^ (b - r)) * (3 * baseChunkVal (2 ^ b) d c)) < W_max) :
    let B := 2 ^ b
    let S := if r = 0 then 1 else 2 ^ (b - r)
    let u := S * (3 * baseChunkVal B d c)
    ups.has (keyB2b B 4 d c)
      ⟨d, c, c.length + 1, baseDigitWeight B u, baseVal B u, baseTopDigit B u, baseChunkTop c,
        (baseGapsOf B 4 (stripBase B u)).1, (baseGapsOf B 4 (stripBase B u)).2⟩ = true := by
  have hck := b2bAllChunks_sound hc hlen (hups d hd.1 hd.2)
  unfold b2bCheckUpIn b2bMakeUpInfo at hck
  dsimp only at hck ⊢
  simp only [hwo, ↓reduceIte] at hck
  exact hck

/-- Unified soundness theorem for `checkB2bMultiBot` (`W_max = 3` for `Base-8` & `W_max = 4` for `Base-4`). -/
private theorem checkB2bMulti_sound {b W_max : ℕ} {tree : RankBst} {upsOf : ℕ → B2bUpBst}
    {checkR4 : Bool}
    (hb : 2 ≤ b) (hW_cap : W_max = 3 ∨ (W_max = 4 ∧ checkR4 = true))
    (hups : ∀ r < b, ∀ d, 1 ≤ d → d < 2 ^ b →
      b2bAllFrom (2 ^ b) (b2bCheckUpIn b W_max r (upsOf r)) d (W_max - 2) [] 1 d 0 1 = true)
    (hbots : ∀ j, j < 2 ^ (b - 1) →
      b2bAllFrom (2 ^ b) (checkB2bMultiBot b W_max tree upsOf checkR4) (2 * j + 1) (W_max - 1)
        [] 1 (2 * j + 1) 0 1 = true) :
    ∀ d₀ ps x, (1 ≤ d₀ ∧ d₀ < 2 ^ b) → d₀ % 2 = 1 →
      (∀ p ∈ ps, 1 ≤ p.1 ∧ p.1 ≤ 4 ∧ 1 ≤ p.2 ∧ p.2 < 2 ^ b) →
      ps.length + 1 ≤ W_max → BaseRealizes (2 ^ b) 4 d₀ ps x →
      1 < x → 1 < syracuseStep x → baseDigitWeight (2 ^ b) (syracuseStep x) ≤ W_max →
      ∃ d₀' ps', BaseRealizes (2 ^ b) 4 d₀' ps' (syracuseStep x) ∧
        (1 ≤ d₀' ∧ d₀' < 2 ^ b) ∧ d₀' % 2 = 1 ∧
        (∀ p ∈ ps', 1 ≤ p.1 ∧ p.1 ≤ 4 ∧ 1 ≤ p.2 ∧ p.2 < 2 ^ b) ∧
        ps'.length + 1 ≤ W_max ∧
        tree.get (keyB2b (2 ^ b) 4 d₀' ps') < tree.get (keyB2b (2 ^ b) 4 d₀ ps) := by
  set B := 2 ^ b
  have hB4 : 4 ≤ B := by have := Nat.pow_le_pow_right (by decide : 0 < 2) hb; simpa using this
  have hB2 : 2 ≤ B := by omega
  have hB_even : B % 2 = 0 := by
    obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ b by omega)
    simp only [B, pow_add, pow_one]; omega
  intro d₀ ps x hd₀ hd₀_odd hps hlen hreal hx_gt hsx_gt hdw_sx
  have hj_lt : d₀ / 2 < 2 ^ (b - 1) := by
    have hBsplit : B = 2 * 2 ^ (b - 1) := by
      change 2 ^ b = 2 * 2 ^ (b - 1)
      conv_lhs => rw [show b = (b - 1) + 1 by omega]
      rw [pow_succ']
    omega
  have hd0_eq : 2 * (d₀ / 2) + 1 = d₀ := by omega
  have hbot_all : b2bAllFrom B (checkB2bMultiBot b W_max tree upsOf checkR4) d₀ (W_max - 1) [] 1 d₀ 0 1 = true := by
    have := hbots (d₀ / 2) hj_lt; rwa [hd0_eq] at this
  have hsp0 := baseSplitFirst_spec hps
  dsimp only at hsp0
  cases h0 : (baseSplitFirst 4 ps).2 with
  | none =>
    rw [h0] at hsp0
    set c₀ := (baseSplitFirst 4 ps).1
    have hps_eq : ps = c₀ := hsp0.2
    rw [hps_eq] at hreal hlen
    have hx_eq : x = baseChunkVal B d₀ c₀ := baseRealizes_no_cap hsp0.1 hreal
    have hcb := b2bAllChunks_sound hsp0.1 (by omega) hbot_all
    unfold checkB2bMultiBot at hcb
    dsimp only at hcb
    rw [show (2 : ℕ) ^ b = B from rfl, ← hx_eq] at hcb
    simp only [show ¬ W_max < baseDigitWeight B (syracuseStep x) by omega, ↓reduceIte,
      Bool.and_eq_true] at hcb
    have h1 := hcb.1.1.1
    have hnot : (decide (x ≤ 1) || decide (syracuseStep x ≤ 1)) = false := by
      simp [show ¬ x ≤ 1 by omega, show ¬ syracuseStep x ≤ 1 by omega]
    simp only [hnot, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h1
    have hsx_mB : syracuseStep x % B ≠ 0 := by
      intro h0; have := Nat.div_add_mod (syracuseStep x) B; rw [h0, add_zero] at this
      have : (B * (syracuseStep x / B)) % 2 = 0 := by rw [Nat.mul_mod, hB_even]; simp
      have := syracuseStep_mod_two x; omega
    obtain ⟨hd', hr', hps'⟩ := baseGapsOf_sound hB2 (C := 4) (by decide) (syracuseStep_pos x) hsx_mB
    have hd'_odd : (baseGapsOf B 4 (syracuseStep x)).1 % 2 = 1 := by
      have hm := (baseRealizes_props hB2 hr').2.2.1
      have h1 := Nat.div_add_mod (syracuseStep x) B
      have : (B * (syracuseStep x / B)) % 2 = 0 := by rw [Nat.mul_mod, hB_even]; simp
      have := syracuseStep_mod_two x; omega
    have hlen' : (baseGapsOf B 4 (syracuseStep x)).2.length + 1 ≤ W_max := by
      have := (baseRealizes_props hB2 hr').2.2.2.1; omega
    exact ⟨_, _, hr', hd', hd'_odd, hps', hlen', by rwa [hps_eq]⟩
  | some dr1 =>
    rcases dr1 with ⟨d₁, r1⟩
    rw [h0] at hsp0
    set c₀ := (baseSplitFirst 4 ps).1
    obtain ⟨hps_eq, hd₁, hr1_valid⟩ := hsp0.2
    rw [hps_eq] at hreal hlen
    obtain ⟨htop_b, z1, hz1, hdw_eq1, hcat1⟩ :=
      b2b_syr_carry_isolation hb hd₀ hd₀_odd hsp0.1 hreal
    set A₀ := baseChunkVal B d₀ c₀
    set v := syracuseVal A₀
    set r := v % b
    set S := if r = 0 then 1 else 2 ^ (b - r)
    have hr_lt : r < b := Nat.mod_lt v (by omega)
    have hS_pos : 0 < S := by unfold S; split_ifs <;> [decide; exact Nat.two_pow_pos _]
    have hs0_mB : syracuseStep A₀ % B ≠ 0 := by
      intro h0; have := Nat.div_add_mod (syracuseStep A₀) B; rw [h0, add_zero] at this
      have : (B * (syracuseStep A₀ / B)) % 2 = 0 := by rw [Nat.mul_mod, hB_even]; simp
      have := syracuseStep_mod_two A₀; omega
    obtain ⟨hd0', hr0', hp0'⟩ := baseGapsOf_sound hB2 (C := 4) (by decide) (syracuseStep_pos A₀) hs0_mB
    have hd0'_odd : (baseGapsOf B 4 (syracuseStep A₀)).1 % 2 = 1 := by
      have hm := (baseRealizes_props hB2 hr0').2.2.1
      have h1 := Nat.div_add_mod (syracuseStep A₀) B
      have : (B * (syracuseStep A₀ / B)) % 2 = 0 := by rw [Nat.mul_mod, hB_even]; simp
      have := syracuseStep_mod_two A₀; omega
    have hdw0_pos : 1 ≤ baseDigitWeight B (syracuseStep A₀) := baseDigitWeight_pos hB2 (syracuseStep_pos A₀)
    have hsp1 := baseSplitFirst_spec hr1_valid
    dsimp only at hsp1
    cases h1 : (baseSplitFirst 4 r1).2 with
    | none =>
      rw [h1] at hsp1
      set c₁ := (baseSplitFirst 4 r1).1
      have hr1_eq : r1 = c₁ := hsp1.2
      rw [hr1_eq] at hz1 hlen
      have hz1_eq : z1 = baseChunkVal B d₁ c₁ := baseRealizes_no_cap hsp1.1 hz1
      rw [hz1_eq] at hdw_eq1
      have hlen2 : c₀.length + 1 + (c₁.length + 1) ≤ W_max := by
        simp only [List.length_append, List.length_cons] at hlen; omega
      have hu1_pos : 0 < S * (3 * baseChunkVal B d₁ c₁) :=
        Nat.mul_pos hS_pos (by have := baseChunkVal_pos (B := B) (show 0 < d₁ by omega) c₁; omega)
      have hdw1_pos : 1 ≤ baseDigitWeight B (S * (3 * baseChunkVal B d₁ c₁)) := baseDigitWeight_pos hB2 hu1_pos
      change baseDigitWeight B (syracuseStep x) = baseDigitWeight B (syracuseStep A₀) + baseDigitWeight B (S * (3 * baseChunkVal B d₁ c₁)) at hdw_eq1
      have hcb := b2bAllChunks_sound hsp0.1 (by omega) hbot_all
      unfold checkB2bMultiBot at hcb
      dsimp only at hcb
      rw [show (2 : ℕ) ^ b = B from rfl, show baseChunkVal B d₀ c₀ = A₀ from rfl] at hcb
      simp only [show ¬ W_max < baseDigitWeight B (syracuseStep A₀) by omega, ↓reduceIte,
        Bool.and_eq_true] at hcb
      have h2 := hcb.1.1.2
      have hskip_b : (decide (W_max ≤ c₀.length + 1) ||
          decide (W_max ≤ baseDigitWeight B (syracuseStep A₀))) = false := by
        simp [show ¬ W_max ≤ c₀.length + 1 by omega,
              show ¬ W_max ≤ baseDigitWeight B (syracuseStep A₀) by omega]
      simp only [hskip_b, Bool.false_eq_true, ↓reduceIte] at h2
      have hu1_has := b2b_has_up (hups r hr_lt) hd₁ hsp1.1 (by omega)
        (by change baseDigitWeight B (S * (3 * baseChunkVal B d₁ c₁)) < W_max; omega)
      dsimp only at hu1_has
      rw [show (2 : ℕ) ^ b = B from rfl, show (if r = 0 then 1 else 2 ^ (b - r)) = S from rfl] at hu1_has
      have h2u := B2bUpBst.all_of_has h2 hu1_has
      have hskip_u : (decide (W_max < c₀.length + 1 + (c₁.length + 1)) ||
          decide (W_max < baseDigitWeight B (syracuseStep A₀) +
            baseDigitWeight B (S * (3 * baseChunkVal B d₁ c₁)))) = false := by
        simp [show ¬ W_max < c₀.length + 1 + (c₁.length + 1) by omega,
              show ¬ W_max < baseDigitWeight B (syracuseStep A₀) +
                baseDigitWeight B (S * (3 * baseChunkVal B d₁ c₁)) by omega]
      simp only [hskip_u, Bool.false_eq_true, ↓reduceIte] at h2u
      have hst1_pos : 0 < stripBase B (S * (3 * baseChunkVal B d₁ c₁)) := by
        have hf := baseVal_mul_stripBase hB2 (S * (3 * baseChunkVal B d₁ c₁))
        by_contra h0; have : stripBase B (S * (3 * baseChunkVal B d₁ c₁)) = 0 := by omega
        rw [this, mul_zero] at hf; omega
      obtain ⟨hd1', hr1', hp1'⟩ := baseGapsOf_sound hB2 (C := 4) (by decide) hst1_pos
        (stripBase_mod_ne_zero hB2 hu1_pos)
      have hr1'_z : BaseRealizes B 4 (baseGapsOf B 4 (stripBase B (S * (3 * baseChunkVal B d₁ c₁)))).1
          (baseGapsOf B 4 (stripBase B (S * (3 * baseChunkVal B d₁ c₁)))).2
          (stripBase B (S * (3 * z1))) := by rw [hz1_eq]; exact hr1'
      obtain ⟨hlo_pos, ng1, hng1_lo, hng1_hi, hreal_out⟩ := hcat1 _ _ hr1'_z
      rw [hz1_eq] at hng1_lo hlo_pos
      have hrank := checkRange_sound h2u hng1_lo hng1_hi
      rw [decide_eq_true_eq] at hrank
      have hvalid' : ∀ p ∈ (baseGapsOf B 4 (syracuseStep A₀)).2 ++
          (ng1, (baseGapsOf B 4 (stripBase B (S * (3 * baseChunkVal B d₁ c₁)))).1) ::
            (baseGapsOf B 4 (stripBase B (S * (3 * baseChunkVal B d₁ c₁)))).2,
          1 ≤ p.1 ∧ p.1 ≤ 4 ∧ 1 ≤ p.2 ∧ p.2 < B := by
        intro p hp; rcases List.mem_append.mp hp with h | h
        · exact hp0' p h
        · rcases List.mem_cons.mp h with rfl | h
          · exact ⟨by omega, hng1_hi, hd1'.1, hd1'.2⟩
          · exact hp1' p h
      have hlen' : ((baseGapsOf B 4 (syracuseStep A₀)).2 ++
          (ng1, (baseGapsOf B 4 (stripBase B (S * (3 * baseChunkVal B d₁ c₁)))).1) ::
            (baseGapsOf B 4 (stripBase B (S * (3 * baseChunkVal B d₁ c₁)))).2).length + 1 ≤ W_max := by
        have := (baseRealizes_props hB2 hreal_out).2.2.2.1
        rw [show (2 : ℕ) ^ b = B from rfl] at this; omega
      exact ⟨_, _, hreal_out, hd0', hd0'_odd, hvalid', hlen', by rwa [hps_eq, hr1_eq]⟩
    | some dr2 =>
      rcases dr2 with ⟨d₂, r2⟩
      rw [h1] at hsp1
      set c₁ := (baseSplitFirst 4 r1).1
      obtain ⟨hr1_eq, hd₂, hr2_valid⟩ := hsp1.2
      rw [hr1_eq] at hz1 hlen
      obtain ⟨htop1, z2, hz2, hdw_eq2, hval_eq1, hcat2⟩ :=
        b2b_shifted_mul3_carry_isolation hb hr_lt hd₁ hsp1.1 hz1
      have hu1_pos : 0 < S * (3 * baseChunkVal B d₁ c₁) :=
        Nat.mul_pos hS_pos (by have := baseChunkVal_pos (B := B) (show 0 < d₁ by omega) c₁; omega)
      have hdw1_pos : 1 ≤ baseDigitWeight B (S * (3 * baseChunkVal B d₁ c₁)) := baseDigitWeight_pos hB2 hu1_pos
      have hst1_pos : 0 < stripBase B (S * (3 * baseChunkVal B d₁ c₁)) := by
        have hf := baseVal_mul_stripBase hB2 (S * (3 * baseChunkVal B d₁ c₁))
        by_contra h0; have : stripBase B (S * (3 * baseChunkVal B d₁ c₁)) = 0 := by omega
        rw [this, mul_zero] at hf; omega
      obtain ⟨hd1', _, hp1'⟩ := baseGapsOf_sound hB2 (C := 4) (by decide) hst1_pos
        (stripBase_mod_ne_zero hB2 hu1_pos)
      have hsp2 := baseSplitFirst_spec hr2_valid
      dsimp only at hsp2
      cases h2 : (baseSplitFirst 4 r2).2 with
      | none =>
        rw [h2] at hsp2
        set c₂ := (baseSplitFirst 4 r2).1
        have hr2_eq : r2 = c₂ := hsp2.2
        rw [hr2_eq] at hz2 hlen
        have hz2_eq : z2 = baseChunkVal B d₂ c₂ := baseRealizes_no_cap hsp2.1 hz2
        rw [hz2_eq] at hdw_eq2
        have hlen3 : c₀.length + 1 + (c₁.length + 1) + (c₂.length + 1) ≤ W_max := by
          simp only [List.length_append, List.length_cons] at hlen; omega
        have hu2_pos : 0 < S * (3 * baseChunkVal B d₂ c₂) :=
          Nat.mul_pos hS_pos (by have := baseChunkVal_pos (B := B) (show 0 < d₂ by omega) c₂; omega)
        have hdw2_pos : 1 ≤ baseDigitWeight B (S * (3 * baseChunkVal B d₂ c₂)) := baseDigitWeight_pos hB2 hu2_pos
        change baseDigitWeight B (syracuseStep x) = baseDigitWeight B (syracuseStep A₀) + baseDigitWeight B (S * (3 * z1)) at hdw_eq1
        change baseDigitWeight B (S * (3 * z1)) = baseDigitWeight B (S * (3 * baseChunkVal B d₁ c₁)) + baseDigitWeight B (S * (3 * baseChunkVal B d₂ c₂)) at hdw_eq2
        have hcb := b2bAllChunks_sound hsp0.1 (by omega) hbot_all
        unfold checkB2bMultiBot at hcb
        dsimp only at hcb
        rw [show (2 : ℕ) ^ b = B from rfl, show baseChunkVal B d₀ c₀ = A₀ from rfl] at hcb
        simp only [show ¬ W_max < baseDigitWeight B (syracuseStep A₀) by omega, ↓reduceIte,
          Bool.and_eq_true] at hcb
        have h3b := hcb.1.2
        have hskip_b : (decide (W_max - 1 ≤ c₀.length + 1) ||
            decide (W_max - 1 ≤ baseDigitWeight B (syracuseStep A₀))) = false := by
          simp [show ¬ W_max - 1 ≤ c₀.length + 1 by omega,
                show ¬ W_max - 1 ≤ baseDigitWeight B (syracuseStep A₀) by omega]
        simp only [hskip_b, Bool.false_eq_true, ↓reduceIte] at h3b
        have hu1_has := b2b_has_up (hups r hr_lt) hd₁ hsp1.1 (by omega)
          (by change baseDigitWeight B (S * (3 * baseChunkVal B d₁ c₁)) < W_max; omega)
        have hu2_has := b2b_has_up (hups r hr_lt) hd₂ hsp2.1 (by omega)
          (by change baseDigitWeight B (S * (3 * baseChunkVal B d₂ c₂)) < W_max; omega)
        dsimp only at hu1_has hu2_has
        rw [show (2 : ℕ) ^ b = B from rfl, show (if r = 0 then 1 else 2 ^ (b - r)) = S from rfl] at hu1_has hu2_has
        have h3u1 := B2bUpBst.all_of_has h3b hu1_has
        have hskip_u1 : (decide (W_max ≤ c₀.length + 1 + (c₁.length + 1)) ||
            decide (W_max ≤ baseDigitWeight B (syracuseStep A₀) +
              baseDigitWeight B (S * (3 * baseChunkVal B d₁ c₁)))) = false := by
          simp [show ¬ W_max ≤ c₀.length + 1 + (c₁.length + 1) by omega,
                show ¬ W_max ≤ baseDigitWeight B (syracuseStep A₀) +
                  baseDigitWeight B (S * (3 * baseChunkVal B d₁ c₁)) by omega]
        simp only [hskip_u1, Bool.false_eq_true, ↓reduceIte] at h3u1
        have h3u2 := B2bUpBst.all_of_has h3u1 hu2_has
        have hskip_u2 : (decide (W_max < c₀.length + 1 + (c₁.length + 1) + (c₂.length + 1)) ||
            decide (W_max < baseDigitWeight B (syracuseStep A₀) +
              baseDigitWeight B (S * (3 * baseChunkVal B d₁ c₁)) +
              baseDigitWeight B (S * (3 * baseChunkVal B d₂ c₂)))) = false := by
          simp [show ¬ W_max < c₀.length + 1 + (c₁.length + 1) + (c₂.length + 1) by omega,
                show ¬ W_max < baseDigitWeight B (syracuseStep A₀) +
                  baseDigitWeight B (S * (3 * baseChunkVal B d₁ c₁)) +
                  baseDigitWeight B (S * (3 * baseChunkVal B d₂ c₂)) by omega]
        simp only [hskip_u2, Bool.false_eq_true, ↓reduceIte] at h3u2
        have hst2_pos : 0 < stripBase B (S * (3 * baseChunkVal B d₂ c₂)) := by
          have hf := baseVal_mul_stripBase hB2 (S * (3 * baseChunkVal B d₂ c₂))
          by_contra h0; have : stripBase B (S * (3 * baseChunkVal B d₂ c₂)) = 0 := by omega
          rw [this, mul_zero] at hf; omega
        obtain ⟨hd2', hr2', hp2'⟩ := baseGapsOf_sound hB2 (C := 4) (by decide) hst2_pos
          (stripBase_mod_ne_zero hB2 hu2_pos)
        have hr2'_z : BaseRealizes B 4 (baseGapsOf B 4 (stripBase B (S * (3 * baseChunkVal B d₂ c₂)))).1
            (baseGapsOf B 4 (stripBase B (S * (3 * baseChunkVal B d₂ c₂)))).2
            (stripBase B (S * (3 * z2))) := by rw [hz2_eq]; exact hr2'
        obtain ⟨hlo2_pos, ng2, hng2_lo, hng2_hi, hreal_mid⟩ := hcat2 _ _ hr2'_z
        obtain ⟨hlo1_pos, ng1, hng1_lo, hng1_hi, hreal_out⟩ := hcat1 _ _ hreal_mid
        rw [hval_eq1] at hng1_lo hlo1_pos
        rw [hz2_eq] at hng2_lo hlo2_pos
        have hrank1 := checkRange_sound h3u2 hng1_lo hng1_hi
        have hrank2 := checkRange_sound hrank1 hng2_lo hng2_hi
        rw [decide_eq_true_eq] at hrank2
        have hassoc_src : c₀ ++ (4, d₁) :: (c₁ ++ (4, d₂) :: c₂) =
            c₀ ++ (4, d₁) :: c₁ ++ (4, d₂) :: c₂ := by simp [List.append_assoc]
        have hassoc_dst : (baseGapsOf B 4 (syracuseStep A₀)).2 ++
            (ng1, (baseGapsOf B 4 (stripBase B (S * (3 * baseChunkVal B d₁ c₁)))).1) ::
              ((baseGapsOf B 4 (stripBase B (S * (3 * baseChunkVal B d₁ c₁)))).2 ++
                (ng2, (baseGapsOf B 4 (stripBase B (S * (3 * baseChunkVal B d₂ c₂)))).1) ::
                  (baseGapsOf B 4 (stripBase B (S * (3 * baseChunkVal B d₂ c₂)))).2) =
            (baseGapsOf B 4 (syracuseStep A₀)).2 ++
              (ng1, (baseGapsOf B 4 (stripBase B (S * (3 * baseChunkVal B d₁ c₁)))).1) ::
                (baseGapsOf B 4 (stripBase B (S * (3 * baseChunkVal B d₁ c₁)))).2 ++
              (ng2, (baseGapsOf B 4 (stripBase B (S * (3 * baseChunkVal B d₂ c₂)))).1) ::
                (baseGapsOf B 4 (stripBase B (S * (3 * baseChunkVal B d₂ c₂)))).2 := by
          simp [List.append_assoc]
        have hvalid' : ∀ p ∈ (baseGapsOf B 4 (syracuseStep A₀)).2 ++
            (ng1, (baseGapsOf B 4 (stripBase B (S * (3 * baseChunkVal B d₁ c₁)))).1) ::
              ((baseGapsOf B 4 (stripBase B (S * (3 * baseChunkVal B d₁ c₁)))).2 ++
                (ng2, (baseGapsOf B 4 (stripBase B (S * (3 * baseChunkVal B d₂ c₂)))).1) ::
                  (baseGapsOf B 4 (stripBase B (S * (3 * baseChunkVal B d₂ c₂)))).2),
            1 ≤ p.1 ∧ p.1 ≤ 4 ∧ 1 ≤ p.2 ∧ p.2 < B := by
          intro p hp; rcases List.mem_append.mp hp with h | h
          · exact hp0' p h
          · rcases List.mem_cons.mp h with rfl | h
            · exact ⟨by omega, hng1_hi, hd1'.1, hd1'.2⟩
            · rcases List.mem_append.mp h with h | h
              · exact hp1' p h
              · rcases List.mem_cons.mp h with rfl | h
                · exact ⟨by omega, hng2_hi, hd2'.1, hd2'.2⟩
                · exact hp2' p h
        have hlen' : ((baseGapsOf B 4 (syracuseStep A₀)).2 ++
            (ng1, (baseGapsOf B 4 (stripBase B (S * (3 * baseChunkVal B d₁ c₁)))).1) ::
              ((baseGapsOf B 4 (stripBase B (S * (3 * baseChunkVal B d₁ c₁)))).2 ++
                (ng2, (baseGapsOf B 4 (stripBase B (S * (3 * baseChunkVal B d₂ c₂)))).1) ::
                  (baseGapsOf B 4 (stripBase B (S * (3 * baseChunkVal B d₂ c₂)))).2)).length + 1 ≤ W_max := by
          have := (baseRealizes_props hB2 hreal_out).2.2.2.1
          rw [show (2 : ℕ) ^ b = B from rfl, show (if r = 0 then 1 else 2 ^ (b - r)) = S from rfl] at this; omega
        rw [← hassoc_dst, ← hassoc_src] at hrank2
        exact ⟨_, _, hreal_out, hd0', hd0'_odd, hvalid', hlen', by rwa [hps_eq, hr1_eq, hr2_eq]⟩
      | some dr3 =>
        rcases dr3 with ⟨d₃, r3⟩
        rw [h2] at hsp2
        set c₂ := (baseSplitFirst 4 r2).1
        obtain ⟨hr2_eq, hd₃, hr3_valid⟩ := hsp2.2
        rw [hr2_eq] at hz2 hlen
        have hlen_ge4 : 4 ≤ W_max := by
          simp only [List.length_append, List.length_cons] at hlen; omega
        rcases hW_cap with rfl | ⟨rfl, hR4⟩
        · omega
        · obtain ⟨htop2, z3, hz3, hdw_eq3, hval_eq2, hcat3⟩ :=
            b2b_shifted_mul3_carry_isolation hb hr_lt hd₂ hsp2.1 hz2
          have hu2_pos : 0 < S * (3 * baseChunkVal B d₂ c₂) :=
            Nat.mul_pos hS_pos (by have := baseChunkVal_pos (B := B) (show 0 < d₂ by omega) c₂; omega)
          have hdw2_pos : 1 ≤ baseDigitWeight B (S * (3 * baseChunkVal B d₂ c₂)) := baseDigitWeight_pos hB2 hu2_pos
          have hsp3 := baseSplitFirst_spec hr3_valid
          dsimp only at hsp3
          cases h3 : (baseSplitFirst 4 r3).2 with
          | some _ =>
            rw [h3] at hsp3
            rcases hsp3.2 with ⟨hr3_eq, _, _⟩
            rw [hr3_eq] at hlen
            simp only [List.length_append, List.length_cons] at hlen; omega
          | none =>
            rw [h3] at hsp3
            set c₃ := (baseSplitFirst 4 r3).1
            have hr3_eq : r3 = c₃ := hsp3.2
            rw [hr3_eq] at hz3 hlen
            have hz3_eq : z3 = baseChunkVal B d₃ c₃ := baseRealizes_no_cap hsp3.1 hz3
            rw [hz3_eq] at hdw_eq3
            have hlen4 : c₀.length + 1 + (c₁.length + 1) + (c₂.length + 1) + (c₃.length + 1) ≤ 4 := by
              simp only [List.length_append, List.length_cons] at hlen; omega
            have hu3_pos : 0 < S * (3 * baseChunkVal B d₃ c₃) :=
              Nat.mul_pos hS_pos (by have := baseChunkVal_pos (B := B) (show 0 < d₃ by omega) c₃; omega)
            have hdw3_pos : 1 ≤ baseDigitWeight B (S * (3 * baseChunkVal B d₃ c₃)) := baseDigitWeight_pos hB2 hu3_pos
            change baseDigitWeight B (syracuseStep x) = baseDigitWeight B (syracuseStep A₀) + baseDigitWeight B (S * (3 * z1)) at hdw_eq1
            change baseDigitWeight B (S * (3 * z1)) = baseDigitWeight B (S * (3 * baseChunkVal B d₁ c₁)) + baseDigitWeight B (S * (3 * z2)) at hdw_eq2
            change baseDigitWeight B (S * (3 * z2)) = baseDigitWeight B (S * (3 * baseChunkVal B d₂ c₂)) + baseDigitWeight B (S * (3 * baseChunkVal B d₃ c₃)) at hdw_eq3
            have hcb := b2bAllChunks_sound hsp0.1 (by omega) hbot_all
            unfold checkB2bMultiBot at hcb
            dsimp only at hcb
            rw [show (2 : ℕ) ^ b = B from rfl, show baseChunkVal B d₀ c₀ = A₀ from rfl] at hcb
            simp only [show ¬ 4 < baseDigitWeight B (syracuseStep A₀) by omega, ↓reduceIte,
              Bool.and_eq_true] at hcb
            have h4b := hcb.2
            simp only [hR4, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h4b
            have hskip_b : (decide (4 - 2 ≤ c₀.length + 1) ||
                decide (4 - 2 ≤ baseDigitWeight B (syracuseStep A₀))) = false := by
              simp [show ¬ 4 - 2 ≤ c₀.length + 1 by omega,
                    show ¬ 4 - 2 ≤ baseDigitWeight B (syracuseStep A₀) by omega]
            simp only [hskip_b, Bool.false_eq_true, ↓reduceIte] at h4b
            have hu1_has := b2b_has_up (hups r hr_lt) hd₁ hsp1.1 (by omega)
              (by change baseDigitWeight B (S * (3 * baseChunkVal B d₁ c₁)) < 4; omega)
            have hu2_has := b2b_has_up (hups r hr_lt) hd₂ hsp2.1 (by omega)
              (by change baseDigitWeight B (S * (3 * baseChunkVal B d₂ c₂)) < 4; omega)
            have hu3_has := b2b_has_up (hups r hr_lt) hd₃ hsp3.1 (by omega)
              (by change baseDigitWeight B (S * (3 * baseChunkVal B d₃ c₃)) < 4; omega)
            dsimp only at hu1_has hu2_has hu3_has
            rw [show (2 : ℕ) ^ b = B from rfl, show (if r = 0 then 1 else 2 ^ (b - r)) = S from rfl] at hu1_has hu2_has hu3_has
            have h4u1 := B2bUpBst.all_of_has h4b hu1_has
            have hskip_u1 : (decide (4 - 1 ≤ c₀.length + 1 + (c₁.length + 1)) ||
                decide (4 - 1 ≤ baseDigitWeight B (syracuseStep A₀) +
                  baseDigitWeight B (S * (3 * baseChunkVal B d₁ c₁)))) = false := by
              simp [show ¬ 4 - 1 ≤ c₀.length + 1 + (c₁.length + 1) by omega,
                    show ¬ 4 - 1 ≤ baseDigitWeight B (syracuseStep A₀) +
                      baseDigitWeight B (S * (3 * baseChunkVal B d₁ c₁)) by omega]
            simp only [hskip_u1, Bool.false_eq_true, ↓reduceIte] at h4u1
            have h4u2 := B2bUpBst.all_of_has h4u1 hu2_has
            have hskip_u2 : (decide (4 ≤ c₀.length + 1 + (c₁.length + 1) + (c₂.length + 1)) ||
                decide (4 ≤ baseDigitWeight B (syracuseStep A₀) +
                  baseDigitWeight B (S * (3 * baseChunkVal B d₁ c₁)) +
                  baseDigitWeight B (S * (3 * baseChunkVal B d₂ c₂)))) = false := by
              simp [show ¬ 4 ≤ c₀.length + 1 + (c₁.length + 1) + (c₂.length + 1) by omega,
                    show ¬ 4 ≤ baseDigitWeight B (syracuseStep A₀) +
                      baseDigitWeight B (S * (3 * baseChunkVal B d₁ c₁)) +
                      baseDigitWeight B (S * (3 * baseChunkVal B d₂ c₂)) by omega]
            simp only [hskip_u2, Bool.false_eq_true, ↓reduceIte] at h4u2
            have h4u3 := B2bUpBst.all_of_has h4u2 hu3_has
            have hskip_u3 : (decide (4 < c₀.length + 1 + (c₁.length + 1) + (c₂.length + 1) + (c₃.length + 1)) ||
                decide (4 < baseDigitWeight B (syracuseStep A₀) +
                  baseDigitWeight B (S * (3 * baseChunkVal B d₁ c₁)) +
                  baseDigitWeight B (S * (3 * baseChunkVal B d₂ c₂)) +
                  baseDigitWeight B (S * (3 * baseChunkVal B d₃ c₃)))) = false := by
              simp [show ¬ 4 < c₀.length + 1 + (c₁.length + 1) + (c₂.length + 1) + (c₃.length + 1) by omega,
                    show ¬ 4 < baseDigitWeight B (syracuseStep A₀) +
                      baseDigitWeight B (S * (3 * baseChunkVal B d₁ c₁)) +
                      baseDigitWeight B (S * (3 * baseChunkVal B d₂ c₂)) +
                      baseDigitWeight B (S * (3 * baseChunkVal B d₃ c₃)) by omega]
            simp only [hskip_u3, Bool.false_eq_true, ↓reduceIte] at h4u3
            have hst2_pos : 0 < stripBase B (S * (3 * baseChunkVal B d₂ c₂)) := by
              have hf := baseVal_mul_stripBase hB2 (S * (3 * baseChunkVal B d₂ c₂))
              by_contra h0; have : stripBase B (S * (3 * baseChunkVal B d₂ c₂)) = 0 := by omega
              rw [this, mul_zero] at hf; omega
            have hst3_pos : 0 < stripBase B (S * (3 * baseChunkVal B d₃ c₃)) := by
              have hf := baseVal_mul_stripBase hB2 (S * (3 * baseChunkVal B d₃ c₃))
              by_contra h0; have : stripBase B (S * (3 * baseChunkVal B d₃ c₃)) = 0 := by omega
              rw [this, mul_zero] at hf; omega
            obtain ⟨hd2', _, hp2'⟩ := baseGapsOf_sound hB2 (C := 4) (by decide) hst2_pos
              (stripBase_mod_ne_zero hB2 hu2_pos)
            obtain ⟨hd3', hr3', hp3'⟩ := baseGapsOf_sound hB2 (C := 4) (by decide) hst3_pos
              (stripBase_mod_ne_zero hB2 hu3_pos)
            have hr3'_z : BaseRealizes B 4 (baseGapsOf B 4 (stripBase B (S * (3 * baseChunkVal B d₃ c₃)))).1
                (baseGapsOf B 4 (stripBase B (S * (3 * baseChunkVal B d₃ c₃)))).2
                (stripBase B (S * (3 * z3))) := by rw [hz3_eq]; exact hr3'
            obtain ⟨hlo3_pos, ng3, hng3_lo, hng3_hi, hreal_m2⟩ := hcat3 _ _ hr3'_z
            obtain ⟨hlo2_pos, ng2, hng2_lo, hng2_hi, hreal_m1⟩ := hcat2 _ _ hreal_m2
            obtain ⟨hlo1_pos, ng1, hng1_lo, hng1_hi, hreal_out⟩ := hcat1 _ _ hreal_m1
            rw [hval_eq1] at hng1_lo hlo1_pos
            rw [hval_eq2] at hng2_lo hlo2_pos
            rw [hz3_eq] at hng3_lo hlo3_pos
            have hrank1 := checkRange_sound h4u3 hng1_lo hng1_hi
            have hrank2 := checkRange_sound hrank1 hng2_lo hng2_hi
            have hrank3 := checkRange_sound hrank2 hng3_lo hng3_hi
            rw [decide_eq_true_eq] at hrank3
            have hassoc_src : c₀ ++ (4, d₁) :: (c₁ ++ (4, d₂) :: (c₂ ++ (4, d₃) :: c₃)) =
                c₀ ++ (4, d₁) :: c₁ ++ (4, d₂) :: c₂ ++ (4, d₃) :: c₃ := by simp [List.append_assoc]
            have hassoc_dst : (baseGapsOf B 4 (syracuseStep A₀)).2 ++
                (ng1, (baseGapsOf B 4 (stripBase B (S * (3 * baseChunkVal B d₁ c₁)))).1) ::
                  ((baseGapsOf B 4 (stripBase B (S * (3 * baseChunkVal B d₁ c₁)))).2 ++
                    (ng2, (baseGapsOf B 4 (stripBase B (S * (3 * baseChunkVal B d₂ c₂)))).1) ::
                      ((baseGapsOf B 4 (stripBase B (S * (3 * baseChunkVal B d₂ c₂)))).2 ++
                        (ng3, (baseGapsOf B 4 (stripBase B (S * (3 * baseChunkVal B d₃ c₃)))).1) ::
                          (baseGapsOf B 4 (stripBase B (S * (3 * baseChunkVal B d₃ c₃)))).2)) =
                (baseGapsOf B 4 (syracuseStep A₀)).2 ++
                  (ng1, (baseGapsOf B 4 (stripBase B (S * (3 * baseChunkVal B d₁ c₁)))).1) ::
                    (baseGapsOf B 4 (stripBase B (S * (3 * baseChunkVal B d₁ c₁)))).2 ++
                  (ng2, (baseGapsOf B 4 (stripBase B (S * (3 * baseChunkVal B d₂ c₂)))).1) ::
                    (baseGapsOf B 4 (stripBase B (S * (3 * baseChunkVal B d₂ c₂)))).2 ++
                  (ng3, (baseGapsOf B 4 (stripBase B (S * (3 * baseChunkVal B d₃ c₃)))).1) ::
                    (baseGapsOf B 4 (stripBase B (S * (3 * baseChunkVal B d₃ c₃)))).2 := by
              simp [List.append_assoc]
            have hvalid' : ∀ p ∈ (baseGapsOf B 4 (syracuseStep A₀)).2 ++
                (ng1, (baseGapsOf B 4 (stripBase B (S * (3 * baseChunkVal B d₁ c₁)))).1) ::
                  ((baseGapsOf B 4 (stripBase B (S * (3 * baseChunkVal B d₁ c₁)))).2 ++
                    (ng2, (baseGapsOf B 4 (stripBase B (S * (3 * baseChunkVal B d₂ c₂)))).1) ::
                      ((baseGapsOf B 4 (stripBase B (S * (3 * baseChunkVal B d₂ c₂)))).2 ++
                        (ng3, (baseGapsOf B 4 (stripBase B (S * (3 * baseChunkVal B d₃ c₃)))).1) ::
                          (baseGapsOf B 4 (stripBase B (S * (3 * baseChunkVal B d₃ c₃)))).2)),
                1 ≤ p.1 ∧ p.1 ≤ 4 ∧ 1 ≤ p.2 ∧ p.2 < B := by
              intro p hp; rcases List.mem_append.mp hp with h | h
              · exact hp0' p h
              · rcases List.mem_cons.mp h with rfl | h
                · exact ⟨by omega, hng1_hi, hd1'.1, hd1'.2⟩
                · rcases List.mem_append.mp h with h | h
                  · exact hp1' p h
                  · rcases List.mem_cons.mp h with rfl | h
                    · exact ⟨by omega, hng2_hi, hd2'.1, hd2'.2⟩
                    · rcases List.mem_append.mp h with h | h
                      · exact hp2' p h
                      · rcases List.mem_cons.mp h with rfl | h
                        · exact ⟨by omega, hng3_hi, hd3'.1, hd3'.2⟩
                        · exact hp3' p h
            have hlen' : ((baseGapsOf B 4 (syracuseStep A₀)).2 ++
                (ng1, (baseGapsOf B 4 (stripBase B (S * (3 * baseChunkVal B d₁ c₁)))).1) ::
                  ((baseGapsOf B 4 (stripBase B (S * (3 * baseChunkVal B d₁ c₁)))).2 ++
                    (ng2, (baseGapsOf B 4 (stripBase B (S * (3 * baseChunkVal B d₂ c₂)))).1) ::
                      ((baseGapsOf B 4 (stripBase B (S * (3 * baseChunkVal B d₂ c₂)))).2 ++
                        (ng3, (baseGapsOf B 4 (stripBase B (S * (3 * baseChunkVal B d₃ c₃)))).1) ::
                          (baseGapsOf B 4 (stripBase B (S * (3 * baseChunkVal B d₃ c₃)))).2))).length + 1 ≤ 4 := by
              have := (baseRealizes_props hB2 hreal_out).2.2.2.1
              rw [show (2 : ℕ) ^ b = B from rfl, show (if r = 0 then 1 else 2 ^ (b - r)) = S from rfl] at this; omega
            rw [← hassoc_dst, ← hassoc_src] at hrank3
            exact ⟨_, _, hreal_out, hd0', hd0'_odd, hvalid', hlen', by rwa [hps_eq, hr1_eq, hr2_eq, hr3_eq]⟩

private def b4Tree4 : RankBst :=
  open RankBst in
  N 2588 15 (N 557 2 (N 254 3 (N 201 2 (N 48 18 (N 24 9 (N 19 6 (N 16 1 (N 15 5 (L 3 1) (E)) (N 18 7 (L
  17 2) (E))) (N 22 18 (N 21 19 (L 20 7) (E)) (L 23 19))) (N 43 5 (N 41 3 (N 40 4 (L 25 8) (E)) (L 42
  4)) (N 46 7 (N 45 6 (L 44 2) (E)) (L 47 7)))) (N 190 19 (N 185 1 (N 51 8 (N 50 19 (L 49 19) (E)) (L
  184 5)) (N 188 6 (N 187 7 (L 186 2) (E)) (L 189 7))) (N 196 6 (N 193 9 (N 192 19 (L 191 18) (E)) (L
  194 8)) (N 199 17 (N 198 9 (L 197 15) (E)) (L 200 7))))) (N 224 11 (N 213 2 (N 207 1 (N 204 1 (N 203 3
  (L 202 9) (E)) (N 206 2 (L 205 2) (E))) (N 211 4 (N 210 3 (L 209 4) (E)) (L 212 5))) (N 218 19 (N 216
  7 (N 215 7 (L 214 6) (E)) (L 217 18)) (N 222 5 (N 220 8 (L 219 19) (E)) (L 223 17)))) (N 235 18 (N 229
  19 (N 227 18 (N 226 7 (L 225 7) (E)) (L 228 19)) (N 232 9 (N 231 9 (L 230 1) (E)) (L 233 1))) (N 244 2
  (N 238 7 (N 237 4 (L 236 10) (E)) (L 241 2)) (N 250 4 (N 249 8 (L 248 1) (E)) (L 251 10)))))) (N 316 2
  (N 288 8 (N 270 1 (N 265 1 (N 262 7 (N 261 5 (L 257 2) (E)) (N 264 1 (L 263 1) (E))) (N 268 1 (N 267 1
  (L 266 1) (E)) (L 269 1))) (N 276 1 (N 274 8 (N 272 1 (L 271 1) (E)) (L 275 1)) (N 283 1 (N 280 1 (L
  277 2) (E)) (L 287 6)))) (N 305 1 (N 300 15 (N 293 1 (N 290 1 (L 289 14) (E)) (L 296 1)) (N 303 1 (N
  302 1 (L 301 3) (E)) (L 304 1))) (N 310 1 (N 308 1 (N 307 1 (L 306 1) (E)) (L 309 1)) (N 314 1 (N 313
  3 (L 311 1) (E)) (L 315 1))))) (N 532 1 (N 522 10 (N 328 2 (N 326 2 (N 322 1 (L 319 1) (E)) (L 327 2))
  (N 335 1 (N 332 1 (L 329 1) (E)) (L 521 3))) (N 527 2 (N 525 12 (N 524 12 (L 523 16) (E)) (L 526 8))
  (N 530 2 (N 529 1 (L 528 2) (E)) (L 531 2)))) (N 543 2 (N 538 12 (N 536 9 (N 535 8 (L 534 16) (E)) (L
  537 2)) (N 541 19 (N 540 4 (L 539 11) (E)) (L 542 1))) (N 549 4 (N 547 14 (N 545 1 (L 544 2) (E)) (L
  548 13)) (N 552 2 (N 551 2 (L 550 10) (E)) (L 554 2))))))) (N 2435 7 (N 2391 8 (N 616 1 (N 583 9 (N
  570 2 (N 562 11 (N 561 17 (L 560 15) (E)) (N 567 2 (L 564 9) (E))) (N 577 7 (N 574 5 (L 573 6) (E)) (L
  580 19))) (N 591 11 (N 589 10 (N 587 8 (L 586 9) (E)) (L 590 12)) (N 612 18 (N 596 1 (L 593 1) (E)) (L
  613 5)))) (N 2381 5 (N 652 15 (N 626 10 (N 622 1 (L 619 1) (E)) (L 651 8)) (N 661 1 (N 658 1 (L 655 1)
  (E)) (L 665 3))) (N 2386 7 (N 2384 7 (N 2383 2 (L 2382 1) (E)) (L 2385 6)) (N 2389 19 (N 2388 18 (L
  2387 19) (E)) (L 2390 9))))) (N 2413 7 (N 2402 2 (N 2397 7 (N 2395 9 (N 2394 15 (L 2393 6) (E)) (L
  2396 17)) (N 2400 3 (N 2399 9 (L 2398 2) (E)) (L 2401 1))) (N 2408 4 (N 2406 4 (N 2404 1 (L 2403 2)
  (E)) (L 2407 3)) (N 2411 6 (N 2410 2 (L 2409 5) (E)) (L 2412 7)))) (N 2424 18 (N 2419 5 (N 2416 19 (N
  2415 19 (L 2414 18) (E)) (L 2417 8)) (N 2422 7 (N 2421 11 (L 2420 17) (E)) (L 2423 7))) (N 2429 9 (N
  2427 1 (N 2426 19 (L 2425 19) (E)) (L 2428 9)) (N 2433 10 (N 2432 18 (L 2430 1) (E)) (L 2434 4))))))
  (N 2505 1 (N 2471 8 (N 2460 1 (N 2448 10 (N 2445 1 (N 2441 2 (L 2438 2) (E)) (N 2447 4 (L 2446 8)
  (E))) (N 2458 5 (N 2454 2 (L 2451 3) (E)) (L 2459 7))) (N 2465 1 (N 2463 1 (N 2462 1 (L 2461 1) (E))
  (L 2464 1)) (N 2468 1 (N 2467 1 (L 2466 1) (E)) (L 2469 1)))) (N 2490 1 (N 2480 1 (N 2474 2 (N 2473 1
  (L 2472 1) (E)) (L 2477 1)) (N 2486 14 (N 2485 8 (L 2484 6) (E)) (L 2487 1))) (N 2500 1 (N 2498 3 (N
  2497 15 (L 2493 1) (E)) (L 2499 1)) (N 2503 1 (N 2502 1 (L 2501 1) (E)) (L 2504 1))))) (N 2553 1 (N
  2523 2 (N 2511 1 (N 2508 1 (N 2507 1 (L 2506 1) (E)) (L 2510 3)) (N 2516 1 (N 2513 2 (L 2512 1) (E))
  (L 2519 1))) (N 2532 1 (N 2526 1 (N 2525 2 (L 2524 2) (E)) (L 2529 1)) (N 2551 6 (N 2550 10 (L 2549 8)
  (E)) (L 2552 12)))) (N 2564 4 (N 2558 1 (N 2556 1 (N 2555 1 (L 2554 1) (E)) (L 2557 1)) (N 2562 11 (N
  2560 1 (L 2559 1) (E)) (L 2563 3))) (N 2576 13 (N 2571 1 (N 2568 1 (L 2565 2) (E)) (L 2575 9)) (N 2581
  3 (N 2578 12 (L 2577 14) (E)) (L 2584 2)))))))) (N 3907 1 (N 2890 3 (N 2742 1 (N 2721 12 (N 2654 1 (N
  2627 1 (N 2597 1 (N 2594 1 (L 2591 2) (E)) (N 2615 2 (L 2601 1) (E))) (N 2636 1 (N 2633 1 (L 2630 1)
  (E)) (L 2640 1))) (N 2679 1 (N 2672 1 (N 2669 1 (L 2666 1) (E)) (L 2675 1)) (N 2719 10 (N 2718 3 (L
  2693 1) (E)) (L 2720 16)))) (N 2732 8 (N 2726 1 (N 2724 2 (N 2723 8 (L 2722 12) (E)) (L 2725 2)) (N
  2729 1 (N 2728 2 (L 2727 2) (E)) (L 2731 16))) (N 2737 4 (N 2735 12 (N 2734 2 (L 2733 9) (E)) (L 2736
  11)) (N 2740 2 (N 2739 1 (L 2738 19) (E)) (L 2741 2))))) (N 2783 9 (N 2758 17 (N 2748 2 (N 2746 4 (N
  2745 13 (L 2744 14) (E)) (L 2747 10)) (N 2754 2 (N 2751 2 (L 2749 2) (E)) (L 2757 15))) (N 2770 6 (N
  2764 2 (N 2761 9 (L 2759 11) (E)) (L 2767 2)) (N 2777 19 (N 2774 7 (L 2771 5) (E)) (L 2780 9)))) (N
  2816 1 (N 2790 1 (N 2787 12 (N 2786 10 (L 2784 8) (E)) (L 2788 11)) (N 2810 5 (N 2809 18 (L 2793 1)
  (E)) (L 2813 1))) (N 2852 1 (N 2848 8 (N 2823 10 (L 2819 1) (E)) (L 2849 15)) (N 2862 3 (N 2858 1 (L
  2855 1) (E)) (L 2887 5)))))) (N 3400 1 (N 3017 1 (N 2965 1 (N 2929 12 (N 2900 3 (N 2896 1 (L 2893 1)
  (E)) (N 2926 1 (L 2914 13) (E))) (N 2939 1 (N 2935 1 (L 2932 1) (E)) (L 2953 10))) (N 2992 1 (N 2974 1
  (N 2971 1 (L 2968 1) (E)) (L 2978 1)) (N 3010 1 (N 3007 1 (L 3004 1) (E)) (L 3013 1)))) (N 3225 3 (N
  3059 1 (N 3057 1 (N 3056 10 (L 3031 1) (E)) (L 3058 1)) (N 3069 13 (N 3065 1 (L 3062 1) (E)) (L 3083
  1))) (N 3244 1 (N 3240 9 (N 3239 20 (L 3238 6) (E)) (L 3241 5)) (N 3394 1 (N 3252 3 (L 3247 1) (E)) (L
  3397 1))))) (N 3524 1 (N 3472 1 (N 3436 1 (N 3421 1 (N 3407 6 (L 3403 1) (E)) (L 3433 1)) (N 3446 1 (N
  3442 1 (L 3439 1) (E)) (L 3460 1))) (N 3499 1 (N 3481 1 (N 3478 1 (L 3475 1) (E)) (L 3485 1)) (N 3517
  1 (N 3514 1 (L 3511 1) (E)) (L 3520 1)))) (N 3732 4 (N 3566 1 (N 3564 1 (N 3563 3 (L 3538 1) (E)) (L
  3565 1)) (N 3576 1 (N 3572 1 (L 3569 1) (E)) (L 3590 1))) (N 3751 1 (N 3747 11 (N 3746 20 (L 3745 2)
  (E)) (L 3748 1)) (N 3901 1 (N 3759 1 (L 3754 1) (E)) (L 3904 1))))))) (N 6943 8 (N 6777 1 (N 4045 1 (N
  3982 1 (N 3946 1 (N 3928 1 (N 3914 2 (L 3910 1) (E)) (N 3943 1 (L 3940 1) (E))) (N 3967 1 (N 3953 1 (L
  3949 1) (E)) (L 3979 1))) (N 4018 1 (N 3992 1 (N 3988 1 (L 3985 1) (E)) (L 4006 1)) (N 4027 1 (N 4024
  1 (L 4021 1) (E)) (L 4031 1)))) (N 4252 2 (N 4076 1 (N 4072 1 (N 4071 1 (L 4070 2) (E)) (L 4073 1)) (N
  4097 1 (N 4083 1 (L 4079 1) (E)) (L 4239 2))) (N 4261 1 (N 4255 1 (N 4254 2 (L 4253 2) (E)) (L 4258
  1)) (N 6775 1 (N 6774 8 (L 4266 1) (E)) (L 6776 1))))) (N 6807 1 (N 6788 1 (N 6782 1 (N 6780 1 (N 6779
  1 (L 6778 1) (E)) (L 6781 1)) (N 6785 1 (N 6784 1 (L 6783 1) (E)) (L 6787 6))) (N 6801 1 (N 6797 1 (N
  6794 1 (L 6791 1) (E)) (L 6800 9)) (N 6804 1 (N 6803 1 (L 6802 14) (E)) (L 6805 1)))) (N 6869 1 (N
  6833 1 (N 6827 1 (N 6826 2 (L 6810 1) (E)) (L 6830 2)) (N 6865 1 (N 6840 8 (L 6836 1) (E)) (L 6866
  1))) (N 6905 1 (N 6879 1 (N 6875 1 (L 6872 1) (E)) (L 6904 1)) (N 6914 1 (N 6911 1 (L 6908 1) (E)) (L
  6918 1)))))) (N 7041 1 (N 6983 1 (N 6961 2 (N 6956 11 (N 6947 1 (N 6945 16 (L 6944 5) (E)) (N 6953 1
  (L 6950 1) (E))) (N 6959 7 (N 6958 11 (L 6957 20) (E)) (L 6960 2))) (N 6966 2 (N 6964 1 (N 6963 2 (L
  6962 7) (E)) (L 6965 2)) (N 6970 13 (N 6969 14 (L 6967 1) (E)) (L 6982 1)))) (N 7008 21 (N 6995 1 (N
  6989 1 (N 6986 1 (L 6984 1) (E)) (L 6992 1)) (N 7002 1 (N 6999 1 (L 6996 1) (E)) (L 7005 1))) (N 7015
  1 (N 7012 1 (N 7011 1 (L 7009 4) (E)) (L 7013 1)) (N 7035 1 (N 7034 1 (L 7018 1) (E)) (L 7038 1)))))
  (N 7132 1 (N 7113 1 (N 7077 1 (N 7073 1 (N 7048 1 (L 7044 1) (E)) (L 7074 1)) (N 7087 1 (N 7083 1 (L
  7080 1) (E)) (L 7112 3))) (N 7125 2 (N 7119 1 (N 7116 2 (L 7114 1) (E)) (L 7122 1)) (N 7129 1 (N 7128
  1 (L 7126 3) (E)) (L 7130 1)))) (N 7635 1 (N 7308 1 (N 7139 1 (N 7138 2 (L 7135 1) (E)) (L 7178 1)) (N
  7632 6 (N 7619 13 (L 7450 8) (E)) (L 7633 20))) (N 7685 1 (N 7639 1 (N 7637 1 (L 7636 1) (E)) (L 7642
  1)) (N 8464 2 (N 8140 3 (L 7957 8) (E)) (L 8647 3))))))))

private def b8Tree3 : RankBst :=
  open RankBst in
  N 3021 1 (N 1052 6 (N 873 3 (N 109 2 (N 52 4 (N 40 18 (N 34 14 (N 31 2 (N 7 4 (L 3 1) (L 30 5)) (N 33
  7 (L 32 6) (E))) (N 37 7 (N 36 9 (L 35 6) (E)) (N 39 17 (L 38 18) (E)))) (N 46 1 (N 43 15 (N 42 8 (L
  41 5) (E)) (N 45 9 (L 44 9) (E))) (N 49 2 (N 48 1 (L 47 2) (E)) (N 51 3 (L 50 1) (E))))) (N 95 7 (N 89
  5 (N 56 2 (N 54 2 (L 53 1) (L 55 1)) (N 88 3 (L 57 1) (E))) (N 92 8 (N 91 2 (L 90 15) (E)) (N 94 9 (L
  93 6) (E)))) (N 102 18 (N 98 18 (N 97 17 (L 96 7) (E)) (N 100 17 (L 99 9) (E))) (N 105 9 (N 104 8 (L
  103 9) (E)) (N 107 1 (L 106 1) (E)))))) (N 167 9 (N 154 7 (N 148 4 (N 113 1 (N 111 3 (L 110 3) (L 112
  4)) (N 146 1 (L 114 1) (E))) (N 151 1 (N 150 3 (L 149 5) (E)) (N 153 2 (L 152 4) (E)))) (N 160 18 (N
  157 5 (N 156 7 (L 155 6) (E)) (N 159 1 (L 158 17) (E))) (N 163 9 (N 162 8 (L 161 18) (E)) (N 165 8 (L
  164 4) (E))))) (N 210 13 (N 204 4 (N 170 3 (N 169 2 (L 168 2) (E)) (N 172 3 (L 171 2) (E))) (N 207 10
  (N 206 13 (L 205 3) (E)) (N 209 15 (L 208 12) (E)))) (N 219 1 (N 213 17 (N 212 12 (L 211 11) (E)) (N
  215 1 (L 214 1) (E))) (N 228 1 (N 226 1 (L 221 1) (E)) (N 872 6 (L 871 16) (E))))))) (N 946 1 (N 898 1
  (N 886 1 (N 880 1 (N 877 20 (N 875 15 (L 874 18) (L 876 2)) (N 879 1 (L 878 1) (E))) (N 883 1 (N 882 1
  (L 881 1) (E)) (N 885 1 (L 884 1) (E)))) (N 892 1 (N 889 1 (N 888 1 (L 887 1) (E)) (N 891 1 (L 890 1)
  (E))) (N 895 1 (N 894 1 (L 893 1) (E)) (N 897 1 (L 896 1) (E))))) (N 921 3 (N 905 3 (N 902 11 (N 901
  16 (L 900 5) (E)) (N 904 14 (L 903 7) (E))) (N 910 18 (N 907 7 (L 906 9) (E)) (N 917 2 (L 914 9)
  (E)))) (N 933 19 (N 930 10 (N 929 8 (L 924 2) (E)) (N 932 12 (L 931 6) (E))) (N 936 1 (N 935 9 (L 934
  11) (E)) (N 943 1 (L 939 1) (E)))))) (N 1001 1 (N 975 1 (N 962 19 (N 959 9 (N 953 1 (L 950 1) (L 958
  17)) (N 961 7 (L 960 6) (E))) (N 965 12 (N 964 3 (L 963 22) (E)) (N 972 1 (L 968 1) (E)))) (N 990 3 (N
  987 11 (N 982 1 (L 979 1) (E)) (N 989 3 (L 988 5) (E))) (N 993 2 (N 992 2 (L 991 2) (E)) (N 997 1 (L
  994 1) (E))))) (N 1026 3 (N 1018 4 (N 1011 1 (N 1008 1 (L 1004 1) (E)) (N 1017 8 (L 1016 1) (E))) (N
  1021 6 (N 1020 3 (L 1019 10) (E)) (N 1023 12 (L 1022 4) (E)))) (N 1046 13 (N 1037 2 (N 1033 2 (L 1030
  2) (E)) (N 1045 8 (L 1040 2) (E))) (N 1049 4 (N 1048 21 (L 1047 14) (E)) (N 1051 8 (L 1050 6)
  (E)))))))) (N 2585 6 (N 1370 1 (N 1171 1 (N 1098 1 (N 1077 1 (N 1066 1 (N 1059 1 (L 1055 2) (L 1062
  1)) (N 1074 7 (L 1069 1) (E))) (N 1088 1 (N 1084 1 (L 1081 1) (E)) (N 1095 1 (L 1091 1) (E)))) (N 1163
  1 (N 1136 19 (N 1132 8 (L 1103 4) (E)) (N 1162 1 (L 1161 8) (E))) (N 1166 1 (N 1165 2 (L 1164 1) (E))
  (N 1168 1 (L 1167 1) (E))))) (N 1294 1 (N 1224 1 (N 1182 1 (N 1178 1 (L 1175 1) (E)) (N 1220 1 (L 1185
  1) (E))) (N 1284 1 (N 1280 1 (L 1277 2) (E)) (N 1291 1 (L 1287 1) (E)))) (N 1364 3 (N 1306 2 (N 1301 1
  (L 1298 1) (E)) (N 1339 1 (L 1335 1) (E))) (N 1367 1 (N 1366 1 (L 1365 1) (E)) (N 1369 1 (L 1368 2)
  (E)))))) (N 1572 1 (N 1494 1 (N 1423 1 (N 1381 1 (N 1374 1 (L 1371 1) (L 1378 1)) (N 1388 1 (L 1385 1)
  (E))) (N 1483 1 (N 1480 2 (L 1427 1) (E)) (N 1490 1 (L 1487 1) (E)))) (N 1542 1 (N 1504 1 (N 1501 1 (L
  1497 1) (E)) (N 1538 1 (L 1509 2) (E))) (N 1569 1 (N 1568 1 (L 1567 3) (E)) (N 1571 2 (L 1570 1)
  (E))))) (N 2555 11 (N 1588 1 (N 1577 1 (N 1574 1 (L 1573 1) (E)) (N 1584 1 (L 1581 1) (E))) (N 1630 1
  (N 1626 1 (L 1591 1) (E)) (N 2554 12 (L 2553 2) (E)))) (N 2570 1 (N 2561 1 (N 2557 5 (L 2556 4) (E))
  (N 2568 1 (L 2563 1) (E))) (N 2582 14 (N 2577 1 (L 2575 1) (E)) (N 2584 11 (L 2583 16) (E))))))) (N
  2702 13 (N 2650 18 (N 2619 1 (N 2606 1 (N 2597 1 (N 2590 1 (L 2586 5) (L 2592 1)) (N 2604 1 (L 2599 1)
  (E))) (N 2613 16 (N 2612 4 (L 2611 7) (E)) (N 2615 2 (L 2614 3) (E)))) (N 2640 6 (N 2628 1 (N 2626 1
  (L 2621 1) (E)) (N 2635 1 (L 2633 1) (E))) (N 2643 16 (N 2642 1 (L 2641 5) (E)) (N 2648 7 (L 2644 8)
  (E))))) (N 2677 1 (N 2670 19 (N 2662 3 (N 2657 9 (L 2655 9) (E)) (N 2669 10 (L 2664 4) (E))) (N 2673
  13 (N 2672 16 (L 2671 20) (E)) (N 2676 1 (L 2674 5) (E)))) (N 2691 1 (N 2680 1 (N 2679 1 (L 2678 1)
  (E)) (N 2686 1 (L 2684 1) (E))) (N 2699 8 (N 2698 9 (L 2693 1) (E)) (N 2701 10 (L 2700 8) (E)))))) (N
  2851 1 (N 2800 1 (N 2786 7 (N 2730 10 (N 2728 13 (L 2727 14) (L 2729 5)) (N 2785 5 (L 2731 7) (E))) (N
  2789 1 (N 2788 1 (L 2787 6) (E)) (N 2795 1 (L 2793 1) (E)))) (N 2818 2 (N 2809 1 (N 2807 1 (L 2802 1)
  (E)) (N 2816 2 (L 2814 19) (E))) (N 2845 10 (N 2844 4 (L 2843 8) (E)) (N 2847 1 (L 2846 1) (E))))) (N
  2989 2 (N 2901 15 (N 2860 1 (N 2858 1 (L 2853 1) (E)) (N 2867 1 (L 2865 1) (E))) (N 2904 1 (N 2903 14
  (L 2902 8) (E)) (N 2988 1 (L 2905 1) (E)))) (N 3003 1 (N 2992 1 (N 2991 1 (L 2990 1) (E)) (N 2998 1 (L
  2996 1) (E))) (N 3012 1 (N 3010 1 (L 3005 1) (E)) (N 3019 1 (L 3017 2) (E))))))))) (N 4441 7 (N 4289 1
  (N 4237 6 (N 3208 1 (N 3105 1 (N 3056 1 (N 3049 1 (N 3047 2 (L 3046 2) (L 3048 2)) (N 3054 1 (L 3050
  1) (E))) (N 3068 1 (N 3063 1 (L 3061 1) (E)) (N 3104 1 (L 3070 1) (E)))) (N 3193 1 (N 3108 1 (N 3107 1
  (L 3106 1) (E)) (N 3192 2 (L 3191 1) (E))) (N 3199 1 (N 3195 1 (L 3194 1) (E)) (N 3206 1 (L 3201 1)
  (E))))) (N 3259 1 (N 3249 2 (N 3220 2 (N 3215 1 (L 3213 1) (E)) (N 3224 1 (L 3222 1) (E))) (N 3252 1
  (N 3251 2 (L 3250 2) (E)) (N 3257 1 (L 3253 1) (E)))) (N 3308 1 (N 3271 1 (N 3266 1 (L 3264 1) (E)) (N
  3307 1 (L 3273 1) (E))) (N 3311 1 (N 3310 1 (L 3309 1) (E)) (N 4236 2 (L 4235 5) (E)))))) (N 4262 1 (N
  4250 9 (N 4244 17 (N 4241 9 (N 4239 14 (L 4238 7) (L 4240 6)) (N 4243 18 (L 4242 7) (E))) (N 4247 8 (N
  4246 5 (L 4245 18) (E)) (N 4249 9 (L 4248 15) (E)))) (N 4256 3 (N 4253 1 (N 4252 2 (L 4251 1) (E)) (N
  4255 1 (L 4254 2) (E))) (N 4259 2 (N 4258 1 (L 4257 4) (E)) (N 4261 2 (L 4260 1) (E))))) (N 4277 6 (N
  4271 7 (N 4267 2 (N 4266 1 (L 4265 5) (E)) (N 4270 4 (L 4269 6) (E))) (N 4274 18 (N 4273 17 (L 4272 7)
  (E)) (N 4276 17 (L 4275 9) (E)))) (N 4283 1 (N 4280 8 (N 4279 9 (L 4278 18) (E)) (N 4282 1 (L 4281 9)
  (E))) (N 4286 3 (N 4285 2 (L 4284 1) (E)) (N 4288 4 (L 4287 3) (E))))))) (N 4359 4 (N 4331 2 (N 4308 1
  (N 4297 8 (N 4294 10 (N 4291 1 (L 4290 1) (L 4293 3)) (N 4296 11 (L 4295 15) (E))) (N 4300 12 (N 4299
  9 (L 4298 5) (E)) (N 4307 1 (L 4301 1) (E)))) (N 4325 16 (N 4322 6 (N 4315 1 (L 4314 1) (E)) (N 4324 9
  (L 4323 14) (E))) (N 4328 8 (N 4327 11 (L 4326 8) (E)) (N 4330 18 (L 4329 6) (E))))) (N 4345 1 (N 4338
  1 (N 4334 1 (N 4333 1 (L 4332 1) (E)) (N 4337 1 (L 4336 1) (E))) (N 4341 1 (N 4340 1 (L 4339 1) (E))
  (N 4344 1 (L 4343 1) (E)))) (N 4353 9 (N 4348 1 (N 4347 1 (L 4346 1) (E)) (N 4352 8 (L 4351 15) (E)))
  (N 4356 10 (N 4355 7 (L 4354 2) (E)) (N 4358 12 (L 4357 14) (E)))))) (N 4400 10 (N 4388 7 (N 4382 4 (N
  4373 1 (N 4366 1 (L 4365 1) (L 4372 1)) (N 4381 3 (L 4380 4) (E))) (N 4385 15 (N 4384 3 (L 4383 5)
  (E)) (N 4387 2 (L 4386 13) (E)))) (N 4394 18 (N 4391 5 (N 4390 7 (L 4389 6) (E)) (N 4393 1 (L 4392 17)
  (E))) (N 4397 9 (N 4396 8 (L 4395 18) (E)) (N 4399 8 (L 4398 4) (E))))) (N 4413 12 (N 4406 3 (N 4403 2
  (N 4402 2 (L 4401 9) (E)) (N 4405 2 (L 4404 3) (E))) (N 4410 12 (N 4409 13 (L 4407 2) (E)) (N 4412 10
  (L 4411 13) (E)))) (N 4424 1 (N 4416 11 (N 4415 4 (L 4414 7) (E)) (N 4423 1 (L 4417 1) (E))) (N 4438
  16 (N 4431 1 (L 4430 1) (E)) (N 4440 3 (L 4439 7) (E)))))))) (N 4881 1 (N 4569 1 (N 4504 3 (N 4475 1
  (N 4462 3 (N 4453 2 (N 4446 18 (L 4442 15) (L 4448 9)) (N 4460 2 (L 4455 3) (E))) (N 4469 22 (N 4468 7
  (L 4467 9) (E)) (N 4471 9 (L 4470 12) (E)))) (N 4496 8 (N 4484 1 (N 4482 1 (L 4477 1) (E)) (N 4491 1
  (L 4489 1) (E))) (N 4499 12 (N 4498 6 (L 4497 10) (E)) (N 4502 9 (L 4500 19) (E))))) (N 4535 1 (N 4525
  17 (N 4513 2 (N 4511 2 (L 4506 2) (E)) (N 4520 2 (L 4518 2) (E))) (N 4528 7 (N 4527 15 (L 4526 5) (E))
  (N 4533 1 (L 4529 8) (E)))) (N 4555 14 (N 4547 1 (N 4542 1 (L 4540 1) (E)) (N 4554 11 (L 4549 1) (E)))
  (N 4558 13 (N 4557 8 (L 4556 9) (E)) (N 4564 1 (L 4562 1) (E)))))) (N 4699 1 (N 4616 3 (N 4586 21 (N
  4583 6 (N 4576 1 (L 4571 1) (L 4578 1)) (N 4585 3 (L 4584 19) (E))) (N 4613 3 (N 4612 4 (L 4587 2)
  (E)) (N 4615 5 (L 4614 4) (E)))) (N 4678 1 (N 4672 1 (N 4671 1 (L 4670 1) (E)) (N 4674 1 (L 4673 1)
  (E))) (N 4687 1 (N 4685 1 (L 4680 1) (E)) (N 4694 1 (L 4692 1) (E))))) (N 4750 1 (N 4731 2 (N 4728 1
  (N 4703 2 (L 4701 1) (E)) (N 4730 1 (L 4729 1) (E))) (N 4738 1 (N 4736 1 (L 4732 1) (E)) (N 4745 1 (L
  4743 1) (E)))) (N 4790 1 (N 4787 2 (N 4786 1 (L 4752 1) (E)) (N 4789 1 (L 4788 1) (E))) (N 4875 1 (N
  4874 1 (L 4873 1) (E)) (N 4877 1 (L 4876 1) (E))))))) (N 5976 3 (N 5917 10 (N 4935 1 (N 4904 1 (N 4895
  1 (N 4888 1 (L 4883 1) (L 4890 1)) (N 4902 1 (L 4897 1) (E))) (N 4932 1 (N 4931 1 (L 4906 2) (E)) (N
  4934 2 (L 4933 1) (E)))) (N 4955 1 (N 4946 1 (N 4941 1 (L 4939 1) (E)) (N 4953 1 (L 4948 1) (E))) (N
  4991 1 (N 4990 2 (L 4989 1) (E)) (N 4993 1 (L 4992 1) (E))))) (N 5947 2 (N 5927 1 (N 5920 1 (N 5919 2
  (L 5918 11) (E)) (N 5925 1 (L 5921 1) (E))) (N 5939 1 (N 5934 1 (L 5932 1) (E)) (N 5946 8 (L 5941 1)
  (E)))) (N 5956 1 (N 5950 19 (N 5949 1 (L 5948 10) (E)) (N 5954 1 (L 5952 20) (E))) (N 5968 1 (N 5963 1
  (L 5961 1) (E)) (N 5975 12 (L 5970 1) (E)))))) (N 6037 1 (N 6007 1 (N 5992 1 (N 5983 2 (N 5978 2 (L
  5977 2) (L 5979 1)) (N 5990 1 (L 5985 1) (E))) (N 6004 5 (N 5999 1 (L 5997 1) (E)) (N 6006 3 (L 6005
  6) (E)))) (N 6026 1 (N 6014 1 (N 6012 1 (L 6008 1) (E)) (N 6021 1 (L 6019 1) (E))) (N 6034 2 (N 6033 7
  (L 6028 1) (E)) (N 6036 1 (L 6035 2) (E))))) (N 6063 7 (N 6044 1 (N 6041 1 (N 6040 1 (L 6038 1) (E))
  (N 6043 1 (L 6042 1) (E))) (N 6055 1 (N 6050 1 (L 6048 1) (E)) (N 6062 9 (L 6057 1) (E)))) (N 6093 2
  (N 6066 1 (N 6065 1 (L 6064 14) (E)) (N 6092 3 (L 6091 4) (E))) (N 6178 2 (N 6095 1 (L 6094 1) (E)) (N
  6182 1 (L 6180 2) (E)))))))))

private def b16Tree2 : RankBst :=
  open RankBst in
  N 432 8 (N 202 1 (N 80 1 (N 67 16 (N 15 4 (N 9 5 (N 7 4 (L 3 1) (E)) (N 13 1 (L 11 3) (E))) (N 64 6 (N
  63 7 (L 62 2) (E)) (N 66 5 (L 65 7) (E)))) (N 73 16 (N 70 15 (N 69 17 (L 68 1) (E)) (N 72 8 (L 71 8)
  (E))) (N 76 4 (N 75 3 (L 74 11) (E)) (L 77 17)))) (N 185 2 (N 103 1 (N 92 2 (N 88 1 (L 84 1) (E)) (N
  99 1 (L 95 1) (E))) (N 114 1 (N 110 1 (L 107 2) (E)) (N 184 5 (L 118 1) (E)))) (N 191 7 (N 188 13 (N
  187 7 (L 186 6) (E)) (N 190 9 (L 189 6) (E))) (N 194 8 (N 193 5 (L 192 15) (E)) (L 200 17))))) (N 317
  6 (N 236 1 (N 219 1 (N 208 1 (N 206 1 (L 204 1) (E)) (N 217 1 (L 215 2) (E))) (N 230 2 (N 223 1 (L 221
  1) (E)) (N 234 1 (L 232 1) (E)))) (N 312 4 (N 308 1 (N 307 5 (L 238 1) (E)) (N 311 6 (L 309 2) (E)))
  (N 315 13 (N 314 5 (L 313 7) (E)) (L 316 3)))) (N 339 2 (N 323 16 (N 320 4 (N 319 9 (L 318 1) (E)) (N
  322 17 (L 321 7) (E))) (N 336 1 (N 325 5 (L 324 17) (E)) (N 338 1 (L 337 1) (E)))) (N 355 1 (N 352 1
  (N 351 1 (L 340 1) (E)) (N 354 2 (L 353 1) (E))) (N 430 14 (N 429 10 (L 428 3) (E)) (L 431 10)))))) (N
  602 2 (N 552 9 (N 461 1 (N 444 1 (N 435 1 (N 434 9 (L 433 4) (E)) (N 437 1 (L 436 1) (E))) (N 450 1 (N
  448 1 (L 446 1) (E)) (N 459 1 (L 452 1) (E)))) (N 478 1 (N 467 1 (N 465 1 (L 463 1) (E)) (N 476 1 (L
  474 1) (E))) (N 550 6 (N 482 1 (L 480 1) (E)) (L 551 13)))) (N 564 1 (N 558 10 (N 555 11 (N 554 8 (L
  553 15) (E)) (N 557 5 (L 556 7) (E))) (N 561 2 (N 560 13 (L 559 2) (E)) (N 563 2 (L 562 6) (E)))) (N
  583 1 (N 572 2 (N 568 1 (L 565 1) (E)) (N 580 1 (L 576 1) (E))) (N 595 1 (N 591 1 (L 587 2) (E)) (L
  598 1))))) (N 805 6 (N 794 4 (N 676 6 (N 673 8 (N 672 14 (L 606 1) (E)) (N 675 2 (L 674 9) (E))) (N
  679 12 (N 678 14 (L 677 9) (E)) (N 681 18 (L 680 3) (E)))) (N 800 12 (N 797 5 (N 796 4 (L 795 3) (E))
  (N 799 14 (L 798 3) (E))) (N 803 8 (N 802 10 (L 801 2) (E)) (L 804 11)))) (N 846 2 (N 816 17 (N 808 3
  (N 807 9 (L 806 14) (E)) (N 810 7 (L 809 7) (E))) (N 831 2 (N 825 1 (L 824 1) (E)) (N 840 1 (L 839 1)
  (E)))) (N 921 2 (N 918 3 (N 917 11 (L 916 12) (E)) (N 920 2 (L 919 10) (E))) (N 924 1 (N 923 1 (L 922
  1) (E)) (L 925 1))))))

private def b32Tree2 : RankBst :=
  open RankBst in
  N 1886 2 (N 910 2 (N 420 1 (N 168 1 (N 136 29 (N 29 4 (N 15 4 (N 9 5 (N 7 4 (L 3 1) (E)) (N 13 1 (L 11
  3) (E))) (N 23 3 (N 19 5 (L 17 2) (E)) (N 27 25 (L 25 6) (E)))) (N 130 19 (N 127 7 (N 126 7 (L 31 23)
  (E)) (N 129 28 (L 128 27) (E))) (N 133 28 (N 132 7 (L 131 27) (E)) (N 135 5 (L 134 7) (E))))) (N 148 4
  (N 142 12 (N 139 25 (N 138 32 (L 137 8) (E)) (N 141 9 (L 140 14) (E))) (N 145 15 (N 144 31 (L 143 7)
  (E)) (N 147 8 (L 146 20) (E)))) (N 154 30 (N 151 6 (N 150 9 (L 149 8) (E)) (N 153 21 (L 152 3) (E)))
  (N 157 9 (N 156 3 (L 155 14) (E)) (N 164 1 (L 160 1) (E)))))) (N 379 7 (N 215 1 (N 191 1 (N 180 1 (N
  176 1 (L 172 2) (E)) (N 188 2 (L 184 1) (E))) (N 203 2 (N 199 1 (L 195 1) (E)) (N 211 1 (L 207 1)
  (E)))) (N 238 1 (N 226 1 (N 222 1 (L 219 2) (E)) (N 234 2 (L 230 1) (E))) (N 376 2 (N 246 1 (L 242 1)
  (E)) (N 378 6 (L 377 7) (E))))) (N 391 28 (N 385 19 (N 382 1 (N 381 27 (L 380 5) (E)) (N 384 26 (L 383
  28) (E))) (N 388 11 (N 387 27 (L 386 8) (E)) (N 390 4 (L 389 7) (E)))) (N 408 9 (N 394 10 (N 393 7 (L
  392 7) (E)) (N 396 24 (L 395 5) (E))) (N 414 1 (N 412 1 (L 410 1) (E)) (N 418 1 (L 416 1) (E))))))) (N
  650 3 (N 626 5 (N 455 1 (N 443 1 (N 426 1 (N 424 1 (L 422 1) (E)) (N 441 1 (L 439 2) (E))) (N 449 1 (N
  447 1 (L 445 1) (E)) (N 453 1 (L 451 1) (E)))) (N 478 1 (N 472 1 (N 470 2 (L 457 1) (E)) (N 476 1 (L
  474 1) (E))) (N 484 1 (N 482 1 (L 480 1) (E)) (N 488 1 (L 486 1) (E))))) (N 638 11 (N 632 9 (N 629 7
  (N 628 6 (L 627 2) (E)) (N 631 6 (L 630 24) (E))) (N 635 5 (N 634 26 (L 633 7) (E)) (N 637 27 (L 636
  8) (E)))) (N 644 10 (N 641 28 (N 640 18 (L 639 1) (E)) (N 643 26 (L 642 16) (E))) (N 647 8 (N 646 6 (L
  645 19) (E)) (N 649 27 (L 648 13) (E)))))) (N 734 1 (N 672 1 (N 656 14 (N 653 7 (N 652 6 (L 651 11)
  (E)) (N 655 4 (L 654 13) (E))) (N 659 8 (N 658 9 (L 657 28) (E)) (N 661 15 (L 660 9) (E)))) (N 703 1
  (N 690 1 (N 689 2 (L 688 1) (E)) (N 692 1 (L 691 2) (E))) (N 721 1 (N 720 2 (L 719 1) (E)) (N 723 1 (L
  722 2) (E))))) (N 887 27 (N 881 27 (N 878 15 (N 877 21 (L 876 10) (E)) (N 880 7 (L 879 12) (E))) (N
  884 17 (N 883 11 (L 882 30) (E)) (N 886 4 (L 885 6) (E)))) (N 893 1 (N 890 1 (N 889 11 (L 888 3) (E))
  (N 892 1 (L 891 1) (E))) (N 896 1 (N 895 1 (L 894 1) (E)) (L 908 1))))))) (N 1388 16 (N 1145 2 (N 980
  2 (N 945 2 (N 922 1 (N 916 1 (N 914 2 (L 912 1) (E)) (N 920 1 (L 918 2) (E))) (N 939 1 (N 926 1 (L 924
  1) (E)) (N 943 1 (L 941 2) (E)))) (N 957 1 (N 951 1 (N 949 2 (L 947 1) (E)) (N 955 1 (L 953 1) (E)))
  (N 974 1 (N 972 2 (L 970 1) (E)) (N 978 1 (L 976 2) (E))))) (N 1133 28 (N 1127 26 (N 986 1 (N 984 1 (L
  982 1) (E)) (N 1126 24 (L 988 1) (E))) (N 1130 6 (N 1129 16 (L 1128 11) (E)) (N 1132 13 (L 1131 3)
  (E)))) (N 1139 30 (N 1136 13 (N 1135 15 (L 1134 4) (E)) (N 1138 3 (L 1137 18) (E))) (N 1142 3 (N 1141
  28 (L 1140 3) (E)) (N 1144 3 (L 1143 17) (E)))))) (N 1203 3 (N 1157 1 (N 1151 2 (N 1148 2 (N 1147 2 (L
  1146 2) (E)) (N 1150 2 (L 1149 2) (E))) (N 1154 2 (N 1153 2 (L 1152 2) (E)) (N 1156 1 (L 1155 1)
  (E)))) (N 1180 2 (N 1168 1 (N 1164 2 (L 1160 1) (E)) (N 1176 1 (L 1172 3) (E))) (N 1191 1 (N 1188 1 (L
  1184 1) (E)) (N 1199 1 (L 1195 2) (E))))) (N 1376 8 (N 1226 2 (N 1215 1 (N 1211 2 (L 1207 1) (E)) (N
  1222 1 (L 1219 1) (E))) (N 1238 1 (N 1234 3 (L 1230 1) (E)) (N 1246 1 (L 1242 2) (E)))) (N 1382 30 (N
  1379 12 (N 1378 20 (L 1377 2) (E)) (N 1381 11 (L 1380 29) (E))) (N 1385 5 (N 1384 26 (L 1383 4) (E))
  (N 1387 10 (L 1386 13) (E))))))) (N 1635 24 (N 1449 1 (N 1414 2 (N 1394 31 (N 1391 28 (N 1390 5 (L
  1389 30) (E)) (N 1393 26 (L 1392 7) (E))) (N 1408 1 (N 1396 10 (L 1395 19) (E)) (N 1412 1 (L 1410 1)
  (E)))) (N 1426 1 (N 1420 1 (N 1418 1 (L 1416 1) (E)) (N 1424 1 (L 1422 2) (E))) (N 1443 1 (N 1441 1 (L
  1439 1) (E)) (N 1447 1 (L 1445 2) (E))))) (N 1484 2 (N 1472 1 (N 1455 1 (N 1453 2 (L 1451 1) (E)) (N
  1470 1 (L 1457 1) (E))) (N 1478 1 (N 1476 2 (L 1474 1) (E)) (N 1482 1 (L 1480 1) (E)))) (N 1629 2 (N
  1626 3 (N 1488 1 (L 1486 1) (E)) (N 1628 25 (L 1627 5) (E))) (N 1632 9 (N 1631 6 (L 1630 8) (E)) (N
  1634 2 (L 1633 7) (E)))))) (N 1664 9 (N 1647 8 (N 1641 7 (N 1638 20 (N 1637 6 (L 1636 17) (E)) (N 1640
  14 (L 1639 9) (E))) (N 1644 14 (N 1643 26 (L 1642 12) (E)) (N 1646 29 (L 1645 5) (E)))) (N 1653 1 (N
  1650 11 (N 1649 27 (L 1648 13) (E)) (N 1652 16 (L 1651 11) (E))) (N 1656 6 (N 1655 18 (L 1654 30) (E))
  (N 1658 28 (L 1657 28) (E))))) (N 1742 1 (N 1703 1 (N 1688 1 (N 1680 1 (L 1672 1) (E)) (N 1695 2 (L
  1689 1) (E))) (N 1720 1 (N 1719 1 (L 1711 1) (E)) (N 1734 1 (L 1726 2) (E)))) (N 1881 15 (N 1878 8 (N
  1877 10 (L 1876 22) (E)) (N 1880 12 (L 1879 21) (E))) (N 1884 12 (N 1883 12 (L 1882 5) (E)) (L 1885
  2)))))))) (N 2672 9 (N 2376 6 (N 2133 7 (N 1945 1 (N 1910 1 (N 1892 1 (N 1889 2 (N 1888 2 (L 1887 2)
  (E)) (N 1891 1 (L 1890 1) (E))) (N 1895 1 (N 1894 1 (L 1893 1) (E)) (N 1908 1 (L 1896 1) (E)))) (N
  1922 1 (N 1916 1 (N 1914 1 (L 1912 1) (E)) (N 1920 1 (L 1918 1) (E))) (N 1939 1 (N 1926 1 (L 1924 1)
  (E)) (N 1943 1 (L 1941 1) (E))))) (N 1980 1 (N 1957 1 (N 1951 1 (N 1949 1 (L 1947 1) (E)) (N 1955 1 (L
  1953 1) (E))) (N 1974 1 (N 1972 1 (L 1970 1) (E)) (N 1978 1 (L 1976 1) (E)))) (N 2127 5 (N 1986 1 (N
  1984 1 (L 1982 1) (E)) (N 2126 6 (L 1988 1) (E))) (N 2130 8 (N 2129 26 (L 2128 1) (E)) (N 2132 4 (L
  2131 11) (E)))))) (N 2157 28 (N 2145 15 (N 2139 9 (N 2136 3 (N 2135 24 (L 2134 10) (E)) (N 2138 6 (L
  2137 3) (E))) (N 2142 12 (N 2141 7 (L 2140 4) (E)) (N 2144 5 (L 2143 9) (E)))) (N 2151 7 (N 2148 3 (N
  2147 13 (L 2146 29) (E)) (N 2150 11 (L 2149 27) (E))) (N 2154 9 (N 2153 30 (L 2152 25) (E)) (N 2156 23
  (L 2155 18) (E))))) (N 2203 1 (N 2180 1 (N 2168 1 (N 2164 1 (L 2160 1) (E)) (N 2176 1 (L 2172 1) (E)))
  (N 2191 1 (N 2188 2 (L 2184 1) (E)) (N 2199 1 (L 2195 1) (E)))) (N 2226 1 (N 2215 1 (N 2211 1 (L 2207
  1) (E)) (N 2222 1 (L 2219 2) (E))) (N 2238 1 (N 2234 1 (L 2230 1) (E)) (N 2246 1 (L 2242 1) (E)))))))
  (N 2484 2 (N 2414 1 (N 2388 6 (N 2382 18 (N 2379 26 (N 2378 9 (L 2377 24) (E)) (N 2381 11 (L 2380 8)
  (E))) (N 2385 6 (N 2384 10 (L 2383 16) (E)) (N 2387 3 (L 2386 13) (E)))) (N 2394 31 (N 2391 28 (N 2390
  14 (L 2389 13) (E)) (N 2393 4 (L 2392 12) (E))) (N 2408 1 (N 2396 29 (L 2395 15) (E)) (N 2412 1 (L
  2410 1) (E))))) (N 2449 1 (N 2426 1 (N 2420 1 (N 2418 1 (L 2416 1) (E)) (N 2424 1 (L 2422 2) (E))) (N
  2443 1 (N 2441 1 (L 2439 1) (E)) (N 2447 1 (L 2445 1) (E)))) (N 2472 1 (N 2455 1 (N 2453 2 (L 2451 1)
  (E)) (N 2470 1 (L 2457 1) (E))) (N 2478 1 (N 2476 1 (L 2474 1) (E)) (N 2482 1 (L 2480 1) (E)))))) (N
  2649 6 (N 2637 6 (N 2630 3 (N 2626 1 (N 2488 1 (L 2486 1) (E)) (N 2629 5 (L 2628 4) (E))) (N 2633 2 (N
  2632 4 (L 2631 1) (E)) (N 2636 3 (L 2634 5) (E)))) (N 2643 5 (N 2640 23 (N 2639 4 (L 2638 25) (E)) (N
  2642 2 (L 2641 7) (E))) (N 2646 8 (N 2645 24 (L 2644 10) (E)) (N 2648 22 (L 2647 3) (E))))) (N 2661 5
  (N 2655 4 (N 2652 25 (N 2651 1 (L 2650 6) (E)) (N 2654 9 (L 2653 9) (E))) (N 2658 28 (N 2657 7 (L 2656
  23) (E)) (N 2660 28 (L 2659 27) (E)))) (N 2667 8 (N 2664 9 (N 2663 25 (L 2662 8) (E)) (N 2666 15 (L
  2665 7) (E))) (N 2670 21 (N 2669 6 (L 2668 8) (E)) (L 2671 14))))))) (N 3222 1 (N 3127 8 (N 2736 1 (N
  2701 1 (N 2689 1 (N 2675 31 (N 2674 4 (L 2673 12) (E)) (N 2677 24 (L 2676 15) (E))) (N 2695 2 (N 2693
  1 (L 2691 1) (E)) (N 2699 1 (L 2697 1) (E)))) (N 2724 1 (N 2707 1 (N 2705 1 (L 2703 2) (E)) (N 2722 1
  (L 2720 1) (E))) (N 2730 1 (N 2728 1 (L 2726 2) (E)) (N 2734 2 (L 2732 1) (E))))) (N 2886 13 (N 2880
  17 (N 2877 8 (N 2876 25 (L 2738 1) (E)) (N 2879 2 (L 2878 9) (E))) (N 2883 12 (N 2882 14 (L 2881 20)
  (E)) (N 2885 29 (L 2884 14) (E)))) (N 2892 1 (N 2889 1 (N 2888 16 (L 2887 11) (E)) (N 2891 1 (L 2890
  1) (E))) (N 2895 1 (N 2894 1 (L 2893 1) (E)) (N 3126 9 (L 2896 1) (E)))))) (N 3151 6 (N 3139 9 (N 3133
  12 (N 3130 13 (N 3129 10 (L 3128 18) (E)) (N 3132 14 (L 3131 6) (E))) (N 3136 5 (N 3135 29 (L 3134 31)
  (E)) (N 3138 6 (L 3137 11) (E)))) (N 3145 15 (N 3142 17 (N 3141 4 (L 3140 19) (E)) (N 3144 4 (L 3143
  8) (E))) (N 3148 8 (N 3147 8 (L 3146 29) (E)) (N 3150 32 (L 3149 5) (E))))) (N 3180 2 (N 3157 1 (N
  3154 1 (N 3153 30 (L 3152 3) (E)) (N 3156 1 (L 3155 1) (E))) (N 3168 1 (N 3164 2 (L 3160 1) (E)) (N
  3176 1 (L 3172 2) (E)))) (N 3203 2 (N 3191 1 (N 3188 1 (L 3184 1) (E)) (N 3199 1 (L 3195 2) (E))) (N
  3215 1 (N 3211 2 (L 3207 1) (E)) (L 3219 1)))))) (N 3646 12 (N 3393 3 (N 3381 16 (N 3246 1 (N 3234 2
  (N 3230 1 (L 3226 2) (E)) (N 3242 2 (L 3238 1) (E))) (N 3378 14 (N 3377 17 (L 3376 9) (E)) (N 3380 13
  (L 3379 14) (E)))) (N 3387 4 (N 3384 10 (N 3383 4 (L 3382 6) (E)) (N 3386 18 (L 3385 29) (E))) (N 3390
  9 (N 3389 3 (L 3388 16) (E)) (N 3392 7 (L 3391 3) (E))))) (N 3634 10 (N 3628 23 (N 3396 2 (N 3395 2 (L
  3394 2) (E)) (N 3627 3 (L 3626 4) (E))) (N 3631 25 (N 3630 22 (L 3629 10) (E)) (N 3633 21 (L 3632 23)
  (E)))) (N 3640 5 (N 3637 15 (N 3636 22 (L 3635 8) (E)) (N 3639 9 (L 3638 8) (E))) (N 3643 2 (N 3642 21
  (L 3641 12) (E)) (N 3645 7 (L 3644 6) (E)))))) (N 3734 2 (N 3658 1 (N 3652 3 (N 3649 27 (N 3648 4 (L
  3647 17) (E)) (N 3651 20 (L 3650 15) (E))) (N 3655 14 (N 3654 5 (L 3653 30) (E)) (N 3657 11 (L 3656 3)
  (E)))) (N 3695 1 (N 3680 1 (N 3672 2 (L 3664 1) (E)) (N 3689 1 (L 3688 2) (E))) (N 3719 2 (N 3711 1 (L
  3703 2) (E)) (N 3726 1 (L 3720 1) (E))))) (N 3886 2 (N 3880 4 (N 3877 22 (N 3876 23 (L 3742 1) (E)) (N
  3879 6 (L 3878 5) (E))) (N 3883 3 (N 3882 3 (L 3881 3) (E)) (N 3885 2 (L 3884 2) (E)))) (N 3892 1 (N
  3889 1 (N 3888 2 (L 3887 2) (E)) (N 3891 1 (L 3890 1) (E))) (N 3895 1 (N 3894 1 (L 3893 1) (E)) (L
  3896 1))))))))

private def b64Tree2_s0 : RankBst :=
  open RankBst in
  N 830 1 (N 320 1 (N 271 53 (N 53 1 (N 29 4 (N 15 4 (N 9 5 (N 7 4 (L 3 1) (E)) (N 13 1 (L 11 3) (E))) (N
  23 3 (N 19 5 (L 17 2) (E)) (N 27 40 (L 25 6) (E)))) (N 41 39 (N 35 2 (N 33 7 (L 31 38) (E)) (N 39 10 (L
  37 5) (E))) (N 47 37 (N 45 3 (L 43 8) (E)) (N 51 6 (L 49 6) (E))))) (N 260 40 (N 254 7 (N 59 9 (N 57 9
  (L 55 40) (E)) (N 63 38 (L 61 4) (E))) (N 257 43 (N 256 42 (L 255 43) (E)) (N 259 8 (L 258 5) (E)))) (N
  266 6 (N 263 15 (N 262 7 (L 261 9) (E)) (N 265 8 (L 264 8) (E))) (N 269 9 (N 268 14 (L 267 21) (E)) (L
  270 12))))) (N 295 7 (N 283 50 (N 277 54 (N 274 39 (N 273 15 (L 272 46) (E)) (N 276 32 (L 275 27) (E)))
  (N 280 35 (N 279 7 (L 278 18) (E)) (N 282 9 (L 281 40) (E)))) (N 289 36 (N 286 26 (N 285 55 (L 284 14)
  (E)) (N 288 12 (L 287 48) (E))) (N 292 29 (N 291 12 (L 290 41) (E)) (N 294 5 (L 293 51) (E))))) (N 307
  11 (N 301 37 (N 298 8 (N 297 27 (L 296 44) (E)) (N 300 10 (L 299 25) (E))) (N 304 47 (N 303 9 (L 302 8)
  (E)) (N 306 11 (L 305 30) (E)))) (N 313 9 (N 310 11 (N 309 8 (L 308 10) (E)) (N 312 45 (L 311 5) (E)))
  (N 316 21 (N 315 50 (L 314 33) (E)) (L 317 38)))))) (N 760 7 (N 415 1 (N 368 1 (N 344 1 (N 332 2 (N 328
  1 (L 324 1) (E)) (N 340 1 (L 336 1) (E))) (N 356 1 (N 352 1 (L 348 2) (E)) (N 364 2 (L 360 1) (E)))) (N
  391 1 (N 380 3 (N 376 1 (L 372 1) (E)) (N 387 1 (L 383 1) (E))) (N 403 1 (N 399 1 (L 395 2) (E)) (N 411
  2 (L 407 1) (E))))) (N 462 1 (N 439 1 (N 427 2 (N 423 1 (L 419 1) (E)) (N 435 1 (L 431 1) (E))) (N 450
  1 (N 446 1 (L 443 3) (E)) (N 458 2 (L 454 1) (E)))) (N 486 1 (N 474 2 (N 470 1 (L 466 1) (E)) (N 482 1
  (L 478 1) (E))) (N 498 1 (N 494 1 (L 490 2) (E)) (L 502 1))))) (N 783 8 (N 772 47 (N 766 16 (N 763 43
  (N 762 42 (L 761 7) (E)) (N 765 42 (L 764 34) (E))) (N 769 5 (N 768 7 (L 767 43) (E)) (N 771 8 (L 770
  44) (E)))) (N 778 46 (N 775 9 (N 774 14 (L 773 40) (E)) (N 777 7 (L 776 12) (E))) (N 781 8 (N 780 20 (L
  779 15) (E)) (L 782 49)))) (N 795 53 (N 789 14 (N 786 52 (N 785 6 (L 784 18) (E)) (N 788 45 (L 787 21)
  (E))) (N 792 26 (N 791 9 (L 790 31) (E)) (N 794 12 (L 793 12) (E)))) (N 801 39 (N 798 6 (N 797 46 (L
  796 9) (E)) (N 800 5 (L 799 15) (E))) (N 826 1 (N 824 38 (L 802 56) (E)) (L 828 1))))))) (N 1299 12 (N
  966 1 (N 899 1 (N 854 2 (N 842 1 (N 836 1 (N 834 1 (L 832 1) (E)) (N 840 1 (L 838 1) (E))) (N 848 1 (N
  846 1 (L 844 1) (E)) (N 852 1 (L 850 1) (E)))) (N 887 3 (N 860 1 (N 858 1 (L 856 1) (E)) (N 864 1 (L
  862 1) (E))) (N 893 1 (N 891 1 (L 889 1) (E)) (N 897 1 (L 895 1) (E))))) (N 923 1 (N 911 1 (N 905 1 (N
  903 1 (L 901 1) (E)) (N 909 1 (L 907 1) (E))) (N 917 2 (N 915 1 (L 913 1) (E)) (N 921 1 (L 919 1)
  (E)))) (N 956 1 (N 950 3 (N 927 1 (L 925 1) (E)) (N 954 1 (L 952 1) (E))) (N 962 1 (N 960 1 (L 958 1)
  (E)) (L 964 1))))) (N 1276 8 (N 990 1 (N 978 1 (N 972 1 (N 970 1 (L 968 1) (E)) (N 976 1 (L 974 1)
  (E))) (N 984 1 (N 982 1 (L 980 2) (E)) (N 988 1 (L 986 1) (E)))) (N 1271 42 (N 1268 6 (N 1267 7 (L 1266
  2) (E)) (N 1270 5 (L 1269 7) (E))) (N 1274 41 (N 1273 43 (L 1272 1) (E)) (L 1275 34)))) (N 1288 3 (N
  1282 7 (N 1279 16 (N 1278 11 (L 1277 42) (E)) (N 1281 43 (L 1280 4) (E))) (N 1285 5 (N 1284 10 (L 1283
  7) (E)) (N 1287 44 (L 1286 39) (E)))) (N 1294 9 (N 1291 47 (N 1290 3 (L 1289 8) (E)) (N 1293 40 (L 1292
  6) (E))) (N 1297 9 (N 1296 4 (L 1295 14) (E)) (L 1298 7)))))) (N 1456 2 (N 1323 45 (N 1311 49 (N 1305
  15 (N 1302 24 (N 1301 7 (L 1300 12) (E)) (N 1304 5 (L 1303 46) (E))) (N 1308 44 (N 1307 20 (L 1306 15)
  (E)) (N 1310 13 (L 1309 8) (E)))) (N 1317 6 (N 1314 42 (N 1313 8 (L 1312 3) (E)) (N 1316 11 (L 1315 18)
  (E))) (N 1320 40 (N 1319 52 (L 1318 18) (E)) (N 1322 45 (L 1321 21) (E))))) (N 1360 1 (N 1329 9 (N 1326
  33 (N 1325 14 (L 1324 9) (E)) (N 1328 38 (L 1327 31) (E))) (N 1332 38 (N 1331 37 (L 1330 55) (E)) (N
  1344 1 (L 1333 10) (E)))) (N 1396 2 (N 1393 2 (N 1392 2 (L 1376 1) (E)) (N 1395 3 (L 1394 2) (E))) (N
  1439 1 (N 1423 1 (L 1407 1) (E)) (L 1455 2))))) (N 1788 24 (N 1777 42 (N 1502 1 (N 1459 2 (N 1458 3 (L
  1457 2) (E)) (N 1486 1 (L 1470 1) (E))) (N 1774 42 (N 1773 12 (L 1772 36) (E)) (N 1776 51 (L 1775 26)
  (E)))) (N 1783 54 (N 1780 7 (N 1779 19 (L 1778 11) (E)) (N 1782 20 (L 1781 10) (E))) (N 1786 50 (N 1785
  40 (L 1784 28) (E)) (L 1787 9)))) (N 1800 1 (N 1794 32 (N 1791 51 (N 1790 46 (L 1789 17) (E)) (N 1793 8
  (L 1792 6) (E))) (N 1797 11 (N 1796 59 (L 1795 37) (E)) (N 1799 21 (L 1798 35) (E)))) (N 1806 1 (N 1803
  1 (N 1802 1 (L 1801 1) (E)) (N 1805 1 (L 1804 1) (E))) (N 1809 1 (N 1808 1 (L 1807 1) (E)) (L 1810
  1)))))))

private def b64Tree2_s1 : RankBst :=
  open RankBst in
  N 2792 41 (N 2304 35 (N 1964 2 (N 1876 1 (N 1852 1 (N 1840 1 (N 1814 1 (N 1813 1 (L 1812 1) (E)) (N
  1838 2 (L 1836 1) (E))) (N 1846 2 (N 1844 1 (L 1842 2) (E)) (N 1850 3 (L 1848 1) (E)))) (N 1864 1 (N
  1858 2 (N 1856 1 (L 1854 2) (E)) (N 1862 2 (L 1860 1) (E))) (N 1870 1 (N 1868 1 (L 1866 1) (E)) (N 1874
  1 (L 1872 1) (E))))) (N 1921 2 (N 1909 2 (N 1903 1 (N 1901 2 (L 1899 1) (E)) (N 1907 1 (L 1905 2) (E)))
  (N 1915 1 (N 1913 3 (L 1911 1) (E)) (N 1919 1 (L 1917 2) (E)))) (N 1933 1 (N 1927 1 (N 1925 2 (L 1923
  1) (E)) (N 1931 1 (L 1929 1) (E))) (N 1939 1 (N 1937 1 (L 1935 1) (E)) (L 1962 1))))) (N 2281 43 (N
  1988 2 (N 1976 3 (N 1970 1 (N 1968 2 (L 1966 1) (E)) (N 1974 1 (L 1972 2) (E))) (N 1982 1 (N 1980 2 (L
  1978 1) (E)) (N 1986 1 (L 1984 2) (E)))) (N 2000 1 (N 1994 1 (N 1992 1 (L 1990 1) (E)) (N 1998 1 (L
  1996 1) (E))) (N 2279 31 (N 2278 41 (L 2002 1) (E)) (L 2280 3)))) (N 2293 55 (N 2287 51 (N 2284 45 (N
  2283 18 (L 2282 15) (E)) (N 2286 17 (L 2285 43) (E))) (N 2290 11 (N 2289 8 (L 2288 5) (E)) (N 2292 14
  (L 2291 21) (E)))) (N 2299 25 (N 2296 46 (N 2295 6 (L 2294 48) (E)) (N 2298 10 (L 2297 51) (E))) (N
  2302 23 (N 2301 18 (L 2300 8) (E)) (L 2303 5)))))) (N 2380 2 (N 2328 2 (N 2316 2 (N 2310 6 (N 2307 16
  (N 2306 21 (L 2305 7) (E)) (N 2309 38 (L 2308 14) (E))) (N 2313 36 (N 2312 12 (L 2311 5) (E)) (N 2315 4
  (L 2314 14) (E)))) (N 2322 2 (N 2319 2 (N 2318 2 (L 2317 2) (E)) (N 2321 2 (L 2320 2) (E))) (N 2325 2
  (N 2324 2 (L 2323 2) (E)) (N 2327 2 (L 2326 2) (E))))) (N 2340 1 (N 2334 2 (N 2331 2 (N 2330 2 (L 2329
  2) (E)) (N 2333 2 (L 2332 2) (E))) (N 2337 1 (N 2336 1 (L 2335 1) (E)) (N 2339 1 (L 2338 1) (E)))) (N
  2360 1 (N 2348 2 (N 2344 1 (L 2341 1) (E)) (N 2356 3 (L 2352 1) (E))) (N 2372 3 (N 2368 1 (L 2364 2)
  (E)) (L 2376 1))))) (N 2470 1 (N 2427 2 (N 2404 1 (N 2392 1 (N 2388 2 (L 2384 1) (E)) (N 2400 1 (L 2396
  2) (E))) (N 2415 1 (N 2411 2 (L 2407 1) (E)) (N 2423 1 (L 2419 3) (E)))) (N 2451 2 (N 2439 1 (N 2435 3
  (L 2431 1) (E)) (N 2447 1 (L 2443 2) (E))) (N 2463 1 (N 2459 2 (L 2455 1) (E)) (L 2467 1)))) (N 2518 1
  (N 2494 1 (N 2482 3 (N 2478 1 (L 2474 2) (E)) (N 2490 2 (L 2486 1) (E))) (N 2506 2 (N 2502 1 (L 2498 3)
  (E)) (N 2514 2 (L 2510 1) (E)))) (N 2787 4 (N 2784 2 (N 2526 1 (L 2522 2) (E)) (N 2786 11 (L 2785 12)
  (E))) (N 2790 45 (N 2789 25 (L 2788 5) (E)) (L 2791 43))))))) (N 3006 1 (N 2872 1 (N 2816 7 (N 2804 39
  (N 2798 9 (N 2795 18 (N 2794 5 (L 2793 34) (E)) (N 2797 8 (L 2796 11) (E))) (N 2801 53 (N 2800 7 (L
  2799 43) (E)) (N 2803 15 (L 2802 46) (E)))) (N 2810 16 (N 2807 8 (N 2806 49 (L 2805 44) (E)) (N 2809 47
  (L 2808 3) (E))) (N 2813 50 (N 2812 9 (L 2811 11) (E)) (N 2815 9 (L 2814 14) (E))))) (N 2850 1 (N 2822
  10 (N 2819 36 (N 2818 9 (L 2817 24) (E)) (N 2821 12 (L 2820 24) (E))) (N 2825 20 (N 2824 15 (L 2823 15)
  (E)) (N 2848 1 (L 2826 10) (E)))) (N 2862 2 (N 2856 1 (N 2854 2 (L 2852 1) (E)) (N 2860 1 (L 2858 1)
  (E))) (N 2868 1 (N 2866 1 (L 2864 1) (E)) (L 2870 2))))) (N 2939 1 (N 2917 2 (N 2884 1 (N 2878 2 (N
  2876 1 (L 2874 1) (E)) (N 2882 1 (L 2880 1) (E))) (N 2911 1 (N 2888 1 (L 2886 2) (E)) (N 2915 1 (L 2913
  1) (E)))) (N 2929 1 (N 2923 1 (N 2921 1 (L 2919 1) (E)) (N 2927 1 (L 2925 2) (E))) (N 2935 1 (N 2933 2
  (L 2931 1) (E)) (L 2937 1)))) (N 2984 1 (N 2951 1 (N 2945 1 (N 2943 1 (L 2941 2) (E)) (N 2949 2 (L 2947
  1) (E))) (N 2978 1 (N 2976 1 (L 2974 1) (E)) (N 2982 1 (L 2980 2) (E)))) (N 2996 2 (N 2990 1 (N 2988 2
  (L 2986 1) (E)) (N 2994 1 (L 2992 1) (E))) (N 3002 1 (N 3000 1 (L 2998 1) (E)) (L 3004 2)))))) (N 3332
  44 (N 3309 34 (N 3297 7 (N 3291 2 (N 3012 2 (N 3010 1 (L 3008 1) (E)) (N 3290 5 (L 3014 1) (E))) (N
  3294 39 (N 3293 7 (L 3292 6) (E)) (N 3296 9 (L 3295 6) (E)))) (N 3303 1 (N 3300 8 (N 3299 5 (L 3298 41)
  (E)) (N 3302 11 (L 3301 42) (E))) (N 3306 31 (N 3305 43 (L 3304 33) (E)) (N 3308 10 (L 3307 41) (E)))))
  (N 3321 43 (N 3315 11 (N 3312 13 (N 3311 8 (L 3310 15) (E)) (N 3314 3 (L 3313 42) (E))) (N 3318 28 (N
  3317 16 (L 3316 6) (E)) (N 3320 14 (L 3319 4) (E)))) (N 3327 10 (N 3324 12 (N 3323 7 (L 3322 43) (E))
  (N 3326 24 (L 3325 7) (E))) (N 3330 15 (N 3329 5 (L 3328 46) (E)) (L 3331 39))))) (N 3360 38 (N 3344 6
  (N 3338 18 (N 3335 3 (N 3334 13 (L 3333 44) (E)) (N 3337 8 (L 3336 20) (E))) (N 3341 47 (N 3340 11 (L
  3339 3) (E)) (N 3343 6 (L 3342 18) (E)))) (N 3350 14 (N 3347 9 (N 3346 45 (L 3345 40) (E)) (N 3349 14
  (L 3348 9) (E))) (N 3353 9 (N 3352 19 (L 3351 4) (E)) (L 3354 9)))) (N 3447 1 (N 3408 1 (N 3384 1 (N
  3376 1 (L 3368 1) (E)) (N 3400 1 (L 3392 1) (E))) (N 3423 3 (N 3417 2 (L 3416 1) (E)) (N 3439 1 (L 3431
  1) (E)))) (N 3486 3 (N 3471 1 (N 3463 1 (L 3455 1) (E)) (N 3480 2 (L 3479 1) (E))) (N 3510 1 (N 3502 1
  (L 3494 1) (E)) (L 3518 1)))))))

private def b64Tree2_s2 : RankBst :=
  open RankBst in
  N 4424 1 (N 3998 1 (N 3864 1 (N 3818 2 (N 3806 15 (N 3800 22 (N 3797 36 (N 3796 10 (L 3534 1) (E)) (N
  3799 12 (L 3798 30) (E))) (N 3803 26 (N 3802 45 (L 3801 42) (E)) (N 3805 51 (L 3804 17) (E)))) (N 3812
  12 (N 3809 11 (N 3808 8 (L 3807 42) (E)) (N 3811 19 (L 3810 50) (E))) (N 3815 2 (N 3814 22 (L 3813 7)
  (E)) (N 3817 2 (L 3816 2) (E))))) (N 3830 1 (N 3824 1 (N 3821 2 (N 3820 2 (L 3819 2) (E)) (N 3823 2 (L
  3822 2) (E))) (N 3827 1 (N 3826 1 (L 3825 1) (E)) (N 3829 1 (L 3828 1) (E)))) (N 3836 1 (N 3833 1 (N
  3832 1 (L 3831 1) (E)) (N 3835 1 (L 3834 1) (E))) (N 3860 1 (N 3838 1 (L 3837 1) (E)) (L 3862 2))))) (N
  3931 1 (N 3888 1 (N 3876 1 (N 3870 2 (N 3868 1 (L 3866 3) (E)) (N 3874 3 (L 3872 1) (E))) (N 3882 2 (N
  3880 1 (L 3878 2) (E)) (N 3886 2 (L 3884 1) (E)))) (N 3900 1 (N 3894 1 (N 3892 1 (L 3890 1) (E)) (N
  3898 1 (L 3896 1) (E))) (N 3927 1 (N 3925 2 (L 3923 1) (E)) (L 3929 3)))) (N 3955 1 (N 3943 1 (N 3937 3
  (N 3935 1 (L 3933 2) (E)) (N 3941 2 (L 3939 1) (E))) (N 3949 2 (N 3947 1 (L 3945 2) (E)) (N 3953 1 (L
  3951 1) (E)))) (N 3988 2 (N 3961 1 (N 3959 1 (L 3957 1) (E)) (N 3986 1 (L 3963 1) (E))) (N 3994 1 (N
  3992 3 (L 3990 1) (E)) (L 3996 2)))))) (N 4334 43 (N 4311 15 (N 4022 1 (N 4010 1 (N 4004 2 (N 4002 1 (L
  4000 3) (E)) (N 4008 2 (L 4006 1) (E))) (N 4016 1 (N 4014 1 (L 4012 2) (E)) (N 4020 1 (L 4018 1) (E))))
  (N 4305 7 (N 4302 5 (N 4026 1 (L 4024 1) (E)) (N 4304 11 (L 4303 41) (E))) (N 4308 9 (N 4307 3 (L 4306
  39) (E)) (N 4310 24 (L 4309 7) (E))))) (N 4323 5 (N 4317 43 (N 4314 18 (N 4313 42 (L 4312 13) (E)) (N
  4316 33 (L 4315 45) (E))) (N 4320 46 (N 4319 17 (L 4318 31) (E)) (N 4322 7 (L 4321 34) (E)))) (N 4329
  16 (N 4326 13 (N 4325 42 (L 4324 13) (E)) (N 4328 52 (L 4327 11) (E))) (N 4332 14 (N 4331 14 (L 4330
  28) (E)) (L 4333 43))))) (N 4357 40 (N 4346 49 (N 4340 46 (N 4337 7 (N 4336 9 (L 4335 48) (E)) (N 4339
  46 (L 4338 8) (E))) (N 4343 10 (N 4342 9 (L 4341 5) (E)) (N 4345 44 (L 4344 20) (E)))) (N 4352 23 (N
  4349 8 (N 4348 20 (L 4347 8) (E)) (N 4351 23 (L 4350 18) (E))) (N 4355 35 (N 4354 5 (L 4353 47) (E)) (L
  4356 6)))) (N 4380 1 (N 4363 14 (N 4360 21 (N 4359 21 (L 4358 11) (E)) (N 4362 14 (L 4361 14) (E))) (N
  4368 1 (N 4365 9 (L 4364 19) (E)) (N 4376 1 (L 4372 1) (E)))) (N 4404 1 (N 4392 1 (N 4388 1 (L 4384 1)
  (E)) (N 4400 1 (L 4396 2) (E))) (N 4416 1 (N 4412 1 (L 4408 1) (E)) (L 4420 1))))))) (N 4906 1 (N 4822
  14 (N 4518 1 (N 4471 1 (N 4447 1 (N 4435 1 (N 4431 1 (L 4428 2) (E)) (N 4443 1 (L 4439 1) (E))) (N 4459
  2 (N 4455 1 (L 4451 1) (E)) (N 4467 1 (L 4463 1) (E)))) (N 4494 1 (N 4483 1 (N 4479 1 (L 4475 1) (E))
  (N 4491 2 (L 4487 1) (E))) (N 4506 1 (N 4502 1 (L 4498 1) (E)) (N 4514 1 (L 4510 1) (E))))) (N 4811 31
  (N 4542 1 (N 4530 1 (N 4526 1 (L 4522 2) (E)) (N 4538 1 (L 4534 1) (E))) (N 4808 39 (N 4550 1 (L 4546
  1) (E)) (N 4810 11 (L 4809 41) (E)))) (N 4817 15 (N 4814 28 (N 4813 3 (L 4812 15) (E)) (N 4816 24 (L
  4815 43) (E))) (N 4820 18 (N 4819 18 (L 4818 13) (E)) (L 4821 45))))) (N 4845 46 (N 4834 52 (N 4828 6
  (N 4825 17 (N 4824 48 (L 4823 43) (E)) (N 4827 51 (L 4826 46) (E))) (N 4831 8 (N 4830 30 (L 4829 5)
  (E)) (N 4833 11 (L 4832 13) (E)))) (N 4840 24 (N 4837 14 (N 4836 5 (L 4835 21) (E)) (N 4839 55 (L 4838
  6) (E))) (N 4843 6 (N 4842 9 (L 4841 48) (E)) (L 4844 4)))) (N 4884 1 (N 4872 1 (N 4848 4 (N 4847 51 (L
  4846 10) (E)) (N 4850 20 (L 4849 10) (E))) (N 4878 1 (N 4876 1 (L 4874 1) (E)) (N 4882 1 (L 4880 1)
  (E)))) (N 4896 1 (N 4890 1 (N 4888 1 (L 4886 2) (E)) (N 4894 1 (L 4892 1) (E))) (N 4902 3 (N 4900 1 (L
  4898 1) (E)) (L 4904 1)))))) (N 5316 1 (N 4975 1 (N 4951 1 (N 4939 1 (N 4912 1 (N 4910 1 (L 4908 1)
  (E)) (N 4937 1 (L 4935 1) (E))) (N 4945 1 (N 4943 1 (L 4941 1) (E)) (N 4949 2 (L 4947 1) (E)))) (N 4963
  1 (N 4957 1 (N 4955 1 (L 4953 1) (E)) (N 4961 1 (L 4959 1) (E))) (N 4969 1 (N 4967 1 (L 4965 3) (E)) (N
  4973 1 (L 4971 1) (E))))) (N 5020 1 (N 5008 1 (N 5002 1 (N 5000 1 (L 4998 1) (E)) (N 5006 1 (L 5004 1)
  (E))) (N 5014 1 (N 5012 2 (L 5010 1) (E)) (N 5018 1 (L 5016 1) (E)))) (N 5032 1 (N 5026 1 (N 5024 1 (L
  5022 1) (E)) (N 5030 1 (L 5028 3) (E))) (N 5038 1 (N 5036 1 (L 5034 1) (E)) (L 5315 5))))) (N 5341 1 (N
  5329 7 (N 5323 39 (N 5320 4 (N 5319 6 (L 5317 2) (E)) (N 5322 5 (L 5321 7) (E))) (N 5326 1 (N 5325 6 (L
  5324 3) (E)) (N 5328 4 (L 5327 9) (E)))) (N 5336 3 (N 5332 5 (N 5331 41 (L 5330 2) (E)) (N 5335 8 (L
  5333 5) (E))) (N 5339 11 (N 5338 6 (L 5337 42) (E)) (L 5340 40)))) (N 5353 34 (N 5347 31 (N 5344 38 (N
  5343 33 (L 5342 4) (E)) (N 5346 7 (L 5345 43) (E))) (N 5350 5 (N 5349 41 (L 5348 2) (E)) (N 5352 10 (L
  5351 10) (E)))) (N 5359 13 (N 5356 8 (N 5355 15 (L 5354 39) (E)) (N 5358 3 (L 5357 8) (E))) (N 5362 6
  (N 5361 42 (L 5360 37) (E)) (L 5363 3)))))))

private def b64Tree2_s3 : RankBst :=
  open RankBst in
  N 6331 11 (N 5837 41 (N 5453 1 (N 5388 37 (N 5376 38 (N 5370 9 (N 5367 6 (N 5366 1 (L 5365 11) (E)) (N
  5369 16 (L 5368 40) (E))) (N 5373 4 (N 5372 9 (L 5371 28) (E)) (N 5375 14 (L 5374 4) (E)))) (N 5382 54
  (N 5379 8 (N 5378 9 (L 5377 43) (E)) (N 5381 15 (L 5380 9) (E))) (N 5385 36 (N 5384 55 (L 5383 40) (E))
  (N 5387 27 (L 5386 51) (E))))) (N 5442 1 (N 5394 12 (N 5391 9 (N 5390 8 (L 5389 30) (E)) (N 5393 48 (L
  5392 38) (E))) (N 5397 22 (N 5396 10 (L 5395 12) (E)) (N 5441 1 (L 5440 1) (E)))) (N 5448 1 (N 5445 1
  (N 5444 1 (L 5443 2) (E)) (N 5447 2 (L 5446 1) (E))) (N 5451 2 (N 5450 1 (L 5449 1) (E)) (L 5452 1)))))
  (N 5518 3 (N 5507 1 (N 5459 2 (N 5456 1 (N 5455 3 (L 5454 1) (E)) (N 5458 1 (L 5457 1) (E))) (N 5504 1
  (N 5503 1 (L 5460 1) (E)) (N 5506 2 (L 5505 1) (E)))) (N 5513 1 (N 5510 2 (N 5509 1 (L 5508 1) (E)) (N
  5512 1 (L 5511 1) (E))) (N 5516 1 (N 5515 1 (L 5514 2) (E)) (L 5517 1)))) (N 5826 45 (N 5820 8 (N 5521
  1 (N 5520 1 (L 5519 1) (E)) (N 5523 1 (L 5522 2) (E))) (N 5823 12 (N 5822 35 (L 5821 2) (E)) (N 5825 11
  (L 5824 44) (E)))) (N 5832 16 (N 5829 5 (N 5828 41 (L 5827 4) (E)) (N 5831 25 (L 5830 13) (E))) (N 5835
  43 (N 5834 50 (L 5833 45) (E)) (L 5836 7)))))) (N 5949 3 (N 5861 1 (N 5849 1 (N 5843 18 (N 5840 10 (N
  5839 34 (L 5838 46) (E)) (N 5842 13 (L 5841 5) (E))) (N 5846 6 (N 5845 11 (L 5844 47) (E)) (N 5848 1 (L
  5847 8) (E)))) (N 5855 1 (N 5852 1 (N 5851 1 (L 5850 1) (E)) (N 5854 1 (L 5853 1) (E))) (N 5858 1 (N
  5857 1 (L 5856 1) (E)) (N 5860 1 (L 5859 1) (E))))) (N 5906 2 (N 5894 2 (N 5888 1 (N 5886 55 (L 5884 1)
  (E)) (N 5892 1 (L 5890 2) (E))) (N 5900 1 (N 5898 2 (L 5896 1) (E)) (N 5904 1 (L 5902 2) (E)))) (N 5918
  1 (N 5912 1 (N 5910 2 (L 5908 1) (E)) (N 5916 1 (L 5914 1) (E))) (N 5924 1 (N 5922 1 (L 5920 1) (E)) (L
  5947 1))))) (N 6016 2 (N 5973 2 (N 5961 2 (N 5955 1 (N 5953 2 (L 5951 1) (E)) (N 5959 1 (L 5957 2)
  (E))) (N 5967 1 (N 5965 2 (L 5963 1) (E)) (N 5971 1 (L 5969 2) (E)))) (N 5985 1 (N 5979 1 (N 5977 1 (L
  5975 1) (E)) (N 5983 1 (L 5981 1) (E))) (N 6012 3 (N 6010 1 (L 5987 1) (E)) (L 6014 1)))) (N 6040 1 (N
  6028 2 (N 6022 1 (N 6020 2 (L 6018 1) (E)) (N 6026 1 (L 6024 2) (E))) (N 6034 1 (N 6032 2 (L 6030 1)
  (E)) (N 6038 1 (L 6036 2) (E)))) (N 6326 8 (N 6046 1 (N 6044 1 (L 6042 1) (E)) (N 6050 1 (L 6048 1)
  (E))) (N 6329 12 (N 6328 6 (L 6327 10) (E)) (L 6330 44))))))) (N 6526 1 (N 6378 16 (N 6355 9 (N 6343 7
  (N 6337 25 (N 6334 17 (N 6333 4 (L 6332 9) (E)) (N 6336 8 (L 6335 15) (E))) (N 6340 4 (N 6339 45 (L
  6338 6) (E)) (N 6342 48 (L 6341 19) (E)))) (N 6349 18 (N 6346 10 (N 6345 15 (L 6344 10) (E)) (N 6348 13
  (L 6347 5) (E))) (N 6352 16 (N 6351 8 (L 6350 47) (E)) (N 6354 9 (L 6353 7) (E))))) (N 6367 56 (N 6361
  53 (N 6358 19 (N 6357 9 (L 6356 4) (E)) (N 6360 19 (L 6359 48) (E))) (N 6364 10 (N 6363 46 (L 6362 22)
  (E)) (N 6366 32 (L 6365 15) (E)))) (N 6373 7 (N 6370 13 (N 6369 25 (L 6368 44) (E)) (N 6372 3 (L 6371
  49) (E))) (N 6376 47 (N 6375 10 (L 6374 10) (E)) (L 6377 11))))) (N 6436 2 (N 6392 1 (N 6384 1 (N 6381
  11 (N 6380 16 (L 6379 16) (E)) (N 6383 1 (L 6382 57) (E))) (N 6387 1 (N 6386 1 (L 6385 1) (E)) (N 6389
  1 (L 6388 1) (E)))) (N 6416 1 (N 6404 2 (N 6400 1 (L 6396 2) (E)) (N 6412 2 (L 6408 1) (E))) (N 6428 2
  (N 6424 1 (L 6420 2) (E)) (L 6432 1)))) (N 6483 2 (N 6459 2 (N 6448 1 (N 6444 2 (L 6440 1) (E)) (N 6455
  1 (L 6452 1) (E))) (N 6471 1 (N 6467 2 (L 6463 1) (E)) (N 6479 1 (L 6475 2) (E)))) (N 6507 2 (N 6495 1
  (N 6491 2 (L 6487 1) (E)) (N 6503 1 (L 6499 2) (E))) (N 6518 1 (N 6515 1 (L 6511 1) (E)) (L 6522
  2)))))) (N 6866 3 (N 6843 5 (N 6574 1 (N 6550 1 (N 6538 2 (N 6534 1 (L 6530 2) (E)) (N 6546 2 (L 6542
  1) (E))) (N 6562 2 (N 6558 1 (L 6554 2) (E)) (N 6570 2 (L 6566 1) (E)))) (N 6837 47 (N 6834 16 (N 6833
  29 (L 6832 32) (E)) (N 6836 44 (L 6835 19) (E))) (N 6840 22 (N 6839 14 (L 6838 6) (E)) (N 6842 49 (L
  6841 7) (E))))) (N 6855 4 (N 6849 4 (N 6846 9 (N 6845 21 (L 6844 52) (E)) (N 6848 6 (L 6847 5) (E))) (N
  6852 39 (N 6851 4 (L 6850 22) (E)) (N 6854 13 (L 6853 4) (E)))) (N 6861 3 (N 6858 3 (N 6857 3 (L 6856
  5) (E)) (N 6860 3 (L 6859 3) (E))) (N 6864 3 (N 6863 3 (L 6862 3) (E)) (L 6865 3))))) (N 6926 3 (N 6904
  1 (N 6872 2 (N 6869 3 (N 6868 3 (L 6867 3) (E)) (N 6871 2 (L 6870 2) (E))) (N 6898 1 (N 6896 1 (L 6873
  2) (E)) (N 6902 2 (L 6900 1) (E)))) (N 6916 1 (N 6910 3 (N 6908 1 (L 6906 1) (E)) (N 6914 1 (L 6912 1)
  (E))) (N 6922 1 (N 6920 1 (L 6918 2) (E)) (L 6924 1)))) (N 6971 1 (N 6959 1 (N 6932 1 (N 6930 1 (L 6928
  1) (E)) (N 6936 1 (L 6934 2) (E))) (N 6965 2 (N 6963 1 (L 6961 1) (E)) (N 6969 1 (L 6967 1) (E)))) (N
  6983 1 (N 6977 1 (N 6975 1 (L 6973 3) (E)) (N 6981 2 (L 6979 1) (E))) (N 6989 3 (N 6987 1 (L 6985 1)
  (E)) (L 6991 1)))))))

private def b64Tree2_s4 : RankBst :=
  open RankBst in
  N 7989 1 (N 7440 1 (N 7360 13 (N 7062 1 (N 7038 1 (N 7026 1 (N 6999 1 (N 6997 2 (L 6995 1) (E)) (N 7024
  1 (L 7022 1) (E))) (N 7032 1 (N 7030 1 (L 7028 2) (E)) (N 7036 3 (L 7034 1) (E)))) (N 7050 1 (N 7044 2
  (N 7042 1 (L 7040 1) (E)) (N 7048 1 (L 7046 1) (E))) (N 7056 1 (N 7054 1 (L 7052 3) (E)) (N 7060 2 (L
  7058 1) (E))))) (N 7349 42 (N 7343 30 (N 7340 40 (N 7339 10 (L 7338 3) (E)) (N 7342 8 (L 7341 36) (E)))
  (N 7346 2 (N 7345 12 (L 7344 9) (E)) (N 7348 32 (L 7347 22) (E)))) (N 7355 17 (N 7352 14 (N 7351 45 (L
  7350 35) (E)) (N 7354 12 (L 7353 26) (E))) (N 7358 44 (N 7357 51 (L 7356 29) (E)) (L 7359 15))))) (N
  7384 18 (N 7372 19 (N 7366 45 (N 7363 8 (N 7362 11 (L 7361 42) (E)) (N 7365 11 (L 7364 16) (E))) (N
  7369 19 (N 7368 21 (L 7367 50) (E)) (N 7371 12 (L 7370 4) (E)))) (N 7378 5 (N 7375 22 (N 7374 41 (L
  7373 7) (E)) (N 7377 10 (L 7376 10) (E))) (N 7381 20 (N 7380 44 (L 7379 20) (E)) (N 7383 7 (L 7382 13)
  (E))))) (N 7396 6 (N 7390 16 (N 7387 9 (N 7386 25 (L 7385 54) (E)) (N 7389 28 (L 7388 47) (E))) (N 7393
  40 (N 7392 16 (L 7391 5) (E)) (N 7395 45 (L 7394 45) (E)))) (N 7402 1 (N 7399 14 (N 7398 50 (L 7397 50)
  (E)) (N 7401 9 (L 7400 9) (E))) (N 7424 1 (N 7416 2 (L 7408 1) (E)) (L 7432 2)))))) (N 7870 2 (N 7847
  12 (N 7527 3 (N 7479 2 (N 7464 3 (N 7456 1 (L 7448 2) (E)) (N 7471 1 (L 7465 1) (E))) (N 7503 1 (N 7495
  2 (L 7487 1) (E)) (N 7519 1 (L 7511 2) (E)))) (N 7566 1 (N 7542 2 (N 7534 1 (L 7528 1) (E)) (N 7558 2
  (L 7550 1) (E))) (N 7844 37 (N 7582 1 (L 7574 2) (E)) (N 7846 23 (L 7845 17) (E))))) (N 7859 3 (N 7853
  6 (N 7850 16 (N 7849 47 (L 7848 27) (E)) (N 7852 12 (L 7851 48) (E))) (N 7856 3 (N 7855 23 (L 7854 13)
  (E)) (N 7858 3 (L 7857 3) (E)))) (N 7865 2 (N 7862 2 (N 7861 3 (L 7860 3) (E)) (N 7864 2 (L 7863 2)
  (E))) (N 7868 2 (N 7867 2 (L 7866 2) (E)) (L 7869 2))))) (N 7922 1 (N 7882 1 (N 7876 1 (N 7873 1 (N
  7872 1 (L 7871 2) (E)) (N 7875 1 (L 7874 1) (E))) (N 7879 1 (N 7878 1 (L 7877 1) (E)) (N 7881 1 (L 7880
  1) (E)))) (N 7912 1 (N 7885 1 (N 7884 1 (L 7883 1) (E)) (N 7910 1 (L 7908 1) (E))) (N 7918 1 (N 7916 1
  (L 7914 1) (E)) (L 7920 1)))) (N 7946 1 (N 7934 1 (N 7928 1 (N 7926 1 (L 7924 1) (E)) (N 7932 1 (L 7930
  1) (E))) (N 7940 1 (N 7938 1 (L 7936 1) (E)) (N 7944 1 (L 7942 1) (E)))) (N 7979 1 (N 7973 1 (N 7971 1
  (L 7948 1) (E)) (N 7977 1 (L 7975 1) (E))) (N 7985 1 (N 7983 1 (L 7981 1) (E)) (L 7987 1))))))) (N 8410
  3 (N 8364 31 (N 8058 1 (N 8034 1 (N 8001 1 (N 7995 1 (N 7993 1 (L 7991 1) (E)) (N 7999 1 (L 7997 1)
  (E))) (N 8007 1 (N 8005 1 (L 8003 1) (E)) (N 8011 1 (L 8009 1) (E)))) (N 8046 1 (N 8040 1 (N 8038 1 (L
  8036 1) (E)) (N 8044 1 (L 8042 1) (E))) (N 8052 1 (N 8050 1 (L 8048 1) (E)) (N 8056 1 (L 8054 1)
  (E))))) (N 8353 7 (N 8070 1 (N 8064 1 (N 8062 1 (L 8060 1) (E)) (N 8068 1 (L 8066 1) (E))) (N 8350 42
  (N 8074 1 (L 8072 1) (E)) (N 8352 16 (L 8351 34) (E)))) (N 8359 20 (N 8356 14 (N 8355 47 (L 8354 44)
  (E)) (N 8358 46 (L 8357 12) (E))) (N 8362 52 (N 8361 18 (L 8360 49) (E)) (L 8363 45))))) (N 8387 22 (N
  8376 5 (N 8370 56 (N 8367 9 (N 8366 12 (L 8365 26) (E)) (N 8369 5 (L 8368 6) (E))) (N 8373 8 (N 8372 10
  (L 8371 49) (E)) (N 8375 8 (L 8374 47) (E)))) (N 8382 24 (N 8379 9 (N 8378 26 (L 8377 11) (E)) (N 8381
  19 (L 8380 6) (E))) (N 8385 17 (N 8384 4 (L 8383 24) (E)) (L 8386 8)))) (N 8399 5 (N 8393 20 (N 8390 15
  (N 8389 10 (L 8388 4) (E)) (N 8392 4 (L 8391 20) (E))) (N 8396 4 (N 8395 49 (L 8394 6) (E)) (N 8398 15
  (L 8397 54) (E)))) (N 8405 57 (N 8402 3 (N 8401 11 (L 8400 3) (E)) (N 8404 3 (L 8403 28) (E))) (N 8408
  3 (N 8407 13 (L 8406 3) (E)) (L 8409 14)))))) (N 8586 2 (N 8495 1 (N 8448 1 (N 8424 1 (N 8413 8 (N 8412
  3 (L 8411 11) (E)) (N 8420 1 (L 8416 1) (E))) (N 8436 1 (N 8432 1 (L 8428 2) (E)) (N 8444 3 (L 8440 1)
  (E)))) (N 8472 1 (N 8460 2 (N 8456 1 (L 8452 1) (E)) (N 8468 1 (L 8464 1) (E))) (N 8483 1 (N 8479 1 (L
  8476 3) (E)) (N 8491 2 (L 8487 1) (E))))) (N 8542 1 (N 8519 1 (N 8507 3 (N 8503 1 (L 8499 1) (E)) (N
  8515 1 (L 8511 1) (E))) (N 8531 1 (N 8527 1 (L 8523 2) (E)) (N 8539 3 (L 8535 1) (E)))) (N 8566 1 (N
  8554 2 (N 8550 1 (L 8546 1) (E)) (N 8562 1 (L 8558 1) (E))) (N 8578 1 (N 8574 1 (L 8570 3) (E)) (L 8582
  1))))) (N 8875 15 (N 8864 10 (N 8858 1 (N 8598 1 (N 8594 1 (L 8590 1) (E)) (N 8857 5 (L 8856 6) (E)))
  (N 8861 11 (N 8860 8 (L 8859 41) (E)) (N 8863 7 (L 8862 4) (E)))) (N 8870 4 (N 8867 3 (N 8866 3 (L 8865
  39) (E)) (N 8869 9 (L 8868 6) (E))) (N 8873 24 (N 8872 12 (L 8871 7) (E)) (L 8874 5)))) (N 8887 43 (N
  8881 18 (N 8878 3 (N 8877 13 (L 8876 44) (E)) (N 8880 11 (L 8879 42) (E))) (N 8884 9 (N 8883 45 (L 8882
  40) (E)) (N 8886 38 (L 8885 33) (E)))) (N 8893 46 (N 8890 2 (N 8889 31 (L 8888 4) (E)) (N 8892 17 (L
  8891 17) (E))) (N 8896 15 (N 8895 34 (L 8894 10) (E)) (L 8897 7)))))))

private def b64Tree2_s5 : RankBst :=
  open RankBst in
  N 9904 1 (N 9392 19 (N 9056 1 (N 8989 1 (N 8944 1 (N 8932 1 (N 8926 1 (N 8924 54 (L 8922 9) (E)) (N
  8930 1 (L 8928 1) (E))) (N 8938 1 (N 8936 1 (L 8934 1) (E)) (N 8942 1 (L 8940 1) (E)))) (N 8956 1 (N
  8950 1 (N 8948 1 (L 8946 1) (E)) (N 8954 1 (L 8952 1) (E))) (N 8983 2 (N 8960 1 (L 8958 1) (E)) (N 8987
  2 (L 8985 2) (E))))) (N 9013 1 (N 9001 1 (N 8995 1 (N 8993 1 (L 8991 1) (E)) (N 8999 1 (L 8997 1) (E)))
  (N 9007 1 (N 9005 1 (L 9003 1) (E)) (N 9011 1 (L 9009 1) (E)))) (N 9046 2 (N 9019 1 (N 9017 1 (L 9015
  1) (E)) (N 9023 1 (L 9021 1) (E))) (N 9052 1 (N 9050 2 (L 9048 2) (E)) (L 9054 1))))) (N 9369 31 (N
  9080 1 (N 9068 1 (N 9062 1 (N 9060 1 (L 9058 1) (E)) (N 9066 1 (L 9064 1) (E))) (N 9074 1 (N 9072 1 (L
  9070 1) (E)) (N 9078 1 (L 9076 1) (E)))) (N 9364 9 (N 9086 1 (N 9084 1 (L 9082 1) (E)) (N 9363 39 (L
  9362 6) (E))) (N 9367 11 (N 9366 8 (L 9365 41) (E)) (L 9368 33)))) (N 9381 15 (N 9375 28 (N 9372 13 (N
  9371 15 (L 9370 10) (E)) (N 9374 6 (L 9373 3) (E))) (N 9378 12 (N 9377 43 (L 9376 14) (E)) (N 9380 46
  (L 9379 24) (E)))) (N 9387 18 (N 9384 20 (N 9383 13 (L 9382 44) (E)) (N 9386 11 (L 9385 18) (E))) (N
  9390 9 (N 9389 45 (L 9388 6) (E)) (L 9391 14)))))) (N 9519 2 (N 9416 8 (N 9404 44 (N 9398 17 (N 9395 48
  (N 9394 4 (L 9393 43) (E)) (N 9397 17 (L 9396 17) (E))) (N 9401 51 (N 9400 7 (L 9399 46) (E)) (N 9403 6
  (L 9402 15) (E)))) (N 9410 25 (N 9407 30 (N 9406 8 (L 9405 5) (E)) (N 9409 8 (L 9408 8) (E))) (N 9413
  11 (N 9412 47 (L 9411 13) (E)) (N 9415 52 (L 9414 6) (E))))) (N 9428 1 (N 9422 4 (N 9419 5 (N 9418 45
  (L 9417 21) (E)) (N 9421 14 (L 9420 6) (E))) (N 9425 55 (N 9424 55 (L 9423 6) (E)) (N 9427 2 (L 9426
  38) (E)))) (N 9489 3 (N 9456 2 (N 9440 1 (L 9429 1) (E)) (N 9488 3 (L 9472 1) (E))) (N 9492 1 (N 9491 1
  (L 9490 2) (E)) (L 9503 1))))) (N 9881 45 (N 9870 45 (N 9555 1 (N 9552 3 (N 9551 3 (L 9535 1) (E)) (N
  9554 1 (L 9553 2) (E))) (N 9598 1 (N 9582 2 (L 9566 1) (E)) (N 9869 22 (L 9868 30) (E)))) (N 9876 22 (N
  9873 8 (N 9872 15 (L 9871 17) (E)) (N 9875 12 (L 9874 50) (E))) (N 9879 9 (N 9878 7 (L 9877 20) (E)) (L
  9880 5)))) (N 9893 3 (N 9887 51 (N 9884 4 (N 9883 24 (L 9882 14) (E)) (N 9886 4 (L 9885 6) (E))) (N
  9890 4 (N 9889 15 (L 9888 4) (E)) (N 9892 4 (L 9891 18) (E)))) (N 9899 1 (N 9896 1 (N 9895 3 (L 9894 3)
  (E)) (N 9898 1 (L 9897 1) (E))) (N 9902 1 (N 9901 1 (L 9900 1) (E)) (L 9903 1))))))) (N 10398 23 (N
  10035 1 (N 9968 1 (N 9944 1 (N 9932 1 (N 9907 1 (N 9906 1 (L 9905 1) (E)) (N 9909 1 (L 9908 1) (E))) (N
  9938 1 (N 9936 1 (L 9934 1) (E)) (N 9942 1 (L 9940 1) (E)))) (N 9956 1 (N 9950 1 (N 9948 1 (L 9946 1)
  (E)) (N 9954 1 (L 9952 1) (E))) (N 9962 1 (N 9960 1 (L 9958 1) (E)) (N 9966 1 (L 9964 1) (E))))) (N
  10013 1 (N 10001 1 (N 9995 1 (N 9972 1 (L 9970 1) (E)) (N 9999 1 (L 9997 1) (E))) (N 10007 1 (N 10005 1
  (L 10003 1) (E)) (N 10011 1 (L 10009 1) (E)))) (N 10025 1 (N 10019 1 (N 10017 1 (L 10015 1) (E)) (N
  10023 1 (L 10021 1) (E))) (N 10031 1 (N 10029 1 (L 10027 1) (E)) (L 10033 1))))) (N 10375 15 (N 10080 1
  (N 10068 1 (N 10062 1 (N 10060 1 (L 10058 1) (E)) (N 10066 1 (L 10064 1) (E))) (N 10074 1 (N 10072 1 (L
  10070 1) (E)) (N 10078 1 (L 10076 1) (E)))) (N 10092 1 (N 10086 1 (N 10084 1 (L 10082 1) (E)) (N 10090
  1 (L 10088 1) (E))) (N 10098 1 (N 10096 1 (L 10094 1) (E)) (L 10374 11)))) (N 10387 5 (N 10381 48 (N
  10378 13 (N 10377 24 (L 10376 28) (E)) (N 10380 14 (L 10379 18) (E))) (N 10384 30 (N 10383 6 (L 10382
  46) (E)) (N 10386 52 (L 10385 13) (E)))) (N 10393 4 (N 10390 9 (N 10389 24 (L 10388 6) (E)) (N 10392 10
  (L 10391 4) (E))) (N 10396 5 (N 10395 4 (L 10394 20) (E)) (L 10397 4)))))) (N 10468 2 (N 10422 2 (N
  10410 3 (N 10404 3 (N 10401 3 (N 10400 3 (L 10399 3) (E)) (N 10403 3 (L 10402 3) (E))) (N 10407 3 (N
  10406 3 (L 10405 3) (E)) (N 10409 3 (L 10408 3) (E)))) (N 10416 2 (N 10413 2 (N 10412 2 (L 10411 2)
  (E)) (N 10415 2 (L 10414 2) (E))) (N 10419 2 (N 10418 2 (L 10417 2) (E)) (N 10421 2 (L 10420 2) (E)))))
  (N 10434 1 (N 10428 2 (N 10425 2 (N 10424 2 (L 10423 2) (E)) (N 10427 2 (L 10426 2) (E))) (N 10431 1 (N
  10430 2 (L 10429 2) (E)) (N 10433 1 (L 10432 1) (E)))) (N 10448 1 (N 10437 1 (N 10436 1 (L 10435 1)
  (E)) (N 10444 2 (L 10440 1) (E))) (N 10460 2 (N 10456 1 (L 10452 2) (E)) (L 10464 1))))) (N 10559 1 (N
  10515 2 (N 10492 2 (N 10480 1 (N 10476 2 (L 10472 1) (E)) (N 10488 1 (L 10484 2) (E))) (N 10503 1 (N
  10500 1 (L 10496 1) (E)) (N 10511 1 (L 10507 2) (E)))) (N 10539 2 (N 10527 1 (N 10523 2 (L 10519 1)
  (E)) (N 10535 1 (L 10531 2) (E))) (N 10551 1 (N 10547 2 (L 10543 1) (E)) (L 10555 2)))) (N 10606 1 (N
  10582 1 (N 10570 2 (N 10566 1 (L 10563 1) (E)) (N 10578 2 (L 10574 1) (E))) (N 10594 2 (N 10590 1 (L
  10586 2) (E)) (N 10602 2 (L 10598 1) (E)))) (N 10881 44 (N 10618 2 (N 10614 1 (L 10610 2) (E)) (N 10880
  35 (L 10622 1) (E))) (N 10884 13 (N 10883 41 (L 10882 45) (E)) (L 10885 16)))))))

private def b64Tree2_s6 : RankBst :=
  open RankBst in
  N 12416 10 (N 11443 28 (N 11397 11 (N 10910 5 (N 10898 27 (N 10892 6 (N 10889 10 (N 10888 46 (L 10887
  7) (E)) (N 10891 47 (L 10890 13) (E))) (N 10895 19 (N 10894 11 (L 10893 28) (E)) (N 10897 41 (L 10896
  9) (E)))) (N 10904 23 (N 10901 49 (N 10900 20 (L 10899 15) (E)) (N 10903 42 (L 10902 5) (E))) (N 10907
  45 (N 10906 16 (L 10905 52) (E)) (N 10909 26 (L 10908 21) (E))))) (N 11386 40 (N 10916 58 (N 10913 31
  (N 10912 6 (L 10911 9) (E)) (N 10915 11 (L 10914 4) (E))) (N 10919 34 (N 10918 4 (L 10917 6) (E)) (N
  10921 39 (L 10920 12) (E)))) (N 11392 14 (N 11389 2 (N 11388 9 (L 11387 8) (E)) (N 11391 35 (L 11390
  32) (E))) (N 11395 44 (N 11394 29 (L 11393 12) (E)) (L 11396 13))))) (N 11420 7 (N 11409 25 (N 11403 41
  (N 11400 21 (N 11399 45 (L 11398 16) (E)) (N 11402 19 (L 11401 4) (E))) (N 11406 44 (N 11405 5 (L 11404
  10) (E)) (N 11408 18 (L 11407 13) (E)))) (N 11415 50 (N 11412 16 (N 11411 16 (L 11410 47) (E)) (N 11414
  6 (L 11413 45) (E))) (N 11418 14 (N 11417 43 (L 11416 9) (E)) (L 11419 7)))) (N 11432 54 (N 11426 7 (N
  11423 46 (N 11422 22 (L 11421 41) (E)) (N 11425 34 (L 11424 7) (E))) (N 11429 5 (N 11428 20 (L 11427
  10) (E)) (N 11431 13 (L 11430 49) (E)))) (N 11438 52 (N 11435 47 (N 11434 5 (L 11433 18) (E)) (N 11437
  11 (L 11436 11) (E))) (N 11441 8 (N 11440 13 (L 11439 6) (E)) (L 11442 21)))))) (N 11906 5 (N 11575 2
  (N 11488 1 (N 11449 43 (N 11446 9 (N 11445 9 (L 11444 6) (E)) (N 11448 19 (L 11447 11) (E))) (N 11464 1
  (N 11456 1 (L 11450 9) (E)) (N 11480 2 (L 11472 1) (E)))) (N 11527 1 (N 11512 2 (N 11504 1 (L 11496 1)
  (E)) (N 11519 1 (L 11513 2) (E))) (N 11551 1 (N 11543 2 (L 11535 1) (E)) (N 11567 1 (L 11559 1) (E)))))
  (N 11895 12 (N 11614 1 (N 11590 1 (N 11582 1 (L 11576 2) (E)) (N 11606 2 (L 11598 1) (E))) (N 11892 23
  (N 11630 1 (L 11622 1) (E)) (N 11894 16 (L 11893 27) (E)))) (N 11901 10 (N 11898 8 (N 11897 11 (L 11896
  13) (E)) (N 11900 46 (L 11899 29) (E))) (N 11904 52 (N 11903 47 (L 11902 5) (E)) (L 11905 9))))) (N
  11929 1 (N 11918 2 (N 11912 2 (N 11909 22 (N 11908 4 (L 11907 60) (E)) (N 11911 2 (L 11910 2) (E))) (N
  11915 2 (N 11914 2 (L 11913 2) (E)) (N 11917 2 (L 11916 2) (E)))) (N 11924 1 (N 11921 1 (N 11920 1 (L
  11919 2) (E)) (N 11923 1 (L 11922 1) (E))) (N 11927 1 (N 11926 1 (L 11925 1) (E)) (L 11928 1)))) (N
  12405 12 (N 12399 8 (N 11932 1 (N 11931 1 (L 11930 1) (E)) (N 12398 1 (L 11933 1) (E))) (N 12402 3 (N
  12401 10 (L 12400 4) (E)) (N 12404 4 (L 12403 6) (E)))) (N 12411 9 (N 12408 3 (N 12407 44 (L 12406 5)
  (E)) (N 12410 40 (L 12409 11) (E))) (N 12414 2 (N 12413 4 (L 12412 38) (E)) (L 12415 17))))))) (N 12904
  9 (N 12468 1 (N 12440 8 (N 12428 38 (N 12422 6 (N 12419 8 (N 12418 8 (L 12417 15) (E)) (N 12421 25 (L
  12420 37) (E))) (N 12425 45 (N 12424 40 (L 12423 6) (E)) (N 12427 4 (L 12426 9) (E)))) (N 12434 2 (N
  12431 48 (N 12430 7 (L 12429 19) (E)) (N 12433 7 (L 12432 36) (E))) (N 12437 15 (N 12436 10 (L 12435
  10) (E)) (N 12439 10 (L 12438 39) (E))))) (N 12452 23 (N 12446 6 (N 12443 13 (N 12442 32 (L 12441 5)
  (E)) (N 12445 18 (L 12444 37) (E))) (N 12449 8 (N 12448 30 (L 12447 47) (E)) (N 12451 16 (L 12450 35)
  (E)))) (N 12458 14 (N 12455 9 (N 12454 9 (L 12453 7) (E)) (N 12457 9 (L 12456 9) (E))) (N 12461 9 (N
  12460 14 (L 12459 4) (E)) (L 12464 3))))) (N 12559 1 (N 12516 1 (N 12492 1 (N 12480 1 (N 12476 1 (L
  12472 1) (E)) (N 12488 1 (L 12484 1) (E))) (N 12504 1 (N 12500 1 (L 12496 1) (E)) (N 12512 1 (L 12508
  1) (E)))) (N 12539 1 (N 12527 3 (N 12524 2 (L 12520 1) (E)) (N 12535 1 (L 12531 1) (E))) (N 12551 1 (N
  12547 1 (L 12543 1) (E)) (L 12555 1)))) (N 12606 1 (N 12583 1 (N 12571 1 (N 12567 1 (L 12563 1) (E)) (N
  12579 1 (L 12575 1) (E))) (N 12594 1 (N 12590 3 (L 12587 2) (E)) (N 12602 1 (L 12598 1) (E)))) (N 12630
  1 (N 12618 1 (N 12614 1 (L 12610 1) (E)) (N 12626 1 (L 12622 1) (E))) (N 12642 1 (N 12638 1 (L 12634 1)
  (E)) (L 12646 1)))))) (N 13415 40 (N 12928 47 (N 12916 6 (N 12910 14 (N 12907 10 (N 12906 33 (L 12905
  8) (E)) (N 12909 6 (L 12908 13) (E))) (N 12913 44 (N 12912 46 (L 12911 12) (E)) (N 12915 11 (L 12914
  20) (E)))) (N 12922 7 (N 12919 4 (N 12918 19 (L 12917 9) (E)) (N 12921 17 (L 12920 17) (E))) (N 12925 8
  (N 12924 44 (L 12923 15) (E)) (N 12927 25 (L 12926 8) (E))))) (N 12940 9 (N 12934 55 (N 12931 45 (N
  12930 8 (L 12929 6) (E)) (N 12933 4 (L 12932 6) (E))) (N 12937 48 (N 12936 48 (L 12935 19) (E)) (N
  12939 7 (L 12938 53) (E)))) (N 13410 4 (N 12943 15 (N 12942 7 (L 12941 10) (E)) (N 12945 10 (L 12944
  12) (E))) (N 13413 5 (N 13412 4 (L 13411 3) (E)) (L 13414 3))))) (N 13438 9 (N 13427 2 (N 13421 6 (N
  13418 10 (N 13417 2 (L 13416 38) (E)) (N 13420 37 (L 13419 8) (E))) (N 13424 38 (N 13423 9 (L 13422 40)
  (E)) (N 13426 36 (L 13425 7) (E)))) (N 13433 6 (N 13430 8 (N 13429 39 (L 13428 10) (E)) (N 13432 37 (L
  13431 32) (E))) (N 13436 23 (N 13435 35 (L 13434 30) (E)) (L 13437 9)))) (N 13450 22 (N 13444 36 (N
  13441 7 (N 13440 14 (L 13439 14) (E)) (N 13443 12 (L 13442 12) (E))) (N 13447 29 (N 13446 2 (L 13445
  41) (E)) (N 13449 5 (L 13448 17) (E)))) (N 13456 13 (N 13453 8 (N 13452 27 (L 13451 44) (E)) (N 13455
  13 (L 13454 32) (E))) (N 13459 11 (N 13458 42 (L 13457 42) (E)) (L 13460 30)))))))

private def b64Tree2_s7 : RankBst :=
  open RankBst in
  N 14626 1 (N 14428 19 (N 13918 14 (N 13537 1 (N 13473 43 (N 13467 45 (N 13464 23 (N 13463 16 (L 13462
  35) (E)) (N 13466 45 (L 13465 1) (E))) (N 13470 14 (N 13469 33 (L 13468 16) (E)) (N 13472 6 (L 13471
  21) (E)))) (N 13479 21 (N 13476 9 (N 13475 8 (L 13474 43) (E)) (N 13478 8 (L 13477 15) (E))) (N 13482
  15 (N 13481 53 (L 13480 9) (E)) (N 13536 1 (L 13504 38) (E))))) (N 13601 1 (N 13543 2 (N 13540 1 (N
  13539 1 (L 13538 1) (E)) (N 13542 1 (L 13541 1) (E))) (N 13567 3 (N 13545 1 (L 13544 1) (E)) (N 13600 1
  (L 13599 1) (E)))) (N 13607 1 (N 13604 1 (N 13603 1 (L 13602 1) (E)) (N 13606 2 (L 13605 1) (E))) (N
  13916 9 (N 13630 3 (L 13608 1) (E)) (L 13917 32))))) (N 13941 52 (N 13930 9 (N 13924 10 (N 13921 16 (N
  13920 13 (L 13919 29) (E)) (N 13923 19 (L 13922 21) (E))) (N 13927 47 (N 13926 18 (L 13925 44) (E)) (N
  13929 6 (L 13928 16) (E)))) (N 13936 20 (N 13933 22 (N 13932 7 (L 13931 14) (E)) (N 13935 7 (L 13934 7)
  (E))) (N 13939 5 (N 13938 54 (L 13937 49) (E)) (L 13940 11)))) (N 13953 1 (N 13947 1 (N 13944 1 (N
  13943 21 (L 13942 13) (E)) (N 13946 1 (L 13945 1) (E))) (N 13950 1 (N 13949 1 (L 13948 1) (E)) (N 13952
  1 (L 13951 1) (E)))) (N 14423 13 (N 13956 1 (N 13955 1 (L 13954 1) (E)) (N 14422 33 (L 13957 1) (E)))
  (N 14426 20 (N 14425 46 (L 14424 14) (E)) (L 14427 6)))))) (N 14475 16 (N 14452 19 (N 14440 7 (N 14434
  8 (N 14431 44 (N 14430 7 (L 14429 17) (E)) (N 14433 47 (L 14432 8) (E))) (N 14437 48 (N 14436 55 (L
  14435 6) (E)) (N 14439 9 (L 14438 53) (E)))) (N 14446 23 (N 14443 8 (N 14442 6 (L 14441 12) (E)) (N
  14445 42 (L 14444 18) (E))) (N 14449 21 (N 14448 6 (L 14447 16) (E)) (N 14451 50 (L 14450 5) (E))))) (N
  14464 12 (N 14458 4 (N 14455 48 (N 14454 6 (L 14453 43) (E)) (N 14457 17 (L 14456 17) (E))) (N 14461 27
  (N 14460 9 (L 14459 10) (E)) (N 14463 10 (L 14462 4) (E)))) (N 14470 4 (N 14467 10 (N 14466 4 (L 14465
  7) (E)) (N 14469 12 (L 14468 5) (E))) (N 14473 5 (N 14472 3 (L 14471 13) (E)) (L 14474 3))))) (N 14536
  1 (N 14492 1 (N 14481 1 (N 14478 1 (N 14477 40 (L 14476 3) (E)) (N 14480 1 (L 14479 1) (E))) (N 14484 1
  (N 14483 1 (L 14482 1) (E)) (N 14488 1 (L 14485 1) (E)))) (N 14516 1 (N 14504 1 (N 14500 1 (L 14496 1)
  (E)) (N 14512 1 (L 14508 1) (E))) (N 14528 1 (N 14524 1 (L 14520 1) (E)) (L 14532 1)))) (N 14583 1 (N
  14559 1 (N 14548 1 (N 14544 1 (L 14540 1) (E)) (N 14555 1 (L 14551 1) (E))) (N 14571 1 (N 14567 1 (L
  14563 1) (E)) (N 14579 1 (L 14575 1) (E)))) (N 14607 1 (N 14595 1 (N 14591 1 (L 14587 1) (E)) (N 14603
  1 (L 14599 1) (E))) (N 14618 1 (N 14614 1 (L 14611 1) (E)) (L 14622 1))))))) (N 15473 51 (N 14963 17 (N
  14940 13 (N 14928 14 (N 14650 1 (N 14638 1 (N 14634 1 (L 14630 1) (E)) (N 14646 1 (L 14642 1) (E))) (N
  14662 1 (N 14658 1 (L 14654 1) (E)) (N 14670 1 (L 14666 1) (E)))) (N 14934 9 (N 14931 10 (N 14930 21 (L
  14929 13) (E)) (N 14933 16 (L 14932 18) (E))) (N 14937 20 (N 14936 7 (L 14935 7) (E)) (N 14939 11 (L
  14938 54) (E))))) (N 14952 11 (N 14946 6 (N 14943 48 (N 14942 19 (L 14941 6) (E)) (N 14945 8 (L 14944
  17) (E))) (N 14949 49 (N 14948 44 (L 14947 5) (E)) (N 14951 23 (L 14950 18) (E)))) (N 14958 6 (N 14955
  45 (N 14954 5 (L 14953 16) (E)) (N 14957 50 (L 14956 8) (E))) (N 14961 12 (N 14960 14 (L 14959 11) (E))
  (L 14962 4))))) (N 15450 12 (N 15439 23 (N 14969 2 (N 14966 2 (N 14965 2 (L 14964 41) (E)) (N 14968 2
  (L 14967 2) (E))) (N 15436 38 (N 15435 37 (L 15434 38) (E)) (N 15438 37 (L 15437 10) (E)))) (N 15445 30
  (N 15442 17 (N 15441 36 (L 15440 14) (E)) (N 15444 13 (L 15443 27) (E))) (N 15448 6 (N 15447 16 (L
  15446 23) (E)) (L 15449 12)))) (N 15462 16 (N 15456 5 (N 15453 22 (N 15452 17 (L 15451 12) (E)) (N
  15455 13 (L 15454 27) (E))) (N 15459 11 (N 15458 47 (L 15457 42) (E)) (N 15461 45 (L 15460 7) (E)))) (N
  15468 4 (N 15465 26 (N 15464 5 (L 15463 8) (E)) (N 15467 29 (L 15466 48) (E))) (N 15471 46 (N 15470 12
  (L 15469 17) (E)) (L 15472 4)))))) (N 15654 3 (N 15497 19 (N 15485 8 (N 15479 5 (N 15476 4 (N 15475 10
  (L 15474 6) (E)) (N 15478 13 (L 15477 15) (E))) (N 15482 23 (N 15481 42 (L 15480 4) (E)) (N 15484 3 (L
  15483 47) (E)))) (N 15491 9 (N 15488 3 (N 15487 52 (L 15486 3) (E)) (N 15490 3 (L 15489 11) (E))) (N
  15494 3 (N 15493 50 (L 15492 3) (E)) (N 15496 3 (L 15495 5) (E))))) (N 15575 2 (N 15536 1 (N 15512 2 (N
  15504 1 (L 15498 1) (E)) (N 15528 3 (L 15520 1) (E))) (N 15560 3 (N 15552 1 (L 15544 2) (E)) (N 15567 1
  (L 15561 1) (E)))) (N 15623 3 (N 15599 1 (N 15591 3 (L 15583 1) (E)) (N 15615 1 (L 15607 2) (E))) (N
  15638 2 (N 15630 1 (L 15624 1) (E)) (L 15646 1))))) (N 15959 2 (N 15948 4 (N 15942 6 (N 15678 1 (N
  15670 2 (L 15662 1) (E)) (N 15941 13 (L 15940 14) (E))) (N 15945 7 (N 15944 5 (L 15943 17) (E)) (N
  15947 4 (L 15946 5) (E)))) (N 15954 3 (N 15951 3 (N 15950 4 (L 15949 4) (E)) (N 15953 3 (L 15952 3)
  (E))) (N 15957 3 (N 15956 3 (L 15955 3) (E)) (L 15958 2)))) (N 15971 1 (N 15965 2 (N 15962 2 (N 15961 2
  (L 15960 2) (E)) (N 15964 2 (L 15963 2) (E))) (N 15968 1 (N 15967 1 (L 15966 2) (E)) (N 15970 1 (L
  15969 1) (E)))) (N 15977 1 (N 15974 1 (N 15973 1 (L 15972 1) (E)) (N 15976 1 (L 15975 1) (E))) (N 15980
  1 (N 15979 1 (L 15978 1) (E)) (L 15981 1)))))))

private def b64Tree2 : RankBst :=
  open RankBst in
  N 6993 1 (N 3526 1 (N 1811 1 (b64Tree2_s0) (b64Tree2_s1)) (N 5364 6 (b64Tree2_s2) (b64Tree2_s3))) (N
  10886 50 (N 8920 9 (b64Tree2_s4) (b64Tree2_s5)) (N 13461 11 (b64Tree2_s6) (b64Tree2_s7)))

private def b4UpBst0 : B2bUpBst :=
  open B2bUpBst in
  N 196 ⟨1,[(1,2),(1,1)],3,3,0,3,2,3,[(1,2),(2,1)]⟩ (N 27 ⟨2,[(1,1)],2,2,0,2,1,2,[(2,1)]⟩ (N 17
  ⟨1,[(2,1)],2,2,0,2,2,3,[(2,3)]⟩ (N 14 ⟨1,[(1,1)],2,2,0,1,1,3,[(1,3)]⟩ (N 2 ⟨2,[],1,2,0,1,0,2,[(1,1)]⟩
  (L 1 ⟨1,[],1,1,0,0,0,3,[]⟩) (L 3 ⟨3,[],1,2,0,1,0,1,[(1,2)]⟩)) (N 16
  ⟨1,[(1,3)],2,3,0,2,1,3,[(1,1),(1,2)]⟩ (L 15 ⟨1,[(1,2)],2,3,0,2,1,3,[(1,2),(1,1)]⟩) (E))) (N 20
  ⟨1,[(3,1)],2,2,0,3,3,3,[(3,3)]⟩ (N 19 ⟨1,[(2,3)],2,3,0,3,2,3,[(2,1),(1,2)]⟩ (L 18
  ⟨1,[(2,2)],2,3,0,3,2,3,[(2,2),(1,1)]⟩) (E)) (N 22 ⟨1,[(3,3)],2,3,0,4,3,3,[(3,1),(1,2)]⟩ (L 21
  ⟨1,[(3,2)],2,3,0,4,3,3,[(3,2),(1,1)]⟩) (E)))) (N 42 ⟨3,[(1,3)],2,3,0,2,1,1,[(1,3),(1,2)]⟩ (N 33
  ⟨2,[(3,1)],2,3,0,3,3,2,[(1,1),(2,3)]⟩ (N 29 ⟨2,[(1,3)],2,3,0,2,1,2,[(1,2),(1,2)]⟩ (L 28
  ⟨2,[(1,2)],2,3,0,2,1,2,[(1,3),(1,1)]⟩) (L 30 ⟨2,[(2,1)],2,3,0,2,2,2,[(1,1),(1,3)]⟩)) (N 41
  ⟨3,[(1,2)],2,2,0,2,1,1,[(2,2)]⟩ (L 40 ⟨3,[(1,1)],2,3,0,2,1,1,[(1,1),(1,1)]⟩) (E))) (N 183
  ⟨1,[(1,1),(1,1)],3,3,0,2,2,3,[(1,3),(1,3)]⟩ (N 46 ⟨3,[(3,1)],2,3,0,3,3,1,[(1,2),(2,3)]⟩ (L 43
  ⟨3,[(2,1)],2,3,0,2,2,1,[(1,2),(1,3)]⟩) (E)) (N 189 ⟨1,[(1,1),(3,1)],3,3,0,4,4,3,[(1,3),(3,3)]⟩ (L 186
  ⟨1,[(1,1),(2,1)],3,3,0,3,3,3,[(1,3),(2,3)]⟩) (E))))) (N 353
  ⟨2,[(1,1),(1,2)],3,3,0,3,2,2,[(2,3),(1,1)]⟩ (N 261 ⟨1,[(3,1),(1,1)],3,3,0,4,4,3,[(3,3),(1,3)]⟩ (N 228
  ⟨1,[(2,1),(3,1)],3,3,0,5,5,3,[(2,3),(3,3)]⟩ (N 222 ⟨1,[(2,1),(1,1)],3,3,0,3,3,3,[(2,3),(1,3)]⟩ (L 210
  ⟨1,[(1,3),(1,2)],3,3,0,3,2,3,[(1,1),(2,2)]⟩) (L 225 ⟨1,[(2,1),(2,1)],3,3,0,4,4,3,[(2,3),(2,3)]⟩)) (N
  249 ⟨1,[(2,3),(1,2)],3,3,0,4,3,3,[(2,1),(2,2)]⟩ (L 235 ⟨1,[(2,2),(1,1)],3,3,0,4,3,3,[(2,2),(2,1)]⟩)
  (E))) (N 274 ⟨1,[(3,2),(1,1)],3,3,0,5,4,3,[(3,2),(2,1)]⟩ (N 267
  ⟨1,[(3,1),(3,1)],3,3,0,6,6,3,[(3,3),(3,3)]⟩ (L 264 ⟨1,[(3,1),(2,1)],3,3,0,5,5,3,[(3,3),(2,3)]⟩) (E))
  (N 352 ⟨2,[(1,1),(1,1)],3,2,0,3,2,2,[(3,1)]⟩ (L 288 ⟨1,[(3,3),(1,2)],3,3,0,5,4,3,[(3,1),(2,2)]⟩)
  (E)))) (N 534 ⟨3,[(1,2),(1,1)],3,3,0,3,2,1,[(2,1),(1,1)]⟩ (N 365
  ⟨2,[(1,2),(1,1)],3,3,0,3,2,2,[(1,3),(2,1)]⟩ (N 355 ⟨2,[(1,1),(2,1)],3,3,0,3,3,2,[(2,1),(1,3)]⟩ (L 354
  ⟨2,[(1,1),(1,3)],3,3,0,3,2,2,[(2,2),(1,2)]⟩) (L 358 ⟨2,[(1,1),(3,1)],3,3,0,4,4,2,[(2,1),(2,3)]⟩)) (N
  521 ⟨3,[(1,1),(1,1)],3,3,0,3,2,1,[(1,1),(2,1)]⟩ (L 379 ⟨2,[(1,3),(1,2)],3,3,0,3,2,2,[(1,2),(2,2)]⟩)
  (E))) (N 537 ⟨3,[(1,2),(2,1)],3,3,0,3,3,1,[(2,2),(1,3)]⟩ (N 536
  ⟨3,[(1,2),(1,3)],3,3,0,3,2,1,[(2,3),(1,2)]⟩ (L 535 ⟨3,[(1,2),(1,2)],3,2,0,3,2,1,[(3,2)]⟩) (E)) (N 548
  ⟨3,[(1,3),(1,2)],3,3,0,3,2,1,[(1,3),(2,2)]⟩ (L 540 ⟨3,[(1,2),(3,1)],3,3,0,4,4,1,[(2,2),(2,3)]⟩)
  (E)))))

private def b4UpBst1 : B2bUpBst :=
  open B2bUpBst in
  N 354 ⟨2,[(1,1),(1,3)],3,3,1,4,2,1,[(2,1),(1,1)]⟩ (N 32 ⟨2,[(2,3)],2,3,1,4,2,3,[(1,2),(2,1)]⟩ (N 18
  ⟨1,[(2,2)],2,3,0,3,2,2,[(1,1),(2,3)]⟩ (N 14 ⟨1,[(1,1)],2,3,0,2,1,2,[(1,3),(1,1)]⟩ (N 2
  ⟨2,[],1,1,1,1,0,3,[]⟩ (L 1 ⟨1,[],1,2,0,1,0,2,[(1,1)]⟩) (L 3 ⟨3,[],1,2,0,2,0,2,[(2,1)]⟩)) (N 16
  ⟨1,[(1,3)],2,3,0,3,1,2,[(1,3),(2,1)]⟩ (L 15 ⟨1,[(1,2)],2,3,0,2,1,2,[(1,1),(1,3)]⟩) (E))) (N 29
  ⟨2,[(1,3)],2,3,1,3,1,1,[(1,1),(1,1)]⟩ (N 27 ⟨2,[(1,1)],2,2,1,2,1,1,[(1,2)]⟩ (L 21
  ⟨1,[(3,2)],2,3,0,4,3,2,[(1,1),(3,3)]⟩) (L 28 ⟨2,[(1,2)],2,2,1,2,1,3,[(1,3)]⟩)) (N 31
  ⟨2,[(2,2)],2,2,1,3,2,3,[(2,3)]⟩ (L 30 ⟨2,[(2,1)],2,3,1,3,2,3,[(1,2),(1,1)]⟩) (E)))) (N 44
  ⟨3,[(2,2)],2,3,0,3,2,2,[(2,1),(1,3)]⟩ (N 40 ⟨3,[(1,1)],2,3,0,2,1,2,[(1,2),(1,2)]⟩ (N 34
  ⟨2,[(3,2)],2,2,1,4,3,3,[(3,3)]⟩ (L 33 ⟨2,[(3,1)],2,3,1,4,3,3,[(2,2),(1,1)]⟩) (L 35
  ⟨2,[(3,3)],2,3,1,5,3,3,[(2,2),(2,1)]⟩)) (N 43 ⟨3,[(2,1)],2,3,0,3,2,2,[(2,3),(1,1)]⟩ (L 41
  ⟨3,[(1,2)],2,2,0,3,1,2,[(3,1)]⟩) (E))) (N 210 ⟨1,[(1,3),(1,2)],3,3,0,4,2,2,[(1,3),(3,1)]⟩ (N 47
  ⟨3,[(3,2)],2,3,0,4,3,2,[(2,1),(2,3)]⟩ (L 45 ⟨3,[(2,3)],2,3,0,4,2,2,[(2,3),(2,1)]⟩) (E)) (N 353
  ⟨2,[(1,1),(1,2)],3,3,1,3,2,1,[(1,2),(1,3)]⟩ (L 352 ⟨2,[(1,1),(1,1)],3,2,1,3,2,1,[(2,2)]⟩) (E))))) (N
  443 ⟨2,[(3,2),(1,1)],3,3,1,5,4,3,[(3,1),(1,2)]⟩ (N 378 ⟨2,[(1,3),(1,1)],3,3,1,3,2,1,[(1,3),(1,2)]⟩ (N
  366 ⟨2,[(1,2),(1,2)],3,3,1,3,2,3,[(1,3),(1,3)]⟩ (N 359 ⟨2,[(1,1),(3,2)],3,3,1,5,4,1,[(1,2),(3,3)]⟩ (L
  356 ⟨2,[(1,1),(2,2)],3,3,1,4,3,1,[(1,2),(2,3)]⟩) (L 365 ⟨2,[(1,2),(1,1)],3,3,1,3,2,3,[(1,1),(1,2)]⟩))
  (N 372 ⟨2,[(1,2),(3,2)],3,3,1,5,4,3,[(1,3),(3,3)]⟩ (L 369 ⟨2,[(1,2),(2,2)],3,3,1,4,3,3,[(1,3),(2,3)]⟩)
  (E))) (N 408 ⟨2,[(2,2),(2,2)],3,3,1,5,4,3,[(2,3),(2,3)]⟩ (N 404
  ⟨2,[(2,2),(1,1)],3,3,1,4,3,3,[(2,1),(1,2)]⟩ (L 379 ⟨2,[(1,3),(1,2)],3,3,1,4,2,1,[(1,1),(2,1)]⟩) (L 405
  ⟨2,[(2,2),(1,2)],3,3,1,4,3,3,[(2,3),(1,3)]⟩)) (N 418 ⟨2,[(2,3),(1,2)],3,3,1,5,3,3,[(1,2),(3,1)]⟩ (L
  411 ⟨2,[(2,2),(3,2)],3,3,1,6,5,3,[(2,3),(3,3)]⟩) (E)))) (N 535 ⟨3,[(1,2),(1,2)],3,2,0,4,2,2,[(4,1)]⟩
  (N 457 ⟨2,[(3,3),(1,2)],3,3,1,6,4,3,[(2,2),(3,1)]⟩ (N 447 ⟨2,[(3,2),(2,2)],3,3,1,6,5,3,[(3,3),(2,3)]⟩
  (L 444 ⟨2,[(3,2),(1,2)],3,3,1,5,4,3,[(3,3),(1,3)]⟩) (L 450
  ⟨2,[(3,2),(3,2)],3,3,1,7,6,3,[(3,3),(3,3)]⟩)) (N 534 ⟨3,[(1,2),(1,1)],3,3,0,3,2,2,[(2,2),(1,2)]⟩ (L
  521 ⟨3,[(1,1),(1,1)],3,3,0,3,2,2,[(1,2),(2,2)]⟩) (E))) (N 539
  ⟨3,[(1,2),(2,3)],3,3,0,5,3,2,[(3,3),(2,1)]⟩ (N 538 ⟨3,[(1,2),(2,2)],3,3,0,4,3,2,[(3,1),(1,3)]⟩ (L 537
  ⟨3,[(1,2),(2,1)],3,3,0,4,3,2,[(3,3),(1,1)]⟩) (E)) (N 587 ⟨3,[(2,3),(1,2)],3,3,0,5,3,2,[(2,3),(3,1)]⟩
  (L 541 ⟨3,[(1,2),(3,2)],3,3,0,5,4,2,[(3,1),(2,3)]⟩) (E)))))

private def b8UpBst0 : B2bUpBst :=
  open B2bUpBst in
  N 67 ⟨2,[(2,2)],2,2,0,2,2,6,[(2,6)]⟩ (N 31 ⟨1,[(1,2)],2,2,0,1,1,3,[(1,6)]⟩ (N 5
  ⟨5,[],1,2,0,1,0,7,[(1,1)]⟩ (N 3 ⟨3,[],1,2,0,1,0,1,[(1,1)]⟩ (N 2 ⟨2,[],1,1,0,0,0,6,[]⟩ (L 1
  ⟨1,[],1,1,0,0,0,3,[]⟩) (E)) (L 4 ⟨4,[],1,2,0,1,0,4,[(1,1)]⟩)) (N 7 ⟨7,[],1,2,0,1,0,5,[(1,2)]⟩ (L 6
  ⟨6,[],1,2,0,1,0,2,[(1,2)]⟩) (L 30 ⟨1,[(1,1)],2,2,0,1,1,3,[(1,3)]⟩))) (N 45
  ⟨1,[(3,2)],2,2,0,3,3,3,[(3,6)]⟩ (N 38 ⟨1,[(2,2)],2,2,0,2,2,3,[(2,6)]⟩ (L 37
  ⟨1,[(2,1)],2,2,0,2,2,3,[(2,3)]⟩) (L 44 ⟨1,[(3,1)],2,2,0,3,3,3,[(3,3)]⟩)) (N 60
  ⟨2,[(1,2)],2,2,0,1,1,6,[(1,6)]⟩ (L 59 ⟨2,[(1,1)],2,2,0,1,1,6,[(1,3)]⟩) (L 66
  ⟨2,[(2,1)],2,2,0,2,2,6,[(2,3)]⟩)))) (N 121 ⟨4,[(1,5)],2,2,0,2,1,4,[(2,2)]⟩ (N 89
  ⟨3,[(1,2)],2,2,0,1,1,1,[(1,7)]⟩ (N 74 ⟨2,[(3,2)],2,2,0,3,3,6,[(3,6)]⟩ (L 73
  ⟨2,[(3,1)],2,2,0,3,3,6,[(3,3)]⟩) (L 88 ⟨3,[(1,1)],2,2,0,1,1,1,[(1,4)]⟩)) (N 117
  ⟨4,[(1,1)],2,2,0,1,1,4,[(1,4)]⟩ (L 92 ⟨3,[(1,5)],2,2,0,2,1,1,[(2,2)]⟩) (L 118
  ⟨4,[(1,2)],2,2,0,1,1,4,[(1,7)]⟩))) (N 175 ⟨6,[(1,1)],2,2,0,1,1,2,[(1,5)]⟩ (N 147
  ⟨5,[(1,2)],2,2,0,1,1,7,[(1,7)]⟩ (L 146 ⟨5,[(1,1)],2,2,0,1,1,7,[(1,4)]⟩) (L 150
  ⟨5,[(1,5)],2,2,0,2,1,7,[(2,2)]⟩)) (N 204 ⟨7,[(1,1)],2,2,0,1,1,5,[(1,5)]⟩ (L 176
  ⟨6,[(1,2)],2,2,0,2,1,2,[(2,1)]⟩) (L 205 ⟨7,[(1,2)],2,2,0,2,1,5,[(2,1)]⟩))))

private def b8UpBst1 : B2bUpBst :=
  open B2bUpBst in
  N 90 ⟨3,[(1,3)],2,2,0,2,1,4,[(2,5)]⟩ (N 61 ⟨2,[(1,3)],2,2,1,2,1,7,[(1,4)]⟩ (N 5
  ⟨5,[],1,2,0,1,0,4,[(1,7)]⟩ (N 3 ⟨3,[],1,2,0,1,0,4,[(1,4)]⟩ (N 2 ⟨2,[],1,1,1,1,0,3,[]⟩ (L 1
  ⟨1,[],1,2,0,1,0,4,[(1,1)]⟩) (E)) (L 4 ⟨4,[],1,1,1,1,0,6,[]⟩)) (N 59 ⟨2,[(1,1)],2,2,1,2,1,7,[(1,1)]⟩ (L
  6 ⟨6,[],1,2,1,2,0,1,[(1,1)]⟩) (L 60 ⟨2,[(1,2)],2,2,1,2,1,3,[(1,3)]⟩))) (N 69
  ⟨2,[(2,4)],2,2,1,3,2,3,[(2,6)]⟩ (N 63 ⟨2,[(1,5)],2,2,1,2,1,7,[(1,7)]⟩ (L 62
  ⟨2,[(1,4)],2,2,1,2,1,3,[(1,6)]⟩) (L 67 ⟨2,[(2,2)],2,2,1,3,2,3,[(2,3)]⟩)) (N 76
  ⟨2,[(3,4)],2,2,1,4,3,3,[(3,6)]⟩ (L 74 ⟨2,[(3,2)],2,2,1,4,3,3,[(3,3)]⟩) (L 88
  ⟨3,[(1,1)],2,2,0,2,1,4,[(2,2)]⟩)))) (N 127 ⟨4,[(2,4)],2,2,1,3,2,6,[(2,6)]⟩ (N 119
  ⟨4,[(1,3)],2,2,1,2,1,2,[(1,5)]⟩ (N 117 ⟨4,[(1,1)],2,2,1,2,1,2,[(1,2)]⟩ (L 92
  ⟨3,[(1,5)],2,2,0,3,1,4,[(3,1)]⟩) (L 118 ⟨4,[(1,2)],2,2,1,2,1,6,[(1,3)]⟩)) (N 121
  ⟨4,[(1,5)],2,2,1,3,1,2,[(2,1)]⟩ (L 120 ⟨4,[(1,4)],2,2,1,2,1,6,[(1,6)]⟩) (L 125
  ⟨4,[(2,2)],2,2,1,3,2,6,[(2,3)]⟩))) (N 176 ⟨6,[(1,2)],2,2,1,2,1,1,[(1,4)]⟩ (N 134
  ⟨4,[(3,4)],2,2,1,4,3,6,[(3,6)]⟩ (L 132 ⟨4,[(3,2)],2,2,1,4,3,6,[(3,3)]⟩) (L 175
  ⟨6,[(1,1)],2,2,1,2,1,5,[(1,2)]⟩)) (N 178 ⟨6,[(1,4)],2,2,1,2,1,1,[(1,7)]⟩ (L 177
  ⟨6,[(1,3)],2,2,1,2,1,5,[(1,5)]⟩) (L 179 ⟨6,[(1,5)],2,2,1,3,1,5,[(2,1)]⟩))))

private def b8UpBst2 : B2bUpBst :=
  open B2bUpBst in
  N 88 ⟨3,[(1,1)],2,2,0,2,1,2,[(2,1)]⟩ (N 30 ⟨1,[(1,1)],2,2,0,1,1,6,[(1,6)]⟩ (N 4 ⟨4,[],1,1,1,1,0,3,[]⟩
  (N 2 ⟨2,[],1,2,0,1,0,4,[(1,1)]⟩ (L 1 ⟨1,[],1,1,0,0,0,6,[]⟩) (L 3 ⟨3,[],1,2,0,1,0,2,[(1,2)]⟩)) (N 6
  ⟨6,[],1,2,0,1,0,4,[(1,4)]⟩ (L 5 ⟨5,[],1,2,0,1,0,6,[(1,3)]⟩) (L 7 ⟨7,[],1,2,0,1,0,2,[(1,5)]⟩))) (N 44
  ⟨1,[(3,1)],2,2,0,3,3,6,[(3,6)]⟩ (N 37 ⟨1,[(2,1)],2,2,0,2,2,6,[(2,6)]⟩ (L 33
  ⟨1,[(1,4)],2,2,0,2,1,6,[(2,3)]⟩) (L 40 ⟨1,[(2,4)],2,2,0,3,2,6,[(3,3)]⟩)) (N 59
  ⟨2,[(1,1)],2,2,0,1,1,4,[(1,7)]⟩ (L 47 ⟨1,[(3,4)],2,2,0,4,3,6,[(4,3)]⟩) (E)))) (N 123
  ⟨4,[(1,7)],2,2,1,2,1,5,[(1,5)]⟩ (N 119 ⟨4,[(1,3)],2,2,1,2,1,5,[(1,2)]⟩ (N 117
  ⟨4,[(1,1)],2,2,1,2,1,1,[(1,1)]⟩ (L 92 ⟨3,[(1,5)],2,2,0,2,1,2,[(2,4)]⟩) (L 118
  ⟨4,[(1,2)],2,2,1,2,1,7,[(1,1)]⟩)) (N 121 ⟨4,[(1,5)],2,2,1,2,1,1,[(1,4)]⟩ (L 120
  ⟨4,[(1,4)],2,2,1,2,1,3,[(1,3)]⟩) (L 122 ⟨4,[(1,6)],2,2,1,2,1,7,[(1,4)]⟩))) (N 134
  ⟨4,[(3,4)],2,2,1,4,3,3,[(3,3)]⟩ (N 127 ⟨4,[(2,4)],2,2,1,3,2,3,[(2,3)]⟩ (L 124
  ⟨4,[(2,1)],2,2,1,2,2,3,[(1,6)]⟩) (L 131 ⟨4,[(3,1)],2,2,1,3,3,3,[(2,6)]⟩)) (N 180
  ⟨6,[(1,6)],2,2,0,2,1,4,[(2,5)]⟩ (L 176 ⟨6,[(1,2)],2,2,0,2,1,4,[(2,2)]⟩) (E))))

-- === Certified Instantiations: Base-4, Base-8, Base-16, Base-32, Base-64 ===

private def b4UpsOf : ℕ → B2bUpBst
  | 0 => b4UpBst0
  | _ => b4UpBst1

private theorem b4_ups_ok :
    checkRange 1 3 (fun d => b2bAllFrom 4 (b2bCheckUpIn 2 4 0 b4UpBst0) d 2 [] 1 d 0 1) = true ∧
    checkRange 1 3 (fun d => b2bAllFrom 4 (b2bCheckUpIn 2 4 1 b4UpBst1) d 2 [] 1 d 0 1) = true := by
  decide

private theorem b4_bots_0_ok :
    b2bAllFrom 4 (checkB2bMultiBot 2 4 b4Tree4 b4UpsOf true) 1 3 [] 1 1 0 1 = true := by decide

private theorem b4_bots_1_ok :
    b2bAllFrom 4 (checkB2bMultiBot 2 4 b4Tree4 b4UpsOf true) 3 3 [] 1 3 0 1 = true := by decide

private theorem b4Tree4_maxLe_ok : b4Tree4.maxLe 21 = true := by decide

private def b8UpsOf : ℕ → B2bUpBst
  | 0 => b8UpBst0
  | 1 => b8UpBst1
  | _ => b8UpBst2

private theorem b8_ups_ok :
    checkRange 1 7 (fun d => b2bAllFrom 8 (b2bCheckUpIn 3 3 0 b8UpBst0) d 1 [] 1 d 0 1) = true ∧
    checkRange 1 7 (fun d => b2bAllFrom 8 (b2bCheckUpIn 3 3 1 b8UpBst1) d 1 [] 1 d 0 1) = true ∧
    checkRange 1 7 (fun d => b2bAllFrom 8 (b2bCheckUpIn 3 3 2 b8UpBst2) d 1 [] 1 d 0 1) = true := by
  decide

private theorem b8_bots_0_ok :
    b2bAllFrom 8 (checkB2bMultiBot 3 3 b8Tree3 b8UpsOf false) 1 2 [] 1 1 0 1 = true ∧
    b2bAllFrom 8 (checkB2bMultiBot 3 3 b8Tree3 b8UpsOf false) 3 2 [] 1 3 0 1 = true := by decide

private theorem b8_bots_1_ok :
    b2bAllFrom 8 (checkB2bMultiBot 3 3 b8Tree3 b8UpsOf false) 5 2 [] 1 5 0 1 = true ∧
    b2bAllFrom 8 (checkB2bMultiBot 3 3 b8Tree3 b8UpsOf false) 7 2 [] 1 7 0 1 = true := by decide

private theorem b8Tree3_maxLe_ok : b8Tree3.maxLe 22 = true := by decide

private theorem b16_rows_ok : checkRange 0 7 (checkB2bTwoDigitRow 4 b16Tree2) = true := by decide
private theorem b16Tree2_maxLe_ok : b16Tree2.maxLe 18 = true := by decide

private theorem b32_rows_ok : checkRange 0 15 (checkB2bTwoDigitRow 5 b32Tree2) = true := by decide
private theorem b32Tree2_maxLe_ok : b32Tree2.maxLe 32 = true := by decide

private theorem b64_rows_0_ok : checkRange 0 7 (checkB2bTwoDigitRow 6 b64Tree2) = true := by decide
private theorem b64_rows_1_ok : checkRange 8 15 (checkB2bTwoDigitRow 6 b64Tree2) = true := by decide
private theorem b64_rows_2_ok : checkRange 16 23 (checkB2bTwoDigitRow 6 b64Tree2) = true := by decide
private theorem b64_rows_3_ok : checkRange 24 31 (checkB2bTwoDigitRow 6 b64Tree2) = true := by decide
private theorem b64Tree2_maxLe_ok : b64Tree2.maxLe 60 = true := by decide

/-- **Base-`4` `s₄(x) ≤ 4` Global All-Orbit Escape (`≤ 22` Odd Steps, ARBITRARY `v_j ≥ 1`, ZERO `2^{71}`)**:
NO odd `3x + 1` orbit (periodic OR divergent) stays in `{x > 1 : baseDigitWeight 4 x ≤ 4}` for `22`
consecutive odd steps! -/
theorem base4_weight_le_four_global_all_orbit_escape {x : ℕ} (hodd : x % 2 = 1) (hgt : 1 < x) :
    ∃ i ≤ 22, syracuseIter i x = 1 ∨ 5 ≤ baseDigitWeight 4 (syracuseIter i x) := by
  refine b2b_escape_of_step (B := 4) (C := 4) (W_max := 4) (M := 21) (tree := b4Tree4)
    (by decide) (by decide) (by decide) b4Tree4_maxLe_ok ?_ hodd hgt
  refine checkB2bMulti_sound (b := 2) (W_max := 4)
    (upsOf := b4UpsOf) (checkR4 := true)
    (by decide) (Or.inr ⟨rfl, rfl⟩) ?_ ?_
  · intro r hr d hd1 hd4
    have : r = 0 ∨ r = 1 := by omega
    rcases this with rfl | rfl
    · exact checkRange_sound b4_ups_ok.1 hd1 (by omega)
    · exact checkRange_sound b4_ups_ok.2 hd1 (by omega)
  · intro j hj
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl
    · exact b4_bots_0_ok
    · exact b4_bots_1_ok

theorem base4_all_K_cycle_max_weight_ge_five {K n₀ : ℕ}
    (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hK : 0 < K) (hcyc : syracuseIter K n₀ = n₀) :
    ∃ j < K, 5 ≤ baseDigitWeight 4 (syracuseIter j n₀) :=
  all_K_cycle_of_escape (P := fun y => 5 ≤ baseDigitWeight 4 y) (fun _ h1 h2 => base4_weight_le_four_global_all_orbit_escape h1 h2) hodd hgt hK hcyc

/-- **Base-`8` `s₈(x) ≤ 3` Global All-Orbit Escape (`≤ 23` Odd Steps, ARBITRARY `v_j ≥ 1`, ZERO `2^{71}`)**:
NO odd `3x + 1` orbit (periodic OR divergent) stays in `{x > 1 : baseDigitWeight 8 x ≤ 3}` for `23`
consecutive odd steps! -/
theorem base8_weight_le_three_global_all_orbit_escape {x : ℕ} (hodd : x % 2 = 1) (hgt : 1 < x) :
    ∃ i ≤ 23, syracuseIter i x = 1 ∨ 4 ≤ baseDigitWeight 8 (syracuseIter i x) := by
  refine b2b_escape_of_step (B := 8) (C := 4) (W_max := 3) (M := 22) (tree := b8Tree3)
    (by decide) (by decide) (by decide) b8Tree3_maxLe_ok ?_ hodd hgt
  refine checkB2bMulti_sound (b := 3) (W_max := 3)
    (upsOf := b8UpsOf) (checkR4 := false)
    (by decide) (Or.inl rfl) ?_ ?_
  · intro r hr d hd1 hd8
    have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact checkRange_sound b8_ups_ok.1 hd1 (by omega)
    · exact checkRange_sound b8_ups_ok.2.1 hd1 (by omega)
    · exact checkRange_sound b8_ups_ok.2.2 hd1 (by omega)
  · intro j hj
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact b8_bots_0_ok.1
    · exact b8_bots_0_ok.2
    · exact b8_bots_1_ok.1
    · exact b8_bots_1_ok.2

theorem base8_all_K_cycle_max_weight_ge_four {K n₀ : ℕ}
    (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hK : 0 < K) (hcyc : syracuseIter K n₀ = n₀) :
    ∃ j < K, 4 ≤ baseDigitWeight 8 (syracuseIter j n₀) :=
  all_K_cycle_of_escape (P := fun y => 4 ≤ baseDigitWeight 8 y) (fun _ h1 h2 => base8_weight_le_three_global_all_orbit_escape h1 h2) hodd hgt hK hcyc

/-- **Base-`16` `s₁₆(x) ≤ 2` Global All-Orbit Escape (`≤ 19` Odd Steps, ARBITRARY `v_j ≥ 1`, ZERO `2^{71}`)**:
NO odd `3x + 1` orbit stays in `{x > 1 : baseDigitWeight 16 x ≤ 2}` for `19` consecutive odd steps! -/
theorem base16_weight_le_two_global_all_orbit_escape {x : ℕ} (hodd : x % 2 = 1) (hgt : 1 < x) :
    ∃ i ≤ 19, syracuseIter i x = 1 ∨ 3 ≤ baseDigitWeight 16 (syracuseIter i x) := by
  refine b2b_escape_of_step (B := 16) (C := 4) (W_max := 2) (M := 18) (tree := b16Tree2)
    (by decide) (by decide) (by decide) b16Tree2_maxLe_ok ?_ hodd hgt
  exact checkB2bTwoDigit_sound (b := 4) (by decide) (fun j hj => checkRange_sound b16_rows_ok (by omega) (by omega))

theorem base16_all_K_cycle_max_weight_ge_three {K n₀ : ℕ}
    (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hK : 0 < K) (hcyc : syracuseIter K n₀ = n₀) :
    ∃ j < K, 3 ≤ baseDigitWeight 16 (syracuseIter j n₀) :=
  all_K_cycle_of_escape (P := fun y => 3 ≤ baseDigitWeight 16 y) (fun _ h1 h2 => base16_weight_le_two_global_all_orbit_escape h1 h2) hodd hgt hK hcyc

/-- **Base-`32` `s₃₂(x) ≤ 2` Global All-Orbit Escape (`≤ 33` Odd Steps, ARBITRARY `v_j ≥ 1`, ZERO `2^{71}`)**:
NO odd `3x + 1` orbit stays in `{x > 1 : baseDigitWeight 32 x ≤ 2}` for `33` consecutive odd steps! -/
theorem base32_weight_le_two_global_all_orbit_escape {x : ℕ} (hodd : x % 2 = 1) (hgt : 1 < x) :
    ∃ i ≤ 33, syracuseIter i x = 1 ∨ 3 ≤ baseDigitWeight 32 (syracuseIter i x) := by
  refine b2b_escape_of_step (B := 32) (C := 4) (W_max := 2) (M := 32) (tree := b32Tree2)
    (by decide) (by decide) (by decide) b32Tree2_maxLe_ok ?_ hodd hgt
  exact checkB2bTwoDigit_sound (b := 5) (by decide) (fun j hj => checkRange_sound b32_rows_ok (by omega) (by omega))

theorem base32_all_K_cycle_max_weight_ge_three {K n₀ : ℕ}
    (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hK : 0 < K) (hcyc : syracuseIter K n₀ = n₀) :
    ∃ j < K, 3 ≤ baseDigitWeight 32 (syracuseIter j n₀) :=
  all_K_cycle_of_escape (P := fun y => 3 ≤ baseDigitWeight 32 y) (fun _ h1 h2 => base32_weight_le_two_global_all_orbit_escape h1 h2) hodd hgt hK hcyc

/-- **Base-`64` `s₆₄(x) ≤ 2` Global All-Orbit Escape (`≤ 61` Odd Steps, `s₂` UP TO `12`, ARBITRARY `v_j ≥ 1`, ZERO `2^{71}`)**:
NO odd `3x + 1` orbit stays in `{x > 1 : baseDigitWeight 64 x ≤ 2}` for `61` consecutive odd steps! -/
theorem base64_weight_le_two_global_all_orbit_escape {x : ℕ} (hodd : x % 2 = 1) (hgt : 1 < x) :
    ∃ i ≤ 61, syracuseIter i x = 1 ∨ 3 ≤ baseDigitWeight 64 (syracuseIter i x) := by
  refine b2b_escape_of_step (B := 64) (C := 4) (W_max := 2) (M := 60) (tree := b64Tree2)
    (by decide) (by decide) (by decide) b64Tree2_maxLe_ok ?_ hodd hgt
  refine checkB2bTwoDigit_sound (b := 6) (by decide) fun j hj => ?_
  by_cases h1 : j ≤ 7
  · exact checkRange_sound b64_rows_0_ok (by omega) h1
  · by_cases h2 : j ≤ 15
    · exact checkRange_sound b64_rows_1_ok (by omega) h2
    · by_cases h3 : j ≤ 23
      · exact checkRange_sound b64_rows_2_ok (by omega) h3
      · exact checkRange_sound b64_rows_3_ok (by omega) (by omega)

theorem base64_all_K_cycle_max_weight_ge_three {K n₀ : ℕ}
    (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hK : 0 < K) (hcyc : syracuseIter K n₀ = n₀) :
    ∃ j < K, 3 ≤ baseDigitWeight 64 (syracuseIter j n₀) :=
  all_K_cycle_of_escape (P := fun y => 3 ≤ baseDigitWeight 64 y) (fun _ h1 h2 => base64_weight_le_two_global_all_orbit_escape h1 h2) hodd hgt hK hcyc

end BaseTwoPowBDAG

/-! ## §2. `[JM2A]` Binary Zero-Bit `z₂(x)` Forward Strict-DAG (INFINITE `s₂(x) → ∞`, Near-Mersenne!) -/

section BinaryZeroBitDAG

/-- Canonical odd integer value of a Base-`2` gap list (`[] ↦ 1`, `g :: r ↦ 1 + 2^g * val r`). -/
def b2ChunkVal : List ℕ → ℕ
  | [] => 1
  | g :: rest => 1 + 2 ^ g * b2ChunkVal rest

/-- Base-`(C + 1)` injective key encoding a zero-bit gap list `gs`. -/
def keyZ2 (C : ℕ) (gs : List ℕ) : ℕ :=
  gs.foldl (fun acc g => acc * (C + 1) + g) 0

/-- Inductive realization of a capped Base-`2` `1`-bit gap list `s` by an odd integer `V`. -/
inductive B2Realizes (C : ℕ) : List ℕ → ℕ → Prop
  | single : B2Realizes C [] 1
  | step (g : ℕ) (rest : List ℕ) (g_real y : ℕ)
      (hg_pos : 1 ≤ g_real) (hg_cap : min g_real C = g)
      (hrest : B2Realizes C rest y) :
      B2Realizes C (g :: rest) (1 + 2 ^ g_real * y)

theorem b2ChunkVal_odd (c : List ℕ) (hc : ∀ g ∈ c, 1 ≤ g) : b2ChunkVal c % 2 = 1 := by
  cases c with
  | nil => rfl
  | cons g rest =>
    have hg : 1 ≤ g := hc g (List.mem_cons_self ..)
    obtain ⟨g', rfl⟩ := Nat.exists_eq_add_of_le hg
    simp only [b2ChunkVal]; rw [pow_add, pow_one, mul_assoc]; omega

theorem b2ChunkVal_pos (c : List ℕ) : 0 < b2ChunkVal c := by
  cases c <;> simp [b2ChunkVal]

theorem b2ChunkVal_topBit (c : List ℕ) (hc : ∀ g ∈ c, 1 ≤ g) :
    w13TopBit (b2ChunkVal c) = c.sum := by
  induction c with
  | nil => rfl
  | cons g rest ih =>
    have hg : 1 ≤ g := hc g (List.mem_cons_self ..)
    have h1lt : 1 < 2 ^ g := by have := Nat.pow_le_pow_right (by decide : 0 < 2) hg; omega
    simp only [b2ChunkVal, List.sum_cons]
    rw [w13TopBit_add_mul_two_pow h1lt (b2ChunkVal_pos rest),
        ih (fun x hx => hc x (List.mem_cons_of_mem g hx))]

theorem b2Realizes_props {C : ℕ} {s : List ℕ} {x : ℕ} (h : B2Realizes C s x) :
    x % 2 = 1 ∧ 0 < x ∧ w13Popcount x = s.length + 1 ∧ (∀ g ∈ s, g ≤ C) := by
  induction h with
  | single => exact ⟨rfl, by decide, rfl, fun _ hm => by simp at hm⟩
  | step g rest g_real y hg_pos hg_cap _ ih =>
    have h1lt : 1 < 2 ^ g_real := by have := Nat.pow_le_pow_right (by decide : 0 < 2) hg_pos; omega
    obtain ⟨g', rfl⟩ := Nat.exists_eq_add_of_le hg_pos
    have hodd : (1 + 2 ^ (1 + g') * y) % 2 = 1 := by rw [pow_add, pow_one, mul_assoc]; omega
    have hpop : w13Popcount (1 + 2 ^ (1 + g') * y) = rest.length + 1 + 1 := by
      rw [w13Popcount_add_mul_two_pow (1 + g') 1 y h1lt, w13Popcount_one, ih.2.2.1]; omega
    refine ⟨hodd, by omega, by simpa using hpop, ?_⟩
    intro g' hm; rcases List.mem_cons.mp hm with rfl | hm
    · rw [← hg_cap]; exact Nat.min_le_right _ _
    · exact ih.2.2.2 g' hm

theorem b2Realizes_concat {C : ℕ} {s₁ s₂ : List ℕ} {x₁ x₂ g_real : ℕ}
    (h₁ : B2Realizes C s₁ x₁) (h₂ : B2Realizes C s₂ x₂) (hg : 1 ≤ g_real) :
    B2Realizes C (s₁ ++ (min g_real C :: s₂)) (x₁ + 2 ^ (w13TopBit x₁ + g_real) * x₂) := by
  induction h₁ with
  | single =>
    simpa [w13TopBit_le_one (by decide : 1 ≤ 1)] using B2Realizes.step (min g_real C) s₂ g_real x₂ hg rfl h₂
  | step g rest gr y hgr hcap hrest ih =>
    have h1lt : 1 < 2 ^ gr := by have := Nat.pow_le_pow_right (by decide : 0 < 2) hgr; omega
    have hypos : 0 < y := (b2Realizes_props hrest).2.1
    rw [w13TopBit_add_mul_two_pow h1lt hypos]
    have heq : 1 + 2 ^ gr * y + 2 ^ (gr + w13TopBit y + g_real) * x₂ =
        1 + 2 ^ gr * (y + 2 ^ (w13TopBit y + g_real) * x₂) := by
      rw [show gr + w13TopBit y + g_real = gr + (w13TopBit y + g_real) by omega, pow_add]; ring
    rw [heq]
    exact B2Realizes.step g (rest ++ min g_real C :: s₂) gr _ hgr hcap ih

def b2GapsOfAux (C : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, m =>
    if m ≤ 1 then []
    else
      let g := twoVal (m - 1)
      let y := stripTwos (m - 1)
      min g C :: b2GapsOfAux C fuel y

def b2GapsOf (C m : ℕ) : List ℕ := b2GapsOfAux C m m

private theorem b2GapsOfAux_eq {C f₁ f₂ m : ℕ} (h₁ : m ≤ f₁) (h₂ : m ≤ f₂) :
    b2GapsOfAux C f₁ m = b2GapsOfAux C f₂ m := by
  induction f₁ generalizing f₂ m with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0; cases f₂ <;> simp [b2GapsOfAux]
  | succ f₁ ih =>
    cases f₂ with
    | zero =>
      have hm0 : m = 0 := by omega
      subst hm0; simp [b2GapsOfAux]
    | succ f₂ =>
      simp only [b2GapsOfAux]; split_ifs with hle
      · rfl
      · congr 1
        have hmul := twoVal_mul_stripTwos (m - 1)
        have h2pos : 1 ≤ 2 ^ twoVal (m - 1) := Nat.one_le_two_pow
        have hyle : stripTwos (m - 1) ≤ m - 1 := by
          have := Nat.mul_le_mul_right (stripTwos (m - 1)) h2pos; omega
        exact ih (by omega) (by omega)

theorem b2GapsOf_sound {C m : ℕ} (hC : 1 ≤ C) (hm_pos : 0 < m) (hodd : m % 2 = 1) :
    B2Realizes C (b2GapsOf C m) m ∧ (∀ g ∈ b2GapsOf C m, 1 ≤ g ∧ g ≤ C) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm1 : m ≤ 1
    · have hmeq : m = 1 := by omega
      subst hmeq
      refine ⟨?_, fun _ hm => by simp [b2GapsOf, b2GapsOfAux] at hm⟩
      simpa [b2GapsOf, b2GapsOfAux] using B2Realizes.single
    · have hstep : b2GapsOf C m = min (twoVal (m - 1)) C :: b2GapsOf C (stripTwos (m - 1)) := by
        cases m with
        | zero => omega
        | succ k =>
          unfold b2GapsOf; rw [b2GapsOfAux]
          have hnot : ¬ (k + 1 ≤ 1) := by omega
          simp only [hnot, ↓reduceIte]; congr 1
          have hmul := twoVal_mul_stripTwos k
          have h2pos : 1 ≤ 2 ^ twoVal k := Nat.one_le_two_pow
          have hle : stripTwos k ≤ k := by
            have := Nat.mul_le_mul_right (stripTwos k) h2pos; omega
          exact b2GapsOfAux_eq (by simpa using hle) le_rfl
      have hev : (m - 1) % 2 = 0 := by omega
      have htv : 1 ≤ twoVal (m - 1) := by rw [twoVal_even (by omega) hev]; omega
      have hmul := twoVal_mul_stripTwos (m - 1)
      have h2ge : 2 ≤ 2 ^ twoVal (m - 1) := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) htv; simpa using this
      have hy_pos : 0 < stripTwos (m - 1) := by
        by_contra h0; have : stripTwos (m - 1) = 0 := by omega
        rw [this, mul_zero] at hmul; omega
      have hy_lt : stripTwos (m - 1) < m := by
        have := Nat.mul_le_mul_right (stripTwos (m - 1)) h2ge; omega
      have hy_odd : stripTwos (m - 1) % 2 = 1 := stripTwos_mod_two (by omega)
      obtain ⟨hry, hgy⟩ := ih (stripTwos (m - 1)) hy_lt hy_pos hy_odd
      rw [hstep]
      have hm_eq : m = 1 + 2 ^ twoVal (m - 1) * stripTwos (m - 1) := by omega
      refine ⟨?_, ?_⟩
      · conv_rhs => rw [hm_eq]
        exact B2Realizes.step (min (twoVal (m - 1)) C) _ (twoVal (m - 1)) _ htv rfl hry
      · intro g hg; rcases List.mem_cons.mp hg with rfl | hg
        · exact ⟨Nat.le_min.mpr ⟨htv, hC⟩, Nat.min_le_right _ _⟩
        · exact hgy g hg

def b2SplitFirst (C : ℕ) : List ℕ → List ℕ × Option (List ℕ)
  | [] => ([], none)
  | g :: rest =>
    if g = C then ([], some rest)
    else
      let p := b2SplitFirst C rest
      (g :: p.1, p.2)

theorem b2SplitFirst_spec {C : ℕ} {s : List ℕ} (hs : ∀ g ∈ s, 1 ≤ g ∧ g ≤ C) :
    let p := b2SplitFirst C s
    (∀ g ∈ p.1, 1 ≤ g ∧ g < C) ∧
    (match p.2 with
      | none => s = p.1
      | some rest => s = p.1 ++ (C :: rest) ∧ ∀ g ∈ rest, 1 ≤ g ∧ g ≤ C) := by
  induction s with
  | nil => simp [b2SplitFirst]
  | cons g rest ih =>
    have hg := hs g (List.mem_cons_self ..)
    have hrest := ih (fun x hx => hs x (List.mem_cons_of_mem g hx))
    dsimp only at hrest ⊢
    unfold b2SplitFirst
    split_ifs with hC
    · subst hC
      exact ⟨fun _ hm => by simp at hm, rfl, fun x hx => hs x (List.mem_cons_of_mem _ hx)⟩
    · refine ⟨?_, ?_⟩
      · intro x hx; rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨hg.1, by omega⟩
        · exact hrest.1 x hx
      · cases h2 : (b2SplitFirst C rest).2 with
        | none => rw [h2] at hrest; simp only at hrest ⊢; conv_lhs => rw [hrest.2]
        | some tl =>
          rw [h2] at hrest; simp only at hrest ⊢
          exact ⟨by simp only [List.cons_append]; conv_lhs => rw [hrest.2.1], hrest.2.2⟩

theorem b2Realizes_no_cap {C : ℕ} {c : List ℕ} {x : ℕ}
    (hc : ∀ g ∈ c, 1 ≤ g ∧ g < C) (h : B2Realizes C c x) :
    x = b2ChunkVal c := by
  induction h with
  | single => rfl
  | step g rest g_real y _ hcap _ ih =>
    have hg := hc g (List.mem_cons_self ..)
    have hge : g_real = g := by omega
    rw [hge, b2ChunkVal, ih (fun z hz => hc z (List.mem_cons_of_mem g hz))]

theorem b2Realizes_split_cap {C : ℕ} {c rest : List ℕ} {x : ℕ}
    (hc : ∀ g ∈ c, 1 ≤ g ∧ g < C) (h : B2Realizes C (c ++ C :: rest) x) :
    ∃ g_real ≥ C, ∃ y, B2Realizes C rest y ∧ x = b2ChunkVal c + 2 ^ (c.sum + g_real) * y := by
  induction c generalizing x with
  | nil =>
    cases h with
    | step _ _ g_real y _ hcap hrest =>
      have hgC : C ≤ g_real := by omega
      exact ⟨g_real, hgC, y, hrest, by simp [b2ChunkVal]⟩
  | cons g tl ih =>
    cases h with
    | step _ _ g_real y _ hcap hrest =>
      have hg := hc g (List.mem_cons_self ..)
      have hge : g_real = g := by omega
      obtain ⟨gr, hgrC, z, hz, hy_eq⟩ := ih (fun u hu => hc u (List.mem_cons_of_mem g hu)) hrest
      refine ⟨gr, hgrC, z, hz, ?_⟩
      rw [hge, hy_eq, b2ChunkVal, List.sum_cons, mul_add, ← mul_assoc, ← pow_add]
      ring_nf

/-- Base-`2` carry-isolation for `3 * x` with exact top-bit preservation (`w13TopBit (3 * x)`!). -/
theorem b2_mul3_carry_isolation {C : ℕ} {c rest : List ℕ} {x : ℕ}
    (hC : 3 ≤ C) (hc : ∀ g ∈ c, 1 ≤ g ∧ g < C)
    (h : B2Realizes C (c ++ C :: rest) x) :
    let A := b2ChunkVal c
    let δ := w13TopBit (3 * A) - c.sum
    (1 ≤ δ ∧ δ ≤ 2) ∧
    ∃ gr ≥ C, ∃ y, B2Realizes C rest y ∧
      x = A + 2 ^ (c.sum + gr) * y ∧
      w13TopBit x = c.sum + gr + w13TopBit y ∧
      w13Popcount (3 * x) = w13Popcount (3 * A) + w13Popcount (3 * y) ∧
      (∀ r' m, B2Realizes C r' m → m ≤ 3 * y →
        ∃ ng, C - δ ≤ ng ∧ ng ≤ C ∧
          B2Realizes C (b2GapsOf C (3 * A) ++ ng :: r') (3 * A + 2 ^ (c.sum + gr) * m)) := by
  dsimp only
  obtain ⟨gr, hgrC, y, hy, hx_eq⟩ := b2Realizes_split_cap hc h
  set A := b2ChunkVal c
  have hA_odd : A % 2 = 1 := b2ChunkVal_odd c (fun g hg => (hc g hg).1)
  have hA_pos : 0 < A := b2ChunkVal_pos c
  have htopA : w13TopBit A = c.sum := b2ChunkVal_topBit c (fun g hg => (hc g hg).1)
  obtain ⟨hA_lo, hA_hi⟩ := w13TopBit_bounds hA_pos
  rw [htopA] at hA_lo hA_hi
  have h3A_lo : 2 ^ (c.sum + 1) ≤ 3 * A := by rw [pow_succ']; omega
  have h3A_hi : 3 * A < 2 ^ (c.sum + 3) := by
    have : 2 ^ (c.sum + 3) = 4 * 2 ^ (c.sum + 1) := by rw [show c.sum + 3 = (c.sum + 1) + 2 by omega, pow_add]; ring
    omega
  obtain ⟨h3_lo, h3_hi⟩ := w13TopBit_bounds (show 0 < 3 * A by omega)
  have htop3_lo : c.sum + 1 ≤ w13TopBit (3 * A) := by
    by_contra hlt
    have : 2 ^ (w13TopBit (3 * A) + 1) ≤ 2 ^ (c.sum + 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    omega
  have htop3_hi : w13TopBit (3 * A) ≤ c.sum + 2 := by
    by_contra hgt
    have : 2 ^ (c.sum + 3) ≤ 2 ^ w13TopBit (3 * A) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    omega
  set δ := w13TopBit (3 * A) - c.sum
  have hδ : 1 ≤ δ ∧ δ ≤ 2 := by omega
  have hA_lt_pow : A < 2 ^ (c.sum + gr) :=
    lt_of_lt_of_le hA_hi (Nat.pow_le_pow_right (by decide) (by omega))
  have h3A_lt_pow : 3 * A < 2 ^ (c.sum + gr) :=
    lt_of_lt_of_le h3A_hi (Nat.pow_le_pow_right (by decide) (by omega))
  have hy_pos : 0 < y := (b2Realizes_props hy).2.1
  have htopx : w13TopBit x = c.sum + gr + w13TopBit y := by
    rw [hx_eq]; exact w13TopBit_add_mul_two_pow hA_lt_pow hy_pos
  have h3x_eq : 3 * x = 3 * A + 2 ^ (c.sum + gr) * (3 * y) := by rw [hx_eq]; ring
  have hpop : w13Popcount (3 * x) = w13Popcount (3 * A) + w13Popcount (3 * y) := by
    rw [h3x_eq]; exact w13Popcount_add_mul_two_pow _ _ _ h3A_lt_pow
  refine ⟨hδ, gr, hgrC, y, hy, hx_eq, htopx, hpop, fun r' m hr' _ => ?_⟩
  set g' := gr - δ
  have hg'_ge : C - δ ≤ g' := by omega
  have hg'_pos : 1 ≤ g' := by omega
  have hsum_eq : w13TopBit (3 * A) + g' = c.sum + gr := by omega
  have h3A_real : B2Realizes C (b2GapsOf C (3 * A)) (3 * A) :=
    (b2GapsOf_sound (by omega) (by omega) (by omega)).1
  have hcat := b2Realizes_concat h3A_real hr' hg'_pos
  rw [hsum_eq] at hcat
  exact ⟨min g' C, Nat.le_min.mpr ⟨hg'_ge, by omega⟩, Nat.min_le_right _ _, hcat⟩

/-- Base-`2` bottom-chunk Syracuse carry isolation for `syracuseStep V` (`g₀ = 1` case of `z₂`). -/
theorem b2_syr_z2_carry_isolation {C : ℕ} {c rest : List ℕ} {V : ℕ}
    (hC : 3 ≤ C) (hc : ∀ g ∈ c, 1 ≤ g ∧ g < C)
    (h : B2Realizes C (c ++ C :: rest) V) :
    let A := b2ChunkVal c
    let w := syracuseVal A
    let sA := syracuseStep A
    let δ := w13TopBit (3 * A + 1) - c.sum
    (1 ≤ δ ∧ δ ≤ 2) ∧
    ∃ gr ≥ C, ∃ y, B2Realizes C rest y ∧
      V = A + 2 ^ (c.sum + gr) * y ∧
      w13TopBit V = c.sum + gr + w13TopBit y ∧
      syracuseVal V = w ∧
      syracuseStep V = sA + 2 ^ (c.sum + gr - w) * (3 * y) ∧
      w13Popcount (syracuseStep V - 1) = w13Popcount (sA - 1) + w13Popcount (3 * y) ∧
      (∀ r' m, B2Realizes C r' m →
        (sA = 1 → ∃ ng0, C - δ ≤ ng0 ∧ ng0 ≤ C ∧
          c.sum + gr - w ≥ C - δ ∧ min (c.sum + gr - w) C = ng0 ∧
          sA - 1 + 2 ^ (c.sum + gr - w) * m = 2 ^ (c.sum + gr - w) * m) ∧
        (1 < sA → ∃ ng1, C - δ ≤ ng1 ∧ ng1 ≤ C ∧
          B2Realizes C (b2GapsOf C (stripTwos (sA - 1)) ++ ng1 :: r')
            (stripTwos (sA - 1) + 2 ^ (c.sum + gr - w - twoVal (sA - 1)) * m) ∧
          sA - 1 + 2 ^ (c.sum + gr - w) * m =
            2 ^ twoVal (sA - 1) * (stripTwos (sA - 1) + 2 ^ (c.sum + gr - w - twoVal (sA - 1)) * m))) := by
  dsimp only
  obtain ⟨gr, hgrC, y, hy, hV_eq⟩ := b2Realizes_split_cap hc h
  set A := b2ChunkVal c
  have hA_odd : A % 2 = 1 := b2ChunkVal_odd c (fun g hg => (hc g hg).1)
  have hA_pos : 0 < A := b2ChunkVal_pos c
  have htopA : w13TopBit A = c.sum := b2ChunkVal_topBit c (fun g hg => (hc g hg).1)
  obtain ⟨hA_lo, hA_hi⟩ := w13TopBit_bounds hA_pos
  rw [htopA] at hA_lo hA_hi
  have h3A1_lo : 2 ^ (c.sum + 1) ≤ 3 * A + 1 := by rw [pow_succ']; omega
  have h3A1_hi : 3 * A + 1 < 2 ^ (c.sum + 3) := by
    have : 2 ^ (c.sum + 3) = 4 * 2 ^ (c.sum + 1) := by rw [show c.sum + 3 = (c.sum + 1) + 2 by omega, pow_add]; ring
    omega
  obtain ⟨h3_lo, h3_hi⟩ := w13TopBit_bounds (show 0 < 3 * A + 1 by omega)
  have htop3_lo : c.sum + 1 ≤ w13TopBit (3 * A + 1) := by
    by_contra hlt
    have : 2 ^ (w13TopBit (3 * A + 1) + 1) ≤ 2 ^ (c.sum + 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    omega
  have htop3_hi : w13TopBit (3 * A + 1) ≤ c.sum + 2 := by
    by_contra hgt
    have : 2 ^ (c.sum + 3) ≤ 2 ^ w13TopBit (3 * A + 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    omega
  set δ := w13TopBit (3 * A + 1) - c.sum
  have hδ : 1 ≤ δ ∧ δ ≤ 2 := by omega
  have hA_lt_pow : A < 2 ^ (c.sum + gr) := lt_of_lt_of_le hA_hi (Nat.pow_le_pow_right (by decide) (by omega))
  have h3A1_lt : 3 * A + 1 < 2 ^ (c.sum + gr) := lt_of_lt_of_le h3A1_hi (Nat.pow_le_pow_right (by decide) (by omega))
  have hy_pos : 0 < y := (b2Realizes_props hy).2.1
  have htopV : w13TopBit V = c.sum + gr + w13TopBit y := by
    rw [hV_eq]; exact w13TopBit_add_mul_two_pow hA_lt_pow hy_pos
  set w := syracuseVal A
  set sA := syracuseStep A
  have hw_mul : 2 ^ w * sA = 3 * A + 1 := syracuseVal_mul_syracuseStep A
  have hsA_odd : sA % 2 = 1 := syracuseStep_mod_two A
  have hsA_pos : 0 < sA := syracuseStep_pos A
  have htop_sA : w13TopBit (3 * A + 1) = w + w13TopBit sA := by
    rw [← hw_mul, w13TopBit_mul_two_pow hsA_pos]
  have hw_lt : w < c.sum + gr := by omega
  have h3V1 : 3 * V + 1 = 2 ^ w * (sA + 2 ^ (c.sum + gr - w) * (3 * y)) := by
    calc 3 * V + 1 = (3 * A + 1) + 2 ^ (c.sum + gr) * (3 * y) := by rw [hV_eq]; ring
      _ = 2 ^ w * sA + 2 ^ (w + (c.sum + gr - w)) * (3 * y) := by
            rw [← hw_mul, Nat.add_sub_of_le (le_of_lt hw_lt)]
      _ = 2 ^ w * (sA + 2 ^ (c.sum + gr - w) * (3 * y)) := by rw [pow_add]; ring
  have hrhs_odd : (sA + 2 ^ (c.sum + gr - w) * (3 * y)) % 2 = 1 := by
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ c.sum + gr - w by omega)
    rw [he, pow_add, pow_one, mul_assoc]; omega
  have hfac := syracuseVal_mul_syracuseStep V
  have hsV_odd := syracuseStep_mod_two V
  have hw_eq : syracuseVal V = w := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show syracuseVal V + 1 ≤ w by omega)
      rw [h3V1, hd, pow_add, pow_succ, mul_assoc, mul_assoc] at hfac
      have hc := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (syracuseVal V)) hfac; omega
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show w + 1 ≤ syracuseVal V by omega)
      rw [h3V1, hd, pow_add, pow_succ, mul_assoc, mul_assoc] at hfac
      have hc := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos w) hfac; omega
  have hsV_eq : syracuseStep V = sA + 2 ^ (c.sum + gr - w) * (3 * y) := by
    rw [hw_eq, h3V1] at hfac; exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos w) hfac
  have hsA_lt : sA < 2 ^ (c.sum + gr - w) := by
    have h1 : 2 ^ w * sA < 2 ^ w * 2 ^ (c.sum + gr - w) := by
      rw [hw_mul, ← pow_add, Nat.add_sub_of_le (le_of_lt hw_lt)]; exact h3A1_lt
    exact Nat.lt_of_mul_lt_mul_left h1
  have hpop_sub : w13Popcount (syracuseStep V - 1) = w13Popcount (sA - 1) + w13Popcount (3 * y) := by
    have hsub : syracuseStep V - 1 = (sA - 1) + 2 ^ (c.sum + gr - w) * (3 * y) := by omega
    rw [hsub]; exact w13Popcount_add_mul_two_pow _ _ _ (by omega)
  refine ⟨hδ, gr, hgrC, y, hy, hV_eq, htopV, hw_eq, hsV_eq, hpop_sub, fun r' m hr' => ⟨?_, ?_⟩⟩
  · intro hsA1
    have htop0 : w13TopBit sA = 0 := by rw [hsA1]; exact w13TopBit_le_one le_rfl
    have hge : C - δ ≤ c.sum + gr - w := by omega
    refine ⟨min (c.sum + gr - w) C, Nat.le_min.mpr ⟨hge, by omega⟩, Nat.min_le_right _ _, hge, rfl, ?_⟩
    rw [hsA1]; simp
  · intro hsA_gt
    set a₀ := twoVal (sA - 1)
    set V₀ := stripTwos (sA - 1)
    have hmul0 : 2 ^ a₀ * V₀ = sA - 1 := twoVal_mul_stripTwos (sA - 1)
    have hV0_pos : 0 < V₀ := stripTwos_pos (by omega)
    have hV0_odd : V₀ % 2 = 1 := stripTwos_mod_two (by omega)
    have htop_sA_sub : w13TopBit (sA - 1) = w13TopBit sA := by
      obtain ⟨hlo, hhi⟩ := w13TopBit_bounds hsA_pos
      have hts_pos : 1 ≤ w13TopBit sA := by
        by_contra h0; have : w13TopBit sA = 0 := by omega
        rw [this] at hhi; omega
      have hne_pow : sA ≠ 2 ^ w13TopBit sA := by
        intro heq; obtain ⟨t', ht'⟩ := Nat.exists_eq_add_of_le hts_pos
        rw [ht', pow_add, pow_one] at heq; omega
      exact w13TopBit_eq_of_bounds (by omega) (by omega)
    have htop_V0 : w13TopBit sA = a₀ + w13TopBit V₀ := by
      rw [← htop_sA_sub, ← hmul0, w13TopBit_mul_two_pow hV0_pos]
    set g' := gr - δ
    have hg'_ge : C - δ ≤ g' := by omega
    have hg'_pos : 1 ≤ g' := by omega
    have hexp_eq : w13TopBit V₀ + g' = c.sum + gr - w - a₀ := by omega
    have hV0_real := (b2GapsOf_sound (C := C) (by omega) hV0_pos hV0_odd).1
    have hcat := b2Realizes_concat hV0_real hr' hg'_pos
    rw [hexp_eq] at hcat
    have ha0_le : a₀ ≤ c.sum + gr - w := by omega
    have hdecomp : sA - 1 + 2 ^ (c.sum + gr - w) * m =
        2 ^ a₀ * (V₀ + 2 ^ (c.sum + gr - w - a₀) * m) := by
      rw [mul_add, hmul0, ← mul_assoc, ← pow_add, Nat.add_sub_of_le ha0_le]
    exact ⟨min g' C, Nat.le_min.mpr ⟨hg'_ge, by omega⟩, Nat.min_le_right _ _, hcat, hdecomp⟩

/-- Inductive realization of a Binary Zero-Bit gap state `s` (`1 ≤ g ≤ C`) by an odd integer `x > 1`. -/
inductive Z2Realizes (C : ℕ) : List ℕ → ℕ → Prop
  | mersenne (g L : ℕ) (hL : 1 ≤ L) (hg : min (L + 1) C = g) :
      Z2Realizes C [g] (2 ^ (L + 1) - 1)
  | withZeros (g₀ gtop : ℕ) (v_gaps : List ℕ) (g₀_r gtop_r V : ℕ)
      (hg0_pos : 1 ≤ g₀_r) (hg0_cap : min g₀_r C = g₀)
      (hgt_pos : 1 ≤ gtop_r) (hgt_cap : min gtop_r C = gtop)
      (hV : B2Realizes C v_gaps V) :
      Z2Realizes C (g₀ :: v_gaps ++ [gtop])
        (2 ^ (g₀_r + w13TopBit V + gtop_r + 1) - 1 - 2 ^ g₀_r * V)

theorem z2Realizes_props {C : ℕ} {s : List ℕ} {x : ℕ} (hC : 2 ≤ C) (h : Z2Realizes C s x) :
    1 < x ∧ x % 2 = 1 ∧ w13ZeroBits x = s.length - 1 ∧ (∀ g ∈ s, 1 ≤ g ∧ g ≤ C) := by
  cases h with
  | mersenne g L hL hg =>
    have hpow : 4 ≤ 2 ^ (L + 1) := by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ L + 1 by omega); simpa using this
    have hodd : (2 ^ (L + 1) - 1) % 2 = 1 := by rw [pow_succ']; omega
    have htop : w13TopBit (2 ^ (L + 1) - 1) = L := by
      apply w13TopBit_eq_of_bounds
      · rw [pow_succ']; have : 1 ≤ 2 ^ L := Nat.one_le_two_pow; omega
      · omega
    have hz : w13ZeroBits (2 ^ (L + 1) - 1) = 0 := by
      rw [w13ZeroBits_eq_popcount_complement (by omega), htop]
      have : 2 ^ (L + 1) - 1 - (2 ^ (L + 1) - 1) = 0 := Nat.sub_self _
      rw [this, w13Popcount_zero]
    refine ⟨by omega, hodd, by simp [hz], ?_⟩
    intro g' hm; simp at hm; subst hm; subst hg
    exact ⟨Nat.le_min.mpr ⟨by omega, by omega⟩, Nat.min_le_right _ _⟩
  | withZeros g₀ gtop v_gaps g₀_r gtop_r V hg0_pos hg0_cap hgt_pos hgt_cap hV =>
    obtain ⟨hV_odd, hV_pos, hV_pop, hV_le⟩ := b2Realizes_props hV
    obtain ⟨hV_lo, hV_hi⟩ := w13TopBit_bounds hV_pos
    set L := g₀_r + w13TopBit V + gtop_r
    have hU_lt : 2 ^ g₀_r * V < 2 ^ L := by
      calc 2 ^ g₀_r * V < 2 ^ g₀_r * 2 ^ (w13TopBit V + 1) :=
            Nat.mul_lt_mul_of_pos_left hV_hi (Nat.two_pow_pos _)
        _ = 2 ^ (g₀_r + w13TopBit V + 1) := by rw [← pow_add, ← Nat.add_assoc]
        _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
    have hL_ge : 2 ≤ L := by omega
    have h2L_ge : 4 ≤ 2 ^ L := by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hL_ge; simpa using this
    have hx_lo : 2 ^ L ≤ 2 ^ (L + 1) - 1 - 2 ^ g₀_r * V := by rw [pow_succ']; omega
    have hx_hi : 2 ^ (L + 1) - 1 - 2 ^ g₀_r * V < 2 ^ (L + 1) := by omega
    have htop : w13TopBit (2 ^ (L + 1) - 1 - 2 ^ g₀_r * V) = L := w13TopBit_eq_of_bounds hx_lo hx_hi
    have hU_even : (2 ^ g₀_r * V) % 2 = 0 := by
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hg0_pos
      rw [he, pow_add, pow_one, mul_assoc]; omega
    have hodd : (2 ^ (L + 1) - 1 - 2 ^ g₀_r * V) % 2 = 1 := by rw [pow_succ']; omega
    have hcomp : 2 ^ (L + 1) - 1 - (2 ^ (L + 1) - 1 - 2 ^ g₀_r * V) = 2 ^ g₀_r * V := by omega
    have hz : w13ZeroBits (2 ^ (L + 1) - 1 - 2 ^ g₀_r * V) = v_gaps.length + 1 := by
      rw [w13ZeroBits_eq_popcount_complement (by omega), htop, hcomp, w13Popcount_mul_two_pow, hV_pop]
    refine ⟨by omega, hodd, by simp [hz], ?_⟩
    intro g' hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨by rw [← hg0_cap]; exact Nat.le_min.mpr ⟨hg0_pos, by omega⟩, by rw [← hg0_cap]; exact Nat.min_le_right _ _⟩
    · rcases List.mem_append.mp hm with hm | hm
      · have hpos_all : ∀ {s V}, B2Realizes C s V → ∀ g ∈ s, 1 ≤ g := by
          intro s V h; induction h with
          | single => intro _ hm; simp at hm
          | step g rest gr _ hgr hcap _ ih =>
            intro g' hm'; rcases List.mem_cons.mp hm' with rfl | hm'
            · rw [← hcap]; exact Nat.le_min.mpr ⟨hgr, by omega⟩
            · exact ih g' hm'
        exact ⟨hpos_all hV g' hm, hV_le g' hm⟩
      · simp at hm; subst hm
        exact ⟨by rw [← hgt_cap]; exact Nat.le_min.mpr ⟨hgt_pos, by omega⟩, by rw [← hgt_cap]; exact Nat.min_le_right _ _⟩

/-- Canonical zero-bit gap extractor `z2GapsOf C x` for odd `x > 1`. -/
def z2GapsOf (C x : ℕ) : List ℕ :=
  let L := w13TopBit x
  let U := 2 ^ (L + 1) - 1 - x
  if U = 0 then [min (L + 1) C]
  else
    let g₀ := twoVal U
    let V := stripTwos U
    let gtop := L - w13TopBit U
    min g₀ C :: b2GapsOf C V ++ [min gtop C]

theorem z2GapsOf_sound {C x : ℕ} (hC : 2 ≤ C) (hodd : x % 2 = 1) (hgt : 1 < x) :
    Z2Realizes C (z2GapsOf C x) x ∧ (∀ g ∈ z2GapsOf C x, 1 ≤ g ∧ g ≤ C) := by
  set L := w13TopBit x
  have hL : 1 ≤ L := by
    obtain ⟨_, hhi⟩ := w13TopBit_bounds (show 0 < x by omega)
    rw [show w13TopBit x = L from rfl] at hhi
    by_contra h0; have : L = 0 := by omega
    rw [this] at hhi; omega
  obtain ⟨hx_lo, hx_hi⟩ := w13TopBit_bounds (show 0 < x by omega)
  rw [show w13TopBit x = L from rfl] at hx_lo hx_hi
  set U := 2 ^ (L + 1) - 1 - x
  have hU_lt : U < 2 ^ L := by dsimp only [U]; rw [pow_succ'] at hx_hi ⊢; omega
  have hU_even : U % 2 = 0 := by dsimp only [U]; rw [pow_succ']; omega
  by_cases hU0 : U = 0
  · have hxeq : x = 2 ^ (L + 1) - 1 := by dsimp only [U] at hU0; omega
    have hval : z2GapsOf C x = [min (L + 1) C] := by unfold z2GapsOf; simp [L, U, hU0]
    rw [hval]
    have hr : Z2Realizes C [min (L + 1) C] x := by
      conv_rhs => rw [hxeq]
      exact Z2Realizes.mersenne (min (L + 1) C) L hL rfl
    exact ⟨hr, (z2Realizes_props hC hr).2.2.2⟩
  · have hU_pos : 0 < U := by omega
    have hg0_pos : 1 ≤ twoVal U := by rw [twoVal_even hU0 hU_even]; omega
    have hV_pos : 0 < stripTwos U := stripTwos_pos hU_pos
    have hV_odd : stripTwos U % 2 = 1 := stripTwos_mod_two hU_pos
    have hmul : 2 ^ twoVal U * stripTwos U = U := twoVal_mul_stripTwos U
    have htopU : w13TopBit U = twoVal U + w13TopBit (stripTwos U) := by
      conv_lhs => rw [← hmul]
      exact w13TopBit_mul_two_pow hV_pos
    have htopU_lt : w13TopBit U < L := by
      obtain ⟨hU_lo, _⟩ := w13TopBit_bounds hU_pos
      by_contra hge
      have : 2 ^ L ≤ 2 ^ w13TopBit U := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hgt_pos : 1 ≤ L - w13TopBit U := by omega
    have hL_eq : twoVal U + w13TopBit (stripTwos U) + (L - w13TopBit U) = L := by omega
    have hxeq : x = 2 ^ (twoVal U + w13TopBit (stripTwos U) + (L - w13TopBit U) + 1) - 1 -
        2 ^ twoVal U * stripTwos U := by rw [hL_eq, hmul]; omega
    have hval : z2GapsOf C x = min (twoVal U) C :: b2GapsOf C (stripTwos U) ++ [min (L - w13TopBit U) C] := by
      unfold z2GapsOf; simp [L, U, hU0]
    rw [hval]
    have hVr := (b2GapsOf_sound (C := C) (by omega) hV_pos hV_odd).1
    have hr : Z2Realizes C (min (twoVal U) C :: b2GapsOf C (stripTwos U) ++ [min (L - w13TopBit U) C]) x := by
      conv_rhs => rw [hxeq]
      exact Z2Realizes.withZeros (C := C) _ _ _ (twoVal U) (L - w13TopBit U) (stripTwos U) hg0_pos rfl hgt_pos rfl hVr
    exact ⟨hr, (z2Realizes_props hC hr).2.2.2⟩

/-- Exact Syracuse step on a Mersenne integer `x = 2 ^ (L + 1) - 1` (`L ≥ 1`). -/
private theorem z2_step_mersenne {C L : ℕ} (hC : 1 ≤ C) (hL : 1 ≤ L) :
    syracuseStep (2 ^ (L + 1) - 1) = 2 ^ (L + 2) - 1 - 2 ^ L * 1 ∧
    Z2Realizes C [min L C, 1] (syracuseStep (2 ^ (L + 1) - 1)) := by
  have h2L : 2 ≤ 2 ^ L := by have := Nat.pow_le_pow_right (by decide : 0 < 2) hL; simpa using this
  have h3x1 : 3 * (2 ^ (L + 1) - 1) + 1 = 2 ^ 1 * (3 * 2 ^ L - 1) := by
    rw [pow_succ']; omega
  have hrhs_odd : (3 * 2 ^ L - 1) % 2 = 1 := by
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hL
    have h2e : 1 ≤ 2 ^ e := Nat.one_le_two_pow
    rw [he, pow_add, pow_one]; omega
  have hfac := syracuseVal_mul_syracuseStep (2 ^ (L + 1) - 1)
  have hsx_odd := syracuseStep_mod_two (2 ^ (L + 1) - 1)
  have hv_eq : syracuseVal (2 ^ (L + 1) - 1) = 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hv0 : syracuseVal (2 ^ (L + 1) - 1) = 0 := by omega
      rw [hv0, pow_zero, one_mul, h3x1] at hfac; omega
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show 2 ≤ syracuseVal (2 ^ (L + 1) - 1) by omega)
      rw [hd, pow_add, show (2 : ℕ) ^ 2 = 2 * 2 by rfl, mul_assoc, mul_assoc, h3x1] at hfac
      have hc := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hfac; omega
  have hsx : syracuseStep (2 ^ (L + 1) - 1) = 3 * 2 ^ L - 1 := by
    rw [hv_eq, h3x1] at hfac; exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hfac
  have heq : 3 * 2 ^ L - 1 = 2 ^ (L + 2) - 1 - 2 ^ L * 1 := by
    rw [show L + 2 = L + 1 + 1 by omega, pow_succ', pow_succ']; omega
  rw [hsx, heq]
  refine ⟨rfl, ?_⟩
  have h1 : L + w13TopBit 1 + 1 + 1 = L + 2 := by simp [w13TopBit_le_one le_rfl]
  have hr := Z2Realizes.withZeros (C := C) (min L C) (min 1 C) [] L 1 1 hL rfl le_rfl rfl B2Realizes.single
  simpa [h1, Nat.min_eq_left hC] using hr

/-- Exact Syracuse step on `withZeros` when `g₀_r ≥ 2` (`v = 1` unconditionally!). -/
private theorem z2_step_g0_ge_two {g₀_r gtop_r V : ℕ}
    (hg0 : 2 ≤ g₀_r) (hgt : 1 ≤ gtop_r) (hV_pos : 0 < V) :
    let L := g₀_r + w13TopBit V + gtop_r
    let x := 2 ^ (L + 1) - 1 - 2 ^ g₀_r * V
    syracuseStep x = 3 * 2 ^ L - 1 - 2 ^ (g₀_r - 1) * (3 * V) ∧
    (3 * V < 2 ^ (w13TopBit V + gtop_r + 1) →
      syracuseStep x = 2 ^ (L + 2) - 1 - 2 ^ (g₀_r - 1) * (3 * V + 2 ^ (w13TopBit V + gtop_r + 1)) ∧
      w13ZeroBits (syracuseStep x) = w13Popcount (3 * V) + 1) ∧
    (gtop_r = 1 → 2 ^ (w13TopBit V + 2) ≤ 3 * V →
      0 < 3 * V - 2 ^ (w13TopBit V + 2) ∧ (3 * V - 2 ^ (w13TopBit V + 2)) % 2 = V % 2 ∧
      3 * V - 2 ^ (w13TopBit V + 2) < 2 ^ (w13TopBit V + 2) ∧
      syracuseStep x = 2 ^ (L + 1) - 1 - 2 ^ (g₀_r - 1) * (3 * V - 2 ^ (w13TopBit V + 2)) ∧
      w13ZeroBits (syracuseStep x) = w13Popcount (3 * V - 2 ^ (w13TopBit V + 2))) := by
  dsimp only
  set L := g₀_r + w13TopBit V + gtop_r
  obtain ⟨hV_lo, hV_hi⟩ := w13TopBit_bounds hV_pos
  have hU_lt : 2 ^ g₀_r * V < 2 ^ L := by
    calc 2 ^ g₀_r * V < 2 ^ g₀_r * 2 ^ (w13TopBit V + 1) :=
          Nat.mul_lt_mul_of_pos_left hV_hi (Nat.two_pow_pos _)
      _ = 2 ^ (g₀_r + w13TopBit V + 1) := by rw [← pow_add, ← Nat.add_assoc]
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
  have h2g0 : 2 ^ g₀_r = 2 * 2 ^ (g₀_r - 1) := by
    conv_lhs => rw [show g₀_r = (g₀_r - 1) + 1 by omega]; rw [pow_succ']
  have h3V_lt_2L : 2 ^ (g₀_r - 1) * (3 * V) < 3 * 2 ^ L := by
    have : 2 ^ (g₀_r - 1) * (3 * V) = 3 * (2 ^ (g₀_r - 1) * V) := by ring
    have : 2 ^ (g₀_r - 1) * V < 2 ^ L := by rw [h2g0, mul_assoc] at hU_lt; omega
    omega
  have h3x1 : 3 * (2 ^ (L + 1) - 1 - 2 ^ g₀_r * V) + 1 =
      2 ^ 1 * (3 * 2 ^ L - 1 - 2 ^ (g₀_r - 1) * (3 * V)) := by
    have : 2 ^ g₀_r * V = 2 * (2 ^ (g₀_r - 1) * V) := by rw [h2g0, mul_assoc]
    have : 2 ^ (g₀_r - 1) * (3 * V) = 3 * (2 ^ (g₀_r - 1) * V) := by ring
    rw [pow_succ']; omega
  have hrhs_odd : (3 * 2 ^ L - 1 - 2 ^ (g₀_r - 1) * (3 * V)) % 2 = 1 := by
    obtain ⟨e1, he1⟩ := Nat.exists_eq_add_of_le (show 1 ≤ L by omega)
    obtain ⟨e2, he2⟩ := Nat.exists_eq_add_of_le (show 1 ≤ g₀_r - 1 by omega)
    have h2L_ev : 2 ^ L % 2 = 0 := by rw [he1, pow_add, pow_one]; omega
    have h2g_ev : (2 ^ (g₀_r - 1) * (3 * V)) % 2 = 0 := by rw [he2, pow_add, pow_one, mul_assoc]; omega
    omega
  have hfac := syracuseVal_mul_syracuseStep (2 ^ (L + 1) - 1 - 2 ^ g₀_r * V)
  have hsx_odd := syracuseStep_mod_two (2 ^ (L + 1) - 1 - 2 ^ g₀_r * V)
  have hv_eq : syracuseVal (2 ^ (L + 1) - 1 - 2 ^ g₀_r * V) = 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt'
    · have hv0 : syracuseVal (2 ^ (L + 1) - 1 - 2 ^ g₀_r * V) = 0 := by omega
      rw [hv0, pow_zero, one_mul, h3x1] at hfac; omega
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show 2 ≤ syracuseVal (2 ^ (L + 1) - 1 - 2 ^ g₀_r * V) by omega)
      rw [hd, pow_add, show (2 : ℕ) ^ 2 = 2 * 2 by rfl, mul_assoc, mul_assoc, h3x1] at hfac
      have hc := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hfac; omega
  have hsx : syracuseStep (2 ^ (L + 1) - 1 - 2 ^ g₀_r * V) =
      3 * 2 ^ L - 1 - 2 ^ (g₀_r - 1) * (3 * V) := by
    rw [hv_eq, h3x1] at hfac; exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hfac
  have h2L_fac : 2 ^ L = 2 ^ (g₀_r - 1) * 2 ^ (w13TopBit V + gtop_r + 1) := by
    rw [← pow_add]; congr 1; omega
  refine ⟨hsx, ?_, ?_⟩
  · intro hlt
    have hprod_lt : 2 ^ (g₀_r - 1) * (3 * V) < 2 ^ L := by
      rw [h2L_fac]; exact Nat.mul_lt_mul_of_pos_left hlt (Nat.two_pow_pos _)
    have heq : 3 * 2 ^ L - 1 - 2 ^ (g₀_r - 1) * (3 * V) =
        2 ^ (L + 2) - 1 - 2 ^ (g₀_r - 1) * (3 * V + 2 ^ (w13TopBit V + gtop_r + 1)) := by
      rw [show L + 2 = L + 1 + 1 by omega, pow_succ', pow_succ', mul_add, ← h2L_fac]; omega
    have hlo : 2 ^ (L + 1) ≤ 3 * 2 ^ L - 1 - 2 ^ (g₀_r - 1) * (3 * V) := by rw [pow_succ']; omega
    have hhi : 3 * 2 ^ L - 1 - 2 ^ (g₀_r - 1) * (3 * V) < 2 ^ (L + 2) := by
      rw [show L + 2 = L + 1 + 1 by omega, pow_succ', pow_succ']; omega
    have htop := w13TopBit_eq_of_bounds hlo hhi
    rw [hsx]
    refine ⟨heq, ?_⟩
    rw [w13ZeroBits_eq_popcount_complement (by omega), htop]
    have hcomp : 2 ^ (L + 1 + 1) - 1 - (3 * 2 ^ L - 1 - 2 ^ (g₀_r - 1) * (3 * V)) =
        2 ^ (g₀_r - 1) * (3 * V + 2 ^ (w13TopBit V + gtop_r + 1) * 1) := by
      rw [mul_one, mul_add, ← h2L_fac, pow_succ', pow_succ']; omega
    rw [hcomp, w13Popcount_mul_two_pow, w13Popcount_add_mul_two_pow _ _ _ hlt, w13Popcount_one]
  · intro hgt1 hge
    have h3V_lt : 3 * V < 2 ^ (w13TopBit V + 3) := by
      have : 2 ^ (w13TopBit V + 3) = 4 * 2 ^ (w13TopBit V + 1) := by
        rw [show w13TopBit V + 3 = (w13TopBit V + 1) + 2 by omega, pow_add]; ring
      omega
    have hrem_lt : 3 * V - 2 ^ (w13TopBit V + 2) < 2 ^ (w13TopBit V + 2) := by
      have : 2 ^ (w13TopBit V + 3) = 2 * 2 ^ (w13TopBit V + 2) := by
        rw [show w13TopBit V + 3 = (w13TopBit V + 2) + 1 by omega, pow_succ']
      omega
    have hrem_pos : 0 < 3 * V - 2 ^ (w13TopBit V + 2) := by
      by_contra h0; have heq : 3 * V = 2 ^ (w13TopBit V + 2) := by omega
      have h2m3 : ∀ t, 2 ^ t % 3 ≠ 0 := by
        intro t; induction t with | zero => decide | succ t ih => rw [pow_succ, Nat.mul_mod]; omega
      have hmod := congrArg (· % 3) heq
      have h30 : (3 * V) % 3 = 0 := by omega
      exact h2m3 (w13TopBit V + 2) (by omega)
    have hrem_par : (3 * V - 2 ^ (w13TopBit V + 2)) % 2 = V % 2 := by
      have : 2 ^ (w13TopBit V + 2) = 2 * 2 ^ (w13TopBit V + 1) := by rw [pow_succ']
      omega
    have h2L_eq : 2 ^ L = 2 ^ (g₀_r - 1) * 2 ^ (w13TopBit V + 2) := by
      rw [← pow_add]; congr 1; omega
    have hprod_lt : 2 ^ (g₀_r - 1) * (3 * V - 2 ^ (w13TopBit V + 2)) < 2 ^ L := by
      rw [h2L_eq]; exact Nat.mul_lt_mul_of_pos_left hrem_lt (Nat.two_pow_pos _)
    have hprod_ge : 2 ^ L ≤ 2 ^ (g₀_r - 1) * (3 * V) := by
      rw [h2L_eq]; exact Nat.mul_le_mul_left _ hge
    have heq : 3 * 2 ^ L - 1 - 2 ^ (g₀_r - 1) * (3 * V) =
        2 ^ (L + 1) - 1 - 2 ^ (g₀_r - 1) * (3 * V - 2 ^ (w13TopBit V + 2)) := by
      rw [pow_succ', Nat.mul_sub, ← h2L_eq]; omega
    have hlo : 2 ^ L ≤ 3 * 2 ^ L - 1 - 2 ^ (g₀_r - 1) * (3 * V) := by
      rw [heq, pow_succ']; omega
    have hhi : 3 * 2 ^ L - 1 - 2 ^ (g₀_r - 1) * (3 * V) < 2 ^ (L + 1) := by
      rw [heq]; omega
    have htop := w13TopBit_eq_of_bounds hlo hhi
    rw [hsx]
    refine ⟨hrem_pos, hrem_par, hrem_lt, heq, ?_⟩
    rw [w13ZeroBits_eq_popcount_complement (by omega), htop]
    have hcomp : 2 ^ (L + 1) - 1 - (3 * 2 ^ L - 1 - 2 ^ (g₀_r - 1) * (3 * V)) =
        2 ^ (g₀_r - 1) * (3 * V - 2 ^ (w13TopBit V + 2)) := by rw [heq]; omega
    rw [hcomp, w13Popcount_mul_two_pow]

/-- Exact Syracuse step on `withZeros` when `g₀_r = 1` (`x ≡ 1 mod 4`, `1 < syracuseStep x`). -/
private theorem z2_step_g0_one {gtop_r V : ℕ}
    (hgt : 1 ≤ gtop_r) (hV_pos : 0 < V) (hV_odd : V % 2 = 1)
    (hsx_gt1 : 1 < syracuseStep (2 ^ (1 + w13TopBit V + gtop_r + 1) - 1 - 2 * V)) :
    let L := 1 + w13TopBit V + gtop_r
    let x := 2 ^ (L + 1) - 1 - 2 * V
    let w := syracuseVal V
    let sV := syracuseStep V
    w < L ∧ syracuseStep x = 3 * 2 ^ (L - w) - sV ∧
    (3 * V + 1 ≤ 2 ^ (w13TopBit V + gtop_r + 1) →
      sV ≤ 2 ^ (L - w) ∧
      syracuseStep x = 2 ^ (L - w + 2) - 1 - (sV - 1 + 2 ^ (L - w)) ∧
      w13ZeroBits (syracuseStep x) = w13Popcount (sV - 1) + 1) ∧
    (gtop_r = 1 → 2 ^ (w13TopBit V + 2) < 3 * V + 1 →
      2 ^ (L - w) < sV ∧ sV < 2 ^ (L - w + 1) ∧
      syracuseStep x = 2 ^ (L - w + 1) - 1 - (sV - 1 - 2 ^ (L - w)) ∧
      w13ZeroBits (syracuseStep x) = w13Popcount (sV - 1 - 2 ^ (L - w))) := by
  dsimp only
  set L := 1 + w13TopBit V + gtop_r
  set x := 2 ^ (L + 1) - 1 - 2 * V
  set w := syracuseVal V
  set sV := syracuseStep V
  obtain ⟨hV_lo, hV_hi⟩ := w13TopBit_bounds hV_pos
  have hw_mul : 2 ^ w * sV = 3 * V + 1 := syracuseVal_mul_syracuseStep V
  have hsV_pos : 0 < sV := syracuseStep_pos V
  have hsV_odd : sV % 2 = 1 := syracuseStep_mod_two V
  have hw_pos : 1 ≤ w := syracuseVal_pos hV_odd
  have h2V_lt : 2 * V < 2 ^ L := by
    have : 2 * V < 2 ^ (w13TopBit V + 2) := by
      rw [show w13TopBit V + 2 = (w13TopBit V + 1) + 1 by omega, pow_succ']; omega
    exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega))
  have h3V1_lt : 3 * V + 1 < 3 * 2 ^ (L - 1) := by
    have : 2 * V < 2 * 2 ^ (L - 1) := by
      have : 2 ^ L = 2 * 2 ^ (L - 1) := by
        conv_lhs => rw [show L = (L - 1) + 1 by omega]; rw [pow_succ']
      omega
    omega
  have h3x1 : 3 * x + 1 = 2 * (3 * 2 ^ L - (3 * V + 1)) := by
    have h2L : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ']
    have : 3 * V + 1 < 3 * 2 ^ L := by
      have : 2 ^ (L - 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by omega); omega
    show 3 * (2 ^ (L + 1) - 1 - 2 * V) + 1 = _; rw [h2L]; omega
  have hw_lt : w < L := by
    by_contra hge
    have h2L_le : 2 ^ L ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
    have h3V1_ge : 2 ^ L ≤ 3 * V + 1 := by
      have : 2 ^ w * 1 ≤ 2 ^ w * sV := Nat.mul_le_mul_left _ hsV_pos; omega
    have h2L_eq : 2 ^ L = 2 * 2 ^ (L - 1) := by
      conv_lhs => rw [show L = (L - 1) + 1 by omega]; rw [pow_succ']
    have h_sV1 : sV = 1 ∧ w = L := by
      have h1 : 2 ^ w * sV < 3 * 2 ^ (L - 1) := by omega
      have h2 : 2 ^ L * sV ≤ 2 ^ w * sV := Nat.mul_le_mul_right sV h2L_le
      have : sV = 1 := by
        have hlt3 : 2 ^ (L - 1) * (2 * sV) < 2 ^ (L - 1) * 3 := by nlinarith
        have := Nat.lt_of_mul_lt_mul_left hlt3; omega
      have : w = L := by
        by_contra hne
        have : 2 * 2 ^ L ≤ 2 ^ w := by
          have := Nat.pow_le_pow_right (by decide : 0 < 2) (show L + 1 ≤ w by omega)
          rw [pow_succ'] at this; exact this
        rw [‹sV = 1›, mul_one] at h1; omega
      exact ⟨‹sV = 1›, ‹w = L›⟩
    have h3V1_eq : 3 * V + 1 = 2 ^ L := by rw [← hw_mul, h_sV1.1, h_sV1.2, mul_one]
    have h3x1_pow : 3 * x + 1 = 2 ^ (L + 2) * 1 := by
      rw [h3x1, h3V1_eq, show L + 2 = L + 1 + 1 by omega, pow_succ', pow_succ']; omega
    have hfac := syracuseVal_mul_syracuseStep x
    have hsx_odd := syracuseStep_mod_two x
    have h2v : syracuseVal x = L + 2 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt'
      · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show syracuseVal x + 1 ≤ L + 2 by omega)
        rw [h3x1_pow, hd, pow_add, pow_succ, mul_assoc, mul_assoc] at hfac
        have hc := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (syracuseVal x)) hfac; omega
      · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show L + 3 ≤ syracuseVal x by omega)
        rw [h3x1_pow, hd, pow_add, pow_succ, mul_assoc, mul_assoc] at hfac
        have hc := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (L + 2)) hfac; omega
    rw [h2v, h3x1_pow] at hfac
    have hsx1 : syracuseStep x = 1 := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (L + 2)) hfac
    omega
  have h2L_split : 2 ^ L = 2 ^ w * 2 ^ (L - w) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hw_lt)]
  have hsV_lt3 : sV < 3 * 2 ^ (L - w) := by
    have : 2 ^ w * sV < 2 ^ w * (3 * 2 ^ (L - w)) := by
      rw [hw_mul, show 2 ^ w * (3 * 2 ^ (L - w)) = 3 * (2 ^ w * 2 ^ (L - w)) by ring, ← h2L_split]
      have : 2 ^ (L - 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by omega); omega
    exact Nat.lt_of_mul_lt_mul_left this
  have h3x1_fac : 3 * x + 1 = 2 ^ (w + 1) * (3 * 2 ^ (L - w) - sV) := by
    rw [h3x1, pow_succ', h2L_split, ← hw_mul]
    rw [show 3 * (2 ^ w * 2 ^ (L - w)) - 2 ^ w * sV = 2 ^ w * (3 * 2 ^ (L - w) - sV) by
      rw [Nat.mul_sub, show 3 * (2 ^ w * 2 ^ (L - w)) = 2 ^ w * (3 * 2 ^ (L - w)) by ring]]
    ring
  have hrhs_odd : (3 * 2 ^ (L - w) - sV) % 2 = 1 := by
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ L - w by omega)
    have : 2 ^ (L - w) % 2 = 0 := by rw [he, pow_add, pow_one]; omega
    omega
  have hfac := syracuseVal_mul_syracuseStep x
  have hsx_odd := syracuseStep_mod_two x
  have hvx_eq : syracuseVal x = w + 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt'
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show syracuseVal x + 1 ≤ w + 1 by omega)
      rw [h3x1_fac, hd, pow_add, pow_succ, mul_assoc, mul_assoc] at hfac
      have hc := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (syracuseVal x)) hfac; omega
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show w + 2 ≤ syracuseVal x by omega)
      rw [h3x1_fac, hd, pow_add, pow_succ, mul_assoc, mul_assoc] at hfac
      have hc := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (w + 1)) hfac; omega
  have hsx : syracuseStep x = 3 * 2 ^ (L - w) - sV := by
    rw [hvx_eq, h3x1_fac] at hfac; exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (w + 1)) hfac
  refine ⟨hw_lt, hsx, ?_, ?_⟩
  · intro hle
    have hsV_le : sV ≤ 2 ^ (L - w) := by
      have : 2 ^ w * sV ≤ 2 ^ w * 2 ^ (L - w) := by
        rw [hw_mul, ← h2L_split]; convert hle using 2; omega
      exact Nat.le_of_mul_le_mul_left this (Nat.two_pow_pos w)
    have heq : 3 * 2 ^ (L - w) - sV = 2 ^ (L - w + 2) - 1 - (sV - 1 + 2 ^ (L - w)) := by
      rw [show L - w + 2 = (L - w) + 1 + 1 by omega, pow_succ', pow_succ']; omega
    have hlo : 2 ^ (L - w + 1) ≤ 3 * 2 ^ (L - w) - sV := by rw [pow_succ']; omega
    have hhi : 3 * 2 ^ (L - w) - sV < 2 ^ (L - w + 2) := by
      rw [show L - w + 2 = (L - w) + 1 + 1 by omega, pow_succ', pow_succ']; omega
    have htop := w13TopBit_eq_of_bounds hlo hhi
    rw [hsx]
    refine ⟨hsV_le, heq, ?_⟩
    rw [w13ZeroBits_eq_popcount_complement (by omega), htop]
    have hcomp : 2 ^ (L - w + 1 + 1) - 1 - (3 * 2 ^ (L - w) - sV) = (sV - 1) + 2 ^ (L - w) * 1 := by
      rw [mul_one, pow_succ', pow_succ']; omega
    rw [hcomp, w13Popcount_add_mul_two_pow _ _ _ (by omega), w13Popcount_one]
  · intro hgt1 hgt_3V
    have hsV_gt : 2 ^ (L - w) < sV := by
      have : 2 ^ w * 2 ^ (L - w) < 2 ^ w * sV := by
        rw [hw_mul, ← h2L_split]; convert hgt_3V using 2; omega
      exact Nat.lt_of_mul_lt_mul_left this
    have hsV_lt : sV < 2 ^ (L - w + 1) := by
      have h3V1_hi : 3 * V + 1 < 2 ^ (w13TopBit V + 3) := by
        have : 2 ^ (w13TopBit V + 3) = 4 * 2 ^ (w13TopBit V + 1) := by
          rw [show w13TopBit V + 3 = (w13TopBit V + 1) + 2 by omega, pow_add]; ring
        omega
      have : 2 ^ w * sV < 2 ^ w * 2 ^ (L - w + 1) := by
        rw [hw_mul, pow_succ', show 2 ^ w * (2 * 2 ^ (L - w)) = 2 * (2 ^ w * 2 ^ (L - w)) by ring,
            ← h2L_split, ← pow_succ']
        convert h3V1_hi using 2; omega
      exact Nat.lt_of_mul_lt_mul_left this
    have heq : 3 * 2 ^ (L - w) - sV = 2 ^ (L - w + 1) - 1 - (sV - 1 - 2 ^ (L - w)) := by
      rw [pow_succ']; omega
    have hlo : 2 ^ (L - w) ≤ 3 * 2 ^ (L - w) - sV := by rw [heq, pow_succ']; omega
    have hhi : 3 * 2 ^ (L - w) - sV < 2 ^ (L - w + 1) := by rw [heq]; omega
    have htop := w13TopBit_eq_of_bounds hlo hhi
    rw [hsx]
    refine ⟨hsV_gt, hsV_lt, heq, ?_⟩
    rw [w13ZeroBits_eq_popcount_complement (by omega), htop]
    have hcomp : 2 ^ (L - w + 1) - 1 - (3 * 2 ^ (L - w) - sV) = sV - 1 - 2 ^ (L - w) := by
      rw [heq]; omega
    rw [hcomp]

-- === Zero-Duplication Binary Zero-Bit `z₂` Checkers & Unified Soundness (`z₂ ≤ 4` & `z₂ ≤ 5`) ===

private structure Z2RawChunk where
  ps : List ℕ
  w : ℕ
  val : ℕ
  top : ℕ

private structure Z2UpInfo where
  ps : List ℕ
  w : ℕ
  pop : ℕ
  out : List ℕ
  aux : ℕ  -- del3 for regular upper chunks; ngtop for top-flip upper chunks!

private def z2UpEq (a b : Z2UpInfo) : Bool :=
  a.ps == b.ps && a.w == b.w && a.pop == b.pop && a.out == b.out && a.aux == b.aux

private theorem z2UpEq_sound {a b : Z2UpInfo} (h : z2UpEq a b = true) : a = b := by
  cases a; cases b
  simp only [z2UpEq, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  rfl

private inductive Z2UpBst
  | E : Z2UpBst
  | L : ℕ → Z2UpInfo → Z2UpBst
  | N : ℕ → Z2UpInfo → Z2UpBst → Z2UpBst → Z2UpBst

private def Z2UpBst.all (p : Z2UpInfo → Bool) : Z2UpBst → Bool
  | .E => true
  | .L _ u => p u
  | .N _ u l r => p u && l.all p && r.all p

private def Z2UpBst.has (k : ℕ) (u : Z2UpInfo) : Z2UpBst → Bool
  | .E => false
  | .L k0 v => if k == k0 then z2UpEq u v else false
  | .N k0 v l r =>
    if k == k0 then z2UpEq u v
    else if k < k0 then l.has k u
    else r.has k u

private theorem Z2UpBst.all_of_has {t : Z2UpBst} {p : Z2UpInfo → Bool} {k : ℕ} {u : Z2UpInfo}
    (hall : t.all p = true) (hhas : t.has k u = true) : p u = true := by
  induction t with
  | E => simp [Z2UpBst.has] at hhas
  | L k0 v =>
    simp only [Z2UpBst.has] at hhas; split_ifs at hhas
    rw [z2UpEq_sound hhas]; exact hall
  | N k0 v l r ihl ihr =>
    simp only [Z2UpBst.all, Bool.and_eq_true] at hall
    simp only [Z2UpBst.has] at hhas; split_ifs at hhas
    · rw [z2UpEq_sound hhas]; exact hall.1.1
    · exact ihl hall.1.2 hhas
    · exact ihr hall.2 hhas

private theorem b2Chunk_snoc (g : ℕ) (ps : List ℕ) :
    b2ChunkVal (ps ++ [g]) = b2ChunkVal ps + 2 ^ (ps.sum + g) ∧
    (ps ++ [g]).sum = ps.sum + g := by
  induction ps with
  | nil => simp [b2ChunkVal]
  | cons g₀ tl ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [List.cons_append, b2ChunkVal, List.sum_cons, h1, h2]
    refine ⟨?_, by omega⟩
    rw [show g₀ + tl.sum + g = g₀ + (tl.sum + g) by omega, pow_add]; ring

/-- Zero-duplication top-down enumerator over Base-`2` `V`-chunks with gaps in `1..C-1` and extra length `≤ rem`. -/
private def z2AllFrom (C : ℕ) (f : Z2RawChunk → Bool) :
    ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, ps, w, val, top, _ => f ⟨ps, w, val, top⟩
  | rem + 1, ps, w, val, top, p2 =>
    f ⟨ps, w, val, top⟩ &&
    checkRange 1 (C - 1) fun g =>
      let p2' := p2 * 2 ^ g
      z2AllFrom C f rem (ps ++ [g]) (w + 1) (val + p2') (top + g) p2'

private theorem z2AllFrom_sound {C : ℕ} {f : Z2RawChunk → Bool} :
    ∀ (suf : List ℕ) (rem : ℕ) (ps : List ℕ),
      (∀ g ∈ suf, 1 ≤ g ∧ g < C) → suf.length ≤ rem →
      z2AllFrom C f rem ps (ps.length + 1) (b2ChunkVal ps) ps.sum (2 ^ ps.sum) = true →
      f ⟨ps ++ suf, (ps ++ suf).length + 1, b2ChunkVal (ps ++ suf), (ps ++ suf).sum⟩ = true := by
  intro suf
  induction suf with
  | nil =>
    intro rem ps _ _ h
    simp only [List.append_nil]
    cases rem with
    | zero => exact h
    | succ r => simp only [z2AllFrom, Bool.and_eq_true] at h; exact h.1
  | cons g rest ih =>
    intro rem ps hsuf hle h
    cases rem with
    | zero => simp at hle
    | succ r =>
      have hg := hsuf g (List.mem_cons_self ..)
      have hrest_v := fun u hu => hsuf u (List.mem_cons_of_mem _ hu)
      have hcat : ps ++ g :: rest = (ps ++ [g]) ++ rest := by simp [List.append_assoc]
      obtain ⟨hv_snoc, hs_snoc⟩ := b2Chunk_snoc g ps
      simp only [z2AllFrom, Bool.and_eq_true] at h
      have hstep := checkRange_sound h.2 hg.1 (by omega)
      rw [hcat]
      have hgoal := ih r (ps ++ [g]) hrest_v (by simpa using hle)
      rw [List.length_append, List.length_singleton, hv_snoc, hs_snoc, pow_add] at hgoal
      exact hgoal hstep

private theorem z2AllChunks_sound {C rem : ℕ} {f : Z2RawChunk → Bool} {c : List ℕ}
    (hc : ∀ g ∈ c, 1 ≤ g ∧ g < C) (hle : c.length ≤ rem)
    (h : z2AllFrom C f rem [] 1 1 0 1 = true) :
    f ⟨c, c.length + 1, b2ChunkVal c, c.sum⟩ = true := by
  simpa [b2ChunkVal] using z2AllFrom_sound c rem [] hc hle h

private def z2CheckUpRegIn (Z_max C : ℕ) (upReg : Z2UpBst) (raw : Z2RawChunk) : Bool :=
  let y := 3 * raw.val
  let p3 := w13Popcount y
  if p3 ≤ Z_max - 1 then
    upReg.has (keyZ2 C raw.ps) ⟨raw.ps, raw.w, p3, b2GapsOf C y, w13TopBit y - raw.top⟩
  else true

private def z2CheckUpFlipIn (Z_max C : ℕ) (upFlip : Z2UpBst) (raw : Z2RawChunk) : Bool :=
  let y := 3 * raw.val
  let thr := 2 ^ (raw.top + 2)
  if thr ≤ y then
    let rem := y - thr
    let pr := w13Popcount rem
    if pr ≤ Z_max then
      let ngtop := min (raw.top + 2 - w13TopBit rem) C
      upFlip.has (keyZ2 C raw.ps) ⟨raw.ps, raw.w, pr, b2GapsOf C rem, ngtop⟩
    else true
  else true

/-- Check Mersenne states `[g]` (`g ∈ 2..C`) for `z₂`. -/
private def checkZ2Mersenne (C : ℕ) (tree : RankBst) : Bool :=
  checkRange 2 (C - 1) (fun g => decide (tree.get (keyZ2 C [g - 1, 1]) < tree.get (keyZ2 C [g]))) &&
  decide (tree.get (keyZ2 C [C - 1, 1]) < tree.get (keyZ2 C [C])) &&
  decide (tree.get (keyZ2 C [C, 1]) < tree.get (keyZ2 C [C]))

/-- Single-pass `z₂` checker for a bottom `V`-chunk `raw` (handles BOTH `g₀ ≥ 2` and `g₀ = 1`, `r = 1..4`). -/
private def checkZ2Bot (Z_max C : ℕ) (tree : RankBst) (upReg upFlip : Z2UpBst)
    (raw : Z2RawChunk) : Bool :=
  -- Part A: g₀ ∈ 2..C (v = 1, 3 * V)!
  let y3 := 3 * raw.val
  let p3 := w13Popcount y3
  let out3 := b2GapsOf C y3
  let del3 := w13TopBit y3 - raw.top
  let thr := 2 ^ (raw.top + 2)
  let okA_r1 :=
    -- r = 1, g₀ ∈ 2..C, gtop ∈ 1..C:
    checkRange 2 C fun g0 =>
      let ng0Lo := if g0 < C then g0 - 1 else C - 1
      let ng0Hi := if g0 < C then g0 - 1 else C
      -- subcase gtop = 1 & top_flip (thr ≤ y3):
      let okFlip :=
        if thr ≤ y3 then
          let rem := y3 - thr
          let pr := w13Popcount rem
          if Z_max < pr then true
          else
            let outRem := b2GapsOf C rem
            let ngtop := min (raw.top + 2 - w13TopBit rem) C
            let rSrc := tree.get (keyZ2 C (g0 :: raw.ps ++ [1]))
            checkRange ng0Lo ng0Hi fun ng0 =>
              decide (tree.get (keyZ2 C (ng0 :: outRem ++ [ngtop])) < rSrc)
        else
          if Z_max < p3 + 1 then true
          else
            let ne := min (2 - del3) C
            let rSrc := tree.get (keyZ2 C (g0 :: raw.ps ++ [1]))
            checkRange ng0Lo ng0Hi fun ng0 =>
              decide (tree.get (keyZ2 C (ng0 :: out3 ++ [ne, 1])) < rSrc)
      let okNoFlip :=
        if Z_max < p3 + 1 then true
        else checkRange 2 C fun gtop =>
          let neLo := if gtop < C then min (gtop + 1 - del3) C else C + 1 - del3
          let neHi := if gtop < C then min (gtop + 1 - del3) C else C
          let rSrc := tree.get (keyZ2 C (g0 :: raw.ps ++ [gtop]))
          checkRange ng0Lo ng0Hi fun ng0 =>
            checkRange neLo neHi fun ne =>
              decide (tree.get (keyZ2 C (ng0 :: out3 ++ [ne, 1])) < rSrc)
      okFlip && okNoFlip
  let okA_r2 :=
    if Z_max ≤ raw.w || Z_max < p3 + 1 then true
    else
      -- r = 2, no-flip (Z_max ≥ p3 + u.pop + 1) AND flip (gtop = 1, Z_max ≥ p3 + u.pop)!
      let okNF :=
        if Z_max < p3 + 3 then true
        else upReg.all fun u =>
          if Z_max < raw.w + u.w || Z_max < p3 + u.pop + 1 then true
          else checkRange 2 C fun g0 =>
            let ng0Lo := if g0 < C then g0 - 1 else C - 1
            let ng0Hi := if g0 < C then g0 - 1 else C
            checkRange 1 C fun gtop =>
              if gtop = 1 ∧ 2 ≤ u.aux then true  -- note: u.aux = del3; if del3=2, 3*A_top ≥ 4*2^t so top_flip!
              else
                let neLo := if gtop < C then min (gtop + 1 - u.aux) C else C + 1 - u.aux
                let neHi := if gtop < C then min (gtop + 1 - u.aux) C else C
                let rSrc := tree.get (keyZ2 C (g0 :: raw.ps ++ C :: u.ps ++ [gtop]))
                checkRange ng0Lo ng0Hi fun ng0 =>
                  checkRange (C - del3) C fun ng1 =>
                    checkRange neLo neHi fun ne =>
                      decide (tree.get (keyZ2 C (ng0 :: out3 ++ ng1 :: u.out ++ [ne, 1])) < rSrc)
      let okF := upFlip.all fun u =>
        if Z_max < raw.w + u.w || Z_max < p3 + u.pop then true
        else checkRange 2 C fun g0 =>
          let ng0Lo := if g0 < C then g0 - 1 else C - 1
          let ng0Hi := if g0 < C then g0 - 1 else C
          let rSrc := tree.get (keyZ2 C (g0 :: raw.ps ++ C :: u.ps ++ [1]))
          checkRange ng0Lo ng0Hi fun ng0 =>
            checkRange (C - del3) C fun ng1 =>
              decide (tree.get (keyZ2 C (ng0 :: out3 ++ ng1 :: u.out ++ [u.aux])) < rSrc)
      okNF && okF
  let okA_r3_flip :=
    -- For g₀ ≥ 2, r = 3 ONLY possible with top_flip (p3 + u1.pop + u2.pop ≤ Z_max, since 2+2+1=5 ≤ 5)!
    if Z_max - 1 ≤ raw.w || Z_max < p3 + 3 then true
    else upReg.all fun u1 =>
      if Z_max ≤ raw.w + u1.w || Z_max < p3 + u1.pop + 1 then true
      else upFlip.all fun u2 =>
        if Z_max < raw.w + u1.w + u2.w || Z_max < p3 + u1.pop + u2.pop then true
        else checkRange 2 C fun g0 =>
          let ng0Lo := if g0 < C then g0 - 1 else C - 1
          let ng0Hi := if g0 < C then g0 - 1 else C
          let rSrc := tree.get (keyZ2 C (g0 :: raw.ps ++ C :: u1.ps ++ C :: u2.ps ++ [1]))
          checkRange ng0Lo ng0Hi fun ng0 =>
            checkRange (C - del3) C fun ng1 =>
              checkRange (C - u1.aux) C fun ng2 =>
                decide (tree.get (keyZ2 C (ng0 :: out3 ++ ng1 :: u1.out ++ ng2 :: u2.out ++ [u2.aux])) < rSrc)
  -- Part B: g₀ = 1!
  let s0 := syracuseStep raw.val
  let del0 := w13TopBit (3 * raw.val + 1) - raw.top
  let a0 := twoVal (s0 - 1)
  let V0 := stripTwos (s0 - 1)
  let p0 := if s0 = 1 then 0 else w13Popcount V0
  let out0 := if s0 = 1 then [] else b2GapsOf C V0
  let okB_r1 :=
    -- gtop ∈ 1..C-1: exact single integer x!
    let okExact := checkRange 1 (C - 1) fun gtop =>
      let L := 1 + raw.top + gtop
      let x := 2 ^ (L + 1) - 1 - 2 * raw.val
      let y := syracuseStep x
      if y ≤ 1 || Z_max < w13ZeroBits y then true
      else decide (tree.get (keyZ2 C (z2GapsOf C y)) < tree.get (keyZ2 C (1 :: raw.ps ++ [gtop])))
    -- gtop = C: isolated (no flip)!
    let okCap :=
      let rSrc := tree.get (keyZ2 C (1 :: raw.ps ++ [C]))
      if s0 = 1 then
        checkRange (C + 1 - del0) C fun ng0 =>
          decide (tree.get (keyZ2 C [ng0, 1]) < rSrc)
      else if Z_max < p0 + 1 then true
      else checkRange (C + 1 - del0) C fun ne =>
        decide (tree.get (keyZ2 C (min a0 C :: out0 ++ [ne, 1])) < rSrc)
    okExact && okCap
  let okB_r2 :=
    if Z_max ≤ raw.w || Z_max < p0 + 1 then true
    else
      let okNF :=
        if Z_max < p0 + 3 then true
        else upReg.all fun u =>
          if Z_max < raw.w + u.w || Z_max < p0 + u.pop + 1 then true
          else checkRange 1 C fun gtop =>
            if gtop = 1 ∧ 2 ≤ u.aux then true
            else
              let neLo := if gtop < C then min (gtop + 1 - u.aux) C else C + 1 - u.aux
              let neHi := if gtop < C then min (gtop + 1 - u.aux) C else C
              let rSrc := tree.get (keyZ2 C (1 :: raw.ps ++ C :: u.ps ++ [gtop]))
              if s0 = 1 then
                checkRange (C - del0) C fun ng0 =>
                  checkRange neLo neHi fun ne =>
                    decide (tree.get (keyZ2 C (ng0 :: u.out ++ [ne, 1])) < rSrc)
              else
                checkRange (C - del0) C fun ng1 =>
                  checkRange neLo neHi fun ne =>
                    decide (tree.get (keyZ2 C (min a0 C :: out0 ++ ng1 :: u.out ++ [ne, 1])) < rSrc)
      let okF := upFlip.all fun u =>
        if Z_max < raw.w + u.w || Z_max < p0 + u.pop then true
        else
          let rSrc := tree.get (keyZ2 C (1 :: raw.ps ++ C :: u.ps ++ [1]))
          if s0 = 1 then
            checkRange (C - del0) C fun ng0 =>
              decide (tree.get (keyZ2 C (ng0 :: u.out ++ [u.aux])) < rSrc)
          else
            checkRange (C - del0) C fun ng1 =>
              decide (tree.get (keyZ2 C (min a0 C :: out0 ++ ng1 :: u.out ++ [u.aux])) < rSrc)
      okNF && okF
  let okB_r3 :=
    if Z_max - 1 ≤ raw.w || Z_max < p0 + 3 then true
    else
      let okNF :=
        if Z_max < p0 + 5 then true
        else upReg.all fun u1 =>
          if Z_max ≤ raw.w + u1.w || Z_max < p0 + u1.pop + 3 then true
          else upReg.all fun u2 =>
            if Z_max < raw.w + u1.w + u2.w || Z_max < p0 + u1.pop + u2.pop + 1 then true
            else checkRange 1 C fun gtop =>
              if gtop = 1 ∧ 2 ≤ u2.aux then true
              else
                let neLo := if gtop < C then min (gtop + 1 - u2.aux) C else C + 1 - u2.aux
                let neHi := if gtop < C then min (gtop + 1 - u2.aux) C else C
                let rSrc := tree.get (keyZ2 C (1 :: raw.ps ++ C :: u1.ps ++ C :: u2.ps ++ [gtop]))
                if s0 = 1 then
                  checkRange (C - del0) C fun ng0 =>
                    checkRange (C - u1.aux) C fun ng2 =>
                      checkRange neLo neHi fun ne =>
                        decide (tree.get (keyZ2 C (ng0 :: u1.out ++ ng2 :: u2.out ++ [ne, 1])) < rSrc)
                else
                  checkRange (C - del0) C fun ng1 =>
                    checkRange (C - u1.aux) C fun ng2 =>
                      checkRange neLo neHi fun ne =>
                        decide (tree.get (keyZ2 C (min a0 C :: out0 ++ ng1 :: u1.out ++ ng2 :: u2.out ++ [ne, 1])) < rSrc)
      let okF := upReg.all fun u1 =>
        if Z_max ≤ raw.w + u1.w || Z_max < p0 + u1.pop + 1 then true
        else upFlip.all fun u2 =>
          if Z_max < raw.w + u1.w + u2.w || Z_max < p0 + u1.pop + u2.pop then true
          else
            let rSrc := tree.get (keyZ2 C (1 :: raw.ps ++ C :: u1.ps ++ C :: u2.ps ++ [1]))
            if s0 = 1 then
              checkRange (C - del0) C fun ng0 =>
                checkRange (C - u1.aux) C fun ng2 =>
                  decide (tree.get (keyZ2 C (ng0 :: u1.out ++ ng2 :: u2.out ++ [u2.aux])) < rSrc)
            else
              checkRange (C - del0) C fun ng1 =>
                checkRange (C - u1.aux) C fun ng2 =>
                  decide (tree.get (keyZ2 C (min a0 C :: out0 ++ ng1 :: u1.out ++ ng2 :: u2.out ++ [u2.aux])) < rSrc)
      okNF && okF
  let okB_r4_flip :=
    -- For g₀ = 1, r = 4 ONLY possible with top_flip and s0 = 1 (0 + 2 + 2 + 1 = 5 ≤ 5)!
    if Z_max < 5 || s0 != 1 || 2 < raw.w then true
    else upReg.all fun u1 =>
      if 5 ≤ raw.w + u1.w || 2 < u1.pop then true
      else upReg.all fun u2 =>
        if 5 ≤ raw.w + u1.w + u2.w || 2 < u2.pop then true
        else upFlip.all fun u3 =>
          if 5 < raw.w + u1.w + u2.w + u3.w || 1 < u3.pop then true
          else
            let rSrc := tree.get (keyZ2 C (1 :: raw.ps ++ C :: u1.ps ++ C :: u2.ps ++ C :: u3.ps ++ [1]))
            checkRange (C - del0) C fun ng0 =>
              checkRange (C - u1.aux) C fun ng2 =>
                checkRange (C - u2.aux) C fun ng3 =>
                  decide (tree.get (keyZ2 C (ng0 :: u1.out ++ ng2 :: u2.out ++ ng3 :: u3.out ++ [u3.aux])) < rSrc)
  okA_r1 && okA_r2 && okA_r3_flip && okB_r1 && okB_r2 && okB_r3 && okB_r4_flip

/-- Top-bit flip criterion for `3 * A` (`topBit (3 * A) - c.sum = 2 ↔ 2 ^ (c.sum + 2) ≤ 3 * A`). -/
private theorem b2_mul3_delta_eq_two_iff {c : List ℕ} (hc : ∀ g ∈ c, 1 ≤ g) :
    2 ^ (c.sum + 2) ≤ 3 * b2ChunkVal c ↔ w13TopBit (3 * b2ChunkVal c) - c.sum = 2 := by
  set A := b2ChunkVal c
  have hA_pos : 0 < A := b2ChunkVal_pos c
  have htopA : w13TopBit A = c.sum := b2ChunkVal_topBit c hc
  obtain ⟨hA_lo, hA_hi⟩ := w13TopBit_bounds hA_pos
  rw [htopA] at hA_lo hA_hi
  have h3_lo : 2 ^ (c.sum + 1) ≤ 3 * A := by rw [pow_succ']; omega
  have h3_hi : 3 * A < 2 ^ (c.sum + 3) := by
    have : 2 ^ (c.sum + 3) = 4 * 2 ^ (c.sum + 1) := by
      rw [show c.sum + 3 = (c.sum + 1) + 2 by omega, pow_add]; ring
    omega
  obtain ⟨ht_lo, ht_hi⟩ := w13TopBit_bounds (show 0 < 3 * A by omega)
  constructor
  · intro hge
    have ht : w13TopBit (3 * A) = c.sum + 2 := w13TopBit_eq_of_bounds hge h3_hi
    omega
  · intro hd2
    have hge_lo : c.sum + 1 ≤ w13TopBit (3 * A) := by
      by_contra hlt
      have : 2 ^ (w13TopBit (3 * A) + 1) ≤ 2 ^ (c.sum + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have ht : w13TopBit (3 * A) = c.sum + 2 := by omega
    rw [ht] at ht_lo; exact ht_lo

private theorem z2_has_upReg {Z_max C : ℕ} {upReg : Z2UpBst} {c : List ℕ}
    (hup : z2AllFrom C (z2CheckUpRegIn Z_max C upReg) (Z_max - 2) [] 1 1 0 1 = true)
    (hc : ∀ g ∈ c, 1 ≤ g ∧ g < C) (hlen : c.length ≤ Z_max - 2)
    (hp : w13Popcount (3 * b2ChunkVal c) ≤ Z_max - 1) :
    upReg.has (keyZ2 C c) ⟨c, c.length + 1, w13Popcount (3 * b2ChunkVal c),
      b2GapsOf C (3 * b2ChunkVal c), w13TopBit (3 * b2ChunkVal c) - c.sum⟩ = true := by
  have hck := z2AllChunks_sound hc hlen hup
  unfold z2CheckUpRegIn at hck
  simpa [hp] using hck

private theorem z2_has_upFlip {Z_max C : ℕ} {upFlip : Z2UpBst} {c : List ℕ}
    (hup : z2AllFrom C (z2CheckUpFlipIn Z_max C upFlip) (Z_max - 2) [] 1 1 0 1 = true)
    (hc : ∀ g ∈ c, 1 ≤ g ∧ g < C) (hlen : c.length ≤ Z_max - 2)
    (hthr : 2 ^ (c.sum + 2) ≤ 3 * b2ChunkVal c)
    (hpr : w13Popcount (3 * b2ChunkVal c - 2 ^ (c.sum + 2)) ≤ Z_max) :
    upFlip.has (keyZ2 C c) ⟨c, c.length + 1, w13Popcount (3 * b2ChunkVal c - 2 ^ (c.sum + 2)),
      b2GapsOf C (3 * b2ChunkVal c - 2 ^ (c.sum + 2)),
      min (c.sum + 2 - w13TopBit (3 * b2ChunkVal c - 2 ^ (c.sum + 2))) C⟩ = true := by
  have hck := z2AllChunks_sound hc hlen hup
  unfold z2CheckUpFlipIn at hck
  simpa [hthr, hpr] using hck

private theorem z2_rem_top_props {c : List ℕ} (hc : ∀ g ∈ c, 1 ≤ g)
    (hthr : 2 ^ (c.sum + 2) ≤ 3 * b2ChunkVal c) :
    let rem := 3 * b2ChunkVal c - 2 ^ (c.sum + 2)
    0 < rem ∧ rem % 2 = 1 ∧ rem < 2 ^ (c.sum + 2) ∧ 1 ≤ w13Popcount rem ∧
    1 ≤ c.sum + 2 - w13TopBit rem := by
  dsimp only
  set A := b2ChunkVal c
  have hA_odd := b2ChunkVal_odd c hc
  have hA_pos := b2ChunkVal_pos c
  have htopA := b2ChunkVal_topBit c hc
  obtain ⟨_, hA_hi⟩ := w13TopBit_bounds hA_pos
  rw [htopA] at hA_hi
  have h3_hi : 3 * A < 2 ^ (c.sum + 3) := by
    have : 2 ^ (c.sum + 3) = 4 * 2 ^ (c.sum + 1) := by
      rw [show c.sum + 3 = (c.sum + 1) + 2 by omega, pow_add]; ring
    omega
  have hrem_lt : 3 * A - 2 ^ (c.sum + 2) < 2 ^ (c.sum + 2) := by
    have : 2 ^ (c.sum + 3) = 2 * 2 ^ (c.sum + 2) := by
      rw [show c.sum + 3 = (c.sum + 2) + 1 by omega, pow_succ']
    omega
  have hrem_pos : 0 < 3 * A - 2 ^ (c.sum + 2) := by
    by_contra h0; have heq : 3 * A = 2 ^ (c.sum + 2) := by omega
    have h2m3 : ∀ t, 2 ^ t % 3 ≠ 0 := by
      intro t; induction t with | zero => decide | succ t ih => rw [pow_succ, Nat.mul_mod]; omega
    have hmod := congrArg (· % 3) heq
    have h30 : (3 * A) % 3 = 0 := by omega
    exact h2m3 (c.sum + 2) (by omega)
  have hrem_odd : (3 * A - 2 ^ (c.sum + 2)) % 2 = 1 := by
    have : 2 ^ (c.sum + 2) = 2 * 2 ^ (c.sum + 1) := by rw [pow_succ']
    omega
  have htop_lt : w13TopBit (3 * A - 2 ^ (c.sum + 2)) < c.sum + 2 := by
    obtain ⟨hlo, _⟩ := w13TopBit_bounds hrem_pos
    by_contra hge
    have : 2 ^ (c.sum + 2) ≤ 2 ^ w13TopBit (3 * A - 2 ^ (c.sum + 2)) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  exact ⟨hrem_pos, hrem_odd, hrem_lt, w13Popcount_pos hrem_pos, by omega⟩

-- === Helper for building no-flip `Z2Realizes` from `B2Realizes` ===
private theorem z2_build_no_flip {C g₀_r gtop_r t_in V' : ℕ} {r' : List ℕ}
    (hC : 1 ≤ C) (hg0 : 1 ≤ g₀_r) (hgt : 1 ≤ gtop_r) (hV'_pos : 0 < V')
    (hr' : B2Realizes C r' V')
    (hV'_top_lo : t_in + 1 ≤ w13TopBit V') (hV'_top_hi : w13TopBit V' ≤ t_in + 2)
    (hlt : V' < 2 ^ (t_in + gtop_r + 1)) :
    let δ := w13TopBit V' - t_in
    let g_extra := gtop_r + 1 - δ
    1 ≤ g_extra ∧
    (gtop_r < C → min g_extra C = min (gtop_r + 1 - δ) C) ∧
    (C ≤ gtop_r → C + 1 - δ ≤ min g_extra C ∧ min g_extra C ≤ C) ∧
    Z2Realizes C (min g₀_r C :: (r' ++ [min g_extra C]) ++ [1])
      (2 ^ (g₀_r + t_in + gtop_r + 3) - 1 - 2 ^ g₀_r * (V' + 2 ^ (t_in + gtop_r + 1))) := by
  dsimp only
  set δ := w13TopBit V' - t_in
  have hδ : 1 ≤ δ ∧ δ ≤ 2 := by omega
  have htop_lt : w13TopBit V' < t_in + gtop_r + 1 := by
    obtain ⟨hlo, _⟩ := w13TopBit_bounds hV'_pos
    by_contra hge
    have : 2 ^ (t_in + gtop_r + 1) ≤ 2 ^ w13TopBit V' := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  set g_extra := gtop_r + 1 - δ
  have hge_pos : 1 ≤ g_extra := by omega
  have hsum_eq : w13TopBit V' + g_extra = t_in + gtop_r + 1 := by omega
  have hcat := b2Realizes_concat hr' B2Realizes.single hge_pos
  rw [mul_one, hsum_eq] at hcat
  have htop_cat : w13TopBit (V' + 2 ^ (t_in + gtop_r + 1)) = t_in + gtop_r + 1 := by
    have := w13TopBit_add_mul_two_pow (k := t_in + gtop_r + 1) (a := V') (b := 1) hlt (by decide)
    simpa [w13TopBit_le_one le_rfl] using this
  have h1C : min 1 C = 1 := Nat.min_eq_left hC
  refine ⟨hge_pos, fun _ => rfl, fun hgeC => ⟨Nat.le_min.mpr ⟨by omega, by omega⟩, Nat.min_le_right _ _⟩, ?_⟩
  have hz := Z2Realizes.withZeros (C := C) (min g₀_r C) (min 1 C) (r' ++ [min g_extra C])
    g₀_r 1 (V' + 2 ^ (t_in + gtop_r + 1)) hg0 rfl le_rfl rfl hcat
  have hexp : g₀_r + w13TopBit (V' + 2 ^ (t_in + gtop_r + 1)) + 1 + 1 = g₀_r + t_in + gtop_r + 3 := by
    rw [htop_cat]; omega
  rw [hexp, h1C] at hz
  exact hz

private theorem eq_of_min_eq_of_lt {a b C : ℕ} (h : min a C = b) (hlt : b < C) : a = b := by omega
private theorem le_of_min_eq_of_not_lt {a b C : ℕ} (h : min a C = b) (hge : ¬ b < C) : C ≤ a := by omega

/-- Part A (`g₀ ≥ 2, r = 1`) of unified soundness for `checkZ2Bot`. -/
private theorem checkZ2Bot_sound_A_r1 {Z_max C g₀ gtop g₀_r gtop_r V : ℕ} {v_gaps : List ℕ}
    {tree : RankBst} {upReg upFlip : Z2UpBst}
    (hC : 5 ≤ C)
    (hbots : z2AllFrom C (checkZ2Bot Z_max C tree upReg upFlip) (Z_max - 1) [] 1 1 0 1 = true)
    (hg0_pos : 1 ≤ g₀_r) (hg0_cap : min g₀_r C = g₀)
    (hgt_pos : 1 ≤ gtop_r) (hgt_cap : min gtop_r C = gtop)
    (hV : B2Realizes C v_gaps V)
    (hs : ∀ g ∈ g₀ :: v_gaps ++ [gtop], 1 ≤ g ∧ g ≤ C)
    (hlen : (g₀ :: v_gaps ++ [gtop]).length - 1 ≤ Z_max)
    (hz_sx : w13ZeroBits (syracuseStep (2 ^ (g₀_r + w13TopBit V + gtop_r + 1) - 1 - 2 ^ g₀_r * V)) ≤ Z_max)
    (hg0_ge2 : 2 ≤ g₀) (h0 : (b2SplitFirst C v_gaps).2 = none) :
    ∃ s', Z2Realizes C s' (syracuseStep (2 ^ (g₀_r + w13TopBit V + gtop_r + 1) - 1 - 2 ^ g₀_r * V)) ∧
      (∀ g ∈ s', 1 ≤ g ∧ g ≤ C) ∧ s'.length - 1 ≤ Z_max ∧
      tree.get (keyZ2 C s') < tree.get (keyZ2 C (g₀ :: v_gaps ++ [gtop])) := by
    have hC2 : 2 ≤ C := by omega
    have hv_valid : ∀ g ∈ v_gaps, 1 ≤ g ∧ g ≤ C := by
      intro g hg
      have hm : g ∈ g₀ :: v_gaps ++ [gtop] := List.mem_cons_of_mem _ (List.mem_append_left _ hg)
      exact hs g hm
    have hv_len : v_gaps.length + 1 ≤ Z_max := by simp at hlen; omega
    have hg0_bounds : 1 ≤ g₀ ∧ g₀ ≤ C := by subst hg0_cap; exact ⟨Nat.le_min.mpr ⟨hg0_pos, by omega⟩, Nat.min_le_right _ _⟩
    have hgt_bounds : 1 ≤ gtop ∧ gtop ≤ C := by subst hgt_cap; exact ⟨Nat.le_min.mpr ⟨hgt_pos, by omega⟩, Nat.min_le_right _ _⟩
    obtain ⟨hV_odd, hV_pos, hV_pop, _⟩ := b2Realizes_props hV
    have hsp0 := b2SplitFirst_spec hv_valid
    dsimp only at hsp0
    have hg0_r_ge2 : 2 ≤ g₀_r := by omega
    obtain ⟨hsx_eq, hnoflip, hflip⟩ := z2_step_g0_ge_two hg0_r_ge2 hgt_pos hV_pos
    have hng0_lo : (if g₀ < C then g₀ - 1 else C - 1) ≤ min (g₀_r - 1) C := by split_ifs <;> omega
    have hng0_hi : min (g₀_r - 1) C ≤ (if g₀ < C then g₀ - 1 else C) := by split_ifs <;> omega
    -- A, r = 1: v_gaps = c₀!
    rw [h0] at hsp0
    set c₀ := (b2SplitFirst C v_gaps).1
    have hv_eq : v_gaps = c₀ := hsp0.2
    rw [hv_eq] at hV hv_len
    have hV_eq : V = b2ChunkVal c₀ := b2Realizes_no_cap hsp0.1 hV
    have htopV : w13TopBit V = c₀.sum := by rw [hV_eq]; exact b2ChunkVal_topBit c₀ (fun g hg => (hsp0.1 g hg).1)
    have hcb := z2AllChunks_sound hsp0.1 (by omega) hbots
    unfold checkZ2Bot at hcb; simp only [Bool.and_eq_true] at hcb
    have hA1 := checkRange_sound hcb.1.1.1.1.1.1 hg0_ge2 hg0_bounds.2
    simp only [Bool.and_eq_true] at hA1
    have h3_bounds : c₀.sum + 1 ≤ w13TopBit (3 * b2ChunkVal c₀) ∧ w13TopBit (3 * b2ChunkVal c₀) ≤ c₀.sum + 2 := by
      obtain ⟨hlo, hhi⟩ := w13TopBit_bounds (b2ChunkVal_pos c₀)
      rw [b2ChunkVal_topBit c₀ (fun g hg => (hsp0.1 g hg).1)] at hlo hhi
      have h1 : 2 ^ (c₀.sum + 1) ≤ 3 * b2ChunkVal c₀ := by rw [pow_succ']; omega
      have h2 : 3 * b2ChunkVal c₀ < 2 ^ (c₀.sum + 3) := by
        have : 2 ^ (c₀.sum + 3) = 4 * 2 ^ (c₀.sum + 1) := by
          rw [show c₀.sum + 3 = (c₀.sum + 1) + 2 by omega, pow_add]; ring
        omega
      obtain ⟨hl3, hh3⟩ := w13TopBit_bounds (show 0 < 3 * b2ChunkVal c₀ by have := b2ChunkVal_pos c₀; omega)
      constructor
      · by_contra hlt; have : 2 ^ (w13TopBit (3 * b2ChunkVal c₀) + 1) ≤ 2 ^ (c₀.sum + 1) := Nat.pow_le_pow_right (by decide) (by omega); omega
      · by_contra hgt'; have : 2 ^ (c₀.sum + 3) ≤ 2 ^ w13TopBit (3 * b2ChunkVal c₀) := Nat.pow_le_pow_right (by decide) (by omega); omega
    by_cases hgt1 : gtop = 1
    · have hgtr1 : gtop_r = 1 := by omega
      by_cases hthr : 2 ^ (c₀.sum + 2) ≤ 3 * b2ChunkVal c₀
      · -- A, r = 1, gtop = 1, top_flip!
        have hthrV : 2 ^ (w13TopBit V + 2) ≤ 3 * V := by rw [htopV, hV_eq]; exact hthr
        obtain ⟨hrem_pos, hrem_par, hrem_lt, hsx_f, hz_f⟩ := hflip hgtr1 hthrV
        have hrem_odd : (3 * V - 2 ^ (w13TopBit V + 2)) % 2 = 1 := by omega
        have hA1f := hA1.1
        have hz_sx_pop : w13Popcount (3 * b2ChunkVal c₀ - 2 ^ (c₀.sum + 2)) ≤ Z_max := by
          rw [← hV_eq, ← htopV, ← hz_f]; exact hz_sx
        simp only [hthr, ↓reduceIte, show ¬ Z_max < w13Popcount (3 * b2ChunkVal c₀ - 2 ^ (c₀.sum + 2)) by omega] at hA1f
        have hrank := checkRange_sound hA1f hng0_lo hng0_hi
        rw [decide_eq_true_eq] at hrank
        obtain ⟨hrem_r, _⟩ := b2GapsOf_sound (C := C) (by omega) hrem_pos hrem_odd
        have hng_pos : 1 ≤ c₀.sum + 2 - w13TopBit (3 * b2ChunkVal c₀ - 2 ^ (c₀.sum + 2)) :=
          (z2_rem_top_props (fun g hg => (hsp0.1 g hg).1) hthr).2.2.2.2
        have hz_real := Z2Realizes.withZeros (C := C) (min (g₀_r - 1) C)
          (min (c₀.sum + 2 - w13TopBit (3 * b2ChunkVal c₀ - 2 ^ (c₀.sum + 2))) C)
          (b2GapsOf C (3 * b2ChunkVal c₀ - 2 ^ (c₀.sum + 2)))
          (g₀_r - 1) (c₀.sum + 2 - w13TopBit (3 * b2ChunkVal c₀ - 2 ^ (c₀.sum + 2)))
          (3 * V - 2 ^ (w13TopBit V + 2))
          (by omega) rfl hng_pos rfl (by rw [htopV, hV_eq] at hrem_r ⊢; exact hrem_r)
        have hexp : g₀_r - 1 + w13TopBit (3 * V - 2 ^ (w13TopBit V + 2)) +
            (c₀.sum + 2 - w13TopBit (3 * b2ChunkVal c₀ - 2 ^ (c₀.sum + 2))) + 1 =
            g₀_r + w13TopBit V + gtop_r + 1 := by rw [htopV, hV_eq, hgtr1]; omega
        rw [hexp, ← hsx_f] at hz_real
        refine ⟨_, hz_real, (z2Realizes_props hC2 hz_real).2.2.2, ?_, ?_⟩
        · have := (z2Realizes_props hC2 hz_real).2.2.1; omega
        · rwa [hv_eq, hgt1]
      · -- A, r = 1, gtop = 1, NO flip!
        have hltV : 3 * V < 2 ^ (w13TopBit V + gtop_r + 1) := by
          rw [htopV, hV_eq, hgtr1, show c₀.sum + 1 + 1 = c₀.sum + 2 by omega]; omega
        obtain ⟨hsx_nf, hz_nf⟩ := hnoflip hltV
        have hA1f := hA1.1
        have hz_sx_pop : w13Popcount (3 * b2ChunkVal c₀) + 1 ≤ Z_max := by
          rw [← hV_eq, ← hz_nf]; exact hz_sx
        simp only [hthr, ↓reduceIte, show ¬ Z_max < w13Popcount (3 * b2ChunkVal c₀) + 1 by omega] at hA1f
        have hrank := checkRange_sound hA1f hng0_lo hng0_hi
        rw [decide_eq_true_eq] at hrank
        have h3_real := (b2GapsOf_sound (C := C) (by omega)
          (show 0 < 3 * b2ChunkVal c₀ by have := b2ChunkVal_pos c₀; omega)
          (by have := b2ChunkVal_odd c₀ (fun g hg => (hsp0.1 g hg).1); omega)).1
        have hbld := z2_build_no_flip (C := C) (g₀_r := g₀_r - 1) (gtop_r := 1) (t_in := c₀.sum)
          (V' := 3 * b2ChunkVal c₀) (by omega) (by omega) le_rfl (by have := b2ChunkVal_pos c₀; omega)
          h3_real h3_bounds.1 h3_bounds.2 (by rw [show c₀.sum + 1 + 1 = c₀.sum + 2 by omega]; omega)
        have hz_real := hbld.2.2.2
        have hexp1 : g₀_r - 1 + c₀.sum + 1 + 3 = g₀_r + w13TopBit V + gtop_r + 2 := by rw [htopV, hgtr1]; omega
        have hexp2 : c₀.sum + 1 + 1 = w13TopBit V + gtop_r + 1 := by rw [htopV, hgtr1]
        rw [hexp1, hexp2, ← hV_eq, ← hsx_nf] at hz_real
        refine ⟨_, hz_real, (z2Realizes_props hC2 hz_real).2.2.2, ?_, ?_⟩
        · have := (z2Realizes_props hC2 hz_real).2.2.1; omega
        · rw [hv_eq, hgt1, hV_eq]
          simpa [List.cons_append, List.append_assoc, show (1 : ℕ) + 1 = 2 from rfl] using hrank
    · -- A, r = 1, gtop ≥ 2 (always NO flip!)
      have hgtr_ge2 : 2 ≤ gtop_r := by omega
      have hltV : 3 * V < 2 ^ (w13TopBit V + gtop_r + 1) := by
        have h3hi : 3 * V < 2 ^ (w13TopBit V + 3) := by
          obtain ⟨_, hVhi⟩ := w13TopBit_bounds hV_pos
          have : 2 ^ (w13TopBit V + 3) = 4 * 2 ^ (w13TopBit V + 1) := by
            rw [show w13TopBit V + 3 = (w13TopBit V + 1) + 2 by omega, pow_add]; ring
          omega
        exact lt_of_lt_of_le h3hi (Nat.pow_le_pow_right (by decide) (by omega))
      obtain ⟨hsx_nf, hz_nf⟩ := hnoflip hltV
      have hz_sx_pop : w13Popcount (3 * b2ChunkVal c₀) + 1 ≤ Z_max := by
        rw [← hV_eq, ← hz_nf]; exact hz_sx
      have hA1nf := hA1.2
      simp only [show ¬ Z_max < w13Popcount (3 * b2ChunkVal c₀) + 1 by omega, ↓reduceIte] at hA1nf
      have hA1g := checkRange_sound hA1nf (by omega) hgt_bounds.2
      have h3_real := (b2GapsOf_sound (C := C) (by omega)
        (show 0 < 3 * b2ChunkVal c₀ by have := b2ChunkVal_pos c₀; omega)
        (by have := b2ChunkVal_odd c₀ (fun g hg => (hsp0.1 g hg).1); omega)).1
      have hbld := z2_build_no_flip (C := C) (g₀_r := g₀_r - 1) (gtop_r := gtop_r) (t_in := c₀.sum)
        (V' := 3 * b2ChunkVal c₀) (by omega) (by omega) hgt_pos (by have := b2ChunkVal_pos c₀; omega)
        h3_real h3_bounds.1 h3_bounds.2 (by rwa [← hV_eq, ← htopV])
      have hz_real := hbld.2.2.2
      have hexp1 : g₀_r - 1 + c₀.sum + gtop_r + 3 = g₀_r + w13TopBit V + gtop_r + 2 := by rw [htopV]; omega
      have hexp2 : c₀.sum + gtop_r + 1 = w13TopBit V + gtop_r + 1 := by rw [htopV]
      rw [hexp1, hexp2, ← hV_eq, ← hsx_nf] at hz_real
      have hne_lo : (if gtop < C then min (gtop + 1 - (w13TopBit (3 * b2ChunkVal c₀) - c₀.sum)) C
          else C + 1 - (w13TopBit (3 * b2ChunkVal c₀) - c₀.sum)) ≤
          min (gtop_r + 1 - (w13TopBit (3 * b2ChunkVal c₀) - c₀.sum)) C := by
        split_ifs with hlt
        · rw [eq_of_min_eq_of_lt hgt_cap hlt]
        · exact (hbld.2.2.1 (le_of_min_eq_of_not_lt hgt_cap hlt)).1
      have hne_hi : min (gtop_r + 1 - (w13TopBit (3 * b2ChunkVal c₀) - c₀.sum)) C ≤
          (if gtop < C then min (gtop + 1 - (w13TopBit (3 * b2ChunkVal c₀) - c₀.sum)) C else C) := by
        split_ifs with hlt
        · rw [eq_of_min_eq_of_lt hgt_cap hlt]
        · exact Nat.min_le_right _ _
      have hr1 := checkRange_sound hA1g hng0_lo hng0_hi
      have hr2 := checkRange_sound hr1 hne_lo hne_hi
      rw [decide_eq_true_eq] at hr2
      refine ⟨_, hz_real, (z2Realizes_props hC2 hz_real).2.2.2, ?_, ?_⟩
      · have := (z2Realizes_props hC2 hz_real).2.2.1; omega
      · rw [hv_eq, hV_eq]
        simpa [List.cons_append, List.append_assoc] using hr2

/-- Part A (`g₀ ≥ 2, r ≥ 2`) of unified soundness for `checkZ2Bot`. -/
private theorem checkZ2Bot_sound_A_ge2 {Z_max C g₀ gtop g₀_r gtop_r V : ℕ} {v_gaps r1 : List ℕ}
    {tree : RankBst} {upReg upFlip : Z2UpBst}
    (hZ : Z_max = 4 ∨ Z_max = 5) (hC : 5 ≤ C)
    (hupR : z2AllFrom C (z2CheckUpRegIn Z_max C upReg) (Z_max - 2) [] 1 1 0 1 = true)
    (hupF : z2AllFrom C (z2CheckUpFlipIn Z_max C upFlip) (Z_max - 2) [] 1 1 0 1 = true)
    (hbots : z2AllFrom C (checkZ2Bot Z_max C tree upReg upFlip) (Z_max - 1) [] 1 1 0 1 = true)
    (hg0_pos : 1 ≤ g₀_r) (hg0_cap : min g₀_r C = g₀)
    (hgt_pos : 1 ≤ gtop_r) (hgt_cap : min gtop_r C = gtop)
    (hV : B2Realizes C v_gaps V)
    (hs : ∀ g ∈ g₀ :: v_gaps ++ [gtop], 1 ≤ g ∧ g ≤ C)
    (hlen : (g₀ :: v_gaps ++ [gtop]).length - 1 ≤ Z_max)
    (hz_sx : w13ZeroBits (syracuseStep (2 ^ (g₀_r + w13TopBit V + gtop_r + 1) - 1 - 2 ^ g₀_r * V)) ≤ Z_max)
    (hg0_ge2 : 2 ≤ g₀) (h0 : (b2SplitFirst C v_gaps).2 = some r1) :
    ∃ s', Z2Realizes C s' (syracuseStep (2 ^ (g₀_r + w13TopBit V + gtop_r + 1) - 1 - 2 ^ g₀_r * V)) ∧
      (∀ g ∈ s', 1 ≤ g ∧ g ≤ C) ∧ s'.length - 1 ≤ Z_max ∧
      tree.get (keyZ2 C s') < tree.get (keyZ2 C (g₀ :: v_gaps ++ [gtop])) := by
    have hC2 : 2 ≤ C := by omega
    have hC3 : 3 ≤ C := by omega
    have hv_valid : ∀ g ∈ v_gaps, 1 ≤ g ∧ g ≤ C := by
      intro g hg
      have hm : g ∈ g₀ :: v_gaps ++ [gtop] := List.mem_cons_of_mem _ (List.mem_append_left _ hg)
      exact hs g hm
    have hv_len : v_gaps.length + 1 ≤ Z_max := by simp at hlen; omega
    have hg0_bounds : 1 ≤ g₀ ∧ g₀ ≤ C := by subst hg0_cap; exact ⟨Nat.le_min.mpr ⟨hg0_pos, by omega⟩, Nat.min_le_right _ _⟩
    have hgt_bounds : 1 ≤ gtop ∧ gtop ≤ C := by subst hgt_cap; exact ⟨Nat.le_min.mpr ⟨hgt_pos, by omega⟩, Nat.min_le_right _ _⟩
    obtain ⟨hV_odd, hV_pos, hV_pop, _⟩ := b2Realizes_props hV
    have hsp0 := b2SplitFirst_spec hv_valid
    dsimp only at hsp0
    have hg0_r_ge2 : 2 ≤ g₀_r := by omega
    obtain ⟨hsx_eq, hnoflip, hflip⟩ := z2_step_g0_ge_two hg0_r_ge2 hgt_pos hV_pos
    have hng0_lo : (if g₀ < C then g₀ - 1 else C - 1) ≤ min (g₀_r - 1) C := by split_ifs <;> omega
    have hng0_hi : min (g₀_r - 1) C ≤ (if g₀ < C then g₀ - 1 else C) := by split_ifs <;> omega
    -- A, r ≥ 2: v_gaps = c₀ ++ C :: r1!
    rw [h0] at hsp0
    set c₀ := (b2SplitFirst C v_gaps).1
    obtain ⟨hv_eq, hr1_valid⟩ := hsp0.2
    rw [hv_eq] at hV hv_len
    obtain ⟨hδ0, gr0, hgr0_C, y1, hy1, hV_split, htopV_split, hpop3_1, hcat1⟩ :=
      b2_mul3_carry_isolation hC3 hsp0.1 hV
    have hp3_0 : 2 ≤ w13Popcount (3 * b2ChunkVal c₀) := w13Popcount_three_mul_ge_two (b2ChunkVal_pos c₀)
    have hsp1 := b2SplitFirst_spec hr1_valid
    dsimp only at hsp1
    cases h1 : (b2SplitFirst C r1).2 with
    | none =>
      -- A, r = 2: v_gaps = c₀ ++ C :: c₁!
      rw [h1] at hsp1
      set c₁ := (b2SplitFirst C r1).1
      have hr1_eq : r1 = c₁ := hsp1.2
      rw [hr1_eq] at hy1 hv_len
      have hy1_eq : y1 = b2ChunkVal c₁ := b2Realizes_no_cap hsp1.1 hy1
      have htopy1 : w13TopBit y1 = c₁.sum := by rw [hy1_eq]; exact b2ChunkVal_topBit c₁ (fun g hg => (hsp1.1 g hg).1)
      have hlen2 : c₀.length + 1 + (c₁.length + 1) ≤ Z_max := by simp at hv_len; omega
      have hp3_1 : 2 ≤ w13Popcount (3 * b2ChunkVal c₁) := w13Popcount_three_mul_ge_two (b2ChunkVal_pos c₁)
      rw [hy1_eq] at hpop3_1
      have h3A0_lt : 3 * b2ChunkVal c₀ < 2 ^ (c₀.sum + gr0) := by
        obtain ⟨_, hhi⟩ := w13TopBit_bounds (b2ChunkVal_pos c₀)
        rw [b2ChunkVal_topBit c₀ (fun g hg => (hsp0.1 g hg).1)] at hhi
        have : 3 * b2ChunkVal c₀ < 2 ^ (c₀.sum + 3) := by
          have : 2 ^ (c₀.sum + 3) = 4 * 2 ^ (c₀.sum + 1) := by
            rw [show c₀.sum + 3 = (c₀.sum + 1) + 2 by omega, pow_add]; ring
          omega
        exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega))
      have h3V_eq : 3 * V = 3 * b2ChunkVal c₀ + 2 ^ (c₀.sum + gr0) * (3 * b2ChunkVal c₁) := by
        rw [hV_split, hy1_eq]; ring
      have h3top_bounds : c₁.sum + 1 ≤ w13TopBit (3 * b2ChunkVal c₁) ∧ w13TopBit (3 * b2ChunkVal c₁) ≤ c₁.sum + 2 := by
        obtain ⟨hlo, hhi⟩ := w13TopBit_bounds (b2ChunkVal_pos c₁)
        rw [b2ChunkVal_topBit c₁ (fun g hg => (hsp1.1 g hg).1)] at hlo hhi
        have h1 : 2 ^ (c₁.sum + 1) ≤ 3 * b2ChunkVal c₁ := by rw [pow_succ']; omega
        have h2 : 3 * b2ChunkVal c₁ < 2 ^ (c₁.sum + 3) := by
          have : 2 ^ (c₁.sum + 3) = 4 * 2 ^ (c₁.sum + 1) := by
            rw [show c₁.sum + 3 = (c₁.sum + 1) + 2 by omega, pow_add]; ring
          omega
        obtain ⟨hl3, hh3⟩ := w13TopBit_bounds (show 0 < 3 * b2ChunkVal c₁ by have := b2ChunkVal_pos c₁; omega)
        constructor
        · by_contra hlt; have : 2 ^ (w13TopBit (3 * b2ChunkVal c₁) + 1) ≤ 2 ^ (c₁.sum + 1) := Nat.pow_le_pow_right (by decide) (by omega); omega
        · by_contra hgt'; have : 2 ^ (c₁.sum + 3) ≤ 2 ^ w13TopBit (3 * b2ChunkVal c₁) := Nat.pow_le_pow_right (by decide) (by omega); omega
      have hcb := z2AllChunks_sound hsp0.1 (by omega) hbots
      unfold checkZ2Bot at hcb; simp only [Bool.and_eq_true] at hcb
      have hA2 := hcb.1.1.1.1.1.2
      by_cases hfl : gtop = 1 ∧ 2 ^ (c₁.sum + 2) ≤ 3 * b2ChunkVal c₁
      · -- A, r = 2, top_flip!
        obtain ⟨hgt1, hthr1⟩ := hfl
        have hgtr1 : gtop_r = 1 := by omega
        have hrem1 := z2_rem_top_props (fun g hg => (hsp1.1 g hg).1) hthr1
        have hthrV : 2 ^ (w13TopBit V + 2) ≤ 3 * V := by
          rw [h3V_eq, htopV_split, htopy1,
              show c₀.sum + gr0 + c₁.sum + 2 = (c₀.sum + gr0) + (c₁.sum + 2) by omega, pow_add]
          have := Nat.mul_le_mul_left (2 ^ (c₀.sum + gr0)) hthr1; omega
        obtain ⟨_, _, _, hsx_f, hz_f⟩ := hflip hgtr1 hthrV
        have hsub_eq : 3 * V - 2 ^ (w13TopBit V + 2) =
            3 * b2ChunkVal c₀ + 2 ^ (c₀.sum + gr0) * (3 * b2ChunkVal c₁ - 2 ^ (c₁.sum + 2)) := by
          rw [h3V_eq, htopV_split, htopy1,
              show c₀.sum + gr0 + c₁.sum + 2 = (c₀.sum + gr0) + (c₁.sum + 2) by omega,
              pow_add 2 (c₀.sum + gr0), Nat.mul_sub,
              Nat.add_sub_assoc (Nat.mul_le_mul_left (2 ^ (c₀.sum + gr0)) hthr1)]
        have hpop_f : w13Popcount (3 * V - 2 ^ (w13TopBit V + 2)) =
            w13Popcount (3 * b2ChunkVal c₀) + w13Popcount (3 * b2ChunkVal c₁ - 2 ^ (c₁.sum + 2)) := by
          rw [hsub_eq]; exact w13Popcount_add_mul_two_pow _ _ _ h3A0_lt
        have htop_f : w13TopBit (3 * V - 2 ^ (w13TopBit V + 2)) =
            c₀.sum + gr0 + w13TopBit (3 * b2ChunkVal c₁ - 2 ^ (c₁.sum + 2)) := by
          rw [hsub_eq]; exact w13TopBit_add_mul_two_pow h3A0_lt hrem1.1
        have hskip_b : (decide (Z_max ≤ c₀.length + 1) ||
            decide (Z_max < w13Popcount (3 * b2ChunkVal c₀) + 1)) = false := by
          simp [show ¬ Z_max ≤ c₀.length + 1 by omega, show ¬ Z_max < w13Popcount (3 * b2ChunkVal c₀) + 1 by omega]
        simp only [hskip_b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hA2
        have hu_has := z2_has_upFlip hupF hsp1.1 (by omega) hthr1 (by omega)
        have hA2u := Z2UpBst.all_of_has hA2.2 hu_has
        have hskip_u : (decide (Z_max < c₀.length + 1 + (c₁.length + 1)) ||
            decide (Z_max < w13Popcount (3 * b2ChunkVal c₀) +
              w13Popcount (3 * b2ChunkVal c₁ - 2 ^ (c₁.sum + 2)))) = false := by
          simp [show ¬ Z_max < c₀.length + 1 + (c₁.length + 1) by omega,
                show ¬ Z_max < w13Popcount (3 * b2ChunkVal c₀) +
                  w13Popcount (3 * b2ChunkVal c₁ - 2 ^ (c₁.sum + 2)) by omega]
        simp only [hskip_u, Bool.false_eq_true, ↓reduceIte] at hA2u
        have hA2g := checkRange_sound hA2u hg0_ge2 hg0_bounds.2
        have hrem1_r := (b2GapsOf_sound (C := C) (by omega) hrem1.1 hrem1.2.1).1
        obtain ⟨ng1, hng1_lo, hng1_hi, hcat_r⟩ :=
          hcat1 _ (3 * b2ChunkVal c₁ - 2 ^ (c₁.sum + 2)) hrem1_r (by rw [hy1_eq]; omega)
        rw [← hsub_eq] at hcat_r
        have hr1 := checkRange_sound hA2g hng0_lo hng0_hi
        have hr2 := checkRange_sound hr1 hng1_lo hng1_hi
        rw [decide_eq_true_eq] at hr2
        have hz_real := Z2Realizes.withZeros (C := C) (min (g₀_r - 1) C)
          (min (c₁.sum + 2 - w13TopBit (3 * b2ChunkVal c₁ - 2 ^ (c₁.sum + 2))) C)
          (b2GapsOf C (3 * b2ChunkVal c₀) ++ ng1 :: b2GapsOf C (3 * b2ChunkVal c₁ - 2 ^ (c₁.sum + 2)))
          (g₀_r - 1) (c₁.sum + 2 - w13TopBit (3 * b2ChunkVal c₁ - 2 ^ (c₁.sum + 2)))
          (3 * V - 2 ^ (w13TopBit V + 2))
          (by omega) rfl hrem1.2.2.2.2 rfl hcat_r
        have hexp : g₀_r - 1 + w13TopBit (3 * V - 2 ^ (w13TopBit V + 2)) +
            (c₁.sum + 2 - w13TopBit (3 * b2ChunkVal c₁ - 2 ^ (c₁.sum + 2))) + 1 =
            g₀_r + w13TopBit V + gtop_r + 1 := by rw [htop_f, htopV_split, htopy1, hgtr1]; omega
        rw [hexp, ← hsx_f] at hz_real
        refine ⟨_, hz_real, (z2Realizes_props hC2 hz_real).2.2.2, ?_, ?_⟩
        · have := (z2Realizes_props hC2 hz_real).2.2.1; omega
        · rw [hv_eq, hr1_eq, hgt1]
          simpa [List.append_assoc] using hr2
      · -- A, r = 2, NO flip!
        have hltV : 3 * V < 2 ^ (w13TopBit V + gtop_r + 1) := by
          rw [h3V_eq, htopV_split, htopy1,
              show c₀.sum + gr0 + c₁.sum + gtop_r + 1 = (c₀.sum + gr0) + (c₁.sum + gtop_r + 1) by omega,
              pow_add 2 (c₀.sum + gr0)]
          by_cases hgt1 : gtop = 1
          · have hlt1 : 3 * b2ChunkVal c₁ < 2 ^ (c₁.sum + 2) := by omega
            have h1 : 3 * b2ChunkVal c₁ + 1 ≤ 2 ^ (c₁.sum + gtop_r + 1) := by
              have : 2 ^ (c₁.sum + 2) ≤ 2 ^ (c₁.sum + gtop_r + 1) := Nat.pow_le_pow_right (by decide) (by omega)
              omega
            have h2 := Nat.mul_le_mul_left (2 ^ (c₀.sum + gr0)) h1
            rw [mul_add, mul_one] at h2
            exact lt_of_lt_of_le (Nat.add_lt_add_right h3A0_lt _) (by rw [add_comm]; exact h2)
          · have hgtr2 : 2 ≤ gtop_r := by omega
            have h3c1_hi : 3 * b2ChunkVal c₁ < 2 ^ (c₁.sum + 3) := by
              obtain ⟨_, hhi⟩ := w13TopBit_bounds (b2ChunkVal_pos c₁)
              rw [b2ChunkVal_topBit c₁ (fun g hg => (hsp1.1 g hg).1)] at hhi
              have : 2 ^ (c₁.sum + 3) = 4 * 2 ^ (c₁.sum + 1) := by
                rw [show c₁.sum + 3 = (c₁.sum + 1) + 2 by omega, pow_add]; ring
              omega
            have h1 : 3 * b2ChunkVal c₁ + 1 ≤ 2 ^ (c₁.sum + gtop_r + 1) := by
              have : 2 ^ (c₁.sum + 3) ≤ 2 ^ (c₁.sum + gtop_r + 1) := Nat.pow_le_pow_right (by decide) (by omega)
              omega
            have h2 := Nat.mul_le_mul_left (2 ^ (c₀.sum + gr0)) h1
            rw [mul_add, mul_one] at h2
            exact lt_of_lt_of_le (Nat.add_lt_add_right h3A0_lt _) (by rw [add_comm]; exact h2)
        obtain ⟨hsx_nf, hz_nf⟩ := hnoflip hltV
        have hskip_b : (decide (Z_max ≤ c₀.length + 1) ||
            decide (Z_max < w13Popcount (3 * b2ChunkVal c₀) + 1)) = false := by
          simp [show ¬ Z_max ≤ c₀.length + 1 by omega, show ¬ Z_max < w13Popcount (3 * b2ChunkVal c₀) + 1 by omega]
        simp only [hskip_b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hA2
        have hA2nf := hA2.1
        simp only [show ¬ Z_max < w13Popcount (3 * b2ChunkVal c₀) + 3 by omega, ↓reduceIte] at hA2nf
        have hu_has := z2_has_upReg hupR hsp1.1 (by omega) (by omega)
        have hA2u := Z2UpBst.all_of_has hA2nf hu_has
        have hskip_u : (decide (Z_max < c₀.length + 1 + (c₁.length + 1)) ||
            decide (Z_max < w13Popcount (3 * b2ChunkVal c₀) + w13Popcount (3 * b2ChunkVal c₁) + 1)) = false := by
          simp [show ¬ Z_max < c₀.length + 1 + (c₁.length + 1) by omega,
                show ¬ Z_max < w13Popcount (3 * b2ChunkVal c₀) + w13Popcount (3 * b2ChunkVal c₁) + 1 by omega]
        simp only [hskip_u, Bool.false_eq_true, ↓reduceIte] at hA2u
        have hA2g0 := checkRange_sound hA2u hg0_ge2 hg0_bounds.2
        have hA2gt := checkRange_sound hA2g0 hgt_bounds.1 hgt_bounds.2
        have hnot_fl : ¬ (gtop = 1 ∧ 2 ≤ w13TopBit (3 * b2ChunkVal c₁) - c₁.sum) := by
          intro ⟨hgt1, hd2⟩
          have hlt1 : ¬ 2 ^ (c₁.sum + 2) ≤ 3 * b2ChunkVal c₁ := fun h => hfl ⟨hgt1, h⟩
          have hd_eq2 : w13TopBit (3 * b2ChunkVal c₁) - c₁.sum = 2 := by omega
          exact hlt1 ((b2_mul3_delta_eq_two_iff (fun g hg => (hsp1.1 g hg).1)).mpr hd_eq2)
        simp only [hnot_fl, ↓reduceIte] at hA2gt
        have h3c1_r := (b2GapsOf_sound (C := C) (by omega)
          (show 0 < 3 * b2ChunkVal c₁ by have := b2ChunkVal_pos c₁; omega)
          (by have := b2ChunkVal_odd c₁ (fun g hg => (hsp1.1 g hg).1); omega)).1
        obtain ⟨ng1, hng1_lo, hng1_hi, hcat_r⟩ :=
          hcat1 _ (3 * b2ChunkVal c₁) h3c1_r (by rw [hy1_eq])
        rw [← h3V_eq] at hcat_r
        have htop_3V : w13TopBit (3 * V) = c₀.sum + gr0 + w13TopBit (3 * b2ChunkVal c₁) := by
          rw [h3V_eq]; exact w13TopBit_add_mul_two_pow h3A0_lt (by have := b2ChunkVal_pos c₁; omega)
        have hδ_eq : w13TopBit (3 * V) - w13TopBit V = w13TopBit (3 * b2ChunkVal c₁) - c₁.sum := by
          rw [htop_3V, htopV_split, htopy1]; omega
        have hbld := z2_build_no_flip (C := C) (g₀_r := g₀_r - 1) (gtop_r := gtop_r)
          (t_in := w13TopBit V) (V' := 3 * V) (by omega) (by omega) hgt_pos (by omega)
          hcat_r (by rw [htop_3V, htopV_split, htopy1]; omega)
          (by rw [htop_3V, htopV_split, htopy1]; omega) hltV
        have hz_real := hbld.2.2.2
        rw [show g₀_r - 1 + w13TopBit V + gtop_r + 3 = g₀_r + w13TopBit V + gtop_r + 2 by omega, ← hsx_nf] at hz_real
        have hne_lo : (if gtop < C then min (gtop + 1 - (w13TopBit (3 * b2ChunkVal c₁) - c₁.sum)) C
            else C + 1 - (w13TopBit (3 * b2ChunkVal c₁) - c₁.sum)) ≤
            min (gtop_r + 1 - (w13TopBit (3 * V) - w13TopBit V)) C := by
          rw [hδ_eq]; split_ifs with hlt
          · rw [eq_of_min_eq_of_lt hgt_cap hlt]
          · have hgeC := le_of_min_eq_of_not_lt hgt_cap hlt
            exact Nat.le_min.mpr ⟨Nat.sub_le_sub_right (Nat.add_le_add_right hgeC 1) _,
              by have := h3top_bounds.1; omega⟩
        have hne_hi : min (gtop_r + 1 - (w13TopBit (3 * V) - w13TopBit V)) C ≤
            (if gtop < C then min (gtop + 1 - (w13TopBit (3 * b2ChunkVal c₁) - c₁.sum)) C else C) := by
          rw [hδ_eq]; split_ifs with hlt
          · rw [eq_of_min_eq_of_lt hgt_cap hlt]
          · exact Nat.min_le_right _ _
        have hr1 := checkRange_sound hA2gt hng0_lo hng0_hi
        have hr2 := checkRange_sound hr1 hng1_lo hng1_hi
        have hr3 := checkRange_sound hr2 hne_lo hne_hi
        rw [decide_eq_true_eq] at hr3
        refine ⟨_, hz_real, (z2Realizes_props hC2 hz_real).2.2.2, ?_, ?_⟩
        · have := (z2Realizes_props hC2 hz_real).2.2.1; omega
        · rw [hv_eq, hr1_eq]
          simpa [List.cons_append, List.append_assoc] using hr3
    | some r2 =>
      -- A, r ≥ 3: v_gaps = c₀ ++ C :: c₁ ++ C :: r2!
      rw [h1] at hsp1
      set c₁ := (b2SplitFirst C r1).1
      obtain ⟨hr1_eq, hr2_valid⟩ := hsp1.2
      rw [hr1_eq] at hy1 hv_len
      obtain ⟨hδ1, gr1, hgr1_C, y2, hy2, hy1_split, htopy1_split, hpop3_2, hcat2⟩ :=
        b2_mul3_carry_isolation hC3 hsp1.1 hy1
      have hp3_1 : 2 ≤ w13Popcount (3 * b2ChunkVal c₁) := w13Popcount_three_mul_ge_two (b2ChunkVal_pos c₁)
      have hp3_y2 : 2 ≤ w13Popcount (3 * y2) := w13Popcount_three_mul_ge_two (b2Realizes_props hy2).2.1
      -- No-flip would require 2 + 2 + 2 + 1 = 7 ≤ Z_max ≤ 5, IMPOSSIBLE!
      have h3A0_lt : 3 * b2ChunkVal c₀ < 2 ^ (c₀.sum + gr0) := by
        obtain ⟨_, hhi⟩ := w13TopBit_bounds (b2ChunkVal_pos c₀)
        rw [b2ChunkVal_topBit c₀ (fun g hg => (hsp0.1 g hg).1)] at hhi
        have : 3 * b2ChunkVal c₀ < 2 ^ (c₀.sum + 3) := by
          have : 2 ^ (c₀.sum + 3) = 4 * 2 ^ (c₀.sum + 1) := by
            rw [show c₀.sum + 3 = (c₀.sum + 1) + 2 by omega, pow_add]; ring
          omega
        exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega))
      have h3A1_lt : 3 * b2ChunkVal c₁ < 2 ^ (c₁.sum + gr1) := by
        obtain ⟨_, hhi⟩ := w13TopBit_bounds (b2ChunkVal_pos c₁)
        rw [b2ChunkVal_topBit c₁ (fun g hg => (hsp1.1 g hg).1)] at hhi
        have : 3 * b2ChunkVal c₁ < 2 ^ (c₁.sum + 3) := by
          have : 2 ^ (c₁.sum + 3) = 4 * 2 ^ (c₁.sum + 1) := by
            rw [show c₁.sum + 3 = (c₁.sum + 1) + 2 by omega, pow_add]; ring
          omega
        exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega))
      have hsp2 := b2SplitFirst_spec hr2_valid
      dsimp only at hsp2
      cases h2 : (b2SplitFirst C r2).2 with
      | some r3 =>
        -- r ≥ 4 chunks: even top_flip gives 2 + 2 + 2 + 1 = 7 > Z_max!
        rw [h2] at hsp2
        set c₂ := (b2SplitFirst C r2).1
        obtain ⟨hr2_eq, _⟩ := hsp2.2
        rw [hr2_eq] at hy2
        obtain ⟨_, gr2, hgr2_C, y3, hy3, hy2_split, htopy2_split, hpop3_3, _⟩ :=
          b2_mul3_carry_isolation hC3 hsp2.1 hy2
        have hp3_2 : 2 ≤ w13Popcount (3 * b2ChunkVal c₂) := w13Popcount_three_mul_ge_two (b2ChunkVal_pos c₂)
        have hp3_y3 : 2 ≤ w13Popcount (3 * y3) := w13Popcount_three_mul_ge_two (b2Realizes_props hy3).2.1
        have hpop3_ge8 : 8 ≤ w13Popcount (3 * V) := by
          rw [hpop3_1, hpop3_2, hpop3_3]
          exact Nat.add_le_add hp3_0 (Nat.add_le_add hp3_1 (Nat.add_le_add hp3_2 hp3_y3))
        have hZ_le5 : Z_max ≤ 5 := by rcases hZ with rfl | rfl <;> decide
        by_cases hfl : gtop_r = 1 ∧ 2 ^ (w13TopBit V + 2) ≤ 3 * V
        · obtain ⟨_, _, hlt_r, _, hz_f⟩ := hflip hfl.1 hfl.2
          have hpop_eq : w13Popcount (3 * V) = w13Popcount (3 * V - 2 ^ (w13TopBit V + 2)) + 1 := by
            have hsum : 3 * V = (3 * V - 2 ^ (w13TopBit V + 2)) + 2 ^ (w13TopBit V + 2) * 1 := by
              rw [mul_one, Nat.sub_add_cancel hfl.2]
            conv_lhs => rw [hsum, w13Popcount_add_mul_two_pow _ _ _ hlt_r, w13Popcount_one]
          have hcontra : 8 ≤ Z_max + 1 := by
            calc 8 ≤ w13Popcount (3 * V) := hpop3_ge8
              _ = w13ZeroBits (syracuseStep (2 ^ (g₀_r + w13TopBit V + gtop_r + 1) - 1 - 2 ^ g₀_r * V)) + 1 := by
                rw [hpop_eq, hz_f]
              _ ≤ Z_max + 1 := Nat.add_le_add_right hz_sx 1
          exact absurd (le_trans hcontra (Nat.add_le_add_right hZ_le5 1)) (by decide)
        · have hltV : 3 * V < 2 ^ (w13TopBit V + gtop_r + 1) := by
            by_cases hgt1 : gtop_r = 1
            · have : ¬ 2 ^ (w13TopBit V + 2) ≤ 3 * V := fun h => hfl ⟨hgt1, h⟩
              rw [hgt1, show w13TopBit V + 1 + 1 = w13TopBit V + 2 by omega]; omega
            · obtain ⟨_, hhi⟩ := w13TopBit_bounds hV_pos
              have : 3 * V < 2 ^ (w13TopBit V + 3) := by
                have : 2 ^ (w13TopBit V + 3) = 4 * 2 ^ (w13TopBit V + 1) := by
                  rw [show w13TopBit V + 3 = (w13TopBit V + 1) + 2 by omega, pow_add]; ring
                omega
              exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega))
          obtain ⟨_, hz_nf⟩ := hnoflip hltV
          have hcontra : 9 ≤ Z_max := by
            calc 9 ≤ w13Popcount (3 * V) + 1 := Nat.add_le_add_right hpop3_ge8 1
              _ = w13ZeroBits (syracuseStep (2 ^ (g₀_r + w13TopBit V + gtop_r + 1) - 1 - 2 ^ g₀_r * V)) := hz_nf.symm
              _ ≤ Z_max := hz_sx
          exact absurd (le_trans hcontra hZ_le5) (by decide)
      | none =>
        -- A, r = 3: MUST be top_flip (gtop = 1 & 2^(c₂.sum + 2) ≤ 3 * A₂)!
        rw [h2] at hsp2
        set c₂ := (b2SplitFirst C r2).1
        have hr2_eq : r2 = c₂ := hsp2.2
        rw [hr2_eq] at hy2 hv_len
        have hy2_eq : y2 = b2ChunkVal c₂ := b2Realizes_no_cap hsp2.1 hy2
        have htopy2 : w13TopBit y2 = c₂.sum := by rw [hy2_eq]; exact b2ChunkVal_topBit c₂ (fun g hg => (hsp2.1 g hg).1)
        have hlen3 : c₀.length + 1 + (c₁.length + 1) + (c₂.length + 1) ≤ Z_max := by simp at hv_len; omega
        rw [hy2_eq] at hpop3_2 hp3_y2
        have hfl : gtop_r = 1 ∧ 2 ^ (w13TopBit V + 2) ≤ 3 * V := by
          by_contra hnf
          have hltV : 3 * V < 2 ^ (w13TopBit V + gtop_r + 1) := by
            by_cases hgt1 : gtop_r = 1
            · have : ¬ 2 ^ (w13TopBit V + 2) ≤ 3 * V := fun h => hnf ⟨hgt1, h⟩
              rw [hgt1, show w13TopBit V + 1 + 1 = w13TopBit V + 2 by omega]; omega
            · obtain ⟨_, hhi⟩ := w13TopBit_bounds hV_pos
              have : 3 * V < 2 ^ (w13TopBit V + 3) := by
                have : 2 ^ (w13TopBit V + 3) = 4 * 2 ^ (w13TopBit V + 1) := by
                  rw [show w13TopBit V + 3 = (w13TopBit V + 1) + 2 by omega, pow_add]; ring
                omega
              exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega))
          obtain ⟨_, hz_nf⟩ := hnoflip hltV
          have hpop3_ge6 : 6 ≤ w13Popcount (3 * V) := by
            rw [hpop3_1, hpop3_2]
            exact Nat.add_le_add hp3_0 (Nat.add_le_add hp3_1 hp3_y2)
          have hZ_le5 : Z_max ≤ 5 := by rcases hZ with rfl | rfl <;> decide
          have hcontra : 7 ≤ Z_max := by
            calc 7 ≤ w13Popcount (3 * V) + 1 := Nat.add_le_add_right hpop3_ge6 1
              _ = w13ZeroBits (syracuseStep (2 ^ (g₀_r + w13TopBit V + gtop_r + 1) - 1 - 2 ^ g₀_r * V)) := hz_nf.symm
              _ ≤ Z_max := hz_sx
          exact absurd (le_trans hcontra hZ_le5) (by decide)
        obtain ⟨hgtr1, hthrV⟩ := hfl
        have hgt1 : gtop = 1 := by rw [← hgt_cap, hgtr1]; exact Nat.min_eq_left (by omega)
        have h3V_eq : 3 * V = 3 * b2ChunkVal c₀ + 2 ^ (c₀.sum + gr0) *
            (3 * b2ChunkVal c₁ + 2 ^ (c₁.sum + gr1) * (3 * b2ChunkVal c₂)) := by
          rw [hV_split, hy1_split, hy2_eq]; ring
        have hthr2 : 2 ^ (c₂.sum + 2) ≤ 3 * b2ChunkVal c₂ := by
          by_contra hlt2
          have h1 : 3 * b2ChunkVal c₂ + 1 ≤ 2 ^ (c₂.sum + 2) := by omega
          have hmid : 3 * b2ChunkVal c₁ + 2 ^ (c₁.sum + gr1) * (3 * b2ChunkVal c₂) <
              2 ^ (c₁.sum + gr1 + c₂.sum + 2) := by
            rw [show c₁.sum + gr1 + c₂.sum + 2 = (c₁.sum + gr1) + (c₂.sum + 2) by omega,
                pow_add 2 (c₁.sum + gr1)]
            have h2 := Nat.mul_le_mul_left (2 ^ (c₁.sum + gr1)) h1
            rw [mul_add, mul_one] at h2
            exact lt_of_lt_of_le (Nat.add_lt_add_right h3A1_lt _) (by rw [add_comm]; exact h2)
          have htot : 3 * V < 2 ^ (w13TopBit V + 2) := by
            rw [h3V_eq, htopV_split, htopy1_split, htopy2,
                show c₀.sum + gr0 + (c₁.sum + gr1 + c₂.sum) + 2 =
                  (c₀.sum + gr0) + (c₁.sum + gr1 + c₂.sum + 2) by omega,
                pow_add 2 (c₀.sum + gr0)]
            have h2 := Nat.mul_le_mul_left (2 ^ (c₀.sum + gr0)) (Nat.add_one_le_iff.mpr hmid)
            rw [mul_add, mul_one] at h2
            exact lt_of_lt_of_le (Nat.add_lt_add_right h3A0_lt _) (by rw [add_comm]; exact h2)
          omega
        have hrem2 := z2_rem_top_props (fun g hg => (hsp2.1 g hg).1) hthr2
        obtain ⟨_, _, _, hsx_f, hz_f⟩ := hflip hgtr1 hthrV
        have hsub_eq : 3 * V - 2 ^ (w13TopBit V + 2) =
            3 * b2ChunkVal c₀ + 2 ^ (c₀.sum + gr0) *
              (3 * b2ChunkVal c₁ + 2 ^ (c₁.sum + gr1) * (3 * b2ChunkVal c₂ - 2 ^ (c₂.sum + 2))) := by
          rw [h3V_eq, htopV_split, htopy1_split, htopy2,
              show c₀.sum + gr0 + (c₁.sum + gr1 + c₂.sum) + 2 =
                (c₀.sum + gr0) + ((c₁.sum + gr1) + (c₂.sum + 2)) by omega,
              pow_add 2 (c₀.sum + gr0), pow_add 2 (c₁.sum + gr1)]
          simp only [Nat.mul_add, Nat.mul_sub, ← mul_assoc]
          have hle1 := Nat.mul_le_mul_left (2 ^ (c₁.sum + gr1)) hthr2
          have hle2 := Nat.mul_le_mul_left (2 ^ (c₀.sum + gr0)) hle1
          simp only [← mul_assoc] at hle2
          rw [← add_assoc, Nat.add_sub_assoc hle2, add_assoc]
        have hpop_f : w13Popcount (3 * V - 2 ^ (w13TopBit V + 2)) =
            w13Popcount (3 * b2ChunkVal c₀) + w13Popcount (3 * b2ChunkVal c₁) +
            w13Popcount (3 * b2ChunkVal c₂ - 2 ^ (c₂.sum + 2)) := by
          rw [hsub_eq, w13Popcount_add_mul_two_pow _ _ _ h3A0_lt,
              w13Popcount_add_mul_two_pow _ _ _ h3A1_lt, add_assoc]
        have htop_f : w13TopBit (3 * V - 2 ^ (w13TopBit V + 2)) =
            c₀.sum + gr0 + (c₁.sum + gr1 + w13TopBit (3 * b2ChunkVal c₂ - 2 ^ (c₂.sum + 2))) := by
          rw [hsub_eq, w13TopBit_add_mul_two_pow h3A0_lt (Nat.add_pos_right _ (Nat.mul_pos (Nat.two_pow_pos _) hrem2.1)),
              w13TopBit_add_mul_two_pow h3A1_lt hrem2.1]
        have hA3 := by
          have hcb := z2AllChunks_sound hsp0.1 (by omega) hbots
          unfold checkZ2Bot at hcb; simp only [Bool.and_eq_true] at hcb
          exact hcb.1.1.1.1.2
        have hskip_b : (decide (Z_max - 1 ≤ c₀.length + 1) ||
            decide (Z_max < w13Popcount (3 * b2ChunkVal c₀) + 3)) = false := by
          simp [show ¬ Z_max - 1 ≤ c₀.length + 1 by omega,
                show ¬ Z_max < w13Popcount (3 * b2ChunkVal c₀) + 3 by omega]
        simp only [hskip_b, Bool.false_eq_true, ↓reduceIte] at hA3
        have hu1_has := z2_has_upReg hupR hsp1.1 (by omega) (by omega)
        have hu2_has := z2_has_upFlip hupF hsp2.1 (by omega) hthr2 (by omega)
        have hA3u1 := Z2UpBst.all_of_has hA3 hu1_has
        have hskip_u1 : (decide (Z_max ≤ c₀.length + 1 + (c₁.length + 1)) ||
            decide (Z_max < w13Popcount (3 * b2ChunkVal c₀) + w13Popcount (3 * b2ChunkVal c₁) + 1)) = false := by
          simp [show ¬ Z_max ≤ c₀.length + 1 + (c₁.length + 1) by omega,
                show ¬ Z_max < w13Popcount (3 * b2ChunkVal c₀) + w13Popcount (3 * b2ChunkVal c₁) + 1 by omega]
        simp only [hskip_u1, Bool.false_eq_true, ↓reduceIte] at hA3u1
        have hA3u2 := Z2UpBst.all_of_has hA3u1 hu2_has
        have hskip_u2 : (decide (Z_max < c₀.length + 1 + (c₁.length + 1) + (c₂.length + 1)) ||
            decide (Z_max < w13Popcount (3 * b2ChunkVal c₀) + w13Popcount (3 * b2ChunkVal c₁) +
              w13Popcount (3 * b2ChunkVal c₂ - 2 ^ (c₂.sum + 2)))) = false := by
          simp [show ¬ Z_max < c₀.length + 1 + (c₁.length + 1) + (c₂.length + 1) by omega,
                show ¬ Z_max < w13Popcount (3 * b2ChunkVal c₀) + w13Popcount (3 * b2ChunkVal c₁) +
                  w13Popcount (3 * b2ChunkVal c₂ - 2 ^ (c₂.sum + 2)) by omega]
        simp only [hskip_u2, Bool.false_eq_true, ↓reduceIte] at hA3u2
        have hA3g := checkRange_sound hA3u2 hg0_ge2 hg0_bounds.2
        have hrem2_r := (b2GapsOf_sound (C := C) (by omega) hrem2.1 hrem2.2.1).1
        obtain ⟨ng2, hng2_lo, hng2_hi, hcat_mid⟩ :=
          hcat2 _ (3 * b2ChunkVal c₂ - 2 ^ (c₂.sum + 2)) hrem2_r (by rw [hy2_eq]; omega)
        obtain ⟨ng1, hng1_lo, hng1_hi, hcat_r⟩ :=
          hcat1 _ (3 * b2ChunkVal c₁ + 2 ^ (c₁.sum + gr1) * (3 * b2ChunkVal c₂ - 2 ^ (c₂.sum + 2)))
            hcat_mid (by rw [hy1_split, hy2_eq, mul_add, mul_left_comm 3, Nat.mul_sub]; omega)
        rw [← hsub_eq] at hcat_r
        have hr1 := checkRange_sound hA3g hng0_lo hng0_hi
        have hr2 := checkRange_sound hr1 hng1_lo hng1_hi
        have hr3 := checkRange_sound hr2 hng2_lo hng2_hi
        rw [decide_eq_true_eq] at hr3
        have hz_real := Z2Realizes.withZeros (C := C) (min (g₀_r - 1) C)
          (min (c₂.sum + 2 - w13TopBit (3 * b2ChunkVal c₂ - 2 ^ (c₂.sum + 2))) C)
          (b2GapsOf C (3 * b2ChunkVal c₀) ++ ng1 :: (b2GapsOf C (3 * b2ChunkVal c₁) ++ ng2 ::
            b2GapsOf C (3 * b2ChunkVal c₂ - 2 ^ (c₂.sum + 2))))
          (g₀_r - 1) (c₂.sum + 2 - w13TopBit (3 * b2ChunkVal c₂ - 2 ^ (c₂.sum + 2)))
          (3 * V - 2 ^ (w13TopBit V + 2))
          (by omega) rfl hrem2.2.2.2.2 rfl hcat_r
        have hexp : g₀_r - 1 + w13TopBit (3 * V - 2 ^ (w13TopBit V + 2)) +
            (c₂.sum + 2 - w13TopBit (3 * b2ChunkVal c₂ - 2 ^ (c₂.sum + 2))) + 1 =
            g₀_r + w13TopBit V + gtop_r + 1 := by rw [htop_f, htopV_split, htopy1_split, htopy2, hgtr1]; omega
        rw [hexp, ← hsx_f] at hz_real
        refine ⟨_, hz_real, (z2Realizes_props hC2 hz_real).2.2.2, ?_, ?_⟩
        · have := (z2Realizes_props hC2 hz_real).2.2.1; omega
        · rw [hv_eq, hr1_eq, hr2_eq, hgt1]
          simpa [List.cons_append, List.append_assoc] using hr3

/-- Part B (`g₀ = 1, r = 1`) of unified soundness for `checkZ2Bot`. -/
private theorem checkZ2Bot_sound_B_r1 {Z_max C g₀ gtop g₀_r gtop_r V : ℕ} {v_gaps : List ℕ}
    {tree : RankBst} {upReg upFlip : Z2UpBst}
    (hC : 5 ≤ C)
    (hbots : z2AllFrom C (checkZ2Bot Z_max C tree upReg upFlip) (Z_max - 1) [] 1 1 0 1 = true)
    (hg0_pos : 1 ≤ g₀_r) (hg0_cap : min g₀_r C = g₀)
    (hgt_pos : 1 ≤ gtop_r) (hgt_cap : min gtop_r C = gtop)
    (hV : B2Realizes C v_gaps V)
    (hs : ∀ g ∈ g₀ :: v_gaps ++ [gtop], 1 ≤ g ∧ g ≤ C)
    (hlen : (g₀ :: v_gaps ++ [gtop]).length - 1 ≤ Z_max)
    (hsx_gt1 : 1 < syracuseStep (2 ^ (g₀_r + w13TopBit V + gtop_r + 1) - 1 - 2 ^ g₀_r * V))
    (hz_sx : w13ZeroBits (syracuseStep (2 ^ (g₀_r + w13TopBit V + gtop_r + 1) - 1 - 2 ^ g₀_r * V)) ≤ Z_max)
    (hg0_not_ge2 : ¬ 2 ≤ g₀) (h0 : (b2SplitFirst C v_gaps).2 = none) :
    ∃ s', Z2Realizes C s' (syracuseStep (2 ^ (g₀_r + w13TopBit V + gtop_r + 1) - 1 - 2 ^ g₀_r * V)) ∧
      (∀ g ∈ s', 1 ≤ g ∧ g ≤ C) ∧ s'.length - 1 ≤ Z_max ∧
      tree.get (keyZ2 C s') < tree.get (keyZ2 C (g₀ :: v_gaps ++ [gtop])) := by
    have hC2 : 2 ≤ C := by omega
    have hv_valid : ∀ g ∈ v_gaps, 1 ≤ g ∧ g ≤ C := by
      intro g hg
      have hm : g ∈ g₀ :: v_gaps ++ [gtop] := List.mem_cons_of_mem _ (List.mem_append_left _ hg)
      exact hs g hm
    have hv_len : v_gaps.length + 1 ≤ Z_max := by simp at hlen; omega
    have hg0_bounds : 1 ≤ g₀ ∧ g₀ ≤ C := by subst hg0_cap; exact ⟨Nat.le_min.mpr ⟨hg0_pos, by omega⟩, Nat.min_le_right _ _⟩
    have hgt_bounds : 1 ≤ gtop ∧ gtop ≤ C := by subst hgt_cap; exact ⟨Nat.le_min.mpr ⟨hgt_pos, by omega⟩, Nat.min_le_right _ _⟩
    obtain ⟨hV_odd, hV_pos, hV_pop, _⟩ := b2Realizes_props hV
    have hsp0 := b2SplitFirst_spec hv_valid
    dsimp only at hsp0
    have hg0_eq : g₀ = 1 := by omega
    have hg0_r_eq : g₀_r = 1 := by omega
    subst hg0_r_eq
    have hz_sx' : w13ZeroBits (syracuseStep (2 ^ (1 + w13TopBit V + gtop_r + 1) - 1 - 2 * V)) ≤ Z_max := by
      simpa [pow_one] using hz_sx
    obtain ⟨hw_lt, hsx_eq, hnoflip, hflip⟩ := z2_step_g0_one hgt_pos hV_pos hV_odd (by simpa using hsx_gt1)
    -- B, r = 1: v_gaps = c₀!
    rw [h0] at hsp0
    set c₀ := (b2SplitFirst C v_gaps).1
    have hv_eq : v_gaps = c₀ := hsp0.2
    rw [hv_eq] at hV hv_len
    have hV_eq : V = b2ChunkVal c₀ := b2Realizes_no_cap hsp0.1 hV
    have htopV : w13TopBit V = c₀.sum := by rw [hV_eq]; exact b2ChunkVal_topBit c₀ (fun g hg => (hsp0.1 g hg).1)
    have hcb := z2AllChunks_sound hsp0.1 (by omega) hbots
    unfold checkZ2Bot at hcb; simp only [Bool.and_eq_true] at hcb
    have hB1 := hcb.1.1.1.2
    by_cases hgt_lt : gtop < C
    · -- B, r = 1, gtop < C: EXACT integer check!
      have hgtr_eq : gtop_r = gtop := by omega
      have hB1e := checkRange_sound hB1.1 hgt_bounds.1 (by omega)
      have hx_eq : 2 ^ (1 + w13TopBit V + gtop_r + 1) - 1 - 2 ^ 1 * V =
          2 ^ (1 + c₀.sum + gtop + 1) - 1 - 2 * b2ChunkVal c₀ := by rw [htopV, hgtr_eq, hV_eq, pow_one]
      rw [← hx_eq] at hB1e
      have hnot : (decide (syracuseStep (2 ^ (1 + w13TopBit V + gtop_r + 1) - 1 - 2 ^ 1 * V) ≤ 1) ||
          decide (Z_max < w13ZeroBits (syracuseStep (2 ^ (1 + w13TopBit V + gtop_r + 1) - 1 - 2 ^ 1 * V)))) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
        exact ⟨by omega, by omega⟩
      simp only [hnot, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hB1e
      obtain ⟨hr', hg'⟩ := z2GapsOf_sound hC2 (syracuseStep_mod_two _) hsx_gt1
      refine ⟨_, hr', hg', ?_, ?_⟩
      · have := (z2Realizes_props hC2 hr').2.2.1; omega
      · rwa [hv_eq, hg0_eq]
    · -- B, r = 1, gtop = C: isolated NO-flip!
      have hgt_eq : gtop = C := by omega
      have hgtr_ge : C ≤ gtop_r := by omega
      have h3V1_lt : 3 * V + 1 ≤ 2 ^ (w13TopBit V + gtop_r + 1) := by
        obtain ⟨_, hVhi⟩ := w13TopBit_bounds hV_pos
        have : 3 * V + 1 < 2 ^ (w13TopBit V + 3) := by
          have : 2 ^ (w13TopBit V + 3) = 4 * 2 ^ (w13TopBit V + 1) := by
            rw [show w13TopBit V + 3 = (w13TopBit V + 1) + 2 by omega, pow_add]; ring
          omega
        have : 2 ^ (w13TopBit V + 3) ≤ 2 ^ (w13TopBit V + gtop_r + 1) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        omega
      obtain ⟨hsV_le, hsx_nf, hz_nf⟩ := hnoflip h3V1_lt
      have hB1c := hB1.2
      have h3_bounds : c₀.sum + 1 ≤ w13TopBit (3 * b2ChunkVal c₀ + 1) ∧ w13TopBit (3 * b2ChunkVal c₀ + 1) ≤ c₀.sum + 2 := by
        obtain ⟨hlo, hhi⟩ := w13TopBit_bounds (b2ChunkVal_pos c₀)
        rw [b2ChunkVal_topBit c₀ (fun g hg => (hsp0.1 g hg).1)] at hlo hhi
        have h1 : 2 ^ (c₀.sum + 1) ≤ 3 * b2ChunkVal c₀ + 1 := by rw [pow_succ']; omega
        have h2 : 3 * b2ChunkVal c₀ + 1 < 2 ^ (c₀.sum + 3) := by
          have : 2 ^ (c₀.sum + 3) = 4 * 2 ^ (c₀.sum + 1) := by
            rw [show c₀.sum + 3 = (c₀.sum + 1) + 2 by omega, pow_add]; ring
          omega
        obtain ⟨hl3, hh3⟩ := w13TopBit_bounds (show 0 < 3 * b2ChunkVal c₀ + 1 by omega)
        constructor
        · by_contra hlt; have : 2 ^ (w13TopBit (3 * b2ChunkVal c₀ + 1) + 1) ≤ 2 ^ (c₀.sum + 1) := Nat.pow_le_pow_right (by decide) (by omega); omega
        · by_contra hgt'; have : 2 ^ (c₀.sum + 3) ≤ 2 ^ w13TopBit (3 * b2ChunkVal c₀ + 1) := Nat.pow_le_pow_right (by decide) (by omega); omega
      set s0 := syracuseStep (b2ChunkVal c₀)
      set w0 := syracuseVal (b2ChunkVal c₀)
      have htop_s0 : w13TopBit (3 * b2ChunkVal c₀ + 1) = w0 + w13TopBit s0 := by
        rw [← syracuseVal_mul_syracuseStep (b2ChunkVal c₀), w13TopBit_mul_two_pow (syracuseStep_pos _)]
      by_cases hs0_1 : s0 = 1
      · simp only [hs0_1, ↓reduceIte] at hB1c
        have htop0 : w13TopBit s0 = 0 := by rw [hs0_1]; exact w13TopBit_le_one le_rfl
        have hLw_ge : C + 1 - (w13TopBit (3 * b2ChunkVal c₀ + 1) - c₀.sum) ≤ 1 + w13TopBit V + gtop_r - syracuseVal V := by
          rw [hV_eq] at *; omega
        have hrank := checkRange_sound hB1c
          (Nat.le_min.mpr ⟨hLw_ge, by omega⟩) (Nat.min_le_right _ _)
        rw [decide_eq_true_eq] at hrank
        have hz_real := Z2Realizes.withZeros (C := C)
          (min (1 + w13TopBit V + gtop_r - syracuseVal V) C) (min 1 C) []
          (1 + w13TopBit V + gtop_r - syracuseVal V) 1 1 (by omega) rfl le_rfl rfl B2Realizes.single
        have hsx_1 : syracuseStep (2 ^ (1 + w13TopBit V + gtop_r + 1) - 1 - 2 ^ 1 * V) =
            2 ^ (1 + w13TopBit V + gtop_r - syracuseVal V + w13TopBit 1 + 1 + 1) - 1 -
            2 ^ (1 + w13TopBit V + gtop_r - syracuseVal V) * 1 := by
          have hsV1 : syracuseStep V = 1 := by rw [hV_eq]; exact hs0_1
          simpa [pow_one, hsV1, w13TopBit_le_one le_rfl] using hsx_nf
        rw [← hsx_1] at hz_real
        have h1C : min 1 C = 1 := Nat.min_eq_left (by omega)
        rw [h1C] at hz_real
        refine ⟨_, hz_real, (z2Realizes_props hC2 hz_real).2.2.2, by simp; omega, ?_⟩
        simpa [hv_eq, hg0_eq, hgt_eq] using hrank
      · have hs0_gt : 1 < s0 := by have := syracuseStep_pos (b2ChunkVal c₀); omega
        set a0 := twoVal (s0 - 1); set V0 := stripTwos (s0 - 1)
        have hmul0 : 2 ^ a0 * V0 = s0 - 1 := twoVal_mul_stripTwos (s0 - 1)
        have hV0_pos : 0 < V0 := stripTwos_pos (by omega)
        have hV0_odd : V0 % 2 = 1 := stripTwos_mod_two (by omega)
        have hpop0 : w13Popcount (s0 - 1) = w13Popcount V0 := by
          rw [← hmul0, w13Popcount_mul_two_pow]
        have hz_sx_pop : w13Popcount V0 + 1 ≤ Z_max := by
          have hz_nf' : w13ZeroBits (syracuseStep (2 ^ (1 + w13TopBit V + gtop_r + 1) - 1 - 2 ^ 1 * V)) =
              w13Popcount (syracuseStep V - 1) + 1 := by simpa [pow_one] using hz_nf
          rw [hz_nf', hV_eq] at hz_sx; exact hpop0 ▸ hz_sx
        simp only [hs0_1, ↓reduceIte, show ¬ Z_max < w13Popcount V0 + 1 by omega] at hB1c
        have htop_s0_sub : w13TopBit (s0 - 1) = w13TopBit s0 := by
          obtain ⟨hlo, hhi⟩ := w13TopBit_bounds (show 0 < s0 by exact syracuseStep_pos _)
          have hts_pos : 1 ≤ w13TopBit s0 := by
            by_contra h0; have : w13TopBit s0 = 0 := by omega
            rw [this] at hhi; omega
          have hne_pow : s0 ≠ 2 ^ w13TopBit s0 := by
            intro heq; obtain ⟨t', ht'⟩ := Nat.exists_eq_add_of_le hts_pos
            have hs0_odd : s0 % 2 = 1 := syracuseStep_mod_two (b2ChunkVal c₀)
            rw [ht', pow_add, pow_one] at heq; omega
          exact w13TopBit_eq_of_bounds (by omega) (by omega)
        have htop_V0 : w13TopBit s0 = a0 + w13TopBit V0 := by
          rw [← htop_s0_sub, ← hmul0, w13TopBit_mul_two_pow hV0_pos]
        have ha0_pos : 1 ≤ a0 := by
          have hev : (s0 - 1) % 2 = 0 := by have := syracuseStep_mod_two (b2ChunkVal c₀); omega
          dsimp only [a0]; rw [twoVal_even (by omega) hev]; omega
        have hV0_r := (b2GapsOf_sound (C := C) (by omega) hV0_pos hV0_odd).1
        have ha0_le_exp : a0 ≤ 1 + c₀.sum + gtop_r - w0 := by omega
        have hV0_lt : V0 < 2 ^ (1 + c₀.sum + gtop_r - w0 - a0) := by
          have h1 : 2 ^ a0 * V0 < 2 ^ a0 * 2 ^ (1 + c₀.sum + gtop_r - w0 - a0) := by
            rw [hmul0, ← pow_add, Nat.add_sub_of_le ha0_le_exp]
            have : syracuseStep V ≤ 2 ^ (1 + w13TopBit V + gtop_r - syracuseVal V) := hsV_le
            rw [htopV, hV_eq] at this
            change s0 ≤ 2 ^ (1 + c₀.sum + gtop_r - w0) at this; omega
          exact Nat.lt_of_mul_lt_mul_left h1
        -- Direct b2Realizes_concat without Nat.sub on t_in!
        set g_ex := gtop_r + 1 - (w13TopBit (3 * b2ChunkVal c₀ + 1) - c₀.sum)
        have hgex_pos : 1 ≤ g_ex := by omega
        have hsum_ex : w13TopBit V0 + g_ex = 1 + w13TopBit V + gtop_r - syracuseVal V - a0 := by
          rw [htopV, hV_eq]; omega
        have hcat_ex := b2Realizes_concat hV0_r B2Realizes.single hgex_pos
        rw [mul_one, hsum_ex] at hcat_ex
        have htop_cat : w13TopBit (V0 + 2 ^ (1 + w13TopBit V + gtop_r - syracuseVal V - a0)) =
            1 + w13TopBit V + gtop_r - syracuseVal V - a0 := by
          have := w13TopBit_add_mul_two_pow (k := 1 + w13TopBit V + gtop_r - syracuseVal V - a0)
            (a := V0) (b := 1) (by rw [htopV, hV_eq]; exact hV0_lt) (by decide)
          simpa [w13TopBit_le_one le_rfl] using this
        have h1C : min 1 C = 1 := Nat.min_eq_left (by omega)
        have hz_real := Z2Realizes.withZeros (C := C) (min a0 C) 1
          (b2GapsOf C V0 ++ [min g_ex C]) a0 1
          (V0 + 2 ^ (1 + w13TopBit V + gtop_r - syracuseVal V - a0)) ha0_pos rfl le_rfl h1C hcat_ex
        have hfac_u : 2 ^ a0 * (V0 + 2 ^ (1 + w13TopBit V + gtop_r - syracuseVal V - a0)) =
            syracuseStep V - 1 + 2 ^ (1 + w13TopBit V + gtop_r - syracuseVal V) := by
          rw [mul_add, hmul0, ← pow_add, Nat.add_sub_of_le (by rw [htopV, hV_eq]; exact ha0_le_exp), hV_eq]
        have hexp : a0 + w13TopBit (V0 + 2 ^ (1 + w13TopBit V + gtop_r - syracuseVal V - a0)) + 1 + 1 =
            1 + w13TopBit V + gtop_r - syracuseVal V + 2 := by rw [htop_cat, htopV, hV_eq]; omega
        rw [hexp, hfac_u] at hz_real
        have hsx_nf' : syracuseStep (2 ^ (1 + w13TopBit V + gtop_r + 1) - 1 - 2 ^ 1 * V) =
            2 ^ (1 + w13TopBit V + gtop_r - syracuseVal V + 2) - 1 -
            (syracuseStep V - 1 + 2 ^ (1 + w13TopBit V + gtop_r - syracuseVal V)) := by
          simpa [pow_one] using hsx_nf
        rw [← hsx_nf'] at hz_real
        have hgex_lo : C + 1 - (w13TopBit (3 * b2ChunkVal c₀ + 1) - c₀.sum) ≤ min g_ex C :=
          Nat.le_min.mpr ⟨by dsimp only [g_ex]; omega, by omega⟩
        have hrank := checkRange_sound hB1c hgex_lo (Nat.min_le_right _ _)
        rw [decide_eq_true_eq] at hrank
        refine ⟨_, hz_real, (z2Realizes_props hC2 hz_real).2.2.2, ?_, ?_⟩
        · have := (z2Realizes_props hC2 hz_real).2.2.1; omega
        · rw [hv_eq, hg0_eq, hgt_eq]
          simpa [List.cons_append, List.append_assoc] using hrank

/-- Standalone NO-flip finalizer for Part B (`g₀ = 1, r ≥ 2`). -/
private theorem z2_B_finalize_nf {Z_max C g₀ gtop gtop_r V gr0 y1 : ℕ}
    {v_gaps c₀ r1 : List ℕ} {tree : RankBst}
    (hC : 5 ≤ C) (hg0_eq : g₀ = 1) (hgt_pos : 1 ≤ gtop_r) (hgt_cap : min gtop_r C = gtop)
    (hV_pos : 0 < V) (hV_odd : V % 2 = 1) (hsp0_c : ∀ g ∈ c₀, 1 ≤ g ∧ g < C)
    (hsx_gt1 : 1 < syracuseStep (2 ^ (1 + w13TopBit V + gtop_r + 1) - 1 - 2 ^ 1 * V))
    (hz_sx : w13ZeroBits (syracuseStep (2 ^ (1 + w13TopBit V + gtop_r + 1) - 1 - 2 ^ 1 * V)) ≤ Z_max)
    (hgr0_C : C ≤ gr0) (hy1 : B2Realizes C r1 y1)
    (hV_split : V = b2ChunkVal c₀ + 2 ^ (c₀.sum + gr0) * y1)
    (htopV_split : w13TopBit V = c₀.sum + gr0 + w13TopBit y1)
    (hw_eq : syracuseVal V = syracuseVal (b2ChunkVal c₀))
    (hsV_eq : syracuseStep V = syracuseStep (b2ChunkVal c₀) + 2 ^ (c₀.sum + gr0 - syracuseVal (b2ChunkVal c₀)) * (3 * y1))
    (hδ0 : w13TopBit (3 * b2ChunkVal c₀ + 1) - c₀.sum ≤ 2)
    (hcat1 : ∀ (r' : List ℕ) (m : ℕ), B2Realizes C r' m →
      (syracuseStep (b2ChunkVal c₀) = 1 →
        ∃ ng0, C - (w13TopBit (3 * b2ChunkVal c₀ + 1) - c₀.sum) ≤ ng0 ∧ ng0 ≤ C ∧
          c₀.sum + gr0 - syracuseVal (b2ChunkVal c₀) ≥ C - (w13TopBit (3 * b2ChunkVal c₀ + 1) - c₀.sum) ∧
          min (c₀.sum + gr0 - syracuseVal (b2ChunkVal c₀)) C = ng0 ∧
          syracuseStep (b2ChunkVal c₀) - 1 + 2 ^ (c₀.sum + gr0 - syracuseVal (b2ChunkVal c₀)) * m =
            2 ^ (c₀.sum + gr0 - syracuseVal (b2ChunkVal c₀)) * m) ∧
      (1 < syracuseStep (b2ChunkVal c₀) →
        ∃ ng1, C - (w13TopBit (3 * b2ChunkVal c₀ + 1) - c₀.sum) ≤ ng1 ∧ ng1 ≤ C ∧
          B2Realizes C (b2GapsOf C (stripTwos (syracuseStep (b2ChunkVal c₀) - 1)) ++ ng1 :: r')
            (stripTwos (syracuseStep (b2ChunkVal c₀) - 1) +
              2 ^ (c₀.sum + gr0 - syracuseVal (b2ChunkVal c₀) - twoVal (syracuseStep (b2ChunkVal c₀) - 1)) * m) ∧
          syracuseStep (b2ChunkVal c₀) - 1 + 2 ^ (c₀.sum + gr0 - syracuseVal (b2ChunkVal c₀)) * m =
            2 ^ twoVal (syracuseStep (b2ChunkVal c₀) - 1) *
              (stripTwos (syracuseStep (b2ChunkVal c₀) - 1) +
                2 ^ (c₀.sum + gr0 - syracuseVal (b2ChunkVal c₀) - twoVal (syracuseStep (b2ChunkVal c₀) - 1)) * m)))
    (up_gaps : List ℕ) (t_last A_last : ℕ)
    (hy_lt : 3 * y1 < 2 ^ (w13TopBit y1 + gtop_r + 1))
    (hup_r : B2Realizes C up_gaps (3 * y1))
    (hδ_last : w13TopBit (3 * y1) - w13TopBit y1 = w13TopBit (3 * A_last) - t_last)
    (h3lo : t_last + 1 ≤ w13TopBit (3 * A_last)) (h3hi : w13TopBit (3 * A_last) ≤ t_last + 2)
    (hck1 : syracuseStep (b2ChunkVal c₀) = 1 → checkRange (C - (w13TopBit (3 * b2ChunkVal c₀ + 1) - c₀.sum)) C (fun ng0 =>
      checkRange (if gtop < C then min (gtop + 1 - (w13TopBit (3 * A_last) - t_last)) C else C + 1 - (w13TopBit (3 * A_last) - t_last))
        (if gtop < C then min (gtop + 1 - (w13TopBit (3 * A_last) - t_last)) C else C)
        (fun ne => decide (tree.get (keyZ2 C (ng0 :: up_gaps ++ [ne, 1])) < tree.get (keyZ2 C (1 :: v_gaps ++ [gtop]))))) = true)
    (hck2 : 1 < syracuseStep (b2ChunkVal c₀) → checkRange (C - (w13TopBit (3 * b2ChunkVal c₀ + 1) - c₀.sum)) C (fun ng1 =>
      checkRange (if gtop < C then min (gtop + 1 - (w13TopBit (3 * A_last) - t_last)) C else C + 1 - (w13TopBit (3 * A_last) - t_last))
        (if gtop < C then min (gtop + 1 - (w13TopBit (3 * A_last) - t_last)) C else C)
        (fun ne => decide (tree.get (keyZ2 C (min (twoVal (syracuseStep (b2ChunkVal c₀) - 1)) C ::
          b2GapsOf C (stripTwos (syracuseStep (b2ChunkVal c₀) - 1)) ++ ng1 :: up_gaps ++ [ne, 1])) <
          tree.get (keyZ2 C (1 :: v_gaps ++ [gtop]))))) = true) :
    ∃ s', Z2Realizes C s' (syracuseStep (2 ^ (1 + w13TopBit V + gtop_r + 1) - 1 - 2 ^ 1 * V)) ∧
      (∀ g ∈ s', 1 ≤ g ∧ g ≤ C) ∧ s'.length - 1 ≤ Z_max ∧
      tree.get (keyZ2 C s') < tree.get (keyZ2 C (g₀ :: v_gaps ++ [gtop])) := by
  have hC2 : 2 ≤ C := by omega
  set A₀ := b2ChunkVal c₀
  set s0 := syracuseStep A₀
  set w0 := syracuseVal A₀
  have hs0_odd := syracuseStep_mod_two A₀
  have hs0_pos := syracuseStep_pos A₀
  have h3A01_lt : 3 * A₀ + 1 < 2 ^ (c₀.sum + gr0) := by
    obtain ⟨_, hhi⟩ := w13TopBit_bounds (b2ChunkVal_pos c₀)
    rw [b2ChunkVal_topBit c₀ (fun g hg => (hsp0_c g hg).1)] at hhi
    have : 2 ^ (c₀.sum + 3) = 4 * 2 ^ (c₀.sum + 1) := by
      rw [show c₀.sum + 3 = (c₀.sum + 1) + 2 by omega, pow_add]; ring
    have : 3 * A₀ + 1 < 2 ^ (c₀.sum + 3) := by omega
    exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega))
  have hw_le : w0 ≤ c₀.sum + gr0 := by
    have : w13TopBit (3 * A₀ + 1) = w0 + w13TopBit s0 := by
      rw [← syracuseVal_mul_syracuseStep A₀, w13TopBit_mul_two_pow hs0_pos]
    omega
  have hsA0_lt : s0 - 1 < 2 ^ (c₀.sum + gr0 - w0) := by
    have h1 : 2 ^ w0 * s0 < 2 ^ w0 * 2 ^ (c₀.sum + gr0 - w0) := by
      rw [syracuseVal_mul_syracuseStep A₀, ← pow_add, Nat.add_sub_of_le hw_le]; exact h3A01_lt
    have := Nat.lt_of_mul_lt_mul_left h1; omega
  obtain ⟨_, _, hnoflip, _⟩ := z2_step_g0_one hgt_pos hV_pos hV_odd (by simpa using hsx_gt1)
  have h3V1_le : 3 * V + 1 ≤ 2 ^ (w13TopBit V + gtop_r + 1) := by
    rw [htopV_split, hV_split,
        show c₀.sum + gr0 + w13TopBit y1 + gtop_r + 1 = (c₀.sum + gr0) + (w13TopBit y1 + gtop_r + 1) by omega,
        pow_add 2 (c₀.sum + gr0)]
    have h1 : 3 * y1 + 1 ≤ 2 ^ (w13TopBit y1 + gtop_r + 1) := by omega
    have h2 := Nat.mul_le_mul_left (2 ^ (c₀.sum + gr0)) h1
    rw [mul_add, mul_one] at h2
    calc 3 * (b2ChunkVal c₀ + 2 ^ (c₀.sum + gr0) * y1) + 1
        = (3 * b2ChunkVal c₀ + 1) + 2 ^ (c₀.sum + gr0) * (3 * y1) := by ring
      _ ≤ 2 ^ (c₀.sum + gr0) + 2 ^ (c₀.sum + gr0) * (3 * y1) := Nat.add_le_add_right (le_of_lt h3A01_lt) _
      _ ≤ _ := by rw [add_comm]; exact h2
  obtain ⟨hsV_le, hsx_nf, hz_nf⟩ := hnoflip h3V1_le
  have hsx_nf' : syracuseStep (2 ^ (1 + w13TopBit V + gtop_r + 1) - 1 - 2 ^ 1 * V) =
      2 ^ (1 + w13TopBit V + gtop_r - w0 + 2) - 1 -
      (syracuseStep V - 1 + 2 ^ (1 + w13TopBit V + gtop_r - w0)) := by
    simpa [pow_one, hw_eq] using hsx_nf
  have htop_sV_sub : w13TopBit (syracuseStep V - 1) = c₀.sum + gr0 - w0 + w13TopBit (3 * y1) := by
    have hsub : syracuseStep V - 1 = (s0 - 1) + 2 ^ (c₀.sum + gr0 - w0) * (3 * y1) := by omega
    rw [hsub]; exact w13TopBit_add_mul_two_pow hsA0_lt (by have := (b2Realizes_props hy1).2.1; omega)
  have htop_3y1_lt : w13TopBit (3 * y1) < w13TopBit y1 + gtop_r + 1 := by
    obtain ⟨hlo3, _⟩ := w13TopBit_bounds (show 0 < 3 * y1 by have := (b2Realizes_props hy1).2.1; omega)
    by_contra hge
    have : 2 ^ (w13TopBit y1 + gtop_r + 1) ≤ 2 ^ w13TopBit (3 * y1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  set δL := w13TopBit (3 * A_last) - t_last
  set g_ex := gtop_r + 1 - δL
  have hgex_pos : 1 ≤ g_ex := by omega
  have hne_lo : (if gtop < C then min (gtop + 1 - δL) C else C + 1 - δL) ≤ min g_ex C := by
    split_ifs with hlt
    · dsimp only [g_ex]; rw [eq_of_min_eq_of_lt hgt_cap hlt]
    · have hgeC := le_of_min_eq_of_not_lt hgt_cap hlt
      exact Nat.le_min.mpr ⟨by dsimp only [g_ex]; exact Nat.sub_le_sub_right (Nat.add_le_add_right hgeC 1) _,
        by dsimp only [δL]; omega⟩
  have hne_hi : min g_ex C ≤ (if gtop < C then min (gtop + 1 - δL) C else C) := by
    split_ifs with hlt
    · dsimp only [g_ex]; rw [eq_of_min_eq_of_lt hgt_cap hlt]
    · exact Nat.min_le_right _ _
  have h1C : min 1 C = 1 := Nat.min_eq_left (by omega)
  have hsub_eq : syracuseStep V - 1 = s0 - 1 + 2 ^ (c₀.sum + gr0 - w0) * (3 * y1) := by omega
  by_cases hs0_1 : s0 = 1
  · obtain ⟨ng0, hng0_lo, hng0_hi, _, hng0_eq, hmul_eq⟩ := (hcat1 up_gaps (3 * y1) hup_r).1 hs0_1
    have hsum_ex : w13TopBit (3 * y1) + g_ex = 1 + w13TopBit y1 + gtop_r := by dsimp only [g_ex, δL] at *; omega
    have hcat_ex := b2Realizes_concat hup_r B2Realizes.single hgex_pos
    rw [mul_one, hsum_ex] at hcat_ex
    have htop_cat : w13TopBit (3 * y1 + 2 ^ (1 + w13TopBit y1 + gtop_r)) = 1 + w13TopBit y1 + gtop_r := by
      have := w13TopBit_add_mul_two_pow (k := 1 + w13TopBit y1 + gtop_r) (a := 3 * y1) (b := 1)
        (by convert hy_lt using 2; omega) (by decide)
      simpa [w13TopBit_le_one le_rfl] using this
    have hz_real := Z2Realizes.withZeros (C := C) ng0 1 (up_gaps ++ [min g_ex C])
      (c₀.sum + gr0 - w0) 1 (3 * y1 + 2 ^ (1 + w13TopBit y1 + gtop_r))
      (by omega) hng0_eq le_rfl h1C hcat_ex
    have hexp : c₀.sum + gr0 - w0 + w13TopBit (3 * y1 + 2 ^ (1 + w13TopBit y1 + gtop_r)) + 1 + 1 =
        1 + w13TopBit V + gtop_r - w0 + 2 := by rw [htop_cat, htopV_split]; omega
    have hfac_u : 2 ^ (c₀.sum + gr0 - w0) * (3 * y1 + 2 ^ (1 + w13TopBit y1 + gtop_r)) =
        syracuseStep V - 1 + 2 ^ (1 + w13TopBit V + gtop_r - w0) := by
      rw [mul_add, ← hmul_eq, ← hsub_eq, ← pow_add]; congr 2; rw [htopV_split]; omega
    rw [hexp, hfac_u, ← hsx_nf'] at hz_real
    have hr1 := checkRange_sound (hck1 hs0_1) hng0_lo hng0_hi
    have hr2 := checkRange_sound hr1 hne_lo hne_hi
    rw [decide_eq_true_eq] at hr2
    refine ⟨_, hz_real, (z2Realizes_props hC2 hz_real).2.2.2, ?_, ?_⟩
    · have := (z2Realizes_props hC2 hz_real).2.2.1; omega
    · rw [hg0_eq]; simpa [List.cons_append, List.append_assoc] using hr2
  · have hs0_gt : 1 < s0 := by omega
    obtain ⟨ng1, hng1_lo, hng1_hi, hcat_m, hdecomp⟩ := (hcat1 up_gaps (3 * y1) hup_r).2 hs0_gt
    set a0 := twoVal (s0 - 1); set V0 := stripTwos (s0 - 1)
    set W_mid := V0 + 2 ^ (c₀.sum + gr0 - w0 - a0) * (3 * y1)
    have ha0_pos : 1 ≤ a0 := by
      have hev : (s0 - 1) % 2 = 0 := by omega
      dsimp only [a0]; rw [twoVal_even (by omega) hev]; omega
    have ha0_le : a0 ≤ c₀.sum + gr0 - w0 := by
      have hmul0 : 2 ^ a0 * V0 = s0 - 1 := twoVal_mul_stripTwos (s0 - 1)
      have hV0p : 1 ≤ V0 := stripTwos_pos (show 0 < s0 - 1 by omega)
      have h2a_le : 2 ^ a0 ≤ s0 - 1 := by
        have := Nat.mul_le_mul_left (2 ^ a0) hV0p; rw [mul_one, hmul0] at this; exact this
      by_contra hgt'
      have : 2 ^ (c₀.sum + gr0 - w0) ≤ 2 ^ a0 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have htop_Wmid : w13TopBit W_mid = c₀.sum + gr0 - w0 - a0 + w13TopBit (3 * y1) := by
      have h1 := w13TopBit_mul_two_pow (k := a0) (n := W_mid) (by have := stripTwos_pos (show 0 < s0 - 1 by omega); omega)
      rw [← hdecomp, ← hsub_eq, htop_sV_sub] at h1; omega
    have hWmid_lt : W_mid < 2 ^ (1 + w13TopBit V + gtop_r - w0 - a0) := by
      have h1 : 2 ^ a0 * W_mid < 2 ^ a0 * 2 ^ (1 + w13TopBit V + gtop_r - w0 - a0) := by
        rw [← hdecomp, ← hsub_eq, ← pow_add, Nat.add_sub_of_le (by rw [htopV_split]; omega)]
        rw [hw_eq] at hsV_le; omega
      exact Nat.lt_of_mul_lt_mul_left h1
    have hsum_ex : w13TopBit W_mid + g_ex = 1 + w13TopBit V + gtop_r - w0 - a0 := by
      have haux1 : ∀ (t t3 d g : ℕ), t3 - t = d → 1 ≤ d → t3 < t + g + 1 → t3 + (g + 1 - d) = 1 + t + g := by
        intros; omega
      have haux2 : ∀ (x y w a g : ℕ), w ≤ x → a ≤ x - w → x - w - a + (1 + y + g) = 1 + (x + y) + g - w - a := by
        intros; omega
      have hδlo : 1 ≤ δL := by dsimp only [δL]; exact Nat.le_sub_of_add_le (by rw [add_comm]; exact h3lo)
      have h1 : w13TopBit (3 * y1) + g_ex = 1 + w13TopBit y1 + gtop_r :=
        haux1 (w13TopBit y1) (w13TopBit (3 * y1)) δL gtop_r hδ_last hδlo htop_3y1_lt
      rw [htop_Wmid, htopV_split, add_assoc, h1]
      exact haux2 (c₀.sum + gr0) (w13TopBit y1) w0 a0 gtop_r hw_le ha0_le
    have hcat_ex := b2Realizes_concat hcat_m B2Realizes.single hgex_pos
    rw [mul_one, hsum_ex] at hcat_ex
    have htop_cat : w13TopBit (W_mid + 2 ^ (1 + w13TopBit V + gtop_r - w0 - a0)) =
        1 + w13TopBit V + gtop_r - w0 - a0 := by
      have := w13TopBit_add_mul_two_pow (k := 1 + w13TopBit V + gtop_r - w0 - a0)
        (a := W_mid) (b := 1) hWmid_lt (by decide)
      simpa [w13TopBit_le_one le_rfl] using this
    have hz_real := Z2Realizes.withZeros (C := C) (min a0 C) 1
      ((b2GapsOf C V0 ++ ng1 :: up_gaps) ++ [min g_ex C]) a0 1
      (W_mid + 2 ^ (1 + w13TopBit V + gtop_r - w0 - a0)) ha0_pos rfl le_rfl h1C hcat_ex
    have hfac_u : 2 ^ a0 * (W_mid + 2 ^ (1 + w13TopBit V + gtop_r - w0 - a0)) =
        syracuseStep V - 1 + 2 ^ (1 + w13TopBit V + gtop_r - w0) := by
      rw [mul_add, ← hdecomp, ← hsub_eq, ← pow_add, Nat.add_sub_of_le (by rw [htopV_split]; omega)]
    have hexp : a0 + w13TopBit (W_mid + 2 ^ (1 + w13TopBit V + gtop_r - w0 - a0)) + 1 + 1 =
        1 + w13TopBit V + gtop_r - w0 + 2 := by rw [htop_cat, htopV_split]; omega
    rw [hexp, hfac_u, ← hsx_nf'] at hz_real
    have hr1 := checkRange_sound (hck2 hs0_gt) hng1_lo hng1_hi
    have hr2 := checkRange_sound hr1 hne_lo hne_hi
    rw [decide_eq_true_eq] at hr2
    refine ⟨_, hz_real, (z2Realizes_props hC2 hz_real).2.2.2, ?_, ?_⟩
    · have := (z2Realizes_props hC2 hz_real).2.2.1; omega
    · rw [hg0_eq]; simpa [List.cons_append, List.append_assoc] using hr2

/-- Standalone TOP-flip finalizer for Part B (`g₀ = 1, r ≥ 2`). -/
private theorem z2_B_finalize_flip {Z_max C g₀ gtop gtop_r V gr0 y1 : ℕ}
    {v_gaps c₀ r1 : List ℕ} {tree : RankBst}
    (hC : 5 ≤ C) (hg0_eq : g₀ = 1) (hgt_pos : 1 ≤ gtop_r) (hgt_cap : min gtop_r C = gtop)
    (hV_pos : 0 < V) (hV_odd : V % 2 = 1) (hsp0_c : ∀ g ∈ c₀, 1 ≤ g ∧ g < C)
    (hsx_gt1 : 1 < syracuseStep (2 ^ (1 + w13TopBit V + gtop_r + 1) - 1 - 2 ^ 1 * V))
    (hz_sx : w13ZeroBits (syracuseStep (2 ^ (1 + w13TopBit V + gtop_r + 1) - 1 - 2 ^ 1 * V)) ≤ Z_max)
    (hgr0_C : C ≤ gr0) (hy1 : B2Realizes C r1 y1)
    (hV_split : V = b2ChunkVal c₀ + 2 ^ (c₀.sum + gr0) * y1)
    (htopV_split : w13TopBit V = c₀.sum + gr0 + w13TopBit y1)
    (hw_eq : syracuseVal V = syracuseVal (b2ChunkVal c₀))
    (hsV_eq : syracuseStep V = syracuseStep (b2ChunkVal c₀) + 2 ^ (c₀.sum + gr0 - syracuseVal (b2ChunkVal c₀)) * (3 * y1))
    (hδ0 : w13TopBit (3 * b2ChunkVal c₀ + 1) - c₀.sum ≤ 2)
    (hcat1 : ∀ (r' : List ℕ) (m : ℕ), B2Realizes C r' m →
      (syracuseStep (b2ChunkVal c₀) = 1 →
        ∃ ng0, C - (w13TopBit (3 * b2ChunkVal c₀ + 1) - c₀.sum) ≤ ng0 ∧ ng0 ≤ C ∧
          c₀.sum + gr0 - syracuseVal (b2ChunkVal c₀) ≥ C - (w13TopBit (3 * b2ChunkVal c₀ + 1) - c₀.sum) ∧
          min (c₀.sum + gr0 - syracuseVal (b2ChunkVal c₀)) C = ng0 ∧
          syracuseStep (b2ChunkVal c₀) - 1 + 2 ^ (c₀.sum + gr0 - syracuseVal (b2ChunkVal c₀)) * m =
            2 ^ (c₀.sum + gr0 - syracuseVal (b2ChunkVal c₀)) * m) ∧
      (1 < syracuseStep (b2ChunkVal c₀) →
        ∃ ng1, C - (w13TopBit (3 * b2ChunkVal c₀ + 1) - c₀.sum) ≤ ng1 ∧ ng1 ≤ C ∧
          B2Realizes C (b2GapsOf C (stripTwos (syracuseStep (b2ChunkVal c₀) - 1)) ++ ng1 :: r')
            (stripTwos (syracuseStep (b2ChunkVal c₀) - 1) +
              2 ^ (c₀.sum + gr0 - syracuseVal (b2ChunkVal c₀) - twoVal (syracuseStep (b2ChunkVal c₀) - 1)) * m) ∧
          syracuseStep (b2ChunkVal c₀) - 1 + 2 ^ (c₀.sum + gr0 - syracuseVal (b2ChunkVal c₀)) * m =
            2 ^ twoVal (syracuseStep (b2ChunkVal c₀) - 1) *
              (stripTwos (syracuseStep (b2ChunkVal c₀) - 1) +
                2 ^ (c₀.sum + gr0 - syracuseVal (b2ChunkVal c₀) - twoVal (syracuseStep (b2ChunkVal c₀) - 1)) * m)))
    (up_gaps : List ℕ) (t_last A_last : ℕ)
    (hgt1 : gtop = 1) (hthr_y1 : 2 ^ (w13TopBit y1 + 2) ≤ 3 * y1)
    (hup_r : B2Realizes C up_gaps (3 * y1 - 2 ^ (w13TopBit y1 + 2)))
    (htop_eq : w13TopBit y1 + 2 - w13TopBit (3 * y1 - 2 ^ (w13TopBit y1 + 2)) =
      t_last + 2 - w13TopBit (3 * A_last - 2 ^ (t_last + 2)))
    (hngtop_pos : 1 ≤ t_last + 2 - w13TopBit (3 * A_last - 2 ^ (t_last + 2)))
    (hrem_pos : 0 < 3 * y1 - 2 ^ (w13TopBit y1 + 2))
    (hck1 : syracuseStep (b2ChunkVal c₀) = 1 → checkRange (C - (w13TopBit (3 * b2ChunkVal c₀ + 1) - c₀.sum)) C (fun ng0 =>
      decide (tree.get (keyZ2 C (ng0 :: up_gaps ++ [min (t_last + 2 - w13TopBit (3 * A_last - 2 ^ (t_last + 2))) C])) <
        tree.get (keyZ2 C (1 :: v_gaps ++ [1])))) = true)
    (hck2 : 1 < syracuseStep (b2ChunkVal c₀) → checkRange (C - (w13TopBit (3 * b2ChunkVal c₀ + 1) - c₀.sum)) C (fun ng1 =>
      decide (tree.get (keyZ2 C (min (twoVal (syracuseStep (b2ChunkVal c₀) - 1)) C ::
        b2GapsOf C (stripTwos (syracuseStep (b2ChunkVal c₀) - 1)) ++ ng1 :: up_gaps ++
        [min (t_last + 2 - w13TopBit (3 * A_last - 2 ^ (t_last + 2))) C])) <
        tree.get (keyZ2 C (1 :: v_gaps ++ [1])))) = true) :
    ∃ s', Z2Realizes C s' (syracuseStep (2 ^ (1 + w13TopBit V + gtop_r + 1) - 1 - 2 ^ 1 * V)) ∧
      (∀ g ∈ s', 1 ≤ g ∧ g ≤ C) ∧ s'.length - 1 ≤ Z_max ∧
      tree.get (keyZ2 C s') < tree.get (keyZ2 C (g₀ :: v_gaps ++ [gtop])) := by
  have hC2 : 2 ≤ C := by omega
  set A₀ := b2ChunkVal c₀
  set s0 := syracuseStep A₀
  set w0 := syracuseVal A₀
  have hs0_odd := syracuseStep_mod_two A₀
  have hs0_pos := syracuseStep_pos A₀
  have h3A01_lt : 3 * A₀ + 1 < 2 ^ (c₀.sum + gr0) := by
    obtain ⟨_, hhi⟩ := w13TopBit_bounds (b2ChunkVal_pos c₀)
    rw [b2ChunkVal_topBit c₀ (fun g hg => (hsp0_c g hg).1)] at hhi
    have : 2 ^ (c₀.sum + 3) = 4 * 2 ^ (c₀.sum + 1) := by
      rw [show c₀.sum + 3 = (c₀.sum + 1) + 2 by omega, pow_add]; ring
    have : 3 * A₀ + 1 < 2 ^ (c₀.sum + 3) := by omega
    exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega))
  have hw_le : w0 ≤ c₀.sum + gr0 := by
    have : w13TopBit (3 * A₀ + 1) = w0 + w13TopBit s0 := by
      rw [← syracuseVal_mul_syracuseStep A₀, w13TopBit_mul_two_pow hs0_pos]
    omega
  have hsA0_lt : s0 - 1 < 2 ^ (c₀.sum + gr0 - w0) := by
    have h1 : 2 ^ w0 * s0 < 2 ^ w0 * 2 ^ (c₀.sum + gr0 - w0) := by
      rw [syracuseVal_mul_syracuseStep A₀, ← pow_add, Nat.add_sub_of_le hw_le]; exact h3A01_lt
    have := Nat.lt_of_mul_lt_mul_left h1; omega
  obtain ⟨_, _, _, hflip⟩ := z2_step_g0_one hgt_pos hV_pos hV_odd (by simpa using hsx_gt1)
  have hgtr1 : gtop_r = 1 := by omega
  have h3V1_gt : 2 ^ (w13TopBit V + 2) < 3 * V + 1 := by
    rw [htopV_split, hV_split,
        show c₀.sum + gr0 + w13TopBit y1 + 2 = (c₀.sum + gr0) + (w13TopBit y1 + 2) by omega,
        pow_add 2 (c₀.sum + gr0)]
    have h2 := Nat.mul_le_mul_left (2 ^ (c₀.sum + gr0)) hthr_y1
    have hpos := b2ChunkVal_pos c₀
    have : 3 * (b2ChunkVal c₀ + 2 ^ (c₀.sum + gr0) * y1) + 1 = (3 * b2ChunkVal c₀ + 1) + 2 ^ (c₀.sum + gr0) * (3 * y1) := by ring
    rw [this]; exact lt_of_le_of_lt h2 (Nat.lt_add_of_pos_left (by omega))
  obtain ⟨_, _, hsx_f, _⟩ := hflip hgtr1 h3V1_gt
  have hsx_f' : syracuseStep (2 ^ (1 + w13TopBit V + gtop_r + 1) - 1 - 2 ^ 1 * V) =
      2 ^ (1 + w13TopBit V + gtop_r - w0 + 1) - 1 -
      (syracuseStep V - 1 - 2 ^ (1 + w13TopBit V + gtop_r - w0)) := by
    simpa [pow_one, hw_eq] using hsx_f
  have hsub_f : syracuseStep V - 1 - 2 ^ (1 + w13TopBit V + gtop_r - w0) =
      s0 - 1 + 2 ^ (c₀.sum + gr0 - w0) * (3 * y1 - 2 ^ (w13TopBit y1 + 2)) := by
    rw [hsV_eq, htopV_split, hgtr1,
        show 1 + (c₀.sum + gr0 + w13TopBit y1) + 1 - w0 = (c₀.sum + gr0 - w0) + (w13TopBit y1 + 2) by omega,
        pow_add 2 (c₀.sum + gr0 - w0), Nat.mul_sub]
    have hle := Nat.mul_le_mul_left (2 ^ (c₀.sum + gr0 - w0)) hthr_y1
    have h1 : s0 + 2 ^ (c₀.sum + gr0 - w0) * (3 * y1) - 1 = (s0 - 1) + 2 ^ (c₀.sum + gr0 - w0) * (3 * y1) := by omega
    rw [h1, Nat.add_sub_assoc hle]
  have hlt_rem : w13TopBit (3 * y1 - 2 ^ (w13TopBit y1 + 2)) < w13TopBit y1 + 2 := by
    have hy3_hi : 3 * y1 < 2 ^ (w13TopBit y1 + 3) := by
      obtain ⟨_, hhi⟩ := w13TopBit_bounds (b2Realizes_props hy1).2.1
      have : 2 ^ (w13TopBit y1 + 3) = 4 * 2 ^ (w13TopBit y1 + 1) := by
        rw [show w13TopBit y1 + 3 = (w13TopBit y1 + 1) + 2 by omega, pow_add]; ring
      omega
    have hrem_lt : 3 * y1 - 2 ^ (w13TopBit y1 + 2) < 2 ^ (w13TopBit y1 + 2) := by
      have : 2 ^ (w13TopBit y1 + 3) = 2 * 2 ^ (w13TopBit y1 + 2) := by
        rw [show w13TopBit y1 + 3 = (w13TopBit y1 + 2) + 1 by omega, pow_succ']
      omega
    obtain ⟨hlo, _⟩ := w13TopBit_bounds hrem_pos
    by_contra hge
    have : 2 ^ (w13TopBit y1 + 2) ≤ 2 ^ w13TopBit (3 * y1 - 2 ^ (w13TopBit y1 + 2)) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  set ngtop := t_last + 2 - w13TopBit (3 * A_last - 2 ^ (t_last + 2))
  by_cases hs0_1 : s0 = 1
  · obtain ⟨ng0, hng0_lo, hng0_hi, _, hng0_eq, hmul_eq⟩ :=
      (hcat1 up_gaps (3 * y1 - 2 ^ (w13TopBit y1 + 2)) hup_r).1 hs0_1
    have hz_real := Z2Realizes.withZeros (C := C) ng0 (min ngtop C) up_gaps
      (c₀.sum + gr0 - w0) ngtop (3 * y1 - 2 ^ (w13TopBit y1 + 2))
      (by omega) hng0_eq hngtop_pos rfl hup_r
    have hexp : c₀.sum + gr0 - w0 + w13TopBit (3 * y1 - 2 ^ (w13TopBit y1 + 2)) + ngtop + 1 =
        1 + w13TopBit V + gtop_r - w0 + 1 := by rw [htopV_split, hgtr1]; omega
    rw [hexp, ← hmul_eq, ← hsub_f, ← hsx_f'] at hz_real
    have hrank := checkRange_sound (hck1 hs0_1) hng0_lo hng0_hi
    rw [decide_eq_true_eq] at hrank
    refine ⟨_, hz_real, (z2Realizes_props hC2 hz_real).2.2.2, ?_, ?_⟩
    · have := (z2Realizes_props hC2 hz_real).2.2.1; omega
    · rwa [hg0_eq, hgt1]
  · have hs0_gt : 1 < s0 := by omega
    obtain ⟨ng1, hng1_lo, hng1_hi, hcat_m, hdecomp⟩ :=
      (hcat1 up_gaps (3 * y1 - 2 ^ (w13TopBit y1 + 2)) hup_r).2 hs0_gt
    set a0 := twoVal (s0 - 1); set V0 := stripTwos (s0 - 1)
    set W_mid := V0 + 2 ^ (c₀.sum + gr0 - w0 - a0) * (3 * y1 - 2 ^ (w13TopBit y1 + 2))
    have ha0_pos : 1 ≤ a0 := by
      have hev : (s0 - 1) % 2 = 0 := by omega
      dsimp only [a0]; rw [twoVal_even (by omega) hev]; omega
    have ha0_le : a0 ≤ c₀.sum + gr0 - w0 := by
      have hmul0 : 2 ^ a0 * V0 = s0 - 1 := twoVal_mul_stripTwos (s0 - 1)
      have hV0p : 1 ≤ V0 := stripTwos_pos (show 0 < s0 - 1 by omega)
      have h2a_le : 2 ^ a0 ≤ s0 - 1 := by
        have := Nat.mul_le_mul_left (2 ^ a0) hV0p; rw [mul_one, hmul0] at this; exact this
      by_contra hgt'
      have : 2 ^ (c₀.sum + gr0 - w0) ≤ 2 ^ a0 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have htop_Wmid : w13TopBit W_mid = c₀.sum + gr0 - w0 - a0 + w13TopBit (3 * y1 - 2 ^ (w13TopBit y1 + 2)) := by
      have h1 := w13TopBit_mul_two_pow (k := a0) (n := W_mid) (by have := stripTwos_pos (show 0 < s0 - 1 by omega); omega)
      rw [← hdecomp, w13TopBit_add_mul_two_pow hsA0_lt hrem_pos] at h1; omega
    have hz_real := Z2Realizes.withZeros (C := C) (min a0 C) (min ngtop C)
      (b2GapsOf C V0 ++ ng1 :: up_gaps) a0 ngtop W_mid ha0_pos rfl hngtop_pos rfl hcat_m
    have hexp : a0 + w13TopBit W_mid + ngtop + 1 = 1 + w13TopBit V + gtop_r - w0 + 1 := by
      rw [htop_Wmid, htopV_split, hgtr1]; omega
    rw [hexp, ← hdecomp, ← hsub_f, ← hsx_f'] at hz_real
    have hrank := checkRange_sound (hck2 hs0_gt) hng1_lo hng1_hi
    rw [decide_eq_true_eq] at hrank
    refine ⟨_, hz_real, (z2Realizes_props hC2 hz_real).2.2.2, ?_, ?_⟩
    · have := (z2Realizes_props hC2 hz_real).2.2.1; omega
    · rw [hg0_eq, hgt1]; simpa [List.cons_append, List.append_assoc] using hrank

/-- Part B (`g₀ = 1, r ≥ 4`) of unified soundness for `checkZ2Bot`. -/
private theorem checkZ2Bot_sound_B_ge4 {Z_max C g₀ gtop g₀_r gtop_r V : ℕ} {v_gaps r1 r2 r3 : List ℕ}
    {tree : RankBst} {upReg upFlip : Z2UpBst}
    (hZ : Z_max = 4 ∨ Z_max = 5) (hC : 5 ≤ C)
    (hupR : z2AllFrom C (z2CheckUpRegIn Z_max C upReg) (Z_max - 2) [] 1 1 0 1 = true)
    (hupF : z2AllFrom C (z2CheckUpFlipIn Z_max C upFlip) (Z_max - 2) [] 1 1 0 1 = true)
    (hbots : z2AllFrom C (checkZ2Bot Z_max C tree upReg upFlip) (Z_max - 1) [] 1 1 0 1 = true)
    (hg0_pos : 1 ≤ g₀_r) (hg0_cap : min g₀_r C = g₀)
    (hgt_pos : 1 ≤ gtop_r) (hgt_cap : min gtop_r C = gtop)
    (hV : B2Realizes C v_gaps V)
    (hs : ∀ g ∈ g₀ :: v_gaps ++ [gtop], 1 ≤ g ∧ g ≤ C)
    (hlen : (g₀ :: v_gaps ++ [gtop]).length - 1 ≤ Z_max)
    (hsx_gt1 : 1 < syracuseStep (2 ^ (g₀_r + w13TopBit V + gtop_r + 1) - 1 - 2 ^ g₀_r * V))
    (hz_sx : w13ZeroBits (syracuseStep (2 ^ (g₀_r + w13TopBit V + gtop_r + 1) - 1 - 2 ^ g₀_r * V)) ≤ Z_max)
    (hg0_not_ge2 : ¬ 2 ≤ g₀)
    (h0 : (b2SplitFirst C v_gaps).2 = some r1)
    (h1 : (b2SplitFirst C r1).2 = some r2)
    (h2 : (b2SplitFirst C r2).2 = some r3) :
    ∃ s', Z2Realizes C s' (syracuseStep (2 ^ (g₀_r + w13TopBit V + gtop_r + 1) - 1 - 2 ^ g₀_r * V)) ∧
      (∀ g ∈ s', 1 ≤ g ∧ g ≤ C) ∧ s'.length - 1 ≤ Z_max ∧
      tree.get (keyZ2 C s') < tree.get (keyZ2 C (g₀ :: v_gaps ++ [gtop])) := by
    have hC2 : 2 ≤ C := by omega
    have hC3 : 3 ≤ C := by omega
    have hv_valid : ∀ g ∈ v_gaps, 1 ≤ g ∧ g ≤ C := by
      intro g hg
      have hm : g ∈ g₀ :: v_gaps ++ [gtop] := List.mem_cons_of_mem _ (List.mem_append_left _ hg)
      exact hs g hm
    have hv_len : v_gaps.length + 1 ≤ Z_max := by simp at hlen; omega
    have hg0_bounds : 1 ≤ g₀ ∧ g₀ ≤ C := by subst hg0_cap; exact ⟨Nat.le_min.mpr ⟨hg0_pos, by omega⟩, Nat.min_le_right _ _⟩
    have hgt_bounds : 1 ≤ gtop ∧ gtop ≤ C := by subst hgt_cap; exact ⟨Nat.le_min.mpr ⟨hgt_pos, by omega⟩, Nat.min_le_right _ _⟩
    obtain ⟨hV_odd, hV_pos, hV_pop, _⟩ := b2Realizes_props hV
    have hsp0 := b2SplitFirst_spec hv_valid
    dsimp only at hsp0
    have hg0_eq : g₀ = 1 := by omega
    have hg0_r_eq : g₀_r = 1 := by omega
    subst hg0_r_eq
    have hz_sx' : w13ZeroBits (syracuseStep (2 ^ (1 + w13TopBit V + gtop_r + 1) - 1 - 2 * V)) ≤ Z_max := by
      simpa [pow_one] using hz_sx
    obtain ⟨hw_lt, hsx_eq, hnoflip, hflip⟩ := z2_step_g0_one hgt_pos hV_pos hV_odd (by simpa using hsx_gt1)
    rw [h0] at hsp0
    set c₀ := (b2SplitFirst C v_gaps).1
    obtain ⟨hv_eq, hr1_valid⟩ := hsp0.2
    rw [hv_eq] at hV hv_len
    obtain ⟨hδ0, gr0, hgr0_C, y1, hy1, hV_split, htopV_split, hw_eq, hsV_eq, hpop_sub1, hcat1⟩ :=
      b2_syr_z2_carry_isolation hC3 hsp0.1 hV
    set A₀ := b2ChunkVal c₀
    set s0 := syracuseStep A₀
    set w0 := syracuseVal A₀
    have hs0_odd := syracuseStep_mod_two A₀
    have hs0_pos := syracuseStep_pos A₀
    have hsA0_lt : s0 - 1 < 2 ^ (c₀.sum + gr0 - w0) := by
      have h3hi : 3 * A₀ + 1 < 2 ^ (c₀.sum + 3) := by
        obtain ⟨_, hhi⟩ := w13TopBit_bounds (b2ChunkVal_pos c₀)
        rw [b2ChunkVal_topBit c₀ (fun g hg => (hsp0.1 g hg).1)] at hhi
        have : 2 ^ (c₀.sum + 3) = 4 * 2 ^ (c₀.sum + 1) := by
          rw [show c₀.sum + 3 = (c₀.sum + 1) + 2 by omega, pow_add]; ring
        omega
      have h1a : 2 ^ w0 * s0 < 2 ^ w0 * 2 ^ (c₀.sum + gr0 - w0) := by
        rw [syracuseVal_mul_syracuseStep A₀, ← pow_add, Nat.add_sub_of_le (by
          have : w13TopBit (3 * A₀ + 1) = w0 + w13TopBit s0 := by
            rw [← syracuseVal_mul_syracuseStep A₀, w13TopBit_mul_two_pow hs0_pos]
          omega)]
        exact lt_of_lt_of_le h3hi (Nat.pow_le_pow_right (by decide) (by omega))
      have := Nat.lt_of_mul_lt_mul_left h1a; omega
    have hsp1 := b2SplitFirst_spec hr1_valid
    dsimp only at hsp1
    have hB_finalize_flip := z2_B_finalize_flip (v_gaps := v_gaps) (tree := tree)
      hC hg0_eq hgt_pos hgt_cap hV_pos hV_odd hsp0.1 hsx_gt1 hz_sx
      hgr0_C hy1 hV_split htopV_split hw_eq hsV_eq hδ0.2 hcat1
    rw [h1] at hsp1
    set c₁ := (b2SplitFirst C r1).1
    obtain ⟨hr1_eq, hr2_valid⟩ := hsp1.2
    rw [hr1_eq] at hy1 hv_len
    obtain ⟨hδ1, gr1, hgr1_C, y2, hy2, hy1_split, htopy1_split, hpop3_2, hcat2⟩ :=
      b2_mul3_carry_isolation hC3 hsp1.1 hy1
    have hp3_1 : 2 ≤ w13Popcount (3 * b2ChunkVal c₁) := w13Popcount_three_mul_ge_two (b2ChunkVal_pos c₁)
    have h3A1_lt : 3 * b2ChunkVal c₁ < 2 ^ (c₁.sum + gr1) := by
      obtain ⟨_, hhi⟩ := w13TopBit_bounds (b2ChunkVal_pos c₁)
      rw [b2ChunkVal_topBit c₁ (fun g hg => (hsp1.1 g hg).1)] at hhi
      have : 3 * b2ChunkVal c₁ < 2 ^ (c₁.sum + 3) := by
        have : 2 ^ (c₁.sum + 3) = 4 * 2 ^ (c₁.sum + 1) := by
          rw [show c₁.sum + 3 = (c₁.sum + 1) + 2 by omega, pow_add]; ring
        omega
      exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega))
    have hsp2 := b2SplitFirst_spec hr2_valid
    dsimp only at hsp2
    -- B, r ≥ 4: v_gaps = c₀ ++ C :: c₁ ++ C :: c₂ ++ C :: r3!
    rw [h2] at hsp2
    set c₂ := (b2SplitFirst C r2).1
    obtain ⟨hr2_eq, hr3_valid⟩ := hsp2.2
    rw [hr2_eq] at hy2 hv_len
    obtain ⟨hδ2, gr2, hgr2_C, y3, hy3, hy2_split, htopy2_split, hpop3_3, hcat3⟩ :=
      b2_mul3_carry_isolation hC3 hsp2.1 hy2
    have hp3_2 : 2 ≤ w13Popcount (3 * b2ChunkVal c₂) := w13Popcount_three_mul_ge_two (b2ChunkVal_pos c₂)
    have hp3_y3 : 2 ≤ w13Popcount (3 * y3) := w13Popcount_three_mul_ge_two (b2Realizes_props hy3).2.1
    have h3A2_lt : 3 * b2ChunkVal c₂ < 2 ^ (c₂.sum + gr2) := by
      obtain ⟨_, hhi⟩ := w13TopBit_bounds (b2ChunkVal_pos c₂)
      rw [b2ChunkVal_topBit c₂ (fun g hg => (hsp2.1 g hg).1)] at hhi
      have : 3 * b2ChunkVal c₂ < 2 ^ (c₂.sum + 3) := by
        have : 2 ^ (c₂.sum + 3) = 4 * 2 ^ (c₂.sum + 1) := by
          rw [show c₂.sum + 3 = (c₂.sum + 1) + 2 by omega, pow_add]; ring
        omega
      exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega))
    have hsp3 := b2SplitFirst_spec hr3_valid
    dsimp only at hsp3
    cases h3 : (b2SplitFirst C r3).2 with
    | some r4 =>
      -- r ≥ 5: c₀..c₄ has ≥ 5 chunks > Z_max! (In fact length ≥ 4 + 4 + 1? Wait: 5 chunks ⇒ length ≥ 4 ⇒ w13Popcount(V) ≥ 5! And r = 5 ⇒ s_0 ≥ 0, 3 middle chunks ≥ 6, top ≥ 1 ⇒ ≥ 7 > 5!)
      rw [h3] at hsp3
      set c₃ := (b2SplitFirst C r3).1
      obtain ⟨hr3_eq, _⟩ := hsp3.2
      rw [hr3_eq] at hv_len
      simp only [List.length_append, List.length_cons] at hv_len
      -- Wait: 4 separators C means v_gaps.length ≥ 4, so 5 ≤ Z_max ⇒ Z_max = 5 and c₀=c₁=c₂=c₃=r4=[]!
      -- Even then: pop(3*y1) ≥ 2 + 2 + 2 + 2 = 8, so even after -1 top_flip, z2 ≥ 7 > 5!
      rw [hr3_eq] at hy3
      obtain ⟨_, _, _, y4, hy4, _, _, hpop3_4, _⟩ := b2_mul3_carry_isolation hC3 hsp3.1 hy3
      have hp3_3 : 2 ≤ w13Popcount (3 * b2ChunkVal c₃) := w13Popcount_three_mul_ge_two (b2ChunkVal_pos c₃)
      have hp3_y4 : 2 ≤ w13Popcount (3 * y4) := w13Popcount_three_mul_ge_two (b2Realizes_props hy4).2.1
      have hpop_ge8 : 8 ≤ w13Popcount (syracuseStep V - 1) := by
        rw [hpop_sub1, hpop3_2, hpop3_3, hpop3_4]
        exact le_trans (Nat.add_le_add hp3_1 (Nat.add_le_add hp3_2 (Nat.add_le_add hp3_3 hp3_y4)))
          (Nat.le_add_left _ _)
      have hZ_le5 : Z_max ≤ 5 := by rcases hZ with rfl | rfl <;> decide
      by_cases hfl : gtop_r = 1 ∧ 2 ^ (w13TopBit V + 2) < 3 * V + 1
      · obtain ⟨hsV_gt, hsV_lt, _, hz_f⟩ := hflip hfl.1 hfl.2
        have hpop_eq : w13Popcount (syracuseStep V - 1) =
            w13Popcount (syracuseStep V - 1 - 2 ^ (1 + w13TopBit V + gtop_r - syracuseVal V)) + 1 := by
          have hsum : syracuseStep V - 1 =
              (syracuseStep V - 1 - 2 ^ (1 + w13TopBit V + gtop_r - syracuseVal V)) +
              2 ^ (1 + w13TopBit V + gtop_r - syracuseVal V) * 1 := by omega
          have hlt_r : syracuseStep V - 1 - 2 ^ (1 + w13TopBit V + gtop_r - syracuseVal V) <
              2 ^ (1 + w13TopBit V + gtop_r - syracuseVal V) := by rw [pow_succ'] at hsV_lt; omega
          conv_lhs => rw [hsum, w13Popcount_add_mul_two_pow _ _ _ hlt_r, w13Popcount_one]
        have hcontra : 8 ≤ Z_max + 1 := by
          calc 8 ≤ w13Popcount (syracuseStep V - 1) := hpop_ge8
            _ = w13ZeroBits (syracuseStep (2 ^ (1 + w13TopBit V + gtop_r + 1) - 1 - 2 * V)) + 1 := by
              rw [hpop_eq, hz_f]
            _ ≤ Z_max + 1 := Nat.add_le_add_right (by simpa [pow_one] using hz_sx) 1
        exact absurd (le_trans hcontra (Nat.add_le_add_right hZ_le5 1)) (by decide)
      · have hle : 3 * V + 1 ≤ 2 ^ (w13TopBit V + gtop_r + 1) := by
          by_cases hgt1 : gtop_r = 1
          · have : ¬ 2 ^ (w13TopBit V + 2) < 3 * V + 1 := fun h => hfl ⟨hgt1, h⟩
            rw [hgt1, show w13TopBit V + 1 + 1 = w13TopBit V + 2 by omega]; omega
          · obtain ⟨_, hhi⟩ := w13TopBit_bounds hV_pos
            have : 3 * V + 1 < 2 ^ (w13TopBit V + 3) := by
              have : 2 ^ (w13TopBit V + 3) = 4 * 2 ^ (w13TopBit V + 1) := by
                rw [show w13TopBit V + 3 = (w13TopBit V + 1) + 2 by omega, pow_add]; ring
              omega
            have : 2 ^ (w13TopBit V + 3) ≤ 2 ^ (w13TopBit V + gtop_r + 1) := Nat.pow_le_pow_right (by decide) (by omega)
            omega
        obtain ⟨_, _, hz_nf⟩ := hnoflip hle
        have hcontra : 9 ≤ Z_max := by
          calc 9 ≤ w13Popcount (syracuseStep V - 1) + 1 := Nat.add_le_add_right hpop_ge8 1
            _ = w13ZeroBits (syracuseStep (2 ^ (1 + w13TopBit V + gtop_r + 1) - 1 - 2 * V)) := hz_nf.symm
            _ ≤ Z_max := by simpa [pow_one] using hz_sx
        exact absurd (le_trans hcontra hZ_le5) (by decide)
    | none =>
      -- B, r = 4: ONLY possible when Z_max = 5, s0 = 1, top_flip, and pop = 0 + 2 + 2 + 1 = 5!
      rw [h3] at hsp3
      set c₃ := (b2SplitFirst C r3).1
      have hr3_eq : r3 = c₃ := hsp3.2
      rw [hr3_eq] at hy3 hv_len
      have hy3_eq : y3 = b2ChunkVal c₃ := b2Realizes_no_cap hsp3.1 hy3
      have htopy3 : w13TopBit y3 = c₃.sum := by rw [hy3_eq]; exact b2ChunkVal_topBit c₃ (fun g hg => (hsp3.1 g hg).1)
      have hlen4 : c₀.length + 1 + (c₁.length + 1) + (c₂.length + 1) + (c₃.length + 1) ≤ Z_max := by simp at hv_len; omega
      rw [hy3_eq] at hpop3_3 hp3_y3
      -- Must have top_flip (otherwise 0 + 2 + 2 + 2 + 1 = 7 > Z_max)!
      have hfl : gtop_r = 1 ∧ 2 ^ (w13TopBit V + 2) < 3 * V + 1 := by
        by_contra hnf
        have hle : 3 * V + 1 ≤ 2 ^ (w13TopBit V + gtop_r + 1) := by
          by_cases hgt1 : gtop_r = 1
          · have : ¬ 2 ^ (w13TopBit V + 2) < 3 * V + 1 := fun h => hnf ⟨hgt1, h⟩
            rw [hgt1, show w13TopBit V + 1 + 1 = w13TopBit V + 2 by omega]; omega
          · obtain ⟨_, hhi⟩ := w13TopBit_bounds hV_pos
            have : 3 * V + 1 < 2 ^ (w13TopBit V + 3) := by
              have : 2 ^ (w13TopBit V + 3) = 4 * 2 ^ (w13TopBit V + 1) := by
                rw [show w13TopBit V + 3 = (w13TopBit V + 1) + 2 by omega, pow_add]; ring
              omega
            have : 2 ^ (w13TopBit V + 3) ≤ 2 ^ (w13TopBit V + gtop_r + 1) := Nat.pow_le_pow_right (by decide) (by omega)
            omega
        obtain ⟨_, _, hz_nf⟩ := hnoflip hle
        have hpop_ge6 : 6 ≤ w13Popcount (syracuseStep V - 1) := by
          rw [hpop_sub1, hpop3_2, hpop3_3]
          exact le_trans (Nat.add_le_add hp3_1 (Nat.add_le_add hp3_2 hp3_y3)) (Nat.le_add_left _ _)
        have hZ_le5 : Z_max ≤ 5 := by rcases hZ with rfl | rfl <;> decide
        have hcontra : 7 ≤ Z_max := by
          calc 7 ≤ w13Popcount (syracuseStep V - 1) + 1 := Nat.add_le_add_right hpop_ge6 1
            _ = w13ZeroBits (syracuseStep (2 ^ (1 + w13TopBit V + gtop_r + 1) - 1 - 2 * V)) := hz_nf.symm
            _ ≤ Z_max := by simpa [pow_one] using hz_sx
        exact absurd (le_trans hcontra hZ_le5) (by decide)
      obtain ⟨hgtr1, h3V1_gt⟩ := hfl
      have hgt1 : gtop = 1 := by omega
      have h3y1_eq : 3 * y1 = 3 * b2ChunkVal c₁ + 2 ^ (c₁.sum + gr1) *
          (3 * b2ChunkVal c₂ + 2 ^ (c₂.sum + gr2) * (3 * b2ChunkVal c₃)) := by
        rw [hy1_split, hy2_split, hy3_eq]; ring
      have hthr3 : 2 ^ (c₃.sum + 2) ≤ 3 * b2ChunkVal c₃ := by
        by_contra hlt3
        have h3A01_lt : 3 * A₀ + 1 < 2 ^ (c₀.sum + gr0) := by
          obtain ⟨_, hhi⟩ := w13TopBit_bounds (b2ChunkVal_pos c₀)
          rw [b2ChunkVal_topBit c₀ (fun g hg => (hsp0.1 g hg).1)] at hhi
          have : 2 ^ (c₀.sum + 3) = 4 * 2 ^ (c₀.sum + 1) := by
            rw [show c₀.sum + 3 = (c₀.sum + 1) + 2 by omega, pow_add]; ring
          have : 3 * A₀ + 1 < 2 ^ (c₀.sum + 3) := by omega
          exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega))
        have hm2 : 3 * b2ChunkVal c₂ + 2 ^ (c₂.sum + gr2) * (3 * b2ChunkVal c₃) <
            2 ^ (c₂.sum + gr2 + c₃.sum + 2) := by
          rw [show c₂.sum + gr2 + c₃.sum + 2 = (c₂.sum + gr2) + (c₃.sum + 2) by omega,
              pow_add 2 (c₂.sum + gr2)]
          have h2 := Nat.mul_le_mul_left (2 ^ (c₂.sum + gr2)) (show 3 * b2ChunkVal c₃ + 1 ≤ 2 ^ (c₃.sum + 2) by omega)
          rw [mul_add, mul_one] at h2
          exact lt_of_lt_of_le (Nat.add_lt_add_right h3A2_lt _) (by rw [add_comm]; exact h2)
        have hm1 : 3 * y1 < 2 ^ (w13TopBit y1 + 2) := by
          rw [h3y1_eq, htopy1_split, htopy2_split, htopy3,
              show c₁.sum + gr1 + (c₂.sum + gr2 + c₃.sum) + 2 =
                (c₁.sum + gr1) + (c₂.sum + gr2 + c₃.sum + 2) by omega,
              pow_add 2 (c₁.sum + gr1)]
          have h2 := Nat.mul_le_mul_left (2 ^ (c₁.sum + gr1)) (Nat.add_one_le_iff.mpr hm2)
          rw [mul_add, mul_one] at h2
          exact lt_of_lt_of_le (Nat.add_lt_add_right h3A1_lt _) (by rw [add_comm]; exact h2)
        have htot : 3 * V + 1 < 2 ^ (w13TopBit V + 2) := by
          rw [htopV_split, hV_split,
              show c₀.sum + gr0 + w13TopBit y1 + 2 = (c₀.sum + gr0) + (w13TopBit y1 + 2) by omega,
              pow_add 2 (c₀.sum + gr0)]
          have h2 := Nat.mul_le_mul_left (2 ^ (c₀.sum + gr0)) (Nat.add_one_le_iff.mpr hm1)
          rw [mul_add, mul_one] at h2
          have hrew : 3 * (b2ChunkVal c₀ + 2 ^ (c₀.sum + gr0) * y1) + 1 =
              (3 * b2ChunkVal c₀ + 1) + 2 ^ (c₀.sum + gr0) * (3 * y1) := by ring
          rw [hrew]
          exact lt_of_lt_of_le (Nat.add_lt_add_right h3A01_lt _) (by rw [add_comm]; exact h2)
        omega
      have hrem3 := z2_rem_top_props (fun g hg => (hsp3.1 g hg).1) hthr3
      have hthr_y1 : 2 ^ (w13TopBit y1 + 2) ≤ 3 * y1 := by
        rw [h3y1_eq, htopy1_split, htopy2_split, htopy3,
            show c₁.sum + gr1 + (c₂.sum + gr2 + c₃.sum) + 2 =
              (c₁.sum + gr1) + ((c₂.sum + gr2) + (c₃.sum + 2)) by omega,
            pow_add 2 (c₁.sum + gr1), pow_add 2 (c₂.sum + gr2)]
        have h1 := Nat.mul_le_mul_left (2 ^ (c₂.sum + gr2)) hthr3
        have h2 := Nat.mul_le_mul_left (2 ^ (c₁.sum + gr1)) (show 2 ^ (c₂.sum + gr2) * 2 ^ (c₃.sum + 2) ≤
          3 * b2ChunkVal c₂ + 2 ^ (c₂.sum + gr2) * (3 * b2ChunkVal c₃) by omega)
        omega
      have hsub_y1 : 3 * y1 - 2 ^ (w13TopBit y1 + 2) =
          3 * b2ChunkVal c₁ + 2 ^ (c₁.sum + gr1) *
            (3 * b2ChunkVal c₂ + 2 ^ (c₂.sum + gr2) * (3 * b2ChunkVal c₃ - 2 ^ (c₃.sum + 2))) := by
        rw [h3y1_eq, htopy1_split, htopy2_split, htopy3,
            show c₁.sum + gr1 + (c₂.sum + gr2 + c₃.sum) + 2 =
              (c₁.sum + gr1) + ((c₂.sum + gr2) + (c₃.sum + 2)) by omega,
            pow_add 2 (c₁.sum + gr1), pow_add 2 (c₂.sum + gr2)]
        simp only [Nat.mul_add, Nat.mul_sub, ← mul_assoc]
        have hle1 := Nat.mul_le_mul_left (2 ^ (c₂.sum + gr2)) hthr3
        have hle2 := Nat.mul_le_mul_left (2 ^ (c₁.sum + gr1)) hle1
        simp only [← mul_assoc] at hle2
        rw [← add_assoc, Nat.add_sub_assoc hle2, add_assoc]
      obtain ⟨_, _, _, hz_f⟩ := hflip hgtr1 h3V1_gt
      have hw_le : w0 ≤ c₀.sum + gr0 := by
        have : w13TopBit (3 * A₀ + 1) = w0 + w13TopBit s0 := by
          rw [← syracuseVal_mul_syracuseStep A₀, w13TopBit_mul_two_pow hs0_pos]
        omega
      have hpop_f : w13Popcount (syracuseStep V - 1 - 2 ^ (1 + w13TopBit V + gtop_r - syracuseVal V)) =
          w13Popcount (s0 - 1) + w13Popcount (3 * b2ChunkVal c₁) +
          w13Popcount (3 * b2ChunkVal c₂) + w13Popcount (3 * b2ChunkVal c₃ - 2 ^ (c₃.sum + 2)) := by
        rw [hsV_eq, hw_eq, htopV_split, hgtr1,
            show 1 + (c₀.sum + gr0 + w13TopBit y1) + 1 - w0 = (c₀.sum + gr0 - w0) + (w13TopBit y1 + 2) by omega,
            pow_add 2 (c₀.sum + gr0 - w0)]
        have hle := Nat.mul_le_mul_left (2 ^ (c₀.sum + gr0 - w0)) hthr_y1
        have hsub : s0 + 2 ^ (c₀.sum + gr0 - w0) * (3 * y1) - 1 -
            2 ^ (c₀.sum + gr0 - w0) * 2 ^ (w13TopBit y1 + 2) =
            (s0 - 1) + 2 ^ (c₀.sum + gr0 - w0) * (3 * y1 - 2 ^ (w13TopBit y1 + 2)) := by
          have h1 : s0 + 2 ^ (c₀.sum + gr0 - w0) * (3 * y1) - 1 =
              (s0 - 1) + 2 ^ (c₀.sum + gr0 - w0) * (3 * y1) := by omega
          rw [h1, Nat.add_sub_assoc hle, Nat.mul_sub]
        rw [hsub, w13Popcount_add_mul_two_pow _ _ _ hsA0_lt, hsub_y1,
            w13Popcount_add_mul_two_pow _ _ _ h3A1_lt, w13Popcount_add_mul_two_pow _ _ _ h3A2_lt,
            add_assoc, add_assoc]
      -- That forces Z_max = 5, w13Popcount (s0 - 1) = 0 (so s0 = 1!), pop(3*A1)=2, pop(3*A2)=2, pop(rem3)=1!
      have hZ5 : Z_max = 5 := by
        rcases hZ with rfl | rfl
        · have hge5 : 5 ≤ w13Popcount (syracuseStep V - 1 - 2 ^ (1 + w13TopBit V + gtop_r - syracuseVal V)) := by
            rw [hpop_f]
            have hle := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.zero_le (w13Popcount (s0 - 1))) hp3_1) hp3_2) hrem3.2.2.2.1
            simpa using hle
          have h4 : w13Popcount (syracuseStep V - 1 - 2 ^ (1 + w13TopBit V + gtop_r - syracuseVal V)) ≤ 4 := by
            rw [← hz_f]; exact hz_sx'
          exact absurd (le_trans hge5 h4) (by decide)
        · rfl
      have hs0_1 : s0 = 1 := by
        by_contra hne
        have hp0 : 1 ≤ w13Popcount (s0 - 1) :=
          w13Popcount_pos (Nat.sub_pos_of_lt (lt_of_le_of_ne hs0_pos (Ne.symm hne)))
        have hge6 : 6 ≤ w13Popcount (syracuseStep V - 1 - 2 ^ (1 + w13TopBit V + gtop_r - syracuseVal V)) := by
          rw [hpop_f]
          exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hp0 hp3_1) hp3_2) hrem3.2.2.2.1
        have h5 : w13Popcount (syracuseStep V - 1 - 2 ^ (1 + w13TopBit V + gtop_r - syracuseVal V)) ≤ 5 := by
          rw [← hz_f, ← hZ5]; exact hz_sx'
        exact absurd (le_trans hge6 h5) (by decide)
      have hsum5 : w13Popcount (3 * b2ChunkVal c₁) + w13Popcount (3 * b2ChunkVal c₂) +
          w13Popcount (3 * b2ChunkVal c₃ - 2 ^ (c₃.sum + 2)) ≤ 5 := by
        have hp00 : w13Popcount (s0 - 1) = 0 := by rw [hs0_1]; rfl
        have h5 := hz_sx'
        rw [hz_f, hpop_f, hp00, zero_add, hZ5] at h5
        exact h5
      have hlen_le5 : c₀.length + 1 + (c₁.length + 1) + (c₂.length + 1) + (c₃.length + 1) ≤ 5 := hZ5 ▸ hlen4
      have hB4 := by
        have hcb := z2AllChunks_sound hsp0.1 (by omega) hbots
        unfold checkZ2Bot at hcb; simp only [Bool.and_eq_true] at hcb
        exact hcb.2
      have hskip_b : (decide (Z_max < 5) || (s0 != 1) || decide (2 < c₀.length + 1)) = false := by
        have hle2 : ¬ 2 < c₀.length + 1 := by
          have : ∀ a b c d : ℕ, a + 1 + (b + 1) + (c + 1) + (d + 1) ≤ 5 → ¬ 2 < a + 1 := by intros; omega
          exact this c₀.length c₁.length c₂.length c₃.length hlen_le5
        simp [hZ5, hs0_1, hle2]
      rw [hskip_b] at hB4; simp only [Bool.false_eq_true, ↓reduceIte] at hB4
      have hu1_has := z2_has_upReg hupR hsp1.1 (by omega) (by omega)
      have hu2_has := z2_has_upReg hupR hsp2.1 (by omega) (by omega)
      have hu3_has := z2_has_upFlip hupF hsp3.1 (by omega) hthr3 (by omega)
      have hB4u1 := Z2UpBst.all_of_has hB4 hu1_has
      have hnot_p1 : ¬ 2 < w13Popcount (3 * b2ChunkVal c₁) := by
        intro hlt
        have hge6 := Nat.add_le_add (Nat.add_le_add hlt hp3_2) hrem3.2.2.2.1
        exact absurd (le_trans hge6 hsum5) (by decide)
      have hnot_p2 : ¬ 2 < w13Popcount (3 * b2ChunkVal c₂) := by
        intro hlt
        have hge6 := Nat.add_le_add (Nat.add_le_add hp3_1 hlt) hrem3.2.2.2.1
        exact absurd (le_trans hge6 hsum5) (by decide)
      have hnot_pr : ¬ 1 < w13Popcount (3 * b2ChunkVal c₃ - 2 ^ (c₃.sum + 2)) := by
        intro hlt
        have hge6 := Nat.add_le_add (Nat.add_le_add hp3_1 hp3_2) hlt
        exact absurd (le_trans hge6 hsum5) (by decide)
      have hskip_u1 : (decide (5 ≤ c₀.length + 1 + (c₁.length + 1)) ||
          decide (2 < w13Popcount (3 * b2ChunkVal c₁))) = false := by
        simp [show ¬ 5 ≤ c₀.length + 1 + (c₁.length + 1) by omega, hnot_p1]
      simp only [hskip_u1, Bool.false_eq_true, ↓reduceIte] at hB4u1
      have hB4u2 := Z2UpBst.all_of_has hB4u1 hu2_has
      have hskip_u2 : (decide (5 ≤ c₀.length + 1 + (c₁.length + 1) + (c₂.length + 1)) ||
          decide (2 < w13Popcount (3 * b2ChunkVal c₂))) = false := by
        simp [show ¬ 5 ≤ c₀.length + 1 + (c₁.length + 1) + (c₂.length + 1) by omega, hnot_p2]
      simp only [hskip_u2, Bool.false_eq_true, ↓reduceIte] at hB4u2
      have hB4u3 := Z2UpBst.all_of_has hB4u2 hu3_has
      have hskip_u3 : (decide (5 < c₀.length + 1 + (c₁.length + 1) + (c₂.length + 1) + (c₃.length + 1)) ||
          decide (1 < w13Popcount (3 * b2ChunkVal c₃ - 2 ^ (c₃.sum + 2)))) = false := by
        simp [Nat.not_lt.mpr hlen_le5, hnot_pr]
      simp only [hskip_u3, Bool.false_eq_true, ↓reduceIte] at hB4u3
      have hrem3_r := (b2GapsOf_sound (C := C) (by omega) hrem3.1 hrem3.2.1).1
      obtain ⟨ng3, hng3_lo, hng3_hi, hcat_m2⟩ :=
        hcat3 _ (3 * b2ChunkVal c₃ - 2 ^ (c₃.sum + 2)) hrem3_r (by rw [hy3_eq]; omega)
      obtain ⟨ng2, hng2_lo, hng2_hi, hcat_m1⟩ :=
        hcat2 _ (3 * b2ChunkVal c₂ + 2 ^ (c₂.sum + gr2) * (3 * b2ChunkVal c₃ - 2 ^ (c₃.sum + 2)))
          hcat_m2 (by rw [hy2_split, hy3_eq, mul_add, mul_left_comm 3, Nat.mul_sub]; omega)
      rw [← hsub_y1] at hcat_m1
      have htop_rem_y1 : w13TopBit (3 * y1 - 2 ^ (w13TopBit y1 + 2)) =
          c₁.sum + gr1 + (c₂.sum + gr2 + w13TopBit (3 * b2ChunkVal c₃ - 2 ^ (c₃.sum + 2))) := by
        rw [hsub_y1, w13TopBit_add_mul_two_pow h3A1_lt (Nat.add_pos_right _ (Nat.mul_pos (Nat.two_pow_pos _) hrem3.1)),
            w13TopBit_add_mul_two_pow h3A2_lt hrem3.1]
      have hcr : ∀ lo hi (p : ℕ → Bool), (∀ x, lo ≤ x → x ≤ hi → p x = true) → checkRange lo hi p = true := by
        intro lo hi p hp; unfold checkRange; split_ifs with hlt
        · rfl
        · have haux : ∀ cnt cur, (∀ x, cur ≤ x → x < cur + cnt → p x = true) → checkRangeAux p cnt cur = true := by
            intro cnt; induction cnt with
            | zero => intro _ _; rfl
            | succ cnt ih =>
              intro cur hcur; simp only [checkRangeAux, Bool.and_eq_true]
              exact ⟨hcur cur le_rfl (by omega), ih (cur + 1) (fun x hx1 hx2 => hcur x (by omega) (by omega))⟩
          exact haux _ _ (fun x hx1 hx2 => hp x hx1 (by omega))
      refine hB_finalize_flip _ c₃.sum (b2ChunkVal c₃) hgt1 hthr_y1 hcat_m1
        (by rw [htop_rem_y1, htopy1_split, htopy2_split, htopy3]; omega) hrem3.2.2.2.2
        (by rw [hsub_y1]; exact Nat.add_pos_right _ (Nat.mul_pos (Nat.two_pow_pos _) (Nat.add_pos_right _ (Nat.mul_pos (Nat.two_pow_pos _) hrem3.1))))
        (fun _ => by
          rw [hv_eq, hr1_eq, hr2_eq, hr3_eq]
          exact hcr _ _ _ fun ng0 hlo0 hhi0 => by
            have h1' := checkRange_sound hB4u3 hlo0 hhi0
            have h2' := checkRange_sound h1' hng2_lo hng2_hi
            have h3' := checkRange_sound h2' hng3_lo hng3_hi
            simpa [List.append_assoc] using h3')
        (fun hgt => False.elim (ne_of_gt hgt hs0_1))

/-- Part B (`g₀ = 1, r ≥ 2`) of unified soundness for `checkZ2Bot`. -/
private theorem checkZ2Bot_sound_B_ge2 {Z_max C g₀ gtop g₀_r gtop_r V : ℕ} {v_gaps r1 : List ℕ}
    {tree : RankBst} {upReg upFlip : Z2UpBst}
    (hZ : Z_max = 4 ∨ Z_max = 5) (hC : 5 ≤ C)
    (hupR : z2AllFrom C (z2CheckUpRegIn Z_max C upReg) (Z_max - 2) [] 1 1 0 1 = true)
    (hupF : z2AllFrom C (z2CheckUpFlipIn Z_max C upFlip) (Z_max - 2) [] 1 1 0 1 = true)
    (hbots : z2AllFrom C (checkZ2Bot Z_max C tree upReg upFlip) (Z_max - 1) [] 1 1 0 1 = true)
    (hg0_pos : 1 ≤ g₀_r) (hg0_cap : min g₀_r C = g₀)
    (hgt_pos : 1 ≤ gtop_r) (hgt_cap : min gtop_r C = gtop)
    (hV : B2Realizes C v_gaps V)
    (hs : ∀ g ∈ g₀ :: v_gaps ++ [gtop], 1 ≤ g ∧ g ≤ C)
    (hlen : (g₀ :: v_gaps ++ [gtop]).length - 1 ≤ Z_max)
    (hsx_gt1 : 1 < syracuseStep (2 ^ (g₀_r + w13TopBit V + gtop_r + 1) - 1 - 2 ^ g₀_r * V))
    (hz_sx : w13ZeroBits (syracuseStep (2 ^ (g₀_r + w13TopBit V + gtop_r + 1) - 1 - 2 ^ g₀_r * V)) ≤ Z_max)
    (hg0_not_ge2 : ¬ 2 ≤ g₀) (h0 : (b2SplitFirst C v_gaps).2 = some r1) :
    ∃ s', Z2Realizes C s' (syracuseStep (2 ^ (g₀_r + w13TopBit V + gtop_r + 1) - 1 - 2 ^ g₀_r * V)) ∧
      (∀ g ∈ s', 1 ≤ g ∧ g ≤ C) ∧ s'.length - 1 ≤ Z_max ∧
      tree.get (keyZ2 C s') < tree.get (keyZ2 C (g₀ :: v_gaps ++ [gtop])) := by
    have hC2 : 2 ≤ C := by omega
    have hC3 : 3 ≤ C := by omega
    have hv_valid : ∀ g ∈ v_gaps, 1 ≤ g ∧ g ≤ C := by
      intro g hg
      have hm : g ∈ g₀ :: v_gaps ++ [gtop] := List.mem_cons_of_mem _ (List.mem_append_left _ hg)
      exact hs g hm
    have hv_len : v_gaps.length + 1 ≤ Z_max := by simp at hlen; omega
    have hg0_bounds : 1 ≤ g₀ ∧ g₀ ≤ C := by subst hg0_cap; exact ⟨Nat.le_min.mpr ⟨hg0_pos, by omega⟩, Nat.min_le_right _ _⟩
    have hgt_bounds : 1 ≤ gtop ∧ gtop ≤ C := by subst hgt_cap; exact ⟨Nat.le_min.mpr ⟨hgt_pos, by omega⟩, Nat.min_le_right _ _⟩
    obtain ⟨hV_odd, hV_pos, hV_pop, _⟩ := b2Realizes_props hV
    have hsp0 := b2SplitFirst_spec hv_valid
    dsimp only at hsp0
    have hg0_eq : g₀ = 1 := by omega
    have hg0_r_eq : g₀_r = 1 := by omega
    subst hg0_r_eq
    have hz_sx' : w13ZeroBits (syracuseStep (2 ^ (1 + w13TopBit V + gtop_r + 1) - 1 - 2 * V)) ≤ Z_max := by
      simpa [pow_one] using hz_sx
    obtain ⟨hw_lt, hsx_eq, hnoflip, hflip⟩ := z2_step_g0_one hgt_pos hV_pos hV_odd (by simpa using hsx_gt1)
    -- B, r ≥ 2: v_gaps = c₀ ++ C :: r1!
    rw [h0] at hsp0
    set c₀ := (b2SplitFirst C v_gaps).1
    obtain ⟨hv_eq, hr1_valid⟩ := hsp0.2
    have hV_orig := hV
    rw [hv_eq] at hV hv_len
    obtain ⟨hδ0, gr0, hgr0_C, y1, hy1, hV_split, htopV_split, hw_eq, hsV_eq, hpop_sub1, hcat1⟩ :=
      b2_syr_z2_carry_isolation hC3 hsp0.1 hV
    set A₀ := b2ChunkVal c₀
    set s0 := syracuseStep A₀
    set w0 := syracuseVal A₀
    have hs0_odd := syracuseStep_mod_two A₀
    have hs0_pos := syracuseStep_pos A₀
    have hpop_s0 : w13Popcount (s0 - 1) = if s0 = 1 then 0 else w13Popcount (stripTwos (s0 - 1)) := by
      split_ifs with h1
      · rw [h1]; rfl
      · conv_lhs => rw [← twoVal_mul_stripTwos (s0 - 1)]
        exact w13Popcount_mul_two_pow _ _
    have hsA0_lt : s0 - 1 < 2 ^ (c₀.sum + gr0 - w0) := by
      have h3hi : 3 * A₀ + 1 < 2 ^ (c₀.sum + 3) := by
        obtain ⟨_, hhi⟩ := w13TopBit_bounds (b2ChunkVal_pos c₀)
        rw [b2ChunkVal_topBit c₀ (fun g hg => (hsp0.1 g hg).1)] at hhi
        have : 2 ^ (c₀.sum + 3) = 4 * 2 ^ (c₀.sum + 1) := by
          rw [show c₀.sum + 3 = (c₀.sum + 1) + 2 by omega, pow_add]; ring
        omega
      have h1 : 2 ^ w0 * s0 < 2 ^ w0 * 2 ^ (c₀.sum + gr0 - w0) := by
        rw [syracuseVal_mul_syracuseStep A₀, ← pow_add, Nat.add_sub_of_le (by
          have : w13TopBit (3 * A₀ + 1) = w0 + w13TopBit s0 := by
            rw [← syracuseVal_mul_syracuseStep A₀, w13TopBit_mul_two_pow hs0_pos]
          omega)]
        exact lt_of_lt_of_le h3hi (Nat.pow_le_pow_right (by decide) (by omega))
      have := Nat.lt_of_mul_lt_mul_left h1; omega
    have hsp1 := b2SplitFirst_spec hr1_valid
    dsimp only at hsp1
    have hB_finalize_nf := z2_B_finalize_nf (v_gaps := v_gaps) (tree := tree)
      hC hg0_eq hgt_pos hgt_cap hV_pos hV_odd hsp0.1 hsx_gt1 hz_sx
      hgr0_C hy1 hV_split htopV_split hw_eq hsV_eq hδ0.2 hcat1
    have hB_finalize_flip := z2_B_finalize_flip (v_gaps := v_gaps) (tree := tree)
      hC hg0_eq hgt_pos hgt_cap hV_pos hV_odd hsp0.1 hsx_gt1 hz_sx
      hgr0_C hy1 hV_split htopV_split hw_eq hsV_eq hδ0.2 hcat1
    -- Now dispatch r = 2, r = 3, r = 4, r ≥ 5 for Part B!
    cases h1 : (b2SplitFirst C r1).2 with
    | none =>
      -- B, r = 2: v_gaps = c₀ ++ C :: c₁!
      rw [h1] at hsp1
      set c₁ := (b2SplitFirst C r1).1
      have hr1_eq : r1 = c₁ := hsp1.2
      rw [hr1_eq] at hy1 hv_len
      have hy1_eq : y1 = b2ChunkVal c₁ := b2Realizes_no_cap hsp1.1 hy1
      have htopy1 : w13TopBit y1 = c₁.sum := by rw [hy1_eq]; exact b2ChunkVal_topBit c₁ (fun g hg => (hsp1.1 g hg).1)
      have hlen2 : c₀.length + 1 + (c₁.length + 1) ≤ Z_max := by simp at hv_len; omega
      have hp3_1 : 2 ≤ w13Popcount (3 * b2ChunkVal c₁) := w13Popcount_three_mul_ge_two (b2ChunkVal_pos c₁)
      rw [hy1_eq] at hpop_sub1
      have h3c1_bounds : c₁.sum + 1 ≤ w13TopBit (3 * b2ChunkVal c₁) ∧ w13TopBit (3 * b2ChunkVal c₁) ≤ c₁.sum + 2 := by
        obtain ⟨hlo, hhi⟩ := w13TopBit_bounds (b2ChunkVal_pos c₁)
        rw [b2ChunkVal_topBit c₁ (fun g hg => (hsp1.1 g hg).1)] at hlo hhi
        have h1 : 2 ^ (c₁.sum + 1) ≤ 3 * b2ChunkVal c₁ := by rw [pow_succ']; omega
        have h2 : 3 * b2ChunkVal c₁ < 2 ^ (c₁.sum + 3) := by
          have : 2 ^ (c₁.sum + 3) = 4 * 2 ^ (c₁.sum + 1) := by
            rw [show c₁.sum + 3 = (c₁.sum + 1) + 2 by omega, pow_add]; ring
          omega
        obtain ⟨hl3, hh3⟩ := w13TopBit_bounds (show 0 < 3 * b2ChunkVal c₁ by have := b2ChunkVal_pos c₁; omega)
        constructor
        · by_contra hlt; have : 2 ^ (w13TopBit (3 * b2ChunkVal c₁) + 1) ≤ 2 ^ (c₁.sum + 1) := Nat.pow_le_pow_right (by decide) (by omega); omega
        · by_contra hgt'; have : 2 ^ (c₁.sum + 3) ≤ 2 ^ w13TopBit (3 * b2ChunkVal c₁) := Nat.pow_le_pow_right (by decide) (by omega); omega
      have hcb := z2AllChunks_sound hsp0.1 (by omega) hbots
      unfold checkZ2Bot at hcb; simp only [Bool.and_eq_true] at hcb
      have hB2 := hcb.1.1.2
      by_cases hfl : gtop = 1 ∧ 2 ^ (c₁.sum + 2) ≤ 3 * b2ChunkVal c₁
      · obtain ⟨hgt1, hthr1⟩ := hfl
        have hgtr1 : gtop_r = 1 := by omega
        have hrem1 := z2_rem_top_props (fun g hg => (hsp1.1 g hg).1) hthr1
        have h3V1_gt : 2 ^ (w13TopBit V + 2) < 3 * V + 1 := by
          rw [htopV_split, hV_split, htopy1, hy1_eq,
              show c₀.sum + gr0 + c₁.sum + 2 = (c₀.sum + gr0) + (c₁.sum + 2) by omega,
              pow_add 2 (c₀.sum + gr0)]
          have h2 := Nat.mul_le_mul_left (2 ^ (c₀.sum + gr0)) hthr1
          have hpos := b2ChunkVal_pos c₀
          have : 3 * (b2ChunkVal c₀ + 2 ^ (c₀.sum + gr0) * b2ChunkVal c₁) + 1 = (3 * b2ChunkVal c₀ + 1) + 2 ^ (c₀.sum + gr0) * (3 * b2ChunkVal c₁) := by ring
          rw [this]; exact lt_of_le_of_lt h2 (Nat.lt_add_of_pos_left (by omega))
        obtain ⟨_, _, _, hz_f⟩ := hflip hgtr1 h3V1_gt
        have hw_le : w0 ≤ c₀.sum + gr0 := by
          have : w13TopBit (3 * A₀ + 1) = w0 + w13TopBit s0 := by
            rw [← syracuseVal_mul_syracuseStep A₀, w13TopBit_mul_two_pow hs0_pos]
          omega
        have hpop_f : w13Popcount (syracuseStep V - 1 - 2 ^ (1 + w13TopBit V + gtop_r - syracuseVal V)) =
            w13Popcount (s0 - 1) + w13Popcount (3 * b2ChunkVal c₁ - 2 ^ (c₁.sum + 2)) := by
          rw [hsV_eq, hw_eq, htopV_split, htopy1, hy1_eq, hgtr1,
              show 1 + (c₀.sum + gr0 + c₁.sum) + 1 - w0 = (c₀.sum + gr0 - w0) + (c₁.sum + 2) by omega,
              pow_add 2 (c₀.sum + gr0 - w0)]
          have hle := Nat.mul_le_mul_left (2 ^ (c₀.sum + gr0 - w0)) hthr1
          have hsub : s0 + 2 ^ (c₀.sum + gr0 - w0) * (3 * b2ChunkVal c₁) - 1 -
              2 ^ (c₀.sum + gr0 - w0) * 2 ^ (c₁.sum + 2) =
              (s0 - 1) + 2 ^ (c₀.sum + gr0 - w0) * (3 * b2ChunkVal c₁ - 2 ^ (c₁.sum + 2)) := by
            have h1 : s0 + 2 ^ (c₀.sum + gr0 - w0) * (3 * b2ChunkVal c₁) - 1 =
                (s0 - 1) + 2 ^ (c₀.sum + gr0 - w0) * (3 * b2ChunkVal c₁) := by omega
            rw [h1, Nat.add_sub_assoc hle, Nat.mul_sub]
          rw [hsub]; exact w13Popcount_add_mul_two_pow _ _ _ hsA0_lt
        have hskip_b : (decide (Z_max ≤ c₀.length + 1) ||
            decide (Z_max < (if s0 = 1 then 0 else w13Popcount (stripTwos (s0 - 1))) + 1)) = false := by
          rw [← hpop_s0]
          simp [show ¬ Z_max ≤ c₀.length + 1 by omega, show ¬ Z_max < w13Popcount (s0 - 1) + 1 by omega]
        rw [hskip_b] at hB2; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hB2
        have hu_has := z2_has_upFlip hupF hsp1.1 (by omega) hthr1 (by omega)
        have hB2u := Z2UpBst.all_of_has hB2.2 hu_has
        have hskip_u : (decide (Z_max < c₀.length + 1 + (c₁.length + 1)) ||
            decide (Z_max < (if s0 = 1 then 0 else w13Popcount (stripTwos (s0 - 1))) +
              w13Popcount (3 * b2ChunkVal c₁ - 2 ^ (c₁.sum + 2)))) = false := by
          rw [← hpop_s0]
          simp [show ¬ Z_max < c₀.length + 1 + (c₁.length + 1) by omega,
                show ¬ Z_max < w13Popcount (s0 - 1) + w13Popcount (3 * b2ChunkVal c₁ - 2 ^ (c₁.sum + 2)) by omega]
        rw [hskip_u] at hB2u; simp only [Bool.false_eq_true, ↓reduceIte] at hB2u
        have hrem1_r := (b2GapsOf_sound (C := C) (by omega) hrem1.1 hrem1.2.1).1
        refine hB_finalize_flip _ c₁.sum (b2ChunkVal c₁) hgt1 (by rwa [htopy1, hy1_eq])
          (by rwa [htopy1, hy1_eq]) (by rw [htopy1, hy1_eq]) hrem1.2.2.2.2 (by rw [htopy1, hy1_eq]; exact hrem1.1)
          (fun h1 => by rw [hv_eq, hr1_eq]; simpa [h1, List.append_assoc] using hB2u)
          (fun hgt => by rw [hv_eq, hr1_eq]; simpa [ne_of_gt hgt, List.append_assoc] using hB2u)
      · -- B, r = 2, NO flip!
        have hy_lt : 3 * y1 < 2 ^ (w13TopBit y1 + gtop_r + 1) := by
          rw [htopy1, hy1_eq]
          by_cases hgt1 : gtop = 1
          · have hlt1 : 3 * b2ChunkVal c₁ < 2 ^ (c₁.sum + 2) := by omega
            exact lt_of_lt_of_le hlt1 (Nat.pow_le_pow_right (by decide) (by omega))
          · have h3hi : 3 * b2ChunkVal c₁ < 2 ^ (c₁.sum + 3) := by
              obtain ⟨_, hhi⟩ := w13TopBit_bounds (b2ChunkVal_pos c₁)
              rw [b2ChunkVal_topBit c₁ (fun g hg => (hsp1.1 g hg).1)] at hhi
              have : 2 ^ (c₁.sum + 3) = 4 * 2 ^ (c₁.sum + 1) := by
                rw [show c₁.sum + 3 = (c₁.sum + 1) + 2 by omega, pow_add]; ring
              omega
            exact lt_of_lt_of_le h3hi (Nat.pow_le_pow_right (by decide) (by omega))
        have h3V1_le : 3 * V + 1 ≤ 2 ^ (w13TopBit V + gtop_r + 1) := by
          have h3A01_lt : 3 * A₀ + 1 < 2 ^ (c₀.sum + gr0) := by
            obtain ⟨_, hhi⟩ := w13TopBit_bounds (b2ChunkVal_pos c₀)
            rw [b2ChunkVal_topBit c₀ (fun g hg => (hsp0.1 g hg).1)] at hhi
            have : 2 ^ (c₀.sum + 3) = 4 * 2 ^ (c₀.sum + 1) := by
              rw [show c₀.sum + 3 = (c₀.sum + 1) + 2 by omega, pow_add]; ring
            have : 3 * A₀ + 1 < 2 ^ (c₀.sum + 3) := by omega
            exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega))
          rw [htopV_split, hV_split,
              show c₀.sum + gr0 + w13TopBit y1 + gtop_r + 1 = (c₀.sum + gr0) + (w13TopBit y1 + gtop_r + 1) by omega,
              pow_add 2 (c₀.sum + gr0)]
          have h1 : 3 * y1 + 1 ≤ 2 ^ (w13TopBit y1 + gtop_r + 1) := by omega
          have h2 := Nat.mul_le_mul_left (2 ^ (c₀.sum + gr0)) h1
          rw [mul_add, mul_one] at h2
          calc 3 * (b2ChunkVal c₀ + 2 ^ (c₀.sum + gr0) * y1) + 1
              = (3 * b2ChunkVal c₀ + 1) + 2 ^ (c₀.sum + gr0) * (3 * y1) := by ring
            _ ≤ 2 ^ (c₀.sum + gr0) + 2 ^ (c₀.sum + gr0) * (3 * y1) := Nat.add_le_add_right (le_of_lt h3A01_lt) _
            _ ≤ _ := by rw [add_comm]; exact h2
        obtain ⟨_, _, hz_nf⟩ := hnoflip h3V1_le
        have hskip_b : (decide (Z_max ≤ c₀.length + 1) ||
            decide (Z_max < (if s0 = 1 then 0 else w13Popcount (stripTwos (s0 - 1))) + 1)) = false := by
          rw [← hpop_s0]
          simp [show ¬ Z_max ≤ c₀.length + 1 by omega, show ¬ Z_max < w13Popcount (s0 - 1) + 1 by omega]
        rw [hskip_b] at hB2; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hB2
        have hB2nf := hB2.1
        rw [← hpop_s0] at hB2nf
        simp only [show ¬ Z_max < w13Popcount (s0 - 1) + 3 by omega, ↓reduceIte] at hB2nf
        have hu_has := z2_has_upReg hupR hsp1.1 (by omega) (by omega)
        have hB2u := Z2UpBst.all_of_has hB2nf hu_has
        have hskip_u : (decide (Z_max < c₀.length + 1 + (c₁.length + 1)) ||
            decide (Z_max < w13Popcount (s0 - 1) +
              w13Popcount (3 * b2ChunkVal c₁) + 1)) = false := by
          simp [show ¬ Z_max < c₀.length + 1 + (c₁.length + 1) by omega,
                show ¬ Z_max < w13Popcount (s0 - 1) + w13Popcount (3 * b2ChunkVal c₁) + 1 by omega]
        rw [hskip_u] at hB2u; simp only [Bool.false_eq_true, ↓reduceIte] at hB2u
        have hB2gt := checkRange_sound hB2u hgt_bounds.1 hgt_bounds.2
        have hnot_fl : ¬ (gtop = 1 ∧ 2 ≤ w13TopBit (3 * b2ChunkVal c₁) - c₁.sum) := by
          intro ⟨hgt1, hd2⟩
          have hlt1 : ¬ 2 ^ (c₁.sum + 2) ≤ 3 * b2ChunkVal c₁ := fun h => hfl ⟨hgt1, h⟩
          have hd_eq2 : w13TopBit (3 * b2ChunkVal c₁) - c₁.sum = 2 := by omega
          exact hlt1 ((b2_mul3_delta_eq_two_iff (fun g hg => (hsp1.1 g hg).1)).mpr hd_eq2)
        simp only [hnot_fl, ↓reduceIte] at hB2gt
        have h3c1_r := (b2GapsOf_sound (C := C) (by omega)
          (show 0 < 3 * b2ChunkVal c₁ by have := b2ChunkVal_pos c₁; omega)
          (by have := b2ChunkVal_odd c₁ (fun g hg => (hsp1.1 g hg).1); omega)).1
        refine hB_finalize_nf _ c₁.sum (b2ChunkVal c₁) hy_lt (by rwa [hy1_eq])
          (by rw [htopy1, hy1_eq]) h3c1_bounds.1 h3c1_bounds.2
          (fun h1 => by rw [hv_eq, hr1_eq]; simpa [h1, List.append_assoc] using hB2gt)
          (fun hgt => by rw [hv_eq, hr1_eq]; simpa [ne_of_gt hgt, List.append_assoc] using hB2gt)
    | some r2 =>
      -- B, r ≥ 3: v_gaps = c₀ ++ C :: c₁ ++ C :: r2!
      rw [h1] at hsp1
      set c₁ := (b2SplitFirst C r1).1
      obtain ⟨hr1_eq, hr2_valid⟩ := hsp1.2
      rw [hr1_eq] at hy1 hv_len
      obtain ⟨hδ1, gr1, hgr1_C, y2, hy2, hy1_split, htopy1_split, hpop3_2, hcat2⟩ :=
        b2_mul3_carry_isolation hC3 hsp1.1 hy1
      have hp3_1 : 2 ≤ w13Popcount (3 * b2ChunkVal c₁) := w13Popcount_three_mul_ge_two (b2ChunkVal_pos c₁)
      have h3A1_lt : 3 * b2ChunkVal c₁ < 2 ^ (c₁.sum + gr1) := by
        obtain ⟨_, hhi⟩ := w13TopBit_bounds (b2ChunkVal_pos c₁)
        rw [b2ChunkVal_topBit c₁ (fun g hg => (hsp1.1 g hg).1)] at hhi
        have : 3 * b2ChunkVal c₁ < 2 ^ (c₁.sum + 3) := by
          have : 2 ^ (c₁.sum + 3) = 4 * 2 ^ (c₁.sum + 1) := by
            rw [show c₁.sum + 3 = (c₁.sum + 1) + 2 by omega, pow_add]; ring
          omega
        exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega))
      have hsp2 := b2SplitFirst_spec hr2_valid
      dsimp only at hsp2
      cases h2 : (b2SplitFirst C r2).2 with
      | none =>
        -- B, r = 3: v_gaps = c₀ ++ C :: c₁ ++ C :: c₂!
        rw [h2] at hsp2
        set c₂ := (b2SplitFirst C r2).1
        have hr2_eq : r2 = c₂ := hsp2.2
        rw [hr2_eq] at hy2 hv_len
        have hy2_eq : y2 = b2ChunkVal c₂ := b2Realizes_no_cap hsp2.1 hy2
        have htopy2 : w13TopBit y2 = c₂.sum := by rw [hy2_eq]; exact b2ChunkVal_topBit c₂ (fun g hg => (hsp2.1 g hg).1)
        have hlen3 : c₀.length + 1 + (c₁.length + 1) + (c₂.length + 1) ≤ Z_max := by simp at hv_len; omega
        have hp3_2 : 2 ≤ w13Popcount (3 * b2ChunkVal c₂) := w13Popcount_three_mul_ge_two (b2ChunkVal_pos c₂)
        rw [hy2_eq] at hpop3_2
        have h3y1_eq : 3 * y1 = 3 * b2ChunkVal c₁ + 2 ^ (c₁.sum + gr1) * (3 * b2ChunkVal c₂) := by
          rw [hy1_split, hy2_eq]; ring
        have h3c2_bounds : c₂.sum + 1 ≤ w13TopBit (3 * b2ChunkVal c₂) ∧ w13TopBit (3 * b2ChunkVal c₂) ≤ c₂.sum + 2 := by
          obtain ⟨hlo, hhi⟩ := w13TopBit_bounds (b2ChunkVal_pos c₂)
          rw [b2ChunkVal_topBit c₂ (fun g hg => (hsp2.1 g hg).1)] at hlo hhi
          have h1 : 2 ^ (c₂.sum + 1) ≤ 3 * b2ChunkVal c₂ := by rw [pow_succ']; omega
          have h2 : 3 * b2ChunkVal c₂ < 2 ^ (c₂.sum + 3) := by
            have : 2 ^ (c₂.sum + 3) = 4 * 2 ^ (c₂.sum + 1) := by
              rw [show c₂.sum + 3 = (c₂.sum + 1) + 2 by omega, pow_add]; ring
            omega
          obtain ⟨hl3, hh3⟩ := w13TopBit_bounds (show 0 < 3 * b2ChunkVal c₂ by have := b2ChunkVal_pos c₂; omega)
          constructor
          · by_contra hlt; have : 2 ^ (w13TopBit (3 * b2ChunkVal c₂) + 1) ≤ 2 ^ (c₂.sum + 1) := Nat.pow_le_pow_right (by decide) (by omega); omega
          · by_contra hgt'; have : 2 ^ (c₂.sum + 3) ≤ 2 ^ w13TopBit (3 * b2ChunkVal c₂) := Nat.pow_le_pow_right (by decide) (by omega); omega
        have hcb := z2AllChunks_sound hsp0.1 (by omega) hbots
        unfold checkZ2Bot at hcb; simp only [Bool.and_eq_true] at hcb
        have hB3 := hcb.1.2
        by_cases hfl : gtop = 1 ∧ 2 ^ (c₂.sum + 2) ≤ 3 * b2ChunkVal c₂
        · -- B, r = 3, top_flip!
          obtain ⟨hgt1, hthr2⟩ := hfl
          have hgtr1 : gtop_r = 1 := by omega
          have hrem2 := z2_rem_top_props (fun g hg => (hsp2.1 g hg).1) hthr2
          have hthr_y1 : 2 ^ (w13TopBit y1 + 2) ≤ 3 * y1 := by
            rw [h3y1_eq, htopy1_split, htopy2,
                show c₁.sum + gr1 + c₂.sum + 2 = (c₁.sum + gr1) + (c₂.sum + 2) by omega,
                pow_add 2 (c₁.sum + gr1)]
            have := Nat.mul_le_mul_left (2 ^ (c₁.sum + gr1)) hthr2; omega
          have hsub_y1 : 3 * y1 - 2 ^ (w13TopBit y1 + 2) =
              3 * b2ChunkVal c₁ + 2 ^ (c₁.sum + gr1) * (3 * b2ChunkVal c₂ - 2 ^ (c₂.sum + 2)) := by
            rw [h3y1_eq, htopy1_split, htopy2,
                show c₁.sum + gr1 + c₂.sum + 2 = (c₁.sum + gr1) + (c₂.sum + 2) by omega,
                pow_add 2 (c₁.sum + gr1), Nat.mul_sub,
                Nat.add_sub_assoc (Nat.mul_le_mul_left (2 ^ (c₁.sum + gr1)) hthr2)]
          have h3V1_gt : 2 ^ (w13TopBit V + 2) < 3 * V + 1 := by
            rw [htopV_split, hV_split,
                show c₀.sum + gr0 + w13TopBit y1 + 2 = (c₀.sum + gr0) + (w13TopBit y1 + 2) by omega,
                pow_add 2 (c₀.sum + gr0)]
            have h2 := Nat.mul_le_mul_left (2 ^ (c₀.sum + gr0)) hthr_y1
            have hpos := b2ChunkVal_pos c₀
            have : 3 * (b2ChunkVal c₀ + 2 ^ (c₀.sum + gr0) * y1) + 1 = (3 * b2ChunkVal c₀ + 1) + 2 ^ (c₀.sum + gr0) * (3 * y1) := by ring
            rw [this]; exact lt_of_le_of_lt h2 (Nat.lt_add_of_pos_left (by omega))
          obtain ⟨_, _, _, hz_f⟩ := hflip hgtr1 h3V1_gt
          have hw_le : w0 ≤ c₀.sum + gr0 := by
            have : w13TopBit (3 * A₀ + 1) = w0 + w13TopBit s0 := by
              rw [← syracuseVal_mul_syracuseStep A₀, w13TopBit_mul_two_pow hs0_pos]
            omega
          have hpop_f : w13Popcount (syracuseStep V - 1 - 2 ^ (1 + w13TopBit V + gtop_r - syracuseVal V)) =
              w13Popcount (s0 - 1) + w13Popcount (3 * b2ChunkVal c₁) +
              w13Popcount (3 * b2ChunkVal c₂ - 2 ^ (c₂.sum + 2)) := by
            rw [hsV_eq, hw_eq, htopV_split, hgtr1,
                show 1 + (c₀.sum + gr0 + w13TopBit y1) + 1 - w0 = (c₀.sum + gr0 - w0) + (w13TopBit y1 + 2) by omega,
                pow_add 2 (c₀.sum + gr0 - w0)]
            have hle := Nat.mul_le_mul_left (2 ^ (c₀.sum + gr0 - w0)) hthr_y1
            have hsub : s0 + 2 ^ (c₀.sum + gr0 - w0) * (3 * y1) - 1 -
                2 ^ (c₀.sum + gr0 - w0) * 2 ^ (w13TopBit y1 + 2) =
                (s0 - 1) + 2 ^ (c₀.sum + gr0 - w0) * (3 * y1 - 2 ^ (w13TopBit y1 + 2)) := by
              have h1 : s0 + 2 ^ (c₀.sum + gr0 - w0) * (3 * y1) - 1 =
                  (s0 - 1) + 2 ^ (c₀.sum + gr0 - w0) * (3 * y1) := by omega
              rw [h1, Nat.add_sub_assoc hle, Nat.mul_sub]
            rw [hsub, w13Popcount_add_mul_two_pow _ _ _ hsA0_lt, hsub_y1,
                w13Popcount_add_mul_two_pow _ _ _ h3A1_lt]; omega
          have hskip_b : (decide (Z_max - 1 ≤ c₀.length + 1) ||
              decide (Z_max < (if s0 = 1 then 0 else w13Popcount (stripTwos (s0 - 1))) + 3)) = false := by
            rw [← hpop_s0]
            simp [show ¬ Z_max - 1 ≤ c₀.length + 1 by omega, show ¬ Z_max < w13Popcount (s0 - 1) + 3 by omega]
          rw [hskip_b] at hB3; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hB3
          have hu1_has := z2_has_upReg hupR hsp1.1 (by omega) (by omega)
          have hu2_has := z2_has_upFlip hupF hsp2.1 (by omega) hthr2 (by omega)
          have hB3u1 := Z2UpBst.all_of_has hB3.2 hu1_has
          have hskip_u1 : (decide (Z_max ≤ c₀.length + 1 + (c₁.length + 1)) ||
              decide (Z_max < (if s0 = 1 then 0 else w13Popcount (stripTwos (s0 - 1))) +
                w13Popcount (3 * b2ChunkVal c₁) + 1)) = false := by
            rw [← hpop_s0]
            simp [show ¬ Z_max ≤ c₀.length + 1 + (c₁.length + 1) by omega,
                  show ¬ Z_max < w13Popcount (s0 - 1) + w13Popcount (3 * b2ChunkVal c₁) + 1 by omega]
          rw [hskip_u1] at hB3u1; simp only [Bool.false_eq_true, ↓reduceIte] at hB3u1
          have hB3u2 := Z2UpBst.all_of_has hB3u1 hu2_has
          have hskip_u2 : (decide (Z_max < c₀.length + 1 + (c₁.length + 1) + (c₂.length + 1)) ||
              decide (Z_max < (if s0 = 1 then 0 else w13Popcount (stripTwos (s0 - 1))) +
                w13Popcount (3 * b2ChunkVal c₁) +
                w13Popcount (3 * b2ChunkVal c₂ - 2 ^ (c₂.sum + 2)))) = false := by
            rw [← hpop_s0]
            simp [show ¬ Z_max < c₀.length + 1 + (c₁.length + 1) + (c₂.length + 1) by omega,
                  show ¬ Z_max < w13Popcount (s0 - 1) + w13Popcount (3 * b2ChunkVal c₁) +
                    w13Popcount (3 * b2ChunkVal c₂ - 2 ^ (c₂.sum + 2)) by omega]
          rw [hskip_u2] at hB3u2; simp only [Bool.false_eq_true, ↓reduceIte] at hB3u2
          have hrem2_r := (b2GapsOf_sound (C := C) (by omega) hrem2.1 hrem2.2.1).1
          obtain ⟨ng2, hng2_lo, hng2_hi, hcat_mid⟩ :=
            hcat2 _ (3 * b2ChunkVal c₂ - 2 ^ (c₂.sum + 2)) hrem2_r (by rw [hy2_eq]; omega)
          rw [← hsub_y1] at hcat_mid
          have htop_rem_y1 : w13TopBit (3 * y1 - 2 ^ (w13TopBit y1 + 2)) =
              c₁.sum + gr1 + w13TopBit (3 * b2ChunkVal c₂ - 2 ^ (c₂.sum + 2)) := by
            rw [hsub_y1]; exact w13TopBit_add_mul_two_pow h3A1_lt hrem2.1
          refine hB_finalize_flip _ c₂.sum (b2ChunkVal c₂) hgt1 hthr_y1 hcat_mid
            (by rw [htop_rem_y1, htopy1_split, htopy2]; omega) hrem2.2.2.2.2
            (by rw [hsub_y1]; exact Nat.add_pos_right _ (Nat.mul_pos (Nat.two_pow_pos _) hrem2.1))
            (fun h1 => by
              simp only [h1, ↓reduceIte] at hB3u2
              rw [hv_eq, hr1_eq, hr2_eq]
              -- swap checkRange order: outer is ng0, inner is ng2!
              have hsw : ∀ ng0, C - (w13TopBit (3 * A₀ + 1) - c₀.sum) ≤ ng0 → ng0 ≤ C →
                  decide (tree.get (keyZ2 C (ng0 :: (b2GapsOf C (3 * b2ChunkVal c₁) ++ ng2 :: b2GapsOf C (3 * b2ChunkVal c₂ - 2 ^ (c₂.sum + 2))) ++
                    [min (c₂.sum + 2 - w13TopBit (3 * b2ChunkVal c₂ - 2 ^ (c₂.sum + 2))) C])) <
                    tree.get (keyZ2 C (1 :: (c₀ ++ C :: (c₁ ++ C :: c₂)) ++ [1]))) = true := by
                intro ng0 hlo hhi
                have h1' := checkRange_sound hB3u2 hlo hhi
                have h2' := checkRange_sound h1' hng2_lo hng2_hi
                simpa [List.append_assoc] using h2'
              -- prove checkRange from pointwise hsw!
              have hcr : ∀ lo hi (p : ℕ → Bool), (∀ x, lo ≤ x → x ≤ hi → p x = true) → checkRange lo hi p = true := by
                intro lo hi p hp; unfold checkRange; split_ifs with hlt
                · rfl
                · have haux : ∀ cnt cur, (∀ x, cur ≤ x → x < cur + cnt → p x = true) → checkRangeAux p cnt cur = true := by
                    intro cnt; induction cnt with
                    | zero => intro _ _; rfl
                    | succ cnt ih =>
                      intro cur hcur; simp only [checkRangeAux, Bool.and_eq_true]
                      exact ⟨hcur cur le_rfl (by omega), ih (cur + 1) (fun x hx1 hx2 => hcur x (by omega) (by omega))⟩
                  exact haux _ _ (fun x hx1 hx2 => hp x hx1 (by omega))
              exact hcr _ _ _ hsw)
            (fun hgt => by
              simp only [ne_of_gt hgt, ↓reduceIte] at hB3u2
              rw [hv_eq, hr1_eq, hr2_eq]
              have hcr : ∀ lo hi (p : ℕ → Bool), (∀ x, lo ≤ x → x ≤ hi → p x = true) → checkRange lo hi p = true := by
                intro lo hi p hp; unfold checkRange; split_ifs with hlt
                · rfl
                · have haux : ∀ cnt cur, (∀ x, cur ≤ x → x < cur + cnt → p x = true) → checkRangeAux p cnt cur = true := by
                    intro cnt; induction cnt with
                    | zero => intro _ _; rfl
                    | succ cnt ih =>
                      intro cur hcur; simp only [checkRangeAux, Bool.and_eq_true]
                      exact ⟨hcur cur le_rfl (by omega), ih (cur + 1) (fun x hx1 hx2 => hcur x (by omega) (by omega))⟩
                  exact haux _ _ (fun x hx1 hx2 => hp x hx1 (by omega))
              exact hcr _ _ _ fun ng1 hlo hhi => by
                have h1' := checkRange_sound hB3u2 hlo hhi
                have h2' := checkRange_sound h1' hng2_lo hng2_hi
                simpa [List.append_assoc] using h2')
        · -- B, r = 3, NO flip!
          have hy_lt : 3 * y1 < 2 ^ (w13TopBit y1 + gtop_r + 1) := by
            rw [h3y1_eq, htopy1_split, htopy2,
                show c₁.sum + gr1 + c₂.sum + gtop_r + 1 = (c₁.sum + gr1) + (c₂.sum + gtop_r + 1) by omega,
                pow_add 2 (c₁.sum + gr1)]
            by_cases hgt1 : gtop = 1
            · have hlt2 : 3 * b2ChunkVal c₂ < 2 ^ (c₂.sum + 2) := by omega
              have h1 : 3 * b2ChunkVal c₂ + 1 ≤ 2 ^ (c₂.sum + gtop_r + 1) := by
                have : 2 ^ (c₂.sum + 2) ≤ 2 ^ (c₂.sum + gtop_r + 1) := Nat.pow_le_pow_right (by decide) (by omega)
                omega
              have h2 := Nat.mul_le_mul_left (2 ^ (c₁.sum + gr1)) h1
              rw [mul_add, mul_one] at h2
              exact lt_of_lt_of_le (Nat.add_lt_add_right h3A1_lt _) (by rw [add_comm]; exact h2)
            · have h3hi : 3 * b2ChunkVal c₂ < 2 ^ (c₂.sum + 3) := by
                obtain ⟨_, hhi⟩ := w13TopBit_bounds (b2ChunkVal_pos c₂)
                rw [b2ChunkVal_topBit c₂ (fun g hg => (hsp2.1 g hg).1)] at hhi
                have : 2 ^ (c₂.sum + 3) = 4 * 2 ^ (c₂.sum + 1) := by
                  rw [show c₂.sum + 3 = (c₂.sum + 1) + 2 by omega, pow_add]; ring
                omega
              have h1 : 3 * b2ChunkVal c₂ + 1 ≤ 2 ^ (c₂.sum + gtop_r + 1) := by
                have : 2 ^ (c₂.sum + 3) ≤ 2 ^ (c₂.sum + gtop_r + 1) := Nat.pow_le_pow_right (by decide) (by omega)
                omega
              have h2 := Nat.mul_le_mul_left (2 ^ (c₁.sum + gr1)) h1
              rw [mul_add, mul_one] at h2
              exact lt_of_lt_of_le (Nat.add_lt_add_right h3A1_lt _) (by rw [add_comm]; exact h2)
          have h3V1_le : 3 * V + 1 ≤ 2 ^ (w13TopBit V + gtop_r + 1) := by
            have h3A01_lt : 3 * A₀ + 1 < 2 ^ (c₀.sum + gr0) := by
              obtain ⟨_, hhi⟩ := w13TopBit_bounds (b2ChunkVal_pos c₀)
              rw [b2ChunkVal_topBit c₀ (fun g hg => (hsp0.1 g hg).1)] at hhi
              have : 2 ^ (c₀.sum + 3) = 4 * 2 ^ (c₀.sum + 1) := by
                rw [show c₀.sum + 3 = (c₀.sum + 1) + 2 by omega, pow_add]; ring
              have : 3 * A₀ + 1 < 2 ^ (c₀.sum + 3) := by omega
              exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega))
            rw [htopV_split, hV_split,
                show c₀.sum + gr0 + w13TopBit y1 + gtop_r + 1 = (c₀.sum + gr0) + (w13TopBit y1 + gtop_r + 1) by omega,
                pow_add 2 (c₀.sum + gr0)]
            have h1 : 3 * y1 + 1 ≤ 2 ^ (w13TopBit y1 + gtop_r + 1) := by omega
            have h2 := Nat.mul_le_mul_left (2 ^ (c₀.sum + gr0)) h1
            rw [mul_add, mul_one] at h2
            calc 3 * (b2ChunkVal c₀ + 2 ^ (c₀.sum + gr0) * y1) + 1
                = (3 * b2ChunkVal c₀ + 1) + 2 ^ (c₀.sum + gr0) * (3 * y1) := by ring
              _ ≤ 2 ^ (c₀.sum + gr0) + 2 ^ (c₀.sum + gr0) * (3 * y1) := Nat.add_le_add_right (le_of_lt h3A01_lt) _
              _ ≤ _ := by rw [add_comm]; exact h2
          obtain ⟨_, _, hz_nf⟩ := hnoflip h3V1_le
          have hskip_b : (decide (Z_max - 1 ≤ c₀.length + 1) ||
              decide (Z_max < (if s0 = 1 then 0 else w13Popcount (stripTwos (s0 - 1))) + 3)) = false := by
            rw [← hpop_s0]
            simp [show ¬ Z_max - 1 ≤ c₀.length + 1 by omega, show ¬ Z_max < w13Popcount (s0 - 1) + 3 by omega]
          rw [hskip_b] at hB3; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hB3
          have hB3nf := hB3.1
          rw [← hpop_s0] at hB3nf
          simp only [show ¬ Z_max < w13Popcount (s0 - 1) + 5 by omega, ↓reduceIte] at hB3nf
          have hu1_has := z2_has_upReg hupR hsp1.1 (by omega) (by omega)
          have hu2_has := z2_has_upReg hupR hsp2.1 (by omega) (by omega)
          have hB3u1 := Z2UpBst.all_of_has hB3nf hu1_has
          have hskip_u1 : (decide (Z_max ≤ c₀.length + 1 + (c₁.length + 1)) ||
              decide (Z_max < w13Popcount (s0 - 1) +
                w13Popcount (3 * b2ChunkVal c₁) + 3)) = false := by
            simp [show ¬ Z_max ≤ c₀.length + 1 + (c₁.length + 1) by omega,
                  show ¬ Z_max < w13Popcount (s0 - 1) + w13Popcount (3 * b2ChunkVal c₁) + 3 by omega]
          rw [hskip_u1] at hB3u1; simp only [Bool.false_eq_true, ↓reduceIte] at hB3u1
          have hB3u2 := Z2UpBst.all_of_has hB3u1 hu2_has
          have hskip_u2 : (decide (Z_max < c₀.length + 1 + (c₁.length + 1) + (c₂.length + 1)) ||
              decide (Z_max < w13Popcount (s0 - 1) +
                w13Popcount (3 * b2ChunkVal c₁) + w13Popcount (3 * b2ChunkVal c₂) + 1)) = false := by
            simp [show ¬ Z_max < c₀.length + 1 + (c₁.length + 1) + (c₂.length + 1) by omega,
                  show ¬ Z_max < w13Popcount (s0 - 1) + w13Popcount (3 * b2ChunkVal c₁) +
                    w13Popcount (3 * b2ChunkVal c₂) + 1 by omega]
          rw [hskip_u2] at hB3u2; simp only [Bool.false_eq_true, ↓reduceIte] at hB3u2
          have hB3gt := checkRange_sound hB3u2 hgt_bounds.1 hgt_bounds.2
          have hnot_fl : ¬ (gtop = 1 ∧ 2 ≤ w13TopBit (3 * b2ChunkVal c₂) - c₂.sum) := by
            intro ⟨hgt1, hd2⟩
            have hlt2 : ¬ 2 ^ (c₂.sum + 2) ≤ 3 * b2ChunkVal c₂ := fun h => hfl ⟨hgt1, h⟩
            have hd_eq2 : w13TopBit (3 * b2ChunkVal c₂) - c₂.sum = 2 := by omega
            exact hlt2 ((b2_mul3_delta_eq_two_iff (fun g hg => (hsp2.1 g hg).1)).mpr hd_eq2)
          simp only [hnot_fl, ↓reduceIte] at hB3gt
          have h3c2_r := (b2GapsOf_sound (C := C) (by omega)
            (show 0 < 3 * b2ChunkVal c₂ by have := b2ChunkVal_pos c₂; omega)
            (by have := b2ChunkVal_odd c₂ (fun g hg => (hsp2.1 g hg).1); omega)).1
          obtain ⟨ng2, hng2_lo, hng2_hi, hcat_mid⟩ := hcat2 _ (3 * b2ChunkVal c₂) h3c2_r (by rw [hy2_eq])
          rw [← h3y1_eq] at hcat_mid
          have htop_3y1 : w13TopBit (3 * y1) = c₁.sum + gr1 + w13TopBit (3 * b2ChunkVal c₂) := by
            rw [h3y1_eq]; exact w13TopBit_add_mul_two_pow h3A1_lt (by have := b2ChunkVal_pos c₂; omega)
          have hcr : ∀ lo hi (p : ℕ → Bool), (∀ x, lo ≤ x → x ≤ hi → p x = true) → checkRange lo hi p = true := by
            intro lo hi p hp; unfold checkRange; split_ifs with hlt
            · rfl
            · have haux : ∀ cnt cur, (∀ x, cur ≤ x → x < cur + cnt → p x = true) → checkRangeAux p cnt cur = true := by
                intro cnt; induction cnt with
                | zero => intro _ _; rfl
                | succ cnt ih =>
                  intro cur hcur; simp only [checkRangeAux, Bool.and_eq_true]
                  exact ⟨hcur cur le_rfl (by omega), ih (cur + 1) (fun x hx1 hx2 => hcur x (by omega) (by omega))⟩
              exact haux _ _ (fun x hx1 hx2 => hp x hx1 (by omega))
          refine hB_finalize_nf _ c₂.sum (b2ChunkVal c₂) hy_lt hcat_mid
            (by rw [htop_3y1, htopy1_split, htopy2]; omega) h3c2_bounds.1 h3c2_bounds.2
            (fun h1 => by
              simp only [h1, ↓reduceIte] at hB3gt
              rw [hv_eq, hr1_eq, hr2_eq]
              exact hcr _ _ _ fun ng0 hlo0 hhi0 => hcr _ _ _ fun ne hloe hhie => by
                have h1' := checkRange_sound hB3gt hlo0 hhi0
                have h2' := checkRange_sound h1' hng2_lo hng2_hi
                have h3' := checkRange_sound h2' hloe hhie
                simpa [List.append_assoc] using h3')
            (fun hgt => by
              simp only [ne_of_gt hgt, ↓reduceIte] at hB3gt
              rw [hv_eq, hr1_eq, hr2_eq]
              exact hcr _ _ _ fun ng1 hlo1 hhi1 => hcr _ _ _ fun ne hloe hhie => by
                have h1' := checkRange_sound hB3gt hlo1 hhi1
                have h2' := checkRange_sound h1' hng2_lo hng2_hi
                have h3' := checkRange_sound h2' hloe hhie
                simpa [List.append_assoc] using h3')
      | some r3 =>
        exact checkZ2Bot_sound_B_ge4 hZ hC hupR hupF hbots hg0_pos hg0_cap hgt_pos hgt_cap hV_orig hs hlen hsx_gt1 hz_sx hg0_not_ge2 h0 h1 h2
/-- **Unified Soundness Theorem for `checkZ2Bot`** (covers BOTH `z₂ ≤ 4, C = 5` AND `z₂ ≤ 5, C = 6`!). -/
private theorem checkZ2Bot_sound {Z_max C : ℕ} {tree : RankBst} {upReg upFlip : Z2UpBst}
    (hZ : Z_max = 4 ∨ Z_max = 5) (hC : 5 ≤ C)
    (hmers : checkZ2Mersenne C tree = true)
    (hupR : z2AllFrom C (z2CheckUpRegIn Z_max C upReg) (Z_max - 2) [] 1 1 0 1 = true)
    (hupF : z2AllFrom C (z2CheckUpFlipIn Z_max C upFlip) (Z_max - 2) [] 1 1 0 1 = true)
    (hbots : z2AllFrom C (checkZ2Bot Z_max C tree upReg upFlip) (Z_max - 1) [] 1 1 0 1 = true) :
    ∀ s x, Z2Realizes C s x → (∀ g ∈ s, 1 ≤ g ∧ g ≤ C) → s.length - 1 ≤ Z_max →
      1 < syracuseStep x → w13ZeroBits (syracuseStep x) ≤ Z_max →
      ∃ s', Z2Realizes C s' (syracuseStep x) ∧ (∀ g ∈ s', 1 ≤ g ∧ g ≤ C) ∧
        s'.length - 1 ≤ Z_max ∧ tree.get (keyZ2 C s') < tree.get (keyZ2 C s) := by
  intro s x hreal hs hlen hsx_gt1 hz_sx
  have hC2 : 2 ≤ C := by omega
  cases hreal with
  | mersenne g L hL hg =>
    obtain ⟨_, hr'⟩ := z2_step_mersenne (C := C) (by omega) hL
    unfold checkZ2Mersenne at hmers
    simp only [Bool.and_eq_true] at hmers
    have hg_bounds : 2 ≤ g ∧ g ≤ C := by subst hg; exact ⟨Nat.le_min.mpr ⟨by omega, by omega⟩, Nat.min_le_right _ _⟩
    have hrank : tree.get (keyZ2 C [min L C, 1]) < tree.get (keyZ2 C [g]) := by
      by_cases hlt : L + 1 < C
      · have hg_eq : g = L + 1 := by omega
        have hminL : min L C = g - 1 := by omega
        rw [hminL]
        have h1 := checkRange_sound hmers.1.1 hg_bounds.1 (show g ≤ C - 1 by omega)
        rwa [decide_eq_true_eq] at h1
      · have hg_eq : g = C := by omega
        rw [hg_eq]
        by_cases hL_eq : L = C - 1
        · have hminL : min L C = C - 1 := by omega
          rw [hminL]; exact decide_eq_true_eq.mp hmers.1.2
        · have hminL : min L C = C := by omega
          rw [hminL]; exact decide_eq_true_eq.mp hmers.2
    refine ⟨[min L C, 1], hr', (z2Realizes_props hC2 hr').2.2.2, by simp; omega, hrank⟩
  | withZeros g₀ gtop v_gaps g₀_r gtop_r V hg0_pos hg0_cap hgt_pos hgt_cap hV =>
    by_cases hg0_ge2 : 2 ≤ g₀
    · cases h0 : (b2SplitFirst C v_gaps).2 with
      | none => exact checkZ2Bot_sound_A_r1 hC hbots hg0_pos hg0_cap hgt_pos hgt_cap hV hs hlen hz_sx hg0_ge2 h0
      | some r1 => exact checkZ2Bot_sound_A_ge2 hZ hC hupR hupF hbots hg0_pos hg0_cap hgt_pos hgt_cap hV hs hlen hz_sx hg0_ge2 h0
    · cases h0 : (b2SplitFirst C v_gaps).2 with
      | none => exact checkZ2Bot_sound_B_r1 hC hbots hg0_pos hg0_cap hgt_pos hgt_cap hV hs hlen hsx_gt1 hz_sx hg0_ge2 h0
      | some r1 => exact checkZ2Bot_sound_B_ge2 hZ hC hupR hupF hbots hg0_pos hg0_cap hgt_pos hgt_cap hV hs hlen hsx_gt1 hz_sx hg0_ge2 h0

private theorem z2_escape_of_step {C Z_max M : ℕ} {tree : RankBst}
    (hC : 2 ≤ C) (hmax : tree.maxLe M = true)
    (hstep : ∀ s x, Z2Realizes C s x → (∀ g ∈ s, 1 ≤ g ∧ g ≤ C) → s.length - 1 ≤ Z_max →
      1 < syracuseStep x → w13ZeroBits (syracuseStep x) ≤ Z_max →
      ∃ s', Z2Realizes C s' (syracuseStep x) ∧ (∀ g ∈ s', 1 ≤ g ∧ g ≤ C) ∧
        s'.length - 1 ≤ Z_max ∧ tree.get (keyZ2 C s') < tree.get (keyZ2 C s))
    {x : ℕ} (hodd : x % 2 = 1) (hgt : 1 < x) :
    ∃ i ≤ M + 1, syracuseIter i x = 1 ∨ Z_max + 1 ≤ w13ZeroBits (syracuseIter i x) := by
  have hind : ∀ n x s, 1 < x → x % 2 = 1 → Z2Realizes C s x →
      (∀ g ∈ s, 1 ≤ g ∧ g ≤ C) → s.length - 1 ≤ Z_max →
      (∀ i ≤ n, 1 < syracuseIter i x ∧ w13ZeroBits (syracuseIter i x) ≤ Z_max) →
      n ≤ tree.get (keyZ2 C s) := by
    intro n; induction n with
    | zero => intros; exact Nat.zero_le _
    | succ n ih =>
      intro x s _ _ hreal hs hlen hstay
      have h1 := hstay 1 (by omega)
      rw [show syracuseIter 1 x = syracuseStep x by rfl] at h1
      obtain ⟨s', hr', hg', hl', hlt⟩ := hstep s x hreal hs hlen h1.1 h1.2
      have hstay' : ∀ i ≤ n, 1 < syracuseIter i (syracuseStep x) ∧
          w13ZeroBits (syracuseIter i (syracuseStep x)) ≤ Z_max := by
        intro i hi; rw [← syracuseIter_succ]; exact hstay (i + 1) (by omega)
      have hle := ih (syracuseStep x) s' h1.1 (syracuseStep_mod_two x) hr' hg' hl' hstay'
      omega
  by_contra hnone
  push Not at hnone
  have hstay : ∀ i ≤ M + 1, 1 < syracuseIter i x ∧ w13ZeroBits (syracuseIter i x) ≤ Z_max := by
    intro i hi
    obtain ⟨hne1, hlt⟩ := hnone i hi
    have hodd_i := syracuseIter_mod_two hodd i
    exact ⟨by omega, by omega⟩
  obtain ⟨hr0, hg0⟩ := z2GapsOf_sound hC hodd hgt
  have hlen0 : (z2GapsOf C x).length - 1 ≤ Z_max := by
    have h1 := (z2Realizes_props hC hr0).2.2.1
    have h2 := (hstay 0 (by omega)).2
    rw [syracuseIter_zero] at h2; omega
  have hM1 := hind (M + 1) x (z2GapsOf C x) hgt hodd hr0 hg0 hlen0 hstay
  have hM := RankBst.get_le_of_maxLe hmax (keyZ2 C (z2GapsOf C x))
  omega

private def z2Tree4 : RankBst :=
  open RankBst in
  N 1628 3 (N 316 1 (N 115 10 (N 43 5 (N 20 5 (N 11 3 (N 5 3 (N 3 4 (L 2 1) (L 4 4)) (N 9 4 (L 8 1) (L
  10 4))) (N 16 14 (N 14 5 (L 13 3) (L 15 9)) (N 19 3 (L 17 6) (E)))) (N 28 1 (N 25 2 (N 22 1 (L 21 1)
  (L 23 1)) (N 27 1 (L 26 8) (E))) (N 33 1 (N 31 2 (L 29 1) (L 32 3)) (N 35 1 (L 34 1) (E))))) (N 62 5
  (N 53 3 (N 47 1 (N 45 1 (L 44 6) (L 46 1)) (N 51 4 (L 50 1) (L 52 4))) (N 58 14 (N 56 5 (L 55 3) (L 57
  9)) (N 61 3 (L 59 6) (E)))) (N 70 1 (N 67 2 (N 64 1 (L 63 1) (L 65 1)) (N 69 1 (L 68 8) (E))) (N 81 1
  (N 79 5 (L 71 1) (L 80 6)) (N 83 1 (L 82 1) (E)))))) (N 275 1 (N 259 2 (N 154 1 (N 119 1 (N 117 1 (L
  116 3) (L 118 1)) (N 152 3 (L 151 2) (L 153 1))) (N 189 1 (N 187 2 (L 155 1) (L 188 3)) (N 191 1 (L
  190 1) (E)))) (N 267 1 (N 263 4 (N 261 1 (L 260 6) (L 262 4)) (N 266 3 (L 265 4) (E))) (N 272 6 (N 269
  1 (L 268 1) (L 271 8)) (N 274 1 (L 273 1) (E))))) (N 298 1 (N 284 3 (N 280 1 (N 278 6 (L 277 13) (L
  279 1)) (N 283 5 (L 281 1) (E))) (N 295 5 (N 286 1 (L 285 1) (L 287 1)) (N 297 1 (L 296 6) (E)))) (N
  308 5 (N 304 4 (N 302 1 (L 299 1) (L 303 4)) (N 307 3 (L 305 3) (E))) (N 313 3 (N 310 14 (L 309 9) (L
  311 6)) (N 315 1 (L 314 5) (E))))))) (N 915 1 (N 483 1 (N 370 1 (N 332 6 (N 321 1 (N 319 2 (L 317 1)
  (L 320 8)) (N 323 1 (L 322 1) (L 331 5))) (N 367 10 (N 334 1 (L 333 1) (L 335 1)) (N 369 1 (L 368 3)
  (E)))) (N 475 2 (N 405 1 (N 403 2 (L 371 1) (L 404 3)) (N 407 1 (L 406 1) (E))) (N 479 4 (N 477 1 (L
  476 6) (L 478 4)) (N 482 3 (L 481 4) (E))))) (N 699 1 (N 691 1 (N 547 2 (N 485 1 (L 484 1) (L 511 2))
  (N 619 2 (L 583 2) (E))) (N 695 1 (N 693 1 (L 692 1) (L 694 1)) (N 698 3 (L 697 7) (E)))) (N 907 1 (N
  763 2 (N 701 1 (L 700 1) (L 727 2)) (N 835 1 (L 799 1) (E))) (N 911 1 (N 909 1 (L 908 1) (L 910 1)) (N
  914 2 (L 913 2) (E)))))) (N 1564 1 (N 1132 1 (N 1124 1 (N 979 2 (N 917 1 (L 916 1) (L 943 2)) (N 1051
  1 (L 1015 1) (L 1123 1))) (N 1129 2 (N 1126 1 (L 1125 1) (L 1127 1)) (N 1131 1 (L 1130 2) (E)))) (N
  1556 7 (N 1231 1 (N 1159 2 (L 1133 1) (L 1195 2)) (N 1555 7 (L 1267 1) (E))) (N 1561 5 (N 1558 3 (L
  1557 5) (L 1559 6)) (N 1563 1 (L 1562 11) (E))))) (N 1605 1 (N 1597 4 (N 1593 1 (N 1591 6 (L 1565 1)
  (L 1592 3)) (N 1595 1 (L 1594 1) (E))) (N 1601 1 (N 1599 1 (L 1598 3) (L 1600 1)) (N 1604 2 (L 1603 2)
  (E)))) (N 1613 1 (N 1610 3 (N 1607 1 (L 1606 1) (L 1609 3)) (N 1612 1 (L 1611 1) (E))) (N 1618 1 (N
  1616 3 (L 1615 5) (L 1617 1)) (N 1627 2 (L 1619 1) (E)))))))) (N 2428 1 (N 1829 1 (N 1789 13 (N 1772 6
  (N 1667 1 (N 1663 1 (N 1630 1 (L 1629 1) (L 1631 1)) (N 1665 1 (L 1664 1) (L 1666 1))) (N 1702 1 (N
  1700 1 (L 1699 1) (L 1701 1)) (N 1771 2 (L 1703 1) (E)))) (N 1780 1 (N 1777 4 (N 1774 4 (L 1773 1) (L
  1775 4)) (N 1779 1 (L 1778 3) (E))) (N 1785 1 (N 1783 8 (L 1781 1) (L 1784 6)) (N 1787 1 (L 1786 1)
  (E))))) (N 1811 1 (N 1797 1 (N 1793 1 (N 1791 1 (L 1790 6) (L 1792 1)) (N 1796 3 (L 1795 5) (E))) (N
  1808 6 (N 1799 1 (L 1798 1) (L 1807 5)) (N 1810 1 (L 1809 1) (E)))) (N 1821 9 (N 1817 3 (N 1815 4 (L
  1814 1) (L 1816 4)) (N 1820 5 (L 1819 3) (E))) (N 1826 5 (N 1823 6 (L 1822 14) (L 1825 3)) (N 1828 1
  (L 1827 1) (E)))))) (N 1996 1 (N 1883 1 (N 1845 1 (N 1834 1 (N 1832 8 (L 1831 2) (L 1833 1)) (N 1843 5
  (L 1835 1) (L 1844 6))) (N 1880 3 (N 1847 1 (L 1846 1) (L 1879 10)) (N 1882 1 (L 1881 1) (E)))) (N
  1988 6 (N 1918 1 (N 1916 3 (L 1915 2) (L 1917 1)) (N 1987 2 (L 1919 1) (E))) (N 1993 4 (N 1990 4 (L
  1989 1) (L 1991 4)) (N 1995 1 (L 1994 3) (E))))) (N 2212 1 (N 2204 1 (N 2095 2 (N 2023 2 (L 1997 1) (L
  2059 2)) (N 2203 1 (L 2131 2) (E))) (N 2209 7 (N 2206 1 (L 2205 1) (L 2207 1)) (N 2211 1 (L 2210 3)
  (E)))) (N 2420 1 (N 2311 1 (N 2239 2 (L 2213 1) (L 2275 2)) (N 2419 1 (L 2347 1) (E))) (N 2425 2 (N
  2422 1 (L 2421 1) (L 2423 1)) (N 2427 1 (L 2426 2) (E))))))) (N 4801 1 (N 3499 1 (N 2890 1 (N 2858 11
  (N 2527 1 (N 2455 2 (L 2429 1) (L 2491 2)) (N 2851 7 (L 2563 1) (L 2857 5))) (N 2887 6 (N 2860 1 (L
  2859 1) (L 2861 1)) (N 2889 1 (L 2888 3) (E)))) (N 2923 2 (N 2895 1 (N 2893 4 (L 2891 1) (L 2894 3))
  (N 2897 1 (L 2896 1) (E))) (N 3073 5 (N 2995 1 (L 2959 1) (L 3067 12)) (N 3289 2 (L 3283 4) (E))))) (N
  4187 1 (N 4155 1 (N 4147 1 (N 3715 1 (L 3505 2) (L 3721 2)) (N 4154 1 (L 4153 1) (E))) (N 4184 1 (N
  4157 1 (L 4156 1) (L 4183 1)) (N 4186 1 (L 4185 1) (E)))) (N 4255 1 (N 4192 1 (N 4190 3 (L 4189 7) (L
  4191 1)) (N 4219 1 (L 4193 1) (E))) (N 4579 4 (N 4363 12 (L 4291 1) (L 4369 5)) (N 4795 1 (L 4585 2)
  (E)))))) (N 6313 1 (N 5486 2 (N 5453 1 (N 5449 1 (N 5017 1 (L 5011 1) (L 5443 1)) (N 5451 1 (L 5450 1)
  (L 5452 1))) (N 5482 1 (N 5480 1 (L 5479 1) (L 5481 1)) (N 5485 2 (L 5483 1) (E)))) (N 5659 2 (N 5515
  1 (N 5488 1 (L 5487 1) (L 5489 1)) (N 5587 1 (L 5551 1) (E))) (N 6091 1 (N 5875 4 (L 5665 2) (L 5881
  2)) (N 6307 1 (L 6097 1) (E))))) (N 6783 1 (N 6775 1 (N 6747 1 (N 6745 1 (L 6739 1) (L 6746 1)) (N
  6749 1 (L 6748 1) (E))) (N 6779 1 (N 6777 1 (L 6776 1) (L 6778 1)) (N 6782 2 (L 6781 2) (E)))) (N 6961
  2 (N 6847 1 (N 6785 1 (L 6784 1) (L 6811 1)) (N 6955 2 (L 6883 1) (E))) (N 7393 1 (N 7177 2 (L 7171 3)
  (L 7387 1)) (N 7609 1 (L 7603 1) (E))))))))

private def z2Tree5_s0 : RankBst :=
  open RankBst in
  N 190 2 (N 93 13 (N 44 4 (N 23 15 (N 12 13 (N 6 13 (N 4 4 (N 3 4 (L 2 1) (E)) (L 5 13)) (N 10 4 (L 9 1)
  (L 11 4))) (N 18 14 (N 16 15 (N 15 3 (L 13 13) (E)) (L 17 9)) (N 20 3 (L 19 11) (L 22 3)))) (N 33 2 (N
  29 12 (N 26 11 (N 25 14 (L 24 9) (E)) (L 27 3)) (N 31 6 (L 30 13) (L 32 2))) (N 39 2 (N 37 13 (N 36 12
  (L 34 2) (E)) (L 38 6)) (N 41 2 (L 40 2) (L 43 5))))) (N 73 9 (N 61 14 (N 57 5 (N 47 2 (N 46 2 (L 45 6)
  (E)) (L 48 2)) (N 59 9 (L 58 6) (L 60 8))) (N 68 13 (N 66 4 (N 65 1 (L 62 3) (E)) (L 67 4)) (N 71 3 (L
  69 13) (L 72 15)))) (N 83 3 (N 79 15 (N 76 3 (N 75 11 (L 74 14) (E)) (L 78 3)) (N 81 14 (L 80 9) (L 82
  11))) (N 88 2 (N 86 13 (L 85 12) (L 87 6)) (N 90 2 (L 89 2) (L 92 12)))))) (N 142 4 (N 121 16 (N 110 14
  (N 106 5 (N 96 2 (N 95 2 (L 94 6) (E)) (L 97 2)) (N 108 9 (L 107 6) (L 109 8))) (N 116 1 (N 114 10 (N
  113 8 (L 111 3) (E)) (L 115 1)) (N 118 1 (L 117 1) (L 120 7)))) (N 131 1 (N 127 13 (N 124 2 (N 123 2 (L
  122 6) (E)) (L 125 2)) (N 129 1 (L 128 16) (L 130 1))) (N 137 1 (N 135 3 (N 134 2 (L 132 1) (E)) (L 136
  1)) (N 139 1 (L 138 1) (L 141 2))))) (N 170 16 (N 159 1 (N 155 10 (N 145 1 (N 144 1 (L 143 1) (E)) (L
  146 1)) (N 157 1 (L 156 5) (L 158 1))) (N 165 1 (N 163 10 (N 162 8 (L 160 1) (E)) (L 164 1)) (N 167 1
  (L 166 1) (L 169 7)))) (N 180 1 (N 176 13 (N 173 1 (N 172 1 (L 171 1) (E)) (L 174 1)) (N 178 1 (L 177
  16) (L 179 1))) (N 185 1 (N 183 2 (L 181 1) (L 184 3)) (N 187 1 (L 186 1) (L 188 1))))))) (N 286 1 (N
  239 2 (N 218 13 (N 207 1 (N 195 1 (N 193 1 (N 192 1 (L 191 4) (E)) (L 194 1)) (N 205 5 (L 204 10) (L
  206 1))) (N 213 1 (N 211 2 (N 209 1 (L 208 1) (E)) (L 212 3)) (N 215 1 (L 214 1) (L 216 1)))) (N 228 1
  (N 223 1 (N 221 1 (N 220 1 (L 219 3) (E)) (L 222 1)) (N 226 3 (L 225 5) (L 227 1))) (N 234 1 (N 232 2
  (N 230 1 (L 229 1) (E)) (L 233 2)) (N 236 1 (L 235 1) (L 237 1))))) (N 267 13 (N 256 1 (N 244 1 (N 242
  1 (N 241 1 (L 240 2) (E)) (L 243 1)) (N 254 3 (L 253 7) (L 255 1))) (N 262 1 (N 260 2 (N 258 1 (L 257
  1) (E)) (L 261 3)) (N 264 1 (L 263 1) (L 265 1)))) (N 277 1 (N 272 1 (N 270 1 (N 269 1 (L 268 3) (E))
  (L 271 1)) (N 275 3 (L 274 5) (L 276 1))) (N 282 2 (N 279 1 (L 278 1) (L 281 2)) (N 284 1 (L 283 1) (L
  285 1)))))) (N 335 1 (N 314 1 (N 304 1 (N 292 1 (N 290 1 (N 289 2 (L 288 2) (E)) (L 291 1)) (N 302 7 (L
  293 1) (L 303 3))) (N 310 3 (N 307 1 (N 306 1 (L 305 1) (E)) (L 309 2)) (N 312 1 (L 311 1) (L 313 1))))
  (N 325 1 (N 320 1 (N 318 1 (N 317 3 (L 316 4) (E)) (L 319 1)) (N 323 4 (L 321 1) (L 324 3))) (N 331 2
  (N 328 1 (N 327 1 (L 326 1) (E)) (L 330 2)) (N 333 1 (L 332 1) (L 334 1))))) (N 412 3 (N 402 1 (N 341 1
  (N 339 1 (N 338 2 (L 337 2) (E)) (L 340 1)) (N 400 2 (L 342 1) (L 401 6))) (N 408 11 (N 405 13 (N 404 4
  (L 403 4) (E)) (L 407 14)) (N 410 14 (L 409 3) (L 411 6)))) (N 423 1 (N 418 1 (N 416 1 (N 415 6 (L 414
  8) (E)) (L 417 1)) (N 421 13 (L 419 1) (L 422 6))) (N 428 10 (N 425 1 (L 424 1) (L 426 1)) (N 430 1 (L
  429 8) (L 431 1)))))))

private def z2Tree5_s1 : RankBst :=
  open RankBst in
  N 627 1 (N 530 1 (N 482 2 (N 461 13 (N 450 6 (N 438 1 (N 436 3 (N 435 2 (L 433 1) (E)) (L 437 1)) (N
  440 1 (L 439 1) (L 449 5))) (N 457 1 (N 453 14 (N 452 8 (L 451 9) (E)) (L 454 3)) (N 459 4 (L 458 4) (L
  460 13)))) (N 472 9 (N 467 11 (N 465 9 (N 464 15 (L 463 3) (E)) (L 466 14)) (N 470 3 (L 468 3) (L 471
  15))) (N 478 13 (N 475 3 (N 474 11 (L 473 14) (E)) (L 477 12)) (N 480 2 (L 479 6) (L 481 2))))) (N 510
  1 (N 500 9 (N 488 2 (N 486 6 (N 485 13 (L 484 12) (E)) (L 487 2)) (N 498 5 (L 489 2) (L 499 6))) (N 506
  10 (N 503 3 (N 502 14 (L 501 8) (E)) (L 505 8)) (N 508 1 (L 507 1) (L 509 1)))) (N 521 1 (N 516 2 (N
  514 6 (N 513 16 (L 512 7) (E)) (L 515 2)) (N 519 13 (L 517 2) (L 520 16))) (N 526 2 (N 523 1 (L 522 1)
  (L 524 1)) (N 528 1 (L 527 3) (L 529 1)))))) (N 579 1 (N 558 1 (N 548 5 (N 536 1 (N 534 4 (N 533 2 (L
  531 1) (E)) (L 535 1)) (N 538 1 (L 537 1) (L 547 10))) (N 554 8 (N 551 1 (N 550 1 (L 549 1) (E)) (L 552
  1)) (N 556 1 (L 555 10) (L 557 1)))) (N 569 16 (N 564 1 (N 562 16 (N 561 7 (L 559 1) (E)) (L 563 1)) (N
  566 1 (L 565 1) (L 568 13))) (N 575 2 (N 572 1 (N 571 1 (L 570 1) (E)) (L 573 1)) (N 577 1 (L 576 3) (L
  578 1))))) (N 607 1 (N 597 5 (N 585 1 (N 583 4 (N 582 2 (L 580 1) (E)) (L 584 1)) (N 587 1 (L 586 1) (L
  596 10))) (N 603 2 (N 600 1 (N 599 1 (L 598 1) (E)) (L 601 1)) (N 605 1 (L 604 3) (L 606 1)))) (N 618 3
  (N 613 1 (N 611 3 (N 610 13 (L 608 1) (E)) (L 612 1)) (N 615 1 (L 614 1) (L 617 5))) (N 622 1 (N 620 1
  (L 619 1) (L 621 1)) (N 625 2 (L 624 2) (L 626 1))))))) (N 773 1 (N 676 1 (N 655 1 (N 645 7 (N 633 1 (N
  631 2 (N 629 1 (L 628 1) (E)) (L 632 2)) (N 635 1 (L 634 1) (L 636 1))) (N 650 1 (N 648 1 (N 647 1 (L
  646 3) (E)) (L 649 1)) (N 653 3 (L 652 2) (L 654 1)))) (N 666 5 (N 661 1 (N 659 13 (N 657 1 (L 656 1)
  (E)) (L 660 3)) (N 663 1 (L 662 1) (L 664 1))) (N 671 1 (N 669 1 (N 668 1 (L 667 3) (E)) (L 670 1)) (N
  674 2 (L 673 2) (L 675 1))))) (N 753 14 (N 743 2 (N 682 1 (N 680 2 (N 678 1 (L 677 1) (E)) (L 681 2))
  (N 684 1 (L 683 1) (L 685 1))) (N 748 13 (N 746 4 (N 745 1 (L 744 6) (E)) (L 747 4)) (N 751 11 (L 750
  14) (L 752 3)))) (N 764 13 (N 759 1 (N 757 8 (N 755 3 (L 754 6) (E)) (L 758 6)) (N 761 1 (L 760 1) (L
  762 1))) (N 768 1 (N 766 1 (L 765 6) (L 767 1)) (N 771 10 (L 769 1) (L 772 8)))))) (N 990 1 (N 843 1 (N
  783 1 (N 779 3 (N 776 1 (N 775 1 (L 774 1) (E)) (L 778 2)) (N 781 1 (L 780 1) (L 782 1))) (N 796 1 (N
  794 1 (N 793 11 (L 792 2) (E)) (L 795 1)) (N 841 4 (L 797 1) (L 842 3)))) (N 895 1 (N 891 11 (N 846 1
  (N 845 1 (L 844 1) (E)) (L 890 2)) (N 893 1 (L 892 1) (L 894 1))) (N 943 1 (N 941 1 (N 940 3 (L 939 2)
  (E)) (L 942 1)) (N 988 2 (L 944 1) (L 989 3))))) (N 1102 1 (N 1091 1 (N 1087 17 (N 993 1 (N 992 1 (L
  991 1) (E)) (L 1086 11)) (N 1089 1 (L 1088 1) (L 1090 1))) (N 1097 1 (N 1095 1 (N 1094 3 (L 1093 12)
  (E)) (L 1096 1)) (N 1100 5 (L 1098 1) (L 1101 7)))) (N 1112 1 (N 1108 4 (N 1105 1 (N 1104 1 (L 1103 1)
  (E)) (L 1107 1)) (N 1110 1 (L 1109 1) (L 1111 1))) (N 1117 1 (N 1115 3 (L 1114 1) (L 1116 1)) (N 1119 1
  (L 1118 1) (L 1121 1)))))))

private def z2Tree5_s2 : RankBst :=
  open RankBst in
  N 1826 1 (N 1478 2 (N 1430 2 (N 1234 11 (N 1139 1 (N 1135 2 (N 1125 1 (N 1124 1 (L 1123 1) (E)) (L 1126
  1)) (N 1137 1 (L 1136 11) (L 1138 1))) (N 1187 1 (N 1185 3 (N 1184 4 (L 1140 1) (E)) (L 1186 1)) (N
  1189 1 (L 1188 1) (L 1233 2)))) (N 1286 1 (N 1282 2 (N 1237 1 (N 1236 1 (L 1235 1) (E)) (L 1238 1)) (N
  1284 1 (L 1283 3) (L 1285 1))) (N 1334 1 (N 1332 3 (N 1331 2 (L 1287 1) (E)) (L 1333 1)) (N 1336 1 (L
  1335 1) (L 1429 11))))) (N 1451 4 (N 1440 1 (N 1436 12 (N 1433 1 (N 1432 1 (L 1431 1) (E)) (L 1434 1))
  (N 1438 1 (L 1437 3) (L 1439 1))) (N 1446 1 (N 1444 16 (N 1443 5 (L 1441 1) (E)) (L 1445 1)) (N 1448 1
  (L 1447 1) (L 1450 1)))) (N 1461 1 (N 1457 1 (N 1454 1 (N 1453 1 (L 1452 1) (E)) (L 1455 1)) (N 1459 1
  (L 1458 3) (L 1460 1))) (N 1466 1 (N 1464 1 (L 1462 1) (L 1465 2)) (N 1468 1 (L 1467 1) (L 1469 1))))))
  (N 1779 3 (N 1625 2 (N 1530 1 (N 1483 1 (N 1481 1 (N 1480 1 (L 1479 2) (E)) (L 1482 1)) (N 1528 3 (L
  1527 2) (L 1529 1))) (N 1578 1 (N 1576 2 (N 1532 1 (L 1531 1) (E)) (L 1577 2)) (N 1580 1 (L 1579 1) (L
  1581 1)))) (N 1677 1 (N 1630 1 (N 1628 1 (N 1627 1 (L 1626 2) (E)) (L 1629 1)) (N 1675 2 (L 1674 2) (L
  1676 1))) (N 1774 1 (N 1772 4 (N 1679 1 (L 1678 1) (E)) (L 1773 2)) (N 1776 1 (L 1775 1) (L 1777 1)))))
  (N 1800 1 (N 1789 1 (N 1784 1 (N 1782 1 (N 1781 1 (L 1780 3) (E)) (L 1783 1)) (N 1787 3 (L 1786 5) (L
  1788 1))) (N 1795 1 (N 1793 1 (N 1791 1 (L 1790 1) (E)) (L 1794 3)) (N 1797 1 (L 1796 1) (L 1798 1))))
  (N 1810 1 (N 1805 1 (N 1803 1 (N 1802 1 (L 1801 3) (E)) (L 1804 1)) (N 1808 2 (L 1807 1) (L 1809 1)))
  (N 1822 2 (N 1812 1 (L 1811 1) (L 1821 2)) (N 1824 1 (L 1823 1) (L 1825 1))))))) (N 2217 1 (N 2127 1 (N
  1973 1 (N 1921 1 (N 1874 1 (N 1872 1 (N 1871 3 (L 1870 2) (E)) (L 1873 1)) (N 1919 2 (L 1875 1) (L 1920
  2))) (N 1969 2 (N 1924 1 (N 1923 1 (L 1922 1) (E)) (L 1968 2)) (N 1971 1 (L 1970 1) (L 1972 1)))) (N
  2117 1 (N 2021 1 (N 2019 1 (N 2018 2 (L 2017 2) (E)) (L 2020 1)) (N 2115 4 (L 2022 1) (L 2116 2))) (N
  2123 3 (N 2120 1 (N 2119 1 (L 2118 1) (E)) (L 2122 3)) (N 2125 1 (L 2124 1) (L 2126 1))))) (N 2148 1 (N
  2138 1 (N 2133 1 (N 2131 1 (N 2130 3 (L 2129 4) (E)) (L 2132 1)) (N 2136 1 (L 2134 1) (L 2137 3))) (N
  2144 3 (N 2141 1 (N 2140 1 (L 2139 1) (E)) (L 2143 1)) (N 2146 1 (L 2145 1) (L 2147 1)))) (N 2166 1 (N
  2154 1 (N 2152 1 (N 2151 2 (L 2150 1) (E)) (L 2153 1)) (N 2164 2 (L 2155 1) (L 2165 2))) (N 2213 2 (N
  2168 1 (L 2167 1) (L 2169 1)) (N 2215 1 (L 2214 3) (L 2216 1)))))) (N 2819 4 (N 2364 1 (N 2312 2 (N
  2265 1 (N 2263 2 (N 2262 2 (L 2218 1) (E)) (L 2264 1)) (N 2267 1 (L 2266 1) (L 2311 2))) (N 2360 2 (N
  2315 1 (N 2314 1 (L 2313 1) (E)) (L 2316 1)) (N 2362 1 (L 2361 2) (L 2363 1)))) (N 2809 11 (N 2804 14
  (N 2802 17 (N 2801 7 (L 2365 1) (E)) (L 2803 15)) (N 2806 6 (L 2805 5) (L 2808 5))) (N 2815 8 (N 2812
  14 (N 2811 8 (L 2810 9) (E)) (L 2813 3)) (N 2817 9 (L 2816 6) (L 2818 4))))) (N 2840 2 (N 2830 15 (N
  2825 14 (N 2823 15 (N 2822 3 (L 2820 13) (E)) (L 2824 9)) (N 2827 3 (L 2826 11) (L 2829 3))) (N 2836 12
  (N 2833 11 (N 2832 14 (L 2831 9) (E)) (L 2834 3)) (N 2838 6 (L 2837 13) (L 2839 2)))) (N 2858 8 (N 2853
  1 (N 2851 3 (N 2850 16 (L 2841 2) (E)) (L 2852 1)) (N 2855 1 (L 2854 1) (L 2857 14))) (N 2862 3 (N 2860
  5 (L 2859 3) (L 2861 5)) (N 2865 3 (L 2864 13) (L 2866 1)))))))

private def z2Tree5_s3 : RankBst :=
  open RankBst in
  N 3272 1 (N 3174 1 (N 3000 1 (N 2888 1 (N 2878 5 (N 2873 1 (N 2871 4 (N 2869 1 (L 2868 1) (E)) (L 2872
  3)) (N 2875 1 (L 2874 1) (L 2876 1))) (N 2883 1 (N 2881 1 (N 2880 1 (L 2879 3) (E)) (L 2882 1)) (N 2886
  3 (L 2885 2) (L 2887 1)))) (N 2948 2 (N 2901 1 (N 2899 10 (N 2890 1 (L 2889 1) (E)) (L 2900 11)) (N
  2903 1 (L 2902 1) (L 2904 1))) (N 2953 1 (N 2951 1 (N 2950 1 (L 2949 3) (E)) (L 2952 1)) (N 2998 3 (L
  2997 7) (L 2999 1))))) (N 3154 14 (N 3144 2 (N 3048 1 (N 3046 2 (N 3002 1 (L 3001 1) (E)) (L 3047 3))
  (N 3050 1 (L 3049 1) (L 3051 1))) (N 3149 13 (N 3147 4 (N 3146 1 (L 3145 6) (E)) (L 3148 4)) (N 3152 11
  (L 3151 14) (L 3153 3)))) (N 3165 13 (N 3160 1 (N 3158 8 (N 3156 3 (L 3155 6) (E)) (L 3159 6)) (N 3162
  1 (L 3161 1) (L 3163 1))) (N 3169 1 (N 3167 1 (L 3166 6) (L 3168 1)) (N 3172 10 (L 3170 1) (L 3173
  8)))))) (N 3224 2 (N 3203 4 (N 3184 1 (N 3180 3 (N 3177 1 (N 3176 1 (L 3175 1) (E)) (L 3179 2)) (N 3182
  1 (L 3181 1) (L 3183 1))) (N 3197 14 (N 3195 9 (N 3194 6 (L 3193 5) (E)) (L 3196 8)) (N 3201 1 (L 3198
  3) (L 3202 4)))) (N 3214 3 (N 3209 9 (N 3207 3 (N 3205 13 (L 3204 13) (E)) (L 3208 15)) (N 3211 11 (L
  3210 14) (L 3212 3))) (N 3219 3 (N 3217 14 (N 3216 9 (L 3215 15) (E)) (L 3218 11)) (N 3222 13 (L 3221
  12) (L 3223 6))))) (N 3252 1 (N 3242 5 (N 3230 6 (N 3228 12 (N 3226 2 (L 3225 2) (E)) (L 3229 13)) (N
  3232 2 (L 3231 2) (L 3233 2))) (N 3247 3 (N 3245 8 (N 3244 9 (L 3243 6) (E)) (L 3246 14)) (N 3250 10 (L
  3249 8) (L 3251 1)))) (N 3263 13 (N 3258 6 (N 3256 7 (N 3254 1 (L 3253 1) (E)) (L 3257 16)) (N 3260 2
  (L 3259 2) (L 3261 2))) (N 3267 1 (N 3265 1 (L 3264 16) (L 3266 1)) (N 3270 2 (L 3268 1) (L 3271
  3))))))) (N 3369 2 (N 3321 1 (N 3300 1 (N 3282 1 (N 3278 4 (N 3275 1 (N 3274 1 (L 3273 1) (E)) (L 3277
  2)) (N 3280 1 (L 3279 1) (L 3281 1))) (N 3295 1 (N 3293 1 (N 3292 5 (L 3291 10) (E)) (L 3294 1)) (N
  3298 8 (L 3296 1) (L 3299 10)))) (N 3310 1 (N 3306 16 (N 3303 1 (N 3302 1 (L 3301 1) (E)) (L 3305 7))
  (N 3308 1 (L 3307 1) (L 3309 1))) (N 3316 1 (N 3314 1 (N 3313 16 (L 3312 13) (E)) (L 3315 1)) (N 3319 2
  (L 3317 1) (L 3320 3))))) (N 3349 1 (N 3331 1 (N 3327 4 (N 3324 1 (N 3323 1 (L 3322 1) (E)) (L 3326 2))
  (N 3329 1 (L 3328 1) (L 3330 1))) (N 3344 1 (N 3342 1 (N 3341 5 (L 3340 10) (E)) (L 3343 1)) (N 3347 2
  (L 3345 1) (L 3348 3)))) (N 3359 1 (N 3355 3 (N 3352 1 (N 3351 1 (L 3350 1) (E)) (L 3354 13)) (N 3357 1
  (L 3356 1) (L 3358 1))) (N 3364 1 (N 3362 3 (L 3361 5) (L 3363 1)) (N 3366 1 (L 3365 1) (L 3368 2))))))
  (N 3417 2 (N 3397 3 (N 3379 1 (N 3375 2 (N 3372 1 (N 3371 1 (L 3370 1) (E)) (L 3373 1)) (N 3377 1 (L
  3376 2) (L 3378 1))) (N 3392 1 (N 3390 3 (N 3389 7 (L 3380 1) (E)) (L 3391 1)) (N 3394 1 (L 3393 1) (L
  3396 2)))) (N 3407 1 (N 3403 13 (N 3400 1 (N 3399 1 (L 3398 1) (E)) (L 3401 1)) (N 3405 1 (L 3404 3) (L
  3406 1))) (N 3412 1 (N 3410 5 (L 3408 1) (L 3411 3)) (N 3414 1 (L 3413 1) (L 3415 1))))) (N 3494 14 (N
  3427 1 (N 3422 1 (N 3420 1 (N 3419 1 (L 3418 2) (E)) (L 3421 1)) (N 3425 2 (L 3424 2) (L 3426 1))) (N
  3489 1 (N 3487 2 (N 3429 1 (L 3428 1) (E)) (L 3488 6)) (N 3491 4 (L 3490 4) (L 3492 13)))) (N 3504 1 (N
  3499 3 (N 3497 14 (N 3496 3 (L 3495 11) (E)) (L 3498 6)) (N 3502 6 (L 3501 8) (L 3503 1))) (N 3509 6 (N
  3506 1 (L 3505 1) (L 3508 13)) (N 3511 1 (L 3510 1) (L 3512 1)))))))

private def z2Tree5_s4 : RankBst :=
  open RankBst in
  N 4211 1 (N 3862 1 (N 3688 1 (N 3541 1 (N 3524 1 (N 3519 1 (N 3517 1 (N 3516 8 (L 3515 10) (E)) (L 3518
  1)) (N 3522 2 (L 3520 1) (L 3523 3))) (N 3537 11 (N 3527 1 (N 3526 1 (L 3525 1) (E)) (L 3536 2)) (N
  3539 1 (L 3538 1) (L 3540 1)))) (N 3636 1 (N 3589 1 (N 3587 1 (N 3586 3 (L 3585 4) (E)) (L 3588 1)) (N
  3634 2 (L 3590 1) (L 3635 11))) (N 3684 3 (N 3639 1 (N 3638 1 (L 3637 1) (E)) (L 3683 2)) (N 3686 1 (L
  3685 1) (L 3687 1))))) (N 3842 1 (N 3832 1 (N 3736 1 (N 3734 1 (N 3733 3 (L 3732 2) (E)) (L 3735 1)) (N
  3830 11 (L 3737 1) (L 3831 17))) (N 3838 3 (N 3835 1 (N 3834 1 (L 3833 1) (E)) (L 3837 12)) (N 3840 1
  (L 3839 1) (L 3841 1)))) (N 3853 1 (N 3848 1 (N 3846 1 (N 3845 7 (L 3844 5) (E)) (L 3847 1)) (N 3851 1
  (L 3849 1) (L 3852 4))) (N 3858 1 (N 3855 1 (L 3854 1) (L 3856 1)) (N 3860 1 (L 3859 3) (L 3861 1))))))
  (N 4079 1 (N 3932 1 (N 3880 11 (N 3868 1 (N 3866 3 (N 3865 1 (L 3863 1) (E)) (L 3867 1)) (N 3870 1 (L
  3869 1) (L 3879 2))) (N 3928 4 (N 3883 1 (N 3882 1 (L 3881 1) (E)) (L 3884 1)) (N 3930 1 (L 3929 3) (L
  3931 1)))) (N 4027 3 (N 3980 1 (N 3978 11 (N 3977 2 (L 3933 1) (E)) (L 3979 1)) (N 3982 1 (L 3981 1) (L
  4026 2))) (N 4075 2 (N 4030 1 (N 4029 1 (L 4028 1) (E)) (L 4031 1)) (N 4077 1 (L 4076 3) (L 4078 1)))))
  (N 4191 1 (N 4181 3 (N 4176 1 (N 4174 2 (N 4173 11 (L 4080 1) (E)) (L 4175 1)) (N 4178 1 (L 4177 1) (L
  4180 12))) (N 4187 5 (N 4184 1 (N 4183 1 (L 4182 1) (E)) (L 4185 1)) (N 4189 1 (L 4188 16) (L 4190
  1)))) (N 4202 3 (N 4197 1 (N 4195 4 (N 4194 1 (L 4192 1) (E)) (L 4196 1)) (N 4199 1 (L 4198 1) (L 4201
  1))) (N 4206 1 (N 4204 1 (L 4203 1) (L 4205 1)) (N 4209 2 (L 4208 1) (L 4210 1))))))) (N 4567 1 (N 4519
  1 (N 4323 1 (N 4271 2 (N 4224 1 (N 4222 2 (N 4213 1 (L 4212 1) (E)) (L 4223 2)) (N 4226 1 (L 4225 1) (L
  4227 1))) (N 4276 1 (N 4274 1 (N 4273 1 (L 4272 3) (E)) (L 4275 1)) (N 4321 2 (L 4320 2) (L 4322 1))))
  (N 4418 2 (N 4371 1 (N 4369 2 (N 4325 1 (L 4324 1) (E)) (L 4370 2)) (N 4373 1 (L 4372 1) (L 4374 1)))
  (N 4423 1 (N 4421 1 (N 4420 1 (L 4419 2) (E)) (L 4422 1)) (N 4517 2 (L 4516 4) (L 4518 1))))) (N 4540 1
  (N 4530 5 (N 4525 1 (N 4523 3 (N 4521 1 (L 4520 1) (E)) (L 4524 3)) (N 4527 1 (L 4526 1) (L 4528 1)))
  (N 4535 1 (N 4533 1 (N 4532 1 (L 4531 3) (E)) (L 4534 1)) (N 4538 3 (L 4537 1) (L 4539 1)))) (N 4551 1
  (N 4546 1 (N 4544 1 (N 4542 1 (L 4541 1) (E)) (L 4545 3)) (N 4548 1 (L 4547 1) (L 4549 1))) (N 4555 1
  (N 4553 1 (L 4552 2) (L 4554 1)) (N 4565 2 (L 4556 1) (L 4566 2)))))) (N 5211 9 (N 4714 1 (N 4619 1 (N
  4615 3 (N 4570 1 (N 4569 1 (L 4568 1) (E)) (L 4614 2)) (N 4617 1 (L 4616 1) (L 4618 1))) (N 4667 1 (N
  4665 1 (N 4664 2 (L 4663 2) (E)) (L 4666 1)) (N 4712 2 (L 4668 1) (L 4713 2)))) (N 4766 1 (N 4762 2 (N
  4717 1 (N 4716 1 (L 4715 1) (E)) (L 4761 2)) (N 4764 1 (L 4763 1) (L 4765 1))) (N 5206 5 (N 5204 15 (N
  5203 17 (L 5202 7) (E)) (L 5205 14)) (N 5209 5 (L 5207 6) (L 5210 11))))) (N 5267 1 (N 5256 1 (N 5252 3
  (N 5214 3 (N 5213 14 (L 5212 8) (E)) (L 5251 16)) (N 5254 1 (L 5253 1) (L 5255 1))) (N 5262 6 (N 5260 3
  (N 5259 8 (L 5258 14) (E)) (L 5261 14)) (N 5265 13 (L 5263 3) (L 5266 3)))) (N 5277 1 (N 5273 3 (N 5270
  1 (N 5269 1 (L 5268 1) (E)) (L 5272 4)) (N 5275 1 (L 5274 1) (L 5276 1))) (N 5282 1 (N 5280 3 (L 5279
  5) (L 5281 1)) (N 5284 1 (L 5283 1) (L 5286 2)))))))

private def z2Tree5_s5 : RankBst :=
  open RankBst in
  N 7706 1 (N 6586 1 (N 5594 16 (N 5399 3 (N 5304 1 (N 5300 10 (N 5290 1 (N 5289 1 (L 5288 1) (E)) (L
  5291 1)) (N 5302 1 (L 5301 11) (L 5303 1))) (N 5352 1 (N 5350 3 (N 5349 2 (L 5305 1) (E)) (L 5351 1))
  (N 5354 1 (L 5353 1) (L 5398 7)))) (N 5451 1 (N 5447 2 (N 5402 1 (N 5401 1 (L 5400 1) (E)) (L 5403 1))
  (N 5449 1 (L 5448 3) (L 5450 1))) (N 5554 1 (N 5552 5 (N 5545 12 (L 5452 1) (E)) (L 5553 11)) (N 5556 1
  (L 5555 1) (L 5557 1))))) (N 6238 2 (N 5898 1 (N 5888 9 (N 5741 1 (N 5692 1 (L 5643 2) (E)) (L 5790 1))
  (N 5896 3 (L 5895 7) (L 5897 1))) (N 6035 2 (N 5937 6 (N 5900 1 (L 5899 1) (E)) (L 5986 2)) (N 6133 2
  (L 6084 2) (L 6231 1)))) (N 6427 1 (N 6243 1 (N 6241 1 (N 6240 1 (L 6239 2) (E)) (L 6242 1)) (N 6329 2
  (L 6280 16) (L 6378 1))) (N 6582 2 (N 6574 1 (L 6476 1) (L 6581 2)) (N 6584 1 (L 6583 1) (L 6585
  1)))))) (N 7659 4 (N 7603 12 (N 6926 1 (N 6819 1 (N 6721 1 (N 6672 2 (L 6623 2) (E)) (L 6770 1)) (N
  6924 2 (L 6917 1) (L 6925 2))) (N 7015 2 (N 6929 1 (N 6928 1 (L 6927 1) (E)) (L 6966 2)) (N 7113 1 (L
  7064 1) (L 7162 1)))) (N 7613 1 (N 7608 1 (N 7606 1 (N 7605 15 (L 7604 17) (E)) (L 7607 1)) (N 7611 2
  (L 7610 2) (L 7612 1))) (N 7654 1 (N 7652 17 (N 7615 1 (L 7614 1) (E)) (L 7653 17)) (N 7656 1 (L 7655
  1) (L 7657 1))))) (N 7680 1 (N 7669 1 (N 7664 1 (N 7662 1 (N 7661 1 (L 7660 3) (E)) (L 7663 1)) (N 7667
  2 (L 7666 2) (L 7668 1))) (N 7675 1 (N 7673 1 (N 7671 1 (L 7670 1) (E)) (L 7674 3)) (N 7677 1 (L 7676
  1) (L 7678 1)))) (N 7690 1 (N 7685 1 (N 7683 1 (N 7682 1 (L 7681 3) (E)) (L 7684 1)) (N 7688 2 (L 7687
  1) (L 7689 1))) (N 7702 3 (N 7692 1 (L 7691 1) (L 7701 2)) (N 7704 1 (L 7703 1) (L 7705 1))))))) (N
  9328 1 (N 8300 1 (N 7853 1 (N 7801 1 (N 7754 1 (N 7752 1 (N 7751 1 (L 7750 1) (E)) (L 7753 1)) (N 7799
  1 (L 7755 1) (L 7800 1))) (N 7849 1 (N 7804 1 (N 7803 1 (L 7802 1) (E)) (L 7848 1)) (N 7851 1 (L 7850
  1) (L 7852 1)))) (N 8044 2 (N 7956 1 (N 7954 11 (N 7953 5 (L 7946 12) (E)) (L 7955 1)) (N 7958 1 (L
  7957 1) (L 7995 1))) (N 8296 7 (N 8191 1 (N 8142 1 (L 8093 1) (E)) (L 8289 9)) (N 8298 1 (L 8297 3) (L
  8299 1))))) (N 8877 1 (N 8640 2 (N 8485 1 (N 8387 2 (N 8338 6 (L 8301 1) (E)) (L 8436 1)) (N 8632 1 (L
  8534 1) (L 8639 2))) (N 8681 1 (N 8643 1 (N 8642 1 (L 8641 1) (E)) (L 8644 1)) (N 8779 1 (L 8730 2) (L
  8828 1)))) (N 9073 2 (N 8985 1 (N 8983 2 (N 8982 2 (L 8975 1) (E)) (L 8984 1)) (N 8987 1 (L 8986 1) (L
  9024 1))) (N 9318 1 (N 9171 1 (L 9122 1) (L 9220 1)) (N 9326 2 (L 9325 2) (L 9327 1)))))) (N 10071 1 (N
  10015 1 (N 10005 2 (N 9465 1 (N 9367 1 (N 9330 1 (L 9329 1) (E)) (L 9416 2)) (N 9563 1 (L 9514 1) (L
  10004 12))) (N 10011 2 (N 10008 1 (N 10007 1 (L 10006 15) (E)) (L 10009 1)) (N 10013 1 (L 10012 2) (L
  10014 1)))) (N 10061 3 (N 10056 1 (N 10054 2 (N 10053 17 (L 10016 1) (E)) (L 10055 1)) (N 10058 1 (L
  10057 1) (L 10060 4))) (N 10067 2 (N 10064 1 (N 10063 1 (L 10062 1) (E)) (L 10065 1)) (N 10069 1 (L
  10068 2) (L 10070 1))))) (N 10092 1 (N 10082 3 (N 10077 1 (N 10075 2 (N 10074 1 (L 10072 1) (E)) (L
  10076 1)) (N 10079 1 (L 10078 1) (L 10081 1))) (N 10088 1 (N 10085 1 (N 10084 1 (L 10083 1) (E)) (L
  10086 1)) (N 10090 1 (L 10089 2) (L 10091 1)))) (N 10152 1 (N 10105 1 (N 10103 3 (N 10102 2 (L 10093 1)
  (E)) (L 10104 1)) (N 10107 1 (L 10106 1) (L 10151 1))) (N 10156 1 (N 10154 1 (L 10153 1) (L 10155 1))
  (N 10201 1 (L 10200 1) (L 10202 1)))))))

private def z2Tree5_s6 : RankBst :=
  open RankBst in
  N 12755 2 (N 12407 3 (N 11042 1 (N 10494 1 (N 10347 3 (N 10251 1 (N 10249 1 (N 10205 1 (L 10204 1) (E))
  (L 10250 1)) (N 10253 1 (L 10252 1) (L 10254 1))) (N 10358 1 (N 10356 1 (N 10355 2 (L 10354 2) (E)) (L
  10357 1)) (N 10396 1 (L 10359 1) (L 10445 2)))) (N 10702 1 (N 10698 2 (N 10690 4 (N 10592 1 (L 10543 1)
  (E)) (L 10697 2)) (N 10700 1 (L 10699 1) (L 10701 1))) (N 10935 1 (N 10837 1 (N 10788 2 (L 10739 4)
  (E)) (L 10886 1)) (N 11040 2 (L 11033 1) (L 11041 2))))) (N 11523 1 (N 11376 1 (N 11131 2 (N 11045 1 (N
  11044 1 (L 11043 1) (E)) (L 11082 1)) (N 11229 1 (L 11180 1) (L 11278 1))) (N 11387 1 (N 11385 1 (N
  11384 2 (L 11383 2) (E)) (L 11386 1)) (N 11425 1 (L 11388 1) (L 11474 2)))) (N 11731 1 (N 11727 2 (N
  11719 1 (N 11621 1 (L 11572 1) (E)) (L 11726 2)) (N 11729 1 (L 11728 1) (L 11730 1))) (N 11915 1 (N
  11817 2 (L 11768 1) (L 11866 1)) (N 12405 3 (L 11964 1) (L 12406 2)))))) (N 12484 1 (N 12463 1 (N 12417
  1 (N 12413 2 (N 12410 1 (N 12409 1 (L 12408 1) (E)) (L 12412 2)) (N 12415 1 (L 12414 1) (L 12416 1)))
  (N 12458 1 (N 12456 1 (N 12455 2 (L 12454 4) (E)) (L 12457 1)) (N 12461 3 (L 12459 1) (L 12462 3)))) (N
  12473 1 (N 12469 2 (N 12466 1 (N 12465 1 (L 12464 1) (E)) (L 12468 2)) (N 12471 1 (L 12470 1) (L 12472
  1))) (N 12479 1 (N 12477 1 (N 12476 2 (L 12475 1) (E)) (L 12478 1)) (N 12482 1 (L 12480 1) (L 12483
  3))))) (N 12554 1 (N 12494 1 (N 12490 2 (N 12487 1 (N 12486 1 (L 12485 1) (E)) (L 12489 1)) (N 12492 1
  (L 12491 1) (L 12493 1))) (N 12507 1 (N 12505 1 (N 12504 3 (L 12503 2) (E)) (L 12506 1)) (N 12552 1 (L
  12508 1) (L 12553 1)))) (N 12606 1 (N 12602 1 (N 12557 1 (N 12556 1 (L 12555 1) (E)) (L 12601 1)) (N
  12604 1 (L 12603 1) (L 12605 1))) (N 12653 1 (N 12651 1 (L 12650 1) (L 12652 1)) (N 12655 1 (L 12654 1)
  (L 12748 3))))))) (N 14855 4 (N 13784 2 (N 13140 4 (N 12944 1 (N 12760 1 (N 12758 1 (N 12757 1 (L 12756
  2) (E)) (L 12759 1)) (N 12846 2 (L 12797 1) (L 12895 1))) (N 13100 1 (N 13098 2 (N 13091 4 (L 12993 1)
  (E)) (L 13099 2)) (N 13102 1 (L 13101 1) (L 13103 1)))) (N 13444 1 (N 13434 1 (N 13287 1 (N 13238 1 (L
  13189 2) (E)) (L 13336 1)) (N 13442 2 (L 13441 2) (L 13443 1))) (N 13581 1 (N 13483 1 (N 13446 1 (L
  13445 1) (E)) (L 13532 2)) (N 13679 1 (L 13630 1) (L 13777 1))))) (N 14169 1 (N 13973 1 (N 13789 1 (N
  13787 1 (N 13786 1 (L 13785 2) (E)) (L 13788 1)) (N 13875 2 (L 13826 1) (L 13924 1))) (N 14129 1 (N
  14127 2 (N 14120 1 (L 14022 1) (E)) (L 14128 2)) (N 14131 1 (L 14130 1) (L 14132 1)))) (N 14810 1 (N
  14806 3 (N 14316 1 (N 14267 1 (L 14218 2) (E)) (L 14365 1)) (N 14808 3 (L 14807 2) (L 14809 1))) (N
  14815 1 (N 14813 2 (L 14811 1) (L 14814 2)) (N 14817 1 (L 14816 1) (L 14818 1)))))) (N 14904 2 (N 14876
  1 (N 14865 1 (N 14860 1 (N 14858 1 (N 14857 1 (L 14856 2) (E)) (L 14859 1)) (N 14863 3 (L 14862 3) (L
  14864 1))) (N 14871 1 (N 14869 2 (N 14867 1 (L 14866 1) (E)) (L 14870 2)) (N 14873 1 (L 14872 1) (L
  14874 1)))) (N 14886 1 (N 14881 1 (N 14879 1 (N 14878 1 (L 14877 2) (E)) (L 14880 1)) (N 14884 3 (L
  14883 1) (L 14885 1))) (N 14892 1 (N 14890 1 (N 14888 1 (L 14887 1) (E)) (L 14891 2)) (N 14894 1 (L
  14893 1) (L 14895 1))))) (N 15051 1 (N 14956 1 (N 14909 1 (N 14907 1 (N 14906 1 (L 14905 3) (E)) (L
  14908 1)) (N 14954 1 (L 14953 1) (L 14955 1))) (N 15004 1 (N 15002 1 (N 14958 1 (L 14957 1) (E)) (L
  15003 1)) (N 15006 1 (L 15005 1) (L 15007 1)))) (N 15158 1 (N 15056 1 (N 15054 1 (N 15053 1 (L 15052 1)
  (E)) (L 15055 1)) (N 15156 2 (L 15149 3) (L 15157 2))) (N 15198 1 (N 15160 1 (L 15159 1) (L 15161 1))
  (N 15296 1 (L 15247 2) (L 15345 1)))))))

private def z2Tree5_s7 : RankBst :=
  open RankBst in
  N 19975 1 (N 19668 6 (N 16423 1 (N 15846 1 (N 15590 2 (N 15502 1 (N 15500 2 (N 15499 2 (L 15492 4) (E))
  (L 15501 1)) (N 15504 1 (L 15503 1) (L 15541 4))) (N 15842 2 (N 15737 1 (N 15688 1 (L 15639 1) (E)) (L
  15835 1)) (N 15844 1 (L 15843 2) (L 15845 1)))) (N 16186 2 (N 16031 1 (N 15933 2 (N 15884 1 (L 15847 1)
  (E)) (L 15982 1)) (N 16178 1 (L 16080 1) (L 16185 2))) (N 16227 1 (N 16189 1 (N 16188 1 (L 16187 1)
  (E)) (L 16190 1)) (N 16325 1 (L 16276 2) (L 16374 1))))) (N 19613 11 (N 16619 2 (N 16531 1 (N 16529 2
  (N 16528 2 (L 16521 1) (E)) (L 16530 1)) (N 16533 1 (L 16532 1) (L 16570 1))) (N 19609 17 (N 16766 1 (N
  16717 1 (L 16668 1) (E)) (L 19608 7)) (N 19611 14 (L 19610 15) (L 19612 14)))) (N 19659 1 (N 19619 1 (N
  19617 1 (N 19616 3 (L 19615 9) (E)) (L 19618 1)) (N 19657 16 (L 19620 1) (L 19658 3))) (N 19664 14 (N
  19661 1 (L 19660 1) (L 19662 1)) (N 19666 3 (L 19665 8) (L 19667 14)))))) (N 19759 14 (N 19689 1 (N
  19679 6 (N 19674 1 (N 19672 3 (N 19671 13 (L 19669 3) (E)) (L 19673 1)) (N 19676 1 (L 19675 1) (L 19678
  13))) (N 19685 10 (N 19682 1 (N 19681 1 (L 19680 1) (E)) (L 19683 1)) (N 19687 1 (L 19686 8) (L 19688
  1)))) (N 19707 11 (N 19695 1 (N 19693 3 (N 19692 2 (L 19690 1) (E)) (L 19694 1)) (N 19697 1 (L 19696 1)
  (L 19706 10))) (N 19755 5 (N 19710 1 (N 19709 1 (L 19708 1) (E)) (L 19711 1)) (N 19757 9 (L 19756 6) (L
  19758 8))))) (N 19955 2 (N 19854 5 (N 19807 1 (N 19805 5 (N 19804 10 (L 19760 3) (E)) (L 19806 1)) (N
  19809 1 (L 19808 1) (L 19853 10))) (N 19951 6 (N 19857 1 (N 19856 1 (L 19855 1) (E)) (L 19858 1)) (N
  19953 5 (L 19952 18) (L 19954 3)))) (N 19966 10 (N 19961 1 (N 19959 3 (N 19958 15 (L 19956 2) (E)) (L
  19960 1)) (N 19963 1 (L 19962 1) (L 19965 5))) (N 19970 1 (N 19968 1 (L 19967 1) (L 19969 1)) (N 19973
  2 (L 19972 1) (L 19974 1))))))) (N 20198 1 (N 20024 1 (N 20003 1 (N 19986 1 (N 19981 1 (N 19979 1 (N
  19977 1 (L 19976 1) (E)) (L 19980 3)) (N 19983 1 (L 19982 1) (L 19984 1))) (N 19991 1 (N 19989 1 (N
  19988 1 (L 19987 2) (E)) (L 19990 1)) (N 20001 3 (L 20000 14) (L 20002 1)))) (N 20014 4 (N 20009 3 (N
  20007 14 (N 20005 1 (L 20004 1) (E)) (L 20008 8)) (N 20011 5 (L 20010 5) (L 20012 3))) (N 20019 1 (N
  20017 1 (N 20016 1 (L 20015 3) (E)) (L 20018 1)) (N 20022 3 (L 20021 4) (L 20023 1))))) (N 20052 1 (N
  20035 2 (N 20030 1 (N 20028 5 (N 20026 1 (L 20025 1) (E)) (L 20029 3)) (N 20032 1 (L 20031 1) (L 20033
  1))) (N 20040 1 (N 20038 1 (N 20037 1 (L 20036 3) (E)) (L 20039 1)) (N 20050 3 (L 20049 2) (L 20051
  1)))) (N 20147 2 (N 20100 1 (N 20098 2 (N 20054 1 (L 20053 1) (E)) (L 20099 3)) (N 20102 1 (L 20101 1)
  (L 20103 1))) (N 20151 1 (N 20149 1 (L 20148 3) (L 20150 1)) (N 20196 2 (L 20152 1) (L 20197 3)))))) (N
  20784 1 (N 20441 1 (N 20299 6 (N 20295 15 (N 20201 1 (N 20200 1 (L 20199 1) (E)) (L 20294 12)) (N 20297
  5 (L 20296 15) (L 20298 5))) (N 20305 1 (N 20303 1 (N 20302 8 (L 20301 15) (E)) (L 20304 1)) (N 20343
  16 (L 20306 1) (L 20392 10)))) (N 20644 2 (N 20639 1 (N 20637 1 (N 20539 1 (L 20490 1) (E)) (L 20638
  1)) (N 20641 1 (L 20640 1) (L 20642 1))) (N 20648 1 (N 20646 1 (L 20645 2) (L 20647 1)) (N 20686 1 (L
  20649 1) (L 20735 2))))) (N 21176 1 (N 20987 3 (N 20982 1 (N 20980 1 (N 20882 1 (L 20833 1) (E)) (L
  20981 1)) (N 20984 1 (L 20983 1) (L 20985 1))) (N 20992 1 (N 20990 1 (N 20989 1 (L 20988 3) (E)) (L
  20991 1)) (N 21078 2 (L 21029 1) (L 21127 1)))) (N 21331 2 (N 21326 1 (N 21324 1 (N 21323 1 (L 21225 1)
  (E)) (L 21325 1)) (N 21328 1 (L 21327 1) (L 21330 2))) (N 21335 1 (N 21333 1 (L 21332 1) (L 21334 1))
  (N 21421 2 (L 21372 1) (L 21470 1)))))))

private def z2Tree5_s8 : RankBst :=
  open RankBst in
  N 22411 4 (N 22096 1 (N 22048 2 (N 22027 4 (N 22017 11 (N 22012 14 (N 22010 17 (N 22009 7 (L 21568 1)
  (E)) (L 22011 15)) (N 22014 6 (L 22013 5) (L 22016 5))) (N 22023 8 (N 22020 14 (N 22019 8 (L 22018 9)
  (E)) (L 22021 3)) (N 22025 9 (L 22024 6) (L 22026 4)))) (N 22038 15 (N 22033 14 (N 22031 15 (N 22030 3
  (L 22028 13) (E)) (L 22032 9)) (N 22035 3 (L 22034 11) (L 22037 3))) (N 22044 12 (N 22041 11 (N 22040
  14 (L 22039 9) (E)) (L 22042 3)) (N 22046 6 (L 22045 13) (L 22047 2))))) (N 22076 1 (N 22066 8 (N 22061
  1 (N 22059 3 (N 22058 16 (L 22049 2) (E)) (L 22060 1)) (N 22063 1 (L 22062 1) (L 22065 14))) (N 22072
  13 (N 22069 5 (N 22068 5 (L 22067 3) (E)) (L 22070 3)) (N 22074 1 (L 22073 3) (L 22075 1)))) (N 22087 3
  (N 22082 1 (N 22080 3 (N 22079 4 (L 22077 1) (E)) (L 22081 1)) (N 22084 1 (L 22083 1) (L 22086 5))) (N
  22091 1 (N 22089 1 (L 22088 1) (L 22090 1)) (N 22094 3 (L 22093 2) (L 22095 1)))))) (N 22362 14 (N
  22208 1 (N 22156 2 (N 22109 1 (N 22107 10 (N 22098 1 (L 22097 1) (E)) (L 22108 11)) (N 22111 1 (L 22110
  1) (L 22112 1))) (N 22161 1 (N 22159 1 (N 22158 1 (L 22157 3) (E)) (L 22160 1)) (N 22206 3 (L 22205 7)
  (L 22207 1)))) (N 22352 2 (N 22256 1 (N 22254 2 (N 22210 1 (L 22209 1) (E)) (L 22255 3)) (N 22258 1 (L
  22257 1) (L 22259 1))) (N 22357 13 (N 22355 4 (N 22354 1 (L 22353 6) (E)) (L 22356 4)) (N 22360 11 (L
  22359 14) (L 22361 3))))) (N 22383 1 (N 22373 13 (N 22368 1 (N 22366 8 (N 22364 3 (L 22363 6) (E)) (L
  22367 6)) (N 22370 1 (L 22369 1) (L 22371 1))) (N 22378 1 (N 22376 1 (N 22375 1 (L 22374 6) (E)) (L
  22377 1)) (N 22381 8 (L 22380 10) (L 22382 1)))) (N 22401 5 (N 22389 1 (N 22387 2 (N 22385 1 (L 22384
  1) (E)) (L 22388 3)) (N 22391 1 (L 22390 1) (L 22392 1))) (N 22405 14 (N 22403 9 (L 22402 6) (L 22404
  8)) (N 22409 1 (L 22406 3) (L 22410 4))))))) (N 22508 1 (N 22460 1 (N 22432 2 (N 22422 3 (N 22417 9 (N
  22415 3 (N 22413 13 (L 22412 13) (E)) (L 22416 15)) (N 22419 11 (L 22418 14) (L 22420 3))) (N 22427 3
  (N 22425 14 (N 22424 9 (L 22423 15) (E)) (L 22426 11)) (N 22430 13 (L 22429 12) (L 22431 6)))) (N 22450
  5 (N 22438 6 (N 22436 12 (N 22434 2 (L 22433 2) (E)) (L 22437 13)) (N 22440 2 (L 22439 2) (L 22441 2)))
  (N 22455 3 (N 22453 8 (N 22452 9 (L 22451 6) (E)) (L 22454 14)) (N 22458 10 (L 22457 8) (L 22459 1)))))
  (N 22481 1 (N 22471 13 (N 22466 6 (N 22464 7 (N 22462 1 (L 22461 1) (E)) (L 22465 16)) (N 22468 2 (L
  22467 2) (L 22469 2))) (N 22476 1 (N 22474 1 (N 22473 1 (L 22472 16) (E)) (L 22475 1)) (N 22479 3 (L
  22478 2) (L 22480 1)))) (N 22499 10 (N 22487 1 (N 22485 2 (N 22483 1 (L 22482 1) (E)) (L 22486 4)) (N
  22489 1 (L 22488 1) (L 22490 1))) (N 22503 1 (N 22501 1 (L 22500 5) (L 22502 1)) (N 22506 8 (L 22504 1)
  (L 22507 10)))))) (N 22557 1 (N 22529 1 (N 22518 1 (N 22514 16 (N 22511 1 (N 22510 1 (L 22509 1) (E))
  (L 22513 7)) (N 22516 1 (L 22515 1) (L 22517 1))) (N 22524 1 (N 22522 1 (N 22521 16 (L 22520 13) (E))
  (L 22523 1)) (N 22527 2 (L 22525 1) (L 22528 3)))) (N 22539 1 (N 22535 4 (N 22532 1 (N 22531 1 (L 22530
  1) (E)) (L 22534 2)) (N 22537 1 (L 22536 1) (L 22538 1))) (N 22552 1 (N 22550 1 (N 22549 5 (L 22548 10)
  (E)) (L 22551 1)) (N 22555 2 (L 22553 1) (L 22556 3))))) (N 22578 1 (N 22567 1 (N 22563 3 (N 22560 1 (N
  22559 1 (L 22558 1) (E)) (L 22562 13)) (N 22565 1 (L 22564 1) (L 22566 1))) (N 22573 1 (N 22571 1 (N
  22570 3 (L 22569 5) (E)) (L 22572 1)) (N 22576 2 (L 22574 1) (L 22577 2)))) (N 22588 1 (N 22584 2 (N
  22581 1 (N 22580 1 (L 22579 1) (E)) (L 22583 2)) (N 22586 1 (L 22585 1) (L 22587 1))) (N 22600 1 (N
  22598 3 (L 22597 7) (L 22599 1)) (N 22602 1 (L 22601 1) (L 22604 2)))))))

private def z2Tree5_s9 : RankBst :=
  open RankBst in
  N 23141 1 (N 22793 4 (N 22703 11 (N 22626 2 (N 22615 1 (N 22611 13 (N 22608 1 (N 22607 1 (L 22606 1)
  (E)) (L 22609 1)) (N 22613 1 (L 22612 3) (L 22614 1))) (N 22621 1 (N 22619 3 (N 22618 5 (L 22616 1)
  (E)) (L 22620 1)) (N 22623 1 (L 22622 1) (L 22625 2)))) (N 22636 1 (N 22632 2 (N 22629 1 (N 22628 1 (L
  22627 1) (E)) (L 22630 1)) (N 22634 1 (L 22633 2) (L 22635 1))) (N 22698 4 (N 22696 6 (N 22695 2 (L
  22637 1) (E)) (L 22697 1)) (N 22700 13 (L 22699 4) (L 22702 14))))) (N 22724 8 (N 22713 1 (N 22709 8 (N
  22706 6 (N 22705 14 (L 22704 3) (E)) (L 22707 3)) (N 22711 1 (L 22710 6) (L 22712 1))) (N 22719 1 (N
  22717 6 (N 22716 13 (L 22714 1) (E)) (L 22718 1)) (N 22721 1 (L 22720 1) (L 22723 10)))) (N 22734 1 (N
  22730 2 (N 22727 1 (N 22726 1 (L 22725 1) (E)) (L 22728 1)) (N 22732 1 (L 22731 3) (L 22733 1))) (N
  22746 1 (N 22744 2 (L 22735 1) (L 22745 11)) (N 22748 1 (L 22747 1) (L 22749 1)))))) (N 23052 5 (N
  22940 2 (N 22845 1 (N 22798 1 (N 22796 1 (N 22795 1 (L 22794 3) (E)) (L 22797 1)) (N 22843 11 (L 22842
  2) (L 22844 1))) (N 22893 1 (N 22891 2 (N 22847 1 (L 22846 1) (E)) (L 22892 3)) (N 22895 1 (L 22894 1)
  (L 22896 1)))) (N 23041 1 (N 22945 1 (N 22943 1 (N 22942 1 (L 22941 3) (E)) (L 22944 1)) (N 23039 17 (L
  23038 11) (L 23040 1))) (N 23047 1 (N 23045 12 (N 23043 1 (L 23042 1) (E)) (L 23046 3)) (N 23049 1 (L
  23048 1) (L 23050 1))))) (N 23073 1 (N 23062 1 (N 23057 1 (N 23055 1 (N 23054 1 (L 23053 7) (E)) (L
  23056 1)) (N 23060 4 (L 23059 1) (L 23061 1))) (N 23068 1 (N 23066 1 (N 23064 1 (L 23063 1) (E)) (L
  23067 3)) (N 23070 1 (L 23069 1) (L 23071 1)))) (N 23090 1 (N 23078 1 (N 23076 1 (N 23075 1 (L 23074 3)
  (E)) (L 23077 1)) (N 23088 11 (L 23087 2) (L 23089 1))) (N 23137 3 (N 23092 1 (L 23091 1) (L 23136 4))
  (N 23139 1 (L 23138 1) (L 23140 1))))))) (N 23532 1 (N 23400 1 (N 23288 1 (N 23236 1 (N 23189 1 (N
  23187 1 (N 23186 11 (L 23185 2) (E)) (L 23188 1)) (N 23234 2 (L 23190 1) (L 23235 3))) (N 23284 3 (N
  23239 1 (N 23238 1 (L 23237 1) (E)) (L 23283 2)) (N 23286 1 (L 23285 1) (L 23287 1)))) (N 23390 1 (N
  23385 1 (N 23383 1 (N 23382 2 (L 23381 11) (E)) (L 23384 1)) (N 23388 12 (L 23386 1) (L 23389 3))) (N
  23396 16 (N 23393 1 (N 23392 1 (L 23391 1) (E)) (L 23395 5)) (N 23398 1 (L 23397 1) (L 23399 1))))) (N
  23421 1 (N 23411 1 (N 23406 1 (N 23404 1 (N 23403 4 (L 23402 1) (E)) (L 23405 1)) (N 23409 1 (L 23407
  1) (L 23410 3))) (N 23417 2 (N 23414 1 (N 23413 1 (L 23412 1) (E)) (L 23416 1)) (N 23419 1 (L 23418 1)
  (L 23420 1)))) (N 23481 1 (N 23434 1 (N 23432 1 (N 23431 2 (L 23430 2) (E)) (L 23433 1)) (N 23479 2 (L
  23435 1) (L 23480 3))) (N 23528 2 (N 23483 1 (L 23482 1) (L 23484 1)) (N 23530 1 (L 23529 2) (L 23531
  1)))))) (N 23749 1 (N 23728 1 (N 23627 2 (N 23580 1 (N 23578 2 (N 23577 2 (L 23533 1) (E)) (L 23579 1))
  (N 23582 1 (L 23581 1) (L 23626 2))) (N 23724 4 (N 23630 1 (N 23629 1 (L 23628 1) (E)) (L 23631 1)) (N
  23726 1 (L 23725 2) (L 23727 1)))) (N 23739 3 (N 23734 1 (N 23732 3 (N 23731 3 (L 23729 1) (E)) (L
  23733 1)) (N 23736 1 (L 23735 1) (L 23738 5))) (N 23745 1 (N 23742 1 (N 23741 1 (L 23740 1) (E)) (L
  23743 1)) (N 23747 1 (L 23746 3) (L 23748 1))))) (N 23777 1 (N 23760 2 (N 23755 1 (N 23753 3 (N 23752 1
  (L 23750 1) (E)) (L 23754 1)) (N 23757 1 (L 23756 1) (L 23759 1))) (N 23773 2 (N 23763 1 (N 23762 1 (L
  23761 1) (E)) (L 23764 1)) (N 23775 1 (L 23774 2) (L 23776 1)))) (N 23872 2 (N 23825 1 (N 23823 3 (N
  23822 2 (L 23778 1) (E)) (L 23824 1)) (N 23827 1 (L 23826 1) (L 23871 2))) (N 23876 1 (N 23874 1 (L
  23873 1) (L 23875 1)) (N 23921 2 (L 23920 2) (L 23922 1)))))))

private def z2Tree5_s10 : RankBst :=
  open RankBst in
  N 26812 17 (N 24608 1 (N 24476 1 (N 24420 8 (N 24410 7 (N 23971 1 (N 23969 2 (N 23925 1 (L 23924 1)
  (E)) (L 23970 2)) (N 23973 1 (L 23972 1) (L 23974 1))) (N 24415 6 (N 24413 14 (N 24412 15 (L 24411 17)
  (E)) (L 24414 5)) (N 24418 11 (L 24417 5) (L 24419 9)))) (N 24466 14 (N 24461 1 (N 24459 16 (N 24422 3
  (L 24421 14) (E)) (L 24460 3)) (N 24463 1 (L 24462 1) (L 24464 1))) (N 24471 3 (N 24469 14 (N 24468 3
  (L 24467 8) (E)) (L 24470 6)) (N 24474 3 (L 24473 13) (L 24475 1))))) (N 24497 1 (N 24487 5 (N 24482 1
  (N 24480 4 (N 24478 1 (L 24477 1) (E)) (L 24481 3)) (N 24484 1 (L 24483 1) (L 24485 1))) (N 24492 1 (N
  24490 1 (N 24489 1 (L 24488 3) (E)) (L 24491 1)) (N 24495 3 (L 24494 2) (L 24496 1)))) (N 24557 2 (N
  24510 1 (N 24508 10 (N 24499 1 (L 24498 1) (E)) (L 24509 11)) (N 24512 1 (L 24511 1) (L 24513 1))) (N
  24561 1 (N 24559 1 (L 24558 3) (L 24560 1)) (N 24606 7 (L 24562 1) (L 24607 3)))))) (N 25447 2 (N 24851
  2 (N 24660 1 (N 24656 3 (N 24611 1 (N 24610 1 (L 24609 1) (E)) (L 24655 2)) (N 24658 1 (L 24657 1) (L
  24659 1))) (N 24763 1 (N 24761 11 (N 24760 5 (L 24753 12) (E)) (L 24762 1)) (N 24765 1 (L 24764 1) (L
  24802 16)))) (N 25107 1 (N 25103 7 (N 24998 1 (N 24949 1 (L 24900 1) (E)) (L 25096 9)) (N 25105 1 (L
  25104 3) (L 25106 1))) (N 25292 2 (N 25194 2 (N 25145 6 (L 25108 1) (E)) (L 25243 2)) (N 25439 1 (L
  25341 2) (L 25446 2))))) (N 25880 2 (N 25684 1 (N 25488 16 (N 25450 1 (N 25449 1 (L 25448 1) (E)) (L
  25451 1)) (N 25586 1 (L 25537 2) (L 25635 1))) (N 25792 1 (N 25790 2 (N 25789 2 (L 25782 1) (E)) (L
  25791 1)) (N 25794 1 (L 25793 1) (L 25831 2)))) (N 26136 1 (N 26132 2 (N 26027 1 (N 25978 1 (L 25929 1)
  (E)) (L 26125 1)) (N 26134 1 (L 26133 2) (L 26135 1))) (N 26272 1 (N 26174 2 (L 26137 1) (L 26223 2))
  (N 26370 1 (L 26321 1) (L 26811 12))))))) (N 27154 12 (N 26889 3 (N 26868 3 (N 26822 1 (N 26818 2 (N
  26815 1 (N 26814 1 (L 26813 15) (E)) (L 26816 1)) (N 26820 1 (L 26819 2) (L 26821 1))) (N 26863 1 (N
  26861 17 (N 26860 17 (L 26823 1) (E)) (L 26862 1)) (N 26865 1 (L 26864 1) (L 26867 4)))) (N 26878 1 (N
  26874 2 (N 26871 1 (N 26870 1 (L 26869 1) (E)) (L 26872 1)) (N 26876 1 (L 26875 2) (L 26877 1))) (N
  26884 1 (N 26882 3 (N 26881 1 (L 26879 1) (E)) (L 26883 1)) (N 26886 1 (L 26885 1) (L 26888 1))))) (N
  26959 1 (N 26899 1 (N 26895 1 (N 26892 1 (N 26891 1 (L 26890 1) (E)) (L 26893 1)) (N 26897 1 (L 26896
  2) (L 26898 1))) (N 26912 1 (N 26910 3 (N 26909 2 (L 26900 1) (E)) (L 26911 1)) (N 26914 1 (L 26913 1)
  (L 26958 1)))) (N 27011 1 (N 27007 1 (N 26962 1 (N 26961 1 (L 26960 1) (E)) (L 26963 1)) (N 27009 1 (L
  27008 1) (L 27010 1))) (N 27058 1 (N 27056 1 (L 27012 1) (L 27057 1)) (N 27060 1 (L 27059 1) (L 27061
  1)))))) (N 28183 1 (N 27509 1 (N 27301 1 (N 27165 1 (N 27163 1 (N 27162 11 (L 27161 5) (E)) (L 27164
  1)) (N 27203 1 (L 27166 1) (L 27252 2))) (N 27505 3 (N 27497 9 (N 27399 1 (L 27350 1) (E)) (L 27504 7))
  (N 27507 1 (L 27506 1) (L 27508 1)))) (N 27849 1 (N 27742 1 (N 27644 1 (N 27595 2 (L 27546 6) (E)) (L
  27693 1)) (N 27847 2 (L 27840 1) (L 27848 2))) (N 27938 2 (N 27852 1 (N 27851 1 (L 27850 1) (E)) (L
  27889 1)) (N 28036 1 (L 27987 1) (L 28085 1))))) (N 28538 1 (N 28330 1 (N 28194 1 (N 28192 1 (N 28191 2
  (L 28190 2) (E)) (L 28193 1)) (N 28232 1 (L 28195 1) (L 28281 2))) (N 28534 2 (N 28526 1 (N 28428 1 (L
  28379 1) (E)) (L 28533 2)) (N 28536 1 (L 28535 1) (L 28537 1)))) (N 29215 1 (N 28771 1 (N 28673 1 (N
  28624 2 (L 28575 1) (E)) (L 28722 1)) (N 29213 2 (L 29212 12) (L 29214 15))) (N 29220 2 (N 29217 1 (L
  29216 1) (L 29219 2)) (N 29222 1 (L 29221 1) (L 29223 1)))))))

private def z2Tree5_s11 : RankBst :=
  open RankBst in
  N 31672 1 (N 29751 1 (N 29301 1 (N 29280 1 (N 29270 1 (N 29265 1 (N 29263 1 (N 29262 2 (L 29261 17)
  (E)) (L 29264 1)) (N 29268 4 (L 29266 1) (L 29269 3))) (N 29276 2 (N 29273 1 (N 29272 1 (L 29271 1)
  (E)) (L 29275 2)) (N 29278 1 (L 29277 1) (L 29279 1)))) (N 29291 1 (N 29286 1 (N 29284 1 (N 29283 2 (L
  29282 1) (E)) (L 29285 1)) (N 29289 1 (L 29287 1) (L 29290 3))) (N 29297 2 (N 29294 1 (N 29293 1 (L
  29292 1) (E)) (L 29296 1)) (N 29299 1 (L 29298 1) (L 29300 1))))) (N 29413 1 (N 29361 1 (N 29314 1 (N
  29312 1 (N 29311 3 (L 29310 2) (E)) (L 29313 1)) (N 29359 1 (L 29315 1) (L 29360 1))) (N 29409 1 (N
  29364 1 (N 29363 1 (L 29362 1) (E)) (L 29408 1)) (N 29411 1 (L 29410 1) (L 29412 1)))) (N 29563 2 (N
  29461 1 (N 29459 1 (N 29458 1 (L 29457 1) (E)) (L 29460 1)) (N 29555 3 (L 29462 1) (L 29562 2))) (N
  29567 1 (N 29565 1 (L 29564 1) (L 29566 1)) (N 29653 2 (L 29604 1) (L 29702 1)))))) (N 30780 1 (N 30251
  1 (N 29947 4 (N 29907 1 (N 29905 2 (N 29898 4 (L 29800 1) (E)) (L 29906 2)) (N 29909 1 (L 29908 1) (L
  29910 1))) (N 30241 1 (N 30094 1 (N 30045 1 (L 29996 2) (E)) (L 30143 1)) (N 30249 2 (L 30248 2) (L
  30250 1)))) (N 30591 2 (N 30388 1 (N 30290 1 (N 30253 1 (L 30252 1) (E)) (L 30339 2)) (N 30486 1 (L
  30437 1) (L 30584 1))) (N 30596 1 (N 30594 1 (N 30593 1 (L 30592 2) (E)) (L 30595 1)) (N 30682 2 (L
  30633 1) (L 30731 1))))) (N 31617 1 (N 30976 1 (N 30936 1 (N 30934 2 (N 30927 1 (L 30829 1) (E)) (L
  30935 2)) (N 30938 1 (L 30937 1) (L 30939 1))) (N 31613 3 (N 31123 1 (N 31074 1 (L 31025 2) (E)) (L
  31172 1)) (N 31615 3 (L 31614 2) (L 31616 1)))) (N 31663 2 (N 31623 1 (N 31621 2 (N 31620 2 (L 31618 1)
  (E)) (L 31622 1)) (N 31625 1 (L 31624 1) (L 31662 4))) (N 31667 1 (N 31665 1 (L 31664 1) (L 31666 1))
  (N 31670 3 (L 31669 3) (L 31671 1))))))) (N 32397 2 (N 31763 1 (N 31693 1 (N 31683 1 (N 31678 1 (N
  31676 2 (N 31674 1 (L 31673 1) (E)) (L 31677 2)) (N 31680 1 (L 31679 1) (L 31681 1))) (N 31688 1 (N
  31686 1 (N 31685 1 (L 31684 2) (E)) (L 31687 1)) (N 31691 3 (L 31690 1) (L 31692 1)))) (N 31711 2 (N
  31699 1 (N 31697 1 (N 31695 1 (L 31694 1) (E)) (L 31698 2)) (N 31701 1 (L 31700 1) (L 31702 1))) (N
  31716 1 (N 31714 1 (N 31713 1 (L 31712 3) (E)) (L 31715 1)) (N 31761 1 (L 31760 1) (L 31762 1))))) (N
  31965 1 (N 31858 1 (N 31811 1 (N 31809 1 (N 31765 1 (L 31764 1) (E)) (L 31810 1)) (N 31813 1 (L 31812
  1) (L 31814 1))) (N 31863 1 (N 31861 1 (N 31860 1 (L 31859 1) (E)) (L 31862 1)) (N 31963 2 (L 31956 3)
  (L 31964 2)))) (N 32299 4 (N 32054 2 (N 31968 1 (N 31967 1 (L 31966 1) (E)) (L 32005 1)) (N 32152 1 (L
  32103 1) (L 32201 1))) (N 32309 1 (N 32307 2 (L 32306 2) (L 32308 1)) (N 32311 1 (L 32310 1) (L 32348
  4)))))) (N 33377 1 (N 32993 2 (N 32653 1 (N 32649 2 (N 32544 1 (N 32495 1 (L 32446 1) (E)) (L 32642 1))
  (N 32651 1 (L 32650 2) (L 32652 1))) (N 32838 1 (N 32740 2 (N 32691 1 (L 32654 1) (E)) (L 32789 1)) (N
  32985 1 (L 32887 1) (L 32992 2)))) (N 33230 1 (N 33034 1 (N 32996 1 (N 32995 1 (L 32994 1) (E)) (L
  32997 1)) (N 33132 1 (L 33083 2) (L 33181 1))) (N 33337 1 (N 33335 2 (L 33328 1) (L 33336 2)) (N 33339
  1 (L 33338 1) (L 33340 1))))) (N 36471 14 (N 36425 1 (N 36415 7 (N 33524 1 (N 33475 1 (L 33426 2) (E))
  (L 33573 1)) (N 36423 3 (L 36422 9) (L 36424 1))) (N 36466 1 (N 36464 16 (N 36427 1 (L 36426 1) (E)) (L
  36465 3)) (N 36468 1 (L 36467 1) (L 36469 1)))) (N 36660 10 (N 36476 3 (N 36474 14 (N 36473 3 (L 36472
  8) (E)) (L 36475 6)) (N 36562 5 (L 36513 10) (L 36611 10))) (N 36761 3 (N 36759 18 (L 36758 6) (L 36760
  5)) (N 36763 2 (L 36762 2) (L 36765 15)))))))

private def z2Tree5_s12 : RankBst :=
  open RankBst in
  N 41413 1 (N 37113 1 (N 36843 3 (N 36822 3 (N 36811 1 (N 36807 14 (N 36769 1 (N 36768 1 (L 36767 1)
  (E)) (L 36770 1)) (N 36809 1 (L 36808 3) (L 36810 1))) (N 36817 14 (N 36815 8 (N 36814 14 (L 36812 1)
  (E)) (L 36816 3)) (N 36819 3 (L 36818 6) (L 36821 4)))) (N 36832 1 (N 36828 4 (N 36825 1 (N 36824 1 (L
  36823 1) (E)) (L 36826 1)) (N 36830 1 (L 36829 3) (L 36831 1))) (N 36838 1 (N 36836 3 (N 36835 5 (L
  36833 1) (E)) (L 36837 1)) (N 36840 1 (L 36839 1) (L 36842 2))))) (N 36955 3 (N 36860 1 (N 36856 2 (N
  36846 1 (N 36845 1 (L 36844 1) (E)) (L 36847 1)) (N 36858 1 (L 36857 3) (L 36859 1))) (N 36908 1 (N
  36906 3 (N 36905 2 (L 36861 1) (E)) (L 36907 1)) (N 36910 1 (L 36909 1) (L 36954 2)))) (N 37007 1 (N
  37003 2 (N 36958 1 (N 36957 1 (L 36956 1) (E)) (L 36959 1)) (N 37005 1 (L 37004 3) (L 37006 1))) (N
  37109 8 (N 37101 12 (L 37008 1) (L 37108 15)) (N 37111 1 (L 37110 1) (L 37112 1)))))) (N 38142 1 (N
  37787 1 (N 37453 1 (N 37346 1 (N 37248 1 (N 37199 10 (L 37150 16) (E)) (L 37297 1)) (N 37451 2 (L 37444
  1) (L 37452 2))) (N 37542 2 (N 37456 1 (N 37455 1 (L 37454 1) (E)) (L 37493 1)) (N 37640 1 (L 37591 1)
  (L 37689 1)))) (N 37934 1 (N 37798 1 (N 37796 1 (N 37795 3 (L 37794 3) (E)) (L 37797 1)) (N 37836 1 (L
  37799 1) (L 37885 2))) (N 38138 2 (N 38130 1 (N 38032 1 (L 37983 1) (E)) (L 38137 2)) (N 38140 1 (L
  38139 1) (L 38141 1))))) (N 39061 1 (N 38872 14 (N 38375 1 (N 38277 1 (N 38228 2 (L 38179 1) (E)) (L
  38326 1)) (N 38823 9 (L 38816 4) (L 38865 16))) (N 38877 1 (N 38875 1 (N 38874 1 (L 38873 11) (E)) (L
  38876 1)) (N 38963 1 (L 38914 2) (L 39012 1)))) (N 41273 4 (N 40538 1 (N 39852 1 (N 39509 2 (L 39166
  15) (E)) (L 40195 1)) (N 41224 6 (L 41217 4) (L 41266 4))) (N 41277 1 (N 41275 1 (L 41274 3) (L 41276
  1)) (N 41315 2 (L 41278 1) (L 41364 1))))))) (N 53274 1 (N 46215 1 (N 43814 1 (N 43667 1 (N 42596 2 (N
  41910 2 (N 41567 3 (L 41462 1) (E)) (L 42253 2)) (N 43618 1 (L 42939 2) (L 43625 1))) (N 43678 1 (N
  43676 1 (N 43675 2 (L 43674 2) (E)) (L 43677 1)) (N 43716 1 (L 43679 1) (L 43765 1)))) (N 46068 1 (N
  44997 1 (N 44311 2 (N 43968 6 (L 43863 1) (E)) (L 44654 1)) (N 46019 1 (L 45340 1) (L 46026 1))) (N
  46079 1 (N 46077 1 (N 46076 2 (L 46075 2) (E)) (L 46078 1)) (N 46117 1 (L 46080 1) (L 46166 1))))) (N
  48616 1 (N 48469 1 (N 47398 1 (N 46712 2 (N 46369 2 (L 46264 1) (E)) (L 47055 1)) (N 48420 1 (L 47741
  1) (L 48427 1))) (N 48480 1 (N 48478 1 (N 48477 2 (L 48476 2) (E)) (L 48479 1)) (N 48518 1 (L 48481 1)
  (L 48567 1)))) (N 53230 2 (N 49799 1 (N 49113 2 (N 48770 2 (L 48665 1) (E)) (L 49456 1)) (N 53222 1 (L
  50142 1) (L 53229 2))) (N 53234 1 (N 53232 1 (L 53231 1) (L 53233 1)) (N 53272 1 (L 53271 1) (L 53273
  1)))))) (N 53626 1 (N 53570 1 (N 53320 1 (N 53280 1 (N 53278 2 (N 53276 1 (L 53275 1) (E)) (L 53279 2))
  (N 53282 1 (L 53281 1) (L 53283 1))) (N 53566 2 (N 53467 1 (N 53418 1 (L 53369 1) (E)) (L 53565 12)) (N
  53568 1 (L 53567 3) (L 53569 1)))) (N 53616 1 (N 53576 1 (N 53574 1 (N 53573 2 (L 53572 2) (E)) (L
  53575 1)) (N 53614 5 (L 53577 1) (L 53615 3))) (N 53622 3 (N 53619 1 (N 53618 1 (L 53617 1) (E)) (L
  53621 4)) (N 53624 1 (L 53623 1) (L 53625 1))))) (N 53647 1 (N 53637 1 (N 53632 1 (N 53630 1 (N 53629 2
  (L 53628 2) (E)) (L 53631 1)) (N 53635 1 (L 53633 1) (L 53636 3))) (N 53643 3 (N 53640 1 (N 53639 1 (L
  53638 1) (E)) (L 53642 1)) (N 53645 1 (L 53644 1) (L 53646 1)))) (N 53665 1 (N 53653 1 (N 53651 1 (N
  53650 2 (L 53649 1) (E)) (L 53652 1)) (N 53663 2 (L 53654 1) (L 53664 2))) (N 53712 1 (N 53667 1 (L
  53666 1) (L 53668 1)) (N 53714 1 (L 53713 1) (L 53715 1)))))))

private def z2Tree5_s13 : RankBst :=
  open RankBst in
  N 65288 1 (N 55721 1 (N 54447 1 (N 53918 1 (N 53811 1 (N 53764 1 (N 53762 1 (N 53761 1 (L 53717 1) (E))
  (L 53763 1)) (N 53766 1 (L 53765 1) (L 53810 1))) (N 53908 4 (N 53814 1 (N 53813 1 (L 53812 1) (E)) (L
  53815 1)) (N 53916 2 (L 53915 2) (L 53917 1)))) (N 54258 1 (N 54055 1 (N 53957 1 (N 53920 1 (L 53919 1)
  (E)) (L 54006 1)) (N 54153 1 (L 54104 1) (L 54251 1))) (N 54263 1 (N 54261 1 (N 54260 1 (L 54259 1)
  (E)) (L 54262 1)) (N 54349 1 (L 54300 1) (L 54398 1))))) (N 54947 1 (N 54643 1 (N 54603 1 (N 54601 1 (N
  54594 1 (L 54496 1) (E)) (L 54602 1)) (N 54605 1 (L 54604 1) (L 54606 1))) (N 54937 1 (N 54790 1 (N
  54741 1 (L 54692 1) (E)) (L 54839 1)) (N 54945 1 (L 54944 1) (L 54946 1)))) (N 55630 9 (N 55084 1 (N
  54986 1 (N 54949 1 (L 54948 1) (E)) (L 55035 1)) (N 55182 1 (L 55133 1) (L 55623 4))) (N 55681 1 (N
  55679 14 (L 55672 1) (L 55680 11)) (N 55683 1 (L 55682 1) (L 55684 1)))))) (N 60523 1 (N 58122 2 (N
  58024 4 (N 56316 2 (N 55868 1 (N 55819 1 (L 55770 1) (E)) (L 55973 1)) (N 57002 1 (L 56659 1) (L 57345
  1))) (N 58082 1 (N 58080 4 (N 58073 4 (L 58031 15) (E)) (L 58081 3)) (N 58084 1 (L 58083 1) (L 58085
  1)))) (N 60425 1 (N 58717 2 (N 58269 1 (N 58220 1 (L 58171 1) (E)) (L 58374 3)) (N 59403 1 (L 59060 1)
  (L 59746 1))) (N 60483 1 (N 60481 2 (N 60474 1 (L 60432 1) (E)) (L 60482 2)) (N 60485 1 (L 60484 1) (L
  60486 1))))) (N 62924 1 (N 62826 1 (N 61118 2 (N 60670 1 (N 60621 1 (L 60572 1) (E)) (L 60775 1)) (N
  61804 1 (L 61461 1) (L 62147 1))) (N 62884 1 (N 62882 2 (N 62875 1 (L 62833 1) (E)) (L 62883 2)) (N
  62886 1 (L 62885 1) (L 62887 1)))) (N 65227 1 (N 63519 2 (N 63071 1 (N 63022 1 (L 62973 1) (E)) (L
  63176 1)) (N 64205 1 (L 63862 1) (L 64548 1))) (N 65284 2 (N 65276 1 (L 65234 1) (L 65283 2)) (N 65286
  1 (L 65285 1) (L 65287 1))))))) (N 70451 1 (N 70375 1 (N 70079 1 (N 66949 1 (N 65577 1 (N 65423 1 (N
  65374 1 (L 65325 1) (E)) (L 65472 1)) (N 66263 1 (L 65920 2) (L 66606 1))) (N 70039 1 (N 70037 2 (N
  70036 2 (L 70029 1) (E)) (L 70038 1)) (N 70041 1 (L 70040 1) (L 70078 1)))) (N 70089 1 (N 70085 2 (N
  70082 1 (N 70081 1 (L 70080 1) (E)) (L 70083 1)) (N 70087 1 (L 70086 2) (L 70088 1))) (N 70274 1 (N
  70176 1 (N 70127 1 (L 70090 1) (E)) (L 70225 1)) (N 70373 2 (L 70372 12) (L 70374 3))))) (N 70431 1 (N
  70421 5 (N 70381 1 (N 70379 2 (N 70377 1 (L 70376 1) (E)) (L 70380 2)) (N 70383 1 (L 70382 1) (L 70384
  1))) (N 70426 1 (N 70424 1 (N 70423 1 (L 70422 2) (E)) (L 70425 1)) (N 70429 3 (L 70428 4) (L 70430
  1)))) (N 70442 1 (N 70437 1 (N 70435 2 (N 70433 1 (L 70432 1) (E)) (L 70436 2)) (N 70439 1 (L 70438 1)
  (L 70440 1))) (N 70446 1 (N 70444 1 (L 70443 2) (L 70445 1)) (N 70449 1 (L 70447 1) (L 70450 3)))))) (N
  70723 2 (N 70521 1 (N 70461 1 (N 70457 2 (N 70454 1 (N 70453 1 (L 70452 1) (E)) (L 70456 1)) (N 70459 1
  (L 70458 1) (L 70460 1))) (N 70474 1 (N 70472 1 (N 70471 2 (L 70470 2) (E)) (L 70473 1)) (N 70519 1 (L
  70475 1) (L 70520 1)))) (N 70573 1 (N 70569 1 (N 70524 1 (N 70523 1 (L 70522 1) (E)) (L 70568 1)) (N
  70571 1 (L 70570 1) (L 70572 1))) (N 70621 1 (N 70619 1 (N 70618 1 (L 70617 1) (E)) (L 70620 1)) (N
  70715 4 (L 70622 1) (L 70722 2))))) (N 71156 1 (N 70960 1 (N 70764 1 (N 70726 1 (N 70725 1 (L 70724 1)
  (E)) (L 70727 1)) (N 70862 1 (L 70813 1) (L 70911 1))) (N 71068 1 (N 71066 1 (N 71065 1 (L 71058 1)
  (E)) (L 71067 1)) (N 71070 1 (L 71069 1) (L 71107 1)))) (N 71412 1 (N 71408 1 (N 71303 1 (N 71254 1 (L
  71205 1) (E)) (L 71401 1)) (N 71410 1 (L 71409 1) (L 71411 1))) (N 71548 1 (N 71450 1 (L 71413 1) (L
  71499 1)) (N 71646 1 (L 71597 1) (L 71744 1)))))))

private def z2Tree5_s14 : RankBst :=
  open RankBst in
  N 87235 3 (N 79692 1 (N 74891 1 (N 72490 1 (N 71940 1 (N 71756 1 (N 71754 1 (N 71753 1 (L 71752 1) (E))
  (L 71755 1)) (N 71842 1 (L 71793 1) (L 71891 1))) (N 72486 2 (N 72437 2 (N 72430 2 (L 71989 1) (E)) (L
  72479 1)) (N 72488 1 (L 72487 2) (L 72489 1)))) (N 73809 1 (N 72675 1 (N 72577 1 (N 72528 1 (L 72491 1)
  (E)) (L 72626 1)) (N 73123 2 (L 72780 1) (L 73466 1))) (N 74887 2 (N 74838 2 (N 74831 4 (L 74152 1)
  (E)) (L 74880 4)) (N 74889 1 (L 74888 2) (L 74890 1))))) (N 77292 1 (N 76210 1 (N 75076 1 (N 74978 1 (N
  74929 2 (L 74892 1) (E)) (L 75027 1)) (N 75524 2 (L 75181 2) (L 75867 1))) (N 77288 2 (N 77239 1 (N
  77232 1 (L 76553 1) (E)) (L 77281 1)) (N 77290 1 (L 77289 2) (L 77291 1)))) (N 78611 1 (N 77477 1 (N
  77379 1 (N 77330 1 (L 77293 1) (E)) (L 77428 1)) (N 77925 2 (L 77582 1) (L 78268 1))) (N 79682 1 (N
  79633 1 (L 78954 1) (L 79640 1)) (N 79690 2 (L 79689 2) (L 79691 1)))))) (N 86848 1 (N 82093 1 (N 80669
  1 (N 79829 1 (N 79731 1 (N 79694 1 (L 79693 1) (E)) (L 79780 1)) (N 79983 1 (L 79878 1) (L 80326 2)))
  (N 82083 1 (N 82034 1 (N 81355 1 (L 81012 1) (E)) (L 82041 1)) (N 82091 2 (L 82090 2) (L 82092 1)))) (N
  83070 1 (N 82230 1 (N 82132 1 (N 82095 1 (L 82094 1) (E)) (L 82181 1)) (N 82384 1 (L 82279 1) (L 82727
  2))) (N 86844 2 (N 86836 1 (N 83756 1 (L 83413 1) (E)) (L 86843 2)) (N 86846 1 (L 86845 1) (L 86847
  1))))) (N 87180 2 (N 86894 1 (N 86889 1 (N 86887 1 (N 86886 1 (L 86885 1) (E)) (L 86888 1)) (N 86892 2
  (L 86890 1) (L 86893 2))) (N 86983 1 (N 86897 1 (N 86896 1 (L 86895 1) (E)) (L 86934 1)) (N 87081 1 (L
  87032 1) (L 87179 3)))) (N 87190 1 (N 87186 2 (N 87183 1 (N 87182 1 (L 87181 3) (E)) (L 87184 1)) (N
  87188 1 (L 87187 2) (L 87189 1))) (N 87230 1 (N 87228 3 (L 87191 1) (L 87229 2)) (N 87232 1 (L 87231 1)
  (L 87233 1))))))) (N 87876 1 (N 87326 1 (N 87256 1 (N 87245 1 (N 87240 1 (N 87238 1 (N 87237 1 (L 87236
  3) (E)) (L 87239 1)) (N 87243 2 (L 87242 2) (L 87244 1))) (N 87251 1 (N 87249 1 (N 87247 1 (L 87246 1)
  (E)) (L 87250 2)) (N 87253 1 (L 87252 1) (L 87254 1)))) (N 87266 1 (N 87261 1 (N 87259 1 (N 87258 1 (L
  87257 3) (E)) (L 87260 1)) (N 87264 2 (L 87263 1) (L 87265 1))) (N 87279 1 (N 87277 2 (N 87268 1 (L
  87267 1) (E)) (L 87278 2)) (N 87281 1 (L 87280 1) (L 87282 1))))) (N 87522 3 (N 87378 1 (N 87331 1 (N
  87329 1 (N 87328 1 (L 87327 1) (E)) (L 87330 1)) (N 87376 1 (L 87375 1) (L 87377 1))) (N 87426 1 (N
  87424 1 (N 87380 1 (L 87379 1) (E)) (L 87425 1)) (N 87428 1 (L 87427 1) (L 87429 1)))) (N 87669 1 (N
  87533 1 (N 87531 1 (N 87530 2 (L 87529 2) (E)) (L 87532 1)) (N 87571 1 (L 87534 1) (L 87620 1))) (N
  87872 1 (N 87767 1 (L 87718 1) (L 87865 1)) (N 87874 1 (L 87873 1) (L 87875 1)))))) (N 89295 1 (N 88453
  1 (N 88216 1 (N 88061 1 (N 87963 1 (N 87914 1 (L 87877 1) (E)) (L 88012 1)) (N 88208 1 (L 88110 1) (L
  88215 1))) (N 88257 1 (N 88219 1 (N 88218 1 (L 88217 1) (E)) (L 88220 1)) (N 88355 1 (L 88306 1) (L
  88404 1)))) (N 88649 1 (N 88561 1 (N 88559 1 (N 88558 1 (L 88551 1) (E)) (L 88560 1)) (N 88563 1 (L
  88562 1) (L 88600 1))) (N 89244 2 (N 88796 1 (N 88747 1 (L 88698 1) (E)) (L 89237 2)) (N 89293 2 (L
  89286 1) (L 89294 2))))) (N 91696 1 (N 89930 2 (N 89384 1 (N 89298 1 (N 89297 1 (L 89296 1) (E)) (L
  89335 1)) (N 89482 1 (L 89433 1) (L 89587 1))) (N 91645 2 (N 90959 1 (N 90616 1 (L 90273 1) (E)) (L
  91638 3)) (N 91694 2 (L 91687 3) (L 91695 2)))) (N 92331 2 (N 91785 1 (N 91699 1 (N 91698 1 (L 91697 1)
  (E)) (L 91736 2)) (N 91883 1 (L 91834 1) (L 91988 2))) (N 94039 1 (N 93017 1 (L 92674 1) (L 93360 1))
  (N 94088 1 (L 94046 1) (L 94095 2)))))))

private def z2Tree5_s15 : RankBst :=
  open RankBst in
  N 104234 1 (N 103839 1 (N 98898 2 (N 96497 2 (N 94389 1 (N 94137 1 (N 94099 1 (N 94098 1 (L 94097 1)
  (E)) (L 94100 1)) (N 94235 1 (L 94186 1) (L 94284 1))) (N 96440 1 (N 95418 1 (N 95075 1 (L 94732 2)
  (E)) (L 95761 1)) (N 96489 1 (L 96447 1) (L 96496 2)))) (N 96790 1 (N 96538 1 (N 96500 1 (N 96499 1 (L
  96498 1) (E)) (L 96501 1)) (N 96636 1 (L 96587 1) (L 96685 1))) (N 98841 1 (N 97819 1 (N 97476 1 (L
  97133 2) (E)) (L 98162 1)) (N 98890 1 (L 98848 1) (L 98897 2))))) (N 103653 1 (N 99191 1 (N 98939 1 (N
  98901 1 (N 98900 1 (L 98899 1) (E)) (L 98902 1)) (N 99037 1 (L 98988 1) (L 99086 1))) (N 103643 1 (N
  100220 1 (N 99877 1 (L 99534 2) (E)) (L 100563 1)) (N 103651 2 (L 103650 2) (L 103652 1)))) (N 103699 2
  (N 103694 1 (N 103692 1 (N 103655 1 (L 103654 1) (E)) (L 103693 1)) (N 103696 1 (L 103695 1) (L 103697
  1))) (N 103703 1 (N 103701 1 (L 103700 2) (L 103702 1)) (N 103741 1 (L 103704 1) (L 103790 1)))))) (N
  104060 1 (N 104039 1 (N 103994 2 (N 103989 1 (N 103987 2 (N 103986 3 (L 103888 1) (E)) (L 103988 3)) (N
  103991 1 (L 103990 1) (L 103993 2))) (N 104035 3 (N 103997 1 (N 103996 1 (L 103995 1) (E)) (L 103998
  1)) (N 104037 1 (L 104036 2) (L 104038 1)))) (N 104050 2 (N 104045 1 (N 104043 3 (N 104042 3 (L 104040
  1) (E)) (L 104044 1)) (N 104047 1 (L 104046 1) (L 104049 2))) (N 104056 1 (N 104053 1 (N 104052 1 (L
  104051 1) (E)) (L 104054 1)) (N 104058 1 (L 104057 2) (L 104059 1))))) (N 104088 1 (N 104071 2 (N
  104066 1 (N 104064 3 (N 104063 1 (L 104061 1) (E)) (L 104065 1)) (N 104068 1 (L 104067 1) (L 104070
  1))) (N 104084 2 (N 104074 1 (N 104073 1 (L 104072 1) (E)) (L 104075 1)) (N 104086 1 (L 104085 2) (L
  104087 1)))) (N 104183 1 (N 104136 1 (N 104134 1 (N 104133 1 (L 104089 1) (E)) (L 104135 1)) (N 104138
  1 (L 104137 1) (L 104182 1))) (N 104187 1 (N 104185 1 (L 104184 1) (L 104186 1)) (N 104232 1 (L 104231
  1) (L 104233 1))))))) (N 108494 3 (N 105162 1 (N 104681 1 (N 104341 1 (N 104337 2 (N 104329 3 (N 104236
  1 (L 104235 1) (E)) (L 104336 2)) (N 104339 1 (L 104338 1) (L 104340 1))) (N 104574 1 (N 104476 1 (N
  104427 1 (L 104378 1) (E)) (L 104525 1)) (N 104679 1 (L 104672 1) (L 104680 1)))) (N 105015 1 (N 104770
  1 (N 104684 1 (N 104683 1 (L 104682 1) (E)) (L 104721 1)) (N 104868 1 (L 104819 1) (L 104917 1))) (N
  105026 1 (N 105024 1 (N 105023 1 (L 105022 1) (E)) (L 105025 1)) (N 105064 1 (L 105027 1) (L 105113
  1))))) (N 106100 2 (N 105370 1 (N 105366 1 (N 105358 1 (N 105260 1 (L 105211 1) (E)) (L 105365 1)) (N
  105368 1 (L 105367 1) (L 105369 1))) (N 105603 1 (N 105505 1 (N 105456 1 (L 105407 1) (E)) (L 105554
  1)) (N 106051 2 (L 106044 2) (L 106093 1)))) (N 106289 1 (N 106105 1 (N 106103 1 (N 106102 1 (L 106101
  2) (E)) (L 106104 1)) (N 106191 1 (L 106142 1) (L 106240 1))) (N 107423 1 (N 106737 2 (L 106394 1) (L
  107080 1)) (N 108445 3 (L 107766 1) (L 108452 2)))))) (N 113254 1 (N 110895 1 (N 108641 1 (N 108505 1
  (N 108503 1 (N 108502 2 (L 108501 2) (E)) (L 108504 1)) (N 108543 2 (L 108506 1) (L 108592 1))) (N
  109824 1 (N 109138 2 (N 108795 2 (L 108690 1) (E)) (L 109481 1)) (N 110846 1 (L 110167 1) (L 110853
  1)))) (N 111042 1 (N 110906 1 (N 110904 1 (N 110903 2 (L 110902 2) (E)) (L 110905 1)) (N 110944 1 (L
  110907 1) (L 110993 1))) (N 111882 1 (N 111196 1 (L 111091 1) (L 111539 2)) (N 112568 1 (L 112225 1) (L
  113247 1))))) (N 115655 1 (N 113394 1 (N 113306 1 (N 113304 2 (N 113303 2 (L 113296 1) (E)) (L 113305
  1)) (N 113308 1 (L 113307 1) (L 113345 1))) (N 114283 1 (N 113597 1 (N 113492 1 (L 113443 1) (E)) (L
  113940 2)) (N 114969 1 (L 114626 1) (L 115648 1)))) (N 115795 1 (N 115707 1 (N 115705 2 (N 115704 2 (L
  115697 1) (E)) (L 115706 1)) (N 115709 1 (L 115708 1) (L 115746 1))) (N 116341 2 (N 115893 1 (L 115844
  1) (L 115998 1)) (N 117027 1 (L 116684 1) (L 117370 1)))))))

private def z2Tree5 : RankBst :=
  open RankBst in
  N 21519 1 (N 3513 1 (N 1122 3 (N 432 1 (z2Tree5_s0) (z2Tree5_s1)) (N 2867 1 (z2Tree5_s2) (z2Tree5_s3)))
  (N 10203 1 (N 5287 3 (z2Tree5_s4) (z2Tree5_s5)) (N 15394 1 (z2Tree5_s6) (z2Tree5_s7)))) (N 36766 3 (N
  23923 1 (N 22605 3 (z2Tree5_s8) (z2Tree5_s9)) (N 29224 1 (z2Tree5_s10) (z2Tree5_s11))) (N 71751 1 (N
  53716 1 (z2Tree5_s12) (z2Tree5_s13)) (N 94096 2 (z2Tree5_s14) (z2Tree5_s15))))

private def z2UpReg4 : Z2UpBst :=
  open Z2UpBst in
  N 8 ⟨[1,2],3,2,[5],2⟩ (N 1 ⟨[1],2,2,[3],2⟩ (L 0 ⟨[],1,2,[1],1⟩) (L 7 ⟨[1,1],3,3,[2,2],2⟩)) (N 49
  ⟨[1,2,1],4,3,[4,2],2⟩ (L 44 ⟨[1,1,2],4,3,[2,4],2⟩) (L 50 ⟨[1,2,2],4,2,[5],2⟩))

private def z2UpFlip4 : Z2UpBst :=
  open Z2UpBst in
  N 50 ⟨[1,2,2],4,1,[],5⟩ (N 19 ⟨[3,1],3,3,[1,2],3⟩ (N 8 ⟨[1,2],3,1,[],5⟩ (N 7 ⟨[1,1],3,2,[2],2⟩ (L 1
  ⟨[1],2,1,[],3⟩) (E)) (L 13 ⟨[2,1],3,3,[1,1],3⟩)) (N 44 ⟨[1,1,2],4,2,[2],4⟩ (N 43 ⟨[1,1,1],4,3,[2,1],2⟩
  (L 25 ⟨[4,1],3,3,[1,3],3⟩) (E)) (L 49 ⟨[1,2,1],4,2,[4],2⟩))) (N 115 ⟨[3,1,1],4,4,[1,2,2],2⟩ (N 79
  ⟨[2,1,1],4,4,[1,1,2],2⟩ (N 61 ⟨[1,4,1],4,3,[3,2],3⟩ (L 55 ⟨[1,3,1],4,3,[3,1],3⟩) (E)) (L 80
  ⟨[2,1,2],4,3,[1,1],5⟩)) (N 151 ⟨[4,1,1],4,4,[1,3,2],2⟩ (L 116 ⟨[3,1,2],4,3,[1,2],5⟩) (L 152
  ⟨[4,1,2],4,3,[1,3],5⟩)))

private def z2UpReg5 : Z2UpBst :=
  open Z2UpBst in
  N 85 ⟨[1,5,1],4,4,[3,3,3],2⟩ (N 22 ⟨[3,1],3,4,[1,2,3],2⟩ (N 8 ⟨[1,1],3,3,[2,2],2⟩ (N 3
  ⟨[3],2,4,[1,2,1],1⟩ (N 1 ⟨[1],2,2,[3],2⟩ (L 0 ⟨[],1,2,[1],1⟩) (L 2 ⟨[2],2,4,[1,1,1],1⟩)) (N 5
  ⟨[5],2,4,[1,4,1],1⟩ (L 4 ⟨[4],2,4,[1,3,1],1⟩) (E))) (N 11 ⟨[1,4],3,4,[3,2,1],1⟩ (N 10
  ⟨[1,3],3,4,[3,1,1],1⟩ (L 9 ⟨[1,2],3,2,[5],2⟩) (E)) (N 15 ⟨[2,1],3,4,[1,1,3],2⟩ (L 12
  ⟨[1,5],3,4,[3,3,1],1⟩) (E)))) (N 65 ⟨[1,2,2],4,2,[6],2⟩ (N 57 ⟨[1,1,1],4,4,[2,1,2],2⟩ (N 36
  ⟨[5,1],3,4,[1,4,3],2⟩ (L 29 ⟨[4,1],3,4,[1,3,3],2⟩) (E)) (N 64 ⟨[1,2,1],4,3,[4,2],2⟩ (L 58
  ⟨[1,1,2],4,3,[2,4],2⟩) (E))) (N 68 ⟨[1,2,5],4,4,[5,3,1],1⟩ (N 67 ⟨[1,2,4],4,4,[5,2,1],1⟩ (L 66
  ⟨[1,2,3],4,4,[5,1,1],1⟩) (E)) (N 78 ⟨[1,4,1],4,4,[3,2,3],2⟩ (L 71 ⟨[1,3,1],4,4,[3,1,3],2⟩) (E))))) (N
  459 ⟨[1,2,2,4],5,4,[6,2,1],1⟩ (N 408 ⟨[1,1,2,2],5,3,[2,6],2⟩ (N 254 ⟨[5,1,2],4,4,[1,4,5],2⟩ (N 156
  ⟨[3,1,2],4,4,[1,2,5],2⟩ (L 107 ⟨[2,1,2],4,4,[1,1,5],2⟩) (L 205 ⟨[4,1,2],4,4,[1,3,5],2⟩)) (N 407
  ⟨[1,1,2,1],5,4,[2,3,2],2⟩ (L 401 ⟨[1,1,1,2],5,4,[2,1,4],2⟩) (E))) (N 456 ⟨[1,2,2,1],5,3,[6,2],2⟩ (N
  450 ⟨[1,2,1,2],5,3,[4,4],2⟩ (L 449 ⟨[1,2,1,1],5,4,[4,1,2],2⟩) (E)) (N 458 ⟨[1,2,2,3],5,4,[6,1,1],1⟩ (L
  457 ⟨[1,2,2,2],5,2,[6],2⟩) (E)))) (N 548 ⟨[1,4,1,2],5,4,[3,2,5],2⟩ (N 470 ⟨[1,2,4,1],5,4,[5,2,3],2⟩ (N
  463 ⟨[1,2,3,1],5,4,[5,1,3],2⟩ (L 460 ⟨[1,2,2,5],5,4,[6,3,1],1⟩) (E)) (N 499 ⟨[1,3,1,2],5,4,[3,1,5],2⟩
  (L 477 ⟨[1,2,5,1],5,4,[5,3,3],2⟩) (E))) (N 1094 ⟨[3,1,2,2],5,4,[1,2,6],2⟩ (N 751
  ⟨[2,1,2,2],5,4,[1,1,6],2⟩ (L 597 ⟨[1,5,1,2],5,4,[3,3,5],2⟩) (E)) (N 1780 ⟨[5,1,2,2],5,4,[1,4,6],2⟩ (L
  1437 ⟨[4,1,2,2],5,4,[1,3,6],2⟩) (E)))))

private def z2UpFlip5 : Z2UpBst :=
  open Z2UpBst in
  N 526 ⟨[1,3,5,1],5,5,[3,1,1,4],3⟩ (N 211 ⟨[4,2,1],4,5,[1,3,1,1],3⟩ (N 106 ⟨[2,1,1],4,4,[1,1,2],2⟩ (N
  57 ⟨[1,1,1],4,3,[2,1],2⟩ (N 15 ⟨[2,1],3,3,[1,1],3⟩ (N 8 ⟨[1,1],3,2,[2],2⟩ (L 1 ⟨[1],2,1,[],3⟩) (L 9
  ⟨[1,2],3,1,[],5⟩)) (N 29 ⟨[4,1],3,3,[1,3],3⟩ (L 22 ⟨[3,1],3,3,[1,2],3⟩) (L 36 ⟨[5,1],3,3,[1,4],3⟩)))
  (N 71 ⟨[1,3,1],4,3,[3,1],3⟩ (N 64 ⟨[1,2,1],4,2,[4],2⟩ (L 58 ⟨[1,1,2],4,2,[2],4⟩) (L 65
  ⟨[1,2,2],4,1,[],6⟩)) (N 85 ⟨[1,5,1],4,3,[3,3],3⟩ (L 78 ⟨[1,4,1],4,3,[3,2],3⟩) (E)))) (N 156
  ⟨[3,1,2],4,3,[1,2],5⟩ (N 127 ⟨[2,4,1],4,5,[1,1,1,3],3⟩ (N 113 ⟨[2,2,1],4,5,[1,1,1,1],3⟩ (L 107
  ⟨[2,1,2],4,3,[1,1],5⟩) (L 120 ⟨[2,3,1],4,5,[1,1,1,2],3⟩)) (N 155 ⟨[3,1,1],4,4,[1,2,2],2⟩ (L 134
  ⟨[2,5,1],4,5,[1,1,1,4],3⟩) (E))) (N 183 ⟨[3,5,1],4,5,[1,2,1,4],3⟩ (N 169 ⟨[3,3,1],4,5,[1,2,1,2],3⟩ (L
  162 ⟨[3,2,1],4,5,[1,2,1,1],3⟩) (L 176 ⟨[3,4,1],4,5,[1,2,1,3],3⟩)) (N 205 ⟨[4,1,2],4,3,[1,3],5⟩ (L 204
  ⟨[4,1,1],4,4,[1,3,2],2⟩) (E))))) (N 421 ⟨[1,1,4,1],5,4,[2,2,2],3⟩ (N 274 ⟨[5,4,1],4,5,[1,4,1,3],3⟩ (N
  253 ⟨[5,1,1],4,4,[1,4,2],2⟩ (N 225 ⟨[4,4,1],4,5,[1,3,1,3],3⟩ (L 218 ⟨[4,3,1],4,5,[1,3,1,2],3⟩) (L 232
  ⟨[4,5,1],4,5,[1,3,1,4],3⟩)) (N 260 ⟨[5,2,1],4,5,[1,4,1,1],3⟩ (L 254 ⟨[5,1,2],4,3,[1,4],5⟩) (L 267
  ⟨[5,3,1],4,5,[1,4,1,2],3⟩))) (N 407 ⟨[1,1,2,1],5,3,[2,3],2⟩ (N 400 ⟨[1,1,1,1],5,4,[2,1,1],2⟩ (L 281
  ⟨[5,5,1],4,5,[1,4,1,4],3⟩) (L 401 ⟨[1,1,1,2],5,3,[2,1],4⟩)) (N 414 ⟨[1,1,3,1],5,4,[2,2,1],3⟩ (L 408
  ⟨[1,1,2,2],5,2,[2],6⟩) (E)))) (N 470 ⟨[1,2,4,1],5,3,[5,2],3⟩ (N 456 ⟨[1,2,2,1],5,2,[6],2⟩ (N 449
  ⟨[1,2,1,1],5,3,[4,1],2⟩ (L 428 ⟨[1,1,5,1],5,4,[2,2,3],3⟩) (L 450 ⟨[1,2,1,2],5,2,[4],4⟩)) (N 463
  ⟨[1,2,3,1],5,3,[5,1],3⟩ (L 457 ⟨[1,2,2,2],5,1,[],6⟩) (E))) (N 505 ⟨[1,3,2,1],5,5,[3,1,1,1],3⟩ (N 498
  ⟨[1,3,1,1],5,4,[3,1,2],2⟩ (L 477 ⟨[1,2,5,1],5,3,[5,3],3⟩) (L 499 ⟨[1,3,1,2],5,3,[3,1],5⟩)) (N 519
  ⟨[1,3,4,1],5,5,[3,1,1,3],3⟩ (L 512 ⟨[1,3,3,1],5,5,[3,1,1,2],3⟩) (E)))))) (N 1107
  ⟨[3,1,4,1],5,5,[1,2,3,2],3⟩ (N 750 ⟨[2,1,2,1],5,4,[1,1,4],2⟩ (N 597 ⟨[1,5,1,2],5,3,[3,3],5⟩ (N 561
  ⟨[1,4,3,1],5,5,[3,2,1,2],3⟩ (N 548 ⟨[1,4,1,2],5,3,[3,2],5⟩ (L 547 ⟨[1,4,1,1],5,4,[3,2,2],2⟩) (L 554
  ⟨[1,4,2,1],5,5,[3,2,1,1],3⟩)) (N 575 ⟨[1,4,5,1],5,5,[3,2,1,4],3⟩ (L 568 ⟨[1,4,4,1],5,5,[3,2,1,3],3⟩)
  (L 596 ⟨[1,5,1,1],5,4,[3,3,2],2⟩))) (N 624 ⟨[1,5,5,1],5,5,[3,3,1,4],3⟩ (N 610
  ⟨[1,5,3,1],5,5,[3,3,1,2],3⟩ (L 603 ⟨[1,5,2,1],5,5,[3,3,1,1],3⟩) (L 617 ⟨[1,5,4,1],5,5,[3,3,1,3],3⟩))
  (N 744 ⟨[2,1,1,2],5,4,[1,1,2],4⟩ (L 743 ⟨[2,1,1,1],5,5,[1,1,2,1],2⟩) (E)))) (N 891
  ⟨[2,4,1,2],5,5,[1,1,1,3],5⟩ (N 771 ⟨[2,1,5,1],5,5,[1,1,3,3],3⟩ (N 757 ⟨[2,1,3,1],5,5,[1,1,3,1],3⟩ (L
  751 ⟨[2,1,2,2],5,3,[1,1],6⟩) (L 764 ⟨[2,1,4,1],5,5,[1,1,3,2],3⟩)) (N 842 ⟨[2,3,1,2],5,5,[1,1,1,2],5⟩
  (L 793 ⟨[2,2,1,2],5,5,[1,1,1,1],5⟩) (E))) (N 1093 ⟨[3,1,2,1],5,4,[1,2,4],2⟩ (N 1086
  ⟨[3,1,1,1],5,5,[1,2,2,1],2⟩ (L 940 ⟨[2,5,1,2],5,5,[1,1,1,4],5⟩) (L 1087 ⟨[3,1,1,2],5,4,[1,2,2],4⟩)) (N
  1100 ⟨[3,1,3,1],5,5,[1,2,3,1],3⟩ (L 1094 ⟨[3,1,2,2],5,3,[1,2],6⟩) (E))))) (N 1528
  ⟨[4,3,1,2],5,5,[1,3,1,2],5⟩ (N 1430 ⟨[4,1,1,2],5,4,[1,3,2],4⟩ (N 1234 ⟨[3,4,1,2],5,5,[1,2,1,3],5⟩ (N
  1136 ⟨[3,2,1,2],5,5,[1,2,1,1],5⟩ (L 1114 ⟨[3,1,5,1],5,5,[1,2,3,3],3⟩) (L 1185
  ⟨[3,3,1,2],5,5,[1,2,1,2],5⟩)) (N 1429 ⟨[4,1,1,1],5,5,[1,3,2,1],2⟩ (L 1283 ⟨[3,5,1,2],5,5,[1,2,1,4],5⟩)
  (E))) (N 1450 ⟨[4,1,4,1],5,5,[1,3,3,2],3⟩ (N 1437 ⟨[4,1,2,2],5,3,[1,3],6⟩ (L 1436
  ⟨[4,1,2,1],5,4,[1,3,4],2⟩) (L 1443 ⟨[4,1,3,1],5,5,[1,3,3,1],3⟩)) (N 1479 ⟨[4,2,1,2],5,5,[1,3,1,1],5⟩
  (L 1457 ⟨[4,1,5,1],5,5,[1,3,3,3],3⟩) (E)))) (N 1786 ⟨[5,1,3,1],5,5,[1,4,3,1],3⟩ (N 1773
  ⟨[5,1,1,2],5,4,[1,4,2],4⟩ (N 1626 ⟨[4,5,1,2],5,5,[1,3,1,4],5⟩ (L 1577 ⟨[4,4,1,2],5,5,[1,3,1,3],5⟩) (L
  1772 ⟨[5,1,1,1],5,5,[1,4,2,1],2⟩)) (N 1780 ⟨[5,1,2,2],5,3,[1,4],6⟩ (L 1779 ⟨[5,1,2,1],5,4,[1,4,4],2⟩)
  (E))) (N 1871 ⟨[5,3,1,2],5,5,[1,4,1,2],5⟩ (N 1800 ⟨[5,1,5,1],5,5,[1,4,3,3],3⟩ (L 1793
  ⟨[5,1,4,1],5,5,[1,4,3,2],3⟩) (L 1822 ⟨[5,2,1,2],5,5,[1,4,1,1],5⟩)) (N 1969 ⟨[5,5,1,2],5,5,[1,4,1,4],5⟩
  (L 1920 ⟨[5,4,1,2],5,5,[1,4,1,3],5⟩) (E))))))

private theorem z2_4_cert_ok :
    checkZ2Mersenne 5 z2Tree4 = true ∧
    z2AllFrom 5 (z2CheckUpRegIn 4 5 z2UpReg4) 2 [] 1 1 0 1 = true ∧
    z2AllFrom 5 (z2CheckUpFlipIn 4 5 z2UpFlip4) 2 [] 1 1 0 1 = true ∧
    z2AllFrom 5 (checkZ2Bot 4 5 z2Tree4 z2UpReg4 z2UpFlip4) 3 [] 1 1 0 1 = true ∧
    z2Tree4.maxLe 14 = true := by
  decide

private theorem z2_5_up_ok :
    checkZ2Mersenne 6 z2Tree5 = true ∧
    z2AllFrom 6 (z2CheckUpRegIn 5 6 z2UpReg5) 3 [] 1 1 0 1 = true ∧
    z2AllFrom 6 (z2CheckUpFlipIn 5 6 z2UpFlip5) 3 [] 1 1 0 1 = true ∧
    z2Tree5.maxLe 18 = true := by
  decide

private theorem z2_5_bots_0 : checkZ2Bot 5 6 z2Tree5 z2UpReg5 z2UpFlip5 ⟨[], 1, 1, 0⟩ = true := by decide
private theorem z2_5_bots_1 : z2AllFrom 6 (checkZ2Bot 5 6 z2Tree5 z2UpReg5 z2UpFlip5) 3 [1] 2 3 1 2 = true := by decide
private theorem z2_5_bots_2 : z2AllFrom 6 (checkZ2Bot 5 6 z2Tree5 z2UpReg5 z2UpFlip5) 3 [2] 2 5 2 4 = true := by decide
private theorem z2_5_bots_3 : z2AllFrom 6 (checkZ2Bot 5 6 z2Tree5 z2UpReg5 z2UpFlip5) 3 [3] 2 9 3 8 = true := by decide
private theorem z2_5_bots_4 : z2AllFrom 6 (checkZ2Bot 5 6 z2Tree5 z2UpReg5 z2UpFlip5) 3 [4] 2 17 4 16 = true := by decide
private theorem z2_5_bots_5 : z2AllFrom 6 (checkZ2Bot 5 6 z2Tree5 z2UpReg5 z2UpFlip5) 3 [5] 2 33 5 32 = true := by decide

private theorem z2AllFrom_6_4_eq (f : Z2RawChunk → Bool) :
    z2AllFrom 6 f 4 [] 1 1 0 1 =
      (f ⟨[], 1, 1, 0⟩ &&
        (z2AllFrom 6 f 3 [1] 2 3 1 2 &&
        (z2AllFrom 6 f 3 [2] 2 5 2 4 &&
        (z2AllFrom 6 f 3 [3] 2 9 3 8 &&
        (z2AllFrom 6 f 3 [4] 2 17 4 16 &&
        (z2AllFrom 6 f 3 [5] 2 33 5 32 && true)))))) := rfl

private theorem z2_5_bots_ok :
    z2AllFrom 6 (checkZ2Bot 5 6 z2Tree5 z2UpReg5 z2UpFlip5) 4 [] 1 1 0 1 = true := by
  rw [z2AllFrom_6_4_eq, z2_5_bots_0, z2_5_bots_1, z2_5_bots_2, z2_5_bots_3, z2_5_bots_4, z2_5_bots_5]
  rfl

/-- **Binary Zero-Bit `z₂(x) ≤ 4` Global All-Orbit Escape (`≤ 15` Odd Steps, INFINITE `s₂ → ∞`,
ARBITRARY `v_j ≥ 1`, ZERO `2^{71}`)**:
NO odd `3x + 1` orbit (periodic OR divergent) stays in `{x > 1 : w13ZeroBits x ≤ 4}` for `15`
consecutive odd steps! -/
theorem binary_zero_bits_le_four_global_all_orbit_escape {x : ℕ} (hodd : x % 2 = 1) (hgt : 1 < x) :
    ∃ i ≤ 15, syracuseIter i x = 1 ∨ 5 ≤ w13ZeroBits (syracuseIter i x) := by
  refine z2_escape_of_step (C := 5) (Z_max := 4) (M := 14) (tree := z2Tree4) (by decide) z2_4_cert_ok.2.2.2.2 ?_ hodd hgt
  exact checkZ2Bot_sound (Or.inl rfl) (by decide) z2_4_cert_ok.1 z2_4_cert_ok.2.1 z2_4_cert_ok.2.2.1 z2_4_cert_ok.2.2.2.1

theorem binary_zero_bits_all_K_cycle_max_ge_five {K n₀ : ℕ}
    (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hK : 0 < K) (hcyc : syracuseIter K n₀ = n₀) :
    ∃ j < K, 5 ≤ w13ZeroBits (syracuseIter j n₀) :=
  all_K_cycle_of_escape (P := fun y => 5 ≤ w13ZeroBits y) (fun _ h1 h2 => binary_zero_bits_le_four_global_all_orbit_escape h1 h2) hodd hgt hK hcyc

/-- **Binary Zero-Bit `z₂(x) ≤ 5` Global All-Orbit Escape (`≤ 19` Odd Steps, INFINITE `s₂ → ∞`,
ARBITRARY `v_j ≥ 1`, ZERO `2^{71}`)**:
NO odd `3x + 1` orbit (periodic OR divergent, including near-Mersenne integers `2^a - 1 - 2^b - ...`
with arbitrarily large binary popcount `s₂ → ∞`!) stays in `{x > 1 : w13ZeroBits x ≤ 5}` for `19`
consecutive odd steps! -/
theorem binary_zero_bits_le_five_global_all_orbit_escape {x : ℕ} (hodd : x % 2 = 1) (hgt : 1 < x) :
    ∃ i ≤ 19, syracuseIter i x = 1 ∨ 6 ≤ w13ZeroBits (syracuseIter i x) := by
  refine z2_escape_of_step (C := 6) (Z_max := 5) (M := 18) (tree := z2Tree5) (by decide) z2_5_up_ok.2.2.2 ?_ hodd hgt
  exact checkZ2Bot_sound (Or.inr rfl) (by decide) z2_5_up_ok.1 z2_5_up_ok.2.1 z2_5_up_ok.2.2.1 z2_5_bots_ok

theorem binary_zero_bits_all_K_cycle_max_ge_six {K n₀ : ℕ}
    (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hK : 0 < K) (hcyc : syracuseIter K n₀ = n₀) :
    ∃ j < K, 6 ≤ w13ZeroBits (syracuseIter j n₀) :=
  all_K_cycle_of_escape (P := fun y => 6 ≤ w13ZeroBits y) (fun _ h1 h2 => binary_zero_bits_le_five_global_all_orbit_escape h1 h2) hodd hgt hK hcyc

end BinaryZeroBitDAG

/-! ## §3. Mandatory Double Brutal Falsification (`3x - 1` + `ℤ_{(2)}`) & Master Capstone -/

section DoubleFalsificationAndCapstone

/-- `3x - 1` Syracuse odd step `stripTwos (3 * n - 1)`. -/
def syracuseMinusStep (n : ℕ) : ℕ := stripTwos (3 * n - 1)

/-- **Mandatory Falsification 1 (`3x - 1` Sign-Specificity Across ALL SEVEN Wave 13 Theorems)**:
BOTH `3x - 1` integral cycles `{5, 7}` AND `{17, 25, 37, 55, 41, 61, 91}` simultaneously violate
ALL SEVEN `3x + 1` global bounds (`s₄ ≤ 4, s₈ ≤ 3, s₁₆ ≤ 2, s₃₂ ≤ 2, s₆₄ ≤ 2, z₂ ≤ 4, z₂ ≤ 5`)! -/
theorem falsification_three_x_minus_one_all_seven_dags_break :
    (syracuseMinusStep 5 = 7 ∧ syracuseMinusStep 7 = 5 ∧
      ([5, 7].all fun n =>
        baseDigitWeight 4 n ≤ 4 && baseDigitWeight 8 n ≤ 3 && baseDigitWeight 16 n ≤ 2 &&
        baseDigitWeight 32 n ≤ 2 && baseDigitWeight 64 n ≤ 2 && w13ZeroBits n ≤ 4) = true) ∧
    (syracuseMinusStep 17 = 25 ∧ syracuseMinusStep 25 = 37 ∧ syracuseMinusStep 37 = 55 ∧
      syracuseMinusStep 55 = 41 ∧ syracuseMinusStep 41 = 61 ∧ syracuseMinusStep 61 = 91 ∧
      syracuseMinusStep 91 = 17 ∧
      ([17, 25, 37, 55, 41, 61, 91].all fun n =>
        baseDigitWeight 4 n ≤ 4 && baseDigitWeight 8 n ≤ 3 && baseDigitWeight 16 n ≤ 2 &&
        baseDigitWeight 32 n ≤ 2 && baseDigitWeight 64 n ≤ 2 && w13ZeroBits n ≤ 4) = true) := by
  decide

/-- **Mandatory Falsification 2 (`ℤ_{(2)}` Rational `3x + 1` Integrality Separation)**:
Explicit primitive positive `ℤ_{(2)}` rational `3x + 1` cycles `[1, 1, 2, 2, 2]` (`D = 13`) and
`[1, 1, 2, 3]` (`D = 47`) exist despite arbitrary-`v` Base-`2^b` & Zero-Bit `3x + 1` strict-DAGs,
confirming that finiteness of Base-`2^b` & binary representations (`ℕ`-integrality) is strictly necessary! -/
theorem falsification_z2_integrality_separation_wave13 :
    (2 ^ 8 - 3 ^ 5 = 13 ∧ Nat.gcd 283 13 = 1 ∧ ¬ (13 ∣ 283) ∧
      3 * 283 + 13 = 2 ^ 1 * 431 ∧ 3 * 431 + 13 = 2 ^ 1 * 653 ∧
      3 * 653 + 13 = 2 ^ 2 * 493 ∧ 3 * 493 + 13 = 2 ^ 2 * 373 ∧
      3 * 373 + 13 = 2 ^ 2 * 283) ∧
    (2 ^ 7 - 3 ^ 4 = 47 ∧ Nat.gcd 73 47 = 1 ∧ ¬ (47 ∣ 73) ∧
      3 * 73 + 47 = 2 ^ 1 * 133 ∧ 3 * 133 + 47 = 2 ^ 1 * 223 ∧
      3 * 223 + 47 = 2 ^ 2 * 179 ∧ 3 * 179 + 47 = 2 ^ 3 * 73) := by
  decide

/-- **Phase 25 Pillar 2 Wave 13 Master Capstone**:
Unconditional ALL-`K` (`∀ K ≥ 1`, ARBITRARY `v_j ≥ 1`, ZERO `2^{71}`, ZERO Baker, ZERO Sieves, ZERO PNT)
SEVEN-fold global all-orbit escape & cycle rigidity across the Universal Base-`2^b` Digit-Weight Ladder
(`s₄ ≥ 5, s₈ ≥ 4, s₁₆ ≥ 3, s₃₂ ≥ 3, s₆₄ ≥ 3`, allowing `s₂` up to `12`!) AND Binary Zero-Bit Strict-DAGs
(`z₂ ≥ 5` in `≤ 15` steps, `z₂ ≥ 6` in `≤ 19` steps, killing near-Mersenne integers with `s₂ → ∞`!). -/
theorem universal_base2powb_and_binary_zero_bit_strict_dag_escape_master :
    (∀ x, x % 2 = 1 → 1 < x → ∃ i ≤ 22, syracuseIter i x = 1 ∨ 5 ≤ baseDigitWeight 4 (syracuseIter i x)) ∧
    (∀ x, x % 2 = 1 → 1 < x → ∃ i ≤ 23, syracuseIter i x = 1 ∨ 4 ≤ baseDigitWeight 8 (syracuseIter i x)) ∧
    (∀ x, x % 2 = 1 → 1 < x → ∃ i ≤ 19, syracuseIter i x = 1 ∨ 3 ≤ baseDigitWeight 16 (syracuseIter i x)) ∧
    (∀ x, x % 2 = 1 → 1 < x → ∃ i ≤ 33, syracuseIter i x = 1 ∨ 3 ≤ baseDigitWeight 32 (syracuseIter i x)) ∧
    (∀ x, x % 2 = 1 → 1 < x → ∃ i ≤ 61, syracuseIter i x = 1 ∨ 3 ≤ baseDigitWeight 64 (syracuseIter i x)) ∧
    (∀ x, x % 2 = 1 → 1 < x → ∃ i ≤ 15, syracuseIter i x = 1 ∨ 5 ≤ w13ZeroBits (syracuseIter i x)) ∧
    (∀ x, x % 2 = 1 → 1 < x → ∃ i ≤ 19, syracuseIter i x = 1 ∨ 6 ≤ w13ZeroBits (syracuseIter i x)) ∧
    (∀ K n₀, n₀ % 2 = 1 → 1 < n₀ → 0 < K → syracuseIter K n₀ = n₀ →
      (∃ j < K, 5 ≤ baseDigitWeight 4 (syracuseIter j n₀)) ∧
      (∃ j < K, 4 ≤ baseDigitWeight 8 (syracuseIter j n₀)) ∧
      (∃ j < K, 3 ≤ baseDigitWeight 16 (syracuseIter j n₀)) ∧
      (∃ j < K, 3 ≤ baseDigitWeight 32 (syracuseIter j n₀)) ∧
      (∃ j < K, 3 ≤ baseDigitWeight 64 (syracuseIter j n₀)) ∧
      (∃ j < K, 5 ≤ w13ZeroBits (syracuseIter j n₀)) ∧
      (∃ j < K, 6 ≤ w13ZeroBits (syracuseIter j n₀))) :=
  ⟨fun _ h1 h2 => base4_weight_le_four_global_all_orbit_escape h1 h2,
   fun _ h1 h2 => base8_weight_le_three_global_all_orbit_escape h1 h2,
   fun _ h1 h2 => base16_weight_le_two_global_all_orbit_escape h1 h2,
   fun _ h1 h2 => base32_weight_le_two_global_all_orbit_escape h1 h2,
   fun _ h1 h2 => base64_weight_le_two_global_all_orbit_escape h1 h2,
   fun _ h1 h2 => binary_zero_bits_le_four_global_all_orbit_escape h1 h2,
   fun _ h1 h2 => binary_zero_bits_le_five_global_all_orbit_escape h1 h2,
   fun _ _ h1 h2 hK hcyc =>
     ⟨base4_all_K_cycle_max_weight_ge_five h1 h2 hK hcyc,
      base8_all_K_cycle_max_weight_ge_four h1 h2 hK hcyc,
      base16_all_K_cycle_max_weight_ge_three h1 h2 hK hcyc,
      base32_all_K_cycle_max_weight_ge_three h1 h2 hK hcyc,
      base64_all_K_cycle_max_weight_ge_three h1 h2 hK hcyc,
      binary_zero_bits_all_K_cycle_max_ge_five h1 h2 hK hcyc,
      binary_zero_bits_all_K_cycle_max_ge_six h1 h2 hK hcyc⟩⟩

end DoubleFalsificationAndCapstone


end UniversalBaseTwoPowBAndZeroBitStrictDAG

end
