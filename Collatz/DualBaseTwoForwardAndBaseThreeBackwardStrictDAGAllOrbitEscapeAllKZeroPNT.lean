module

public import Collatz.Basic
public import Collatz.Core
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Phase 25 Pillar 2 Wave 12: Dual Base-`2` Forward & Base-`3` Backward Chunk-Factored Carry-Isolation Strict-DAG Global All-Orbit Escape Theorems (ALL `K ≥ 1`, ZERO `2^{71}`, ZERO Baker, ZERO Sieves, ZERO PNT)

Pure-theory global ALL-`K` (`∀ K ≥ 1`) cycle & all-orbit escape obstructions for `3x + 1` depending
ONLY on committed `Collatz.Basic` and `Collatz.Core` (ZERO valley sieves, ZERO `2^{71}` cutoff,
ZERO Baker/Rhin/PNT, ZERO option overrides), via a unified **Chunk-Factored Carry-Isolation
Strict-DAG Rank-Certificate Engine** operating in BOTH base `2` forward (`x ↦ (3x + 1)/2^v`) AND
base `3` backward (`y ↦ (2^v y - 1)/3`):

1. **§1. General Carry-Isolation Chunk Soundness & Pure Algebraic `2 r - 1` Chunk-Count Escape Laws**:
   - **Base-`2` Forward**: `B2Realizes`, `b2_exists_realization`, `b2_realizes_concat`,
     `b2_mul3_carry_isolation`, `b2_syr_carry_isolation`, AND the pure algebraic chunk-count floor
     **`2 * cs.length - 1 ≤ w12Popcount (syracuseStep x)`** (`∀ odd x`, `∀ C ≥ 3` — since every
     upper chunk satisfies `3 ∣ (3 * A)` ⇒ `2 ≤ w12Popcount (3 * A)`!).
   - **Base-`3` Backward**: `B3Realizes`, `b3_exists_realization`, `b3_realizes_concat`,
     `b3_mul2pow_carry_isolation`, `b3_backstep_carry_isolation`, AND the pure algebraic dual
     chunk-count floor **`2 * cs.length - 1 ≤ w12TritSum x`** (`∀ y` odd coprime to `3`,
     `2^v y = 3 x + 1`, `2^v < 3^L`, `C ≥ L + 1` — since `2^v * A` is even `≥ 2` ⇒ `2 ≤ s₃(2^v A)`!).

2. **§2. Base-`2` Forward `s₂(x) ≤ 6` Strict-DAG Rank Certificate (`C = 6`, `1,189` BST nodes, `max 29` steps!)**:
   - `base2_popcount_le_six_global_all_orbit_escape`: for EVERY odd `x > 1` (periodic OR divergent!),
     `∃ i ≤ 30, syracuseIter i x = 1 ∨ 7 ≤ w12Popcount (syracuseIter i x)` (`≤ 30` consecutive odd
     steps, ARBITRARY `v_j ≥ 1`, ZERO `2^{71}`!).
   - `base2_all_K_cycle_max_popcount_ge_seven`: EVERY nontrivial `3x + 1` cycle (`∀ K ≥ 1`,
     ARBITRARY `v_j ≥ 1`) satisfies **`∃ j < K, 7 ≤ w12Popcount (syracuseIter j n₀)`** (ZERO `2^{71}`!).

3. **§3. Base-`3` Backward Ternary-Gap Strict-DAG Rank Certificates (`s₃ ≤ 5, v ≤ 6` & `s₃ ≤ 7, v ≤ 4`)**:
   - `base3_trit_sum_le_five_v6_global_backward_escape` & `base3_all_K_v6_cycle_max_trit_sum_ge_seven`:
     (`C = 5, L = 4`, `151` BST nodes, `max 9` steps!) NO `10`-step `v ≤ 6` odd orbit stays in
     `{w12TritSum ≤ 5}`, AND EVERY nontrivial `{1..6}`-cycle (`∀ K ≥ 1`, automatically implied by
     `3 * x_max + 1 < 128 * x_min`) satisfies **`∃ j < K, 7 ≤ w12TritSum (syracuseIter j n₀)`**!
   - `base3_trit_sum_le_seven_v4_global_backward_escape` & `base3_all_K_v4_cycle_max_trit_sum_ge_nine`:
     (`C = 5, L = 3`, `1,549` BST nodes, `max 15` steps!) NO `16`-step `v ≤ 4` odd orbit stays in
     `{w12TritSum ≤ 7}`, AND EVERY nontrivial `{1..4}`-cycle (`∀ K ≥ 1`, automatically implied by
     `3 * x_max + 1 < 32 * x_min`) satisfies **`∃ j < K, 9 ≤ w12TritSum (syracuseIter j n₀)`**!

4. **§4. Mandatory Double Brutal Falsification (`3x - 1` `{5, 7}` & `{17..91}` + `ℤ_{(2)}` separation) & Master Capstone**:
   - BOTH `3x - 1` integral cycles `{5, 7}` (`max v = 2, max s₂ = 3, max s₃ = 3`) AND
     `{17, 25, 37, 55, 41, 61, 91}` (`max v = 4, max s₂ = 5, max s₃ = 5`) violate ALL THREE
     `3x + 1` Strict-DAG bounds simultaneously, while explicit primitive positive `ℤ_{(2)}` cycles
     `[1, 1, 2, 2, 2]` (`D = 13`) and `[1, 1, 2, 3]` (`D = 47`) separate `ℕ`-integrality!
-/

@[expose] public section

namespace DualBaseTwoAndBaseThreeStrictDAG

/-! ## §0. Compact Balanced Rank-Certificate Tree & Base-`2` / Base-`3` Digit Primitives -/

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

/-- Binary collection tree keeping kernel `decide` recursion depth `≤ 30` (well below default depth limits). -/
inductive BTree (α : Type)
  | nil : BTree α
  | one : α → BTree α
  | cat : BTree α → BTree α → BTree α

def BTree.all {α : Type} (p : α → Bool) : BTree α → Bool
  | .nil => true
  | .one a => p a
  | .cat l r => l.all p && r.all p

def BTree.map {α β : Type} (f : α → β) : BTree α → BTree β
  | .nil => .nil
  | .one a => .one (f a)
  | .cat l r => .cat (l.map f) (r.map f)

def BTree.filterMap {α β : Type} (f : α → Option β) : BTree α → BTree β
  | .nil => .nil
  | .one a => match f a with | none => .nil | some b => .one b
  | .cat l r =>
    match l.filterMap f, r.filterMap f with
    | .nil, r' => r'
    | l', .nil => l'
    | l', r' => .cat l' r'

def BTree.Mem {α : Type} (a : α) : BTree α → Prop
  | .nil => False
  | .one x => a = x
  | .cat l r => l.Mem a ∨ r.Mem a

theorem BTree.all_sound {α : Type} {p : α → Bool} {t : BTree α} (h : t.all p = true)
    {a : α} (hm : t.Mem a) : p a = true := by
  induction t with
  | nil => exact False.elim hm
  | one x => subst hm; exact h
  | cat l r ihl ihr =>
    simp only [BTree.all, Bool.and_eq_true] at h
    rcases hm with hl | hr
    · exact ihl h.1 hl
    · exact ihr h.2 hr

theorem BTree.mem_map {α β : Type} {f : α → β} {t : BTree α} {a : α} (hm : t.Mem a) :
    (t.map f).Mem (f a) := by
  induction t with
  | nil => exact False.elim hm
  | one x => subst hm; rfl
  | cat l r ihl ihr =>
    rcases hm with hl | hr
    · exact Or.inl (ihl hl)
    · exact Or.inr (ihr hr)

theorem BTree.mem_filterMap {α β : Type} {f : α → Option β} {t : BTree α} {a : α} {b : β}
    (hm : t.Mem a) (hf : f a = some b) : (t.filterMap f).Mem b := by
  induction t with
  | nil => exact False.elim hm
  | one x => subst hm; simp [BTree.filterMap, hf]; rfl
  | cat l r ihl ihr =>
    simp only [BTree.filterMap]
    rcases hm with hl | hr
    · have hl' := ihl hl
      cases hfl : l.filterMap f <;> cases hfr : r.filterMap f <;> simp only [hfl] at hl' ⊢
      · exact False.elim hl'
      · exact False.elim hl'
      · exact False.elim hl'
      · exact hl'
      · exact Or.inl hl'
      · exact Or.inl hl'
      · exact hl'
      · exact Or.inl hl'
      · exact Or.inl hl'
    · have hr' := ihr hr
      cases hfl : l.filterMap f <;> cases hfr : r.filterMap f <;> simp only [hfr] at hr' ⊢
      · exact False.elim hr'
      · exact hr'
      · exact hr'
      · exact False.elim hr'
      · exact Or.inr hr'
      · exact Or.inr hr'
      · exact False.elim hr'
      · exact Or.inr hr'
      · exact Or.inr hr'

-- === Base-2 Primitives: Popcount & TopBit ===

def w12PopcountAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n = 0 then 0 else n % 2 + w12PopcountAux fuel (n / 2)

/-- Binary popcount `s₂(n)` (number of `1`-bits in base `2`), early-exit for instant `decide`. -/
def w12Popcount (n : ℕ) : ℕ := w12PopcountAux n n

def w12TopBitAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n ≤ 1 then 0 else 1 + w12TopBitAux fuel (n / 2)

/-- Highest `1`-bit position `⌊log₂ n⌋` (`0 ↦ 0, 1 ↦ 0, 2 ↦ 1, 3 ↦ 1, 4 ↦ 2, ...`). -/
def w12TopBit (n : ℕ) : ℕ := w12TopBitAux n n

private theorem w12PopcountAux_zero (f : ℕ) : w12PopcountAux f 0 = 0 := by
  cases f <;> simp [w12PopcountAux]

private theorem w12PopcountAux_eq {f₁ f₂ n : ℕ} (h₁ : n ≤ f₁) (h₂ : n ≤ f₂) :
    w12PopcountAux f₁ n = w12PopcountAux f₂ n := by
  induction f₁ generalizing f₂ n with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0; exact (w12PopcountAux_zero f₂).symm
  | succ f₁ ih =>
    cases f₂ with
    | zero =>
      have hn0 : n = 0 := by omega
      subst hn0; exact w12PopcountAux_zero (f₁ + 1)
    | succ f₂ =>
      simp only [w12PopcountAux]; split_ifs with h0
      · rfl
      · congr 1; exact ih (by omega) (by omega)

theorem w12Popcount_zero : w12Popcount 0 = 0 := rfl
theorem w12Popcount_one : w12Popcount 1 = 1 := rfl

theorem w12Popcount_rec (n : ℕ) : w12Popcount n = n % 2 + w12Popcount (n / 2) := by
  cases n with
  | zero => rfl
  | succ m =>
    unfold w12Popcount; rw [w12PopcountAux]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    congr 1; exact w12PopcountAux_eq (by omega) le_rfl

theorem w12Popcount_two_mul (n : ℕ) : w12Popcount (2 * n) = w12Popcount n := by
  rw [w12Popcount_rec, Nat.mul_mod_right, Nat.mul_div_right n (by decide), Nat.zero_add]

theorem w12Popcount_mul_two_pow (k n : ℕ) : w12Popcount (2 ^ k * n) = w12Popcount n := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, w12Popcount_two_mul, ih]

theorem w12Popcount_add_mul_two_pow (k a b : ℕ) (ha : a < 2 ^ k) :
    w12Popcount (a + 2 ^ k * b) = w12Popcount a + w12Popcount b := by
  induction k generalizing a with
  | zero =>
    have ha0 : a = 0 := by simpa using ha
    subst ha0; simp [w12Popcount_zero]
  | succ k ih =>
    rw [w12Popcount_rec (a + 2 ^ (k + 1) * b), w12Popcount_rec a]
    have hmod : (a + 2 ^ (k + 1) * b) % 2 = a % 2 := by rw [pow_succ', mul_assoc]; omega
    have hdiv : (a + 2 ^ (k + 1) * b) / 2 = a / 2 + 2 ^ k * b := by rw [pow_succ', mul_assoc]; omega
    have ha' : a / 2 < 2 ^ k := by rw [pow_succ'] at ha; omega
    rw [hmod, hdiv, ih (a / 2) ha']; omega

theorem w12Popcount_pos {n : ℕ} (hn : 0 < n) : 1 ≤ w12Popcount n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [w12Popcount_rec]
    by_cases h1 : n % 2 = 1
    · omega
    · have := ih (n / 2) (by omega) (by omega); omega

theorem w12Popcount_eq_one_iff_pow2 {n : ℕ} (hn : 0 < n) :
    w12Popcount n = 1 ↔ ∃ k, n = 2 ^ k := by
  constructor
  · induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hp
      rw [w12Popcount_rec] at hp
      by_cases hodd : n % 2 = 1
      · have hdiv0 : n / 2 = 0 := by
          by_contra hne
          have := w12Popcount_pos (show 0 < n / 2 by omega); omega
        exact ⟨0, by omega⟩
      · have hdiv_pos : 0 < n / 2 := by omega
        obtain ⟨k, hk⟩ := ih (n / 2) (by omega) hdiv_pos (by omega)
        exact ⟨k + 1, by rw [pow_succ', ← hk]; omega⟩
  · rintro ⟨k, rfl⟩
    have := w12Popcount_mul_two_pow k 1
    simpa [w12Popcount_one] using this

/-- **Pure Algebraic Base-`2` Upper-Chunk Floor**: for EVERY `A ≥ 1`, `3 * A` is divisible by `3`,
so `3 * A ≠ 2 ^ k`, hence **`2 ≤ w12Popcount (3 * A)`**! -/
theorem w12Popcount_three_mul_ge_two {A : ℕ} (hA : 0 < A) : 2 ≤ w12Popcount (3 * A) := by
  have hpos : 1 ≤ w12Popcount (3 * A) := w12Popcount_pos (by omega)
  by_contra hlt
  have h1 : w12Popcount (3 * A) = 1 := by omega
  obtain ⟨k, hk⟩ := (w12Popcount_eq_one_iff_pow2 (by omega)).mp h1
  have h2m3 : ∀ t, 2 ^ t % 3 ≠ 0 := by
    intro t; induction t with
    | zero => decide
    | succ t ih => rw [pow_succ, Nat.mul_mod]; omega
  have hmod := congrArg (· % 3) hk
  have h30 : (3 * A) % 3 = 0 := by omega
  exact h2m3 k (by omega)

private theorem w12TopBitAux_le_one (f n : ℕ) (hn : n ≤ 1) : w12TopBitAux f n = 0 := by
  cases f <;> simp [w12TopBitAux, hn]

private theorem w12TopBitAux_eq {f₁ f₂ n : ℕ} (h₁ : n ≤ f₁) (h₂ : n ≤ f₂) :
    w12TopBitAux f₁ n = w12TopBitAux f₂ n := by
  induction f₁ generalizing f₂ n with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0; exact (w12TopBitAux_le_one f₂ 0 (by decide)).symm
  | succ f₁ ih =>
    cases f₂ with
    | zero =>
      have hn0 : n = 0 := by omega
      subst hn0; exact w12TopBitAux_le_one (f₁ + 1) 0 (by decide)
    | succ f₂ =>
      simp only [w12TopBitAux]; split_ifs with h1
      · rfl
      · congr 1; exact ih (by omega) (by omega)

theorem w12TopBit_le_one {n : ℕ} (hn : n ≤ 1) : w12TopBit n = 0 :=
  w12TopBitAux_le_one n n hn

theorem w12TopBit_rec {n : ℕ} (hn : 2 ≤ n) : w12TopBit n = 1 + w12TopBit (n / 2) := by
  cases n with
  | zero => omega
  | succ m =>
    unfold w12TopBit; rw [w12TopBitAux]
    have hnot : ¬ (m + 1 ≤ 1) := by omega
    simp only [hnot, ↓reduceIte]
    congr 1; exact w12TopBitAux_eq (by omega) le_rfl

theorem w12TopBit_bounds {n : ℕ} (hn : 0 < n) :
    2 ^ w12TopBit n ≤ n ∧ n < 2 ^ (w12TopBit n + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h1 : n ≤ 1
    · rw [w12TopBit_le_one h1]; omega
    · rw [w12TopBit_rec (by omega)]
      obtain ⟨hlo, hhi⟩ := ih (n / 2) (by omega) (by omega)
      rw [show 1 + w12TopBit (n / 2) = w12TopBit (n / 2) + 1 by omega, pow_succ', pow_succ']
      omega

theorem w12TopBit_eq_of_bounds {n t : ℕ} (hlo : 2 ^ t ≤ n) (hhi : n < 2 ^ (t + 1)) :
    w12TopBit n = t := by
  have hn : 0 < n := lt_of_lt_of_le (Nat.two_pow_pos t) hlo
  obtain ⟨h1, h2⟩ := w12TopBit_bounds hn
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : 2 ^ (w12TopBit n + 1) ≤ 2 ^ t := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    omega
  · have : 2 ^ (t + 1) ≤ 2 ^ w12TopBit n := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    omega

theorem w12TopBit_mul_two_pow {k n : ℕ} (hn : 0 < n) :
    w12TopBit (2 ^ k * n) = k + w12TopBit n := by
  obtain ⟨hlo, hhi⟩ := w12TopBit_bounds hn
  apply w12TopBit_eq_of_bounds
  · rw [pow_add]; exact Nat.mul_le_mul_left (2 ^ k) hlo
  · rw [show k + w12TopBit n + 1 = k + (w12TopBit n + 1) by omega, pow_add]
    exact Nat.mul_lt_mul_of_pos_left hhi (Nat.two_pow_pos k)

theorem w12TopBit_add_mul_two_pow {k a b : ℕ} (ha : a < 2 ^ k) (hb : 0 < b) :
    w12TopBit (a + 2 ^ k * b) = k + w12TopBit b := by
  obtain ⟨hlo, hhi⟩ := w12TopBit_bounds hb
  apply w12TopBit_eq_of_bounds
  · rw [pow_add]; have := Nat.mul_le_mul_left (2 ^ k) hlo; omega
  · rw [show k + w12TopBit b + 1 = k + (w12TopBit b + 1) by omega, pow_add]
    have h1 : b + 1 ≤ 2 ^ (w12TopBit b + 1) := by omega
    have h2 := Nat.mul_le_mul_left (2 ^ k) h1
    rw [mul_add, mul_one] at h2; omega

-- === Base-3 Primitives: TritSum, TopTrit, ThreeVal, StripThrees ===

def w12TritSumAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n = 0 then 0 else n % 3 + w12TritSumAux fuel (n / 3)

/-- Base-`3` digit sum `s₃(n)` (sum of ternary digits in `{0, 1, 2}`), early-exit for instant `decide`. -/
def w12TritSum (n : ℕ) : ℕ := w12TritSumAux n n

def w12TopTritAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n < 3 then 0 else 1 + w12TopTritAux fuel (n / 3)

/-- Highest nonzero trit position `⌊log₃ n⌋` (`0, 1, 2 ↦ 0, 3..8 ↦ 1, ...`). -/
def w12TopTrit (n : ℕ) : ℕ := w12TopTritAux n n

def threeValAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n = 0 ∨ n % 3 ≠ 0 then 0 else 1 + threeValAux fuel (n / 3)

/-- `3`-adic valuation `v₃(n)` (`0` if `n = 0` or `3 ∤ n`). -/
def threeVal (n : ℕ) : ℕ := threeValAux n n

def stripThreesAux : ℕ → ℕ → ℕ
  | 0, n => n
  | fuel + 1, n => if n = 0 ∨ n % 3 ≠ 0 then n else stripThreesAux fuel (n / 3)

/-- `3`-free part of `n` (`n = 3 ^ threeVal n * stripThrees n`). -/
def stripThrees (n : ℕ) : ℕ := stripThreesAux n n

private theorem w12TritSumAux_zero (f : ℕ) : w12TritSumAux f 0 = 0 := by
  cases f <;> simp [w12TritSumAux]

private theorem w12TritSumAux_eq {f₁ f₂ n : ℕ} (h₁ : n ≤ f₁) (h₂ : n ≤ f₂) :
    w12TritSumAux f₁ n = w12TritSumAux f₂ n := by
  induction f₁ generalizing f₂ n with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0; exact (w12TritSumAux_zero f₂).symm
  | succ f₁ ih =>
    cases f₂ with
    | zero =>
      have hn0 : n = 0 := by omega
      subst hn0; exact w12TritSumAux_zero (f₁ + 1)
    | succ f₂ =>
      simp only [w12TritSumAux]; split_ifs with h0
      · rfl
      · congr 1; exact ih (by omega) (by omega)

theorem w12TritSum_zero : w12TritSum 0 = 0 := rfl

theorem w12TritSum_rec (n : ℕ) : w12TritSum n = n % 3 + w12TritSum (n / 3) := by
  cases n with
  | zero => rfl
  | succ m =>
    unfold w12TritSum; rw [w12TritSumAux]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    congr 1; exact w12TritSumAux_eq (by omega) le_rfl

theorem w12TritSum_three_mul (n : ℕ) : w12TritSum (3 * n) = w12TritSum n := by
  rw [w12TritSum_rec, Nat.mul_mod_right, Nat.mul_div_right n (by decide), Nat.zero_add]

theorem w12TritSum_add_mul_three_pow (k a b : ℕ) (ha : a < 3 ^ k) :
    w12TritSum (a + 3 ^ k * b) = w12TritSum a + w12TritSum b := by
  induction k generalizing a with
  | zero =>
    have ha0 : a = 0 := by simpa using ha
    subst ha0; simp [w12TritSum_zero]
  | succ k ih =>
    rw [w12TritSum_rec (a + 3 ^ (k + 1) * b), w12TritSum_rec a]
    have hmod : (a + 3 ^ (k + 1) * b) % 3 = a % 3 := by rw [pow_succ', mul_assoc]; omega
    have hdiv : (a + 3 ^ (k + 1) * b) / 3 = a / 3 + 3 ^ k * b := by rw [pow_succ', mul_assoc]; omega
    have ha' : a / 3 < 3 ^ k := by rw [pow_succ'] at ha; omega
    rw [hmod, hdiv, ih (a / 3) ha']; omega

theorem w12TritSum_mod_two (n : ℕ) : w12TritSum n % 2 = n % 2 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0; rfl
    · rw [w12TritSum_rec]
      have hih := ih (n / 3) (by omega)
      omega

theorem w12TritSum_pos {n : ℕ} (hn : 0 < n) : 1 ≤ w12TritSum n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [w12TritSum_rec]
    by_cases hm : n % 3 = 0
    · have := ih (n / 3) (by omega) (by omega); omega
    · omega

/-- **Pure Algebraic Base-`3` Upper-Chunk Floor**: for EVERY `A ≥ 1` and `v ≥ 1`, `2^v * A` is even
and `> 0`, so `w12TritSum (2^v * A)` is positive and even (`3 ≡ 1 mod 2`), hence **`2 ≤ w12TritSum (2^v * A)`**! -/
theorem w12TritSum_two_pow_mul_ge_two {v A : ℕ} (hv : 1 ≤ v) (hA : 0 < A) :
    2 ≤ w12TritSum (2 ^ v * A) := by
  have hpos : 1 ≤ w12TritSum (2 ^ v * A) := w12TritSum_pos (Nat.mul_pos (Nat.two_pow_pos v) hA)
  have hev : (2 ^ v * A) % 2 = 0 := by
    obtain ⟨v', rfl⟩ := Nat.exists_eq_add_of_le hv
    rw [Nat.add_comm, pow_succ', mul_assoc]; omega
  have hm := w12TritSum_mod_two (2 ^ v * A)
  omega

private theorem w12TopTritAux_lt_three (f n : ℕ) (hn : n < 3) : w12TopTritAux f n = 0 := by
  cases f <;> simp [w12TopTritAux, hn]

private theorem w12TopTritAux_eq {f₁ f₂ n : ℕ} (h₁ : n ≤ f₁) (h₂ : n ≤ f₂) :
    w12TopTritAux f₁ n = w12TopTritAux f₂ n := by
  induction f₁ generalizing f₂ n with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0; exact (w12TopTritAux_lt_three f₂ 0 (by decide)).symm
  | succ f₁ ih =>
    cases f₂ with
    | zero =>
      have hn0 : n = 0 := by omega
      subst hn0; exact w12TopTritAux_lt_three (f₁ + 1) 0 (by decide)
    | succ f₂ =>
      simp only [w12TopTritAux]; split_ifs with h3
      · rfl
      · congr 1; exact ih (by omega) (by omega)

theorem w12TopTrit_lt_three {n : ℕ} (hn : n < 3) : w12TopTrit n = 0 :=
  w12TopTritAux_lt_three n n hn

theorem w12TopTrit_rec {n : ℕ} (hn : 3 ≤ n) : w12TopTrit n = 1 + w12TopTrit (n / 3) := by
  cases n with
  | zero => omega
  | succ m =>
    unfold w12TopTrit; rw [w12TopTritAux]
    have hnot : ¬ (m + 1 < 3) := by omega
    simp only [hnot, ↓reduceIte]
    congr 1; exact w12TopTritAux_eq (by omega) le_rfl

theorem w12TopTrit_bounds {n : ℕ} (hn : 0 < n) :
    3 ^ w12TopTrit n ≤ n ∧ n < 3 ^ (w12TopTrit n + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h3 : n < 3
    · rw [w12TopTrit_lt_three h3]; omega
    · rw [w12TopTrit_rec (by omega)]
      obtain ⟨hlo, hhi⟩ := ih (n / 3) (by omega) (by omega)
      rw [show 1 + w12TopTrit (n / 3) = w12TopTrit (n / 3) + 1 by omega, pow_succ', pow_succ']
      omega

theorem w12TopTrit_eq_of_bounds {n t : ℕ} (hlo : 3 ^ t ≤ n) (hhi : n < 3 ^ (t + 1)) :
    w12TopTrit n = t := by
  have hn : 0 < n := lt_of_lt_of_le (Nat.pow_pos (by decide)) hlo
  obtain ⟨h1, h2⟩ := w12TopTrit_bounds hn
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : 3 ^ (w12TopTrit n + 1) ≤ 3 ^ t := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)
    omega
  · have : 3 ^ (t + 1) ≤ 3 ^ w12TopTrit n := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)
    omega

theorem w12TopTrit_add_mul_three_pow {k a b : ℕ} (ha : a < 3 ^ k) (hb : 0 < b) :
    w12TopTrit (a + 3 ^ k * b) = k + w12TopTrit b := by
  obtain ⟨hlo, hhi⟩ := w12TopTrit_bounds hb
  apply w12TopTrit_eq_of_bounds
  · rw [pow_add]; have := Nat.mul_le_mul_left (3 ^ k) hlo; omega
  · rw [show k + w12TopTrit b + 1 = k + (w12TopTrit b + 1) by omega, pow_add]
    have h1 : b + 1 ≤ 3 ^ (w12TopTrit b + 1) := by omega
    have h2 := Nat.mul_le_mul_left (3 ^ k) h1
    rw [mul_add, mul_one] at h2; omega

private theorem threeValAux_eq {f₁ f₂ n : ℕ} (h₁ : n ≤ f₁) (h₂ : n ≤ f₂) :
    threeValAux f₁ n = threeValAux f₂ n := by
  induction f₁ generalizing f₂ n with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0; cases f₂ <;> simp [threeValAux]
  | succ f₁ ih =>
    cases f₂ with
    | zero =>
      have hn0 : n = 0 := by omega
      subst hn0; simp [threeValAux]
    | succ f₂ =>
      simp only [threeValAux]; split_ifs with h
      · rfl
      · congr 1; exact ih (by omega) (by omega)

private theorem stripThreesAux_eq {f₁ f₂ n : ℕ} (h₁ : n ≤ f₁) (h₂ : n ≤ f₂) :
    stripThreesAux f₁ n = stripThreesAux f₂ n := by
  induction f₁ generalizing f₂ n with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0; cases f₂ <;> simp [stripThreesAux]
  | succ f₁ ih =>
    cases f₂ with
    | zero =>
      have hn0 : n = 0 := by omega
      subst hn0; simp [stripThreesAux]
    | succ f₂ =>
      simp only [stripThreesAux]; split_ifs with h
      · rfl
      · exact ih (by omega) (by omega)

theorem threeVal_mul_stripThrees (n : ℕ) : 3 ^ threeVal n * stripThrees n = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n = 0 ∨ n % 3 ≠ 0
    · rcases h with rfl | hne
      · rfl
      · have hv0 : threeVal n = 0 := by
          cases n with
          | zero => rfl
          | succ m => unfold threeVal; simp [threeValAux, hne]
        have hs : stripThrees n = n := by
          cases n with
          | zero => rfl
          | succ m => unfold stripThrees; simp [stripThreesAux, hne]
        rw [hv0, pow_zero, one_mul, hs]
    · push Not at h
      obtain ⟨hne0, hdiv3⟩ := h
      have hv : threeVal n = 1 + threeVal (n / 3) := by
        cases n with
        | zero => contradiction
        | succ m =>
          unfold threeVal; rw [threeValAux]
          have hcond : ¬ (m + 1 = 0 ∨ (m + 1) % 3 ≠ 0) := by omega
          simp only [hcond, ↓reduceIte]
          congr 1; exact threeValAux_eq (by omega) le_rfl
      have hs : stripThrees n = stripThrees (n / 3) := by
        cases n with
        | zero => contradiction
        | succ m =>
          unfold stripThrees; rw [stripThreesAux]
          have hcond : ¬ (m + 1 = 0 ∨ (m + 1) % 3 ≠ 0) := by omega
          simp only [hcond, ↓reduceIte]
          exact stripThreesAux_eq (by omega) le_rfl
      rw [hv, hs, pow_add, pow_one, mul_assoc, ih (n / 3) (by omega)]
      omega

theorem threeVal_pos_of_dvd {n : ℕ} (hn : 0 < n) (hd : n % 3 = 0) : 1 ≤ threeVal n := by
  cases n with
  | zero => omega
  | succ m =>
    unfold threeVal; rw [threeValAux]
    have hcond : ¬ (m + 1 = 0 ∨ (m + 1) % 3 ≠ 0) := by omega
    simp only [hcond, ↓reduceIte]; omega

theorem stripThrees_mod_three_ne_zero {n : ℕ} (hn : 0 < n) : stripThrees n % 3 ≠ 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hdiv3 : n % 3 = 0
    · have hs : stripThrees n = stripThrees (n / 3) := by
        cases n with
        | zero => omega
        | succ m =>
          unfold stripThrees; rw [stripThreesAux]
          have hcond : ¬ (m + 1 = 0 ∨ (m + 1) % 3 ≠ 0) := by omega
          simp only [hcond, ↓reduceIte]
          exact stripThreesAux_eq (by omega) le_rfl
      rw [hs]; exact ih (n / 3) (by omega) (by omega)
    · have hs : stripThrees n = n := by
        cases n with
        | zero => omega
        | succ m => unfold stripThrees; simp [stripThreesAux, hdiv3]
      rw [hs]; exact hdiv3

end DigitPrimitives

/-! ## §1. Base-`2` Forward Carry-Isolation Soundness & `s₂(x) ≤ 6` Global All-Orbit Escape -/

section BaseTwoForwardDAG

/-- Canonical odd integer value of a gap list (`[] ↦ 1`, `g :: r ↦ 1 + 2^g * val r`). -/
def b2ChunkVal : List ℕ → ℕ
  | [] => 1
  | g :: rest => 1 + 2 ^ g * b2ChunkVal rest

/-- Base-`7` injective key encoding a gap list `s` (all `g ∈ 1..6`). -/
def key2 (s : List ℕ) : ℕ := s.foldl (fun acc g => acc * 7 + g) 0

/-- Inductive realization of a capped gap list `s` (`1 ≤ g ≤ C`) by an actual odd integer `x`. -/
inductive B2Realizes (C : ℕ) : List ℕ → ℕ → Prop
  | single : B2Realizes C [] 1
  | step (g : ℕ) (rest : List ℕ) (g_real y : ℕ)
      (hg_pos : 1 ≤ g_real)
      (hg_cap : min g_real C = g)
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

theorem b2ChunkVal_popcount (c : List ℕ) (hc : ∀ g ∈ c, 1 ≤ g) :
    w12Popcount (b2ChunkVal c) = c.length + 1 := by
  induction c with
  | nil => rfl
  | cons g rest ih =>
    have hg : 1 ≤ g := hc g (List.mem_cons_self ..)
    have h1lt : 1 < 2 ^ g := by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hg; omega
    simp only [b2ChunkVal, List.length_cons]
    rw [w12Popcount_add_mul_two_pow g 1 _ h1lt, w12Popcount_one,
        ih (fun x hx => hc x (List.mem_cons_of_mem g hx))]
    omega

theorem b2ChunkVal_topBit (c : List ℕ) (hc : ∀ g ∈ c, 1 ≤ g) :
    w12TopBit (b2ChunkVal c) = c.sum := by
  induction c with
  | nil => rfl
  | cons g rest ih =>
    have hg : 1 ≤ g := hc g (List.mem_cons_self ..)
    have h1lt : 1 < 2 ^ g := by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hg; omega
    simp only [b2ChunkVal, List.sum_cons]
    rw [w12TopBit_add_mul_two_pow h1lt (b2ChunkVal_pos rest),
        ih (fun x hx => hc x (List.mem_cons_of_mem g hx))]

theorem b2Realizes_props {C : ℕ} {s : List ℕ} {x : ℕ} (h : B2Realizes C s x) :
    x % 2 = 1 ∧ 0 < x ∧ w12Popcount x = s.length + 1 ∧ (∀ g ∈ s, g ≤ C) := by
  induction h with
  | single => exact ⟨rfl, by decide, rfl, fun _ hm => by simp at hm⟩
  | step g rest g_real y hg_pos hg_cap _ ih =>
    have h1lt : 1 < 2 ^ g_real := by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hg_pos; omega
    obtain ⟨g', rfl⟩ := Nat.exists_eq_add_of_le hg_pos
    have hodd : (1 + 2 ^ (1 + g') * y) % 2 = 1 := by
      rw [pow_add, pow_one, mul_assoc]; omega
    have hpop : w12Popcount (1 + 2 ^ (1 + g') * y) = rest.length + 1 + 1 := by
      rw [w12Popcount_add_mul_two_pow (1 + g') 1 y h1lt, w12Popcount_one, ih.2.2.1]; omega
    refine ⟨hodd, by omega, by simpa using hpop, ?_⟩
    intro g' hm; rcases List.mem_cons.mp hm with rfl | hm
    · rw [← hg_cap]; exact Nat.min_le_right _ _
    · exact ih.2.2.2 g' hm

theorem b2Realizes_concat {C : ℕ} {s₁ s₂ : List ℕ} {x₁ x₂ g_real : ℕ}
    (h₁ : B2Realizes C s₁ x₁) (h₂ : B2Realizes C s₂ x₂) (hg : 1 ≤ g_real) :
    B2Realizes C (s₁ ++ (min g_real C :: s₂)) (x₁ + 2 ^ (w12TopBit x₁ + g_real) * x₂) := by
  induction h₁ with
  | single =>
    simpa [w12TopBit_le_one (by decide : 1 ≤ 1)] using B2Realizes.step (min g_real C) s₂ g_real x₂ hg rfl h₂
  | step g rest gr y hgr hcap hrest ih =>
    have h1lt : 1 < 2 ^ gr := by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hgr; omega
    have hypos : 0 < y := (b2Realizes_props hrest).2.1
    rw [w12TopBit_add_mul_two_pow h1lt hypos]
    have heq : 1 + 2 ^ gr * y + 2 ^ (gr + w12TopBit y + g_real) * x₂ =
        1 + 2 ^ gr * (y + 2 ^ (w12TopBit y + g_real) * x₂) := by
      rw [show gr + w12TopBit y + g_real = gr + (w12TopBit y + g_real) by omega, pow_add]; ring
    rw [heq]
    exact B2Realizes.step g (rest ++ min g_real C :: s₂) gr _ hgr hcap ih

/-- Fuel-bounded canonical Base-`2` gap extractor `b2GapsOf C m` for odd `m > 0`. -/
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
        have hyle : stripTwos (m - 1) ≤ m - 1 := by nlinarith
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

/-- Split a capped gap list `s` at the FIRST occurrence of `C` into `(prefix_chunk, optional_tail)`. -/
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
        | none =>
          rw [h2] at hrest; simp only at hrest ⊢; conv_lhs => rw [hrest.2]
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

/-- **Base-`2` Carry-Isolation Theorem for Upper Chunks (`3 * x`)**:
given `C ≥ 3`, `B2Realizes C s x` (`∀ g ∈ s, 1 ≤ g ∧ g ≤ C`), let `cs = b2SplitFirst C s`:
1. If `cs.2 = none` (`s = c`): `x = b2ChunkVal c` exact, `B2Realizes C (b2GapsOf C (3 * b2ChunkVal c)) (3 * x)`.
2. If `cs.2 = some rest` (`s = c ++ C :: rest`): letting `A = b2ChunkVal c`, `δ = w12TopBit (3 * A) - c.sum`,
   we have `1 ≤ δ ∧ δ ≤ 2`, `∃ y, B2Realizes C rest y ∧ w12Popcount (3 * x) = w12Popcount (3 * A) + w12Popcount (3 * y)`
   AND for ANY `r'` with `B2Realizes C r' (3 * y)`:
   `∃ ng, C - δ ≤ ng ∧ ng ≤ C ∧ B2Realizes C (b2GapsOf C (3 * A) ++ ng :: r') (3 * x)`! -/
theorem b2_mul3_carry_isolation {C : ℕ} {c rest : List ℕ} {x : ℕ}
    (hC : 3 ≤ C) (hc : ∀ g ∈ c, 1 ≤ g ∧ g < C)
    (h : B2Realizes C (c ++ C :: rest) x) :
    let A := b2ChunkVal c
    let δ := w12TopBit (3 * A) - c.sum
    (1 ≤ δ ∧ δ ≤ 2) ∧
    ∃ y, B2Realizes C rest y ∧
      w12Popcount (3 * x) = w12Popcount (3 * A) + w12Popcount (3 * y) ∧
      (∀ r', B2Realizes C r' (3 * y) →
        ∃ ng, C - δ ≤ ng ∧ ng ≤ C ∧ B2Realizes C (b2GapsOf C (3 * A) ++ ng :: r') (3 * x)) := by
  dsimp only
  obtain ⟨gr, hgrC, y, hy, hx_eq⟩ := b2Realizes_split_cap hc h
  set A := b2ChunkVal c
  have hA_odd : A % 2 = 1 := b2ChunkVal_odd c (fun g hg => (hc g hg).1)
  have hA_pos : 0 < A := b2ChunkVal_pos c
  have htopA : w12TopBit A = c.sum := b2ChunkVal_topBit c (fun g hg => (hc g hg).1)
  obtain ⟨hA_lo, hA_hi⟩ := w12TopBit_bounds hA_pos
  rw [htopA] at hA_lo hA_hi
  -- 2^(t+1) <= 3*A < 2^(t+3), so t + 1 <= w12TopBit (3*A) <= t + 2!
  have h3A_lo : 2 ^ (c.sum + 1) ≤ 3 * A := by rw [pow_succ']; omega
  have h3A_hi : 3 * A < 2 ^ (c.sum + 3) := by
    have : 2 ^ (c.sum + 3) = 4 * 2 ^ (c.sum + 1) := by rw [show c.sum + 3 = (c.sum + 1) + 2 by omega, pow_add]; ring
    omega
  obtain ⟨h3_lo, h3_hi⟩ := w12TopBit_bounds (show 0 < 3 * A by omega)
  have htop3_lo : c.sum + 1 ≤ w12TopBit (3 * A) := by
    by_contra hlt
    have : 2 ^ (w12TopBit (3 * A) + 1) ≤ 2 ^ (c.sum + 1) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    omega
  have htop3_hi : w12TopBit (3 * A) ≤ c.sum + 2 := by
    by_contra hgt
    have : 2 ^ (c.sum + 3) ≤ 2 ^ w12TopBit (3 * A) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    omega
  set δ := w12TopBit (3 * A) - c.sum
  have hδ : 1 ≤ δ ∧ δ ≤ 2 := by omega
  have h3A_lt_pow : 3 * A < 2 ^ (c.sum + gr) := by
    have : 2 ^ (c.sum + 3) ≤ 2 ^ (c.sum + gr) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    omega
  have h3x_eq : 3 * x = 3 * A + 2 ^ (c.sum + gr) * (3 * y) := by rw [hx_eq]; ring
  have hpop : w12Popcount (3 * x) = w12Popcount (3 * A) + w12Popcount (3 * y) := by
    rw [h3x_eq]; exact w12Popcount_add_mul_two_pow _ _ _ h3A_lt_pow
  refine ⟨hδ, y, hy, hpop, fun r' hr' => ?_⟩
  set g' := gr - δ
  have hg'_ge : C - δ ≤ g' := by omega
  have hg'_pos : 1 ≤ g' := by omega
  have hsum_eq : w12TopBit (3 * A) + g' = c.sum + gr := by omega
  have h3A_real : B2Realizes C (b2GapsOf C (3 * A)) (3 * A) :=
    (b2GapsOf_sound (by omega) (by omega) (by omega)).1
  have hcat := b2Realizes_concat h3A_real hr' hg'_pos
  rw [hsum_eq, ← h3x_eq] at hcat
  exact ⟨min g' C, Nat.le_min.mpr ⟨hg'_ge, by omega⟩, Nat.min_le_right _ _, hcat⟩

/-- **Base-`2` Carry-Isolation Theorem for Bottom Chunk (`syracuseStep x`)**:
given `C ≥ 3`, `B2Realizes C (c ++ C :: rest) x` (`∀ g ∈ c, 1 ≤ g ∧ g < C`), letting
`A = b2ChunkVal c`, `δ = w12TopBit (3 * A + 1) - c.sum`:
1. `1 ≤ δ ∧ δ ≤ 2`,
2. `∃ y, B2Realizes C rest y ∧ w12Popcount (syracuseStep x) = w12Popcount (syracuseStep A) + w12Popcount (3 * y)`,
3. For ANY `r'` with `B2Realizes C r' (3 * y)`:
   `∃ ng, C - δ ≤ ng ∧ ng ≤ C ∧ B2Realizes C (b2GapsOf C (syracuseStep A) ++ ng :: r') (syracuseStep x)`! -/
theorem b2_syr_carry_isolation {C : ℕ} {c rest : List ℕ} {x : ℕ}
    (hC : 3 ≤ C) (hc : ∀ g ∈ c, 1 ≤ g ∧ g < C)
    (h : B2Realizes C (c ++ C :: rest) x) :
    let A := b2ChunkVal c
    let δ := w12TopBit (3 * A + 1) - c.sum
    (1 ≤ δ ∧ δ ≤ 2) ∧
    ∃ y, B2Realizes C rest y ∧
      w12Popcount (syracuseStep x) = w12Popcount (syracuseStep A) + w12Popcount (3 * y) ∧
      (∀ r', B2Realizes C r' (3 * y) →
        ∃ ng, C - δ ≤ ng ∧ ng ≤ C ∧
          B2Realizes C (b2GapsOf C (syracuseStep A) ++ ng :: r') (syracuseStep x)) := by
  dsimp only
  obtain ⟨gr, hgrC, y, hy, hx_eq⟩ := b2Realizes_split_cap hc h
  set A := b2ChunkVal c
  have hA_odd : A % 2 = 1 := b2ChunkVal_odd c (fun g hg => (hc g hg).1)
  have hA_pos : 0 < A := b2ChunkVal_pos c
  have htopA : w12TopBit A = c.sum := b2ChunkVal_topBit c (fun g hg => (hc g hg).1)
  obtain ⟨hA_lo, hA_hi⟩ := w12TopBit_bounds hA_pos
  rw [htopA] at hA_lo hA_hi
  have h3A1_lo : 2 ^ (c.sum + 1) ≤ 3 * A + 1 := by rw [pow_succ']; omega
  have h3A1_hi : 3 * A + 1 < 2 ^ (c.sum + 3) := by
    have : 2 ^ (c.sum + 3) = 4 * 2 ^ (c.sum + 1) := by rw [show c.sum + 3 = (c.sum + 1) + 2 by omega, pow_add]; ring
    omega
  obtain ⟨h3_lo, h3_hi⟩ := w12TopBit_bounds (show 0 < 3 * A + 1 by omega)
  have htop3_lo : c.sum + 1 ≤ w12TopBit (3 * A + 1) := by
    by_contra hlt
    have : 2 ^ (w12TopBit (3 * A + 1) + 1) ≤ 2 ^ (c.sum + 1) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    omega
  have htop3_hi : w12TopBit (3 * A + 1) ≤ c.sum + 2 := by
    by_contra hgt
    have : 2 ^ (c.sum + 3) ≤ 2 ^ w12TopBit (3 * A + 1) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    omega
  set δ := w12TopBit (3 * A + 1) - c.sum
  have hδ : 1 ≤ δ ∧ δ ≤ 2 := by omega
  -- Exact syracuseStep carry isolation: 3*x + 1 = (3*A + 1) + 2^(c.sum + gr) * (3*y) with 3*A + 1 < 2^(c.sum + gr)!
  have h3A1_lt : 3 * A + 1 < 2 ^ (c.sum + gr) := by
    have : 2 ^ (c.sum + 3) ≤ 2 ^ (c.sum + gr) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    omega
  set v := syracuseVal A
  set sA := syracuseStep A
  have hv_mul : 2 ^ v * sA = 3 * A + 1 := syracuseVal_mul_syracuseStep A
  have hsA_odd : sA % 2 = 1 := syracuseStep_mod_two A
  have hsA_pos : 0 < sA := syracuseStep_pos A
  have htop_sA : w12TopBit (3 * A + 1) = v + w12TopBit sA := by
    rw [← hv_mul, w12TopBit_mul_two_pow hsA_pos]
  have hv_lt : v < c.sum + gr := by omega
  have hsx_eq : syracuseStep x = sA + 2 ^ (c.sum + gr - v) * (3 * y) := by
    have h3x1 : 3 * x + 1 = 2 ^ v * (sA + 2 ^ (c.sum + gr - v) * (3 * y)) := by
      calc 3 * x + 1 = (3 * A + 1) + 2 ^ (c.sum + gr) * (3 * y) := by rw [hx_eq]; ring
        _ = 2 ^ v * sA + 2 ^ (v + (c.sum + gr - v)) * (3 * y) := by
              rw [← hv_mul, Nat.add_sub_of_le (le_of_lt hv_lt)]
        _ = 2 ^ v * (sA + 2 ^ (c.sum + gr - v) * (3 * y)) := by rw [pow_add]; ring
    have hrhs_odd : (sA + 2 ^ (c.sum + gr - v) * (3 * y)) % 2 = 1 := by
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ c.sum + gr - v by omega)
      rw [he, pow_add, pow_one, mul_assoc]; omega
    -- Unique 2-adic factorization of 3*x + 1!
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
  have hsA_lt : sA < 2 ^ (c.sum + gr - v) := by
    have h1 : 2 ^ v * sA < 2 ^ v * 2 ^ (c.sum + gr - v) := by
      rw [hv_mul, ← pow_add, Nat.add_sub_of_le (le_of_lt hv_lt)]; exact h3A1_lt
    exact Nat.lt_of_mul_lt_mul_left h1
  have hpop : w12Popcount (syracuseStep x) = w12Popcount sA + w12Popcount (3 * y) := by
    rw [hsx_eq]; exact w12Popcount_add_mul_two_pow _ _ _ hsA_lt
  refine ⟨hδ, y, hy, hpop, fun r' hr' => ?_⟩
  set g' := gr - δ
  have hg'_ge : C - δ ≤ g' := by omega
  have hg'_pos : 1 ≤ g' := by omega
  have hsum_eq : w12TopBit sA + g' = c.sum + gr - v := by omega
  have hsA_real : B2Realizes C (b2GapsOf C sA) sA :=
    (b2GapsOf_sound (by omega) hsA_pos hsA_odd).1
  have hcat := b2Realizes_concat hsA_real hr' hg'_pos
  rw [hsum_eq, ← hsx_eq] at hcat
  exact ⟨min g' C, Nat.le_min.mpr ⟨hg'_ge, by omega⟩, Nat.min_le_right _ _, hcat⟩

/-- Precomputed bottom-chunk summary for `W_max = 6, C = 6`. -/
structure B2BotInfo where
  gaps : List ℕ
  w : ℕ
  pop0 : ℕ
  out0 : List ℕ
  delta0 : ℕ
  isOne : Bool

/-- Precomputed upper-chunk summary for `W_max = 6, C = 6`. -/
structure B2UpInfo where
  gaps : List ℕ
  w : ℕ
  pop1 : ℕ
  out1 : List ℕ
  delta1 : ℕ

/-- Balanced-tree enumerator of all single Base-`2` chunks (`g ∈ 1..5`, length `≤ maxLen`, depth `≤ 15`). -/
def b2EnumChunks6 : ℕ → BTree (List ℕ)
  | 0 => .one []
  | maxLen + 1 =>
    let prev := b2EnumChunks6 maxLen
    .cat (.one [])
      (.cat (.cat (prev.map (1 :: ·)) (prev.map (2 :: ·)))
            (.cat (prev.map (3 :: ·)) (.cat (prev.map (4 :: ·)) (prev.map (5 :: ·)))))

theorem b2EnumChunks6_complete {maxLen : ℕ} {c : List ℕ}
    (hlen : c.length ≤ maxLen) (hg : ∀ g ∈ c, 1 ≤ g ∧ g < 6) :
    (b2EnumChunks6 maxLen).Mem c := by
  induction maxLen generalizing c with
  | zero =>
    cases c with
    | nil => rfl
    | cons _ _ => simp at hlen
  | succ maxLen ih =>
    cases c with
    | nil => exact Or.inl rfl
    | cons g rest =>
      have hgm := hg g (List.mem_cons_self ..)
      have hrm := ih (by simpa using hlen) (fun x hx => hg x (List.mem_cons_of_mem g hx))
      have hcases : g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inl (Or.inl (BTree.mem_map hrm)))
      · exact Or.inr (Or.inl (Or.inr (BTree.mem_map hrm)))
      · exact Or.inr (Or.inr (Or.inl (BTree.mem_map hrm)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (BTree.mem_map hrm))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (BTree.mem_map hrm))))

def b2MakeBotInfo (C W_max : ℕ) (c : List ℕ) : Option B2BotInfo :=
  let A := b2ChunkVal c
  let sA := syracuseStep A
  let p0 := w12Popcount sA
  if p0 ≤ W_max then
    some {
      gaps := c
      w := c.length + 1
      pop0 := p0
      out0 := b2GapsOf C sA
      delta0 := w12TopBit (3 * A + 1) - c.sum
      isOne := decide (sA = 1)
    }
  else none

def b2MakeUpInfo (C W_max : ℕ) (c : List ℕ) : Option B2UpInfo :=
  let w := c.length + 1
  if w < W_max then
    let A := b2ChunkVal c
    let y := 3 * A
    let p1 := w12Popcount y
    if p1 < W_max then
      some {
        gaps := c
        w := w
        pop1 := p1
        out1 := b2GapsOf C y
        delta1 := w12TopBit y - c.sum
      }
    else none
  else none

private def b2Tree6 : RankBst :=
  open RankBst in
  N 3392 1 (N 804 19 (N 306 1 (N 96 2 (N 46 24 (N 24 17 (N 12 7 (N 6 19 (N 4 2 (N 3 5 (L 1 1)
  (E)) (L 5 7)) (N 10 5 (N 9 3 (L 8 4) (E)) (L 11 2))) (N 19 7 (N 17 5 (N 15 1 (L 13 19) (E))
  (L 18 2)) (N 22 6 (L 20 19) (L 23 15)))) (N 36 18 (N 30 5 (N 27 19 (N 26 4 (L 25 7) (E)) (L
  29 6)) (N 33 7 (N 32 7 (L 31 17) (E)) (L 34 19))) (N 41 2 (N 39 24 (N 38 7 (L 37 10) (E)) (L
  40 2)) (N 44 27 (L 43 18) (L 45 7))))) (N 75 4 (N 65 20 (N 59 10 (N 57 4 (N 48 2 (L 47 2)
  (E)) (L 58 3)) (N 62 2 (N 61 24 (L 60 12) (E)) (L 64 16))) (N 71 6 (N 68 4 (N 67 12 (L 66 2)
  (E)) (L 69 19)) (N 73 17 (L 72 15) (L 74 7)))) (N 86 10 (N 81 7 (N 79 5 (N 78 6 (L 76 19)
  (E)) (L 80 17)) (N 83 19 (L 82 7) (L 85 18))) (N 92 18 (N 89 2 (N 88 24 (L 87 7) (E)) (L 90
  2)) (N 94 7 (L 93 27) (L 95 24)))))) (N 155 21 (N 127 6 (N 116 2 (N 109 2 (N 107 3 (N 106 4
  (L 97 2) (E)) (L 108 5)) (N 113 1 (N 111 19 (L 110 7) (E)) (L 115 5))) (N 122 17 (N 120 6 (N
  118 19 (L 117 7) (E)) (L 121 15)) (N 124 4 (L 123 7) (L 125 19)))) (N 137 24 (N 132 19 (N 130
  7 (N 129 17 (L 128 5) (E)) (L 131 7)) (N 135 10 (L 134 18) (L 136 7))) (N 143 7 (N 141 18 (N
  139 2 (L 138 2) (E)) (L 142 27)) (N 145 2 (L 144 24) (L 146 2))))) (N 225 18 (N 190 1 (N 160
  2 (N 158 12 (N 157 22 (L 156 8) (E)) (L 159 4)) (N 176 1 (N 169 3 (L 162 11) (E)) (L 183 1)))
  (N 208 4 (N 206 22 (N 205 8 (L 204 1) (E)) (L 207 12)) (N 211 11 (L 209 2) (L 218 3)))) (N
  260 8 (N 255 22 (N 253 1 (N 239 8 (L 232 18) (E)) (L 254 5)) (N 257 1 (L 256 1) (L 258 1)))
  (N 302 1 (N 281 1 (N 274 1 (L 267 3) (E)) (L 288 1)) (N 304 22 (L 303 8) (L 305 1))))))) (N
  552 2 (N 466 7 (N 414 6 (N 403 12 (N 330 1 (N 316 3 (N 309 6 (L 307 1) (E)) (L 323 1)) (N 401
  13 (N 400 14 (L 337 1) (E)) (L 402 10))) (N 409 2 (N 407 16 (N 405 2 (L 404 24) (E)) (L 408
  20)) (N 411 4 (L 410 12) (L 412 19)))) (N 456 11 (N 450 8 (N 435 4 (N 428 18 (L 421 3) (E))
  (L 449 9)) (N 453 1 (N 452 1 (L 451 5) (E)) (L 454 1))) (N 461 2 (N 459 7 (N 458 2 (L 457 20)
  (E)) (L 460 4)) (N 464 5 (L 463 23) (L 465 17))))) (N 488 1 (N 478 1 (N 472 2 (N 470 1 (N 468
  19 (L 467 7) (E)) (L 471 1)) (N 475 1 (N 474 1 (L 473 1) (E)) (L 477 1))) (N 484 1 (N 481 1
  (N 480 1 (L 479 3) (E)) (L 482 1)) (N 486 2 (L 485 1) (L 487 1)))) (N 512 3 (N 501 12 (N 499
  8 (N 498 21 (L 489 1) (E)) (L 500 22)) (N 503 2 (L 502 4) (L 505 11))) (N 548 8 (N 533 1 (N
  526 1 (L 519 1) (E)) (L 547 1)) (N 550 12 (L 549 22) (L 551 4)))))) (N 753 12 (N 647 22 (N
  600 1 (N 582 8 (N 568 18 (N 561 3 (L 554 11) (E)) (L 575 18)) (N 598 22 (N 597 5 (L 596 1)
  (E)) (L 599 1))) (N 624 1 (N 610 3 (N 603 8 (L 601 1) (E)) (L 617 1)) (N 645 1 (L 631 1) (L
  646 8)))) (N 743 4 (N 659 3 (N 650 1 (N 649 1 (L 648 1) (E)) (L 652 6)) (N 673 1 (L 666 1) (L
  680 1))) (N 748 2 (N 746 12 (N 745 10 (L 744 3) (E)) (L 747 24)) (N 751 20 (L 750 16) (L 752
  2))))) (N 775 2 (N 765 5 (N 759 17 (N 757 6 (N 755 19 (L 754 4) (E)) (L 758 15)) (N 762 19 (N
  761 4 (L 760 7) (E)) (L 764 6))) (N 771 18 (N 768 7 (N 767 7 (L 766 17) (E)) (L 769 19)) (N
  773 7 (L 772 10) (L 774 24)))) (N 793 3 (N 781 24 (N 779 27 (N 778 18 (L 776 2) (E)) (L 780
  7)) (N 783 2 (L 782 2) (L 792 4))) (N 799 1 (N 796 7 (N 795 2 (L 794 5) (E)) (L 797 19)) (N
  802 2 (L 801 5) (L 803 7)))))))) (N 2117 1 (N 1093 6 (N 892 22 (N 827 18 (N 816 7 (N 810 4 (N
  808 17 (N 807 15 (L 806 6) (E)) (L 809 7)) (N 814 5 (N 813 6 (L 811 19) (E)) (L 815 17))) (N
  822 7 (N 820 18 (N 818 19 (L 817 7) (E)) (L 821 10)) (N 824 2 (L 823 24) (L 825 2)))) (N 845
  4 (N 832 2 (N 830 24 (N 829 7 (L 828 27) (E)) (L 831 2)) (N 843 22 (N 842 8 (L 841 21) (E))
  (L 844 12))) (N 869 1 (N 855 3 (N 848 11 (L 846 2) (E)) (L 862 1)) (N 890 1 (L 876 1) (L 891
  8))))) (N 974 1 (N 940 5 (N 904 3 (N 895 2 (N 894 4 (L 893 12) (E)) (L 897 11)) (N 925 8 (N
  918 18 (L 911 18) (E)) (L 939 1))) (N 946 8 (N 943 1 (N 942 1 (L 941 22) (E)) (L 944 1)) (N
  960 1 (L 953 3) (L 967 1)))) (N 1009 1 (N 992 1 (N 990 22 (N 989 8 (L 988 1) (E)) (L 991 1))
  (N 995 6 (L 993 1) (L 1002 3))) (N 1088 7 (N 1086 9 (N 1023 1 (L 1016 1) (E)) (L 1087 13)) (N
  1090 24 (L 1089 29) (L 1091 2)))))) (N 1479 25 (N 1332 1 (N 1135 4 (N 1098 2 (N 1096 9 (N
  1095 2 (L 1094 20) (E)) (L 1097 4)) (N 1114 1 (N 1107 1 (L 1100 23) (E)) (L 1121 1))) (N 1234
  1 (N 1185 5 (N 1184 21 (L 1136 25) (E)) (L 1233 1)) (N 1283 1 (L 1282 1) (L 1331 1)))) (N
  1438 2 (N 1433 7 (N 1431 5 (N 1430 3 (L 1429 4) (E)) (L 1432 2)) (N 1436 6 (L 1434 19) (L
  1437 20))) (N 1450 1 (N 1441 2 (N 1440 4 (L 1439 9) (E)) (L 1443 23)) (N 1464 1 (L 1457 1) (L
  1478 21))))) (N 1783 1 (N 1773 1 (N 1625 1 (N 1576 1 (N 1528 5 (L 1527 21) (E)) (L 1577 5))
  (N 1675 3 (N 1674 1 (L 1626 8) (E)) (L 1772 26))) (N 1779 1 (N 1776 1 (N 1775 1 (L 1774 1)
  (E)) (L 1777 1)) (N 1781 2 (L 1780 20) (L 1782 1)))) (N 1871 5 (N 1807 1 (N 1793 1 (N 1786 1
  (L 1784 1) (E)) (L 1800 1)) (N 1822 25 (L 1821 21) (L 1870 21))) (N 2017 1 (N 1968 1 (N 1920
  1 (L 1919 1) (E)) (L 1969 1)) (N 2115 26 (L 2018 1) (L 2116 1))))))) (N 3172 1 (N 2851 8 (N
  2263 1 (N 2129 1 (N 2123 20 (N 2120 1 (N 2119 1 (L 2118 1) (E)) (L 2122 1)) (N 2126 1 (N 2125
  1 (L 2124 2) (E)) (L 2127 1))) (N 2165 8 (N 2150 1 (N 2143 1 (L 2136 1) (E)) (L 2164 21)) (N
  2214 5 (L 2213 21) (L 2262 1)))) (N 2810 22 (N 2801 14 (N 2360 1 (N 2312 1 (L 2311 1) (E)) (L
  2361 1)) (N 2808 1 (L 2802 13) (L 2809 3))) (N 2822 3 (N 2813 1 (N 2812 1 (L 2811 1) (E)) (L
  2815 2)) (N 2836 1 (L 2829 1) (L 2850 9))))) (N 2997 1 (N 2862 2 (N 2857 11 (N 2854 1 (N 2853
  1 (L 2852 1) (E)) (L 2855 1)) (N 2860 7 (N 2859 2 (L 2858 20) (E)) (L 2861 4))) (N 2899 21 (N
  2878 1 (N 2871 1 (L 2864 23) (E)) (L 2885 1)) (N 2948 21 (L 2900 2) (L 2949 5)))) (N 3149 2
  (N 3145 13 (N 3047 2 (N 3046 1 (L 2998 8) (E)) (L 3144 14)) (N 3147 29 (L 3146 10) (L 3148
  24))) (N 3155 1 (N 3153 2 (N 3152 20 (L 3151 1) (E)) (L 3154 1)) (N 3158 1 (L 3156 1) (L 3165
  1)))))) (N 3233 1 (N 3212 2 (N 3202 2 (N 3196 1 (N 3194 25 (N 3193 6 (L 3179 1) (E)) (L 3195
  22)) (N 3200 28 (N 3198 1 (L 3197 1) (E)) (L 3201 20))) (N 3208 15 (N 3205 2 (N 3204 4 (L
  3203 7) (E)) (L 3207 23)) (N 3210 2 (L 3209 2) (L 3211 2)))) (N 3223 2 (N 3218 1 (N 3216 2 (N
  3215 1 (L 3214 1) (E)) (L 3217 1)) (N 3221 1 (L 3219 1) (L 3222 1))) (N 3229 1 (N 3226 1 (N
  3225 1 (L 3224 1) (E)) (L 3228 1)) (N 3231 1 (L 3230 2) (L 3232 1))))) (N 3305 1 (N 3270 1 (N
  3246 1 (N 3244 22 (N 3243 5 (L 3242 21) (E)) (L 3245 1)) (N 3256 3 (N 3249 1 (L 3247 1) (E))
  (L 3263 1))) (N 3294 1 (N 3292 1 (N 3291 1 (L 3277 1) (E)) (L 3293 1)) (N 3296 1 (L 3295 1)
  (L 3298 1)))) (N 3345 1 (N 3341 1 (N 3326 1 (N 3319 1 (L 3312 1) (E)) (L 3340 1)) (N 3343 1
  (L 3342 1) (L 3344 1))) (N 3375 1 (N 3361 1 (N 3354 1 (L 3347 1) (E)) (L 3368 1)) (N 3390 1
  (L 3389 1) (L 3391 1))))))))) (N 5900 2 (N 5384 8 (N 4762 1 (N 3929 5 (N 3522 1 (N 3494 6 (N
  3410 1 (N 3396 1 (N 3394 1 (L 3393 1) (E)) (L 3403 1)) (N 3487 9 (N 3424 1 (L 3417 1) (E)) (L
  3488 13))) (N 3499 2 (N 3497 9 (N 3496 2 (L 3495 20) (E)) (L 3498 4)) (N 3508 1 (L 3501 23)
  (L 3515 1)))) (N 3839 2 (N 3733 1 (N 3635 1 (N 3586 5 (L 3537 25) (E)) (L 3684 1)) (N 3837 6
  (N 3831 3 (L 3830 4) (E)) (L 3838 20))) (N 3851 1 (N 3842 2 (N 3841 4 (L 3840 9) (E)) (L 3844
  23)) (N 3865 1 (L 3858 1) (L 3880 25))))) (N 4370 1 (N 4184 1 (N 4174 1 (N 4076 3 (N 4027 8
  (L 3978 5) (E)) (L 4173 26)) (N 4182 2 (N 4181 20 (L 4180 1) (E)) (L 4183 1))) (N 4208 1 (N
  4194 1 (N 4187 1 (L 4185 1) (E)) (L 4201 1)) (N 4272 5 (L 4223 25) (L 4321 1)))) (N 4528 1 (N
  4524 20 (N 4517 1 (N 4516 26 (L 4419 1) (E)) (L 4523 1)) (N 4526 1 (L 4525 2) (L 4527 1))) (N
  4566 8 (N 4544 1 (N 4537 1 (L 4530 1) (E)) (L 4551 1)) (N 4664 1 (L 4615 5) (L 4713 1))))))
  (N 5274 2 (N 5253 5 (N 5212 12 (N 5206 24 (N 5204 10 (N 5203 13 (L 5202 14) (E)) (L 5205 12))
  (N 5210 20 (N 5209 16 (L 5207 2) (E)) (L 5211 2))) (N 5230 18 (N 5216 6 (N 5214 19 (L 5213 4)
  (E)) (L 5223 3)) (N 5251 9 (L 5237 4) (L 5252 8)))) (N 5263 2 (N 5259 20 (N 5256 1 (N 5255 1
  (L 5254 1) (E)) (L 5258 11)) (N 5261 7 (L 5260 2) (L 5262 4))) (N 5269 7 (N 5267 17 (N 5266 5
  (L 5265 23) (E)) (L 5268 7)) (N 5272 1 (L 5270 19) (L 5273 1))))) (N 5303 12 (N 5286 1 (N
  5280 1 (N 5277 1 (N 5276 1 (L 5275 1) (E)) (L 5279 1)) (N 5283 1 (N 5282 1 (L 5281 3) (E)) (L
  5284 1))) (N 5291 1 (N 5289 1 (N 5288 2 (L 5287 1) (E)) (L 5290 1)) (N 5301 8 (L 5300 21) (L
  5302 22)))) (N 5350 8 (N 5321 1 (N 5307 11 (N 5305 2 (L 5304 4) (E)) (L 5314 3)) (N 5335 1 (L
  5328 1) (L 5349 1))) (N 5356 11 (N 5353 4 (N 5352 12 (L 5351 22) (E)) (L 5354 2)) (N 5370 18
  (L 5363 3) (L 5377 18))))))) (N 5613 19 (N 5562 7 (N 5461 3 (N 5426 1 (N 5402 1 (N 5400 22 (N
  5399 5 (L 5398 1) (E)) (L 5401 1)) (N 5412 3 (N 5405 8 (L 5403 1) (E)) (L 5419 1))) (N 5450 1
  (N 5448 8 (N 5447 1 (L 5433 1) (E)) (L 5449 22)) (N 5452 1 (L 5451 1) (L 5454 6)))) (N 5552
  16 (N 5546 3 (N 5482 1 (N 5475 1 (L 5468 1) (E)) (L 5545 4)) (N 5549 24 (N 5548 12 (L 5547
  10) (E)) (L 5550 2))) (N 5557 19 (N 5555 12 (N 5554 2 (L 5553 20) (E)) (L 5556 4)) (N 5560 15
  (L 5559 6) (L 5561 17))))) (N 5584 2 (N 5574 10 (N 5568 17 (N 5566 6 (N 5564 19 (L 5563 4)
  (E)) (L 5567 5)) (N 5571 19 (N 5570 7 (L 5569 7) (E)) (L 5573 18))) (N 5580 18 (N 5577 2 (N
  5576 24 (L 5575 7) (E)) (L 5578 2)) (N 5582 7 (L 5581 27) (L 5583 24)))) (N 5603 5 (N 5597 2
  (N 5595 3 (N 5594 4 (L 5585 2) (E)) (L 5596 5)) (N 5599 19 (L 5598 7) (L 5601 1))) (N 5609 15
  (N 5606 19 (N 5605 7 (L 5604 2) (E)) (L 5608 6)) (N 5611 7 (L 5610 17) (L 5612 4)))))) (N
  5706 3 (N 5643 21 (N 5625 24 (N 5619 7 (N 5617 17 (N 5616 5 (L 5615 6) (E)) (L 5618 7)) (N
  5623 10 (N 5622 18 (L 5620 19) (E)) (L 5624 7))) (N 5631 7 (N 5629 18 (N 5627 2 (L 5626 2)
  (E)) (L 5630 27)) (N 5633 2 (L 5632 24) (L 5634 2)))) (N 5671 1 (N 5648 2 (N 5646 12 (N 5645
  22 (L 5644 8) (E)) (L 5647 4)) (N 5657 3 (L 5650 11) (L 5664 1))) (N 5695 12 (N 5693 8 (N
  5692 1 (L 5678 1) (E)) (L 5694 22)) (N 5697 2 (L 5696 4) (L 5699 11))))) (N 5794 1 (N 5748 8
  (N 5742 5 (N 5727 8 (N 5720 18 (L 5713 18) (E)) (L 5741 1)) (N 5745 1 (N 5744 1 (L 5743 22)
  (E)) (L 5746 1))) (N 5790 1 (N 5769 1 (N 5762 1 (L 5755 3) (E)) (L 5776 1)) (N 5792 22 (L
  5791 8) (L 5793 1)))) (N 5890 7 (N 5818 1 (N 5804 3 (N 5797 6 (L 5795 1) (E)) (L 5811 1)) (N
  5888 9 (L 5825 1) (L 5889 13))) (N 5896 20 (N 5893 2 (N 5892 24 (L 5891 29) (E)) (L 5895 6))
  (N 5898 9 (L 5897 2) (L 5899 4)))))))) (N 10014 12 (N 6926 2 (N 6428 8 (N 6235 7 (N 6036 1 (N
  5937 4 (N 5916 1 (N 5909 1 (L 5902 23) (E)) (L 5923 1)) (N 5987 5 (N 5986 21 (L 5938 25) (E))
  (L 6035 1))) (N 6231 4 (N 6133 1 (N 6085 1 (L 6084 1) (E)) (L 6134 1)) (N 6233 5 (L 6232 3)
  (L 6234 2)))) (N 6259 1 (N 6241 9 (N 6239 20 (N 6238 6 (L 6236 19) (E)) (L 6240 2)) (N 6245
  23 (N 6243 2 (L 6242 4) (E)) (L 6252 1))) (N 6330 5 (N 6281 25 (N 6280 21 (L 6266 1) (E)) (L
  6329 21)) (N 6379 5 (L 6378 1) (L 6427 1))))) (N 6623 21 (N 6582 20 (N 6576 1 (N 6574 26 (N
  6477 3 (L 6476 1) (E)) (L 6575 1)) (N 6579 1 (N 6578 1 (L 6577 1) (E)) (L 6581 1))) (N 6588 1
  (N 6585 1 (N 6584 1 (L 6583 2) (E)) (L 6586 1)) (N 6602 1 (L 6595 1) (L 6609 1)))) (N 6820 1
  (N 6722 1 (N 6673 5 (N 6672 21 (L 6624 25) (E)) (L 6721 1)) (N 6771 1 (L 6770 1) (L 6819 1)))
  (N 6921 1 (N 6919 1 (N 6918 1 (L 6917 26) (E)) (L 6920 1)) (N 6924 1 (L 6922 1) (L 6925
  20)))))) (N 7660 20 (N 7604 2 (N 7015 21 (N 6938 1 (N 6929 1 (N 6928 1 (L 6927 1) (E)) (L
  6931 1)) (N 6966 21 (N 6952 1 (L 6945 1) (E)) (L 6967 8))) (N 7114 1 (N 7065 1 (N 7064 1 (L
  7016 5) (E)) (L 7113 1)) (N 7163 1 (L 7162 1) (L 7603 14)))) (N 7631 3 (N 7614 2 (N 7612 2 (N
  7611 20 (L 7610 6) (E)) (L 7613 2)) (N 7617 23 (L 7615 2) (L 7624 3))) (N 7655 1 (N 7653 8 (N
  7652 9 (L 7638 3) (E)) (L 7654 1)) (N 7657 1 (L 7656 1) (L 7659 28))))) (N 7954 3 (N 7702 5
  (N 7666 23 (N 7663 4 (N 7662 7 (L 7661 2) (E)) (L 7664 2)) (N 7687 1 (N 7680 1 (L 7673 1)
  (E)) (L 7701 21))) (N 7848 1 (N 7799 1 (N 7751 1 (L 7750 1) (E)) (L 7800 1)) (N 7947 2 (L
  7849 1) (L 7953 1)))) (N 8983 1 (N 8639 1 (N 8297 20 (N 8296 1 (L 8290 8) (E)) (L 8633 1)) (N
  8976 1 (L 8640 1) (L 8982 1))) (N 10005 3 (N 9326 1 (N 9325 1 (L 9319 1) (E)) (L 10004 4)) (N
  10012 20 (L 10011 16) (L 10013 2))))))) (N 12503 21 (N 11034 1 (N 10067 23 (N 10056 1 (N
  10032 18 (N 10018 6 (N 10016 19 (L 10015 4) (E)) (L 10025 6)) (N 10054 8 (N 10053 9 (L 10039
  18) (E)) (L 10055 22))) (N 10062 2 (N 10060 28 (N 10058 1 (L 10057 1) (E)) (L 10061 20)) (N
  10064 4 (L 10063 7) (L 10065 2)))) (N 10201 1 (N 10103 5 (N 10088 1 (N 10081 1 (L 10074 1)
  (E)) (L 10102 21)) (N 10152 1 (L 10151 1) (L 10200 1))) (N 10355 3 (N 10348 13 (N 10250 1 (L
  10249 1) (E)) (L 10354 1)) (N 10697 2 (L 10691 8) (L 10698 20))))) (N 12433 1 (N 12406 1 (N
  11384 20 (N 11377 1 (N 11041 20 (L 11040 1) (E)) (L 11383 1)) (N 11727 3 (N 11726 1 (L 11720
  1) (E)) (L 12405 3))) (N 12416 1 (N 12414 1 (N 12413 1 (L 12412 1) (E)) (L 12415 1)) (N 12419
  1 (L 12417 1) (L 12426 1)))) (N 12462 20 (N 12457 1 (N 12455 1 (N 12454 2 (L 12440 1) (E)) (L
  12456 1)) (N 12459 1 (L 12458 1) (L 12461 1))) (N 12468 1 (N 12465 1 (N 12464 1 (L 12463 2)
  (E)) (L 12466 1)) (N 12482 1 (L 12475 1) (L 12489 1)))))) (N 14857 1 (N 13785 1 (N 12756 3 (N
  12602 1 (N 12553 1 (N 12552 1 (L 12504 1) (E)) (L 12601 1)) (N 12749 3 (N 12651 1 (L 12650 1)
  (E)) (L 12755 1))) (N 13441 1 (N 13099 3 (N 13098 1 (L 13092 8) (E)) (L 13435 1)) (N 13778 1
  (L 13442 1) (L 13784 1)))) (N 14816 1 (N 14807 1 (N 14128 1 (N 14127 1 (L 14121 1) (E)) (L
  14806 14)) (N 14814 1 (L 14813 1) (L 14815 1))) (N 14834 1 (N 14820 1 (N 14818 1 (L 14817 1)
  (E)) (L 14827 1)) (N 14855 6 (L 14841 1) (L 14856 1))))) (N 15003 1 (N 14869 1 (N 14863 20 (N
  14860 1 (N 14859 1 (L 14858 1) (E)) (L 14862 1)) (N 14866 1 (N 14865 1 (L 14864 2) (E)) (L
  14867 1))) (N 14905 1 (N 14890 1 (N 14883 1 (L 14876 1) (E)) (L 14904 21)) (N 14954 1 (L
  14953 1) (L 15002 1)))) (N 15836 1 (N 15157 20 (N 15150 13 (N 15052 1 (L 15051 1) (E)) (L
  15156 1)) (N 15499 1 (L 15493 8) (L 15500 3))) (N 16186 1 (N 16179 1 (N 15843 1 (L 15842 1)
  (E)) (L 16185 1)) (N 16528 1 (L 16522 1) (L 16529 1)))))))))

private def b2Ups6Lit : BTree B2UpInfo :=
  open BTree in
  cat (one ⟨[],1,2,[1],1⟩) (cat (cat (cat (one ⟨[1],2,2,[3],2⟩) (cat (cat (cat (one
  ⟨[1,1],3,3,[2,2],2⟩) (cat (cat (cat (one ⟨[1,1,1],4,4,[2,1,2],2⟩) (cat (one
  ⟨[1,1,1,1],5,5,[2,1,1,2],2⟩) (one ⟨[1,1,1,2],5,4,[2,1,4],2⟩))) (cat (one ⟨[1,1,2],4,3,[2,4],2⟩)
  (cat (cat (one ⟨[1,1,2,1],5,4,[2,3,2],2⟩) (one ⟨[1,1,2,2],5,3,[2,6],2⟩)) (cat (one
  ⟨[1,1,2,3],5,5,[2,4,1,1],1⟩) (cat (one ⟨[1,1,2,4],5,5,[2,4,2,1],1⟩) (one
  ⟨[1,1,2,5],5,5,[2,4,3,1],1⟩)))))) (cat (cat (one ⟨[1,1,3],4,5,[2,2,1,1],1⟩) (one
  ⟨[1,1,3,1],5,5,[2,2,1,3],2⟩)) (cat (cat (one ⟨[1,1,4],4,5,[2,2,2,1],1⟩) (one
  ⟨[1,1,4,1],5,5,[2,2,2,3],2⟩)) (cat (one ⟨[1,1,5],4,5,[2,2,3,1],1⟩) (one
  ⟨[1,1,5,1],5,5,[2,2,3,3],2⟩)))))) (cat (one ⟨[1,2],3,2,[5],2⟩) (cat (cat (cat (one
  ⟨[1,2,1],4,3,[4,2],2⟩) (cat (cat (one ⟨[1,2,1,1],5,4,[4,1,2],2⟩) (one ⟨[1,2,1,2],5,3,[4,4],2⟩))
  (cat (one ⟨[1,2,1,3],5,5,[4,2,1,1],1⟩) (cat (one ⟨[1,2,1,4],5,5,[4,2,2,1],1⟩) (one
  ⟨[1,2,1,5],5,5,[4,2,3,1],1⟩))))) (cat (one ⟨[1,2,2],4,2,[6],2⟩) (cat (cat (one
  ⟨[1,2,2,1],5,3,[6,2],2⟩) (one ⟨[1,2,2,2],5,2,[6],2⟩)) (cat (one ⟨[1,2,2,3],5,4,[6,1,1],1⟩) (cat
  (one ⟨[1,2,2,4],5,4,[6,2,1],1⟩) (one ⟨[1,2,2,5],5,4,[6,3,1],1⟩)))))) (cat (cat (one
  ⟨[1,2,3],4,4,[5,1,1],1⟩) (one ⟨[1,2,3,1],5,4,[5,1,3],2⟩)) (cat (cat (one ⟨[1,2,4],4,4,[5,2,1],1⟩)
  (one ⟨[1,2,4,1],5,4,[5,2,3],2⟩)) (cat (one ⟨[1,2,5],4,4,[5,3,1],1⟩) (one
  ⟨[1,2,5,1],5,4,[5,3,3],2⟩))))))) (cat (cat (one ⟨[1,3],3,4,[3,1,1],1⟩) (cat (one
  ⟨[1,3,1],4,4,[3,1,3],2⟩) (cat (one ⟨[1,3,1,1],5,5,[3,1,2,2],2⟩) (one ⟨[1,3,1,2],5,4,[3,1,5],2⟩))))
  (cat (cat (one ⟨[1,4],3,4,[3,2,1],1⟩) (cat (one ⟨[1,4,1],4,4,[3,2,3],2⟩) (cat (one
  ⟨[1,4,1,1],5,5,[3,2,2,2],2⟩) (one ⟨[1,4,1,2],5,4,[3,2,5],2⟩)))) (cat (one ⟨[1,5],3,4,[3,3,1],1⟩)
  (cat (one ⟨[1,5,1],4,4,[3,3,3],2⟩) (cat (one ⟨[1,5,1,1],5,5,[3,3,2,2],2⟩) (one
  ⟨[1,5,1,2],5,4,[3,3,5],2⟩)))))))) (cat (one ⟨[2],2,4,[1,1,1],1⟩) (cat (one ⟨[2,1],3,4,[1,1,3],2⟩)
  (cat (cat (one ⟨[2,1,1],4,5,[1,1,2,2],2⟩) (one ⟨[2,1,1,2],5,5,[1,1,2,4],2⟩)) (cat (one
  ⟨[2,1,2],4,4,[1,1,5],2⟩) (cat (one ⟨[2,1,2,1],5,5,[1,1,4,2],2⟩) (one
  ⟨[2,1,2,2],5,4,[1,1,6],2⟩))))))) (cat (cat (one ⟨[3],2,4,[1,2,1],1⟩) (cat (one
  ⟨[3,1],3,4,[1,2,3],2⟩) (cat (cat (one ⟨[3,1,1],4,5,[1,2,2,2],2⟩) (one
  ⟨[3,1,1,2],5,5,[1,2,2,4],2⟩)) (cat (one ⟨[3,1,2],4,4,[1,2,5],2⟩) (cat (one
  ⟨[3,1,2,1],5,5,[1,2,4,2],2⟩) (one ⟨[3,1,2,2],5,4,[1,2,6],2⟩)))))) (cat (cat (one
  ⟨[4],2,4,[1,3,1],1⟩) (cat (one ⟨[4,1],3,4,[1,3,3],2⟩) (cat (cat (one ⟨[4,1,1],4,5,[1,3,2,2],2⟩)
  (one ⟨[4,1,1,2],5,5,[1,3,2,4],2⟩)) (cat (one ⟨[4,1,2],4,4,[1,3,5],2⟩) (cat (one
  ⟨[4,1,2,1],5,5,[1,3,4,2],2⟩) (one ⟨[4,1,2,2],5,4,[1,3,6],2⟩)))))) (cat (one ⟨[5],2,4,[1,4,1],1⟩)
  (cat (one ⟨[5,1],3,4,[1,4,3],2⟩) (cat (cat (one ⟨[5,1,1],4,5,[1,4,2,2],2⟩) (one
  ⟨[5,1,1,2],5,5,[1,4,2,4],2⟩)) (cat (one ⟨[5,1,2],4,4,[1,4,5],2⟩) (cat (one
  ⟨[5,1,2,1],5,5,[1,4,4,2],2⟩) (one ⟨[5,1,2,2],5,4,[1,4,6],2⟩)))))))))

private theorem b2Ups6_eq : (b2EnumChunks6 4).filterMap (b2MakeUpInfo 6 6) = b2Ups6Lit := by rfl

/-- Single-pass chunk-factored rank-decrease verifier for Base-`2` Forward `s₂(x) ≤ 6, C = 6`. -/
private def checkB2Bot (ups : BTree B2UpInfo) (c : List ℕ) : Bool :=
  match b2MakeBotInfo 6 6 c with
  | none => true
  | some b =>
    (if b.isOne then true
     else decide (b2Tree6.get (key2 b.out0) < b2Tree6.get (key2 b.gaps))) &&
    (if 4 < b.pop0 then true
     else ups.all fun u =>
       if 6 < b.w + u.w || 6 < b.pop0 + u.pop1 then true
       else
         let rSrc := b2Tree6.get (key2 (b.gaps ++ 6 :: u.gaps))
         checkRange (6 - b.delta0) 6 fun ng =>
           decide (b2Tree6.get (key2 (b.out0 ++ ng :: u.out1)) < rSrc)) &&
    (if 2 < b.pop0 then true
     else ups.all fun u1 =>
       if 6 < b.w + u1.w || 4 < b.pop0 + u1.pop1 then true
       else ups.all fun u2 =>
         if 6 < b.w + u1.w + u2.w || 6 < b.pop0 + u1.pop1 + u2.pop1 then true
         else
           let rSrc := b2Tree6.get (key2 (b.gaps ++ 6 :: u1.gaps ++ 6 :: u2.gaps))
           checkRange (6 - b.delta0) 6 fun ng1 =>
             checkRange (6 - u1.delta1) 6 fun ng2 =>
               decide (b2Tree6.get (key2 (b.out0 ++ ng1 :: u1.out1 ++ ng2 :: u2.out1)) < rSrc))

private theorem checkB2_0_ok : checkB2Bot b2Ups6Lit [] = true := by decide
private theorem checkB2_1_ok : ((b2EnumChunks6 4).map (1 :: ·)).all (checkB2Bot b2Ups6Lit) = true := by decide
private theorem checkB2_2_ok : ((b2EnumChunks6 4).map (2 :: ·)).all (checkB2Bot b2Ups6Lit) = true := by decide
private theorem checkB2_3_ok : ((b2EnumChunks6 4).map (3 :: ·)).all (checkB2Bot b2Ups6Lit) = true := by decide
private theorem checkB2_4_ok : ((b2EnumChunks6 4).map (4 :: ·)).all (checkB2Bot b2Ups6Lit) = true := by decide
private theorem checkB2_5_ok : ((b2EnumChunks6 4).map (5 :: ·)).all (checkB2Bot b2Ups6Lit) = true := by decide
private theorem b2Tree6_maxLe_ok : b2Tree6.maxLe 29 = true := by decide

private theorem b2Enum6_5_eq :
    b2EnumChunks6 5 =
      .cat (.one [])
        (.cat (.cat ((b2EnumChunks6 4).map (1 :: ·)) ((b2EnumChunks6 4).map (2 :: ·)))
              (.cat ((b2EnumChunks6 4).map (3 :: ·))
                    (.cat ((b2EnumChunks6 4).map (4 :: ·)) ((b2EnumChunks6 4).map (5 :: ·))))) := rfl

private theorem checkB2_all_ok : (b2EnumChunks6 5).all (checkB2Bot b2Ups6Lit) = true := by
  rw [b2Enum6_5_eq]
  simp only [BTree.all, checkB2_0_ok, checkB2_1_ok, checkB2_2_ok,
    checkB2_3_ok, checkB2_4_ok, checkB2_5_ok, Bool.and_self]

/-- **One-Step Strict Rank-Decrease Theorem for Base-`2` `s₂(x) ≤ 6, C = 6`**:
for EVERY odd `x > 1` realizing `s` (`∀ g ∈ s, 1 ≤ g ∧ g ≤ 6`, `s.length + 1 ≤ 6`),
if `1 < syracuseStep x` and `w12Popcount (syracuseStep x) ≤ 6`, then there exists `s'` realizing
`syracuseStep x` with **`b2Tree6.get (key2 s') < b2Tree6.get (key2 s)`**! -/
private theorem base2_s2_le_six_step_rank_lt {s : List ℕ} {x : ℕ}
    (hs : ∀ g ∈ s, 1 ≤ g ∧ g ≤ 6) (hlen : s.length + 1 ≤ 6)
    (hreal : B2Realizes 6 s x)
    (hgt1 : 1 < syracuseStep x) (hpop : w12Popcount (syracuseStep x) ≤ 6) :
    ∃ s', B2Realizes 6 s' (syracuseStep x) ∧ (∀ g ∈ s', 1 ≤ g ∧ g ≤ 6) ∧
      s'.length + 1 ≤ 6 ∧ b2Tree6.get (key2 s') < b2Tree6.get (key2 s) := by
  set ups := (b2EnumChunks6 4).filterMap (b2MakeUpInfo 6 6)
  have hsp0 := b2SplitFirst_spec hs
  dsimp only at hsp0
  cases h0 : (b2SplitFirst 6 s).2 with
  | none =>
    rw [h0] at hsp0
    set c₀ := (b2SplitFirst 6 s).1
    have hs_eq : s = c₀ := hsp0.2
    rw [hs_eq] at hreal hlen
    have hx_eq : x = b2ChunkVal c₀ := b2Realizes_no_cap hsp0.1 hreal
    have hcb := BTree.all_sound checkB2_all_ok (b2EnumChunks6_complete (by omega) hsp0.1)
    unfold checkB2Bot at hcb
    have hp0 : w12Popcount (syracuseStep (b2ChunkVal c₀)) ≤ 6 := by rwa [← hx_eq]
    have hbot : b2MakeBotInfo 6 6 c₀ = some
        ⟨c₀, c₀.length + 1, w12Popcount (syracuseStep (b2ChunkVal c₀)),
          b2GapsOf 6 (syracuseStep (b2ChunkVal c₀)),
          w12TopBit (3 * b2ChunkVal c₀ + 1) - c₀.sum,
          decide (syracuseStep (b2ChunkVal c₀) = 1)⟩ := by
      unfold b2MakeBotInfo; simp [hp0]
    rw [hbot] at hcb
    simp only [Bool.and_eq_true] at hcb
    have h1 := hcb.1.1
    have hne1 : syracuseStep (b2ChunkVal c₀) ≠ 1 := by rw [← hx_eq]; omega
    simp only [hne1, decide_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h1
    obtain ⟨hr', hg'⟩ := b2GapsOf_sound (C := 6) (by decide) (syracuseStep_pos x) (syracuseStep_mod_two x)
    rw [← hx_eq] at h1
    have hlen' : (b2GapsOf 6 (syracuseStep x)).length + 1 ≤ 6 := by
      have := (b2Realizes_props hr').2.2.1; omega
    exact ⟨b2GapsOf 6 (syracuseStep x), hr', hg', hlen', by rwa [hs_eq]⟩
  | some r1 =>
    rw [h0] at hsp0
    set c₀ := (b2SplitFirst 6 s).1
    obtain ⟨hs_eq, hr1_valid⟩ := hsp0.2
    rw [hs_eq] at hreal hlen
    obtain ⟨hδ0, y1, hy1, hpop_eq1, hcat1⟩ := b2_syr_carry_isolation (by decide) hsp0.1 hreal
    have hsp1 := b2SplitFirst_spec hr1_valid
    dsimp only at hsp1
    cases h1 : (b2SplitFirst 6 r1).2 with
    | none =>
      rw [h1] at hsp1
      set c₁ := (b2SplitFirst 6 r1).1
      have hr1_eq : r1 = c₁ := hsp1.2
      rw [hr1_eq] at hy1 hlen
      have hy1_eq : y1 = b2ChunkVal c₁ := b2Realizes_no_cap hsp1.1 hy1
      have hp1_ge2 : 2 ≤ w12Popcount (3 * b2ChunkVal c₁) :=
        w12Popcount_three_mul_ge_two (b2ChunkVal_pos c₁)
      have hp0_ge1 : 1 ≤ w12Popcount (syracuseStep (b2ChunkVal c₀)) :=
        w12Popcount_pos (syracuseStep_pos _)
      rw [hy1_eq] at hpop_eq1
      have hc0_len : c₀.length + 1 + (c₁.length + 1) ≤ 6 := by
        simp only [List.length_append, List.length_cons] at hlen; omega
      have hcb := BTree.all_sound checkB2_all_ok (b2EnumChunks6_complete (by omega) hsp0.1)
      unfold checkB2Bot at hcb
      have hbot : b2MakeBotInfo 6 6 c₀ = some
          ⟨c₀, c₀.length + 1, w12Popcount (syracuseStep (b2ChunkVal c₀)),
            b2GapsOf 6 (syracuseStep (b2ChunkVal c₀)),
            w12TopBit (3 * b2ChunkVal c₀ + 1) - c₀.sum,
            decide (syracuseStep (b2ChunkVal c₀) = 1)⟩ := by
        unfold b2MakeBotInfo; simp [show w12Popcount (syracuseStep (b2ChunkVal c₀)) ≤ 6 by omega]
      rw [hbot, ← b2Ups6_eq] at hcb
      simp only [Bool.and_eq_true] at hcb
      have h2 := hcb.1.2
      simp only [show ¬ 4 < w12Popcount (syracuseStep (b2ChunkVal c₀)) by omega, ↓reduceIte] at h2
      have hu_mem : ups.Mem ⟨c₁, c₁.length + 1, w12Popcount (3 * b2ChunkVal c₁),
          b2GapsOf 6 (3 * b2ChunkVal c₁), w12TopBit (3 * b2ChunkVal c₁) - c₁.sum⟩ := by
        refine BTree.mem_filterMap (b2EnumChunks6_complete (by omega) hsp1.1) ?_
        unfold b2MakeUpInfo
        simp [show c₁.length + 1 < 6 by omega, show w12Popcount (3 * b2ChunkVal c₁) < 6 by omega]
      have h2u := BTree.all_sound h2 hu_mem
      have hnot_skip : (decide (6 < c₀.length + 1 + (c₁.length + 1)) ||
          decide (6 < w12Popcount (syracuseStep (b2ChunkVal c₀)) + w12Popcount (3 * b2ChunkVal c₁))) = false := by
        simp [show ¬ 6 < c₀.length + 1 + (c₁.length + 1) by omega,
              show ¬ 6 < w12Popcount (syracuseStep (b2ChunkVal c₀)) + w12Popcount (3 * b2ChunkVal c₁) by omega]
      simp only [hnot_skip, Bool.false_eq_true, ↓reduceIte] at h2u
      obtain ⟨h3r1, h3g1⟩ := b2GapsOf_sound (C := 6) (by decide)
        (show 0 < 3 * b2ChunkVal c₁ by have := b2ChunkVal_pos c₁; omega)
        (by have := b2ChunkVal_odd c₁ (fun g hg => (hsp1.1 g hg).1); omega)
      have h3r1_y : B2Realizes 6 (b2GapsOf 6 (3 * b2ChunkVal c₁)) (3 * y1) := by rw [hy1_eq]; exact h3r1
      obtain ⟨ng, hng_lo, hng_hi, hreal'⟩ := hcat1 (b2GapsOf 6 (3 * b2ChunkVal c₁)) h3r1_y
      have hrank := checkRange_sound h2u hng_lo hng_hi
      rw [decide_eq_true_eq] at hrank
      have hg0 := (b2GapsOf_sound (C := 6) (by decide) (syracuseStep_pos _) (syracuseStep_mod_two (b2ChunkVal c₀))).2
      have hvalid' : ∀ g ∈ b2GapsOf 6 (syracuseStep (b2ChunkVal c₀)) ++ ng :: b2GapsOf 6 (3 * b2ChunkVal c₁),
          1 ≤ g ∧ g ≤ 6 := by
        intro g hg
        rcases List.mem_append.mp hg with h | h
        · exact hg0 g h
        · rcases List.mem_cons.mp h with rfl | h
          · omega
          · exact h3g1 g h
      have hlen' : (b2GapsOf 6 (syracuseStep (b2ChunkVal c₀)) ++ ng :: b2GapsOf 6 (3 * b2ChunkVal c₁)).length + 1 ≤ 6 := by
        have := (b2Realizes_props hreal').2.2.1; omega
      exact ⟨_, hreal', hvalid', hlen', by rwa [hs_eq, hr1_eq]⟩
    | some r2 =>
      rw [h1] at hsp1
      set c₁ := (b2SplitFirst 6 r1).1
      obtain ⟨hr1_eq, hr2_valid⟩ := hsp1.2
      rw [hr1_eq] at hy1 hlen
      obtain ⟨hδ1, y2, hy2, hpop_eq2, hcat2⟩ := b2_mul3_carry_isolation (by decide) hsp1.1 hy1
      have hsp2 := b2SplitFirst_spec hr2_valid
      dsimp only at hsp2
      cases h2 : (b2SplitFirst 6 r2).2 with
      | none =>
        rw [h2] at hsp2
        set c₂ := (b2SplitFirst 6 r2).1
        have hr2_eq : r2 = c₂ := hsp2.2
        rw [hr2_eq] at hy2 hlen
        have hy2_eq : y2 = b2ChunkVal c₂ := b2Realizes_no_cap hsp2.1 hy2
        rw [hy2_eq] at hpop_eq2
        have hp0_ge1 : 1 ≤ w12Popcount (syracuseStep (b2ChunkVal c₀)) :=
          w12Popcount_pos (syracuseStep_pos _)
        have hp1_ge2 : 2 ≤ w12Popcount (3 * b2ChunkVal c₁) :=
          w12Popcount_three_mul_ge_two (b2ChunkVal_pos c₁)
        have hp2_ge2 : 2 ≤ w12Popcount (3 * b2ChunkVal c₂) :=
          w12Popcount_three_mul_ge_two (b2ChunkVal_pos c₂)
        have hlen_tot : c₀.length + 1 + (c₁.length + 1) + (c₂.length + 1) ≤ 6 := by
          simp only [List.length_append, List.length_cons] at hlen; omega
        have hcb := BTree.all_sound checkB2_all_ok (b2EnumChunks6_complete (by omega) hsp0.1)
        unfold checkB2Bot at hcb
        have hbot : b2MakeBotInfo 6 6 c₀ = some
            ⟨c₀, c₀.length + 1, w12Popcount (syracuseStep (b2ChunkVal c₀)),
              b2GapsOf 6 (syracuseStep (b2ChunkVal c₀)),
              w12TopBit (3 * b2ChunkVal c₀ + 1) - c₀.sum,
              decide (syracuseStep (b2ChunkVal c₀) = 1)⟩ := by
          unfold b2MakeBotInfo; simp [show w12Popcount (syracuseStep (b2ChunkVal c₀)) ≤ 6 by omega]
        rw [hbot, ← b2Ups6_eq] at hcb
        simp only [Bool.and_eq_true] at hcb
        have h3b := hcb.2
        simp only [show ¬ 2 < w12Popcount (syracuseStep (b2ChunkVal c₀)) by omega, ↓reduceIte] at h3b
        have hu1_mem : ups.Mem ⟨c₁, c₁.length + 1, w12Popcount (3 * b2ChunkVal c₁),
            b2GapsOf 6 (3 * b2ChunkVal c₁), w12TopBit (3 * b2ChunkVal c₁) - c₁.sum⟩ := by
          refine BTree.mem_filterMap (b2EnumChunks6_complete (by omega) hsp1.1) ?_
          unfold b2MakeUpInfo
          simp [show c₁.length + 1 < 6 by omega, show w12Popcount (3 * b2ChunkVal c₁) < 6 by omega]
        have hu2_mem : ups.Mem ⟨c₂, c₂.length + 1, w12Popcount (3 * b2ChunkVal c₂),
            b2GapsOf 6 (3 * b2ChunkVal c₂), w12TopBit (3 * b2ChunkVal c₂) - c₂.sum⟩ := by
          refine BTree.mem_filterMap (b2EnumChunks6_complete (by omega) hsp2.1) ?_
          unfold b2MakeUpInfo
          simp [show c₂.length + 1 < 6 by omega, show w12Popcount (3 * b2ChunkVal c₂) < 6 by omega]
        have h3u1 := BTree.all_sound h3b hu1_mem
        have hskip1 : (decide (6 < c₀.length + 1 + (c₁.length + 1)) ||
            decide (4 < w12Popcount (syracuseStep (b2ChunkVal c₀)) + w12Popcount (3 * b2ChunkVal c₁))) = false := by
          simp [show ¬ 6 < c₀.length + 1 + (c₁.length + 1) by omega,
                show ¬ 4 < w12Popcount (syracuseStep (b2ChunkVal c₀)) + w12Popcount (3 * b2ChunkVal c₁) by omega]
        simp only [hskip1, Bool.false_eq_true, ↓reduceIte] at h3u1
        have h3u2 := BTree.all_sound h3u1 hu2_mem
        have hskip2 : (decide (6 < c₀.length + 1 + (c₁.length + 1) + (c₂.length + 1)) ||
            decide (6 < w12Popcount (syracuseStep (b2ChunkVal c₀)) + w12Popcount (3 * b2ChunkVal c₁) +
              w12Popcount (3 * b2ChunkVal c₂))) = false := by
          simp [show ¬ 6 < c₀.length + 1 + (c₁.length + 1) + (c₂.length + 1) by omega,
                show ¬ 6 < w12Popcount (syracuseStep (b2ChunkVal c₀)) + w12Popcount (3 * b2ChunkVal c₁) +
                  w12Popcount (3 * b2ChunkVal c₂) by omega]
        simp only [hskip2, Bool.false_eq_true, ↓reduceIte] at h3u2
        obtain ⟨h3r2, h3g2⟩ := b2GapsOf_sound (C := 6) (by decide)
          (show 0 < 3 * b2ChunkVal c₂ by have := b2ChunkVal_pos c₂; omega)
          (by have := b2ChunkVal_odd c₂ (fun g hg => (hsp2.1 g hg).1); omega)
        have h3r2_y : B2Realizes 6 (b2GapsOf 6 (3 * b2ChunkVal c₂)) (3 * y2) := by rw [hy2_eq]; exact h3r2
        obtain ⟨ng2, hng2_lo, hng2_hi, hreal_mid⟩ := hcat2 (b2GapsOf 6 (3 * b2ChunkVal c₂)) h3r2_y
        obtain ⟨ng1, hng1_lo, hng1_hi, hreal'⟩ := hcat1 _ hreal_mid
        have hrank1 := checkRange_sound h3u2 hng1_lo hng1_hi
        have hrank2 := checkRange_sound hrank1 hng2_lo hng2_hi
        rw [decide_eq_true_eq] at hrank2
        have hg0 := (b2GapsOf_sound (C := 6) (by decide) (syracuseStep_pos _) (syracuseStep_mod_two (b2ChunkVal c₀))).2
        have hg1 := (b2GapsOf_sound (C := 6) (by decide)
          (show 0 < 3 * b2ChunkVal c₁ by have := b2ChunkVal_pos c₁; omega)
          (by have := b2ChunkVal_odd c₁ (fun g hg => (hsp1.1 g hg).1); omega)).2
        have hassoc_src : c₀ ++ 6 :: (c₁ ++ 6 :: c₂) = c₀ ++ 6 :: c₁ ++ 6 :: c₂ := by simp [List.append_assoc]
        have hassoc_dst : b2GapsOf 6 (syracuseStep (b2ChunkVal c₀)) ++
            ng1 :: (b2GapsOf 6 (3 * b2ChunkVal c₁) ++ ng2 :: b2GapsOf 6 (3 * b2ChunkVal c₂)) =
            b2GapsOf 6 (syracuseStep (b2ChunkVal c₀)) ++
            ng1 :: b2GapsOf 6 (3 * b2ChunkVal c₁) ++ ng2 :: b2GapsOf 6 (3 * b2ChunkVal c₂) := by
          simp [List.append_assoc]
        have hvalid' : ∀ g ∈ b2GapsOf 6 (syracuseStep (b2ChunkVal c₀)) ++
            ng1 :: (b2GapsOf 6 (3 * b2ChunkVal c₁) ++ ng2 :: b2GapsOf 6 (3 * b2ChunkVal c₂)),
            1 ≤ g ∧ g ≤ 6 := by
          intro g hg
          rcases List.mem_append.mp hg with h | h
          · exact hg0 g h
          · rcases List.mem_cons.mp h with rfl | h
            · omega
            · rcases List.mem_append.mp h with h | h
              · exact hg1 g h
              · rcases List.mem_cons.mp h with rfl | h
                · omega
                · exact h3g2 g h
        have hlen' : (b2GapsOf 6 (syracuseStep (b2ChunkVal c₀)) ++
            ng1 :: (b2GapsOf 6 (3 * b2ChunkVal c₁) ++ ng2 :: b2GapsOf 6 (3 * b2ChunkVal c₂))).length + 1 ≤ 6 := by
          have := (b2Realizes_props hreal').2.2.1; omega
        rw [← hassoc_dst, ← hassoc_src] at hrank2
        exact ⟨_, hreal', hvalid', hlen', by rwa [hs_eq, hr1_eq, hr2_eq]⟩
      | some r3 =>
        rw [h2] at hsp2
        set c₂ := (b2SplitFirst 6 r2).1
        obtain ⟨hr2_eq, _⟩ := hsp2.2
        rw [hr2_eq] at hy2
        obtain ⟨_, y3, hy3, hpop_eq3, _⟩ := b2_mul3_carry_isolation (by decide) hsp2.1 hy2
        have hp0 : 1 ≤ w12Popcount (syracuseStep (b2ChunkVal c₀)) := w12Popcount_pos (syracuseStep_pos _)
        have hp1 : 2 ≤ w12Popcount (3 * b2ChunkVal c₁) := w12Popcount_three_mul_ge_two (b2ChunkVal_pos c₁)
        have hp2 : 2 ≤ w12Popcount (3 * b2ChunkVal c₂) := w12Popcount_three_mul_ge_two (b2ChunkVal_pos c₂)
        have hp3 : 2 ≤ w12Popcount (3 * y3) := w12Popcount_three_mul_ge_two (b2Realizes_props hy3).2.1
        omega

/-- **Base-`2` `s₂(x) ≤ 6` Global All-Orbit Escape (`≤ 30` Consecutive Odd Steps, ZERO `2^{71}`,
ZERO Sieves, ARBITRARY `v_j ≥ 1`!)**:
NO odd `3x + 1` orbit (periodic OR divergent!) can stay in `{x > 1 : w12Popcount x ≤ 6}` for `30`
consecutive odd steps (`∃ i ≤ 30, syracuseIter i x = 1 ∨ 7 ≤ w12Popcount (syracuseIter i x)`). -/
theorem base2_popcount_le_six_global_all_orbit_escape {x : ℕ} (hodd : x % 2 = 1) (hgt : 1 < x) :
    ∃ i ≤ 30, syracuseIter i x = 1 ∨ 7 ≤ w12Popcount (syracuseIter i x) := by
  have hmax : ∀ k, b2Tree6.get k ≤ 29 := RankBst.get_le_of_maxLe b2Tree6_maxLe_ok
  have hind : ∀ n x s, 1 < x → x % 2 = 1 → B2Realizes 6 s x →
      (∀ g ∈ s, 1 ≤ g ∧ g ≤ 6) → s.length + 1 ≤ 6 →
      (∀ i ≤ n, 1 < syracuseIter i x ∧ w12Popcount (syracuseIter i x) ≤ 6) →
      n ≤ b2Tree6.get (key2 s) := by
    intro n; induction n with
    | zero => intro _ _ _ _ _ _ _ _; exact Nat.zero_le _
    | succ n ih =>
      intro x s _ _ hreal hs hlen hstay
      have h1 := hstay 1 (by omega)
      rw [show syracuseIter 1 x = syracuseStep x by rfl] at h1
      obtain ⟨s', hr', hg', hl', hlt⟩ := base2_s2_le_six_step_rank_lt hs hlen hreal h1.1 h1.2
      have hstay' : ∀ i ≤ n, 1 < syracuseIter i (syracuseStep x) ∧
          w12Popcount (syracuseIter i (syracuseStep x)) ≤ 6 := by
        intro i hi; rw [← syracuseIter_succ]; exact hstay (i + 1) (by omega)
      have hle := ih (syracuseStep x) s' h1.1 (syracuseStep_mod_two x) hr' hg' hl' hstay'
      omega
  by_contra hnone
  push Not at hnone
  have hstay : ∀ i ≤ 30, 1 < syracuseIter i x ∧ w12Popcount (syracuseIter i x) ≤ 6 := by
    intro i hi
    obtain ⟨hne1, hlt7⟩ := hnone i hi
    have hodd_i := syracuseIter_mod_two hodd i
    exact ⟨by omega, by omega⟩
  obtain ⟨hr0, hg0⟩ := b2GapsOf_sound (C := 6) (by decide) (by omega) hodd
  have hlen0 : (b2GapsOf 6 x).length + 1 ≤ 6 := by
    have h1 := (b2Realizes_props hr0).2.2.1
    have h2 := (hstay 0 (by omega)).2
    rw [syracuseIter_zero] at h2; omega
  have h30 := hind 30 x (b2GapsOf 6 x) hgt hodd hr0 hg0 hlen0 hstay
  have h29 := hmax (key2 (b2GapsOf 6 x))
  omega

/-- **ALL-`K` Cycle Max-Popcount Rigidity (`∀ K ≥ 1`, ARBITRARY `v_j ≥ 1`, ZERO `2^{71}`, ZERO Sieves!)**:
EVERY nontrivial `3x + 1` cycle (`∀ K ≥ 1`) contains an element with `7 ≤ w12Popcount (syracuseIter j n₀)`! -/
theorem base2_all_K_cycle_max_popcount_ge_seven {K n₀ : ℕ}
    (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hK : 0 < K) (hcyc : syracuseIter K n₀ = n₀) :
    ∃ j < K, 7 ≤ w12Popcount (syracuseIter j n₀) := by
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
    have hstep1 : ∀ t, syracuseIter t 1 = 1 := by
      intro t; induction t with
      | zero => rfl
      | succ t ih => rw [syracuseIter_succ', ih]; decide
    have hj_odd := syracuseIter_mod_two hodd j
    by_contra hle
    have hj1 : syracuseIter j n₀ = 1 := by omega
    have hback : syracuseIter (K - j % K) (syracuseIter (j % K) n₀) = n₀ := by
      rw [← syracuseIter_add, Nat.sub_add_cancel (le_of_lt (Nat.mod_lt j hK)), hcyc]
    rw [hmod j, hj1, hstep1] at hback; omega
  obtain ⟨i, _, hi⟩ := base2_popcount_le_six_global_all_orbit_escape hodd hgt
  rcases hi with h1 | h7
  · exact False.elim (by have := hgt_all i; omega)
  · exact ⟨i % K, Nat.mod_lt i hK, by rw [hmod]; exact h7⟩

end BaseTwoForwardDAG

/-! ## §2. Base-`3` Backward Carry-Isolation Soundness & Dual Strict-DAGs (`s₃ ≤ 5, v ≤ 6` & `s₃ ≤ 7, v ≤ 4`) -/

section BaseThreeBackwardDAG

/-- Canonical `3`-free integer value of a ternary gap chunk `(d₀, ps)` (`d₀ ∈ {1, 2}`). -/
def b3ChunkVal (d₀ : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => d₀
  | (g, d₁) :: rest => d₀ + 3 ^ g * b3ChunkVal d₁ rest

/-- Top trit offset `∑ g` of a ternary gap chunk. -/
def b3ChunkTop : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (g, _) :: rest => g + b3ChunkTop rest

/-- Digit sum `d₀ + ∑ d` of a ternary gap chunk. -/
def b3ChunkSum (d₀ : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => d₀
  | (_, d₁) :: rest => d₀ + b3ChunkSum d₁ rest

/-- Base-`11` injective key encoding `(d₀, ps)` (`d₀ ∈ {1, 2}`, each `(g, d)` with `g ∈ 1..5, d ∈ {1, 2}`). -/
def key3 (d₀ : ℕ) (ps : List (ℕ × ℕ)) : ℕ :=
  ps.foldl (fun acc gd => acc * 11 + ((gd.1 - 1) * 2 + gd.2)) d₀

/-- Inductive realization of a capped ternary gap state `(d₀, ps)` by an actual `3`-free integer `y`. -/
inductive B3Realizes (C : ℕ) : ℕ → List (ℕ × ℕ) → ℕ → Prop
  | single (d₀ : ℕ) (hd₀ : d₀ = 1 ∨ d₀ = 2) : B3Realizes C d₀ [] d₀
  | step (d₀ g d₁ : ℕ) (rest : List (ℕ × ℕ)) (g_real y : ℕ)
      (hd₀ : d₀ = 1 ∨ d₀ = 2)
      (hg_pos : 1 ≤ g_real)
      (hg_cap : min g_real C = g)
      (hrest : B3Realizes C d₁ rest y) :
      B3Realizes C d₀ ((g, d₁) :: rest) (d₀ + 3 ^ g_real * y)

theorem b3ChunkVal_pos {d₀ : ℕ} (hd : d₀ = 1 ∨ d₀ = 2) (ps : List (ℕ × ℕ)) :
    0 < b3ChunkVal d₀ ps := by
  cases ps with
  | nil => rcases hd with rfl | rfl <;> decide
  | cons p rest => simp [b3ChunkVal]; rcases hd with rfl | rfl <;> omega

theorem b3ChunkVal_mod_three {d₀ : ℕ} (hd : d₀ = 1 ∨ d₀ = 2) (ps : List (ℕ × ℕ))
    (hps : ∀ p ∈ ps, 1 ≤ p.1 ∧ (p.2 = 1 ∨ p.2 = 2)) :
    b3ChunkVal d₀ ps % 3 = d₀ := by
  cases ps with
  | nil => rcases hd with rfl | rfl <;> rfl
  | cons p rest =>
    rcases p with ⟨g, d₁⟩
    have hp := hps (g, d₁) (List.mem_cons_self ..)
    obtain ⟨g', rfl⟩ := Nat.exists_eq_add_of_le hp.1
    simp only [b3ChunkVal]
    rw [pow_add, pow_one, mul_assoc]
    rcases hd with rfl | rfl <;> omega

theorem b3ChunkVal_tritSum {d₀ : ℕ} (hd : d₀ = 1 ∨ d₀ = 2) (ps : List (ℕ × ℕ))
    (hps : ∀ p ∈ ps, 1 ≤ p.1 ∧ (p.2 = 1 ∨ p.2 = 2)) :
    w12TritSum (b3ChunkVal d₀ ps) = b3ChunkSum d₀ ps := by
  induction ps generalizing d₀ with
  | nil => rcases hd with rfl | rfl <;> rfl
  | cons p rest ih =>
    have hp := hps p (List.mem_cons_self ..)
    have hdlt : d₀ < 3 ^ p.1 := by
      have : 3 ≤ 3 ^ p.1 := by have := Nat.pow_le_pow_right (by decide : 0 < 3) hp.1; simpa using this
      rcases hd with rfl | rfl <;> omega
    simp only [b3ChunkVal, b3ChunkSum]
    rw [w12TritSum_add_mul_three_pow p.1 d₀ _ hdlt,
        ih hp.2 (fun q hq => hps q (List.mem_cons_of_mem p hq))]
    rcases hd with rfl | rfl <;> rfl

theorem b3ChunkVal_topTrit {d₀ : ℕ} (hd : d₀ = 1 ∨ d₀ = 2) (ps : List (ℕ × ℕ))
    (hps : ∀ p ∈ ps, 1 ≤ p.1 ∧ (p.2 = 1 ∨ p.2 = 2)) :
    w12TopTrit (b3ChunkVal d₀ ps) = b3ChunkTop ps := by
  induction ps generalizing d₀ with
  | nil => rcases hd with rfl | rfl <;> rfl
  | cons p rest ih =>
    have hp := hps p (List.mem_cons_self ..)
    have hdlt : d₀ < 3 ^ p.1 := by
      have : 3 ≤ 3 ^ p.1 := by have := Nat.pow_le_pow_right (by decide : 0 < 3) hp.1; simpa using this
      rcases hd with rfl | rfl <;> omega
    simp only [b3ChunkVal, b3ChunkTop]
    rw [w12TopTrit_add_mul_three_pow hdlt (b3ChunkVal_pos hp.2 rest),
        ih hp.2 (fun q hq => hps q (List.mem_cons_of_mem p hq))]

theorem b3Realizes_props {C d₀ : ℕ} {ps : List (ℕ × ℕ)} {y : ℕ} (h : B3Realizes C d₀ ps y) :
    (d₀ = 1 ∨ d₀ = 2) ∧ 0 < y ∧ y % 3 = d₀ ∧ w12TritSum y = b3ChunkSum d₀ ps ∧
    (∀ p ∈ ps, p.1 ≤ C ∧ (p.2 = 1 ∨ p.2 = 2)) := by
  induction h with
  | single d₀ hd₀ =>
    refine ⟨hd₀, ?_, ?_, ?_, fun _ hm => by simp at hm⟩
    · rcases hd₀ with rfl | rfl <;> decide
    · rcases hd₀ with rfl | rfl <;> rfl
    · rcases hd₀ with rfl | rfl <;> rfl
  | step d₀ g d₁ rest gr y hd₀ hgr hcap _ ih =>
    have hdlt : d₀ < 3 ^ gr := by
      have : 3 ≤ 3 ^ gr := by have := Nat.pow_le_pow_right (by decide : 0 < 3) hgr; simpa using this
      rcases hd₀ with rfl | rfl <;> omega
    obtain ⟨g', rfl⟩ := Nat.exists_eq_add_of_le hgr
    have hm3 : (d₀ + 3 ^ (1 + g') * y) % 3 = d₀ := by
      rw [pow_add, pow_one, mul_assoc]; rcases hd₀ with rfl | rfl <;> omega
    have hts : w12TritSum (d₀ + 3 ^ (1 + g') * y) = d₀ + b3ChunkSum d₁ rest := by
      rw [w12TritSum_add_mul_three_pow (1 + g') d₀ y hdlt, ih.2.2.2.1]
      rcases hd₀ with rfl | rfl <;> rfl
    refine ⟨hd₀, by rcases hd₀ with rfl | rfl <;> omega, hm3, by simpa [b3ChunkSum] using hts, ?_⟩
    intro p hp; rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨by rw [← hcap]; exact Nat.min_le_right _ _, ih.1⟩
    · exact ih.2.2.2.2 p hp

theorem b3Realizes_concat {C d₀ d₂ : ℕ} {p₁ p₂ : List (ℕ × ℕ)} {y₁ y₂ g_real : ℕ}
    (h₁ : B3Realizes C d₀ p₁ y₁) (h₂ : B3Realizes C d₂ p₂ y₂) (hg : 1 ≤ g_real) :
    B3Realizes C d₀ (p₁ ++ ((min g_real C, d₂) :: p₂)) (y₁ + 3 ^ (w12TopTrit y₁ + g_real) * y₂) := by
  induction h₁ with
  | single d₀ hd₀ =>
    have ht0 : w12TopTrit d₀ = 0 := w12TopTrit_lt_three (by rcases hd₀ with rfl | rfl <;> decide)
    simpa [ht0] using B3Realizes.step d₀ (min g_real C) d₂ p₂ g_real y₂ hd₀ hg rfl h₂
  | step d₀ g d₁ rest gr y hd₀ hgr hcap hrest ih =>
    have hdlt : d₀ < 3 ^ gr := by
      have : 3 ≤ 3 ^ gr := by have := Nat.pow_le_pow_right (by decide : 0 < 3) hgr; simpa using this
      rcases hd₀ with rfl | rfl <;> omega
    have hypos : 0 < y := (b3Realizes_props hrest).2.1
    rw [w12TopTrit_add_mul_three_pow hdlt hypos]
    have heq : d₀ + 3 ^ gr * y + 3 ^ (gr + w12TopTrit y + g_real) * y₂ =
        d₀ + 3 ^ gr * (y + 3 ^ (w12TopTrit y + g_real) * y₂) := by
      rw [show gr + w12TopTrit y + g_real = gr + (w12TopTrit y + g_real) by omega, pow_add]; ring
    rw [heq]
    exact B3Realizes.step d₀ g d₁ (rest ++ (min g_real C, d₂) :: p₂) gr _ hd₀ hgr hcap ih

/-- Fuel-bounded canonical Base-`3` ternary-gap extractor `b3GapsOf C m` for `m > 0, 3 ∤ m`. -/
def b3GapsOfAux (C : ℕ) : ℕ → ℕ → ℕ × List (ℕ × ℕ)
  | 0, m => (m % 3, [])
  | fuel + 1, m =>
    let d₀ := m % 3
    let rem := m - d₀
    if rem = 0 then (d₀, [])
    else
      let g := threeVal rem
      let y := stripThrees rem
      let res := b3GapsOfAux C fuel y
      (d₀, (min g C, res.1) :: res.2)

def b3GapsOf (C m : ℕ) : ℕ × List (ℕ × ℕ) := b3GapsOfAux C m m

private theorem b3GapsOfAux_eq {C f₁ f₂ m : ℕ} (h₁ : m ≤ f₁) (h₂ : m ≤ f₂) :
    b3GapsOfAux C f₁ m = b3GapsOfAux C f₂ m := by
  induction f₁ generalizing f₂ m with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0; cases f₂ <;> simp [b3GapsOfAux]
  | succ f₁ ih =>
    cases f₂ with
    | zero =>
      have hm0 : m = 0 := by omega
      subst hm0; simp [b3GapsOfAux]
    | succ f₂ =>
      simp only [b3GapsOfAux]; split_ifs with h0
      · rfl
      · have hmul := threeVal_mul_stripThrees (m - m % 3)
        have h3pos : 1 ≤ 3 ^ threeVal (m - m % 3) := Nat.one_le_pow _ 3 (by decide)
        have hyle : stripThrees (m - m % 3) ≤ m - m % 3 := by nlinarith
        have hlt : stripThrees (m - m % 3) < m := by
          have hrem_pos : 0 < m - m % 3 := by omega
          have hrem_d3 : (m - m % 3) % 3 = 0 := by omega
          have htv : 1 ≤ threeVal (m - m % 3) := threeVal_pos_of_dvd hrem_pos hrem_d3
          have h3ge : 3 ≤ 3 ^ threeVal (m - m % 3) := by
            have := Nat.pow_le_pow_right (by decide : 0 < 3) htv; simpa using this
          have := Nat.mul_le_mul_right (stripThrees (m - m % 3)) h3ge; omega
        have heq := ih (f₂ := f₂) (m := stripThrees (m - m % 3)) (by omega) (by omega)
        rw [heq]

theorem b3GapsOf_sound {C m : ℕ} (hC : 1 ≤ C) (hm_pos : 0 < m) (hm3 : m % 3 ≠ 0) :
    let res := b3GapsOf C m
    (res.1 = 1 ∨ res.1 = 2) ∧ B3Realizes C res.1 res.2 m ∧
    (∀ p ∈ res.2, 1 ≤ p.1 ∧ p.1 ≤ C ∧ (p.2 = 1 ∨ p.2 = 2)) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    dsimp only
    have hd0 : m % 3 = 1 ∨ m % 3 = 2 := by omega
    by_cases hrem : m - m % 3 = 0
    · have hmeq : m = m % 3 := by omega
      have hval : b3GapsOf C m = (m % 3, []) := by
        cases m with
        | zero => omega
        | succ k => unfold b3GapsOf; rw [b3GapsOfAux]; simp [hrem]
      rw [hval]
      refine ⟨hd0, ?_, fun _ hm => by simp at hm⟩
      conv_rhs => rw [hmeq]
      exact B3Realizes.single (m % 3) hd0
    · have hrem_pos : 0 < m - m % 3 := by omega
      have hrem_d3 : (m - m % 3) % 3 = 0 := by omega
      have htv : 1 ≤ threeVal (m - m % 3) := threeVal_pos_of_dvd hrem_pos hrem_d3
      have hmul := threeVal_mul_stripThrees (m - m % 3)
      have h3ge : 3 ≤ 3 ^ threeVal (m - m % 3) := by
        have := Nat.pow_le_pow_right (by decide : 0 < 3) htv; simpa using this
      have hy_pos : 0 < stripThrees (m - m % 3) := by
        by_contra h0; have : stripThrees (m - m % 3) = 0 := by omega
        rw [this, mul_zero] at hmul; omega
      have hy_lt : stripThrees (m - m % 3) < m := by
        have := Nat.mul_le_mul_right (stripThrees (m - m % 3)) h3ge; omega
      have hy3 : stripThrees (m - m % 3) % 3 ≠ 0 := stripThrees_mod_three_ne_zero hrem_pos
      have hstep : b3GapsOf C m =
          (m % 3, (min (threeVal (m - m % 3)) C, (b3GapsOf C (stripThrees (m - m % 3))).1) ::
            (b3GapsOf C (stripThrees (m - m % 3))).2) := by
        cases m with
        | zero => omega
        | succ k =>
          unfold b3GapsOf; rw [b3GapsOfAux]; simp only [hrem, ↓reduceIte]
          have heq := b3GapsOfAux_eq (C := C) (f₁ := k) (f₂ := stripThrees (k + 1 - (k + 1) % 3))
            (by omega) le_rfl
          rw [heq]
      obtain ⟨hd1, hry, hpy⟩ := ih (stripThrees (m - m % 3)) hy_lt hy_pos hy3
      rw [hstep]
      have hmeq : m = m % 3 + 3 ^ threeVal (m - m % 3) * stripThrees (m - m % 3) := by omega
      refine ⟨hd0, ?_, ?_⟩
      · conv_rhs => rw [hmeq]
        exact B3Realizes.step (m % 3) (min (threeVal (m - m % 3)) C) _ _ (threeVal (m - m % 3)) _
          hd0 htv rfl hry
      · intro p hp; rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨Nat.le_min.mpr ⟨htv, hC⟩, Nat.min_le_right _ _, hd1⟩
        · exact hpy p hp

/-- Split a Base-`3` gap state `(d₀, ps)` at the FIRST occurrence of `g = C`. -/
def b3SplitFirst (C : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ) × Option (ℕ × List (ℕ × ℕ))
  | [] => ([], none)
  | (g, d₁) :: rest =>
    if g = C then ([], some (d₁, rest))
    else
      let p := b3SplitFirst C rest
      ((g, d₁) :: p.1, p.2)

theorem b3SplitFirst_spec {C : ℕ} {ps : List (ℕ × ℕ)}
    (hps : ∀ p ∈ ps, 1 ≤ p.1 ∧ p.1 ≤ C ∧ (p.2 = 1 ∨ p.2 = 2)) :
    let res := b3SplitFirst C ps
    (∀ p ∈ res.1, 1 ≤ p.1 ∧ p.1 < C ∧ (p.2 = 1 ∨ p.2 = 2)) ∧
    (match res.2 with
      | none => ps = res.1
      | some (d₁, rest) => ps = res.1 ++ ((C, d₁) :: rest) ∧ (d₁ = 1 ∨ d₁ = 2) ∧
          ∀ p ∈ rest, 1 ≤ p.1 ∧ p.1 ≤ C ∧ (p.2 = 1 ∨ p.2 = 2)) := by
  induction ps with
  | nil => simp [b3SplitFirst]
  | cons q rest ih =>
    rcases q with ⟨g, d₁⟩
    have hq := hps (g, d₁) (List.mem_cons_self ..)
    have hrest := ih (fun x hx => hps x (List.mem_cons_of_mem _ hx))
    dsimp only at hrest ⊢
    unfold b3SplitFirst
    split_ifs with hC
    · subst hC
      exact ⟨fun _ hm => by simp at hm, rfl, hq.2.2, fun x hx => hps x (List.mem_cons_of_mem _ hx)⟩
    · refine ⟨?_, ?_⟩
      · intro x hx; rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨hq.1, by omega, hq.2.2⟩
        · exact hrest.1 x hx
      · cases h2 : (b3SplitFirst C rest).2 with
        | none =>
          rw [h2] at hrest; simp only at hrest ⊢; conv_lhs => rw [hrest.2]
        | some dr =>
          rcases dr with ⟨d₂, tl⟩
          rw [h2] at hrest; simp only at hrest ⊢
          exact ⟨by simp only [List.cons_append]; conv_lhs => rw [hrest.2.1], hrest.2.2.1, hrest.2.2.2⟩

theorem b3Realizes_no_cap {C d₀ : ℕ} {ps : List (ℕ × ℕ)} {y : ℕ}
    (hps : ∀ p ∈ ps, 1 ≤ p.1 ∧ p.1 < C ∧ (p.2 = 1 ∨ p.2 = 2)) (h : B3Realizes C d₀ ps y) :
    y = b3ChunkVal d₀ ps := by
  induction h with
  | single d₀ _ => rfl
  | step d₀ g d₁ rest gr y _ _ hcap _ ih =>
    have hp := hps (g, d₁) (List.mem_cons_self ..)
    have hge : gr = g := by omega
    rw [hge, b3ChunkVal, ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))]

theorem b3Realizes_split_cap {C d₀ d₁ : ℕ} {c rest : List (ℕ × ℕ)} {y : ℕ}
    (hc : ∀ p ∈ c, 1 ≤ p.1 ∧ p.1 < C ∧ (p.2 = 1 ∨ p.2 = 2))
    (h : B3Realizes C d₀ (c ++ (C, d₁) :: rest) y) :
    ∃ g_real ≥ C, ∃ z, B3Realizes C d₁ rest z ∧ y = b3ChunkVal d₀ c + 3 ^ (b3ChunkTop c + g_real) * z := by
  induction c generalizing d₀ y with
  | nil =>
    cases h with
    | step _ _ _ _ gr z _ _ hcap hrest =>
      have hgC : C ≤ gr := by omega
      exact ⟨gr, hgC, z, hrest, by simp [b3ChunkVal, b3ChunkTop]⟩
  | cons q tl ih =>
    rcases q with ⟨g, dm⟩
    cases h with
    | step _ _ _ _ gr z _ _ hcap hrest =>
      have hq := hc (g, dm) (List.mem_cons_self ..)
      have hge : gr = g := by omega
      obtain ⟨gr2, hgr2, w, hw, hy_eq⟩ := ih (fun u hu => hc u (List.mem_cons_of_mem _ hu)) hrest
      refine ⟨gr2, hgr2, w, hw, ?_⟩
      rw [hge, hy_eq, b3ChunkVal, b3ChunkTop, mul_add, ← mul_assoc, ← pow_add]
      ring_nf

/-- **Base-`3` Carry-Isolation Theorem for Upper Chunks (`2^v * y`)**:
given `1 ≤ v`, `2^v < 3^L`, `L + 1 ≤ C`, and `B3Realizes C d₀ (c ++ (C, d₁) :: rest) y`,
letting `A = b3ChunkVal d₀ c`, `δ = w12TopTrit (2^v * A) - b3ChunkTop c`:
1. `δ ≤ L`,
2. `∃ z, B3Realizes C d₁ rest z ∧ w12TritSum (2^v * y) = w12TritSum (2^v * A) + w12TritSum (2^v * z)`,
3. For ANY `(zd, zr)` with `B3Realizes C zd zr (2^v * z)`:
   `∃ ng, C - δ ≤ ng ∧ ng ≤ C ∧ B3Realizes C (b3GapsOf C (2^v * A)).1 ((b3GapsOf C (2^v * A)).2 ++ (ng, zd) :: zr) (2^v * y)`! -/
theorem b3_mul2pow_carry_isolation {C L v d₀ d₁ : ℕ} {c rest : List (ℕ × ℕ)} {y : ℕ}
    (h2v : 2 ^ v < 3 ^ L) (hCL : L + 1 ≤ C)
    (hd₀ : d₀ = 1 ∨ d₀ = 2) (hc : ∀ p ∈ c, 1 ≤ p.1 ∧ p.1 < C ∧ (p.2 = 1 ∨ p.2 = 2))
    (h : B3Realizes C d₀ (c ++ (C, d₁) :: rest) y) :
    let A := b3ChunkVal d₀ c
    let δ := w12TopTrit (2 ^ v * A) - b3ChunkTop c
    (δ ≤ L) ∧
    ∃ z, B3Realizes C d₁ rest z ∧
      w12TritSum (2 ^ v * y) = w12TritSum (2 ^ v * A) + w12TritSum (2 ^ v * z) ∧
      (∀ zd zr, B3Realizes C zd zr (2 ^ v * z) →
        ∃ ng, C - δ ≤ ng ∧ ng ≤ C ∧
          B3Realizes C (b3GapsOf C (2 ^ v * A)).1
            ((b3GapsOf C (2 ^ v * A)).2 ++ (ng, zd) :: zr) (2 ^ v * y)) := by
  dsimp only
  obtain ⟨gr, hgrC, z, hz, hy_eq⟩ := b3Realizes_split_cap hc h
  set A := b3ChunkVal d₀ c
  have hA_pos : 0 < A := b3ChunkVal_pos hd₀ c
  have hA_m3 : A % 3 ≠ 0 := by
    rw [b3ChunkVal_mod_three hd₀ c (fun p hp => ⟨(hc p hp).1, (hc p hp).2.2⟩)]
    rcases hd₀ with rfl | rfl <;> decide
  have htopA : w12TopTrit A = b3ChunkTop c :=
    b3ChunkVal_topTrit hd₀ c (fun p hp => ⟨(hc p hp).1, (hc p hp).2.2⟩)
  obtain ⟨hA_lo, hA_hi⟩ := w12TopTrit_bounds hA_pos
  rw [htopA] at hA_lo hA_hi
  have h2vA_pos : 0 < 2 ^ v * A := Nat.mul_pos (Nat.two_pow_pos v) hA_pos
  have h2vA_lo : 3 ^ b3ChunkTop c ≤ 2 ^ v * A := by
    have : 1 ≤ 2 ^ v := Nat.one_le_two_pow; nlinarith
  have h2vA_hi : 2 ^ v * A < 3 ^ (b3ChunkTop c + L + 1) := by
    calc 2 ^ v * A < 3 ^ L * 3 ^ (b3ChunkTop c + 1) :=
          Nat.mul_lt_mul'' h2v hA_hi
      _ = 3 ^ (b3ChunkTop c + L + 1) := by rw [← pow_add]; congr 1; omega
  obtain ⟨h2_lo, h2_hi⟩ := w12TopTrit_bounds h2vA_pos
  have htop_lo : b3ChunkTop c ≤ w12TopTrit (2 ^ v * A) := by
    by_contra hlt
    have : 3 ^ (w12TopTrit (2 ^ v * A) + 1) ≤ 3 ^ b3ChunkTop c :=
      Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)
    omega
  have htop_hi : w12TopTrit (2 ^ v * A) ≤ b3ChunkTop c + L := by
    by_contra hgt
    have : 3 ^ (b3ChunkTop c + L + 1) ≤ 3 ^ w12TopTrit (2 ^ v * A) :=
      Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)
    omega
  set δ := w12TopTrit (2 ^ v * A) - b3ChunkTop c
  have hδ : δ ≤ L := by omega
  have h2vA_lt : 2 ^ v * A < 3 ^ (b3ChunkTop c + gr) := by
    have : 3 ^ (b3ChunkTop c + L + 1) ≤ 3 ^ (b3ChunkTop c + gr) :=
      Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)
    omega
  have h2vy_eq : 2 ^ v * y = 2 ^ v * A + 3 ^ (b3ChunkTop c + gr) * (2 ^ v * z) := by
    rw [hy_eq]; ring
  have hts : w12TritSum (2 ^ v * y) = w12TritSum (2 ^ v * A) + w12TritSum (2 ^ v * z) := by
    rw [h2vy_eq]; exact w12TritSum_add_mul_three_pow _ _ _ h2vA_lt
  have h2v_m3 : 2 ^ v % 3 ≠ 0 := by
    have hall : ∀ t, 2 ^ t % 3 ≠ 0 := by
      intro t; induction t with | zero => decide | succ t ih => rw [pow_succ, Nat.mul_mod]; omega
    exact hall v
  have h2vA_m3 : (2 ^ v * A) % 3 ≠ 0 := by
    rw [Nat.mul_mod]
    have h1 : 2 ^ v % 3 = 1 ∨ 2 ^ v % 3 = 2 := by omega
    have h2 : A % 3 = 1 ∨ A % 3 = 2 := by omega
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> decide
  refine ⟨hδ, z, hz, hts, fun zd zr hzr => ?_⟩
  set g' := gr - δ
  have hg'_ge : C - δ ≤ g' := by omega
  have hg'_pos : 1 ≤ g' := by omega
  have hsum_eq : w12TopTrit (2 ^ v * A) + g' = b3ChunkTop c + gr := by omega
  have hA_real := (b3GapsOf_sound (C := C) (by omega) h2vA_pos h2vA_m3).2.1
  have hcat := b3Realizes_concat hA_real hzr hg'_pos
  rw [hsum_eq, ← h2vy_eq] at hcat
  exact ⟨min g' C, Nat.le_min.mpr ⟨hg'_ge, by omega⟩, Nat.min_le_right _ _, hcat⟩

/-- **Base-`3` Carry-Isolation Theorem for Bottom Chunk (`3 * x + 1 = 2^v * y`)**:
given `1 ≤ v`, `2^v < 3^L`, `L + 1 ≤ C`, `2^v * y = 3 * x + 1`, `x % 3 ≠ 0`, and
`B3Realizes C d₀ (c ++ (C, d₁) :: rest) y`, letting `A = b3ChunkVal d₀ c`, `x₀ = (2^v * A - 1) / 3`,
`δ = 1 + w12TopTrit x₀ - b3ChunkTop c`:
1. `3 * x₀ + 1 = 2 ^ v * A ∧ 0 < x₀ ∧ x₀ % 3 ≠ 0 ∧ δ ≤ L`,
2. `∃ z, B3Realizes C d₁ rest z ∧ w12TritSum x = w12TritSum x₀ + w12TritSum (2^v * z)`,
3. For ANY `(zd, zr)` with `B3Realizes C zd zr (2^v * z)`:
   `∃ ng, C - δ ≤ ng ∧ ng ≤ C ∧ B3Realizes C (b3GapsOf C x₀).1 ((b3GapsOf C x₀).2 ++ (ng, zd) :: zr) x`! -/
theorem b3_backstep_carry_isolation {C L v d₀ d₁ x : ℕ} {c rest : List (ℕ × ℕ)} {y : ℕ}
    (hv : 1 ≤ v) (h2v : 2 ^ v < 3 ^ L) (hCL : L + 1 ≤ C)
    (hd₀ : d₀ = 1 ∨ d₀ = 2) (hc : ∀ p ∈ c, 1 ≤ p.1 ∧ p.1 < C ∧ (p.2 = 1 ∨ p.2 = 2))
    (h : B3Realizes C d₀ (c ++ (C, d₁) :: rest) y)
    (hstep : 2 ^ v * y = 3 * x + 1) (hx3 : x % 3 ≠ 0) :
    let A := b3ChunkVal d₀ c
    let x₀ := (2 ^ v * A - 1) / 3
    let δ := 1 + w12TopTrit x₀ - b3ChunkTop c
    (3 * x₀ + 1 = 2 ^ v * A ∧ 0 < x₀ ∧ x₀ % 3 ≠ 0 ∧ δ ≤ L) ∧
    ∃ z, B3Realizes C d₁ rest z ∧
      w12TritSum x = w12TritSum x₀ + w12TritSum (2 ^ v * z) ∧
      (∀ zd zr, B3Realizes C zd zr (2 ^ v * z) →
        ∃ ng, C - δ ≤ ng ∧ ng ≤ C ∧
          B3Realizes C (b3GapsOf C x₀).1 ((b3GapsOf C x₀).2 ++ (ng, zd) :: zr) x) := by
  dsimp only
  obtain ⟨gr, hgrC, z, hz, hy_eq⟩ := b3Realizes_split_cap hc h
  set A := b3ChunkVal d₀ c
  have hA_pos : 0 < A := b3ChunkVal_pos hd₀ c
  have htopA : w12TopTrit A = b3ChunkTop c :=
    b3ChunkVal_topTrit hd₀ c (fun p hp => ⟨(hc p hp).1, (hc p hp).2.2⟩)
  obtain ⟨hA_lo, hA_hi⟩ := w12TopTrit_bounds hA_pos
  rw [htopA] at hA_lo hA_hi
  have h2v_ge2 : 2 ≤ 2 ^ v := by have := Nat.pow_le_pow_right (by decide : 0 < 2) hv; simpa using this
  have h2vA_ge2 : 2 ≤ 2 ^ v * A := by nlinarith
  have hL_pos : 1 ≤ L := by
    by_contra h0; have hL0 : L = 0 := by omega
    rw [hL0, pow_zero] at h2v; omega
  have hgr_ge2 : 2 ≤ b3ChunkTop c + gr := by omega
  have h3gr_dvd : 3 ∣ 3 ^ (b3ChunkTop c + gr) := by
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ b3ChunkTop c + gr by omega)
    rw [he, pow_add, pow_one]; exact ⟨3 ^ e, rfl⟩
  have h2vy : 2 ^ v * y = 2 ^ v * A + 3 ^ (b3ChunkTop c + gr) * (2 ^ v * z) := by rw [hy_eq]; ring
  have hdvd3_A : (2 ^ v * A - 1) % 3 = 0 := by
    obtain ⟨w, hw⟩ := h3gr_dvd
    have h1 := hstep; rw [h2vy, hw, mul_assoc] at h1; omega
  set x₀ := (2 ^ v * A - 1) / 3
  have hx0_eq : 3 * x₀ + 1 = 2 ^ v * A := by omega
  have hx0_pos : 0 < x₀ := by
    by_contra h0; have hx00 : x₀ = 0 := by omega
    rw [hx00] at hx0_eq; omega
  have hx_decomp : x = x₀ + 3 ^ (b3ChunkTop c + gr - 1) * (2 ^ v * z) := by
    have hpow : 3 ^ (b3ChunkTop c + gr) = 3 * 3 ^ (b3ChunkTop c + gr - 1) := by
      conv_lhs => rw [show b3ChunkTop c + gr = (b3ChunkTop c + gr - 1) + 1 by omega]
      rw [pow_succ']
    have h1 := hstep; rw [h2vy, hpow, ← hx0_eq, mul_assoc] at h1; omega
  have hx0_m3 : x₀ % 3 ≠ 0 := by
    have hpow2 : 3 ∣ 3 ^ (b3ChunkTop c + gr - 1) := by
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ b3ChunkTop c + gr - 1 by omega)
      rw [he, pow_add, pow_one]; exact ⟨3 ^ e, rfl⟩
    obtain ⟨w, hw⟩ := hpow2
    rw [hw, mul_assoc] at hx_decomp; omega
  -- Bounds on w12TopTrit x₀: b3ChunkTop c <= 1 + w12TopTrit x₀ <= b3ChunkTop c + L!
  have h3x0_hi : 3 * x₀ < 3 ^ (b3ChunkTop c + L + 1) := by
    calc 3 * x₀ < 2 ^ v * A := by omega
      _ < 3 ^ L * 3 ^ (b3ChunkTop c + 1) := Nat.mul_lt_mul'' h2v hA_hi
      _ = 3 ^ (b3ChunkTop c + L + 1) := by rw [← pow_add]; congr 1; omega
  have hx0_hi : x₀ < 3 ^ (b3ChunkTop c + L) := by
    rw [pow_succ'] at h3x0_hi; omega
  have hx0_lt_pow : x₀ < 3 ^ (b3ChunkTop c + gr - 1) := by
    have : 3 ^ (b3ChunkTop c + L) ≤ 3 ^ (b3ChunkTop c + gr - 1) :=
      Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)
    omega
  obtain ⟨hx0_lo_b, hx0_hi_b⟩ := w12TopTrit_bounds hx0_pos
  have htop_hi : w12TopTrit x₀ + 1 ≤ b3ChunkTop c + L := by
    by_contra hgt
    have : 3 ^ (b3ChunkTop c + L) ≤ 3 ^ w12TopTrit x₀ :=
      Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)
    omega
  have htop_lo : b3ChunkTop c ≤ 1 + w12TopTrit x₀ := by
    by_cases ht0 : b3ChunkTop c = 0
    · omega
    · have h3x0_lo : 3 ^ b3ChunkTop c ≤ 3 * x₀ := by
        have h3pow : 3 ≤ 3 ^ b3ChunkTop c := by
          have := Nat.pow_le_pow_right (by decide : 0 < 3) (show 1 ≤ b3ChunkTop c by omega)
          simpa using this
        have : 2 * 3 ^ b3ChunkTop c ≤ 2 ^ v * A := by nlinarith
        omega
      have hx0_ge : 3 ^ (b3ChunkTop c - 1) ≤ x₀ := by
        have : 3 ^ b3ChunkTop c = 3 * 3 ^ (b3ChunkTop c - 1) := by
          conv_lhs => rw [show b3ChunkTop c = (b3ChunkTop c - 1) + 1 by omega]
          rw [pow_succ']
        omega
      by_contra hlt
      have : 3 ^ (w12TopTrit x₀ + 1) ≤ 3 ^ (b3ChunkTop c - 1) :=
        Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)
      omega
  set δ := 1 + w12TopTrit x₀ - b3ChunkTop c
  have hδ : δ ≤ L := by omega
  have hts : w12TritSum x = w12TritSum x₀ + w12TritSum (2 ^ v * z) := by
    rw [hx_decomp]; exact w12TritSum_add_mul_three_pow _ _ _ hx0_lt_pow
  refine ⟨⟨hx0_eq, hx0_pos, hx0_m3, hδ⟩, z, hz, hts, fun zd zr hzr => ?_⟩
  set g' := gr - δ
  have hg'_ge : C - δ ≤ g' := by omega
  have hg'_pos : 1 ≤ g' := by omega
  have hsum_eq : w12TopTrit x₀ + g' = b3ChunkTop c + gr - 1 := by omega
  have hx0_real := (b3GapsOf_sound (C := C) (by omega) hx0_pos hx0_m3).2.1
  have hcat := b3Realizes_concat hx0_real hzr hg'_pos
  rw [hsum_eq, ← hx_decomp] at hcat
  exact ⟨min g' C, Nat.le_min.mpr ⟨hg'_ge, by omega⟩, Nat.min_le_right _ _, hcat⟩

theorem b3ChunkSum_pos {d₀ : ℕ} (hd : d₀ = 1 ∨ d₀ = 2) (ps : List (ℕ × ℕ)) :
    1 ≤ b3ChunkSum d₀ ps := by
  cases ps <;> simp only [b3ChunkSum] <;> rcases hd with rfl | rfl <;> omega

theorem b3ChunkSum_append (d₀ d₁ C : ℕ) (c rest : List (ℕ × ℕ)) :
    b3ChunkSum d₀ (c ++ (C, d₁) :: rest) = b3ChunkSum d₀ c + b3ChunkSum d₁ rest := by
  induction c generalizing d₀ with
  | nil => rfl
  | cons q tl ih =>
    rcases q with ⟨g, dm⟩
    simp only [List.cons_append, b3ChunkSum, ih dm, Nat.add_assoc]

theorem syracuseStep_mod_three_ne_zero (x : ℕ) : syracuseStep x % 3 ≠ 0 := by
  have h := syracuseVal_mul_syracuseStep x
  intro h0
  have h3 : (2 ^ syracuseVal x * syracuseStep x) % 3 = 0 := by rw [Nat.mul_mod, h0]; simp
  omega

private theorem two_pow_mod_three_parity (v : ℕ) :
    (v % 2 = 1 ∧ 2 ^ v % 3 = 2) ∨ (v % 2 = 0 ∧ 2 ^ v % 3 = 1) := by
  induction v with
  | zero => right; decide
  | succ v ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right; exact ⟨by omega, by rw [h2]⟩
    · left; exact ⟨by omega, by rw [h2]⟩

private def pow2Small : ℕ → ℕ
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | 4 => 16
  | 5 => 32
  | 6 => 64
  | v => 2 ^ v

private theorem pow2Small_eq (v : ℕ) : pow2Small v = 2 ^ v := by
  rcases v with _ | _ | _ | _ | _ | _ | _ | v <;> rfl

/-- Raw ternary chunk record carrying precomputed digit sum, integer value, and top trit position. -/
private structure B3RawChunk where
  d0 : ℕ
  ps : List (ℕ × ℕ)
  sd : ℕ
  val : ℕ
  top : ℕ

private theorem b3Chunk_snoc (d₀ g d₁ : ℕ) (ps : List (ℕ × ℕ)) :
    b3ChunkVal d₀ (ps ++ [(g, d₁)]) = b3ChunkVal d₀ ps + 3 ^ (b3ChunkTop ps + g) * d₁ ∧
    b3ChunkTop (ps ++ [(g, d₁)]) = b3ChunkTop ps + g ∧
    b3ChunkSum d₀ (ps ++ [(g, d₁)]) = b3ChunkSum d₀ ps + d₁ := by
  induction ps generalizing d₀ with
  | nil => simp [b3ChunkVal, b3ChunkTop, b3ChunkSum]
  | cons q tl ih =>
    rcases q with ⟨g₀, dm⟩
    obtain ⟨h1, h2, h3⟩ := ih dm
    simp only [List.cons_append, b3ChunkVal, b3ChunkTop, b3ChunkSum, h1, h2, h3]
    refine ⟨?_, by omega, by omega⟩
    rw [show g₀ + b3ChunkTop tl + g = g₀ + (b3ChunkTop tl + g) by omega, pow_add]
    ring

private theorem b3ChunkSum_ge_prefix (d₀ : ℕ) (ps suf : List (ℕ × ℕ)) :
    b3ChunkSum d₀ ps ≤ b3ChunkSum d₀ (ps ++ suf) := by
  induction ps generalizing d₀ with
  | nil =>
    cases suf with
    | nil => simp [b3ChunkSum]
    | cons q tl => rcases q with ⟨g, d₁⟩; simp [b3ChunkSum]
  | cons q tl ih =>
    rcases q with ⟨g, dm⟩
    simp only [List.cons_append, b3ChunkSum]
    have := ih dm; omega

/-- Zero-duplication top-down checker over ALL valid Base-`3` chunks extending `(d₀, ps)` by digit sum `≤ rem` (`C = 5`). -/
private def b3AllFrom (f : B3RawChunk → Bool) (d₀ : ℕ) :
    ℕ → List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, ps, sd, val, top, _ => f ⟨d₀, ps, sd, val, top⟩
  | 1, ps, sd, val, top, p3 =>
    let s1 (g m : ℕ) :=
      let p3' := p3 * m
      f ⟨d₀, ps ++ [(g, 1)], sd + 1, val + p3', top + g⟩
    f ⟨d₀, ps, sd, val, top⟩ &&
    s1 1 3 && s1 2 9 && s1 3 27 && s1 4 81
  | rem + 2, ps, sd, val, top, p3 =>
    let go (g m : ℕ) :=
      let p3' := p3 * m
      b3AllFrom f d₀ (rem + 1) (ps ++ [(g, 1)]) (sd + 1) (val + p3') (top + g) p3' &&
      b3AllFrom f d₀ rem (ps ++ [(g, 2)]) (sd + 2) (val + 2 * p3') (top + g) p3'
    f ⟨d₀, ps, sd, val, top⟩ &&
    go 1 3 && go 2 9 && go 3 27 && go 4 81

private theorem b3AllFrom_sound {f : B3RawChunk → Bool} {d₀ : ℕ} :
    ∀ (suf : List (ℕ × ℕ)) (rem : ℕ) (ps : List (ℕ × ℕ)),
      (∀ p ∈ suf, 1 ≤ p.1 ∧ p.1 < 5 ∧ (p.2 = 1 ∨ p.2 = 2)) →
      b3ChunkSum d₀ (ps ++ suf) ≤ b3ChunkSum d₀ ps + rem →
      b3AllFrom f d₀ rem ps (b3ChunkSum d₀ ps) (b3ChunkVal d₀ ps) (b3ChunkTop ps) (3 ^ b3ChunkTop ps) = true →
      f ⟨d₀, ps ++ suf, b3ChunkSum d₀ (ps ++ suf), b3ChunkVal d₀ (ps ++ suf), b3ChunkTop (ps ++ suf)⟩ = true := by
  intro suf
  induction suf with
  | nil =>
    intro rem ps _ _ h
    simp only [List.append_nil]
    cases rem with
    | zero => exact h
    | succ r =>
      cases r with
      | zero =>
        simp only [b3AllFrom, Bool.and_eq_true] at h
        exact h.1.1.1.1
      | succ r' =>
        simp only [b3AllFrom, Bool.and_eq_true] at h
        exact h.1.1.1.1
  | cons q rest ih =>
    intro rem ps hsuf hle h
    rcases q with ⟨g, d₁⟩
    have hq := hsuf (g, d₁) (List.mem_cons_self ..)
    have hrest_v := fun u hu => hsuf u (List.mem_cons_of_mem _ hu)
    have hcat_eq : ps ++ (g, d₁) :: rest = (ps ++ [(g, d₁)]) ++ rest := by simp [List.append_assoc]
    obtain ⟨hv_snoc, ht_snoc, hs_snoc⟩ := b3Chunk_snoc d₀ g d₁ ps
    have hge_pref := b3ChunkSum_ge_prefix d₀ (ps ++ [(g, d₁)]) rest
    rw [hcat_eq] at hle
    have hd1_le : d₁ ≤ rem := by omega
    have hg_cases : g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 := by omega
    cases rem with
    | zero => rcases hq.2.2 with rfl | rfl <;> omega
    | succ r =>
      cases r with
      | zero =>
        have hd1_eq : d₁ = 1 := by rcases hq.2.2 with rfl | rfl <;> omega
        subst hd1_eq
        have hrest_nil : rest = [] := by
          cases rest with
          | nil => rfl
          | cons q2 tl2 =>
            rcases q2 with ⟨g2, d2⟩
            have hq2 := hrest_v (g2, d2) (List.mem_cons_self ..)
            have hcat2 : (ps ++ [(g, 1)]) ++ (g2, d2) :: tl2 = ((ps ++ [(g, 1)]) ++ [(g2, d2)]) ++ tl2 := by
              simp [List.append_assoc]
            have hge2 := b3ChunkSum_ge_prefix d₀ ((ps ++ [(g, 1)]) ++ [(g2, d2)]) tl2
            have hs2 := (b3Chunk_snoc d₀ g2 d2 (ps ++ [(g, 1)])).2.2
            rw [hcat2] at hle
            rcases hq2.2.2 with rfl | rfl <;> omega
        subst hrest_nil
        simp only [b3AllFrom, Bool.and_eq_true] at h
        rw [hcat_eq, List.append_nil, hv_snoc, ht_snoc, hs_snoc]
        rcases hg_cases with rfl | rfl | rfl | rfl
        · simpa [pow_add, pow_one, mul_one] using h.1.1.1.2
        · simpa [pow_add, mul_one] using h.1.1.2
        · simpa [pow_add, mul_one] using h.1.2
        · simpa [pow_add, mul_one] using h.2
      | succ r' =>
        simp only [b3AllFrom, Bool.and_eq_true] at h
        rw [hcat_eq]
        have hsub : ∀ (m : ℕ), 3 ^ g = m →
            (b3AllFrom f d₀ (r' + 1) (ps ++ [(g, 1)]) (b3ChunkSum d₀ ps + 1)
                (b3ChunkVal d₀ ps + 3 ^ b3ChunkTop ps * m) (b3ChunkTop ps + g) (3 ^ b3ChunkTop ps * m) = true ∧
             b3AllFrom f d₀ r' (ps ++ [(g, 2)]) (b3ChunkSum d₀ ps + 2)
                (b3ChunkVal d₀ ps + 2 * (3 ^ b3ChunkTop ps * m)) (b3ChunkTop ps + g) (3 ^ b3ChunkTop ps * m) = true) →
            f ⟨d₀, (ps ++ [(g, d₁)]) ++ rest,
              b3ChunkSum d₀ ((ps ++ [(g, d₁)]) ++ rest),
              b3ChunkVal d₀ ((ps ++ [(g, d₁)]) ++ rest),
              b3ChunkTop ((ps ++ [(g, d₁)]) ++ rest)⟩ = true := by
          intro m hm ⟨hb1, hb2⟩
          have hp3_eq : 3 ^ b3ChunkTop (ps ++ [(g, d₁)]) = 3 ^ b3ChunkTop ps * m := by
            rw [ht_snoc, pow_add, hm]
          rcases hq.2.2 with rfl | rfl
          · have hgoal := ih (r' + 1) (ps ++ [(g, 1)]) hrest_v (by omega)
            rw [hs_snoc, hv_snoc, ht_snoc, pow_add, hm, mul_one] at hgoal
            exact hgoal hb1
          · have hgoal := ih r' (ps ++ [(g, 2)]) hrest_v (by omega)
            rw [hs_snoc, hv_snoc, ht_snoc, pow_add, hm] at hgoal
            have h2eq : 3 ^ b3ChunkTop ps * m * 2 = 2 * (3 ^ b3ChunkTop ps * m) := by ring
            rw [h2eq] at hgoal
            exact hgoal hb2
        rcases hg_cases with rfl | rfl | rfl | rfl
        · exact hsub 3 rfl h.1.1.1.2
        · exact hsub 9 rfl h.1.1.2
        · exact hsub 27 rfl h.1.2
        · exact hsub 81 rfl h.2

private theorem b3AllChunks_sound {f : B3RawChunk → Bool} {d₀ rem : ℕ} {c : List (ℕ × ℕ)}
    (hc : ∀ p ∈ c, 1 ≤ p.1 ∧ p.1 < 5 ∧ (p.2 = 1 ∨ p.2 = 2))
    (hle : b3ChunkSum d₀ c ≤ d₀ + rem)
    (h : b3AllFrom f d₀ rem [] d₀ d₀ 0 1 = true) :
    f ⟨d₀, c, b3ChunkSum d₀ c, b3ChunkVal d₀ c, b3ChunkTop c⟩ = true := by
  simpa [b3ChunkSum, b3ChunkVal, b3ChunkTop] using b3AllFrom_sound c rem [] hc (by simpa [b3ChunkSum] using hle) h

private structure B3BotInfo where
  d0 : ℕ
  ps : List (ℕ × ℕ)
  sd : ℕ
  isEmpty : Bool
  isX0One : Bool
  sx : ℕ
  outD0 : ℕ
  outPs : List (ℕ × ℕ)
  delta0 : ℕ

private structure B3UpInfo where
  d0 : ℕ
  ps : List (ℕ × ℕ)
  sd : ℕ
  sx : ℕ
  outD0 : ℕ
  outPs : List (ℕ × ℕ)
  delta1 : ℕ

private def b3UpEq (a b : B3UpInfo) : Bool :=
  a.d0 == b.d0 && a.ps == b.ps && a.sd == b.sd && a.sx == b.sx &&
  a.outD0 == b.outD0 && a.outPs == b.outPs && a.delta1 == b.delta1

private theorem b3UpEq_sound {a b : B3UpInfo} (h : b3UpEq a b = true) : a = b := by
  cases a; cases b
  simp only [b3UpEq, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  rfl

/-- Balanced BST of surviving Base-`3` upper chunks supporting both `O(log N)` lookup and `O(N)` traversal. -/
private inductive B3UpBst
  | E : B3UpBst
  | L : ℕ → B3UpInfo → B3UpBst
  | N : ℕ → B3UpInfo → B3UpBst → B3UpBst → B3UpBst

private def B3UpBst.all (p : B3UpInfo → Bool) : B3UpBst → Bool
  | .E => true
  | .L _ u => p u
  | .N _ u l r => p u && l.all p && r.all p

private def B3UpBst.has (k : ℕ) (u : B3UpInfo) : B3UpBst → Bool
  | .E => false
  | .L k0 v => if k == k0 then b3UpEq u v else false
  | .N k0 v l r =>
    if k == k0 then b3UpEq u v
    else if k < k0 then l.has k u
    else r.has k u

private theorem B3UpBst.all_of_has {t : B3UpBst} {p : B3UpInfo → Bool} {k : ℕ} {u : B3UpInfo}
    (hall : t.all p = true) (hhas : t.has k u = true) : p u = true := by
  induction t with
  | E => simp [B3UpBst.has] at hhas
  | L k0 v =>
    simp only [B3UpBst.has] at hhas; split_ifs at hhas
    rw [b3UpEq_sound hhas]; exact hall
  | N k0 v l r ihl ihr =>
    simp only [B3UpBst.all, Bool.and_eq_true] at hall
    simp only [B3UpBst.has] at hhas; split_ifs at hhas
    · rw [b3UpEq_sound hhas]; exact hall.1.1
    · exact ihl hall.1.2 hhas
    · exact ihr hall.2 hhas

private def b3MakeBotInfo (v C S_max : ℕ) (r : B3RawChunk) : Option B3BotInfo :=
  let num := pow2Small v * r.val - 1
  if num == 0 || num % 3 != 0 then none
  else
    let x0 := num / 3
    if x0 == 0 || x0 % 3 == 0 then none
    else
      let sx := w12TritSum x0
      if sx ≤ S_max then
        let out := b3GapsOf C x0
        some ⟨r.d0, r.ps, r.sd, r.ps.isEmpty, decide (x0 = 1), sx, out.1, out.2, 1 + w12TopTrit x0 - r.top⟩
      else none

private def b3MakeUpInfo (v C S_max : ℕ) (r : B3RawChunk) : Option B3UpInfo :=
  let y := pow2Small v * r.val
  let sx := w12TritSum y
  if sx < S_max then
    let out := b3GapsOf C y
    some ⟨r.d0, r.ps, r.sd, sx, out.1, out.2, w12TopTrit y - r.top⟩
  else none

private def b3CheckUpIn (ups : B3UpBst) (v S_max : ℕ) (r : B3RawChunk) : Bool :=
  match b3MakeUpInfo v 5 S_max r with
  | none => true
  | some u => ups.has (key3 u.d0 u.ps) u

/-- Single-pass chunk-factored Base-`3` backward DAG verifier for a fixed `(tree, S_max, ups, checkR4, v)`. -/
private def checkB3Bot (tree : RankBst) (S_max : ℕ) (ups : B3UpBst)
    (checkR4 : Bool) (v : ℕ) (r : B3RawChunk) : Bool :=
  match b3MakeBotInfo v 5 S_max r with
  | none => true
  | some b =>
    (if b.isEmpty || b.isX0One || b.sd % 2 == 0 then true
     else decide (tree.get (key3 b.outD0 b.outPs) < tree.get (key3 b.d0 b.ps))) &&
    (if S_max - 1 < b.sd || S_max - 2 < b.sx then true
     else ups.all fun u =>
       if S_max < b.sd + u.sd || (b.sd + u.sd) % 2 == 0 || S_max < b.sx + u.sx then true
       else
         let rSrc := tree.get (key3 b.d0 (b.ps ++ (5, u.d0) :: u.ps))
         checkRange (5 - b.delta0) 5 fun ng =>
           decide (tree.get (key3 b.outD0 (b.outPs ++ (ng, u.outD0) :: u.outPs)) < rSrc)) &&
    (if S_max - 2 < b.sd || S_max - 4 < b.sx then true
     else ups.all fun u1 =>
       if S_max - 1 < b.sd + u1.sd || S_max - 2 < b.sx + u1.sx then true
       else ups.all fun u2 =>
         if S_max < b.sd + u1.sd + u2.sd || (b.sd + u1.sd + u2.sd) % 2 == 0 ||
            S_max < b.sx + u1.sx + u2.sx then true
         else
           let rSrc := tree.get (key3 b.d0
             (b.ps ++ (5, u1.d0) :: u1.ps ++ (5, u2.d0) :: u2.ps))
           checkRange (5 - b.delta0) 5 fun ng1 =>
             checkRange (5 - u1.delta1) 5 fun ng2 =>
               decide (tree.get (key3 b.outD0
                 (b.outPs ++ (ng1, u1.outD0) :: u1.outPs ++ (ng2, u2.outD0) :: u2.outPs)) < rSrc)) &&
    (if !checkR4 then true
     else if S_max - 3 < b.sd || S_max - 6 < b.sx then true
     else ups.all fun u1 =>
       if S_max - 2 < b.sd + u1.sd || S_max - 4 < b.sx + u1.sx then true
       else ups.all fun u2 =>
         if S_max - 1 < b.sd + u1.sd + u2.sd || S_max - 2 < b.sx + u1.sx + u2.sx then true
         else ups.all fun u3 =>
           if S_max < b.sd + u1.sd + u2.sd + u3.sd ||
              (b.sd + u1.sd + u2.sd + u3.sd) % 2 == 0 ||
              S_max < b.sx + u1.sx + u2.sx + u3.sx then true
           else
             let rSrc := tree.get (key3 b.d0
               (b.ps ++ (5, u1.d0) :: u1.ps ++ (5, u2.d0) :: u2.ps ++ (5, u3.d0) :: u3.ps))
             checkRange (5 - b.delta0) 5 fun ng1 =>
               checkRange (5 - u1.delta1) 5 fun ng2 =>
                 checkRange (5 - u2.delta1) 5 fun ng3 =>
                   decide (tree.get (key3 b.outD0
                     (b.outPs ++ (ng1, u1.outD0) :: u1.outPs ++
                       (ng2, u2.outD0) :: u2.outPs ++ (ng3, u3.outD0) :: u3.outPs)) < rSrc))

private theorem b3_d0_of_step {v d₀ x₀ : ℕ} {c : List (ℕ × ℕ)}
    (hd₀ : d₀ = 1 ∨ d₀ = 2) (hc : ∀ p ∈ c, 1 ≤ p.1 ∧ p.1 < 5 ∧ (p.2 = 1 ∨ p.2 = 2))
    (hx0_eq : 3 * x₀ + 1 = 2 ^ v * b3ChunkVal d₀ c) :
    d₀ = if v % 2 = 1 then 2 else 1 := by
  have hm3 : b3ChunkVal d₀ c % 3 = d₀ :=
    b3ChunkVal_mod_three hd₀ c (fun p hp => ⟨(hc p hp).1, (hc p hp).2.2⟩)
  have hprod : (2 ^ v * b3ChunkVal d₀ c) % 3 = 1 := by omega
  rw [Nat.mul_mod, hm3] at hprod
  rcases two_pow_mod_three_parity v with ⟨hv1, hv2⟩ | ⟨hv1, hv2⟩
  · rw [hv2] at hprod
    have hd2 : d₀ = 2 := by rcases hd₀ with rfl | rfl <;> omega
    simp [hv1, hd2]
  · rw [hv2] at hprod
    have hd1 : d₀ = 1 := by rcases hd₀ with rfl | rfl <;> omega
    simp [hv1, hd1]

private theorem b3_makeBot_some {S_max v d₀ x₀ : ℕ} {c : List (ℕ × ℕ)}
    (hx0_eq : 3 * x₀ + 1 = 2 ^ v * b3ChunkVal d₀ c) (hx0_pos : 0 < x₀) (hx0_m3 : x₀ % 3 ≠ 0)
    (hsx : w12TritSum x₀ ≤ S_max) :
    b3MakeBotInfo v 5 S_max ⟨d₀, c, b3ChunkSum d₀ c, b3ChunkVal d₀ c, b3ChunkTop c⟩ =
      some ⟨d₀, c, b3ChunkSum d₀ c, c.isEmpty, decide (x₀ = 1), w12TritSum x₀,
        (b3GapsOf 5 x₀).1, (b3GapsOf 5 x₀).2, 1 + w12TopTrit x₀ - b3ChunkTop c⟩ := by
  unfold b3MakeBotInfo
  rw [pow2Small_eq]
  have hnum_ne : 2 ^ v * b3ChunkVal d₀ c - 1 ≠ 0 := by omega
  have hnum_m3 : (2 ^ v * b3ChunkVal d₀ c - 1) % 3 = 0 := by omega
  have hdiv : (2 ^ v * b3ChunkVal d₀ c - 1) / 3 = x₀ := by omega
  have hx0_ne : x₀ ≠ 0 := by omega
  simp [hnum_ne, hnum_m3, hdiv, hx0_ne, hx0_m3, hsx]

private theorem b3_has_up {S_max v d : ℕ} {ups : B3UpBst} {c : List (ℕ × ℕ)}
    (hS : 3 ≤ S_max)
    (hups1 : b3AllFrom (b3CheckUpIn ups v S_max) 1 (S_max - 2) [] 1 1 0 1 = true)
    (hups2 : b3AllFrom (b3CheckUpIn ups v S_max) 2 (S_max - 3) [] 2 2 0 1 = true)
    (hd : d = 1 ∨ d = 2) (hc : ∀ p ∈ c, 1 ≤ p.1 ∧ p.1 < 5 ∧ (p.2 = 1 ∨ p.2 = 2))
    (hsd : b3ChunkSum d c + 1 ≤ S_max) (hsx : w12TritSum (2 ^ v * b3ChunkVal d c) < S_max) :
    ups.has (key3 d c)
      ⟨d, c, b3ChunkSum d c, w12TritSum (2 ^ v * b3ChunkVal d c),
        (b3GapsOf 5 (2 ^ v * b3ChunkVal d c)).1,
        (b3GapsOf 5 (2 ^ v * b3ChunkVal d c)).2,
        w12TopTrit (2 ^ v * b3ChunkVal d c) - b3ChunkTop c⟩ = true := by
  have hck : b3CheckUpIn ups v S_max ⟨d, c, b3ChunkSum d c, b3ChunkVal d c, b3ChunkTop c⟩ = true := by
    rcases hd with rfl | rfl
    · exact b3AllChunks_sound hc (by omega) hups1
    · exact b3AllChunks_sound hc (by omega) hups2
  unfold b3CheckUpIn b3MakeUpInfo at hck
  rw [pow2Small_eq] at hck
  simpa [hsx] using hck

private theorem b3_two_pow_mul_mod_three_ne_zero {v d : ℕ} {c : List (ℕ × ℕ)}
    (hd : d = 1 ∨ d = 2) (hc : ∀ p ∈ c, 1 ≤ p.1 ∧ p.1 < 5 ∧ (p.2 = 1 ∨ p.2 = 2)) :
    (2 ^ v * b3ChunkVal d c) % 3 ≠ 0 := by
  have hm := b3ChunkVal_mod_three hd c (fun p hp => ⟨(hc p hp).1, (hc p hp).2.2⟩)
  rw [Nat.mul_mod, hm]
  rcases two_pow_mod_three_parity v with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
    rcases hd with rfl | rfl <;> rw [h2] <;> decide

/-- **Unified Soundness Theorem for `checkB3Bot` + `b3AllFrom` + `B3UpBst`** (covers BOTH `s₃ ≤ 5, v ≤ 6` AND `s₃ ≤ 7, v ≤ 4`!). -/
private theorem checkB3Bot_sound {tree : RankBst} {S_max L v d₀ x y : ℕ}
    {ups : B3UpBst} {checkR4 : Bool} {ps : List (ℕ × ℕ)}
    (hS3 : 3 ≤ S_max)
    (hS_cap : S_max ≤ 5 ∨ (S_max ≤ 7 ∧ checkR4 = true))
    (hv : 1 ≤ v) (h2v : 2 ^ v < 3 ^ L) (hCL : L + 1 ≤ 5)
    (hups1 : b3AllFrom (b3CheckUpIn ups v S_max) 1 (S_max - 2) [] 1 1 0 1 = true)
    (hups2 : b3AllFrom (b3CheckUpIn ups v S_max) 2 (S_max - 3) [] 2 2 0 1 = true)
    (hck : let db := if v % 2 = 1 then 2 else 1
      b3AllFrom (checkB3Bot tree S_max ups checkR4 v) db (S_max - db) [] db db 0 1 = true)
    (hd₀ : d₀ = 1 ∨ d₀ = 2) (hps : ∀ p ∈ ps, 1 ≤ p.1 ∧ p.1 ≤ 5 ∧ (p.2 = 1 ∨ p.2 = 2))
    (hreal : B3Realizes 5 d₀ ps y)
    (hstep : 2 ^ v * y = 3 * x + 1)
    (hx_gt1 : 1 < x) (hy_gt1 : 1 < y) (hy_odd : y % 2 = 1) (hx_m3 : x % 3 ≠ 0)
    (hsx : w12TritSum x ≤ S_max) (hsy : w12TritSum y ≤ S_max) :
    ∃ d₀' ps', B3Realizes 5 d₀' ps' x ∧ (d₀' = 1 ∨ d₀' = 2) ∧
      (∀ p ∈ ps', 1 ≤ p.1 ∧ p.1 ≤ 5 ∧ (p.2 = 1 ∨ p.2 = 2)) ∧
      tree.get (key3 d₀' ps') < tree.get (key3 d₀ ps) := by
  dsimp only at hck
  have hy_ts_eq : w12TritSum y = b3ChunkSum d₀ ps := (b3Realizes_props hreal).2.2.2.1
  have hy_sd_odd : b3ChunkSum d₀ ps % 2 = 1 := by
    have := w12TritSum_mod_two y; omega
  have hsp0 := b3SplitFirst_spec hps
  dsimp only at hsp0
  cases h0 : (b3SplitFirst 5 ps).2 with
  | none =>
    rw [h0] at hsp0
    set c₀ := (b3SplitFirst 5 ps).1
    have hps_eq : ps = c₀ := hsp0.2
    rw [hps_eq] at hreal hy_ts_eq hy_sd_odd
    have hy_eq : y = b3ChunkVal d₀ c₀ := b3Realizes_no_cap hsp0.1 hreal
    have hx_eq : 3 * x + 1 = 2 ^ v * b3ChunkVal d₀ c₀ := by rw [← hy_eq, hstep]
    have hd0_match := b3_d0_of_step hd₀ hsp0.1 hx_eq
    have hcb : checkB3Bot tree S_max ups checkR4 v
        ⟨d₀, c₀, b3ChunkSum d₀ c₀, b3ChunkVal d₀ c₀, b3ChunkTop c₀⟩ = true := by
      rw [← hd0_match] at hck
      exact b3AllChunks_sound hsp0.1 (by rcases hd₀ with rfl | rfl <;> omega) hck
    unfold checkB3Bot at hcb
    rw [b3_makeBot_some hx_eq (by omega) hx_m3 hsx] at hcb
    simp only [Bool.and_eq_true] at hcb
    have h1 := hcb.1.1.1
    have hc0_ne : c₀ ≠ [] := by
      intro hnil; rw [hnil] at hy_eq
      simp only [b3ChunkVal] at hy_eq
      rcases hd₀ with rfl | rfl <;> omega
    have hskip : (c₀.isEmpty || decide (x = 1) || (b3ChunkSum d₀ c₀ % 2 == 0)) = false := by
      have he : c₀.isEmpty = false := by
        cases hc0 : c₀ with
        | nil => exact False.elim (hc0_ne hc0)
        | cons _ _ => rfl
      simp [he, show x ≠ 1 by omega, show b3ChunkSum d₀ c₀ % 2 ≠ 0 by omega]
    simp only [hskip, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h1
    obtain ⟨hd', hr', hps'⟩ := b3GapsOf_sound (C := 5) (by decide) (by omega) hx_m3
    exact ⟨(b3GapsOf 5 x).1, (b3GapsOf 5 x).2, hr', hd', hps', by rwa [hps_eq]⟩
  | some dr1 =>
    rcases dr1 with ⟨d₁, r1⟩
    rw [h0] at hsp0
    set c₀ := (b3SplitFirst 5 ps).1
    obtain ⟨hps_eq, hd₁, hr1_valid⟩ := hsp0.2
    rw [hps_eq] at hreal hy_ts_eq hy_sd_odd
    obtain ⟨⟨hx0_eq, hx0_pos, hx0_m3, hδ0⟩, z1, hz1, hsx_eq1, hcat1⟩ :=
      b3_backstep_carry_isolation hv h2v hCL hd₀ hsp0.1 hreal hstep hx_m3
    set x₀ := (2 ^ v * b3ChunkVal d₀ c₀ - 1) / 3
    have hs0_pos : 1 ≤ w12TritSum x₀ := w12TritSum_pos hx0_pos
    have hsd0_pos : 1 ≤ b3ChunkSum d₀ c₀ := b3ChunkSum_pos hd₀ c₀
    have hd0_match := b3_d0_of_step hd₀ hsp0.1 hx0_eq
    have hsp1 := b3SplitFirst_spec hr1_valid
    dsimp only at hsp1
    cases h1 : (b3SplitFirst 5 r1).2 with
    | none =>
      rw [h1] at hsp1
      set c₁ := (b3SplitFirst 5 r1).1
      have hr1_eq : r1 = c₁ := hsp1.2
      rw [hr1_eq] at hz1 hy_ts_eq hy_sd_odd
      rw [b3ChunkSum_append] at hy_ts_eq hy_sd_odd
      have hz1_eq : z1 = b3ChunkVal d₁ c₁ := b3Realizes_no_cap hsp1.1 hz1
      rw [hz1_eq] at hsx_eq1
      have hsd1_pos : 1 ≤ b3ChunkSum d₁ c₁ := b3ChunkSum_pos hd₁ c₁
      have hs1_ge2 : 2 ≤ w12TritSum (2 ^ v * b3ChunkVal d₁ c₁) :=
        w12TritSum_two_pow_mul_ge_two hv (b3ChunkVal_pos hd₁ c₁)
      have hcb : checkB3Bot tree S_max ups checkR4 v
          ⟨d₀, c₀, b3ChunkSum d₀ c₀, b3ChunkVal d₀ c₀, b3ChunkTop c₀⟩ = true := by
        rw [← hd0_match] at hck
        exact b3AllChunks_sound hsp0.1 (by rcases hd₀ with rfl | rfl <;> omega) hck
      unfold checkB3Bot at hcb
      rw [b3_makeBot_some hx0_eq hx0_pos hx0_m3 (by omega)] at hcb
      simp only [Bool.and_eq_true] at hcb
      have h2 := hcb.1.1.2
      have hskip_b : (decide (S_max - 1 < b3ChunkSum d₀ c₀) ||
          decide (S_max - 2 < w12TritSum x₀)) = false := by
        simp [show ¬ S_max - 1 < b3ChunkSum d₀ c₀ by omega,
              show ¬ S_max - 2 < w12TritSum x₀ by omega]
      simp only [hskip_b, Bool.false_eq_true, ↓reduceIte] at h2
      have hu1_has := b3_has_up hS3 hups1 hups2 hd₁ hsp1.1 (by omega) (by omega)
      have h2u := B3UpBst.all_of_has h2 hu1_has
      have hskip_u : (decide (S_max < b3ChunkSum d₀ c₀ + b3ChunkSum d₁ c₁) ||
          ((b3ChunkSum d₀ c₀ + b3ChunkSum d₁ c₁) % 2 == 0) ||
          decide (S_max < w12TritSum x₀ + w12TritSum (2 ^ v * b3ChunkVal d₁ c₁))) = false := by
        simp [show ¬ S_max < b3ChunkSum d₀ c₀ + b3ChunkSum d₁ c₁ by omega,
              show (b3ChunkSum d₀ c₀ + b3ChunkSum d₁ c₁) % 2 ≠ 0 by omega,
              show ¬ S_max < w12TritSum x₀ + w12TritSum (2 ^ v * b3ChunkVal d₁ c₁) by omega]
      simp only [hskip_u, Bool.false_eq_true, ↓reduceIte] at h2u
      obtain ⟨hd1', hr1', hp1'⟩ := b3GapsOf_sound (C := 5) (by decide)
        (Nat.mul_pos (Nat.two_pow_pos v) (b3ChunkVal_pos hd₁ c₁))
        (b3_two_pow_mul_mod_three_ne_zero hd₁ hsp1.1)
      have hr1'_z : B3Realizes 5 (b3GapsOf 5 (2 ^ v * b3ChunkVal d₁ c₁)).1
          (b3GapsOf 5 (2 ^ v * b3ChunkVal d₁ c₁)).2 (2 ^ v * z1) := by rw [hz1_eq]; exact hr1'
      obtain ⟨ng, hng_lo, hng_hi, hreal'⟩ := hcat1 _ _ hr1'_z
      have hrank := checkRange_sound h2u hng_lo hng_hi
      rw [decide_eq_true_eq] at hrank
      obtain ⟨hd0', _, hp0'⟩ := b3GapsOf_sound (C := 5) (by decide) hx0_pos hx0_m3
      have hvalid' : ∀ p ∈ (b3GapsOf 5 x₀).2 ++
          (ng, (b3GapsOf 5 (2 ^ v * b3ChunkVal d₁ c₁)).1) ::
            (b3GapsOf 5 (2 ^ v * b3ChunkVal d₁ c₁)).2,
          1 ≤ p.1 ∧ p.1 ≤ 5 ∧ (p.2 = 1 ∨ p.2 = 2) := by
        intro p hp; rcases List.mem_append.mp hp with h | h
        · exact hp0' p h
        · rcases List.mem_cons.mp h with rfl | h
          · exact ⟨by omega, hng_hi, hd1'⟩
          · exact hp1' p h
      exact ⟨_, _, hreal', hd0', hvalid', by rwa [hps_eq, hr1_eq]⟩
    | some dr2 =>
      rcases dr2 with ⟨d₂, r2⟩
      rw [h1] at hsp1
      set c₁ := (b3SplitFirst 5 r1).1
      obtain ⟨hr1_eq, hd₂, hr2_valid⟩ := hsp1.2
      rw [hr1_eq] at hz1 hy_ts_eq hy_sd_odd
      obtain ⟨hδ1, z2, hz2, hsx_eq2, hcat2⟩ :=
        b3_mul2pow_carry_isolation h2v hCL hd₁ hsp1.1 hz1
      have hs1_ge2 : 2 ≤ w12TritSum (2 ^ v * b3ChunkVal d₁ c₁) :=
        w12TritSum_two_pow_mul_ge_two hv (b3ChunkVal_pos hd₁ c₁)
      have hsd1_pos : 1 ≤ b3ChunkSum d₁ c₁ := b3ChunkSum_pos hd₁ c₁
      have hsp2 := b3SplitFirst_spec hr2_valid
      dsimp only at hsp2
      cases h2 : (b3SplitFirst 5 r2).2 with
      | none =>
        rw [h2] at hsp2
        set c₂ := (b3SplitFirst 5 r2).1
        have hr2_eq : r2 = c₂ := hsp2.2
        rw [hr2_eq] at hz2 hy_ts_eq hy_sd_odd
        rw [b3ChunkSum_append, b3ChunkSum_append] at hy_ts_eq hy_sd_odd
        have hz2_eq : z2 = b3ChunkVal d₂ c₂ := b3Realizes_no_cap hsp2.1 hz2
        rw [hz2_eq] at hsx_eq2
        have hsd2_pos : 1 ≤ b3ChunkSum d₂ c₂ := b3ChunkSum_pos hd₂ c₂
        have hs2_ge2 : 2 ≤ w12TritSum (2 ^ v * b3ChunkVal d₂ c₂) :=
          w12TritSum_two_pow_mul_ge_two hv (b3ChunkVal_pos hd₂ c₂)
        have hcb : checkB3Bot tree S_max ups checkR4 v
            ⟨d₀, c₀, b3ChunkSum d₀ c₀, b3ChunkVal d₀ c₀, b3ChunkTop c₀⟩ = true := by
          rw [← hd0_match] at hck
          exact b3AllChunks_sound hsp0.1 (by rcases hd₀ with rfl | rfl <;> omega) hck
        unfold checkB3Bot at hcb
        rw [b3_makeBot_some hx0_eq hx0_pos hx0_m3 (by omega)] at hcb
        simp only [Bool.and_eq_true] at hcb
        have h3b := hcb.1.2
        have hskip_b : (decide (S_max - 2 < b3ChunkSum d₀ c₀) ||
            decide (S_max - 4 < w12TritSum x₀)) = false := by
          simp [show ¬ S_max - 2 < b3ChunkSum d₀ c₀ by omega,
                show ¬ S_max - 4 < w12TritSum x₀ by omega]
        simp only [hskip_b, Bool.false_eq_true, ↓reduceIte] at h3b
        have hu1_has := b3_has_up hS3 hups1 hups2 hd₁ hsp1.1 (by omega) (by omega)
        have hu2_has := b3_has_up hS3 hups1 hups2 hd₂ hsp2.1 (by omega) (by omega)
        have h3u1 := B3UpBst.all_of_has h3b hu1_has
        have hskip_u1 : (decide (S_max - 1 < b3ChunkSum d₀ c₀ + b3ChunkSum d₁ c₁) ||
            decide (S_max - 2 < w12TritSum x₀ + w12TritSum (2 ^ v * b3ChunkVal d₁ c₁))) = false := by
          simp [show ¬ S_max - 1 < b3ChunkSum d₀ c₀ + b3ChunkSum d₁ c₁ by omega,
                show ¬ S_max - 2 < w12TritSum x₀ + w12TritSum (2 ^ v * b3ChunkVal d₁ c₁) by omega]
        simp only [hskip_u1, Bool.false_eq_true, ↓reduceIte] at h3u1
        have h3u2 := B3UpBst.all_of_has h3u1 hu2_has
        have hskip_u2 : (decide (S_max < b3ChunkSum d₀ c₀ + b3ChunkSum d₁ c₁ + b3ChunkSum d₂ c₂) ||
            ((b3ChunkSum d₀ c₀ + b3ChunkSum d₁ c₁ + b3ChunkSum d₂ c₂) % 2 == 0) ||
            decide (S_max < w12TritSum x₀ + w12TritSum (2 ^ v * b3ChunkVal d₁ c₁) +
              w12TritSum (2 ^ v * b3ChunkVal d₂ c₂))) = false := by
          simp [show ¬ S_max < b3ChunkSum d₀ c₀ + b3ChunkSum d₁ c₁ + b3ChunkSum d₂ c₂ by omega,
                show (b3ChunkSum d₀ c₀ + b3ChunkSum d₁ c₁ + b3ChunkSum d₂ c₂) % 2 ≠ 0 by omega,
                show ¬ S_max < w12TritSum x₀ + w12TritSum (2 ^ v * b3ChunkVal d₁ c₁) +
                  w12TritSum (2 ^ v * b3ChunkVal d₂ c₂) by omega]
        simp only [hskip_u2, Bool.false_eq_true, ↓reduceIte] at h3u2
        obtain ⟨hd2', hr2', hp2'⟩ := b3GapsOf_sound (C := 5) (by decide)
          (Nat.mul_pos (Nat.two_pow_pos v) (b3ChunkVal_pos hd₂ c₂))
          (b3_two_pow_mul_mod_three_ne_zero hd₂ hsp2.1)
        have hr2'_z : B3Realizes 5 (b3GapsOf 5 (2 ^ v * b3ChunkVal d₂ c₂)).1
            (b3GapsOf 5 (2 ^ v * b3ChunkVal d₂ c₂)).2 (2 ^ v * z2) := by rw [hz2_eq]; exact hr2'
        obtain ⟨ng2, hng2_lo, hng2_hi, hreal_mid⟩ := hcat2 _ _ hr2'_z
        obtain ⟨ng1, hng1_lo, hng1_hi, hreal'⟩ := hcat1 _ _ hreal_mid
        have hrank1 := checkRange_sound h3u2 hng1_lo hng1_hi
        have hrank2 := checkRange_sound hrank1 hng2_lo hng2_hi
        rw [decide_eq_true_eq] at hrank2
        obtain ⟨hd0', _, hp0'⟩ := b3GapsOf_sound (C := 5) (by decide) hx0_pos hx0_m3
        obtain ⟨hd1', _, hp1'⟩ := b3GapsOf_sound (C := 5) (by decide)
          (Nat.mul_pos (Nat.two_pow_pos v) (b3ChunkVal_pos hd₁ c₁))
          (b3_two_pow_mul_mod_three_ne_zero hd₁ hsp1.1)
        have hassoc_src : c₀ ++ (5, d₁) :: (c₁ ++ (5, d₂) :: c₂) =
            c₀ ++ (5, d₁) :: c₁ ++ (5, d₂) :: c₂ := by simp [List.append_assoc]
        have hassoc_dst : (b3GapsOf 5 x₀).2 ++
            (ng1, (b3GapsOf 5 (2 ^ v * b3ChunkVal d₁ c₁)).1) ::
              ((b3GapsOf 5 (2 ^ v * b3ChunkVal d₁ c₁)).2 ++
                (ng2, (b3GapsOf 5 (2 ^ v * b3ChunkVal d₂ c₂)).1) ::
                  (b3GapsOf 5 (2 ^ v * b3ChunkVal d₂ c₂)).2) =
            (b3GapsOf 5 x₀).2 ++
              (ng1, (b3GapsOf 5 (2 ^ v * b3ChunkVal d₁ c₁)).1) ::
                (b3GapsOf 5 (2 ^ v * b3ChunkVal d₁ c₁)).2 ++
              (ng2, (b3GapsOf 5 (2 ^ v * b3ChunkVal d₂ c₂)).1) ::
                (b3GapsOf 5 (2 ^ v * b3ChunkVal d₂ c₂)).2 := by simp [List.append_assoc]
        have hvalid' : ∀ p ∈ (b3GapsOf 5 x₀).2 ++
            (ng1, (b3GapsOf 5 (2 ^ v * b3ChunkVal d₁ c₁)).1) ::
              ((b3GapsOf 5 (2 ^ v * b3ChunkVal d₁ c₁)).2 ++
                (ng2, (b3GapsOf 5 (2 ^ v * b3ChunkVal d₂ c₂)).1) ::
                  (b3GapsOf 5 (2 ^ v * b3ChunkVal d₂ c₂)).2),
            1 ≤ p.1 ∧ p.1 ≤ 5 ∧ (p.2 = 1 ∨ p.2 = 2) := by
          intro p hp; rcases List.mem_append.mp hp with h | h
          · exact hp0' p h
          · rcases List.mem_cons.mp h with rfl | h
            · exact ⟨by omega, hng1_hi, hd1'⟩
            · rcases List.mem_append.mp h with h | h
              · exact hp1' p h
              · rcases List.mem_cons.mp h with rfl | h
                · exact ⟨by omega, hng2_hi, hd2'⟩
                · exact hp2' p h
        rw [← hassoc_dst, ← hassoc_src] at hrank2
        exact ⟨_, _, hreal', hd0', hvalid', by rwa [hps_eq, hr1_eq, hr2_eq]⟩
      | some dr3 =>
        rcases dr3 with ⟨d₃, r3⟩
        rw [h2] at hsp2
        set c₂ := (b3SplitFirst 5 r2).1
        obtain ⟨hr2_eq, hd₃, hr3_valid⟩ := hsp2.2
        rw [hr2_eq] at hz2 hy_ts_eq hy_sd_odd
        obtain ⟨hδ2, z3, hz3, hsx_eq3, hcat3⟩ :=
          b3_mul2pow_carry_isolation h2v hCL hd₂ hsp2.1 hz2
        have hs2_ge2 : 2 ≤ w12TritSum (2 ^ v * b3ChunkVal d₂ c₂) :=
          w12TritSum_two_pow_mul_ge_two hv (b3ChunkVal_pos hd₂ c₂)
        have hs3_ge2_z : 2 ≤ w12TritSum (2 ^ v * z3) :=
          w12TritSum_two_pow_mul_ge_two hv (b3Realizes_props hz3).2.1
        rcases hS_cap with hS5 | ⟨hS7, hR4⟩
        · omega
        · have hsd2_pos : 1 ≤ b3ChunkSum d₂ c₂ := b3ChunkSum_pos hd₂ c₂
          have hsp3 := b3SplitFirst_spec hr3_valid
          dsimp only at hsp3
          cases h3 : (b3SplitFirst 5 r3).2 with
          | none =>
            rw [h3] at hsp3
            set c₃ := (b3SplitFirst 5 r3).1
            have hr3_eq : r3 = c₃ := hsp3.2
            rw [hr3_eq] at hz3 hy_ts_eq hy_sd_odd
            rw [b3ChunkSum_append, b3ChunkSum_append, b3ChunkSum_append] at hy_ts_eq hy_sd_odd
            have hz3_eq : z3 = b3ChunkVal d₃ c₃ := b3Realizes_no_cap hsp3.1 hz3
            rw [hz3_eq] at hsx_eq3 hs3_ge2_z
            have hsd3_pos : 1 ≤ b3ChunkSum d₃ c₃ := b3ChunkSum_pos hd₃ c₃
            have hcb : checkB3Bot tree S_max ups checkR4 v
                ⟨d₀, c₀, b3ChunkSum d₀ c₀, b3ChunkVal d₀ c₀, b3ChunkTop c₀⟩ = true := by
              rw [← hd0_match] at hck
              exact b3AllChunks_sound hsp0.1 (by rcases hd₀ with rfl | rfl <;> omega) hck
            unfold checkB3Bot at hcb
            rw [b3_makeBot_some hx0_eq hx0_pos hx0_m3 (by omega)] at hcb
            simp only [Bool.and_eq_true] at hcb
            have h4b := hcb.2
            simp only [hR4, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h4b
            have hskip_b : (decide (S_max - 3 < b3ChunkSum d₀ c₀) ||
                decide (S_max - 6 < w12TritSum x₀)) = false := by
              simp [show ¬ S_max - 3 < b3ChunkSum d₀ c₀ by omega,
                    show ¬ S_max - 6 < w12TritSum x₀ by omega]
            simp only [hskip_b, Bool.false_eq_true, ↓reduceIte] at h4b
            have hu1_has := b3_has_up hS3 hups1 hups2 hd₁ hsp1.1 (by omega) (by omega)
            have hu2_has := b3_has_up hS3 hups1 hups2 hd₂ hsp2.1 (by omega) (by omega)
            have hu3_has := b3_has_up hS3 hups1 hups2 hd₃ hsp3.1 (by omega) (by omega)
            have h4u1 := B3UpBst.all_of_has h4b hu1_has
            have hskip_u1 : (decide (S_max - 2 < b3ChunkSum d₀ c₀ + b3ChunkSum d₁ c₁) ||
                decide (S_max - 4 < w12TritSum x₀ + w12TritSum (2 ^ v * b3ChunkVal d₁ c₁))) = false := by
              simp [show ¬ S_max - 2 < b3ChunkSum d₀ c₀ + b3ChunkSum d₁ c₁ by omega,
                    show ¬ S_max - 4 < w12TritSum x₀ + w12TritSum (2 ^ v * b3ChunkVal d₁ c₁) by omega]
            simp only [hskip_u1, Bool.false_eq_true, ↓reduceIte] at h4u1
            have h4u2 := B3UpBst.all_of_has h4u1 hu2_has
            have hskip_u2 : (decide (S_max - 1 < b3ChunkSum d₀ c₀ + b3ChunkSum d₁ c₁ + b3ChunkSum d₂ c₂) ||
                decide (S_max - 2 < w12TritSum x₀ + w12TritSum (2 ^ v * b3ChunkVal d₁ c₁) +
                  w12TritSum (2 ^ v * b3ChunkVal d₂ c₂))) = false := by
              simp [show ¬ S_max - 1 < b3ChunkSum d₀ c₀ + b3ChunkSum d₁ c₁ + b3ChunkSum d₂ c₂ by omega,
                    show ¬ S_max - 2 < w12TritSum x₀ + w12TritSum (2 ^ v * b3ChunkVal d₁ c₁) +
                      w12TritSum (2 ^ v * b3ChunkVal d₂ c₂) by omega]
            simp only [hskip_u2, Bool.false_eq_true, ↓reduceIte] at h4u2
            have h4u3 := B3UpBst.all_of_has h4u2 hu3_has
            have hskip_u3 : (decide (S_max < b3ChunkSum d₀ c₀ + b3ChunkSum d₁ c₁ + b3ChunkSum d₂ c₂ + b3ChunkSum d₃ c₃) ||
                ((b3ChunkSum d₀ c₀ + b3ChunkSum d₁ c₁ + b3ChunkSum d₂ c₂ + b3ChunkSum d₃ c₃) % 2 == 0) ||
                decide (S_max < w12TritSum x₀ + w12TritSum (2 ^ v * b3ChunkVal d₁ c₁) +
                  w12TritSum (2 ^ v * b3ChunkVal d₂ c₂) + w12TritSum (2 ^ v * b3ChunkVal d₃ c₃))) = false := by
              simp [show ¬ S_max < b3ChunkSum d₀ c₀ + b3ChunkSum d₁ c₁ + b3ChunkSum d₂ c₂ + b3ChunkSum d₃ c₃ by omega,
                    show (b3ChunkSum d₀ c₀ + b3ChunkSum d₁ c₁ + b3ChunkSum d₂ c₂ + b3ChunkSum d₃ c₃) % 2 ≠ 0 by omega,
                    show ¬ S_max < w12TritSum x₀ + w12TritSum (2 ^ v * b3ChunkVal d₁ c₁) +
                      w12TritSum (2 ^ v * b3ChunkVal d₂ c₂) + w12TritSum (2 ^ v * b3ChunkVal d₃ c₃) by omega]
            simp only [hskip_u3, Bool.false_eq_true, ↓reduceIte] at h4u3
            obtain ⟨hd3', hr3', hp3'⟩ := b3GapsOf_sound (C := 5) (by decide)
              (Nat.mul_pos (Nat.two_pow_pos v) (b3ChunkVal_pos hd₃ c₃))
              (b3_two_pow_mul_mod_three_ne_zero hd₃ hsp3.1)
            have hr3'_z : B3Realizes 5 (b3GapsOf 5 (2 ^ v * b3ChunkVal d₃ c₃)).1
                (b3GapsOf 5 (2 ^ v * b3ChunkVal d₃ c₃)).2 (2 ^ v * z3) := by rw [hz3_eq]; exact hr3'
            obtain ⟨ng3, hng3_lo, hng3_hi, hreal_m2⟩ := hcat3 _ _ hr3'_z
            obtain ⟨ng2, hng2_lo, hng2_hi, hreal_m1⟩ := hcat2 _ _ hreal_m2
            obtain ⟨ng1, hng1_lo, hng1_hi, hreal'⟩ := hcat1 _ _ hreal_m1
            have hrank1 := checkRange_sound h4u3 hng1_lo hng1_hi
            have hrank2 := checkRange_sound hrank1 hng2_lo hng2_hi
            have hrank3 := checkRange_sound hrank2 hng3_lo hng3_hi
            rw [decide_eq_true_eq] at hrank3
            obtain ⟨hd0', _, hp0'⟩ := b3GapsOf_sound (C := 5) (by decide) hx0_pos hx0_m3
            obtain ⟨hd1', _, hp1'⟩ := b3GapsOf_sound (C := 5) (by decide)
              (Nat.mul_pos (Nat.two_pow_pos v) (b3ChunkVal_pos hd₁ c₁))
              (b3_two_pow_mul_mod_three_ne_zero hd₁ hsp1.1)
            obtain ⟨hd2', _, hp2'⟩ := b3GapsOf_sound (C := 5) (by decide)
              (Nat.mul_pos (Nat.two_pow_pos v) (b3ChunkVal_pos hd₂ c₂))
              (b3_two_pow_mul_mod_three_ne_zero hd₂ hsp2.1)
            have hassoc_src : c₀ ++ (5, d₁) :: (c₁ ++ (5, d₂) :: (c₂ ++ (5, d₃) :: c₃)) =
                c₀ ++ (5, d₁) :: c₁ ++ (5, d₂) :: c₂ ++ (5, d₃) :: c₃ := by simp [List.append_assoc]
            have hassoc_dst : (b3GapsOf 5 x₀).2 ++
                (ng1, (b3GapsOf 5 (2 ^ v * b3ChunkVal d₁ c₁)).1) ::
                  ((b3GapsOf 5 (2 ^ v * b3ChunkVal d₁ c₁)).2 ++
                    (ng2, (b3GapsOf 5 (2 ^ v * b3ChunkVal d₂ c₂)).1) ::
                      ((b3GapsOf 5 (2 ^ v * b3ChunkVal d₂ c₂)).2 ++
                        (ng3, (b3GapsOf 5 (2 ^ v * b3ChunkVal d₃ c₃)).1) ::
                          (b3GapsOf 5 (2 ^ v * b3ChunkVal d₃ c₃)).2)) =
                (b3GapsOf 5 x₀).2 ++
                  (ng1, (b3GapsOf 5 (2 ^ v * b3ChunkVal d₁ c₁)).1) ::
                    (b3GapsOf 5 (2 ^ v * b3ChunkVal d₁ c₁)).2 ++
                  (ng2, (b3GapsOf 5 (2 ^ v * b3ChunkVal d₂ c₂)).1) ::
                    (b3GapsOf 5 (2 ^ v * b3ChunkVal d₂ c₂)).2 ++
                  (ng3, (b3GapsOf 5 (2 ^ v * b3ChunkVal d₃ c₃)).1) ::
                    (b3GapsOf 5 (2 ^ v * b3ChunkVal d₃ c₃)).2 := by simp [List.append_assoc]
            have hvalid' : ∀ p ∈ (b3GapsOf 5 x₀).2 ++
                (ng1, (b3GapsOf 5 (2 ^ v * b3ChunkVal d₁ c₁)).1) ::
                  ((b3GapsOf 5 (2 ^ v * b3ChunkVal d₁ c₁)).2 ++
                    (ng2, (b3GapsOf 5 (2 ^ v * b3ChunkVal d₂ c₂)).1) ::
                      ((b3GapsOf 5 (2 ^ v * b3ChunkVal d₂ c₂)).2 ++
                        (ng3, (b3GapsOf 5 (2 ^ v * b3ChunkVal d₃ c₃)).1) ::
                          (b3GapsOf 5 (2 ^ v * b3ChunkVal d₃ c₃)).2)),
                1 ≤ p.1 ∧ p.1 ≤ 5 ∧ (p.2 = 1 ∨ p.2 = 2) := by
              intro p hp; rcases List.mem_append.mp hp with h | h
              · exact hp0' p h
              · rcases List.mem_cons.mp h with rfl | h
                · exact ⟨by omega, hng1_hi, hd1'⟩
                · rcases List.mem_append.mp h with h | h
                  · exact hp1' p h
                  · rcases List.mem_cons.mp h with rfl | h
                    · exact ⟨by omega, hng2_hi, hd2'⟩
                    · rcases List.mem_append.mp h with h | h
                      · exact hp2' p h
                      · rcases List.mem_cons.mp h with rfl | h
                        · exact ⟨by omega, hng3_hi, hd3'⟩
                        · exact hp3' p h
            rw [← hassoc_dst, ← hassoc_src] at hrank3
            exact ⟨_, _, hreal', hd0', hvalid', by rwa [hps_eq, hr1_eq, hr2_eq, hr3_eq]⟩
          | some dr4 =>
            rcases dr4 with ⟨d₄, r4⟩
            rw [h3] at hsp3
            set c₃ := (b3SplitFirst 5 r3).1
            obtain ⟨hr3_eq, _, _⟩ := hsp3.2
            rw [hr3_eq] at hz3
            obtain ⟨_, z4, hz4, hsx_eq4, _⟩ :=
              b3_mul2pow_carry_isolation h2v hCL hd₃ hsp3.1 hz3
            have hs3_ge2 : 2 ≤ w12TritSum (2 ^ v * b3ChunkVal d₃ c₃) :=
              w12TritSum_two_pow_mul_ge_two hv (b3ChunkVal_pos hd₃ c₃)
            have hs4_ge2 : 2 ≤ w12TritSum (2 ^ v * z4) :=
              w12TritSum_two_pow_mul_ge_two hv (b3Realizes_props hz4).2.1
            omega

private def b3Tree56 : RankBst :=
  open RankBst in
  N 337 1 (N 225 1 (N 157 1 (N 31 5 (N 21 2 (N 17 3 (N 15 4 (L 13 5) (E)) (L 19 4)) (N 27 5 (N
  25 6 (L 23 9) (E)) (L 29 4))) (N 141 1 (N 137 2 (N 135 5 (L 133 8) (E)) (L 139 1)) (N 149 1
  (L 147 4) (L 155 4)))) (N 189 3 (N 177 3 (N 163 1 (N 161 1 (L 159 1) (E)) (L 167 2)) (N 183 1
  (N 181 1 (L 179 1) (E)) (L 185 1))) (N 207 1 (N 203 1 (N 201 1 (L 199 3) (E)) (L 205 1)) (N
  221 3 (L 211 1) (L 223 1))))) (N 295 1 (N 277 2 (N 265 7 (N 233 1 (N 229 1 (L 227 1) (E)) (L
  255 6)) (N 271 1 (N 269 1 (L 267 7) (E)) (L 273 1))) (N 287 6 (N 283 1 (N 281 1 (L 279 1)
  (E)) (L 285 1)) (N 291 1 (L 289 3) (L 293 1)))) (N 317 1 (N 307 1 (N 303 1 (N 301 1 (L 299 3)
  (E)) (L 305 1)) (N 313 1 (N 311 3 (L 309 2) (E)) (L 315 1))) (N 329 1 (N 325 1 (N 323 1 (L
  321 2) (E)) (L 327 1)) (N 333 3 (L 331 2) (L 335 1)))))) (N 1961 1 (N 1509 1 (N 359 1 (N 349
  1 (N 345 1 (N 343 2 (L 339 1) (E)) (L 347 1)) (N 355 3 (N 353 2 (L 351 1) (E)) (L 357 1))) (N
  1479 1 (N 1475 3 (N 1465 2 (L 361 1) (E)) (L 1477 3)) (N 1483 1 (L 1481 1) (L 1487 1)))) (N
  1725 1 (N 1707 2 (N 1587 1 (N 1553 1 (L 1531 1) (E)) (L 1609 1)) (N 1721 1 (N 1719 1 (L 1717
  2) (E)) (L 1723 1))) (N 1827 2 (N 1773 1 (N 1751 1 (L 1729 1) (E)) (L 1795 1)) (N 1949 2 (L
  1829 2) (L 1959 2))))) (N 2311 1 (N 2201 2 (N 1993 1 (N 1967 1 (N 1965 1 (L 1963 1) (E)) (L
  1971 1)) (N 2069 1 (N 2037 1 (L 2015 1) (E)) (L 2191 2))) (N 2213 1 (N 2207 1 (N 2205 1 (L
  2203 1) (E)) (L 2209 1)) (N 2257 1 (L 2235 1) (L 2279 1)))) (N 2521 1 (N 2449 1 (N 2445 1 (N
  2443 2 (L 2433 2) (E)) (L 2447 1)) (N 2477 1 (N 2455 1 (L 2451 1) (E)) (L 2499 1))) (N 2819 2
  (N 2797 2 (N 2795 4 (L 2553 1) (E)) (L 2817 1)) (N 3059 4 (L 3039 2) (L 3061 6))))))

private def b3Tree74 : RankBst :=
  open RankBst in
  N 18977 1 (N 3291 3 (N 2443 2 (N 1475 6 (N 261 1 (N 163 1 (N 137 2 (N 25 12 (N 19 7 (N 15 10
  (L 13 8) (L 17 6)) (N 23 15 (L 21 3) (E))) (N 31 8 (N 29 7 (L 27 11) (E)) (N 135 10 (L 133
  14) (E)))) (N 151 1 (N 145 1 (N 141 2 (L 139 2) (E)) (N 149 1 (L 147 7) (E))) (N 157 1 (N 155
  7 (L 153 1) (E)) (N 161 1 (L 159 1) (E))))) (N 205 1 (N 183 1 (N 177 8 (N 171 2 (L 167 5)
  (E)) (N 181 1 (L 179 1) (E))) (N 199 6 (N 189 6 (L 185 1) (E)) (N 203 1 (L 201 1) (E)))) (N
  227 1 (N 221 3 (N 211 2 (L 207 1) (E)) (N 225 1 (L 223 1) (E))) (N 255 8 (N 233 2 (L 229 1)
  (E)) (N 259 1 (L 257 6) (E)))))) (N 313 1 (N 287 11 (N 273 2 (N 267 9 (N 265 13 (L 263 1)
  (E)) (N 271 2 (L 269 7) (E))) (N 281 3 (N 279 4 (L 277 5) (E)) (N 285 4 (L 283 2) (E)))) (N
  301 1 (N 293 1 (N 291 1 (L 289 9) (E)) (N 299 5 (L 295 1) (E))) (N 307 1 (N 305 1 (L 303 1)
  (E)) (N 311 6 (L 309 5) (E))))) (N 339 1 (N 327 1 (N 321 4 (N 317 1 (L 315 1) (E)) (N 325 1
  (L 323 1) (E))) (N 333 3 (N 331 2 (L 329 1) (E)) (N 337 1 (L 335 1) (E)))) (N 353 2 (N 347 1
  (N 345 1 (L 343 2) (E)) (N 351 1 (L 349 1) (E))) (N 359 1 (N 357 1 (L 355 3) (E)) (N 1465 8
  (L 361 1) (E))))))) (N 1833 3 (N 1625 1 (N 1585 4 (N 1509 4 (N 1483 2 (N 1479 4 (L 1477 6) (L
  1481 2)) (N 1497 3 (L 1487 6) (E))) (N 1541 1 (N 1531 1 (L 1519 1) (E)) (N 1563 1 (L 1553 1)
  (E)))) (N 1599 1 (N 1591 1 (N 1589 1 (L 1587 1) (E)) (N 1597 2 (L 1593 1) (E))) (N 1619 2 (N
  1609 1 (L 1607 2) (E)) (N 1623 1 (L 1621 4) (E))))) (N 1725 1 (N 1673 1 (N 1641 2 (N 1629 2
  (L 1627 1) (E)) (N 1651 1 (L 1645 1) (E))) (N 1719 2 (N 1717 7 (L 1707 5) (E)) (N 1723 1 (L
  1721 1) (E)))) (N 1783 1 (N 1751 1 (N 1739 7 (L 1729 1) (E)) (N 1773 1 (L 1761 1) (E))) (N
  1827 4 (N 1805 1 (L 1795 1) (E)) (N 1831 4 (L 1829 5) (E)))))) (N 2081 3 (N 1981 4 (N 1959 5
  (N 1841 2 (N 1839 2 (L 1835 2) (E)) (N 1949 2 (L 1851 2) (E))) (N 1965 1 (N 1963 1 (L 1961 2)
  (E)) (N 1971 1 (L 1967 1) (E)))) (N 2047 1 (N 2015 1 (N 2003 1 (L 1993 1) (E)) (N 2037 1 (L
  2025 1) (E))) (N 2073 1 (N 2071 1 (L 2069 3) (E)) (N 2077 1 (L 2075 1) (E))))) (N 2257 1 (N
  2207 1 (N 2201 2 (N 2191 2 (L 2083 4) (E)) (N 2205 1 (L 2203 2) (E))) (N 2223 3 (N 2213 1 (L
  2209 1) (E)) (N 2245 1 (L 2235 1) (E)))) (N 2315 1 (N 2289 1 (N 2279 1 (L 2267 1) (E)) (N
  2313 1 (L 2311 1) (E))) (N 2323 4 (N 2319 1 (L 2317 1) (E)) (N 2433 2 (L 2325 2) (E))))))))
  (N 3055 1 (N 2939 2 (N 2807 2 (N 2553 1 (N 2477 1 (N 2451 1 (N 2447 1 (L 2445 2) (L 2449 1))
  (N 2465 3 (L 2455 1) (E))) (N 2509 1 (N 2499 1 (L 2487 1) (E)) (N 2531 1 (L 2521 1) (E)))) (N
  2567 2 (N 2559 1 (N 2557 1 (L 2555 1) (E)) (N 2565 2 (L 2561 1) (E))) (N 2799 5 (N 2797 2 (L
  2795 9) (E)) (N 2803 1 (L 2801 1) (E))))) (N 2883 1 (N 2825 1 (N 2819 3 (N 2817 1 (L 2809 2)
  (E)) (N 2823 1 (L 2821 3) (E))) (N 2851 1 (N 2839 1 (L 2829 3) (E)) (N 2873 1 (L 2861 1)
  (E)))) (N 2925 3 (N 2919 6 (N 2917 12 (L 2895 1) (E)) (N 2923 5 (L 2921 5) (E))) (N 2931 7 (N
  2929 13 (L 2927 10) (E)) (N 2935 6 (L 2933 6) (E)))))) (N 2991 1 (N 2965 1 (N 2951 2 (N 2945
  1 (N 2943 1 (L 2941 2) (E)) (N 2949 3 (L 2947 1) (E))) (N 2957 2 (N 2955 2 (L 2953 4) (E)) (N
  2963 1 (L 2961 2) (E)))) (N 2977 1 (N 2971 4 (N 2969 1 (L 2967 1) (E)) (N 2975 1 (L 2973 2)
  (E))) (N 2985 1 (N 2983 2 (L 2979 1) (E)) (N 2989 1 (L 2987 1) (E))))) (N 3017 1 (N 3005 2 (N
  2997 1 (N 2995 1 (L 2993 1) (E)) (N 3001 1 (L 2999 1) (E))) (N 3011 1 (N 3009 1 (L 3007 1)
  (E)) (N 3015 1 (L 3013 1) (E)))) (N 3041 1 (N 3023 1 (N 3021 1 (L 3019 1) (E)) (N 3039 2 (L
  3037 5) (E))) (N 3049 3 (N 3045 1 (L 3043 1) (E)) (N 3053 1 (L 3051 3) (E))))))) (N 3173 1 (N
  3109 1 (N 3083 1 (N 3071 3 (N 3063 3 (N 3059 4 (L 3057 1) (L 3061 9)) (N 3067 2 (L 3065 2)
  (E))) (N 3077 1 (N 3075 1 (L 3073 1) (E)) (N 3081 4 (L 3079 1) (E)))) (N 3097 1 (N 3089 1 (N
  3087 1 (L 3085 2) (E)) (N 3095 1 (L 3093 3) (E))) (N 3103 2 (N 3101 1 (L 3099 1) (E)) (N 3107
  1 (L 3105 1) (E))))) (N 3137 2 (N 3123 1 (N 3117 1 (N 3115 2 (L 3111 1) (E)) (N 3121 1 (L
  3119 1) (E))) (N 3129 1 (N 3127 1 (L 3125 2) (E)) (N 3133 1 (L 3131 1) (E)))) (N 3161 1 (N
  3143 1 (N 3141 1 (L 3139 1) (E)) (N 3159 4 (L 3145 1) (E))) (N 3167 1 (N 3165 1 (L 3163 1)
  (E)) (N 3171 4 (L 3169 7) (E)))))) (N 3227 1 (N 3199 1 (N 3187 1 (N 3181 4 (N 3177 1 (L 3175
  1) (E)) (N 3185 1 (L 3183 1) (E))) (N 3193 1 (N 3191 1 (L 3189 1) (E)) (N 3197 1 (L 3195 1)
  (E)))) (N 3213 1 (N 3207 1 (N 3205 1 (L 3203 1) (E)) (N 3211 1 (L 3209 1) (E))) (N 3219 1 (N
  3217 1 (L 3215 1) (E)) (N 3225 1 (L 3221 1) (E))))) (N 3253 1 (N 3239 1 (N 3233 1 (N 3231 1
  (L 3229 1) (E)) (N 3237 1 (L 3235 1) (E))) (N 3247 1 (N 3243 1 (L 3241 1) (E)) (N 3251 1 (L
  3249 1) (E)))) (N 3265 1 (N 3259 1 (N 3257 1 (L 3255 1) (E)) (N 3263 1 (L 3261 1) (E))) (N
  3283 1 (N 3281 3 (L 3279 3) (E)) (N 3287 1 (L 3285 1) (E))))))))) (N 3749 1 (N 3525 1 (N 3409
  1 (N 3345 1 (N 3319 1 (N 3305 1 (N 3299 1 (N 3295 1 (L 3293 3) (L 3297 1)) (N 3303 1 (L 3301
  1) (E))) (N 3313 1 (N 3309 1 (L 3307 1) (E)) (N 3317 1 (L 3315 1) (E)))) (N 3331 1 (N 3325 1
  (N 3323 1 (L 3321 1) (E)) (N 3329 1 (L 3327 1) (E))) (N 3339 1 (N 3337 1 (L 3335 1) (E)) (N
  3343 1 (L 3341 1) (E))))) (N 3371 1 (N 3359 1 (N 3351 1 (N 3349 1 (L 3347 1) (E)) (N 3357 1
  (L 3353 1) (E))) (N 3365 1 (N 3363 1 (L 3361 1) (E)) (N 3369 1 (L 3367 1) (E)))) (N 3385 1 (N
  3379 1 (N 3375 1 (L 3373 1) (E)) (N 3383 1 (L 3381 1) (E))) (N 3403 1 (N 3401 8 (L 3387 1)
  (E)) (N 3407 1 (L 3405 1) (E)))))) (N 3461 1 (N 3435 1 (N 3423 2 (N 3415 1 (N 3413 2 (L 3411
  3) (E)) (N 3419 1 (L 3417 1) (E))) (N 3429 1 (N 3427 1 (L 3425 1) (E)) (N 3433 1 (L 3431 1)
  (E)))) (N 3449 1 (N 3441 1 (N 3439 1 (L 3437 1) (E)) (N 3447 1 (L 3445 1) (E))) (N 3455 3 (N
  3453 1 (L 3451 1) (E)) (N 3459 1 (L 3457 1) (E))))) (N 3489 1 (N 3475 1 (N 3469 1 (N 3467 1
  (L 3463 1) (E)) (N 3473 1 (L 3471 1) (E))) (N 3481 1 (N 3479 1 (L 3477 1) (E)) (N 3485 1 (L
  3483 1) (E)))) (N 3501 1 (N 3495 1 (N 3493 1 (L 3491 1) (E)) (N 3499 1 (L 3497 1) (E))) (N
  3507 1 (N 3505 1 (L 3503 1) (E)) (N 3523 5 (L 3521 4) (E))))))) (N 3645 1 (N 3581 1 (N 3555 1
  (N 3541 1 (N 3535 2 (N 3529 1 (L 3527 1) (L 3533 2)) (N 3539 1 (L 3537 1) (E))) (N 3547 1 (N
  3545 1 (L 3543 1) (E)) (N 3551 1 (L 3549 1) (E)))) (N 3567 1 (N 3561 1 (N 3559 1 (L 3557 1)
  (E)) (N 3565 1 (L 3563 1) (E))) (N 3573 1 (N 3571 1 (L 3569 1) (E)) (N 3579 1 (L 3577 1)
  (E))))) (N 3607 1 (N 3593 1 (N 3587 1 (N 3585 1 (L 3583 1) (E)) (N 3591 1 (L 3589 1) (E))) (N
  3601 1 (N 3599 1 (L 3595 1) (E)) (N 3605 1 (L 3603 1) (E)))) (N 3621 1 (N 3613 1 (N 3611 1 (L
  3609 1) (E)) (N 3617 1 (L 3615 1) (E))) (N 3627 1 (N 3625 1 (L 3623 1) (E)) (N 3643 5 (L 3629
  1) (E)))))) (N 3697 3 (N 3671 1 (N 3657 1 (N 3651 1 (N 3649 1 (L 3647 1) (E)) (N 3655 2 (L
  3653 3) (E))) (N 3665 2 (N 3661 1 (L 3659 1) (E)) (N 3669 1 (L 3667 1) (E)))) (N 3683 1 (N
  3677 1 (N 3675 1 (L 3673 1) (E)) (N 3681 1 (L 3679 1) (E))) (N 3691 1 (N 3689 1 (L 3687 1)
  (E)) (N 3695 1 (L 3693 1) (E))))) (N 3723 1 (N 3711 1 (N 3703 1 (N 3701 1 (L 3699 1) (E)) (N
  3709 1 (L 3705 1) (E))) (N 3717 1 (N 3715 1 (L 3713 1) (E)) (N 3721 1 (L 3719 1) (E)))) (N
  3737 1 (N 3731 1 (N 3727 1 (L 3725 1) (E)) (N 3735 1 (L 3733 1) (E))) (N 3743 1 (N 3741 1 (L
  3739 1) (E)) (N 3747 1 (L 3745 1) (E)))))))) (N 3985 1 (N 3869 1 (N 3815 1 (N 3789 1 (N 3777
  2 (N 3769 1 (N 3765 3 (L 3763 5) (L 3767 1)) (N 3775 2 (L 3771 1) (E))) (N 3783 1 (N 3781 1
  (L 3779 1) (E)) (N 3787 1 (L 3785 1) (E)))) (N 3803 1 (N 3797 1 (N 3793 1 (L 3791 1) (E)) (N
  3801 1 (L 3799 1) (E))) (N 3809 1 (N 3807 1 (L 3805 1) (E)) (N 3813 1 (L 3811 1) (E))))) (N
  3843 1 (N 3829 1 (N 3823 1 (N 3821 1 (L 3819 1) (E)) (N 3827 1 (L 3825 1) (E))) (N 3835 1 (N
  3833 1 (L 3831 1) (E)) (N 3841 1 (L 3837 1) (E)))) (N 3855 1 (N 3849 1 (N 3847 1 (L 3845 1)
  (E)) (N 3853 1 (L 3851 1) (E))) (N 3863 1 (N 3859 1 (L 3857 1) (E)) (N 3867 1 (L 3865 1)
  (E)))))) (N 3933 1 (N 3907 2 (N 3893 1 (N 3887 1 (N 3885 4 (L 3871 1) (E)) (N 3891 1 (L 3889
  1) (E))) (N 3899 1 (N 3897 2 (L 3895 3) (E)) (N 3903 1 (L 3901 1) (E)))) (N 3919 1 (N 3913 1
  (N 3911 1 (L 3909 1) (E)) (N 3917 1 (L 3915 1) (E))) (N 3925 1 (N 3923 1 (L 3921 1) (E)) (N
  3931 1 (L 3929 1) (E))))) (N 3959 1 (N 3945 1 (N 3939 3 (N 3937 1 (L 3935 1) (E)) (N 3943 1
  (L 3941 1) (E))) (N 3953 1 (N 3951 1 (L 3947 1) (E)) (N 3957 1 (L 3955 1) (E)))) (N 3973 1 (N
  3965 1 (N 3963 1 (L 3961 1) (E)) (N 3969 1 (L 3967 1) (E))) (N 3979 1 (N 3977 1 (L 3975 1)
  (E)) (N 3983 1 (L 3981 1) (E))))))) (N 17689 1 (N 16359 3 (N 16249 2 (N 16227 3 (N 3991 1 (N
  3989 1 (L 3987 1) (E)) (N 16119 3 (L 16117 3) (E))) (N 16241 1 (N 16239 2 (L 16237 5) (E)) (N
  16245 1 (L 16243 1) (E)))) (N 16271 2 (N 16263 6 (N 16261 3 (L 16259 5) (E)) (N 16267 2 (L
  16265 2) (E))) (N 16303 2 (N 16293 2 (L 16281 4) (E)) (N 16325 2 (L 16315 2) (E))))) (N 17437
  1 (N 16843 1 (N 16601 2 (N 16469 2 (L 16361 2) (E)) (N 16711 3 (L 16603 2) (E))) (N 17085 1
  (N 16953 2 (L 16845 1) (E)) (N 17195 2 (L 17087 1) (E)))) (N 17491 3 (N 17461 1 (N 17459 1 (L
  17447 2) (E)) (N 17481 1 (L 17469 1) (E))) (N 17525 1 (N 17503 1 (L 17493 1) (E)) (N 17679 1
  (L 17559 1) (E)))))) (N 18173 1 (N 17865 1 (N 17803 1 (N 17711 1 (N 17703 1 (L 17701 1) (E))
  (N 17801 1 (L 17799 4) (E))) (N 17821 2 (N 17807 1 (L 17805 1) (E)) (N 17843 2 (L 17823 1)
  (E)))) (N 18043 1 (N 17931 2 (N 17921 1 (L 17887 1) (E)) (N 18041 2 (L 17953 2) (E))) (N
  18049 1 (N 18047 1 (L 18045 1) (E)) (N 18163 1 (L 18065 1) (E))))) (N 18905 1 (N 18781 3 (N
  18415 1 (N 18405 1 (L 18195 1) (E)) (N 18779 4 (L 18437 1) (E))) (N 18899 3 (N 18889 1 (L
  18791 2) (E)) (N 18903 1 (L 18901 1) (E)))) (N 18927 1 (N 18921 3 (N 18911 1 (L 18907 1) (E))
  (N 18925 1 (L 18923 2) (E))) (N 18943 3 (N 18933 1 (L 18929 1) (E)) (N 18965 1 (L 18955 1)
  (E)))))))))) (N 36919 1 (N 31011 1 (N 24345 1 (N 21617 1 (N 20155 2 (N 19857 1 (N 19373 1 (N
  19131 1 (N 19021 1 (L 18987 1) (L 19023 1)) (N 19265 1 (L 19263 1) (E))) (N 19615 1 (N 19507
  1 (L 19505 1) (E)) (N 19749 1 (L 19747 1) (E)))) (N 20117 1 (N 20111 2 (N 20109 2 (L 20099 1)
  (E)) (N 20115 2 (L 20113 1) (E))) (N 20131 2 (N 20123 1 (L 20121 2) (E)) (N 20153 9 (L 20143
  3) (E))))) (N 21563 1 (N 20705 2 (N 20219 1 (N 20187 1 (L 20165 1) (E)) (N 20373 2 (L 20221
  1) (E))) (N 21453 2 (N 21443 2 (L 21441 3) (E)) (N 21561 2 (L 21551 1) (E)))) (N 21585 2 (N
  21569 1 (N 21567 1 (L 21565 1) (E)) (N 21583 2 (L 21573 1) (E))) (N 21591 1 (N 21589 1 (L
  21587 1) (E)) (N 21605 2 (L 21595 1) (E)))))) (N 22827 1 (N 22277 1 (N 21793 1 (N 21649 1 (N
  21639 1 (L 21627 1) (E)) (N 21685 1 (L 21683 1) (E))) (N 22035 1 (N 21927 1 (L 21925 1) (E))
  (N 22169 1 (L 22167 1) (E)))) (N 22773 3 (N 22519 1 (N 22411 1 (L 22409 1) (E)) (N 22771 1 (L
  22761 1) (E))) (N 22779 1 (N 22777 1 (L 22775 1) (E)) (N 22805 1 (L 22783 1) (E))))) (N 24235
  1 (N 24213 1 (N 24103 3 (N 22881 1 (L 22849 1) (E)) (N 24115 2 (L 24105 2) (E))) (N 24227 1
  (N 24225 1 (L 24223 2) (E)) (N 24231 1 (L 24229 1) (E)))) (N 24257 1 (N 24249 1 (N 24247 2 (L
  24245 2) (E)) (N 24253 1 (L 24251 1) (E))) (N 24289 1 (N 24279 1 (L 24267 2) (E)) (N 24311 1
  (L 24301 1) (E))))))) (N 27359 1 (N 26777 1 (N 25433 1 (N 24831 1 (N 24589 1 (N 24455 1 (L
  24347 1) (L 24587 1)) (N 24829 1 (L 24697 1) (E))) (N 25073 1 (N 25071 1 (L 24939 1) (E)) (N
  25423 1 (L 25181 1) (E)))) (N 25467 1 (N 25439 1 (N 25437 1 (L 25435 1) (E)) (N 25445 1 (L
  25441 1) (E))) (N 25543 1 (N 25511 1 (L 25489 1) (E)) (N 26767 2 (L 26765 3) (E))))) (N 26915
  1 (N 26893 1 (N 26887 1 (N 26885 2 (L 26875 1) (E)) (N 26891 1 (L 26889 1) (E))) (N 26909 2
  (N 26907 2 (L 26897 1) (E)) (N 26913 1 (L 26911 1) (E)))) (N 26973 1 (N 26941 1 (N 26929 2 (L
  26919 1) (E)) (N 26963 1 (L 26951 1) (E))) (N 27117 1 (N 27009 1 (L 27007 1) (E)) (N 27251 1
  (L 27249 1) (E)))))) (N 30759 3 (N 28103 1 (N 27843 1 (N 27601 1 (N 27493 1 (L 27491 1) (E))
  (N 27735 1 (L 27733 1) (E))) (N 28097 1 (N 28095 1 (L 28085 1) (E)) (N 28101 1 (L 28099 1)
  (E)))) (N 30747 1 (N 28151 1 (N 28129 1 (L 28107 1) (E)) (N 28205 1 (L 28173 1) (E))) (N
  30753 1 (N 30751 1 (L 30749 3) (E)) (N 30757 2 (L 30755 1) (E))))) (N 30823 1 (N 30779 2 (N
  30773 1 (N 30771 1 (L 30769 1) (E)) (N 30777 1 (L 30775 1) (E))) (N 30801 1 (N 30791 1 (L
  30781 2) (E)) (N 30813 1 (L 30803 1) (E)))) (N 30869 1 (N 30845 1 (N 30835 1 (L 30825 1) (E))
  (N 30867 1 (L 30847 1) (E))) (N 30989 1 (N 30891 1 (L 30889 1) (E)) (N 31001 1 (L 30999 3)
  (E)))))))) (N 33925 2 (N 32149 2 (N 31595 1 (N 31077 1 (N 31033 1 (N 31019 1 (N 31015 1 (L
  31013 1) (L 31017 1)) (N 31023 1 (L 31021 2) (E))) (N 31055 1 (N 31045 1 (L 31043 1) (E)) (N
  31067 1 (L 31065 1) (E)))) (N 31243 1 (N 31109 1 (N 31089 1 (L 31087 1) (E)) (N 31133 2 (L
  31111 2) (E))) (N 31375 1 (N 31353 1 (L 31351 1) (E)) (N 31593 1 (L 31485 1) (E))))) (N 32101
  4 (N 32077 8 (N 31835 1 (N 31727 1 (L 31617 1) (E)) (N 31859 1 (L 31837 1) (E))) (N 32083 2
  (N 32081 2 (L 32079 6) (E)) (N 32099 4 (L 32085 2) (E)))) (N 32125 2 (N 32107 2 (N 32105 2 (L
  32103 2) (E)) (N 32123 2 (L 32121 4) (E))) (N 32143 4 (N 32129 2 (L 32127 2) (E)) (N 32147 2
  (L 32145 2) (E)))))) (N 33673 2 (N 33485 1 (N 32173 2 (N 32167 2 (N 32165 3 (L 32151 2) (E))
  (N 32171 2 (L 32169 2) (E))) (N 33431 2 (N 33421 4 (L 33419 2) (E)) (N 33463 1 (L 33441 1)
  (E)))) (N 33537 1 (N 33531 3 (N 33529 4 (L 33507 1) (E)) (N 33535 1 (L 33533 2) (E))) (N
  33651 2 (N 33553 3 (L 33551 3) (E)) (N 33663 2 (L 33661 3) (E))))) (N 33729 1 (N 33685 2 (N
  33679 2 (N 33677 2 (L 33675 4) (E)) (N 33683 3 (L 33681 2) (E))) (N 33707 1 (N 33705 1 (L
  33695 2) (E)) (N 33727 1 (L 33717 2) (E)))) (N 33775 2 (N 33751 1 (N 33749 1 (L 33739 2) (E))
  (N 33773 2 (L 33771 3) (E))) (N 33795 2 (N 33779 1 (L 33777 1) (E)) (N 33905 1 (L 33903 2)
  (E))))))) (N 34805 1 (N 34431 1 (N 34189 1 (N 34019 1 (N 34013 1 (N 33969 1 (L 33947 1) (L
  33991 1)) (N 34017 1 (L 34015 1) (E))) (N 34145 1 (N 34037 1 (L 34021 1) (E)) (N 34167 1 (L
  34147 1) (E)))) (N 34261 1 (N 34255 1 (N 34233 1 (L 34211 1) (E)) (N 34259 1 (L 34257 1)
  (E))) (N 34387 1 (N 34279 1 (L 34263 1) (E)) (N 34409 1 (L 34389 1) (E))))) (N 34745 1 (N
  34503 1 (N 34497 1 (N 34475 1 (L 34453 1) (E)) (N 34501 1 (L 34499 1) (E))) (N 34739 5 (N
  34521 1 (L 34505 1) (E)) (N 34743 1 (L 34741 5) (E)))) (N 34769 1 (N 34763 3 (N 34761 4 (L
  34747 1) (E)) (N 34767 1 (L 34765 1) (E))) (N 34787 1 (N 34785 1 (L 34783 1) (E)) (N 34791 1
  (L 34789 1) (E)))))) (N 36367 1 (N 36103 1 (N 34829 1 (N 34811 1 (N 34809 1 (L 34807 1) (E))
  (N 34827 1 (L 34813 1) (E))) (N 34835 1 (N 34833 1 (L 34831 1) (E)) (N 36081 2 (L 35005 7)
  (E)))) (N 36195 2 (N 36169 1 (N 36147 1 (L 36125 1) (E)) (N 36193 3 (L 36191 5) (E))) (N
  36215 1 (N 36199 1 (L 36197 1) (E)) (N 36345 1 (L 36323 1) (E))))) (N 36653 1 (N 36439 1 (N
  36433 1 (N 36411 1 (L 36389 1) (E)) (N 36437 1 (L 36435 1) (E))) (N 36587 1 (N 36565 3 (L
  36441 1) (E)) (N 36631 1 (L 36609 1) (E)))) (N 36807 1 (N 36679 1 (N 36677 1 (L 36675 1) (E))
  (N 36683 1 (L 36681 1) (E))) (N 36873 1 (N 36851 1 (L 36829 1) (E)) (N 36917 1 (L 36895 1)
  (E))))))))) (N 177277 3 (N 40087 2 (N 38861 1 (N 37447 1 (N 37167 1 (N 37115 1 (N 37049 1 (N
  36923 1 (L 36921 1) (L 36925 1)) (N 37093 1 (L 37071 1) (E))) (N 37161 1 (N 37159 1 (L 37137
  1) (E)) (N 37165 1 (L 37163 1) (E)))) (N 37423 2 (N 37405 1 (N 37403 3 (L 37401 2) (E)) (N
  37409 1 (L 37407 1) (E))) (N 37429 1 (N 37427 1 (L 37425 2) (E)) (N 37445 1 (L 37431 1)
  (E))))) (N 37495 1 (N 37471 1 (N 37453 1 (N 37451 1 (L 37449 1) (E)) (N 37469 1 (L 37467 1)
  (E))) (N 37489 1 (N 37475 1 (L 37473 1) (E)) (N 37493 1 (L 37491 1) (E)))) (N 38809 1 (N
  38743 1 (N 37667 1 (L 37497 1) (E)) (N 38787 1 (L 38765 1) (E))) (N 38855 2 (N 38853 2 (L
  38831 1) (E)) (N 38859 1 (L 38857 1) (E)))))) (N 39513 1 (N 39227 1 (N 39073 1 (N 39007 1 (N
  38985 1 (L 38877 1) (E)) (N 39051 1 (L 39029 1) (E))) (N 39099 1 (N 39097 1 (L 39095 1) (E))
  (N 39103 1 (L 39101 1) (E)))) (N 39339 1 (N 39293 1 (N 39271 1 (L 39249 1) (E)) (N 39337 1 (L
  39315 1) (E))) (N 39345 1 (N 39343 1 (L 39341 1) (E)) (N 39491 1 (L 39469 1) (E))))) (N 39799
  1 (N 39585 1 (N 39579 1 (N 39557 1 (L 39535 1) (E)) (N 39583 1 (L 39581 1) (E))) (N 39733 1
  (N 39711 1 (L 39587 1) (E)) (N 39777 1 (L 39755 1) (E)))) (N 40063 2 (N 39825 1 (N 39823 1 (L
  39821 1) (E)) (N 39829 1 (L 39827 1) (E))) (N 40069 1 (N 40067 1 (L 40065 2) (E)) (N 40085 2
  (L 40071 1) (E))))))) (N 42005 1 (N 41515 2 (N 40137 1 (N 40113 1 (N 40107 1 (N 40091 1 (L
  40089 1) (L 40093 1)) (N 40111 1 (L 40109 1) (E))) (N 40131 1 (N 40129 1 (L 40115 1) (E)) (N
  40135 1 (L 40133 1) (E)))) (N 40329 1 (N 40155 1 (N 40153 1 (L 40151 1) (E)) (N 40159 1 (L
  40157 1) (E))) (N 41449 1 (N 41427 1 (L 41405 1) (E)) (N 41493 1 (L 41471 1) (E))))) (N 41759
  1 (N 41647 1 (N 41521 1 (N 41519 1 (L 41517 2) (E)) (N 41539 1 (L 41523 1) (E))) (N 41713 1
  (N 41691 1 (L 41669 1) (E)) (N 41757 1 (L 41735 1) (E)))) (N 41933 1 (N 41765 1 (N 41763 1 (L
  41761 1) (E)) (N 41911 1 (L 41889 1) (E))) (N 41999 1 (N 41977 1 (L 41955 1) (E)) (N 42003 1
  (L 42001 1) (E)))))) (N 42729 1 (N 42373 1 (N 42219 1 (N 42153 1 (N 42131 1 (L 42007 1) (E))
  (N 42197 1 (L 42175 1) (E))) (N 42245 1 (N 42243 1 (L 42241 1) (E)) (N 42249 1 (L 42247 1)
  (E)))) (N 42485 1 (N 42439 1 (N 42417 1 (L 42395 1) (E)) (N 42483 1 (L 42461 1) (E))) (N
  42491 1 (N 42489 1 (L 42487 1) (E)) (N 42727 2 (L 42725 2) (E))))) (N 42777 1 (N 42753 1 (N
  42747 2 (N 42733 1 (L 42731 1) (E)) (N 42751 1 (L 42749 2) (E))) (N 42771 1 (N 42769 1 (L
  42755 1) (E)) (N 42775 1 (L 42773 1) (E)))) (N 42813 1 (N 42795 1 (N 42793 1 (L 42791 1) (E))
  (N 42799 1 (L 42797 1) (E))) (N 42819 1 (N 42817 1 (L 42815 1) (E)) (N 42991 1 (L 42821 1)
  (E)))))))) (N 279651 1 (N 221087 1 (N 194723 1 (N 189135 1 (N 181149 1 (N 178493 1 (N 178489
  4 (L 178487 4) (L 178491 1)) (N 179939 2 (L 178495 1) (E))) (N 185263 1 (N 183811 1 (L 182601
  2) (E)) (N 187925 1 (L 186473 1) (E)))) (N 192063 1 (N 191821 1 (N 191799 1 (L 191797 1) (E))
  (N 192061 1 (L 192041 1) (E))) (N 192767 1 (N 192525 1 (L 192283 1) (E)) (N 194703 1 (L
  194483 1) (E))))) (N 209221 1 (N 206713 1 (N 199807 1 (N 197145 1 (L 194725 1) (E)) (N 206559
  1 (L 202469 1) (E))) (N 207773 1 (N 207771 1 (L 207769 1) (E)) (N 207777 1 (L 207775 1)
  (E)))) (N 217207 1 (N 213093 1 (N 211883 1 (L 210431 1) (E)) (N 215755 1 (L 214545 1) (E)))
  (N 221081 2 (N 221079 2 (L 218417 1) (E)) (N 221085 1 (L 221083 1) (E)))))) (N 250361 1 (N
  237053 1 (N 221807 1 (N 221343 1 (N 221323 1 (L 221103 2) (E)) (N 221565 2 (L 221345 2) (E)))
  (N 235841 1 (N 224007 2 (L 222049 1) (E)) (N 237051 1 (L 235995 1) (E)))) (N 241165 1 (N
  237059 1 (N 237057 1 (L 237055 1) (E)) (N 239713 1 (L 238503 1) (E))) (N 245037 1 (N 243827 1
  (L 242375 1) (E)) (N 247699 1 (L 246489 1) (E))))) (N 267785 1 (N 265277 1 (N 250367 1 (N
  250365 1 (L 250363 1) (E)) (N 265123 1 (L 250369 1) (E))) (N 266337 1 (N 266335 1 (L 266333
  1) (E)) (N 266341 1 (L 266339 1) (E)))) (N 275771 1 (N 271657 1 (N 270447 1 (L 268995 1) (E))
  (N 274319 1 (L 273109 1) (E))) (N 279645 1 (N 279643 1 (L 276981 1) (E)) (N 279649 1 (L
  279647 1) (E))))))) (N 340891 1 (N 338213 1 (N 302391 1 (N 295621 1 (N 295615 1 (N 294559 1
  (L 294405 1) (E)) (N 295619 1 (L 295617 1) (E))) (N 298277 1 (N 297067 1 (L 295623 1) (E)) (N
  300939 1 (L 299729 1) (E)))) (N 308929 1 (N 306263 1 (N 305053 1 (L 303601 1) (E)) (N 308927
  1 (L 308925 1) (E))) (N 338207 4 (N 308933 1 (L 308931 1) (E)) (N 338211 4 (L 338209 2)
  (E))))) (N 338471 1 (N 338237 1 (N 338231 2 (N 338229 1 (L 338215 1) (E)) (N 338235 1 (L
  338233 2) (E))) (N 338295 1 (N 338273 1 (L 338251 1) (E)) (N 338451 1 (L 338449 1) (E)))) (N
  338515 1 (N 338477 1 (N 338475 2 (L 338473 2) (E)) (N 338493 1 (L 338479 1) (E))) (N 338935 1
  (N 338693 1 (L 338537 1) (E)) (N 340871 1 (L 339177 1) (E)))))) (N 370175 2 (N 341355 1 (N
  341137 2 (N 341113 1 (N 341111 1 (L 340893 1) (E)) (N 341135 3 (L 341133 1) (E))) (N 341155 1
  (N 341141 1 (L 341139 1) (E)) (N 341199 1 (L 341177 1) (E)))) (N 367513 2 (N 343555 1 (N
  341839 1 (L 341597 1) (E)) (N 348879 1 (L 346217 1) (E))) (N 367755 2 (N 367753 2 (L 367733
  2) (E)) (N 370173 2 (L 370153 2) (E))))) (N 370879 2 (N 370421 2 (N 370415 4 (N 370395 2 (L
  370393 3) (E)) (N 370419 3 (L 370417 9) (E))) (N 370459 2 (N 370437 3 (L 370423 2) (E)) (N
  370637 2 (L 370481 2) (E)))) (N 426319 1 (N 375499 2 (N 372837 2 (L 371121 2) (E)) (N 397037
  1 (L 378161 2) (E))) (N 2595849 2 (N 2273747 2 (L 455601 1) (E)) (N 3240053 1 (L 2917951 2)
  (E))))))))))

private def b3Ups56Bst1 : B3UpBst :=
  open B3UpBst in
  N 26 ⟨2,[(2,2)],4,4,1,[(1,1),(1,1),(1,1)],1⟩ (N 16 ⟨1,[(3,1)],2,4,2,[(3,2)],0⟩ (N 13
  ⟨1,[(1,2)],3,4,2,[(1,1),(1,1)],1⟩ (N 2 ⟨2,[],2,2,1,[(1,1)],1⟩ (L 1 ⟨1,[],1,2,2,[],0⟩) (L 12
  ⟨1,[(1,1)],2,4,2,[(1,2)],0⟩)) (N 15 ⟨1,[(2,2)],3,4,2,[(2,1),(1,1)],1⟩ (L 14
  ⟨1,[(2,1)],2,4,2,[(2,2)],0⟩) (E))) (N 23 ⟨2,[(1,1)],3,2,1,[(2,1)],1⟩ (N 18
  ⟨1,[(4,1)],2,4,2,[(4,2)],0⟩ (L 17 ⟨1,[(3,2)],3,4,2,[(3,1),(1,1)],1⟩) (L 19
  ⟨1,[(4,2)],3,4,2,[(4,1),(1,1)],1⟩)) (N 25 ⟨2,[(2,1)],3,4,1,[(1,1),(1,2)],0⟩ (L 24
  ⟨2,[(1,2)],4,4,1,[(1,2),(1,1)],1⟩) (E)))) (N 188 ⟨1,[(3,2),(1,1)],4,4,2,[(3,1),(2,1)],1⟩ (N 30
  ⟨2,[(4,2)],4,4,1,[(1,1),(3,1),(1,1)],1⟩ (N 28 ⟨2,[(3,2)],4,4,1,[(1,1),(2,1),(1,1)],1⟩ (L 27
  ⟨2,[(3,1)],3,4,1,[(1,1),(2,2)],0⟩) (L 29 ⟨2,[(4,1)],3,4,1,[(1,1),(3,2)],0⟩)) (N 166
  ⟨1,[(2,2),(1,1)],4,4,2,[(2,1),(2,1)],1⟩ (L 144 ⟨1,[(1,2),(1,1)],4,4,2,[(1,1),(2,1)],1⟩) (E))) (N
  256 ⟨2,[(1,1),(2,1)],4,4,1,[(2,1),(1,2)],0⟩ (N 254 ⟨2,[(1,1),(1,1)],4,2,1,[(3,1)],1⟩ (L 210
  ⟨1,[(4,2),(1,1)],4,4,2,[(4,1),(2,1)],1⟩) (E)) (N 260 ⟨2,[(1,1),(4,1)],4,4,1,[(2,1),(3,2)],0⟩ (L
  258 ⟨2,[(1,1),(3,1)],4,4,1,[(2,1),(2,2)],0⟩) (E))))

private def b3Ups56Bst2 : B3UpBst :=
  open B3UpBst in
  N 134 ⟨1,[(1,1),(1,2)],4,4,1,[(1,2),(3,1)],2⟩ (N 14 ⟨1,[(2,1)],2,4,1,[(1,1),(1,1),(1,1)],1⟩ (N 12
  ⟨1,[(1,1)],2,4,1,[(1,2),(1,1)],1⟩ (N 2 ⟨2,[],2,4,2,[(1,2)],1⟩ (L 1 ⟨1,[],1,2,1,[(1,1)],1⟩) (E)) (L
  13 ⟨1,[(1,2)],3,2,1,[(3,1)],2⟩)) (N 23 ⟨2,[(1,1)],3,4,2,[(2,2)],1⟩ (N 18
  ⟨1,[(4,1)],2,4,1,[(1,1),(3,1),(1,1)],1⟩ (L 16 ⟨1,[(3,1)],2,4,1,[(1,1),(2,1),(1,1)],1⟩) (E)) (L 24
  ⟨2,[(1,2)],4,4,2,[(1,1),(2,1)],2⟩))) (N 156 ⟨1,[(2,1),(1,2)],4,4,1,[(1,1),(1,1),(3,1)],2⟩ (N 148
  ⟨1,[(1,2),(3,1)],4,4,1,[(3,1),(1,1),(1,1)],1⟩ (N 146 ⟨1,[(1,2),(2,1)],4,4,1,[(3,2),(1,1)],1⟩ (L
  144 ⟨1,[(1,2),(1,1)],4,4,1,[(2,1),(1,2)],1⟩) (E)) (L 150
  ⟨1,[(1,2),(4,1)],4,4,1,[(3,1),(2,1),(1,1)],1⟩)) (N 200
  ⟨1,[(4,1),(1,2)],4,4,1,[(1,1),(3,1),(3,1)],2⟩ (L 178
  ⟨1,[(3,1),(1,2)],4,4,1,[(1,1),(2,1),(3,1)],2⟩) (L 254 ⟨2,[(1,1),(1,1)],4,4,2,[(3,2)],1⟩)))

private def b3Ups56Bst3 : B3UpBst :=
  open B3UpBst in
  N 25 ⟨2,[(2,1)],3,4,1,[(1,2),(3,1)],2⟩ (N 13 ⟨1,[(1,2)],3,4,2,[(3,2)],2⟩ (N 2
  ⟨2,[],2,4,1,[(1,2),(1,1)],2⟩ (L 1 ⟨1,[],1,4,2,[(1,2)],1⟩) (L 12
  ⟨1,[(1,1)],2,4,2,[(1,1),(2,1)],2⟩)) (N 24 ⟨2,[(1,2)],4,4,1,[(2,1),(1,2)],2⟩ (L 23
  ⟨2,[(1,1)],3,4,1,[(1,1),(1,1),(1,1)],2⟩) (E))) (N 256
  ⟨2,[(1,1),(2,1)],4,4,1,[(1,1),(1,1),(3,1)],2⟩ (N 146 ⟨1,[(1,2),(2,1)],4,4,2,[(3,1),(2,1)],2⟩ (L
  135 ⟨1,[(1,1),(2,1)],3,4,2,[(1,1),(4,1)],2⟩) (L 254
  ⟨2,[(1,1),(1,1)],4,4,1,[(1,1),(2,1),(1,1)],2⟩)) (N 1488
  ⟨1,[(1,1),(2,1),(2,1)],4,4,2,[(1,1),(5,1)],2⟩ (L 278 ⟨2,[(2,1),(2,1)],4,4,1,[(1,2),(5,1)],2⟩)
  (E)))

private def b3Ups56Bst4 : B3UpBst :=
  open B3UpBst in
  N 134 ⟨1,[(1,1),(1,2)],4,4,1,[(3,1),(1,1),(1,1)],3⟩ (N 12 ⟨1,[(1,1)],2,4,1,[(2,1),(1,2)],2⟩ (N 2
  ⟨2,[],2,4,2,[(1,1),(2,1)],3⟩ (L 1 ⟨1,[],1,4,1,[(1,2),(1,1)],2⟩) (E)) (L 13
  ⟨1,[(1,2)],3,4,1,[(1,1),(2,1),(1,1)],3⟩)) (N 166 ⟨1,[(2,2),(1,1)],4,4,1,[(1,2),(5,1)],3⟩ (N 144
  ⟨1,[(1,2),(1,1)],4,4,1,[(1,1),(1,1),(3,1)],3⟩ (L 135 ⟨1,[(1,1),(2,1)],3,4,1,[(2,1),(3,2)],2⟩) (E))
  (L 1488 ⟨1,[(1,1),(2,1),(2,1)],4,4,1,[(2,1),(5,2)],2⟩))

private def b3Ups56Bst5 : B3UpBst :=
  open B3UpBst in
  N 25 ⟨2,[(2,1)],3,4,1,[(3,1),(1,1),(1,1)],3⟩ (N 2 ⟨2,[],2,4,1,[(2,1),(1,2)],3⟩ (L 1
  ⟨1,[],1,4,2,[(1,1),(2,1)],3⟩) (L 24 ⟨2,[(1,2)],4,4,1,[(1,1),(1,1),(3,1)],4⟩)) (N 278
  ⟨2,[(2,1),(2,1)],4,4,1,[(3,1),(3,1),(1,1)],3⟩ (L 276 ⟨2,[(2,1),(1,1)],4,4,1,[(5,2),(1,1)],3⟩) (E))

private def b3Ups56Bst6 : B3UpBst :=
  open B3UpBst in
  N 15 ⟨1,[(2,2)],3,4,1,[(5,2),(1,1)],4⟩ (N 12 ⟨1,[(1,1)],2,4,1,[(1,1),(1,1),(3,1)],4⟩ (L 1
  ⟨1,[],1,4,1,[(2,1),(1,2)],3⟩) (E)) (N 276 ⟨2,[(2,1),(1,1)],4,4,2,[(5,1),(2,1)],4⟩ (L 166
  ⟨1,[(2,2),(1,1)],4,4,1,[(3,1),(3,1),(1,1)],4⟩) (E))

private def b3Ups74Bst1 : B3UpBst :=
  open B3UpBst in
  N 1828 ⟨1,[(2,2),(1,1),(1,2)],6,6,2,[(2,1),(2,2),(1,1)],1⟩ (N 255
  ⟨2,[(1,1),(1,2)],5,4,1,[(2,2),(1,1)],1⟩ (N 162 ⟨1,[(2,1),(4,2)],4,6,2,[(2,2),(4,1),(1,1)],1⟩ (N
  135 ⟨1,[(1,1),(2,1)],3,6,2,[(1,2),(2,2)],0⟩ (N 23 ⟨2,[(1,1)],3,2,1,[(2,1)],1⟩ (N 15
  ⟨1,[(2,2)],3,4,2,[(2,1),(1,1)],1⟩ (N 12 ⟨1,[(1,1)],2,4,2,[(1,2)],0⟩ (N 2 ⟨2,[],2,2,1,[(1,1)],1⟩ (L
  1 ⟨1,[],1,2,2,[],0⟩) (E)) (N 14 ⟨1,[(2,1)],2,4,2,[(2,2)],0⟩ (L 13
  ⟨1,[(1,2)],3,4,2,[(1,1),(1,1)],1⟩) (E))) (N 18 ⟨1,[(4,1)],2,4,2,[(4,2)],0⟩ (N 17
  ⟨1,[(3,2)],3,4,2,[(3,1),(1,1)],1⟩ (L 16 ⟨1,[(3,1)],2,4,2,[(3,2)],0⟩) (E)) (L 19
  ⟨1,[(4,2)],3,4,2,[(4,1),(1,1)],1⟩))) (N 28 ⟨2,[(3,2)],4,4,1,[(1,1),(2,1),(1,1)],1⟩ (N 26
  ⟨2,[(2,2)],4,4,1,[(1,1),(1,1),(1,1)],1⟩ (N 25 ⟨2,[(2,1)],3,4,1,[(1,1),(1,2)],0⟩ (L 24
  ⟨2,[(1,2)],4,4,1,[(1,2),(1,1)],1⟩) (E)) (L 27 ⟨2,[(3,1)],3,4,1,[(1,1),(2,2)],0⟩)) (N 133
  ⟨1,[(1,1),(1,1)],3,6,2,[(1,2),(1,2)],0⟩ (N 30 ⟨2,[(4,2)],4,4,1,[(1,1),(3,1),(1,1)],1⟩ (L 29
  ⟨2,[(4,1)],3,4,1,[(1,1),(3,2)],0⟩) (E)) (L 134 ⟨1,[(1,1),(1,2)],4,6,2,[(1,2),(1,1),(1,1)],1⟩))))
  (N 149 ⟨1,[(1,2),(3,2)],5,6,2,[(1,1),(1,1),(2,1),(1,1)],1⟩ (N 144
  ⟨1,[(1,2),(1,1)],4,4,2,[(1,1),(2,1)],1⟩ (N 138 ⟨1,[(1,1),(3,2)],4,6,2,[(1,2),(3,1),(1,1)],1⟩ (N
  137 ⟨1,[(1,1),(3,1)],3,6,2,[(1,2),(3,2)],0⟩ (L 136 ⟨1,[(1,1),(2,2)],4,6,2,[(1,2),(2,1),(1,1)],1⟩)
  (E)) (N 140 ⟨1,[(1,1),(4,2)],4,6,2,[(1,2),(4,1),(1,1)],1⟩ (L 139
  ⟨1,[(1,1),(4,1)],3,6,2,[(1,2),(4,2)],0⟩) (E))) (N 147
  ⟨1,[(1,2),(2,2)],5,6,2,[(1,1),(1,1),(1,1),(1,1)],1⟩ (N 146
  ⟨1,[(1,2),(2,1)],4,6,2,[(1,1),(1,1),(1,2)],0⟩ (L 145
  ⟨1,[(1,2),(1,2)],5,6,2,[(1,1),(1,2),(1,1)],1⟩) (E)) (L 148
  ⟨1,[(1,2),(3,1)],4,6,2,[(1,1),(1,1),(2,2)],0⟩))) (N 157 ⟨1,[(2,1),(2,1)],3,6,2,[(2,2),(2,2)],0⟩ (N
  155 ⟨1,[(2,1),(1,1)],3,6,2,[(2,2),(1,2)],0⟩ (N 151
  ⟨1,[(1,2),(4,2)],5,6,2,[(1,1),(1,1),(3,1),(1,1)],1⟩ (L 150
  ⟨1,[(1,2),(4,1)],4,6,2,[(1,1),(1,1),(3,2)],0⟩) (E)) (L 156
  ⟨1,[(2,1),(1,2)],4,6,2,[(2,2),(1,1),(1,1)],1⟩)) (N 160
  ⟨1,[(2,1),(3,2)],4,6,2,[(2,2),(3,1),(1,1)],1⟩ (N 159 ⟨1,[(2,1),(3,1)],3,6,2,[(2,2),(3,2)],0⟩ (L
  158 ⟨1,[(2,1),(2,2)],4,6,2,[(2,2),(2,1),(1,1)],1⟩) (E)) (L 161
  ⟨1,[(2,1),(4,1)],3,6,2,[(2,2),(4,2)],0⟩))))) (N 192 ⟨1,[(3,2),(3,1)],4,6,2,[(3,1),(1,1),(2,2)],0⟩
  (N 179 ⟨1,[(3,1),(2,1)],3,6,2,[(3,2),(2,2)],0⟩ (N 171
  ⟨1,[(2,2),(3,2)],5,6,2,[(2,1),(1,1),(2,1),(1,1)],1⟩ (N 168
  ⟨1,[(2,2),(2,1)],4,6,2,[(2,1),(1,1),(1,2)],0⟩ (N 167 ⟨1,[(2,2),(1,2)],5,6,2,[(2,1),(1,2),(1,1)],1⟩
  (L 166 ⟨1,[(2,2),(1,1)],4,4,2,[(2,1),(2,1)],1⟩) (E)) (N 170
  ⟨1,[(2,2),(3,1)],4,6,2,[(2,1),(1,1),(2,2)],0⟩ (L 169
  ⟨1,[(2,2),(2,2)],5,6,2,[(2,1),(1,1),(1,1),(1,1)],1⟩) (E))) (N 177
  ⟨1,[(3,1),(1,1)],3,6,2,[(3,2),(1,2)],0⟩ (N 173 ⟨1,[(2,2),(4,2)],5,6,2,[(2,1),(1,1),(3,1),(1,1)],1⟩
  (L 172 ⟨1,[(2,2),(4,1)],4,6,2,[(2,1),(1,1),(3,2)],0⟩) (E)) (L 178
  ⟨1,[(3,1),(1,2)],4,6,2,[(3,2),(1,1),(1,1)],1⟩))) (N 184
  ⟨1,[(3,1),(4,2)],4,6,2,[(3,2),(4,1),(1,1)],1⟩ (N 182 ⟨1,[(3,1),(3,2)],4,6,2,[(3,2),(3,1),(1,1)],1⟩
  (N 181 ⟨1,[(3,1),(3,1)],3,6,2,[(3,2),(3,2)],0⟩ (L 180
  ⟨1,[(3,1),(2,2)],4,6,2,[(3,2),(2,1),(1,1)],1⟩) (E)) (L 183
  ⟨1,[(3,1),(4,1)],3,6,2,[(3,2),(4,2)],0⟩)) (N 190 ⟨1,[(3,2),(2,1)],4,6,2,[(3,1),(1,1),(1,2)],0⟩ (N
  189 ⟨1,[(3,2),(1,2)],5,6,2,[(3,1),(1,2),(1,1)],1⟩ (L 188 ⟨1,[(3,2),(1,1)],4,4,2,[(3,1),(2,1)],1⟩)
  (E)) (L 191 ⟨1,[(3,2),(2,2)],5,6,2,[(3,1),(1,1),(1,1),(1,1)],1⟩)))) (N 206
  ⟨1,[(4,1),(4,2)],4,6,2,[(4,2),(4,1),(1,1)],1⟩ (N 201 ⟨1,[(4,1),(2,1)],3,6,2,[(4,2),(2,2)],0⟩ (N
  195 ⟨1,[(3,2),(4,2)],5,6,2,[(3,1),(1,1),(3,1),(1,1)],1⟩ (N 194
  ⟨1,[(3,2),(4,1)],4,6,2,[(3,1),(1,1),(3,2)],0⟩ (L 193
  ⟨1,[(3,2),(3,2)],5,6,2,[(3,1),(1,1),(2,1),(1,1)],1⟩) (E)) (N 200
  ⟨1,[(4,1),(1,2)],4,6,2,[(4,2),(1,1),(1,1)],1⟩ (L 199 ⟨1,[(4,1),(1,1)],3,6,2,[(4,2),(1,2)],0⟩)
  (E))) (N 204 ⟨1,[(4,1),(3,2)],4,6,2,[(4,2),(3,1),(1,1)],1⟩ (N 203
  ⟨1,[(4,1),(3,1)],3,6,2,[(4,2),(3,2)],0⟩ (L 202 ⟨1,[(4,1),(2,2)],4,6,2,[(4,2),(2,1),(1,1)],1⟩) (E))
  (L 205 ⟨1,[(4,1),(4,1)],3,6,2,[(4,2),(4,2)],0⟩))) (N 214
  ⟨1,[(4,2),(3,1)],4,6,2,[(4,1),(1,1),(2,2)],0⟩ (N 212 ⟨1,[(4,2),(2,1)],4,6,2,[(4,1),(1,1),(1,2)],0⟩
  (N 211 ⟨1,[(4,2),(1,2)],5,6,2,[(4,1),(1,2),(1,1)],1⟩ (L 210
  ⟨1,[(4,2),(1,1)],4,4,2,[(4,1),(2,1)],1⟩) (E)) (L 213
  ⟨1,[(4,2),(2,2)],5,6,2,[(4,1),(1,1),(1,1),(1,1)],1⟩)) (N 217
  ⟨1,[(4,2),(4,2)],5,6,2,[(4,1),(1,1),(3,1),(1,1)],1⟩ (N 216
  ⟨1,[(4,2),(4,1)],4,6,2,[(4,1),(1,1),(3,2)],0⟩ (L 215
  ⟨1,[(4,2),(3,2)],5,6,2,[(4,1),(1,1),(2,1),(1,1)],1⟩) (E)) (L 254
  ⟨2,[(1,1),(1,1)],4,2,1,[(3,1)],1⟩)))))) (N 312
  ⟨2,[(3,2),(2,2)],6,6,1,[(1,1),(2,1),(1,1),(1,1),(1,1)],1⟩ (N 282
  ⟨2,[(2,1),(4,1)],4,6,1,[(1,1),(1,2),(4,2)],0⟩ (N 269 ⟨2,[(1,2),(3,1)],5,6,1,[(1,2),(1,1),(2,2)],0⟩
  (N 261 ⟨2,[(1,1),(4,2)],5,4,1,[(2,1),(3,1),(1,1)],1⟩ (N 258
  ⟨2,[(1,1),(3,1)],4,4,1,[(2,1),(2,2)],0⟩ (N 257 ⟨2,[(1,1),(2,2)],5,4,1,[(2,1),(1,1),(1,1)],1⟩ (L
  256 ⟨2,[(1,1),(2,1)],4,4,1,[(2,1),(1,2)],0⟩) (E)) (N 260 ⟨2,[(1,1),(4,1)],4,4,1,[(2,1),(3,2)],0⟩
  (L 259 ⟨2,[(1,1),(3,2)],5,4,1,[(2,1),(2,1),(1,1)],1⟩) (E))) (N 267
  ⟨2,[(1,2),(2,1)],5,6,1,[(1,2),(1,1),(1,2)],0⟩ (N 266 ⟨2,[(1,2),(1,2)],6,6,1,[(1,2),(1,2),(1,1)],1⟩
  (L 265 ⟨2,[(1,2),(1,1)],5,4,1,[(1,2),(2,1)],1⟩) (E)) (L 268
  ⟨2,[(1,2),(2,2)],6,6,1,[(1,2),(1,1),(1,1),(1,1)],1⟩))) (N 277
  ⟨2,[(2,1),(1,2)],5,6,1,[(1,1),(1,2),(1,1),(1,1)],1⟩ (N 272
  ⟨2,[(1,2),(4,2)],6,6,1,[(1,2),(1,1),(3,1),(1,1)],1⟩ (N 271
  ⟨2,[(1,2),(4,1)],5,6,1,[(1,2),(1,1),(3,2)],0⟩ (L 270
  ⟨2,[(1,2),(3,2)],6,6,1,[(1,2),(1,1),(2,1),(1,1)],1⟩) (E)) (L 276
  ⟨2,[(2,1),(1,1)],4,6,1,[(1,1),(1,2),(1,2)],0⟩)) (N 280
  ⟨2,[(2,1),(3,1)],4,6,1,[(1,1),(1,2),(3,2)],0⟩ (N 279
  ⟨2,[(2,1),(2,2)],5,6,1,[(1,1),(1,2),(2,1),(1,1)],1⟩ (L 278
  ⟨2,[(2,1),(2,1)],4,6,1,[(1,1),(1,2),(2,2)],0⟩) (E)) (L 281
  ⟨2,[(2,1),(3,2)],5,6,1,[(1,1),(1,2),(3,1),(1,1)],1⟩)))) (N 299
  ⟨2,[(3,1),(1,2)],5,6,1,[(1,1),(2,2),(1,1),(1,1)],1⟩ (N 291
  ⟨2,[(2,2),(3,1)],5,6,1,[(1,1),(1,1),(1,1),(2,2)],0⟩ (N 288
  ⟨2,[(2,2),(1,2)],6,6,1,[(1,1),(1,1),(1,2),(1,1)],1⟩ (N 287
  ⟨2,[(2,2),(1,1)],5,4,1,[(1,1),(1,1),(2,1)],1⟩ (L 283
  ⟨2,[(2,1),(4,2)],5,6,1,[(1,1),(1,2),(4,1),(1,1)],1⟩) (E)) (N 290
  ⟨2,[(2,2),(2,2)],6,6,1,[(1,1),(1,1),(1,1),(1,1),(1,1)],1⟩ (L 289
  ⟨2,[(2,2),(2,1)],5,6,1,[(1,1),(1,1),(1,1),(1,2)],0⟩) (E))) (N 294
  ⟨2,[(2,2),(4,2)],6,6,1,[(1,1),(1,1),(1,1),(3,1),(1,1)],1⟩ (N 293
  ⟨2,[(2,2),(4,1)],5,6,1,[(1,1),(1,1),(1,1),(3,2)],0⟩ (L 292
  ⟨2,[(2,2),(3,2)],6,6,1,[(1,1),(1,1),(1,1),(2,1),(1,1)],1⟩) (E)) (L 298
  ⟨2,[(3,1),(1,1)],4,6,1,[(1,1),(2,2),(1,2)],0⟩))) (N 304
  ⟨2,[(3,1),(4,1)],4,6,1,[(1,1),(2,2),(4,2)],0⟩ (N 302 ⟨2,[(3,1),(3,1)],4,6,1,[(1,1),(2,2),(3,2)],0⟩
  (N 301 ⟨2,[(3,1),(2,2)],5,6,1,[(1,1),(2,2),(2,1),(1,1)],1⟩ (L 300
  ⟨2,[(3,1),(2,1)],4,6,1,[(1,1),(2,2),(2,2)],0⟩) (E)) (L 303
  ⟨2,[(3,1),(3,2)],5,6,1,[(1,1),(2,2),(3,1),(1,1)],1⟩)) (N 310
  ⟨2,[(3,2),(1,2)],6,6,1,[(1,1),(2,1),(1,2),(1,1)],1⟩ (N 309
  ⟨2,[(3,2),(1,1)],5,4,1,[(1,1),(2,1),(2,1)],1⟩ (L 305
  ⟨2,[(3,1),(4,2)],5,6,1,[(1,1),(2,2),(4,1),(1,1)],1⟩) (E)) (L 311
  ⟨2,[(3,2),(2,1)],5,6,1,[(1,1),(2,1),(1,1),(1,2)],0⟩))))) (N 1475
  ⟨1,[(1,1),(1,2),(1,1)],5,6,2,[(1,2),(1,1),(2,1)],1⟩ (N 326
  ⟨2,[(4,1),(4,1)],4,6,1,[(1,1),(3,2),(4,2)],0⟩ (N 321
  ⟨2,[(4,1),(1,2)],5,6,1,[(1,1),(3,2),(1,1),(1,1)],1⟩ (N 315
  ⟨2,[(3,2),(4,1)],5,6,1,[(1,1),(2,1),(1,1),(3,2)],0⟩ (N 314
  ⟨2,[(3,2),(3,2)],6,6,1,[(1,1),(2,1),(1,1),(2,1),(1,1)],1⟩ (L 313
  ⟨2,[(3,2),(3,1)],5,6,1,[(1,1),(2,1),(1,1),(2,2)],0⟩) (E)) (N 320
  ⟨2,[(4,1),(1,1)],4,6,1,[(1,1),(3,2),(1,2)],0⟩ (L 316
  ⟨2,[(3,2),(4,2)],6,6,1,[(1,1),(2,1),(1,1),(3,1),(1,1)],1⟩) (E))) (N 324
  ⟨2,[(4,1),(3,1)],4,6,1,[(1,1),(3,2),(3,2)],0⟩ (N 323
  ⟨2,[(4,1),(2,2)],5,6,1,[(1,1),(3,2),(2,1),(1,1)],1⟩ (L 322
  ⟨2,[(4,1),(2,1)],4,6,1,[(1,1),(3,2),(2,2)],0⟩) (E)) (L 325
  ⟨2,[(4,1),(3,2)],5,6,1,[(1,1),(3,2),(3,1),(1,1)],1⟩))) (N 334
  ⟨2,[(4,2),(2,2)],6,6,1,[(1,1),(3,1),(1,1),(1,1),(1,1)],1⟩ (N 332
  ⟨2,[(4,2),(1,2)],6,6,1,[(1,1),(3,1),(1,2),(1,1)],1⟩ (N 331
  ⟨2,[(4,2),(1,1)],5,4,1,[(1,1),(3,1),(2,1)],1⟩ (L 327
  ⟨2,[(4,1),(4,2)],5,6,1,[(1,1),(3,2),(4,1),(1,1)],1⟩) (E)) (L 333
  ⟨2,[(4,2),(2,1)],5,6,1,[(1,1),(3,1),(1,1),(1,2)],0⟩)) (N 337
  ⟨2,[(4,2),(4,1)],5,6,1,[(1,1),(3,1),(1,1),(3,2)],0⟩ (N 336
  ⟨2,[(4,2),(3,2)],6,6,1,[(1,1),(3,1),(1,1),(2,1),(1,1)],1⟩ (L 335
  ⟨2,[(4,2),(3,1)],5,6,1,[(1,1),(3,1),(1,1),(2,2)],0⟩) (E)) (L 338
  ⟨2,[(4,2),(4,2)],6,6,1,[(1,1),(3,1),(1,1),(3,1),(1,1)],1⟩)))) (N 1592
  ⟨1,[(1,2),(1,1),(4,2)],6,6,2,[(1,1),(2,1),(3,1),(1,1)],1⟩ (N 1587
  ⟨1,[(1,2),(1,1),(2,1)],5,6,2,[(1,1),(2,1),(1,2)],0⟩ (N 1541
  ⟨1,[(1,1),(4,2),(1,1)],5,6,2,[(1,2),(4,1),(2,1)],1⟩ (N 1519
  ⟨1,[(1,1),(3,2),(1,1)],5,6,2,[(1,2),(3,1),(2,1)],1⟩ (L 1497
  ⟨1,[(1,1),(2,2),(1,1)],5,6,2,[(1,2),(2,1),(2,1)],1⟩) (E)) (N 1586
  ⟨1,[(1,2),(1,1),(1,2)],6,6,2,[(1,1),(2,2),(1,1)],1⟩ (L 1585
  ⟨1,[(1,2),(1,1),(1,1)],5,4,2,[(1,1),(3,1)],1⟩) (E))) (N 1590
  ⟨1,[(1,2),(1,1),(3,2)],6,6,2,[(1,1),(2,1),(2,1),(1,1)],1⟩ (N 1589
  ⟨1,[(1,2),(1,1),(3,1)],5,6,2,[(1,1),(2,1),(2,2)],0⟩ (L 1588
  ⟨1,[(1,2),(1,1),(2,2)],6,6,2,[(1,1),(2,1),(1,1),(1,1)],1⟩) (E)) (L 1591
  ⟨1,[(1,2),(1,1),(4,1)],5,6,2,[(1,1),(2,1),(3,2)],0⟩))) (N 1717
  ⟨1,[(2,1),(1,2),(1,1)],5,6,2,[(2,2),(1,1),(2,1)],1⟩ (N 1640
  ⟨1,[(1,2),(3,2),(1,1)],6,6,2,[(1,1),(1,1),(2,1),(2,1)],1⟩ (N 1618
  ⟨1,[(1,2),(2,2),(1,1)],6,6,2,[(1,1),(1,1),(1,1),(2,1)],1⟩ (L 1596
  ⟨1,[(1,2),(1,2),(1,1)],6,6,2,[(1,1),(1,2),(2,1)],1⟩) (E)) (L 1662
  ⟨1,[(1,2),(4,2),(1,1)],6,6,2,[(1,1),(1,1),(3,1),(2,1)],1⟩)) (N 1783
  ⟨1,[(2,1),(4,2),(1,1)],5,6,2,[(2,2),(4,1),(2,1)],1⟩ (N 1761
  ⟨1,[(2,1),(3,2),(1,1)],5,6,2,[(2,2),(3,1),(2,1)],1⟩ (L 1739
  ⟨1,[(2,1),(2,2),(1,1)],5,6,2,[(2,2),(2,1),(2,1)],1⟩) (E)) (L 1827
  ⟨1,[(2,2),(1,1),(1,1)],5,4,2,[(2,1),(3,1)],1⟩))))))) (N 2866
  ⟨2,[(1,1),(4,1),(3,2)],6,6,1,[(2,1),(3,2),(3,1),(1,1)],1⟩ (N 2388
  ⟨1,[(4,2),(4,2),(1,1)],6,6,2,[(4,1),(1,1),(3,1),(2,1)],1⟩ (N 2075
  ⟨1,[(3,2),(1,1),(4,1)],5,6,2,[(3,1),(2,1),(3,2)],0⟩ (N 1959
  ⟨1,[(3,1),(1,2),(1,1)],5,6,2,[(3,2),(1,1),(2,1)],1⟩ (N 1834
  ⟨1,[(2,2),(1,1),(4,2)],6,6,2,[(2,1),(2,1),(3,1),(1,1)],1⟩ (N 1831
  ⟨1,[(2,2),(1,1),(3,1)],5,6,2,[(2,1),(2,1),(2,2)],0⟩ (N 1830
  ⟨1,[(2,2),(1,1),(2,2)],6,6,2,[(2,1),(2,1),(1,1),(1,1)],1⟩ (L 1829
  ⟨1,[(2,2),(1,1),(2,1)],5,6,2,[(2,1),(2,1),(1,2)],0⟩) (E)) (N 1833
  ⟨1,[(2,2),(1,1),(4,1)],5,6,2,[(2,1),(2,1),(3,2)],0⟩ (L 1832
  ⟨1,[(2,2),(1,1),(3,2)],6,6,2,[(2,1),(2,1),(2,1),(1,1)],1⟩) (E))) (N 1882
  ⟨1,[(2,2),(3,2),(1,1)],6,6,2,[(2,1),(1,1),(2,1),(2,1)],1⟩ (N 1860
  ⟨1,[(2,2),(2,2),(1,1)],6,6,2,[(2,1),(1,1),(1,1),(2,1)],1⟩ (L 1838
  ⟨1,[(2,2),(1,2),(1,1)],6,6,2,[(2,1),(1,2),(2,1)],1⟩) (E)) (L 1904
  ⟨1,[(2,2),(4,2),(1,1)],6,6,2,[(2,1),(1,1),(3,1),(2,1)],1⟩))) (N 2070
  ⟨1,[(3,2),(1,1),(1,2)],6,6,2,[(3,1),(2,2),(1,1)],1⟩ (N 2025
  ⟨1,[(3,1),(4,2),(1,1)],5,6,2,[(3,2),(4,1),(2,1)],1⟩ (N 2003
  ⟨1,[(3,1),(3,2),(1,1)],5,6,2,[(3,2),(3,1),(2,1)],1⟩ (L 1981
  ⟨1,[(3,1),(2,2),(1,1)],5,6,2,[(3,2),(2,1),(2,1)],1⟩) (E)) (L 2069
  ⟨1,[(3,2),(1,1),(1,1)],5,4,2,[(3,1),(3,1)],1⟩)) (N 2073
  ⟨1,[(3,2),(1,1),(3,1)],5,6,2,[(3,1),(2,1),(2,2)],0⟩ (N 2072
  ⟨1,[(3,2),(1,1),(2,2)],6,6,2,[(3,1),(2,1),(1,1),(1,1)],1⟩ (L 2071
  ⟨1,[(3,2),(1,1),(2,1)],5,6,2,[(3,1),(2,1),(1,2)],0⟩) (E)) (L 2074
  ⟨1,[(3,2),(1,1),(3,2)],6,6,2,[(3,1),(2,1),(2,1),(1,1)],1⟩)))) (N 2312
  ⟨1,[(4,2),(1,1),(1,2)],6,6,2,[(4,1),(2,2),(1,1)],1⟩ (N 2201
  ⟨1,[(4,1),(1,2),(1,1)],5,6,2,[(4,2),(1,1),(2,1)],1⟩ (N 2102
  ⟨1,[(3,2),(2,2),(1,1)],6,6,2,[(3,1),(1,1),(1,1),(2,1)],1⟩ (N 2080
  ⟨1,[(3,2),(1,2),(1,1)],6,6,2,[(3,1),(1,2),(2,1)],1⟩ (L 2076
  ⟨1,[(3,2),(1,1),(4,2)],6,6,2,[(3,1),(2,1),(3,1),(1,1)],1⟩) (E)) (N 2146
  ⟨1,[(3,2),(4,2),(1,1)],6,6,2,[(3,1),(1,1),(3,1),(2,1)],1⟩ (L 2124
  ⟨1,[(3,2),(3,2),(1,1)],6,6,2,[(3,1),(1,1),(2,1),(2,1)],1⟩) (E))) (N 2267
  ⟨1,[(4,1),(4,2),(1,1)],5,6,2,[(4,2),(4,1),(2,1)],1⟩ (N 2245
  ⟨1,[(4,1),(3,2),(1,1)],5,6,2,[(4,2),(3,1),(2,1)],1⟩ (L 2223
  ⟨1,[(4,1),(2,2),(1,1)],5,6,2,[(4,2),(2,1),(2,1)],1⟩) (E)) (L 2311
  ⟨1,[(4,2),(1,1),(1,1)],5,4,2,[(4,1),(3,1)],1⟩))) (N 2317
  ⟨1,[(4,2),(1,1),(4,1)],5,6,2,[(4,1),(2,1),(3,2)],0⟩ (N 2315
  ⟨1,[(4,2),(1,1),(3,1)],5,6,2,[(4,1),(2,1),(2,2)],0⟩ (N 2314
  ⟨1,[(4,2),(1,1),(2,2)],6,6,2,[(4,1),(2,1),(1,1),(1,1)],1⟩ (L 2313
  ⟨1,[(4,2),(1,1),(2,1)],5,6,2,[(4,1),(2,1),(1,2)],0⟩) (E)) (L 2316
  ⟨1,[(4,2),(1,1),(3,2)],6,6,2,[(4,1),(2,1),(2,1),(1,1)],1⟩)) (N 2344
  ⟨1,[(4,2),(2,2),(1,1)],6,6,2,[(4,1),(1,1),(1,1),(2,1)],1⟩ (N 2322
  ⟨1,[(4,2),(1,2),(1,1)],6,6,2,[(4,1),(1,2),(2,1)],1⟩ (L 2318
  ⟨1,[(4,2),(1,1),(4,2)],6,6,2,[(4,1),(2,1),(3,1),(1,1)],1⟩) (E)) (L 2366
  ⟨1,[(4,2),(3,2),(1,1)],6,6,2,[(4,1),(1,1),(2,1),(2,1)],1⟩))))) (N 2828
  ⟨2,[(1,1),(2,2),(1,1)],6,4,1,[(2,1),(1,1),(2,1)],1⟩ (N 2810
  ⟨2,[(1,1),(1,2),(3,1)],6,6,1,[(2,2),(1,1),(2,2)],0⟩ (N 2800
  ⟨2,[(1,1),(1,1),(3,2)],6,4,1,[(3,1),(2,1),(1,1)],1⟩ (N 2797
  ⟨2,[(1,1),(1,1),(2,1)],5,4,1,[(3,1),(1,2)],0⟩ (N 2796
  ⟨2,[(1,1),(1,1),(1,2)],6,4,1,[(3,2),(1,1)],1⟩ (L 2795 ⟨2,[(1,1),(1,1),(1,1)],5,2,1,[(4,1)],1⟩)
  (E)) (N 2799 ⟨2,[(1,1),(1,1),(3,1)],5,4,1,[(3,1),(2,2)],0⟩ (L 2798
  ⟨2,[(1,1),(1,1),(2,2)],6,4,1,[(3,1),(1,1),(1,1)],1⟩) (E))) (N 2806
  ⟨2,[(1,1),(1,2),(1,1)],6,4,1,[(2,2),(2,1)],1⟩ (N 2802
  ⟨2,[(1,1),(1,1),(4,2)],6,4,1,[(3,1),(3,1),(1,1)],1⟩ (L 2801
  ⟨2,[(1,1),(1,1),(4,1)],5,4,1,[(3,1),(3,2)],0⟩) (E)) (L 2808
  ⟨2,[(1,1),(1,2),(2,1)],6,6,1,[(2,2),(1,1),(1,2)],0⟩))) (N 2820
  ⟨2,[(1,1),(2,1),(2,2)],6,6,1,[(2,1),(1,2),(2,1),(1,1)],1⟩ (N 2818
  ⟨2,[(1,1),(2,1),(1,2)],6,6,1,[(2,1),(1,2),(1,1),(1,1)],1⟩ (N 2817
  ⟨2,[(1,1),(2,1),(1,1)],5,6,1,[(2,1),(1,2),(1,2)],0⟩ (L 2812
  ⟨2,[(1,1),(1,2),(4,1)],6,6,1,[(2,2),(1,1),(3,2)],0⟩) (E)) (L 2819
  ⟨2,[(1,1),(2,1),(2,1)],5,6,1,[(2,1),(1,2),(2,2)],0⟩)) (N 2823
  ⟨2,[(1,1),(2,1),(4,1)],5,6,1,[(2,1),(1,2),(4,2)],0⟩ (N 2822
  ⟨2,[(1,1),(2,1),(3,2)],6,6,1,[(2,1),(1,2),(3,1),(1,1)],1⟩ (L 2821
  ⟨2,[(1,1),(2,1),(3,1)],5,6,1,[(2,1),(1,2),(3,2)],0⟩) (E)) (L 2824
  ⟨2,[(1,1),(2,1),(4,2)],6,6,1,[(2,1),(1,2),(4,1),(1,1)],1⟩)))) (N 2846
  ⟨2,[(1,1),(3,1),(4,2)],6,6,1,[(2,1),(2,2),(4,1),(1,1)],1⟩ (N 2841
  ⟨2,[(1,1),(3,1),(2,1)],5,6,1,[(2,1),(2,2),(2,2)],0⟩ (N 2834
  ⟨2,[(1,1),(2,2),(4,1)],6,6,1,[(2,1),(1,1),(1,1),(3,2)],0⟩ (N 2832
  ⟨2,[(1,1),(2,2),(3,1)],6,6,1,[(2,1),(1,1),(1,1),(2,2)],0⟩ (L 2830
  ⟨2,[(1,1),(2,2),(2,1)],6,6,1,[(2,1),(1,1),(1,1),(1,2)],0⟩) (E)) (N 2840
  ⟨2,[(1,1),(3,1),(1,2)],6,6,1,[(2,1),(2,2),(1,1),(1,1)],1⟩ (L 2839
  ⟨2,[(1,1),(3,1),(1,1)],5,6,1,[(2,1),(2,2),(1,2)],0⟩) (E))) (N 2844
  ⟨2,[(1,1),(3,1),(3,2)],6,6,1,[(2,1),(2,2),(3,1),(1,1)],1⟩ (N 2843
  ⟨2,[(1,1),(3,1),(3,1)],5,6,1,[(2,1),(2,2),(3,2)],0⟩ (L 2842
  ⟨2,[(1,1),(3,1),(2,2)],6,6,1,[(2,1),(2,2),(2,1),(1,1)],1⟩) (E)) (L 2845
  ⟨2,[(1,1),(3,1),(4,1)],5,6,1,[(2,1),(2,2),(4,2)],0⟩))) (N 2861
  ⟨2,[(1,1),(4,1),(1,1)],5,6,1,[(2,1),(3,2),(1,2)],0⟩ (N 2854
  ⟨2,[(1,1),(3,2),(3,1)],6,6,1,[(2,1),(2,1),(1,1),(2,2)],0⟩ (N 2852
  ⟨2,[(1,1),(3,2),(2,1)],6,6,1,[(2,1),(2,1),(1,1),(1,2)],0⟩ (L 2850
  ⟨2,[(1,1),(3,2),(1,1)],6,4,1,[(2,1),(2,1),(2,1)],1⟩) (E)) (L 2856
  ⟨2,[(1,1),(3,2),(4,1)],6,6,1,[(2,1),(2,1),(1,1),(3,2)],0⟩)) (N 2864
  ⟨2,[(1,1),(4,1),(2,2)],6,6,1,[(2,1),(3,2),(2,1),(1,1)],1⟩ (N 2863
  ⟨2,[(1,1),(4,1),(2,1)],5,6,1,[(2,1),(3,2),(2,2)],0⟩ (L 2862
  ⟨2,[(1,1),(4,1),(1,2)],6,6,1,[(2,1),(3,2),(1,1),(1,1)],1⟩) (E)) (L 2865
  ⟨2,[(1,1),(4,1),(3,1)],5,6,1,[(2,1),(3,2),(3,2)],0⟩)))))) (N 17442
  ⟨1,[(1,2),(1,1),(1,1),(4,1)],6,6,2,[(1,1),(3,1),(3,2)],0⟩ (N 3334
  ⟨2,[(3,1),(3,2),(1,1)],6,6,1,[(1,1),(2,2),(3,1),(2,1)],1⟩ (N 3048
  ⟨2,[(2,1),(1,2),(1,1)],6,6,1,[(1,1),(1,2),(1,1),(2,1)],1⟩ (N 2878
  ⟨2,[(1,1),(4,2),(4,1)],6,6,1,[(2,1),(3,1),(1,1),(3,2)],0⟩ (N 2872
  ⟨2,[(1,1),(4,2),(1,1)],6,4,1,[(2,1),(3,1),(2,1)],1⟩ (N 2868
  ⟨2,[(1,1),(4,1),(4,2)],6,6,1,[(2,1),(3,2),(4,1),(1,1)],1⟩ (L 2867
  ⟨2,[(1,1),(4,1),(4,1)],5,6,1,[(2,1),(3,2),(4,2)],0⟩) (E)) (N 2876
  ⟨2,[(1,1),(4,2),(3,1)],6,6,1,[(2,1),(3,1),(1,1),(2,2)],0⟩ (L 2874
  ⟨2,[(1,1),(4,2),(2,1)],6,6,1,[(2,1),(3,1),(1,1),(1,2)],0⟩) (E))) (N 2920
  ⟨2,[(1,2),(1,1),(3,1)],6,6,1,[(1,2),(2,1),(2,2)],0⟩ (N 2918
  ⟨2,[(1,2),(1,1),(2,1)],6,6,1,[(1,2),(2,1),(1,2)],0⟩ (L 2916
  ⟨2,[(1,2),(1,1),(1,1)],6,4,1,[(1,2),(3,1)],1⟩) (E)) (L 2922
  ⟨2,[(1,2),(1,1),(4,1)],6,6,1,[(1,2),(2,1),(3,2)],0⟩))) (N 3160
  ⟨2,[(2,2),(1,1),(2,1)],6,6,1,[(1,1),(1,1),(2,1),(1,2)],0⟩ (N 3114
  ⟨2,[(2,1),(4,2),(1,1)],6,6,1,[(1,1),(1,2),(4,1),(2,1)],1⟩ (N 3092
  ⟨2,[(2,1),(3,2),(1,1)],6,6,1,[(1,1),(1,2),(3,1),(2,1)],1⟩ (L 3070
  ⟨2,[(2,1),(2,2),(1,1)],6,6,1,[(1,1),(1,2),(2,1),(2,1)],1⟩) (E)) (L 3158
  ⟨2,[(2,2),(1,1),(1,1)],6,4,1,[(1,1),(1,1),(3,1)],1⟩)) (N 3290
  ⟨2,[(3,1),(1,2),(1,1)],6,6,1,[(1,1),(2,2),(1,1),(2,1)],1⟩ (N 3164
  ⟨2,[(2,2),(1,1),(4,1)],6,6,1,[(1,1),(1,1),(2,1),(3,2)],0⟩ (L 3162
  ⟨2,[(2,2),(1,1),(3,1)],6,6,1,[(1,1),(1,1),(2,1),(2,2)],0⟩) (E)) (L 3312
  ⟨2,[(3,1),(2,2),(1,1)],6,6,1,[(1,1),(2,2),(2,1),(2,1)],1⟩)))) (N 3644
  ⟨2,[(4,2),(1,1),(2,1)],6,6,1,[(1,1),(3,1),(2,1),(1,2)],0⟩ (N 3532
  ⟨2,[(4,1),(1,2),(1,1)],6,6,1,[(1,1),(3,2),(1,1),(2,1)],1⟩ (N 3402
  ⟨2,[(3,2),(1,1),(2,1)],6,6,1,[(1,1),(2,1),(2,1),(1,2)],0⟩ (N 3400
  ⟨2,[(3,2),(1,1),(1,1)],6,4,1,[(1,1),(2,1),(3,1)],1⟩ (L 3356
  ⟨2,[(3,1),(4,2),(1,1)],6,6,1,[(1,1),(2,2),(4,1),(2,1)],1⟩) (E)) (N 3406
  ⟨2,[(3,2),(1,1),(4,1)],6,6,1,[(1,1),(2,1),(2,1),(3,2)],0⟩ (L 3404
  ⟨2,[(3,2),(1,1),(3,1)],6,6,1,[(1,1),(2,1),(2,1),(2,2)],0⟩) (E))) (N 3598
  ⟨2,[(4,1),(4,2),(1,1)],6,6,1,[(1,1),(3,2),(4,1),(2,1)],1⟩ (N 3576
  ⟨2,[(4,1),(3,2),(1,1)],6,6,1,[(1,1),(3,2),(3,1),(2,1)],1⟩ (L 3554
  ⟨2,[(4,1),(2,2),(1,1)],6,6,1,[(1,1),(3,2),(2,1),(2,1)],1⟩) (E)) (L 3642
  ⟨2,[(4,2),(1,1),(1,1)],6,4,1,[(1,1),(3,1),(3,1)],1⟩))) (N 16710
  ⟨1,[(1,1),(3,2),(1,1),(1,1)],6,6,2,[(1,2),(3,1),(3,1)],1⟩ (N 16226
  ⟨1,[(1,1),(1,2),(1,1),(1,1)],6,6,2,[(1,2),(1,1),(3,1)],1⟩ (N 3648
  ⟨2,[(4,2),(1,1),(4,1)],6,6,1,[(1,1),(3,1),(2,1),(3,2)],0⟩ (L 3646
  ⟨2,[(4,2),(1,1),(3,1)],6,6,1,[(1,1),(3,1),(2,1),(2,2)],0⟩) (E)) (L 16468
  ⟨1,[(1,1),(2,2),(1,1),(1,1)],6,6,2,[(1,2),(2,1),(3,1)],1⟩)) (N 17438
  ⟨1,[(1,2),(1,1),(1,1),(2,1)],6,6,2,[(1,1),(3,1),(1,2)],0⟩ (N 17436
  ⟨1,[(1,2),(1,1),(1,1),(1,1)],6,4,2,[(1,1),(4,1)],1⟩ (L 16952
  ⟨1,[(1,1),(4,2),(1,1),(1,1)],6,6,2,[(1,2),(4,1),(3,1)],1⟩) (E)) (L 17440
  ⟨1,[(1,2),(1,1),(1,1),(3,1)],6,6,2,[(1,1),(3,1),(2,2)],0⟩))))) (N 25422
  ⟨1,[(4,2),(1,1),(1,1),(1,1)],6,4,2,[(4,1),(4,1)],1⟩ (N 22034
  ⟨1,[(3,1),(3,2),(1,1),(1,1)],6,6,2,[(3,2),(3,1),(3,1)],1⟩ (N 20100
  ⟨1,[(2,2),(1,1),(1,1),(2,1)],6,6,2,[(2,1),(3,1),(1,2)],0⟩ (N 19372
  ⟨1,[(2,1),(3,2),(1,1),(1,1)],6,6,2,[(2,2),(3,1),(3,1)],1⟩ (N 19130
  ⟨1,[(2,1),(2,2),(1,1),(1,1)],6,6,2,[(2,2),(2,1),(3,1)],1⟩ (L 18888
  ⟨1,[(2,1),(1,2),(1,1),(1,1)],6,6,2,[(2,2),(1,1),(3,1)],1⟩) (E)) (N 20098
  ⟨1,[(2,2),(1,1),(1,1),(1,1)],6,4,2,[(2,1),(4,1)],1⟩ (L 19614
  ⟨1,[(2,1),(4,2),(1,1),(1,1)],6,6,2,[(2,2),(4,1),(3,1)],1⟩) (E))) (N 21550
  ⟨1,[(3,1),(1,2),(1,1),(1,1)],6,6,2,[(3,2),(1,1),(3,1)],1⟩ (N 20104
  ⟨1,[(2,2),(1,1),(1,1),(4,1)],6,6,2,[(2,1),(3,1),(3,2)],0⟩ (L 20102
  ⟨1,[(2,2),(1,1),(1,1),(3,1)],6,6,2,[(2,1),(3,1),(2,2)],0⟩) (E)) (L 21792
  ⟨1,[(3,1),(2,2),(1,1),(1,1)],6,6,2,[(3,2),(2,1),(3,1)],1⟩))) (N 22766
  ⟨1,[(3,2),(1,1),(1,1),(4,1)],6,6,2,[(3,1),(3,1),(3,2)],0⟩ (N 22762
  ⟨1,[(3,2),(1,1),(1,1),(2,1)],6,6,2,[(3,1),(3,1),(1,2)],0⟩ (N 22760
  ⟨1,[(3,2),(1,1),(1,1),(1,1)],6,4,2,[(3,1),(4,1)],1⟩ (L 22276
  ⟨1,[(3,1),(4,2),(1,1),(1,1)],6,6,2,[(3,2),(4,1),(3,1)],1⟩) (E)) (L 22764
  ⟨1,[(3,2),(1,1),(1,1),(3,1)],6,6,2,[(3,1),(3,1),(2,2)],0⟩)) (N 24696
  ⟨1,[(4,1),(3,2),(1,1),(1,1)],6,6,2,[(4,2),(3,1),(3,1)],1⟩ (N 24454
  ⟨1,[(4,1),(2,2),(1,1),(1,1)],6,6,2,[(4,2),(2,1),(3,1)],1⟩ (L 24212
  ⟨1,[(4,1),(1,2),(1,1),(1,1)],6,6,2,[(4,2),(1,1),(3,1)],1⟩) (E)) (L 24938
  ⟨1,[(4,1),(4,2),(1,1),(1,1)],6,6,2,[(4,2),(4,1),(3,1)],1⟩)))) (N 30772
  ⟨2,[(1,1),(1,1),(2,1),(3,1)],6,6,1,[(3,1),(1,2),(3,2)],0⟩ (N 30748
  ⟨2,[(1,1),(1,1),(1,1),(2,1)],6,4,1,[(4,1),(1,2)],0⟩ (N 25428
  ⟨1,[(4,2),(1,1),(1,1),(4,1)],6,6,2,[(4,1),(3,1),(3,2)],0⟩ (N 25426
  ⟨1,[(4,2),(1,1),(1,1),(3,1)],6,6,2,[(4,1),(3,1),(2,2)],0⟩ (L 25424
  ⟨1,[(4,2),(1,1),(1,1),(2,1)],6,6,2,[(4,1),(3,1),(1,2)],0⟩) (E)) (L 30746
  ⟨2,[(1,1),(1,1),(1,1),(1,1)],6,2,1,[(5,1)],1⟩)) (N 30768
  ⟨2,[(1,1),(1,1),(2,1),(1,1)],6,6,1,[(3,1),(1,2),(1,2)],0⟩ (N 30752
  ⟨2,[(1,1),(1,1),(1,1),(4,1)],6,4,1,[(4,1),(3,2)],0⟩ (L 30750
  ⟨2,[(1,1),(1,1),(1,1),(3,1)],6,4,1,[(4,1),(2,2)],0⟩) (E)) (L 30770
  ⟨2,[(1,1),(1,1),(2,1),(2,1)],6,6,1,[(3,1),(1,2),(2,2)],0⟩))) (N 30796
  ⟨2,[(1,1),(1,1),(3,1),(4,1)],6,6,1,[(3,1),(2,2),(4,2)],0⟩ (N 30792
  ⟨2,[(1,1),(1,1),(3,1),(2,1)],6,6,1,[(3,1),(2,2),(2,2)],0⟩ (N 30790
  ⟨2,[(1,1),(1,1),(3,1),(1,1)],6,6,1,[(3,1),(2,2),(1,2)],0⟩ (L 30774
  ⟨2,[(1,1),(1,1),(2,1),(4,1)],6,6,1,[(3,1),(1,2),(4,2)],0⟩) (E)) (L 30794
  ⟨2,[(1,1),(1,1),(3,1),(3,1)],6,6,1,[(3,1),(2,2),(3,2)],0⟩)) (N 30816
  ⟨2,[(1,1),(1,1),(4,1),(3,1)],6,6,1,[(3,1),(3,2),(3,2)],0⟩ (N 30814
  ⟨2,[(1,1),(1,1),(4,1),(2,1)],6,6,1,[(3,1),(3,2),(2,2)],0⟩ (L 30812
  ⟨2,[(1,1),(1,1),(4,1),(1,1)],6,6,1,[(3,1),(3,2),(1,2)],0⟩) (E)) (L 30818
  ⟨2,[(1,1),(1,1),(4,1),(4,1)],6,6,1,[(3,1),(3,2),(4,2)],0⟩)))))))

private def b3Ups74Bst2 : B3UpBst :=
  open B3UpBst in
  N 1608 ⟨1,[(1,2),(2,1),(1,2)],6,4,1,[(3,2),(3,1)],2⟩ (N 189
  ⟨1,[(3,2),(1,2)],5,6,1,[(1,1),(2,2),(1,1),(2,1)],2⟩ (N 144 ⟨1,[(1,2),(1,1)],4,4,1,[(2,1),(1,2)],1⟩
  (N 23 ⟨2,[(1,1)],3,4,2,[(2,2)],1⟩ (N 15 ⟨1,[(2,2)],3,6,1,[(1,1),(1,2),(1,2)],1⟩ (N 12
  ⟨1,[(1,1)],2,4,1,[(1,2),(1,1)],1⟩ (N 2 ⟨2,[],2,4,2,[(1,2)],1⟩ (L 1 ⟨1,[],1,2,1,[(1,1)],1⟩) (E)) (N
  14 ⟨1,[(2,1)],2,4,1,[(1,1),(1,1),(1,1)],1⟩ (L 13 ⟨1,[(1,2)],3,2,1,[(3,1)],2⟩) (E))) (N 18
  ⟨1,[(4,1)],2,4,1,[(1,1),(3,1),(1,1)],1⟩ (N 17 ⟨1,[(3,2)],3,6,1,[(1,1),(2,2),(1,2)],1⟩ (L 16
  ⟨1,[(3,1)],2,4,1,[(1,1),(2,1),(1,1)],1⟩) (E)) (L 19 ⟨1,[(4,2)],3,6,1,[(1,1),(3,2),(1,2)],1⟩))) (N
  133 ⟨1,[(1,1),(1,1)],3,6,1,[(1,2),(1,2),(1,1)],1⟩ (N 27 ⟨2,[(3,1)],3,6,2,[(1,2),(2,1),(1,1)],1⟩ (N
  25 ⟨2,[(2,1)],3,6,2,[(1,2),(1,1),(1,1)],1⟩ (L 24 ⟨2,[(1,2)],4,4,2,[(1,1),(2,1)],2⟩) (E)) (L 29
  ⟨2,[(4,1)],3,6,2,[(1,2),(3,1),(1,1)],1⟩)) (N 137
  ⟨1,[(1,1),(3,1)],3,6,1,[(1,2),(1,1),(2,1),(1,1)],1⟩ (N 135
  ⟨1,[(1,1),(2,1)],3,6,1,[(1,2),(1,1),(1,1),(1,1)],1⟩ (L 134
  ⟨1,[(1,1),(1,2)],4,4,1,[(1,2),(3,1)],2⟩) (E)) (L 139
  ⟨1,[(1,1),(4,1)],3,6,1,[(1,2),(1,1),(3,1),(1,1)],1⟩)))) (N 159
  ⟨1,[(2,1),(3,1)],3,6,1,[(1,1),(1,1),(1,1),(2,1),(1,1)],1⟩ (N 150
  ⟨1,[(1,2),(4,1)],4,4,1,[(3,1),(2,1),(1,1)],1⟩ (N 147 ⟨1,[(1,2),(2,2)],5,2,1,[(5,1)],2⟩ (N 146
  ⟨1,[(1,2),(2,1)],4,4,1,[(3,2),(1,1)],1⟩ (L 145 ⟨1,[(1,2),(1,2)],5,4,1,[(2,2),(2,1)],2⟩) (E)) (N
  149 ⟨1,[(1,2),(3,2)],5,6,1,[(3,1),(1,2),(1,2)],1⟩ (L 148
  ⟨1,[(1,2),(3,1)],4,4,1,[(3,1),(1,1),(1,1)],1⟩) (E))) (N 156
  ⟨1,[(2,1),(1,2)],4,4,1,[(1,1),(1,1),(3,1)],2⟩ (N 155
  ⟨1,[(2,1),(1,1)],3,6,1,[(1,1),(1,1),(1,2),(1,1)],1⟩ (L 151
  ⟨1,[(1,2),(4,2)],5,6,1,[(3,1),(2,2),(1,2)],1⟩) (E)) (L 157
  ⟨1,[(2,1),(2,1)],3,6,1,[(1,1),(1,1),(1,1),(1,1),(1,1)],1⟩))) (N 178
  ⟨1,[(3,1),(1,2)],4,4,1,[(1,1),(2,1),(3,1)],2⟩ (N 167
  ⟨1,[(2,2),(1,2)],5,6,1,[(1,1),(1,2),(1,1),(2,1)],2⟩ (N 166
  ⟨1,[(2,2),(1,1)],4,6,1,[(1,1),(1,2),(2,2)],1⟩ (L 161
  ⟨1,[(2,1),(4,1)],3,6,1,[(1,1),(1,1),(1,1),(3,1),(1,1)],1⟩) (E)) (L 177
  ⟨1,[(3,1),(1,1)],3,6,1,[(1,1),(2,1),(1,2),(1,1)],1⟩)) (N 183
  ⟨1,[(3,1),(4,1)],3,6,1,[(1,1),(2,1),(1,1),(3,1),(1,1)],1⟩ (N 181
  ⟨1,[(3,1),(3,1)],3,6,1,[(1,1),(2,1),(1,1),(2,1),(1,1)],1⟩ (L 179
  ⟨1,[(3,1),(2,1)],3,6,1,[(1,1),(2,1),(1,1),(1,1),(1,1)],1⟩) (E)) (L 188
  ⟨1,[(3,2),(1,1)],4,6,1,[(1,1),(2,2),(2,2)],1⟩))))) (N 321
  ⟨2,[(4,1),(1,2)],5,6,2,[(1,2),(3,1),(3,1)],2⟩ (N 258 ⟨2,[(1,1),(3,1)],4,6,2,[(2,2),(2,1),(1,1)],1⟩
  (N 210 ⟨1,[(4,2),(1,1)],4,6,1,[(1,1),(3,2),(2,2)],1⟩ (N 201
  ⟨1,[(4,1),(2,1)],3,6,1,[(1,1),(3,1),(1,1),(1,1),(1,1)],1⟩ (N 200
  ⟨1,[(4,1),(1,2)],4,4,1,[(1,1),(3,1),(3,1)],2⟩ (L 199
  ⟨1,[(4,1),(1,1)],3,6,1,[(1,1),(3,1),(1,2),(1,1)],1⟩) (E)) (N 205
  ⟨1,[(4,1),(4,1)],3,6,1,[(1,1),(3,1),(1,1),(3,1),(1,1)],1⟩ (L 203
  ⟨1,[(4,1),(3,1)],3,6,1,[(1,1),(3,1),(1,1),(2,1),(1,1)],1⟩) (E))) (N 255
  ⟨2,[(1,1),(1,2)],5,4,2,[(2,1),(2,1)],2⟩ (N 254 ⟨2,[(1,1),(1,1)],4,4,2,[(3,2)],1⟩ (L 211
  ⟨1,[(4,2),(1,2)],5,6,1,[(1,1),(3,2),(1,1),(2,1)],2⟩) (E)) (L 256
  ⟨2,[(1,1),(2,1)],4,6,2,[(2,2),(1,1),(1,1)],1⟩))) (N 268 ⟨2,[(1,2),(2,2)],6,4,2,[(1,1),(4,1)],2⟩ (N
  266 ⟨2,[(1,2),(1,2)],6,6,2,[(1,1),(1,2),(2,1)],2⟩ (N 265
  ⟨2,[(1,2),(1,1)],5,6,2,[(1,1),(1,1),(1,2)],1⟩ (L 260
  ⟨2,[(1,1),(4,1)],4,6,2,[(2,2),(3,1),(1,1)],1⟩) (E)) (L 267
  ⟨2,[(1,2),(2,1)],5,6,2,[(1,1),(2,2),(1,1)],1⟩)) (N 277
  ⟨2,[(2,1),(1,2)],5,6,2,[(1,2),(1,1),(3,1)],2⟩ (N 271
  ⟨2,[(1,2),(4,1)],5,6,2,[(1,1),(2,1),(2,1),(1,1)],1⟩ (L 269
  ⟨2,[(1,2),(3,1)],5,6,2,[(1,1),(2,1),(1,1),(1,1)],1⟩) (E)) (L 299
  ⟨2,[(3,1),(1,2)],5,6,2,[(1,2),(2,1),(3,1)],2⟩)))) (N 1585
  ⟨1,[(1,2),(1,1),(1,1)],5,4,1,[(2,1),(2,2)],1⟩ (N 1479
  ⟨1,[(1,1),(1,2),(3,1)],5,6,1,[(1,2),(3,1),(1,1),(1,1)],1⟩ (N 1476
  ⟨1,[(1,1),(1,2),(1,2)],6,6,1,[(1,2),(2,2),(2,1)],2⟩ (N 1475
  ⟨1,[(1,1),(1,2),(1,1)],5,6,1,[(1,2),(2,1),(1,2)],1⟩ (L 1465
  ⟨1,[(1,1),(1,1),(1,2)],5,6,1,[(1,2),(1,2),(3,1)],2⟩) (E)) (N 1478
  ⟨1,[(1,1),(1,2),(2,2)],6,4,1,[(1,2),(5,1)],2⟩ (L 1477
  ⟨1,[(1,1),(1,2),(2,1)],5,6,1,[(1,2),(3,2),(1,1)],1⟩) (E))) (N 1509
  ⟨1,[(1,1),(3,1),(1,2)],5,6,1,[(1,2),(1,1),(2,1),(3,1)],2⟩ (N 1487
  ⟨1,[(1,1),(2,1),(1,2)],5,6,1,[(1,2),(1,1),(1,1),(3,1)],2⟩ (L 1481
  ⟨1,[(1,1),(1,2),(4,1)],5,6,1,[(1,2),(3,1),(2,1),(1,1)],1⟩) (E)) (L 1531
  ⟨1,[(1,1),(4,1),(1,2)],5,6,1,[(1,2),(1,1),(3,1),(3,1)],2⟩))) (N 1596
  ⟨1,[(1,2),(1,2),(1,1)],6,6,1,[(2,2),(1,1),(1,2)],1⟩ (N 1589
  ⟨1,[(1,2),(1,1),(3,1)],5,6,1,[(2,1),(1,2),(2,1),(1,1)],1⟩ (N 1587
  ⟨1,[(1,2),(1,1),(2,1)],5,6,1,[(2,1),(1,2),(1,1),(1,1)],1⟩ (L 1586
  ⟨1,[(1,2),(1,1),(1,2)],6,4,1,[(2,1),(1,1),(2,1)],2⟩) (E)) (L 1591
  ⟨1,[(1,2),(1,1),(4,1)],5,6,1,[(2,1),(1,2),(3,1),(1,1)],1⟩)) (N 1602
  ⟨1,[(1,2),(1,2),(4,1)],6,6,1,[(2,2),(2,1),(2,1),(1,1)],1⟩ (N 1600
  ⟨1,[(1,2),(1,2),(3,1)],6,6,1,[(2,2),(2,1),(1,1),(1,1)],1⟩ (L 1598
  ⟨1,[(1,2),(1,2),(2,1)],6,6,1,[(2,2),(2,2),(1,1)],1⟩) (E)) (L 1607
  ⟨1,[(1,2),(2,1),(1,1)],5,6,1,[(3,2),(1,2),(1,1)],1⟩)))))) (N 2069
  ⟨1,[(3,2),(1,1),(1,1)],5,6,1,[(1,1),(2,2),(3,2)],1⟩ (N 1717
  ⟨1,[(2,1),(1,2),(1,1)],5,6,1,[(1,1),(1,1),(2,1),(1,2)],1⟩ (N 1633
  ⟨1,[(1,2),(3,1),(3,1)],5,6,1,[(3,1),(1,1),(1,1),(2,1),(1,1)],1⟩ (N 1622
  ⟨1,[(1,2),(2,2),(3,1)],6,4,1,[(5,1),(1,1),(1,1)],1⟩ (N 1613
  ⟨1,[(1,2),(2,1),(4,1)],5,6,1,[(3,2),(1,1),(3,1),(1,1)],1⟩ (N 1611
  ⟨1,[(1,2),(2,1),(3,1)],5,6,1,[(3,2),(1,1),(2,1),(1,1)],1⟩ (L 1609
  ⟨1,[(1,2),(2,1),(2,1)],5,6,1,[(3,2),(1,1),(1,1),(1,1)],1⟩) (E)) (N 1620
  ⟨1,[(1,2),(2,2),(2,1)],6,4,1,[(5,2),(1,1)],1⟩ (L 1618
  ⟨1,[(1,2),(2,2),(1,1)],6,4,1,[(4,1),(1,2)],1⟩) (E))) (N 1630
  ⟨1,[(1,2),(3,1),(1,2)],6,4,1,[(3,1),(1,1),(3,1)],2⟩ (N 1629
  ⟨1,[(1,2),(3,1),(1,1)],5,6,1,[(3,1),(1,1),(1,2),(1,1)],1⟩ (L 1624
  ⟨1,[(1,2),(2,2),(4,1)],6,4,1,[(5,1),(2,1),(1,1)],1⟩) (E)) (L 1631
  ⟨1,[(1,2),(3,1),(2,1)],5,6,1,[(3,1),(1,1),(1,1),(1,1),(1,1)],1⟩))) (N 1653
  ⟨1,[(1,2),(4,1),(2,1)],5,6,1,[(3,1),(2,1),(1,1),(1,1),(1,1)],1⟩ (N 1651
  ⟨1,[(1,2),(4,1),(1,1)],5,6,1,[(3,1),(2,1),(1,2),(1,1)],1⟩ (N 1640
  ⟨1,[(1,2),(3,2),(1,1)],6,6,1,[(3,1),(1,2),(2,2)],1⟩ (L 1635
  ⟨1,[(1,2),(3,1),(4,1)],5,6,1,[(3,1),(1,1),(1,1),(3,1),(1,1)],1⟩) (E)) (L 1652
  ⟨1,[(1,2),(4,1),(1,2)],6,4,1,[(3,1),(2,1),(3,1)],2⟩)) (N 1662
  ⟨1,[(1,2),(4,2),(1,1)],6,6,1,[(3,1),(2,2),(2,2)],1⟩ (N 1657
  ⟨1,[(1,2),(4,1),(4,1)],5,6,1,[(3,1),(2,1),(1,1),(3,1),(1,1)],1⟩ (L 1655
  ⟨1,[(1,2),(4,1),(3,1)],5,6,1,[(3,1),(2,1),(1,1),(2,1),(1,1)],1⟩) (E)) (L 1707
  ⟨1,[(2,1),(1,1),(1,2)],5,6,1,[(1,1),(1,1),(1,2),(3,1)],2⟩)))) (N 1949
  ⟨1,[(3,1),(1,1),(1,2)],5,6,1,[(1,1),(2,1),(1,2),(3,1)],2⟩ (N 1729
  ⟨1,[(2,1),(2,1),(1,2)],5,6,1,[(1,1),(1,1),(1,1),(1,1),(3,1)],2⟩ (N 1720
  ⟨1,[(2,1),(1,2),(2,2)],6,4,1,[(1,1),(1,1),(5,1)],2⟩ (N 1719
  ⟨1,[(2,1),(1,2),(2,1)],5,6,1,[(1,1),(1,1),(3,2),(1,1)],1⟩ (L 1718
  ⟨1,[(2,1),(1,2),(1,2)],6,6,1,[(1,1),(1,1),(2,2),(2,1)],2⟩) (E)) (N 1723
  ⟨1,[(2,1),(1,2),(4,1)],5,6,1,[(1,1),(1,1),(3,1),(2,1),(1,1)],1⟩ (L 1721
  ⟨1,[(2,1),(1,2),(3,1)],5,6,1,[(1,1),(1,1),(3,1),(1,1),(1,1)],1⟩) (E))) (N 1827
  ⟨1,[(2,2),(1,1),(1,1)],5,6,1,[(1,1),(1,2),(3,2)],1⟩ (N 1773
  ⟨1,[(2,1),(4,1),(1,2)],5,6,1,[(1,1),(1,1),(1,1),(3,1),(3,1)],2⟩ (L 1751
  ⟨1,[(2,1),(3,1),(1,2)],5,6,1,[(1,1),(1,1),(1,1),(2,1),(3,1)],2⟩) (E)) (L 1828
  ⟨1,[(2,2),(1,1),(1,2)],6,6,1,[(1,1),(1,2),(2,1),(2,1)],2⟩))) (N 1963
  ⟨1,[(3,1),(1,2),(3,1)],5,6,1,[(1,1),(2,1),(3,1),(1,1),(1,1)],1⟩ (N 1961
  ⟨1,[(3,1),(1,2),(2,1)],5,6,1,[(1,1),(2,1),(3,2),(1,1)],1⟩ (N 1960
  ⟨1,[(3,1),(1,2),(1,2)],6,6,1,[(1,1),(2,1),(2,2),(2,1)],2⟩ (L 1959
  ⟨1,[(3,1),(1,2),(1,1)],5,6,1,[(1,1),(2,1),(2,1),(1,2)],1⟩) (E)) (L 1962
  ⟨1,[(3,1),(1,2),(2,2)],6,4,1,[(1,1),(2,1),(5,1)],2⟩)) (N 1993
  ⟨1,[(3,1),(3,1),(1,2)],5,6,1,[(1,1),(2,1),(1,1),(2,1),(3,1)],2⟩ (N 1971
  ⟨1,[(3,1),(2,1),(1,2)],5,6,1,[(1,1),(2,1),(1,1),(1,1),(3,1)],2⟩ (L 1965
  ⟨1,[(3,1),(1,2),(4,1)],5,6,1,[(1,1),(2,1),(3,1),(2,1),(1,1)],1⟩) (E)) (L 2015
  ⟨1,[(3,1),(4,1),(1,2)],5,6,1,[(1,1),(2,1),(1,1),(3,1),(3,1)],2⟩))))) (N 2810
  ⟨2,[(1,1),(1,2),(3,1)],6,6,2,[(2,1),(2,1),(1,1),(1,1)],1⟩ (N 2257
  ⟨1,[(4,1),(4,1),(1,2)],5,6,1,[(1,1),(3,1),(1,1),(3,1),(3,1)],2⟩ (N 2204
  ⟨1,[(4,1),(1,2),(2,2)],6,4,1,[(1,1),(3,1),(5,1)],2⟩ (N 2201
  ⟨1,[(4,1),(1,2),(1,1)],5,6,1,[(1,1),(3,1),(2,1),(1,2)],1⟩ (N 2191
  ⟨1,[(4,1),(1,1),(1,2)],5,6,1,[(1,1),(3,1),(1,2),(3,1)],2⟩ (L 2070
  ⟨1,[(3,2),(1,1),(1,2)],6,6,1,[(1,1),(2,2),(2,1),(2,1)],2⟩) (E)) (N 2203
  ⟨1,[(4,1),(1,2),(2,1)],5,6,1,[(1,1),(3,1),(3,2),(1,1)],1⟩ (L 2202
  ⟨1,[(4,1),(1,2),(1,2)],6,6,1,[(1,1),(3,1),(2,2),(2,1)],2⟩) (E))) (N 2213
  ⟨1,[(4,1),(2,1),(1,2)],5,6,1,[(1,1),(3,1),(1,1),(1,1),(3,1)],2⟩ (N 2207
  ⟨1,[(4,1),(1,2),(4,1)],5,6,1,[(1,1),(3,1),(3,1),(2,1),(1,1)],1⟩ (L 2205
  ⟨1,[(4,1),(1,2),(3,1)],5,6,1,[(1,1),(3,1),(3,1),(1,1),(1,1)],1⟩) (E)) (L 2235
  ⟨1,[(4,1),(3,1),(1,2)],5,6,1,[(1,1),(3,1),(1,1),(2,1),(3,1)],2⟩))) (N 2797
  ⟨2,[(1,1),(1,1),(2,1)],5,6,2,[(3,2),(1,1),(1,1)],1⟩ (N 2795
  ⟨2,[(1,1),(1,1),(1,1)],5,4,2,[(4,2)],1⟩ (N 2312
  ⟨1,[(4,2),(1,1),(1,2)],6,6,1,[(1,1),(3,2),(2,1),(2,1)],2⟩ (L 2311
  ⟨1,[(4,2),(1,1),(1,1)],5,6,1,[(1,1),(3,2),(3,2)],1⟩) (E)) (L 2796
  ⟨2,[(1,1),(1,1),(1,2)],6,4,2,[(3,1),(2,1)],2⟩)) (N 2806
  ⟨2,[(1,1),(1,2),(1,1)],6,6,2,[(2,1),(1,1),(1,2)],1⟩ (N 2801
  ⟨2,[(1,1),(1,1),(4,1)],5,6,2,[(3,2),(3,1),(1,1)],1⟩ (L 2799
  ⟨2,[(1,1),(1,1),(3,1)],5,6,2,[(3,2),(2,1),(1,1)],1⟩) (E)) (L 2808
  ⟨2,[(1,1),(1,2),(2,1)],6,6,2,[(2,1),(2,2),(1,1)],1⟩)))) (N 18888
  ⟨1,[(2,1),(1,2),(1,1),(1,1)],6,6,1,[(1,1),(1,1),(2,1),(2,2)],1⟩ (N 16226
  ⟨1,[(1,1),(1,2),(1,1),(1,1)],6,6,1,[(1,2),(2,1),(2,2)],1⟩ (N 2840
  ⟨2,[(1,1),(3,1),(1,2)],6,6,2,[(2,2),(2,1),(3,1)],2⟩ (N 2818
  ⟨2,[(1,1),(2,1),(1,2)],6,6,2,[(2,2),(1,1),(3,1)],2⟩ (L 2812
  ⟨2,[(1,1),(1,2),(4,1)],6,6,2,[(2,1),(2,1),(2,1),(1,1)],1⟩) (E)) (N 2916
  ⟨2,[(1,2),(1,1),(1,1)],6,6,2,[(1,1),(1,1),(2,2)],1⟩ (L 2862
  ⟨2,[(1,1),(4,1),(1,2)],6,6,2,[(2,2),(3,1),(3,1)],2⟩) (E))) (N 17440
  ⟨1,[(1,2),(1,1),(1,1),(3,1)],6,6,1,[(2,1),(2,2),(2,1),(1,1)],1⟩ (N 17438
  ⟨1,[(1,2),(1,1),(1,1),(2,1)],6,6,1,[(2,1),(2,2),(1,1),(1,1)],1⟩ (L 17436
  ⟨1,[(1,2),(1,1),(1,1),(1,1)],6,4,1,[(2,1),(3,2)],1⟩) (E)) (L 17442
  ⟨1,[(1,2),(1,1),(1,1),(4,1)],6,6,1,[(2,1),(2,2),(3,1),(1,1)],1⟩))) (N 25422
  ⟨1,[(4,2),(1,1),(1,1),(1,1)],6,6,1,[(1,1),(3,2),(4,2)],1⟩ (N 22760
  ⟨1,[(3,2),(1,1),(1,1),(1,1)],6,6,1,[(1,1),(2,2),(4,2)],1⟩ (N 21550
  ⟨1,[(3,1),(1,2),(1,1),(1,1)],6,6,1,[(1,1),(2,1),(2,1),(2,2)],1⟩ (L 20098
  ⟨1,[(2,2),(1,1),(1,1),(1,1)],6,6,1,[(1,1),(1,2),(4,2)],1⟩) (E)) (L 24212
  ⟨1,[(4,1),(1,2),(1,1),(1,1)],6,6,1,[(1,1),(3,1),(2,1),(2,2)],1⟩)) (N 30750
  ⟨2,[(1,1),(1,1),(1,1),(3,1)],6,6,2,[(4,2),(2,1),(1,1)],1⟩ (N 30748
  ⟨2,[(1,1),(1,1),(1,1),(2,1)],6,6,2,[(4,2),(1,1),(1,1)],1⟩ (L 30746
  ⟨2,[(1,1),(1,1),(1,1),(1,1)],6,4,2,[(5,2)],1⟩) (E)) (L 30752
  ⟨2,[(1,1),(1,1),(1,1),(4,1)],6,6,2,[(4,2),(3,1),(1,1)],1⟩))))))

private def b3Ups74Bst3 : B3UpBst :=
  open B3UpBst in
  N 2808 ⟨2,[(1,1),(1,2),(2,1)],6,6,1,[(1,1),(1,2),(2,1),(2,1)],2⟩ (N 276
  ⟨2,[(2,1),(1,1)],4,6,1,[(1,2),(2,2),(2,1)],2⟩ (N 144 ⟨1,[(1,2),(1,1)],4,6,2,[(2,2),(1,1),(1,1)],2⟩
  (N 24 ⟨2,[(1,2)],4,4,1,[(2,1),(1,2)],2⟩ (N 12 ⟨1,[(1,1)],2,4,2,[(1,1),(2,1)],2⟩ (N 2
  ⟨2,[],2,4,1,[(1,2),(1,1)],2⟩ (L 1 ⟨1,[],1,4,2,[(1,2)],1⟩) (E)) (N 23
  ⟨2,[(1,1)],3,4,1,[(1,1),(1,1),(1,1)],2⟩ (L 13 ⟨1,[(1,2)],3,4,2,[(3,2)],2⟩) (E))) (N 134
  ⟨1,[(1,1),(1,2)],4,6,2,[(1,1),(1,1),(2,2)],2⟩ (N 133 ⟨1,[(1,1),(1,1)],3,6,2,[(1,1),(1,2),(2,1)],2⟩
  (L 25 ⟨2,[(2,1)],3,4,1,[(1,2),(3,1)],2⟩) (E)) (L 135 ⟨1,[(1,1),(2,1)],3,4,2,[(1,1),(4,1)],2⟩))) (N
  256 ⟨2,[(1,1),(2,1)],4,4,1,[(1,1),(1,1),(3,1)],2⟩ (N 147 ⟨1,[(1,2),(2,2)],5,4,2,[(5,2)],2⟩ (N 146
  ⟨1,[(1,2),(2,1)],4,4,2,[(3,1),(2,1)],2⟩ (L 145 ⟨1,[(1,2),(1,2)],5,6,2,[(2,1),(1,1),(1,2)],2⟩) (E))
  (N 255 ⟨2,[(1,1),(1,2)],5,6,1,[(1,1),(1,2),(2,2)],2⟩ (L 254
  ⟨2,[(1,1),(1,1)],4,4,1,[(1,1),(2,1),(1,1)],2⟩) (E))) (N 267
  ⟨2,[(1,2),(2,1)],5,4,1,[(2,1),(1,1),(2,1)],2⟩ (N 266 ⟨2,[(1,2),(1,2)],6,6,1,[(2,2),(1,1),(1,2)],2⟩
  (L 265 ⟨2,[(1,2),(1,1)],5,4,1,[(3,2),(1,1)],2⟩) (E)) (L 268
  ⟨2,[(1,2),(2,2)],6,4,1,[(2,1),(3,2)],2⟩)))) (N 1596
  ⟨1,[(1,2),(1,2),(1,1)],6,6,2,[(2,1),(2,2),(1,1)],2⟩ (N 1486
  ⟨1,[(1,1),(2,1),(1,1)],4,6,2,[(1,1),(3,2),(2,1)],2⟩ (N 1466
  ⟨1,[(1,1),(1,1),(2,1)],4,6,2,[(1,1),(1,2),(4,1)],2⟩ (N 278 ⟨2,[(2,1),(2,1)],4,4,1,[(1,2),(5,1)],2⟩
  (L 277 ⟨2,[(2,1),(1,2)],5,6,1,[(1,2),(2,1),(2,2)],2⟩) (E)) (N 1478
  ⟨1,[(1,1),(1,2),(2,2)],6,6,2,[(1,1),(1,1),(4,2)],2⟩ (L 1477
  ⟨1,[(1,1),(1,2),(2,1)],5,6,2,[(1,1),(1,1),(2,1),(2,1)],2⟩) (E))) (N 1585
  ⟨1,[(1,2),(1,1),(1,1)],5,6,2,[(2,2),(2,1),(1,1)],2⟩ (N 1488
  ⟨1,[(1,1),(2,1),(2,1)],4,4,2,[(1,1),(5,1)],2⟩ (L 1487
  ⟨1,[(1,1),(2,1),(1,2)],5,6,2,[(1,1),(3,1),(2,2)],2⟩) (E)) (L 1587
  ⟨1,[(1,2),(1,1),(2,1)],5,6,2,[(2,2),(1,1),(3,1)],2⟩))) (N 1618
  ⟨1,[(1,2),(2,2),(1,1)],6,6,2,[(4,2),(1,1),(1,1)],2⟩ (N 1608
  ⟨1,[(1,2),(2,1),(1,2)],6,6,2,[(3,1),(1,1),(2,2)],2⟩ (N 1607
  ⟨1,[(1,2),(2,1),(1,1)],5,6,2,[(3,1),(1,2),(2,1)],2⟩ (L 1598
  ⟨1,[(1,2),(1,2),(2,1)],6,6,2,[(2,1),(1,1),(1,1),(2,1)],2⟩) (E)) (L 1609
  ⟨1,[(1,2),(2,1),(2,1)],5,4,2,[(3,1),(4,1)],2⟩)) (N 2796
  ⟨2,[(1,1),(1,1),(1,2)],6,6,1,[(1,1),(2,2),(2,2)],2⟩ (N 2795
  ⟨2,[(1,1),(1,1),(1,1)],5,4,1,[(1,1),(3,1),(1,1)],2⟩ (L 1620
  ⟨1,[(1,2),(2,2),(2,1)],6,4,2,[(5,1),(2,1)],2⟩) (E)) (L 2797
  ⟨2,[(1,1),(1,1),(2,1)],5,4,1,[(1,1),(2,1),(3,1)],2⟩))))) (N 17438
  ⟨1,[(1,2),(1,1),(1,1),(2,1)],6,6,2,[(2,2),(2,1),(3,1)],2⟩ (N 3060
  ⟨2,[(2,1),(2,1),(1,2)],6,6,1,[(1,2),(4,1),(2,2)],2⟩ (N 2938
  ⟨2,[(1,2),(2,1),(1,1)],6,6,1,[(2,1),(1,1),(1,2),(2,1)],2⟩ (N 2819
  ⟨2,[(1,1),(2,1),(2,1)],5,4,1,[(1,1),(1,1),(5,1)],2⟩ (N 2818
  ⟨2,[(1,1),(2,1),(1,2)],6,6,1,[(1,1),(1,1),(2,1),(2,2)],2⟩ (L 2817
  ⟨2,[(1,1),(2,1),(1,1)],5,6,1,[(1,1),(1,1),(2,2),(2,1)],2⟩) (E)) (N 2918
  ⟨2,[(1,2),(1,1),(2,1)],6,4,1,[(3,2),(3,1)],2⟩ (L 2916
  ⟨2,[(1,2),(1,1),(1,1)],6,4,1,[(3,1),(1,1),(1,1)],2⟩) (E))) (N 3050
  ⟨2,[(2,1),(1,2),(2,1)],6,6,1,[(1,2),(2,1),(2,1),(2,1)],2⟩ (N 3039
  ⟨2,[(2,1),(1,1),(2,1)],5,6,1,[(1,2),(2,2),(4,1)],2⟩ (L 2940
  ⟨2,[(1,2),(2,1),(2,1)],6,4,1,[(2,1),(1,1),(4,1)],2⟩) (E)) (L 3059
  ⟨2,[(2,1),(2,1),(1,1)],5,6,1,[(1,2),(4,2),(2,1)],2⟩))) (N 16360
  ⟨1,[(1,1),(2,1),(1,2),(2,1)],6,6,2,[(1,1),(3,1),(2,1),(2,1)],2⟩ (N 16250
  ⟨1,[(1,1),(1,2),(2,1),(2,1)],6,6,2,[(1,1),(1,1),(2,1),(4,1)],2⟩ (N 16129
  ⟨1,[(1,1),(1,1),(2,1),(2,1)],5,6,2,[(1,1),(1,2),(5,1)],2⟩ (L 3061
  ⟨2,[(2,1),(2,1),(2,1)],5,4,1,[(1,2),(5,1)],2⟩) (E)) (L 16349
  ⟨1,[(1,1),(2,1),(1,1),(2,1)],5,6,2,[(1,1),(3,2),(4,1)],2⟩)) (N 16371
  ⟨1,[(1,1),(2,1),(2,1),(2,1)],5,4,2,[(1,1),(5,1)],2⟩ (N 16370
  ⟨1,[(1,1),(2,1),(2,1),(1,2)],6,6,2,[(1,1),(5,1),(2,2)],2⟩ (L 16369
  ⟨1,[(1,1),(2,1),(2,1),(1,1)],5,6,2,[(1,1),(5,2),(2,1)],2⟩) (E)) (L 17436
  ⟨1,[(1,2),(1,1),(1,1),(1,1)],6,6,2,[(2,2),(3,1),(1,1)],2⟩)))) (N 31012
  ⟨2,[(1,1),(2,1),(2,1),(2,1)],6,4,1,[(1,1),(1,1),(5,1)],2⟩ (N 30748
  ⟨2,[(1,1),(1,1),(1,1),(2,1)],6,4,1,[(1,1),(3,1),(3,1)],2⟩ (N 17700
  ⟨1,[(1,2),(2,1),(2,1),(1,1)],6,6,2,[(3,1),(3,2),(2,1)],2⟩ (N 17680
  ⟨1,[(1,2),(2,1),(1,1),(2,1)],6,6,2,[(3,1),(1,2),(4,1)],2⟩ (L 17460
  ⟨1,[(1,2),(1,1),(2,1),(2,1)],6,6,2,[(2,2),(1,1),(5,1)],2⟩) (E)) (N 30746
  ⟨2,[(1,1),(1,1),(1,1),(1,1)],6,4,1,[(1,1),(4,1),(1,1)],2⟩ (L 17702
  ⟨1,[(1,2),(2,1),(2,1),(2,1)],6,4,2,[(3,1),(5,1)],2⟩) (E))) (N 30990
  ⟨2,[(1,1),(2,1),(1,1),(2,1)],6,6,1,[(1,1),(1,1),(2,2),(4,1)],2⟩ (N 30770
  ⟨2,[(1,1),(1,1),(2,1),(2,1)],6,4,1,[(1,1),(2,1),(5,1)],2⟩ (L 30768
  ⟨2,[(1,1),(1,1),(2,1),(1,1)],6,6,1,[(1,1),(2,1),(2,2),(2,1)],2⟩) (E)) (L 31010
  ⟨2,[(1,1),(2,1),(2,1),(1,1)],6,6,1,[(1,1),(1,1),(4,2),(2,1)],2⟩))) (N 177422
  ⟨1,[(1,1),(1,1),(2,1),(2,1),(2,1)],6,6,2,[(1,1),(1,2),(5,1)],2⟩ (N 33672
  ⟨2,[(2,1),(2,1),(2,1),(1,1)],6,6,1,[(1,2),(5,2),(2,1)],2⟩ (N 33652
  ⟨2,[(2,1),(2,1),(1,1),(2,1)],6,6,1,[(1,2),(4,2),(4,1)],2⟩ (L 33432
  ⟨2,[(2,1),(1,1),(2,1),(2,1)],6,6,1,[(1,2),(2,2),(5,1)],2⟩) (E)) (L 33674
  ⟨2,[(2,1),(2,1),(2,1),(2,1)],6,4,1,[(1,2),(5,1)],2⟩)) (N 180082
  ⟨1,[(1,1),(2,1),(2,1),(2,1),(1,1)],6,6,2,[(1,1),(5,2),(2,1)],2⟩ (N 180062
  ⟨1,[(1,1),(2,1),(2,1),(1,1),(2,1)],6,6,2,[(1,1),(5,2),(4,1)],2⟩ (L 179842
  ⟨1,[(1,1),(2,1),(1,1),(2,1),(2,1)],6,6,2,[(1,1),(3,2),(5,1)],2⟩) (E)) (L 180084
  ⟨1,[(1,1),(2,1),(2,1),(2,1),(2,1)],6,4,2,[(1,1),(5,1)],2⟩)))))

private def b3Ups74Bst4 : B3UpBst :=
  open B3UpBst in
  N 1590 ⟨1,[(1,2),(1,1),(3,2)],6,6,1,[(1,1),(1,1),(4,2),(2,1)],3⟩ (N 266
  ⟨2,[(1,2),(1,2)],6,6,2,[(2,1),(2,2),(1,1)],3⟩ (N 134 ⟨1,[(1,1),(1,2)],4,4,1,[(3,1),(1,1),(1,1)],3⟩
  (N 15 ⟨1,[(2,2)],3,6,1,[(1,2),(2,2),(2,1)],3⟩ (N 12 ⟨1,[(1,1)],2,4,1,[(2,1),(1,2)],2⟩ (N 2
  ⟨2,[],2,4,2,[(1,1),(2,1)],3⟩ (L 1 ⟨1,[],1,4,1,[(1,2),(1,1)],2⟩) (E)) (L 13
  ⟨1,[(1,2)],3,4,1,[(1,1),(2,1),(1,1)],3⟩)) (N 28 ⟨2,[(3,2)],4,6,2,[(1,1),(3,2),(2,1)],3⟩ (N 25
  ⟨2,[(2,1)],3,6,2,[(1,1),(1,1),(2,2)],2⟩ (L 24 ⟨2,[(1,2)],4,6,2,[(2,2),(1,1),(1,1)],3⟩) (E)) (L 133
  ⟨1,[(1,1),(1,1)],3,6,1,[(2,2),(1,1),(1,2)],2⟩))) (N 147
  ⟨1,[(1,2),(2,2)],5,4,1,[(1,1),(4,1),(1,1)],3⟩ (N 144 ⟨1,[(1,2),(1,1)],4,4,1,[(1,1),(1,1),(3,1)],3⟩
  (N 136 ⟨1,[(1,1),(2,2)],4,6,1,[(2,1),(1,1),(1,2),(2,1)],3⟩ (L 135
  ⟨1,[(1,1),(2,1)],3,4,1,[(2,1),(3,2)],2⟩) (E)) (L 146
  ⟨1,[(1,2),(2,1)],4,6,1,[(1,1),(2,2),(2,2)],2⟩)) (N 166 ⟨1,[(2,2),(1,1)],4,4,1,[(1,2),(5,1)],3⟩ (L
  149 ⟨1,[(1,2),(3,2)],5,6,1,[(1,1),(2,1),(2,2),(2,1)],3⟩) (L 265
  ⟨2,[(1,2),(1,1)],5,4,2,[(3,1),(2,1)],3⟩)))) (N 1477
  ⟨1,[(1,1),(1,2),(2,1)],5,6,1,[(3,1),(1,2),(2,2)],2⟩ (N 1465
  ⟨1,[(1,1),(1,1),(1,2)],5,6,1,[(2,2),(2,1),(1,1),(1,1)],3⟩ (N 287
  ⟨2,[(2,2),(1,1)],5,6,2,[(1,1),(1,2),(4,1)],3⟩ (N 278 ⟨2,[(2,1),(2,1)],4,6,2,[(1,1),(1,1),(4,2)],2⟩
  (L 268 ⟨2,[(1,2),(2,2)],6,6,2,[(2,2),(3,1),(1,1)],3⟩) (E)) (L 309
  ⟨2,[(3,2),(1,1)],5,4,2,[(1,1),(5,1)],3⟩)) (N 1475 ⟨1,[(1,1),(1,2),(1,1)],5,4,1,[(3,2),(3,1)],3⟩ (L
  1466 ⟨1,[(1,1),(1,1),(2,1)],4,6,1,[(2,2),(1,1),(3,2)],2⟩) (L 1476
  ⟨1,[(1,1),(1,2),(1,2)],6,4,1,[(5,2),(1,1)],3⟩))) (N 1488
  ⟨1,[(1,1),(2,1),(2,1)],4,4,1,[(2,1),(5,2)],2⟩ (N 1486
  ⟨1,[(1,1),(2,1),(1,1)],4,6,1,[(2,1),(2,1),(1,1),(1,2)],2⟩ (N 1480
  ⟨1,[(1,1),(1,2),(3,2)],6,6,1,[(3,1),(1,1),(2,2),(2,1)],3⟩ (L 1478
  ⟨1,[(1,1),(1,2),(2,2)],6,4,1,[(3,1),(3,1),(1,1)],3⟩) (E)) (L 1487
  ⟨1,[(1,1),(2,1),(1,2)],5,6,1,[(2,1),(2,2),(2,1),(1,1)],3⟩)) (N 1497
  ⟨1,[(1,1),(2,2),(1,1)],5,4,1,[(2,1),(1,1),(4,1)],3⟩ (L 1489
  ⟨1,[(1,1),(2,1),(2,2)],5,6,1,[(2,1),(3,1),(1,2),(2,1)],3⟩) (L 1587
  ⟨1,[(1,2),(1,1),(2,1)],5,6,1,[(1,1),(1,1),(2,1),(2,2)],2⟩))))) (N 16348
  ⟨1,[(1,1),(2,1),(1,1),(1,2)],6,6,1,[(2,1),(2,1),(2,1),(1,1),(1,1)],3⟩ (N 2918
  ⟨2,[(1,2),(1,1),(2,1)],6,6,2,[(3,1),(1,1),(2,2)],2⟩ (N 1640
  ⟨1,[(1,2),(3,2),(1,1)],6,4,1,[(1,1),(2,1),(5,1)],3⟩ (N 1618
  ⟨1,[(1,2),(2,2),(1,1)],6,4,1,[(1,1),(3,1),(3,1)],3⟩ (N 1609
  ⟨1,[(1,2),(2,1),(2,1)],5,6,1,[(1,1),(2,2),(4,2)],2⟩ (L 1596
  ⟨1,[(1,2),(1,2),(1,1)],6,6,1,[(1,1),(1,2),(2,1),(2,1)],3⟩) (E)) (L 1620
  ⟨1,[(1,2),(2,2),(2,1)],6,6,1,[(1,1),(4,2),(2,2)],2⟩)) (N 1838
  ⟨1,[(2,2),(1,2),(1,1)],6,6,1,[(1,2),(2,1),(2,1),(2,1)],3⟩ (N 1832
  ⟨1,[(2,2),(1,1),(3,2)],6,6,1,[(1,2),(5,2),(2,1)],3⟩ (L 1829
  ⟨1,[(2,2),(1,1),(2,1)],5,6,1,[(1,2),(4,1),(2,2)],2⟩) (E)) (L 1882
  ⟨1,[(2,2),(3,2),(1,1)],6,6,1,[(1,2),(2,2),(5,1)],3⟩))) (N 16129
  ⟨1,[(1,1),(1,1),(2,1),(2,1)],5,6,1,[(2,2),(1,1),(5,2)],2⟩ (N 3402
  ⟨2,[(3,2),(1,1),(2,1)],6,6,2,[(1,1),(5,1),(2,2)],2⟩ (N 3070
  ⟨2,[(2,1),(2,2),(1,1)],6,6,2,[(1,1),(1,1),(2,1),(4,1)],3⟩ (L 3061
  ⟨2,[(2,1),(2,1),(2,1)],5,6,2,[(1,1),(1,1),(5,2)],2⟩) (E)) (L 16116
  ⟨1,[(1,1),(1,1),(1,2),(1,1)],6,6,1,[(2,2),(2,2),(3,1)],3⟩)) (N 16228
  ⟨1,[(1,1),(1,2),(1,1),(2,1)],6,6,1,[(3,2),(2,1),(2,2)],2⟩ (L 16138
  ⟨1,[(1,1),(1,1),(2,2),(1,1)],6,6,1,[(2,2),(1,1),(1,1),(4,1)],3⟩) (L 16250
  ⟨1,[(1,1),(1,2),(2,1),(2,1)],6,6,1,[(3,1),(1,2),(4,2)],2⟩)))) (N 17460
  ⟨1,[(1,2),(1,1),(2,1),(2,1)],6,6,1,[(1,1),(1,1),(2,1),(4,2)],2⟩ (N 16371
  ⟨1,[(1,1),(2,1),(2,1),(2,1)],5,4,1,[(2,1),(5,2)],2⟩ (N 16369
  ⟨1,[(1,1),(2,1),(2,1),(1,1)],5,6,1,[(2,1),(4,1),(1,1),(1,2)],2⟩ (N 16358
  ⟨1,[(1,1),(2,1),(1,2),(1,1)],6,6,1,[(2,1),(2,2),(1,1),(3,1)],3⟩ (L 16349
  ⟨1,[(1,1),(2,1),(1,1),(2,1)],5,6,1,[(2,1),(2,1),(1,1),(3,2)],2⟩) (E)) (L 16370
  ⟨1,[(1,1),(2,1),(2,1),(1,2)],6,6,1,[(2,1),(4,2),(2,1),(1,1)],3⟩)) (N 16380
  ⟨1,[(1,1),(2,1),(2,2),(1,1)],6,4,1,[(2,1),(3,1),(4,1)],3⟩ (L 16372
  ⟨1,[(1,1),(2,1),(2,1),(2,2)],6,6,1,[(2,1),(5,1),(1,2),(2,1)],3⟩) (L 16470
  ⟨1,[(1,1),(2,2),(1,1),(2,1)],6,6,1,[(2,1),(1,1),(3,1),(2,2)],2⟩))) (N 179842
  ⟨1,[(1,1),(2,1),(1,1),(2,1),(2,1)],6,6,1,[(2,1),(2,1),(1,1),(5,2)],2⟩ (N 33674
  ⟨2,[(2,1),(2,1),(2,1),(2,1)],6,6,2,[(1,1),(1,1),(5,2)],2⟩ (N 20122
  ⟨1,[(2,2),(1,1),(2,1),(2,1)],6,6,1,[(1,2),(4,1),(4,2)],2⟩ (L 17702
  ⟨1,[(1,2),(2,1),(2,1),(2,1)],6,6,1,[(1,1),(2,2),(5,2)],2⟩) (E)) (L 177422
  ⟨1,[(1,1),(1,1),(2,1),(2,1),(2,1)],6,6,1,[(2,2),(1,1),(5,2)],2⟩)) (N 180082
  ⟨1,[(1,1),(2,1),(2,1),(2,1),(1,1)],6,6,1,[(2,1),(5,1),(1,1),(1,2)],2⟩ (L 180062
  ⟨1,[(1,1),(2,1),(2,1),(1,1),(2,1)],6,6,1,[(2,1),(4,1),(1,1),(3,2)],2⟩) (L 180084
  ⟨1,[(1,1),(2,1),(2,1),(2,1),(2,1)],6,4,1,[(2,1),(5,2)],2⟩)))))

private def b3Ups56Of : ℕ → B3UpBst
  | 1 => b3Ups56Bst1
  | 2 => b3Ups56Bst2
  | 3 => b3Ups56Bst3
  | 4 => b3Ups56Bst4
  | 5 => b3Ups56Bst5
  | _ => b3Ups56Bst6

private def checkB3Model56 : Bool :=
  checkRange 1 6 (fun v =>
    let u := b3Ups56Of v
    let db := if v % 2 = 1 then 2 else 1
    b3AllFrom (b3CheckUpIn u v 5) 1 3 [] 1 1 0 1 &&
    b3AllFrom (b3CheckUpIn u v 5) 2 2 [] 2 2 0 1 &&
    b3AllFrom (checkB3Bot b3Tree56 5 u false v) db (5 - db) [] db db 0 1) &&
  b3Tree56.maxLe 9

private theorem checkB3Model56_ok : checkB3Model56 = true := by decide

-- Model B (`s₃ ≤ 7, v ≤ 4`, `max 15` steps): split by `v` and top-level gap branch for ultra-fast kernel `decide`!
private theorem b3Ups74_v1_ok :
    b3AllFrom (b3CheckUpIn b3Ups74Bst1 1 7) 1 5 [] 1 1 0 1 = true ∧
    b3AllFrom (b3CheckUpIn b3Ups74Bst1 1 7) 2 4 [] 2 2 0 1 = true := by decide

private theorem b3Ups74_v2_ok :
    b3AllFrom (b3CheckUpIn b3Ups74Bst2 2 7) 1 5 [] 1 1 0 1 = true ∧
    b3AllFrom (b3CheckUpIn b3Ups74Bst2 2 7) 2 4 [] 2 2 0 1 = true := by decide

private theorem b3Ups74_v3_ok :
    b3AllFrom (b3CheckUpIn b3Ups74Bst3 3 7) 1 5 [] 1 1 0 1 = true ∧
    b3AllFrom (b3CheckUpIn b3Ups74Bst3 3 7) 2 4 [] 2 2 0 1 = true := by decide

private theorem b3Ups74_v4_ok :
    b3AllFrom (b3CheckUpIn b3Ups74Bst4 4 7) 1 5 [] 1 1 0 1 = true ∧
    b3AllFrom (b3CheckUpIn b3Ups74Bst4 4 7) 2 4 [] 2 2 0 1 = true := by decide

private theorem b3AllFrom_split (f : B3RawChunk → Bool) (d₀ rem : ℕ)
    (h0 : f ⟨d₀, [], d₀, d₀, 0⟩ = true)
    (h1 : b3AllFrom f d₀ (rem + 1) [(1, 1)] (d₀ + 1) (d₀ + 3) 1 3 = true ∧
          b3AllFrom f d₀ rem [(1, 2)] (d₀ + 2) (d₀ + 6) 1 3 = true)
    (h2 : b3AllFrom f d₀ (rem + 1) [(2, 1)] (d₀ + 1) (d₀ + 9) 2 9 = true ∧
          b3AllFrom f d₀ rem [(2, 2)] (d₀ + 2) (d₀ + 18) 2 9 = true)
    (h3 : b3AllFrom f d₀ (rem + 1) [(3, 1)] (d₀ + 1) (d₀ + 27) 3 27 = true ∧
          b3AllFrom f d₀ rem [(3, 2)] (d₀ + 2) (d₀ + 54) 3 27 = true)
    (h4 : b3AllFrom f d₀ (rem + 1) [(4, 1)] (d₀ + 1) (d₀ + 81) 4 81 = true ∧
          b3AllFrom f d₀ rem [(4, 2)] (d₀ + 2) (d₀ + 162) 4 81 = true) :
    b3AllFrom f d₀ (rem + 2) [] d₀ d₀ 0 1 = true := by
  simp only [b3AllFrom, List.nil_append, one_mul, Nat.zero_add, Bool.and_eq_true]
  exact ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩

private theorem checkB3_74_v1_0 : checkB3Bot b3Tree74 7 b3Ups74Bst1 true 1 ⟨2, [], 2, 2, 0⟩ = true := by decide
private theorem checkB3_74_v1_1 :
    b3AllFrom (checkB3Bot b3Tree74 7 b3Ups74Bst1 true 1) 2 4 [(1, 1)] 3 5 1 3 = true ∧
    b3AllFrom (checkB3Bot b3Tree74 7 b3Ups74Bst1 true 1) 2 3 [(1, 2)] 4 8 1 3 = true := by decide
private theorem checkB3_74_v1_2 :
    b3AllFrom (checkB3Bot b3Tree74 7 b3Ups74Bst1 true 1) 2 4 [(2, 1)] 3 11 2 9 = true ∧
    b3AllFrom (checkB3Bot b3Tree74 7 b3Ups74Bst1 true 1) 2 3 [(2, 2)] 4 20 2 9 = true := by decide
private theorem checkB3_74_v1_3 :
    b3AllFrom (checkB3Bot b3Tree74 7 b3Ups74Bst1 true 1) 2 4 [(3, 1)] 3 29 3 27 = true ∧
    b3AllFrom (checkB3Bot b3Tree74 7 b3Ups74Bst1 true 1) 2 3 [(3, 2)] 4 56 3 27 = true := by decide
private theorem checkB3_74_v1_4 :
    b3AllFrom (checkB3Bot b3Tree74 7 b3Ups74Bst1 true 1) 2 4 [(4, 1)] 3 83 4 81 = true ∧
    b3AllFrom (checkB3Bot b3Tree74 7 b3Ups74Bst1 true 1) 2 3 [(4, 2)] 4 164 4 81 = true := by decide

private theorem checkB3_74_v1_ok :
    b3AllFrom (checkB3Bot b3Tree74 7 b3Ups74Bst1 true 1) 2 5 [] 2 2 0 1 = true :=
  b3AllFrom_split _ 2 3 checkB3_74_v1_0 checkB3_74_v1_1 checkB3_74_v1_2 checkB3_74_v1_3 checkB3_74_v1_4

private theorem checkB3_74_v2_0 : checkB3Bot b3Tree74 7 b3Ups74Bst2 true 2 ⟨1, [], 1, 1, 0⟩ = true := by decide
private theorem checkB3_74_v2_1 :
    b3AllFrom (checkB3Bot b3Tree74 7 b3Ups74Bst2 true 2) 1 5 [(1, 1)] 2 4 1 3 = true ∧
    b3AllFrom (checkB3Bot b3Tree74 7 b3Ups74Bst2 true 2) 1 4 [(1, 2)] 3 7 1 3 = true := by decide
private theorem checkB3_74_v2_2 :
    b3AllFrom (checkB3Bot b3Tree74 7 b3Ups74Bst2 true 2) 1 5 [(2, 1)] 2 10 2 9 = true ∧
    b3AllFrom (checkB3Bot b3Tree74 7 b3Ups74Bst2 true 2) 1 4 [(2, 2)] 3 19 2 9 = true := by decide
private theorem checkB3_74_v2_3 :
    b3AllFrom (checkB3Bot b3Tree74 7 b3Ups74Bst2 true 2) 1 5 [(3, 1)] 2 28 3 27 = true ∧
    b3AllFrom (checkB3Bot b3Tree74 7 b3Ups74Bst2 true 2) 1 4 [(3, 2)] 3 55 3 27 = true := by decide
private theorem checkB3_74_v2_4 :
    b3AllFrom (checkB3Bot b3Tree74 7 b3Ups74Bst2 true 2) 1 5 [(4, 1)] 2 82 4 81 = true ∧
    b3AllFrom (checkB3Bot b3Tree74 7 b3Ups74Bst2 true 2) 1 4 [(4, 2)] 3 163 4 81 = true := by decide

private theorem checkB3_74_v2_ok :
    b3AllFrom (checkB3Bot b3Tree74 7 b3Ups74Bst2 true 2) 1 6 [] 1 1 0 1 = true :=
  b3AllFrom_split _ 1 4 checkB3_74_v2_0 checkB3_74_v2_1 checkB3_74_v2_2 checkB3_74_v2_3 checkB3_74_v2_4

private theorem checkB3_74_v3_ok :
    b3AllFrom (checkB3Bot b3Tree74 7 b3Ups74Bst3 true 3) 2 5 [] 2 2 0 1 = true := by decide

private theorem checkB3_74_v4_0 : checkB3Bot b3Tree74 7 b3Ups74Bst4 true 4 ⟨1, [], 1, 1, 0⟩ = true := by decide
private theorem checkB3_74_v4_1 :
    b3AllFrom (checkB3Bot b3Tree74 7 b3Ups74Bst4 true 4) 1 5 [(1, 1)] 2 4 1 3 = true ∧
    b3AllFrom (checkB3Bot b3Tree74 7 b3Ups74Bst4 true 4) 1 4 [(1, 2)] 3 7 1 3 = true := by decide
private theorem checkB3_74_v4_2 :
    b3AllFrom (checkB3Bot b3Tree74 7 b3Ups74Bst4 true 4) 1 5 [(2, 1)] 2 10 2 9 = true ∧
    b3AllFrom (checkB3Bot b3Tree74 7 b3Ups74Bst4 true 4) 1 4 [(2, 2)] 3 19 2 9 = true := by decide
private theorem checkB3_74_v4_3 :
    b3AllFrom (checkB3Bot b3Tree74 7 b3Ups74Bst4 true 4) 1 5 [(3, 1)] 2 28 3 27 = true ∧
    b3AllFrom (checkB3Bot b3Tree74 7 b3Ups74Bst4 true 4) 1 4 [(3, 2)] 3 55 3 27 = true := by decide
private theorem checkB3_74_v4_4 :
    b3AllFrom (checkB3Bot b3Tree74 7 b3Ups74Bst4 true 4) 1 5 [(4, 1)] 2 82 4 81 = true ∧
    b3AllFrom (checkB3Bot b3Tree74 7 b3Ups74Bst4 true 4) 1 4 [(4, 2)] 3 163 4 81 = true := by decide

private theorem checkB3_74_v4_ok :
    b3AllFrom (checkB3Bot b3Tree74 7 b3Ups74Bst4 true 4) 1 6 [] 1 1 0 1 = true :=
  b3AllFrom_split _ 1 4 checkB3_74_v4_0 checkB3_74_v4_1 checkB3_74_v4_2 checkB3_74_v4_3 checkB3_74_v4_4

private theorem b3Tree74_maxLe_ok : b3Tree74.maxLe 15 = true := by decide

private theorem base3_global_escape_of_cert {tree : RankBst} {S_max V_max M L x : ℕ}
    {checkR4 : Bool}
    (hS3 : 3 ≤ S_max)
    (hS_cap : S_max ≤ 5 ∨ (S_max ≤ 7 ∧ checkR4 = true))
    (hS_odd : S_max % 2 = 1)
    (h2v_cap : 2 ^ V_max < 3 ^ L) (hCL : L + 1 ≤ 5)
    (hcert : ∀ v, 1 ≤ v → v ≤ V_max →
      ∃ ups : B3UpBst,
        b3AllFrom (b3CheckUpIn ups v S_max) 1 (S_max - 2) [] 1 1 0 1 = true ∧
        b3AllFrom (b3CheckUpIn ups v S_max) 2 (S_max - 3) [] 2 2 0 1 = true ∧
        let db := if v % 2 = 1 then 2 else 1
        b3AllFrom (checkB3Bot tree S_max ups checkR4 v) db (S_max - db) [] db db 0 1 = true)
    (hmax : tree.maxLe M = true)
    (hodd : x % 2 = 1) (hx3 : x % 3 ≠ 0)
    (hv : ∀ i < M + 1, syracuseVal (syracuseIter i x) ≤ V_max) :
    ∃ i ≤ M + 1, syracuseIter i x = 1 ∨ S_max + 2 ≤ w12TritSum (syracuseIter i x) := by
  have hind : ∀ n d₀ ps, n ≤ M + 1 →
      (∀ i ≤ n, 1 < syracuseIter i x ∧ w12TritSum (syracuseIter i x) ≤ S_max) →
      B3Realizes 5 d₀ ps (syracuseIter n x) →
      (d₀ = 1 ∨ d₀ = 2) → (∀ p ∈ ps, 1 ≤ p.1 ∧ p.1 ≤ 5 ∧ (p.2 = 1 ∨ p.2 = 2)) →
      n ≤ tree.get (key3 d₀ ps) := by
    intro n; induction n with
    | zero => intro _ _ _ _ _ _ _; exact Nat.zero_le _
    | succ n ih =>
      intro d₀ ps hn hstay hreal hd0 hps
      set xn := syracuseIter n x
      set yn := syracuseIter (n + 1) x
      have hstep : 2 ^ syracuseVal xn * yn = 3 * xn + 1 := by
        simpa [xn, yn, syracuseIter_succ'] using syracuseVal_mul_syracuseStep xn
      have hvn_pos : 1 ≤ syracuseVal xn := syracuseVal_pos (syracuseIter_mod_two hodd n)
      have hvn_le : syracuseVal xn ≤ V_max := hv n (by omega)
      have h2vn : 2 ^ syracuseVal xn < 3 ^ L :=
        lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) hvn_le) h2v_cap
      obtain ⟨ups, hups1, hups2, hck_v⟩ := hcert (syracuseVal xn) hvn_pos hvn_le
      have hxn_m3 : xn % 3 ≠ 0 := by
        cases n with
        | zero => simpa [xn] using hx3
        | succ m => simpa [xn, syracuseIter_succ'] using syracuseStep_mod_three_ne_zero (syracuseIter m x)
      obtain ⟨d₀', ps', hr', hd0', hps', hlt⟩ :=
        checkB3Bot_sound hS3 hS_cap hvn_pos h2vn hCL hups1 hups2 hck_v hd0 hps hreal hstep
          (hstay n (by omega)).1 (hstay (n + 1) (by omega)).1
          (syracuseIter_mod_two hodd (n + 1)) hxn_m3
          (hstay n (by omega)).2 (hstay (n + 1) (by omega)).2
      have hle := ih d₀' ps' (by omega) (fun i hi => hstay i (by omega)) hr' hd0' hps'
      omega
  by_contra hnone
  push Not at hnone
  have hstay : ∀ i ≤ M + 1, 1 < syracuseIter i x ∧ w12TritSum (syracuseIter i x) ≤ S_max := by
    intro i hi
    obtain ⟨hne1, hlt⟩ := hnone i hi
    have hodd_i := syracuseIter_mod_two hodd i
    have hts_odd := w12TritSum_mod_two (syracuseIter i x)
    exact ⟨by omega, by omega⟩
  have htop_m3 : syracuseIter (M + 1) x % 3 ≠ 0 := by
    simpa [syracuseIter_succ'] using syracuseStep_mod_three_ne_zero (syracuseIter M x)
  obtain ⟨hd0, hr0, hps0⟩ :=
    b3GapsOf_sound (C := 5) (by decide) (by have := (hstay (M + 1) le_rfl).1; omega) htop_m3
  have hM1 := hind (M + 1) _ _ le_rfl hstay hr0 hd0 hps0
  have hM := RankBst.get_le_of_maxLe hmax (key3 (b3GapsOf 5 (syracuseIter (M + 1) x)).1
    (b3GapsOf 5 (syracuseIter (M + 1) x)).2)
  omega

/-- **Base-`3` Backward `s₃(x) ≤ 5, v ≤ 6` Global All-Orbit Escape (`≤ 10` Consecutive Odd Steps,
ZERO `2^71`, ZERO Sieves!)**:
NO odd `3`-free `3x + 1` orbit with `syracuseVal ≤ 6` along `10` consecutive steps can remain in
`{x > 1 : w12TritSum x ≤ 5}` (`∃ i ≤ 10, syracuseIter i x = 1 ∨ 7 ≤ w12TritSum (syracuseIter i x)`). -/
theorem base3_trit_sum_le_five_v6_global_backward_escape {x : ℕ}
    (hodd : x % 2 = 1) (hx3 : x % 3 ≠ 0)
    (hv : ∀ i < 10, syracuseVal (syracuseIter i x) ≤ 6) :
    ∃ i ≤ 10, syracuseIter i x = 1 ∨ 7 ≤ w12TritSum (syracuseIter i x) := by
  have hck := checkB3Model56_ok
  unfold checkB3Model56 at hck
  simp only [Bool.and_eq_true] at hck
  refine base3_global_escape_of_cert (L := 4) (M := 9) (checkR4 := false) (by decide) (Or.inl le_rfl) (by decide)
    (by decide) (by decide) ?_ hck.2 hodd hx3 hv
  intro v hv1 hv6
  have h := checkRange_sound hck.1 hv1 hv6
  simp only [Bool.and_eq_true] at h
  exact ⟨b3Ups56Of v, h.1.1, h.1.2, h.2⟩

/-- **Base-`3` Backward `s₃(x) ≤ 7, v ≤ 4` Global All-Orbit Escape (`≤ 16` Consecutive Odd Steps,
ZERO `2^71`, ZERO Sieves!)**:
NO odd `3`-free `3x + 1` orbit with `syracuseVal ≤ 4` along `16` consecutive steps can remain in
`{x > 1 : w12TritSum x ≤ 7}` (`∃ i ≤ 16, syracuseIter i x = 1 ∨ 9 ≤ w12TritSum (syracuseIter i x)`). -/
theorem base3_trit_sum_le_seven_v4_global_backward_escape {x : ℕ}
    (hodd : x % 2 = 1) (hx3 : x % 3 ≠ 0)
    (hv : ∀ i < 16, syracuseVal (syracuseIter i x) ≤ 4) :
    ∃ i ≤ 16, syracuseIter i x = 1 ∨ 9 ≤ w12TritSum (syracuseIter i x) := by
  refine base3_global_escape_of_cert (L := 3) (M := 15) (by decide) (Or.inr ⟨le_rfl, rfl⟩) (by decide)
    (by decide) (by decide) ?_ b3Tree74_maxLe_ok hodd hx3 hv
  intro v hv1 hv4
  have hcases : v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact ⟨b3Ups74Bst1, b3Ups74_v1_ok.1, b3Ups74_v1_ok.2, checkB3_74_v1_ok⟩
  · exact ⟨b3Ups74Bst2, b3Ups74_v2_ok.1, b3Ups74_v2_ok.2, checkB3_74_v2_ok⟩
  · exact ⟨b3Ups74Bst3, b3Ups74_v3_ok.1, b3Ups74_v3_ok.2, checkB3_74_v3_ok⟩
  · exact ⟨b3Ups74Bst4, b3Ups74_v4_ok.1, b3Ups74_v4_ok.2, checkB3_74_v4_ok⟩

private theorem base3_cycle_mod_and_m3 {K n₀ : ℕ}
    (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hK : 0 < K) (hcyc : syracuseIter K n₀ = n₀) :
    (∀ t, syracuseIter (t % K) n₀ = syracuseIter t n₀) ∧
    (∀ j, 1 < syracuseIter j n₀) ∧
    (n₀ % 3 ≠ 0) := by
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
  have hn0_m3 : n₀ % 3 ≠ 0 := by
    have hprev : syracuseStep (syracuseIter (K - 1) n₀) = n₀ := by
      rw [← syracuseIter_succ', Nat.sub_add_cancel hK, hcyc]
    rw [← hprev]; exact syracuseStep_mod_three_ne_zero _
  exact ⟨hmod, hgt_all, hn0_m3⟩

/-- **ALL-`K` `{1..6}`-Cycle Max-Trit-Sum Rigidity (`∀ K ≥ 1`, ZERO `2^{71}`, ZERO Sieves!)**:
EVERY nontrivial `3x + 1` cycle with `∀ j < K, syracuseVal (syracuseIter j n₀) ≤ 6` contains an
element with **`7 ≤ w12TritSum (syracuseIter j n₀)`**! -/
theorem base3_all_K_v6_cycle_max_trit_sum_ge_seven {K n₀ : ℕ}
    (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hK : 0 < K) (hcyc : syracuseIter K n₀ = n₀)
    (hv : ∀ j < K, syracuseVal (syracuseIter j n₀) ≤ 6) :
    ∃ j < K, 7 ≤ w12TritSum (syracuseIter j n₀) := by
  obtain ⟨hmod, hgt_all, hn0_m3⟩ := base3_cycle_mod_and_m3 hodd hgt hK hcyc
  have hv_all : ∀ i < 10, syracuseVal (syracuseIter i n₀) ≤ 6 := by
    intro i _; rw [← hmod i]; exact hv (i % K) (Nat.mod_lt i hK)
  obtain ⟨i, _, hi⟩ := base3_trit_sum_le_five_v6_global_backward_escape hodd hn0_m3 hv_all
  rcases hi with h1 | h7
  · exact False.elim (by have := hgt_all i; omega)
  · exact ⟨i % K, Nat.mod_lt i hK, by rw [hmod]; exact h7⟩

/-- **Amplitude Corollary (`3 * x_max + 1 < 128 * x_min ⇒ ∃ j < K, 7 ≤ w12TritSum x_j`)**:
ANY nontrivial `3x + 1` cycle confined to `[x_min, x_max]` with `3 * x_max + 1 < 128 * x_min`
automatically satisfies `v_j ≤ 6` everywhere, hence attains **`7 ≤ w12TritSum`**! -/
theorem base3_all_K_amplitude_128_cycle_max_trit_sum_ge_seven {K n₀ x_min x_max : ℕ}
    (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hK : 0 < K) (hcyc : syracuseIter K n₀ = n₀)
    (hband : ∀ j < K, x_min ≤ syracuseIter j n₀ ∧ syracuseIter j n₀ ≤ x_max)
    (hamp : 3 * x_max + 1 < 128 * x_min) :
    ∃ j < K, 7 ≤ w12TritSum (syracuseIter j n₀) := by
  obtain ⟨hmod, _, _⟩ := base3_cycle_mod_and_m3 hodd hgt hK hcyc
  apply base3_all_K_v6_cycle_max_trit_sum_ge_seven hodd hgt hK hcyc
  intro j hj
  by_contra hgt6
  have hv7 : 7 ≤ syracuseVal (syracuseIter j n₀) := by omega
  have h2pow : 128 ≤ 2 ^ syracuseVal (syracuseIter j n₀) := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hv7; simpa using this
  have hstep := syracuseVal_mul_syracuseStep (syracuseIter j n₀)
  have hnext_eq : syracuseStep (syracuseIter j n₀) = syracuseIter ((j + 1) % K) n₀ := by
    rw [hmod (j + 1), syracuseIter_succ']
  have hlo : x_min ≤ syracuseStep (syracuseIter j n₀) := by
    rw [hnext_eq]; exact (hband ((j + 1) % K) (Nat.mod_lt _ hK)).1
  have hhi : syracuseIter j n₀ ≤ x_max := (hband j hj).2
  have hmul : 128 * x_min ≤ 2 ^ syracuseVal (syracuseIter j n₀) * syracuseStep (syracuseIter j n₀) :=
    Nat.mul_le_mul h2pow hlo
  omega

/-- **ALL-`K` `{1..4}`-Cycle Max-Trit-Sum Rigidity (`∀ K ≥ 1`, ZERO `2^{71}`, ZERO Sieves!)**:
EVERY nontrivial `3x + 1` cycle with `∀ j < K, syracuseVal (syracuseIter j n₀) ≤ 4` contains an
element with **`9 ≤ w12TritSum (syracuseIter j n₀)`**! -/
theorem base3_all_K_v4_cycle_max_trit_sum_ge_nine {K n₀ : ℕ}
    (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hK : 0 < K) (hcyc : syracuseIter K n₀ = n₀)
    (hv : ∀ j < K, syracuseVal (syracuseIter j n₀) ≤ 4) :
    ∃ j < K, 9 ≤ w12TritSum (syracuseIter j n₀) := by
  obtain ⟨hmod, hgt_all, hn0_m3⟩ := base3_cycle_mod_and_m3 hodd hgt hK hcyc
  have hv_all : ∀ i < 16, syracuseVal (syracuseIter i n₀) ≤ 4 := by
    intro i _; rw [← hmod i]; exact hv (i % K) (Nat.mod_lt i hK)
  obtain ⟨i, _, hi⟩ := base3_trit_sum_le_seven_v4_global_backward_escape hodd hn0_m3 hv_all
  rcases hi with h1 | h9
  · exact False.elim (by have := hgt_all i; omega)
  · exact ⟨i % K, Nat.mod_lt i hK, by rw [hmod]; exact h9⟩

/-- **Amplitude Corollary (`3 * x_max + 1 < 32 * x_min ⇒ ∃ j < K, 9 ≤ w12TritSum x_j`)**:
ANY nontrivial `3x + 1` cycle confined to `[x_min, x_max]` with `3 * x_max + 1 < 32 * x_min`
automatically satisfies `v_j ≤ 4` everywhere, hence attains **`9 ≤ w12TritSum`**! -/
theorem base3_all_K_amplitude_32_cycle_max_trit_sum_ge_nine {K n₀ x_min x_max : ℕ}
    (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hK : 0 < K) (hcyc : syracuseIter K n₀ = n₀)
    (hband : ∀ j < K, x_min ≤ syracuseIter j n₀ ∧ syracuseIter j n₀ ≤ x_max)
    (hamp : 3 * x_max + 1 < 32 * x_min) :
    ∃ j < K, 9 ≤ w12TritSum (syracuseIter j n₀) := by
  obtain ⟨hmod, _, _⟩ := base3_cycle_mod_and_m3 hodd hgt hK hcyc
  apply base3_all_K_v4_cycle_max_trit_sum_ge_nine hodd hgt hK hcyc
  intro j hj
  by_contra hgt4
  have hv5 : 5 ≤ syracuseVal (syracuseIter j n₀) := by omega
  have h2pow : 32 ≤ 2 ^ syracuseVal (syracuseIter j n₀) := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hv5; simpa using this
  have hstep := syracuseVal_mul_syracuseStep (syracuseIter j n₀)
  have hnext_eq : syracuseStep (syracuseIter j n₀) = syracuseIter ((j + 1) % K) n₀ := by
    rw [hmod (j + 1), syracuseIter_succ']
  have hlo : x_min ≤ syracuseStep (syracuseIter j n₀) := by
    rw [hnext_eq]; exact (hband ((j + 1) % K) (Nat.mod_lt _ hK)).1
  have hhi : syracuseIter j n₀ ≤ x_max := (hband j hj).2
  have hmul : 32 * x_min ≤ 2 ^ syracuseVal (syracuseIter j n₀) * syracuseStep (syracuseIter j n₀) :=
    Nat.mul_le_mul h2pow hlo
  omega

end BaseThreeBackwardDAG

/-! ## §3. Mandatory Double Brutal Falsification (`3x - 1` + `ℤ_{(2)}`) & Master Capstone -/

section DoubleFalsificationAndCapstone

/-- `3x - 1` Syracuse odd step `stripTwos (3 * n - 1)`. -/
def syracuseMinusStep (n : ℕ) : ℕ := stripTwos (3 * n - 1)

/-- `3x - 1` Syracuse `2`-adic valuation `twoVal (3 * n - 1)`. -/
def syracuseMinusVal (n : ℕ) : ℕ := twoVal (3 * n - 1)

/-- **Mandatory Falsification 1 (`3x - 1` Sign-Specificity)**:
BOTH integral `3x - 1` cycles `{5, 7}` (`max v = 2, max s₂ = 3, max s₃ = 3`) AND
`{17, 25, 37, 55, 41, 61, 91}` (`max v = 4, max s₂ = 5, max s₃ = 5`) violate ALL THREE
`3x + 1` Strict-DAG bounds (`max s₂ ≥ 7`, `max s₃ ≥ 7`, `max s₃ ≥ 9`) simultaneously! -/
theorem falsification_three_x_minus_one_dual_dag_breaks :
    (syracuseMinusStep 5 = 7 ∧ syracuseMinusStep 7 = 5 ∧
      syracuseMinusVal 5 ≤ 4 ∧ syracuseMinusVal 7 ≤ 4 ∧
      w12Popcount 5 ≤ 6 ∧ w12Popcount 7 ≤ 6 ∧
      w12TritSum 5 ≤ 5 ∧ w12TritSum 7 ≤ 5) ∧
    (syracuseMinusStep 17 = 25 ∧ syracuseMinusStep 25 = 37 ∧
      syracuseMinusStep 37 = 55 ∧ syracuseMinusStep 55 = 41 ∧
      syracuseMinusStep 41 = 61 ∧ syracuseMinusStep 61 = 91 ∧
      syracuseMinusStep 91 = 17 ∧
      syracuseMinusVal 17 ≤ 4 ∧ syracuseMinusVal 25 ≤ 4 ∧
      syracuseMinusVal 37 ≤ 4 ∧ syracuseMinusVal 55 ≤ 4 ∧
      syracuseMinusVal 41 ≤ 4 ∧ syracuseMinusVal 61 ≤ 4 ∧
      syracuseMinusVal 91 ≤ 4 ∧
      w12Popcount 17 ≤ 6 ∧ w12Popcount 25 ≤ 6 ∧ w12Popcount 37 ≤ 6 ∧
      w12Popcount 55 ≤ 6 ∧ w12Popcount 41 ≤ 6 ∧ w12Popcount 61 ≤ 6 ∧
      w12Popcount 91 ≤ 6 ∧
      w12TritSum 17 ≤ 5 ∧ w12TritSum 25 ≤ 5 ∧ w12TritSum 37 ≤ 5 ∧
      w12TritSum 55 ≤ 5 ∧ w12TritSum 41 ≤ 5 ∧ w12TritSum 61 ≤ 5 ∧
      w12TritSum 91 ≤ 5) := by
  decide

/-- **Mandatory Falsification 2 (`ℤ_{(2)}` Rational `3x + 1` Integrality Separation)**:
Primitive positive `ℤ_{(2)}` `3x + 1` cycles `[1, 1, 2, 2, 2]` (`D = 2^8 - 3^5 = 13`, `v_j ≤ 2`,
band ratio `< 32/3`) AND `[1, 1, 2, 3]` (`D = 2^7 - 3^4 = 47`, `v_j ≤ 3`, band ratio `< 32/3`)
exist as exact `2`-adic rational cycles with low `v_j ≤ 3`, confirming that finiteness of Base-`2`
and Base-`3` expansions (`ℕ`-integrality) is strictly necessary for the Dual Strict-DAG obstructions! -/
theorem falsification_z2_dual_dag_integrality_separation :
    (2 ^ 8 - 3 ^ 5 = 13 ∧ Nat.gcd 283 13 = 1 ∧ ¬ (13 ∣ 283) ∧
      3 * 283 + 13 = 2 ^ 1 * 431 ∧ 3 * 431 + 13 = 2 ^ 1 * 653 ∧
      3 * 653 + 13 = 2 ^ 2 * 493 ∧ 3 * 493 + 13 = 2 ^ 2 * 373 ∧
      3 * 373 + 13 = 2 ^ 2 * 283 ∧ 3 * 653 + 13 < 32 * 283) ∧
    (2 ^ 7 - 3 ^ 4 = 47 ∧ Nat.gcd 73 47 = 1 ∧ ¬ (47 ∣ 73) ∧
      3 * 73 + 47 = 2 ^ 1 * 133 ∧ 3 * 133 + 47 = 2 ^ 1 * 223 ∧
      3 * 223 + 47 = 2 ^ 2 * 179 ∧ 3 * 179 + 47 = 2 ^ 3 * 73 ∧
      3 * 223 + 47 < 32 * 73) := by
  decide

/-- **Phase 25 Pillar 2 Wave 12 Master Capstone**:
Unconditional ALL-`K` (`∀ K ≥ 1`, ZERO `2^{71}`, ZERO Baker, ZERO Sieves, ZERO PNT) Dual
Base-`2` Forward (`s₂ ≤ 6` escape in `≤ 30` steps ⇒ `max s₂ ≥ 7`) & Base-`3` Backward
(`s₃ ≤ 5, v ≤ 6` escape in `≤ 10` steps ⇒ `max s₃ ≥ 7`; `s₃ ≤ 7, v ≤ 4` escape in `≤ 16` steps
⇒ `max s₃ ≥ 9`) global escape & cycle-rigidity laws with full `3x - 1` + `ℤ_{(2)}` falsification. -/
theorem dual_base2_forward_and_base3_backward_strict_dag_escape_master :
    (∀ x, x % 2 = 1 → 1 < x →
      ∃ i ≤ 30, syracuseIter i x = 1 ∨ 7 ≤ w12Popcount (syracuseIter i x)) ∧
    (∀ K n₀, n₀ % 2 = 1 → 1 < n₀ → 0 < K → syracuseIter K n₀ = n₀ →
      ∃ j < K, 7 ≤ w12Popcount (syracuseIter j n₀)) ∧
    (∀ x, x % 2 = 1 → 1 < x → x % 3 ≠ 0 →
      (∀ i < 10, syracuseVal (syracuseIter i x) ≤ 6) →
      ∃ i ≤ 10, syracuseIter i x = 1 ∨ 7 ≤ w12TritSum (syracuseIter i x)) ∧
    (∀ K n₀, n₀ % 2 = 1 → 1 < n₀ → 0 < K → syracuseIter K n₀ = n₀ →
      (∀ j < K, syracuseVal (syracuseIter j n₀) ≤ 6) →
      ∃ j < K, 7 ≤ w12TritSum (syracuseIter j n₀)) ∧
    (∀ x, x % 2 = 1 → 1 < x → x % 3 ≠ 0 →
      (∀ i < 16, syracuseVal (syracuseIter i x) ≤ 4) →
      ∃ i ≤ 16, syracuseIter i x = 1 ∨ 9 ≤ w12TritSum (syracuseIter i x)) ∧
    (∀ K n₀, n₀ % 2 = 1 → 1 < n₀ → 0 < K → syracuseIter K n₀ = n₀ →
      (∀ j < K, syracuseVal (syracuseIter j n₀) ≤ 4) →
      ∃ j < K, 9 ≤ w12TritSum (syracuseIter j n₀)) :=
  ⟨fun _ hodd hgt => base2_popcount_le_six_global_all_orbit_escape hodd hgt,
   fun _ _ hodd hgt hK hcyc => base2_all_K_cycle_max_popcount_ge_seven hodd hgt hK hcyc,
   fun _ hodd _ hx3 hv => base3_trit_sum_le_five_v6_global_backward_escape hodd hx3 hv,
   fun _ _ hodd hgt hK hcyc hv => base3_all_K_v6_cycle_max_trit_sum_ge_seven hodd hgt hK hcyc hv,
   fun _ hodd _ hx3 hv => base3_trit_sum_le_seven_v4_global_backward_escape hodd hx3 hv,
   fun _ _ hodd hgt hK hcyc hv => base3_all_K_v4_cycle_max_trit_sum_ge_nine hodd hgt hK hcyc hv⟩

end DoubleFalsificationAndCapstone

end DualBaseTwoAndBaseThreeStrictDAG

end
