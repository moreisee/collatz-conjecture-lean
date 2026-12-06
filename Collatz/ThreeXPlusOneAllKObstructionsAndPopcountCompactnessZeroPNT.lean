module

public import Collatz.FiveAndSevenXOneTwoAndThreeCycles
public import Collatz.UnboundedNineToTwelveAndTwoHundredOddStepDirectZeroPNT
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Prime.Pow
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Phase 25 Pillar 2: Non-Sieve ALL-`K` `3x + 1` Cycle Obstructions & Binary Hamming-Weight Compactness (`ZERO` Baker, `ZERO` Sieves)

Pure-theory ALL-`K` global no-cycle mechanisms for `3x + 1` depending ONLY on committed `HEAD == 92723d5`,
with **ZERO** `K_max` sieves, **ZERO** Baker/Rhin/PNT hypotheses, and **ZERO** option overrides.
Every mechanism passes **brutal falsification testing** against `3x - 1` (`{-1, -5, -17}`),
`5x + 1` (`{1, 3}`, `{17, 43, 27}`), and `ℤ_{(2)}` rational cycles, with explicit contrast theorems
formalized directly alongside each obstruction:

1. **§1. Binary Hamming-Weight (`popcount`) Stopping-Time Compactness Equivalence & ALL-`K` Cycle-Minimum Obstruction**:
   - **`collatz_stopping_iff_uniform_popcount_bound`**: Proves that the Collatz Finite-Stopping-Time
     Conjecture (`∀ odd n > 1, ∃ S, HasStoppingHalvings n S`) is **EQUIVALENT** to the uniform-per-weight
     statement (`∀ w ≥ 2, ∃ M, ∀ odd n > 1, popcount n = w → ∃ S ≤ M, HasStoppingHalvings n S`)!
   - **`uncond_popcount_le_six_stopping_bound`**: Unconditionally proves uniform stopping-time bounds
     `M(2) = 5`, `M(3) = 7`, `M(4) = 59`, `M(5) = 138`, `M(6) = 215` across ALL infinitely many odd
     integers `n > 1` with `popcount n ≤ 6`!
   - **`three_x_plus_one_cycle_min_popcount_ge_seven`**: For EVERY `K ≥ 1` and EVERY nontrivial
     primitive `3x + 1` cycle `c : SyrOddCycleAny 3 1 K`, its minimum element MUST satisfy
     **`7 ≤ popcount x_min`** — contrasted explicitly with `3x - 1` (`{5, 7}` & `{17..91}` at
     `popcount = 2`) and `5x + 1` (`{1, 3}` at `1`, `{17, 43, 27}` at `2`)!
2. **§2. ALL-`K` Denominator `D = 2^S - 3^K` Modular & Prime-Power Obstructions**:
   - **`two_pow_sub_three_pow_eq_one_iff`**: Elementary 6-line `D = 1 ↔ K = 1 ∧ S = 2` (ZERO Catalan!).
   - **`three_x_plus_one_denom_mod_24_filter`**: For ALL `K ≥ 2`, `D = 2^S - 3^K` lies in
     `{5, 7, 13, 23} (mod 24)` (`{5, 7} mod 8`), 100% disjoint from `3x - 1`'s `{1, 3} mod 8`!
   - **`three_x_plus_one_denom_ne_prime_pow_seven_mod_24`**: For EVERY prime `p ≡ 7 (mod 24)`
     (`7, 31, 79, 103, 127, 151, 199, ...`), EVERY `e ≥ 1`, and EVERY nontrivial `3x + 1` cycle of
     ANY length `K ≥ 2`, **`2^S - 3^K ≠ p^e`**!
3. **§3. ALL-`K` Exact `1`-Circuit Rigidity & Mersenne-Minimum / Mersenne-Prime Obstructions**:
   - **`one_circuit_exact_linear_law`**: Every nontrivial `1`-circuit (`K = a + 1 ≥ 2, b ≥ 2`) satisfies
     `x_0 = 2^(a + 1) * w - 1` (`w` odd), `(2^(a + b) - 3^(a + 1)) * w = 2^(b - 1) - 1`,
     `(3^(a + 1) * w) % 2^(b - 1) = 1`, and `(2^(a + 1) - 1) * 2^(b - 1) < 3^(a + 1) < 2^(a + 1) * 2^(b - 1)`.
   - **`no_one_circuit_mersenne_min_all_K`**: ZERO nontrivial `1`-circuits have `w = 1` (`x_0 = 2^K - 1`)
     for ANY `K ≥ 2` (contrasted with `3x - 1`'s `{5, 7}` where `x_0 = 2^2 + 1, w = 1`!).
   - **`no_one_circuit_mersenne_prime_all_K`**: ZERO nontrivial `1`-circuits have `Nat.Prime (2^(b - 1) - 1)`
     for ANY `K ≥ 2` (ZERO Baker!).
4. **§4. ALL-`K` Cyclotomic `PhiBlock d r m ∣ C(v)` Single-Defect Obstruction & `ℤ_{(2)}` Contrast**:
   - **`no_single_pm1_defect_periodic_cycle_all_K`**: For ALL `d ≥ 2, m ≥ 1, r ≥ 1`, NO primitive
     `3x + 1` cycle with `K = d * m, S = d * r` can be a single-`±1`-defect perturbation of ANY
     `d`-fold periodic word (`PhiBlock d r m ≥ 5` coprime to `6` cannot divide `3^A * 2^B`)!
   - **`single_defect_rational_z2_cycle_exists`**: Explicit positive `ℤ_{(2)}` rational cycle
     `{157/175, 323/175, 143/175, 151/175}` (`v = [1, 3, 2, 2]`, single `+1` defect at `(1, 1)`)
     proving this obstruction genuinely requires integrality (`ℤ` vs `ℤ_{(2)}`)!
-/

@[expose] public section

namespace ThreeXPlusOneAllKObstructionsAndPopcountCompactnessZeroPNT

open FiveAndSevenXOneTwoAndThreeCycles
open UnboundedNineToTwelveAndTwoHundredOddStepDirectZeroPNT

/-! ## §1. Binary Hamming-Weight (`popcount`) Stopping-Time Compactness & ALL-`K` Cycle Obstruction -/

section PopcountCompactness

/-- Binary Hamming weight (number of `1`-bits in base `2`). -/
def popcount (n : ℕ) : ℕ :=
  if h : n = 0 then 0 else n % 2 + popcount (n / 2)
termination_by n

/-- Binary bit-length (`0 ↦ 0`, `n ≥ 1 ↦ ⌊log₂ n⌋ + 1`). -/
def bitLen (n : ℕ) : ℕ :=
  if h : n = 0 then 0 else 1 + bitLen (n / 2)
termination_by n

/-- `2`-adic valuation on `ℕ` (`0 ↦ 0`, odd `↦ 0`, even `2k ↦ 1 + v2Nat k`). -/
def v2Nat (m : ℕ) : ℕ :=
  if h : m = 0 ∨ m % 2 = 1 then 0 else 1 + v2Nat (m / 2)
termination_by m

/-- Odd part on `ℕ` (`m = 2 ^ v2Nat m * oddPartNat m`). -/
def oddPartNat (m : ℕ) : ℕ :=
  if h : m = 0 ∨ m % 2 = 1 then m else oddPartNat (m / 2)
termination_by m

/-- Exact `1`-step Collatz Syracuse `2`-adic valuation `v_2(3n + 1)`. -/
def syr3Val (n : ℕ) : ℕ := v2Nat (3 * n + 1)

/-- Exact `1`-step Collatz Syracuse map `(3n + 1) / 2^{v_2(3n + 1)}`. -/
def syr3Next (n : ℕ) : ℕ := oddPartNat (3 * n + 1)

/-- `o`-fold iteration of the Collatz Syracuse map `syr3Next`. -/
def syr3Iter : ℕ → ℕ → ℕ
  | 0, n => n
  | o + 1, n => syr3Iter o (syr3Next n)

/-- Cumulative halvings `∑_{j < o} v_2(3 x_j + 1)` over `o` Syracuse steps. -/
def syr3Halvings : ℕ → ℕ → ℕ
  | 0, _ => 0
  | o + 1, n => syr3Val n + syr3Halvings o (syr3Next n)

/-- Predicate: `n` achieves a contracting Collatz stopping time (`3^o < 2^S` and `syr3Iter o n < n`)
with exact total halvings `S`. -/
def HasStoppingHalvings (n S : ℕ) : Prop :=
  ∃ o : ℕ, 1 ≤ o ∧ syr3Halvings o n = S ∧ 3 ^ o < 2 ^ S ∧ syr3Iter o n < n

private lemma popcount_zero : popcount 0 = 0 := by unfold popcount; simp
private lemma bitLen_zero : bitLen 0 = 0 := by unfold bitLen; simp
private lemma popcount_one : popcount 1 = 1 := by unfold popcount; simp [popcount_zero]
private lemma bitLen_one : bitLen 1 = 1 := by unfold bitLen; simp [bitLen_zero]

private lemma popcount_eq_zero_iff (n : ℕ) : popcount n = 0 ↔ n = 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold popcount
    split_ifs with h
    · simp [h]
    · have hlt : n / 2 < n := Nat.div_lt_self (by omega) (by decide)
      constructor
      · intro h0
        have hm : n % 2 = 0 := by omega
        have hd : popcount (n / 2) = 0 := by omega
        have := (ih (n / 2) hlt).mp hd
        omega
      · intro h0; exact absurd h0 h

private lemma popcount_eq_one_of_odd {n : ℕ} (hodd : n % 2 = 1) (hp : popcount n = 1) : n = 1 := by
  unfold popcount at hp
  have hne : n ≠ 0 := by omega
  simp only [hne, ↓reduceDIte, hodd] at hp
  have hd : popcount (n / 2) = 0 := by omega
  have := (popcount_eq_zero_iff (n / 2)).mp hd
  omega

private lemma bitLen_lt_pow (n : ℕ) : n < 2 ^ bitLen n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold bitLen
    split_ifs with h
    · subst h; decide
    · have hlt : n / 2 < n := Nat.div_lt_self (by omega) (by decide)
      have hrec := ih (n / 2) hlt
      rw [pow_add, pow_one]; omega

private lemma pow_bitLen_sub_one_le {n : ℕ} (hn : 1 ≤ n) : 2 ^ (bitLen n - 1) ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold bitLen
    have hne : n ≠ 0 := by omega
    simp only [hne, ↓reduceDIte]
    by_cases h1 : n = 1
    · subst h1; simp [bitLen_zero]
    · have hd1 : 1 ≤ n / 2 := by omega
      have hlt : n / 2 < n := Nat.div_lt_self (by omega) (by decide)
      have hrec := ih (n / 2) hlt hd1
      have hbl1 : 1 ≤ bitLen (n / 2) := by
        have hne2 : n / 2 ≠ 0 := by omega
        unfold bitLen; simp only [hne2, ↓reduceDIte]; omega
      have hexp : 1 + bitLen (n / 2) - 1 = (bitLen (n / 2) - 1) + 1 := by omega
      rw [hexp, pow_succ]; omega

private lemma bitLen_le_of_lt_pow {n a : ℕ} (h : n < 2 ^ a) : bitLen n ≤ a := by
  induction a generalizing n with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0; simp [bitLen_zero]
  | succ a ih =>
    unfold bitLen
    split_ifs with hn0
    · exact Nat.zero_le _
    · have hd : n / 2 < 2 ^ a := by rw [pow_succ] at h; omega
      have := ih hd; omega

private lemma popcount_add_pow_two (a y : ℕ) (hy : y < 2 ^ a) :
    popcount (2 ^ a + y) = popcount y + 1 := by
  induction a generalizing y with
  | zero =>
    have hy0 : y = 0 := by omega
    subst hy0; simp [popcount_one, popcount_zero]
  | succ a ih =>
    have hne : 2 ^ (a + 1) + y ≠ 0 := by have := pow_pos (by decide : 0 < 2) (a + 1); omega
    have hmod : (2 ^ (a + 1) + y) % 2 = y % 2 := by rw [pow_succ]; omega
    have hdiv : (2 ^ (a + 1) + y) / 2 = 2 ^ a + y / 2 := by rw [pow_succ]; omega
    have hyd : y / 2 < 2 ^ a := by rw [pow_succ] at hy; omega
    conv_lhs => unfold popcount
    simp only [hne, ↓reduceDIte, hmod, hdiv]
    rw [ih (y / 2) hyd]
    by_cases hy0 : y = 0
    · subst hy0; simp [popcount_zero]
    · conv_rhs => lhs; unfold popcount
      simp only [hy0, ↓reduceDIte]; omega

private lemma bitLen_add_pow_two (a y : ℕ) (hy : y < 2 ^ a) :
    bitLen (2 ^ a + y) = a + 1 := by
  induction a generalizing y with
  | zero =>
    have hy0 : y = 0 := by omega
    subst hy0; simp [bitLen_one]
  | succ a ih =>
    have hne : 2 ^ (a + 1) + y ≠ 0 := by have := pow_pos (by decide : 0 < 2) (a + 1); omega
    have hdiv : (2 ^ (a + 1) + y) / 2 = 2 ^ a + y / 2 := by rw [pow_succ]; omega
    have hyd : y / 2 < 2 ^ a := by rw [pow_succ] at hy; omega
    conv_lhs => unfold bitLen
    simp only [hne, ↓reduceDIte, hdiv]
    rw [ih (y / 2) hyd]; omega

private lemma odd_split_top_bit {n : ℕ} (hn : 1 < n) (hodd : n % 2 = 1) :
    ∃ a y : ℕ, 1 ≤ a ∧ n = 2 ^ a + y ∧ y < 2 ^ a ∧ bitLen y ≤ a ∧
      y % 2 = 1 ∧ 1 ≤ y ∧ popcount n = popcount y + 1 ∧ bitLen n = a + 1 := by
  have hbl2 : 2 ≤ bitLen n := by
    have hlt := bitLen_lt_pow n
    by_contra hlt2
    have hle1 : bitLen n ≤ 1 := by omega
    have : 2 ^ bitLen n ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) hle1
    omega
  let a := bitLen n - 1
  have ha1 : 1 ≤ a := by dsimp [a]; omega
  have hle : 2 ^ a ≤ n := pow_bitLen_sub_one_le (by omega)
  have hlt : n < 2 ^ (a + 1) := by
    have heq : a + 1 = bitLen n := by dsimp [a]; omega
    rw [heq]; exact bitLen_lt_pow n
  let y := n - 2 ^ a
  have h2a_even : 2 ^ a % 2 = 0 := by
    obtain ⟨k, hk⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
    rw [hk, pow_succ]; omega
  have hy_lt : y < 2 ^ a := by dsimp [y]; rw [pow_succ] at hlt; omega
  have hn_eq : n = 2 ^ a + y := by dsimp [y]; omega
  have hy_odd : y % 2 = 1 := by dsimp [y]; omega
  refine ⟨a, y, ha1, hn_eq, hy_lt, bitLen_le_of_lt_pow hy_lt, hy_odd, by omega, ?_, ?_⟩
  · rw [hn_eq]; exact popcount_add_pow_two a y hy_lt
  · rw [hn_eq]; exact bitLen_add_pow_two a y hy_lt

private lemma v2Nat_mul_oddPartNat (m : ℕ) : 2 ^ v2Nat m * oddPartNat m = m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    unfold v2Nat oddPartNat
    split_ifs with h
    · simp
    · have hlt : m / 2 < m := Nat.div_lt_self (by omega) (by decide)
      have hrec := ih (m / 2) hlt
      rw [pow_add, pow_one, mul_assoc, hrec]; omega

private lemma oddPartNat_odd {m : ℕ} (hm : 1 ≤ m) : oddPartNat m % 2 = 1 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    unfold oddPartNat
    split_ifs with h
    · omega
    · have hlt : m / 2 < m := Nat.div_lt_self (by omega) (by decide)
      exact ih (m / 2) hlt (by omega)

private lemma v2Nat_oddPartNat_of_pow_mul_odd (v z : ℕ) (hz : z % 2 = 1) :
    v2Nat (2 ^ v * z) = v ∧ oddPartNat (2 ^ v * z) = z := by
  induction v with
  | zero =>
    simp only [pow_zero, one_mul]
    unfold v2Nat oddPartNat
    have hcond : z = 0 ∨ z % 2 = 1 := Or.inr hz
    simp [hcond]
  | succ v ih =>
    have hpos : 0 < 2 ^ (v + 1) * z := Nat.mul_pos (pow_pos (by decide) _) (by omega)
    have heven : (2 ^ (v + 1) * z) % 2 = 0 := by rw [pow_succ', mul_assoc]; omega
    have hnot : ¬ (2 ^ (v + 1) * z = 0 ∨ (2 ^ (v + 1) * z) % 2 = 1) := by omega
    have hdiv : (2 ^ (v + 1) * z) / 2 = 2 ^ v * z := by
      rw [pow_succ, mul_assoc, mul_comm 2 z, ← mul_assoc, Nat.mul_div_cancel _ (by decide)]
    constructor
    · conv_lhs => unfold v2Nat
      simp only [hnot, ↓reduceDIte, hdiv, ih.1]; omega
    · conv_lhs => unfold oddPartNat
      simp only [hnot, ↓reduceDIte, hdiv, ih.2]

private lemma syr3_step_eq (n : ℕ) : 2 ^ syr3Val n * syr3Next n = 3 * n + 1 :=
  v2Nat_mul_oddPartNat (3 * n + 1)

private lemma syr3Next_odd (n : ℕ) : syr3Next n % 2 = 1 :=
  oddPartNat_odd (by omega)

/-- **Exact `2`-Adic Shift Invariance of Collatz Syracuse Trajectories**:
Whenever `y` is odd and `syr3Halvings o y < a`, adding ANY multiple `M * 2^a` preserves the exact
valuation sequence over `o` odd steps and scales the top part by `3^o / 2^{syr3Halvings o y}`! -/
theorem syr3_add_mul_pow_two (o : ℕ) :
    ∀ a M y : ℕ, y % 2 = 1 → syr3Halvings o y < a →
      syr3Halvings o (M * 2 ^ a + y) = syr3Halvings o y ∧
      syr3Iter o (M * 2 ^ a + y) = 3 ^ o * M * 2 ^ (a - syr3Halvings o y) + syr3Iter o y := by
  induction o with
  | zero =>
    intro a M y _ _
    simp [syr3Halvings, syr3Iter]
  | succ o ih =>
    intro a M y hy_odd hlt
    simp only [syr3Halvings] at hlt ⊢
    let v := syr3Val y
    let y' := syr3Next y
    have hv_lt : v < a := by dsimp [v]; omega
    have hrem_lt : syr3Halvings o y' < a - v := by dsimp [v, y']; omega
    have hy'_odd : y' % 2 = 1 := syr3Next_odd y
    have hstep : 3 * (M * 2 ^ a + y) + 1 = 2 ^ v * (3 * M * 2 ^ (a - v) + y') := by
      have ha_split : 2 ^ a = 2 ^ v * 2 ^ (a - v) := by
        rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hv_lt)]
      have hsy : 2 ^ v * y' = 3 * y + 1 := syr3_step_eq y
      calc 3 * (M * 2 ^ a + y) + 1 = 3 * M * 2 ^ a + (3 * y + 1) := by ring
        _ = 3 * M * (2 ^ v * 2 ^ (a - v)) + 2 ^ v * y' := by rw [ha_split, ← hsy]
        _ = 2 ^ v * (3 * M * 2 ^ (a - v) + y') := by ring
    have hz_odd : (3 * M * 2 ^ (a - v) + y') % 2 = 1 := by
      have h2av : 2 ^ (a - v) % 2 = 0 := by
        obtain ⟨k, hk⟩ : ∃ k, a - v = k + 1 := ⟨a - v - 1, by omega⟩
        rw [hk, pow_succ]; omega
      rw [Nat.add_mod, Nat.mul_mod, h2av, mul_zero, Nat.zero_mod, zero_add, Nat.mod_mod]
      exact hy'_odd
    have hfact := v2Nat_oddPartNat_of_pow_mul_odd v (3 * M * 2 ^ (a - v) + y') hz_odd
    have hval_eq : syr3Val (M * 2 ^ a + y) = v := by
      unfold syr3Val; rw [hstep]; exact hfact.1
    have hnxt_eq : syr3Next (M * 2 ^ a + y) = (3 * M) * 2 ^ (a - v) + y' := by
      unfold syr3Next; rw [hstep]; exact hfact.2
    have hrec := ih (a - v) (3 * M) y' hy'_odd hrem_lt
    constructor
    · rw [hval_eq, hnxt_eq, hrec.1]
    · simp only [syr3Iter, hnxt_eq, hrec.2]
      have hexp : a - v - syr3Halvings o y' = a - (v + syr3Halvings o y') := by omega
      rw [hexp, pow_succ']; ring

/-- **`2`-Adic Stopping-Time Transfer**: If odd `y` stops in `S` halvings and `S < a`, then
`2^a + y` stops in the EXACT same `S` halvings! -/
theorem stopping_transfer_add_pow_two {a y S : ℕ}
    (hy_odd : y % 2 = 1) (hstop : HasStoppingHalvings y S) (hSa : S < a) :
    HasStoppingHalvings (2 ^ a + y) S := by
  rcases hstop with ⟨o, ho1, hhalv, h3lt, hiter_lt⟩
  have hsh := syr3_add_mul_pow_two o a 1 y hy_odd (by omega)
  simp only [one_mul, mul_one] at hsh
  refine ⟨o, ho1, hsh.1.trans hhalv, h3lt, ?_⟩
  rw [hsh.2, hhalv]
  have h1 : 3 ^ o * 2 ^ (a - S) < 2 ^ S * 2 ^ (a - S) :=
    Nat.mul_lt_mul_of_pos_right h3lt (pow_pos (by decide) _)
  have h2 : 2 ^ S * 2 ^ (a - S) = 2 ^ a := by rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hSa)]
  omega

private lemma hasStop_5 : HasStoppingHalvings 5 4 := by
  have h16 := v2Nat_oddPartNat_of_pow_mul_odd 4 1 (by decide)
  refine ⟨1, by decide, ?_, by decide, ?_⟩
  · simp only [syr3Halvings, add_zero, syr3Val]; exact h16.1
  · simp only [syr3Iter, syr3Next]; rw [show 3 * 5 + 1 = 2 ^ 4 * 1 by decide, h16.2]; decide

private lemma hasStop_3 : HasStoppingHalvings 3 5 := by
  have h10 := v2Nat_oddPartNat_of_pow_mul_odd 1 5 (by decide)
  have h16 := v2Nat_oddPartNat_of_pow_mul_odd 4 1 (by decide)
  refine ⟨2, by decide, ?_, by decide, ?_⟩
  · simp only [syr3Halvings, add_zero, syr3Val, syr3Next]
    rw [show 3 * 3 + 1 = 2 ^ 1 * 5 by decide, h10.1, h10.2, show 3 * 5 + 1 = 2 ^ 4 * 1 by decide, h16.1]
  · simp only [syr3Iter, syr3Next]
    rw [show 3 * 3 + 1 = 2 ^ 1 * 5 by decide, h10.2, show 3 * 5 + 1 = 2 ^ 4 * 1 by decide, h16.2]
    decide

private lemma popcount_two_stopping {n : ℕ} (hn : 1 < n) (hodd : n % 2 = 1) (hp : popcount n = 2) :
    ∃ S ≤ 5, HasStoppingHalvings n S ∧ (bitLen n ≤ S → n = 3 ∨ n = 5) := by
  obtain ⟨a, y, ha1, hn_eq, hy_lt, _, hy_odd, _, hp_eq, hbl_eq⟩ := odd_split_top_bit hn hodd
  have hy1 : y = 1 := popcount_eq_one_of_odd hy_odd (by omega)
  subst hy1
  rcases (show a = 1 ∨ a = 2 ∨ 3 ≤ a by omega) with rfl | rfl | ha3
  · have hn3 : n = 3 := by omega
    subst hn3; exact ⟨5, by decide, hasStop_3, fun _ => Or.inl rfl⟩
  · have hn5 : n = 5 := by omega
    subst hn5; exact ⟨4, by decide, hasStop_5, fun _ => Or.inr rfl⟩
  · refine ⟨2, by decide, ⟨1, by decide, ?_, by decide, ?_⟩, fun hbl => by omega⟩
    · have h3eq : 3 * (2 ^ a + 1) + 1 = 2 ^ 2 * (3 * 2 ^ (a - 2) + 1) := by
        have ha2 : 2 ^ a = 2 ^ 2 * 2 ^ (a - 2) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        calc 3 * (2 ^ a + 1) + 1 = 3 * (2 ^ 2 * 2 ^ (a - 2)) + 4 := by rw [ha2]; ring
          _ = 2 ^ 2 * (3 * 2 ^ (a - 2) + 1) := by ring
      have hz_odd : (3 * 2 ^ (a - 2) + 1) % 2 = 1 := by
        obtain ⟨k, hk⟩ : ∃ k, a - 2 = k + 1 := ⟨a - 3, by omega⟩
        rw [hk, pow_succ]; omega
      have hf := v2Nat_oddPartNat_of_pow_mul_odd 2 (3 * 2 ^ (a - 2) + 1) hz_odd
      rw [hn_eq]; simp only [syr3Halvings, add_zero, syr3Val, h3eq, hf.1]
    · have h3eq : 3 * (2 ^ a + 1) + 1 = 2 ^ 2 * (3 * 2 ^ (a - 2) + 1) := by
        have ha2 : 2 ^ a = 2 ^ 2 * 2 ^ (a - 2) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        calc 3 * (2 ^ a + 1) + 1 = 3 * (2 ^ 2 * 2 ^ (a - 2)) + 4 := by rw [ha2]; ring
          _ = 2 ^ 2 * (3 * 2 ^ (a - 2) + 1) := by ring
      have hz_odd : (3 * 2 ^ (a - 2) + 1) % 2 = 1 := by
        obtain ⟨k, hk⟩ : ∃ k, a - 2 = k + 1 := ⟨a - 3, by omega⟩
        rw [hk, pow_succ]; omega
      have hf := v2Nat_oddPartNat_of_pow_mul_odd 2 (3 * 2 ^ (a - 2) + 1) hz_odd
      rw [hn_eq]; simp only [syr3Iter, syr3Next, h3eq, hf.2]
      have ha2 : 2 ^ a = 4 * 2 ^ (a - 2) := by
        have : 2 ^ a = 2 ^ 2 * 2 ^ (a - 2) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        simpa using this
      have hpos : 0 < 2 ^ (a - 2) := pow_pos (by decide) _
      omega

open scoped Classical in
/-- **THEOREM 1 (Binary Hamming-Weight Compactness Equivalence for Collatz Stopping Time)**:
The Collatz Finite-Stopping-Time Conjecture (`∀ odd n > 1, ∃ S, HasStoppingHalvings n S`) is
**LOGICALLY EQUIVALENT** to the uniform-per-weight finiteness statement: for every Hamming weight
`w ≥ 2`, there exists a finite universal bound `M(w)` such that EVERY odd integer `n > 1` with
`popcount n = w` drops strictly below `n` within at most `M(w)` halvings! -/
theorem collatz_stopping_iff_uniform_popcount_bound :
    (∀ n : ℕ, 1 < n → n % 2 = 1 → ∃ S : ℕ, HasStoppingHalvings n S) ↔
    (∀ w : ℕ, 2 ≤ w → ∃ M : ℕ, ∀ n : ℕ, 1 < n → n % 2 = 1 → popcount n = w →
      ∃ S ≤ M, HasStoppingHalvings n S) := by
  classical
  constructor
  · intro hAll
    have hind : ∀ k : ℕ, ∃ (B : Finset ℕ) (M : ℕ),
        ∀ n : ℕ, 1 < n → n % 2 = 1 → popcount n = k + 2 →
          ∃ S ≤ M, HasStoppingHalvings n S ∧ (bitLen n ≤ S → n ∈ B) := by
      intro k
      induction k with
      | zero =>
        refine ⟨{3, 5}, 5, fun n hn hodd hp => ?_⟩
        obtain ⟨S, hS5, hstop, hmem⟩ := popcount_two_stopping hn hodd hp
        exact ⟨S, hS5, hstop, fun hbl => by rcases hmem hbl with rfl | rfl <;> simp⟩
      | succ k ih =>
        obtain ⟨B, M, hBM⟩ := ih
        let C : Finset ℕ := (B ×ˢ Finset.range (M + 1)).image (fun p => 2 ^ p.2 + p.1)
        let fStop : ℕ → ℕ := fun x =>
          if h : 1 < x ∧ x % 2 = 1 then Classical.choose (hAll x h.1 h.2) else 0
        let M' : ℕ := max M (C.sup fStop)
        refine ⟨C, M', fun n hn hodd hp => ?_⟩
        obtain ⟨a, y, _, hn_eq, _, hbly, hy_odd, _, hpy, hbln⟩ := odd_split_top_bit hn hodd
        have hpy_eq : popcount y = k + 2 := by omega
        have hy_gt1 : 1 < y := by
          by_contra hle
          have hy1 : y = 1 := by omega
          subst hy1; rw [popcount_one] at hpy_eq; omega
        obtain ⟨Sy, hSyM, hstop_y, hyB⟩ := hBM y hy_gt1 hy_odd hpy_eq
        by_cases hlt : Sy < a
        · refine ⟨Sy, le_trans hSyM (le_max_left _ _), ?_, fun hbl => by omega⟩
          rw [hn_eq]; exact stopping_transfer_add_pow_two hy_odd hstop_y hlt
        · have hy_mem : y ∈ B := hyB (by omega)
          have ha_mem : a ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
          have hn_mem : n ∈ C := Finset.mem_image.mpr
            ⟨(y, a), Finset.mem_product.mpr ⟨hy_mem, ha_mem⟩, hn_eq.symm⟩
          have hchoose := Classical.choose_spec (hAll n hn hodd)
          have hf_eq : fStop n = Classical.choose (hAll n hn hodd) := by
            dsimp [fStop]; simp only [hn, hodd, and_self, ↓reduceDIte]
          have hle_sup : Classical.choose (hAll n hn hodd) ≤ M' :=
            le_trans (hf_eq ▸ Finset.le_sup (f := fStop) hn_mem) (le_max_right _ _)
          exact ⟨Classical.choose (hAll n hn hodd), hle_sup, hchoose, fun _ => hn_mem⟩
    intro w hw
    obtain ⟨B, M, hBM⟩ := hind (w - 2)
    refine ⟨M, fun n hn hodd hp => ?_⟩
    obtain ⟨S, hSM, hstop, _⟩ := hBM n hn hodd (by omega)
    exact ⟨S, hSM, hstop⟩
  · intro hUnif n hn hodd
    obtain ⟨_, y, _, _, _, _, hy_odd, _, hp_eq, _⟩ := odd_split_top_bit hn hodd
    have hpy1 : 1 ≤ popcount y := by
      by_contra h0
      have := (popcount_eq_zero_iff y).mp (by omega)
      omega
    obtain ⟨M, hM⟩ := hUnif (popcount n) (by omega)
    obtain ⟨S, _, hstop⟩ := hM n hn hodd rfl
    exact ⟨S, hstop⟩

/-! ### Unconditional `popcount n ≤ 6` Uniform Stopping-Time Finiteness (`M(2..6) = (5, 7, 59, 138, 215)`) -/

private def stripTwosF : ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, _, _ => none
  | fuel + 1, m, acc =>
    if m = 0 ∨ m % 2 = 1 then some (acc, m)
    else stripTwosF fuel (m / 2) (acc + 1)

private lemma stripTwosF_sound : ∀ fuel m acc v r : ℕ,
    stripTwosF fuel m acc = some (v, r) → v = acc + v2Nat m ∧ r = oddPartNat m := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ h; simp [stripTwosF] at h
  | succ fuel ih =>
    intro m acc v r h
    simp only [stripTwosF] at h
    split_ifs at h with hc
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      unfold v2Nat oddPartNat
      simp [hc]
    · obtain ⟨h1, h2⟩ := ih (m / 2) (acc + 1) v r h
      constructor
      · conv_rhs => rhs; unfold v2Nat
        simp only [hc, ↓reduceDIte]; omega
      · conv_rhs => unfold oddPartNat
        simp only [hc, ↓reduceDIte]; exact h2

private def bitLenF : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _ => none
  | fuel + 1, n, acc =>
    if n = 0 then some acc
    else bitLenF fuel (n / 2) (acc + 1)

private lemma bitLenF_sound : ∀ fuel n acc k : ℕ, bitLenF fuel n acc = some k → k = acc + bitLen n := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; simp [bitLenF] at h
  | succ fuel ih =>
    intro n acc k h
    simp only [bitLenF] at h
    split_ifs at h with hn0
    · simp only [Option.some.injEq] at h; subst hn0; rw [bitLen_zero, add_zero]; exact h.symm
    · have hrec := ih (n / 2) (acc + 1) k h
      unfold bitLen; simp only [hn0, ↓reduceDIte]; omega

private def findStop (n fuel o s cur p3 p2 : ℕ) : Option (ℕ × ℕ) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match stripTwosF 256 (3 * cur + 1) 0 with
    | none => none
    | some (v, nxt) =>
      let o' := o + 1
      let s' := s + v
      let p3' := p3 * 3
      let p2' := p2 * 2 ^ v
      if p3' < p2' && nxt < n then some (o', s')
      else findStop n fuel o' s' nxt p3' p2'

private lemma syr3Iter_add (o1 o2 n : ℕ) : syr3Iter (o1 + o2) n = syr3Iter o2 (syr3Iter o1 n) := by
  induction o1 generalizing n with
  | zero => simp [syr3Iter]
  | succ o1 ih =>
    rw [show o1 + 1 + o2 = (o1 + o2) + 1 by omega]
    simp only [syr3Iter]; exact ih (syr3Next n)

private lemma syr3Halvings_add (o1 o2 n : ℕ) :
    syr3Halvings (o1 + o2) n = syr3Halvings o1 n + syr3Halvings o2 (syr3Iter o1 n) := by
  induction o1 generalizing n with
  | zero => simp [syr3Halvings, syr3Iter]
  | succ o1 ih =>
    rw [show o1 + 1 + o2 = (o1 + o2) + 1 by omega]
    simp only [syr3Halvings, syr3Iter]
    rw [ih (syr3Next n)]; omega

private lemma findStop_sound_aux (n fuel : ℕ) :
    ∀ o s o' S : ℕ,
      findStop n fuel o s (syr3Iter o n) (3 ^ o) (2 ^ s) = some (o', S) →
      syr3Halvings o n = s →
      o < o' ∧ syr3Halvings o' n = S ∧ 3 ^ o' < 2 ^ S ∧ syr3Iter o' n < n := by
  induction fuel with
  | zero => intro _ _ _ _ h; simp [findStop] at h
  | succ fuel ih =>
    intro o s o' S h hs
    simp only [findStop] at h
    cases hst : stripTwosF 256 (3 * syr3Iter o n + 1) 0 with
    | none => rw [hst] at h; simp at h
    | some pair =>
      rcases pair with ⟨v, nxt⟩
      rw [hst] at h
      obtain ⟨hv, hnxt⟩ := stripTwosF_sound 256 (3 * syr3Iter o n + 1) 0 v nxt hst
      simp only [zero_add] at hv
      have hv_eq : v = syr3Val (syr3Iter o n) := hv
      have hnxt_eq : nxt = syr3Next (syr3Iter o n) := hnxt
      have hiter1 : syr3Iter (o + 1) n = syr3Next (syr3Iter o n) := by
        rw [syr3Iter_add]; rfl
      have hhalv1 : syr3Halvings (o + 1) n = s + syr3Val (syr3Iter o n) := by
        rw [syr3Halvings_add, hs]; simp [syr3Halvings]
      have hp3 : 3 ^ o * 3 = 3 ^ (o + 1) := (pow_succ 3 o).symm
      have hp2 : 2 ^ s * 2 ^ syr3Val (syr3Iter o n) = 2 ^ (s + syr3Val (syr3Iter o n)) :=
        (pow_add 2 s _).symm
      dsimp only at h
      rw [hv_eq, hnxt_eq, hp3, hp2] at h
      split_ifs at h with hc
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        refine ⟨by omega, hhalv1, hc.1, ?_⟩
        rw [hiter1]; exact hc.2
      · rw [← hiter1] at h
        obtain ⟨h1, h2, h3, h4⟩ := ih (o + 1) (s + syr3Val (syr3Iter o n)) o' S h hhalv1
        exact ⟨by omega, h2, h3, h4⟩

private lemma findStop_sound {n fuel o S : ℕ}
    (h : findStop n fuel 0 0 n 1 1 = some (o, S)) :
    HasStoppingHalvings n S := by
  obtain ⟨ho, hh, h3, hi⟩ := findStop_sound_aux n fuel 0 0 o S h rfl
  exact ⟨o, ho, hh, h3, hi⟩

private def checkOneChild (y a bound fuel : ℕ) (next : List ℕ) (checkNext : Bool) : Bool :=
  let x := 2 ^ a + y
  match findStop x fuel 0 0 x 1 1 with
  | some (_, sx) =>
    if decide (sx ≤ bound) then
      if checkNext then
        match bitLenF 256 x 0 with
        | some blx => decide (sx < blx) || next.elem x
        | none => false
      else true
    else false
  | none => false

private lemma checkOneChild_sound {y a bound fuel : ℕ} {next : List ℕ} {checkNext : Bool}
    (hok : checkOneChild y a bound fuel next checkNext = true) :
    ∃ sx ≤ bound, HasStoppingHalvings (2 ^ a + y) sx ∧
      (checkNext = true → bitLen (2 ^ a + y) ≤ sx → (2 ^ a + y) ∈ next) := by
  unfold checkOneChild at hok
  dsimp only at hok
  cases hfs : findStop (2 ^ a + y) fuel 0 0 (2 ^ a + y) 1 1 with
  | none => rw [hfs] at hok; simp at hok
  | some p =>
    rcases p with ⟨ox, sx⟩
    rw [hfs] at hok; dsimp only at hok
    split_ifs at hok with hle hcn
    · cases hbl : bitLenF 256 (2 ^ a + y) 0 with
      | none => rw [hbl] at hok; simp at hok
      | some blx =>
        rw [hbl] at hok; dsimp only at hok
        have hbl_eq : blx = bitLen (2 ^ a + y) := by simpa using bitLenF_sound 256 _ 0 _ hbl
        simp only [decide_eq_true_eq] at hle
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hok
        refine ⟨sx, hle, findStop_sound hfs, fun _ hble => ?_⟩
        rcases hok with hlt | hmem
        · omega
        · exact List.mem_of_elem_eq_true hmem
    · simp only [decide_eq_true_eq] at hle
      exact ⟨sx, hle, findStop_sound hfs, fun ht => absurd ht hcn⟩

private def checkChildrenTree (y bound fuel : ℕ) (next : List ℕ) (checkNext : Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, cnt => decide (cnt = 0)
  | d + 1, a0, cnt =>
    if cnt = 0 then true
    else if cnt = 1 then checkOneChild y a0 bound fuel next checkNext
    else
      let half := cnt / 2
      checkChildrenTree y bound fuel next checkNext d a0 half &&
      checkChildrenTree y bound fuel next checkNext d (a0 + half) (cnt - half)

private lemma checkChildrenTree_sound (y bound fuel : ℕ) (next : List ℕ) (checkNext : Bool) :
    ∀ d a0 cnt a : ℕ,
      checkChildrenTree y bound fuel next checkNext d a0 cnt = true →
      a0 ≤ a → a < a0 + cnt →
      ∃ sx ≤ bound, HasStoppingHalvings (2 ^ a + y) sx ∧
        (checkNext = true → bitLen (2 ^ a + y) ≤ sx → (2 ^ a + y) ∈ next) := by
  intro d
  induction d with
  | zero =>
    intro a0 cnt a hok h1 h2
    simp only [checkChildrenTree, decide_eq_true_eq] at hok
    omega
  | succ d ih =>
    intro a0 cnt a hok h1 h2
    simp only [checkChildrenTree] at hok
    split_ifs at hok with hc0 hc1
    · omega
    · have ha : a = a0 := by omega
      subst ha; exact checkOneChild_sound hok
    · simp only [Bool.and_eq_true] at hok
      by_cases hlt : a < a0 + cnt / 2
      · exact ih a0 (cnt / 2) a hok.1 h1 hlt
      · exact ih (a0 + cnt / 2) (cnt - cnt / 2) a hok.2 (by omega) (by omega)

private def checkParents (prev next : List ℕ) (bound fuel : ℕ) (checkNext : Bool) : Bool :=
  prev.all (fun y =>
    match findStop y fuel 0 0 y 1 1, bitLenF 256 y 0 with
    | some (_, sy), some bly =>
      if decide (sy ≤ bound) then
        checkChildrenTree y bound fuel next checkNext 8 bly (sy + 1 - bly)
      else false
    | _, _ => false)

private lemma checkParents_sound {prev next : List ℕ} {bound fuel : ℕ} {checkNext : Bool}
    (hok : checkParents prev next bound fuel checkNext = true)
    {y a : ℕ} (hy : y ∈ prev) (hy_odd : y % 2 = 1) (ha : bitLen y ≤ a) :
    ∃ sx ≤ bound, HasStoppingHalvings (2 ^ a + y) sx ∧
      (checkNext = true → bitLen (2 ^ a + y) ≤ sx → (2 ^ a + y) ∈ next) := by
  have hy_ok := List.all_eq_true.mp hok y hy
  cases hfs : findStop y fuel 0 0 y 1 1 with
  | none => rw [hfs] at hy_ok; simp at hy_ok
  | some p =>
    rcases p with ⟨oy, sy⟩
    cases hbl : bitLenF 256 y 0 with
    | none => rw [hfs, hbl] at hy_ok; simp at hy_ok
    | some bly =>
      rw [hfs, hbl] at hy_ok; dsimp only at hy_ok
      have hbl_eq : bly = bitLen y := by simpa using bitLenF_sound 256 y 0 bly hbl
      split_ifs at hy_ok with hsyb
      · simp only [decide_eq_true_eq] at hsyb
        by_cases hlt : sy < a
        · refine ⟨sy, hsyb, stopping_transfer_add_pow_two hy_odd (findStop_sound hfs) hlt, ?_⟩
          intro _ hble
          have hylt : y < 2 ^ a := lt_of_lt_of_le (bitLen_lt_pow y) (Nat.pow_le_pow_right (by decide) ha)
          rw [bitLen_add_pow_two a y hylt] at hble
          omega
        · exact checkChildrenTree_sound y bound fuel next checkNext 8 bly (sy + 1 - bly) a
            hy_ok (by omega) (by omega)

private def bad2List : List ℕ := [3, 5]
private def bad3List : List ℕ := [7, 11, 21, 35]
private def bad4List : List ℕ := [15, 23, 27, 39, 71, 75, 85, 99, 135]

private def bad5Chunk1 : List ℕ :=
  [31, 47, 59, 79, 91, 103, 151, 155, 167, 199, 227, 271, 283, 327]
private def bad5Chunk2 : List ℕ :=
  [341, 391, 539, 551, 583, 1051, 1095, 2075, 2119, 2123, 4123, 4167, 8219, 8263]
private def bad5Chunk3 : List ℕ :=
  [16411, 16455, 32795, 32839, 65563, 65607, 131099, 131143, 262171, 262215, 524315, 524359, 1048603, 1048647]
private def bad5Chunk4 : List ℕ :=
  [2097179, 2097223, 4194331, 4194375, 8388635, 8388679, 16777243, 16777287, 33554459, 33554503, 67108891, 67108935, 134217755, 134217799]
private def bad5Chunk5 : List ℕ :=
  [268435483, 268435527, 536870939, 536870983, 1073741851, 1073741895, 2147483675, 2147483719, 4294967323, 4294967367, 8589934619, 8589934663, 17179869211, 17179869255]
private def bad5Chunk6 : List ℕ :=
  [34359738395, 34359738439, 68719476763, 68719476807, 137438953499, 137438953543, 274877906971, 274877907015, 549755813915, 549755813959, 1099511627803, 1099511627847, 2199023255579, 2199023255623]
private def bad5Chunk7 : List ℕ :=
  [4398046511131, 4398046511175, 8796093022235, 8796093022279, 17592186044443, 17592186044487, 35184372088859, 35184372088903, 70368744177691, 70368744177735, 140737488355355, 140737488355399, 281474976710683, 281474976710727]
private def bad5Chunk8 : List ℕ :=
  [562949953421339, 562949953421383, 1125899906842651, 1125899906842695, 2251799813685275, 2251799813685319, 4503599627370523, 9007199254741019, 18014398509482011, 36028797018963995, 72057594037927963, 144115188075855899, 288230376151711771, 576460752303423515]

private def bad5List : List ℕ :=
  bad5Chunk1 ++ bad5Chunk2 ++ bad5Chunk3 ++ bad5Chunk4 ++
  bad5Chunk5 ++ bad5Chunk6 ++ bad5Chunk7 ++ bad5Chunk8

private lemma pop_level_2_to_3_ok : checkParents bad2List bad3List 7 15 true = true := by decide
private lemma pop_level_3_to_4_ok : checkParents bad3List bad4List 59 50 true = true := by decide
private lemma pop_level_4_to_5_ok : checkParents bad4List bad5List 138 100 true = true := by decide
private lemma pop_level_5_to_6_c1 : checkParents bad5Chunk1 [] 215 150 false = true := by decide
private lemma pop_level_5_to_6_c2 : checkParents bad5Chunk2 [] 215 150 false = true := by decide
private lemma pop_level_5_to_6_c3 : checkParents bad5Chunk3 [] 215 150 false = true := by decide
private lemma pop_level_5_to_6_c4 : checkParents bad5Chunk4 [] 215 150 false = true := by decide
private lemma pop_level_5_to_6_c5 : checkParents bad5Chunk5 [] 215 150 false = true := by decide
private lemma pop_level_5_to_6_c6 : checkParents bad5Chunk6 [] 215 150 false = true := by decide
private lemma pop_level_5_to_6_c7 : checkParents bad5Chunk7 [] 215 150 false = true := by decide
private lemma pop_level_5_to_6_c8 : checkParents bad5Chunk8 [] 215 150 false = true := by decide

private lemma pop_level_5_to_6_ok : checkParents bad5List [] 215 150 false = true := by
  unfold checkParents bad5List
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨pop_level_5_to_6_c1, pop_level_5_to_6_c2⟩, pop_level_5_to_6_c3⟩,
    pop_level_5_to_6_c4⟩, pop_level_5_to_6_c5⟩, pop_level_5_to_6_c6⟩,
    pop_level_5_to_6_c7⟩, pop_level_5_to_6_c8⟩

private lemma pop_step_lift {w boundPrev boundNext fuel : ℕ} {prev next : List ℕ} {checkNext : Bool}
    (hw : 2 ≤ w) (hle : boundPrev ≤ boundNext)
    (hprev : ∀ y : ℕ, 1 < y → y % 2 = 1 → popcount y = w →
      ∃ Sy ≤ boundPrev, HasStoppingHalvings y Sy ∧ (bitLen y ≤ Sy → y ∈ prev))
    (hok : checkParents prev next boundNext fuel checkNext = true) :
    ∀ n : ℕ, 1 < n → n % 2 = 1 → popcount n = w + 1 →
      ∃ S ≤ boundNext, HasStoppingHalvings n S ∧ (checkNext = true → bitLen n ≤ S → n ∈ next) := by
  intro n hn hodd hp
  obtain ⟨a, y, _, hn_eq, _, hbly, hy_odd, _, hpy, hbln⟩ := odd_split_top_bit hn hodd
  have hy_gt1 : 1 < y := by
    by_contra h1
    have : y = 1 := by omega
    subst this; rw [popcount_one] at hpy; omega
  obtain ⟨Sy, hSyB, hstop_y, hyP⟩ := hprev y hy_gt1 hy_odd (by omega)
  by_cases hlt : Sy < a
  · refine ⟨Sy, le_trans hSyB hle, ?_, fun _ hbl => by omega⟩
    rw [hn_eq]; exact stopping_transfer_add_pow_two hy_odd hstop_y hlt
  · rw [hn_eq]
    exact checkParents_sound hok (hyP (by omega)) hy_odd hbly

private lemma popcount_three_bound :
    ∀ n : ℕ, 1 < n → n % 2 = 1 → popcount n = 3 →
      ∃ S ≤ 7, HasStoppingHalvings n S ∧ (bitLen n ≤ S → n ∈ bad3List) := by
  have h2 : ∀ y : ℕ, 1 < y → y % 2 = 1 → popcount y = 2 →
      ∃ Sy ≤ 5, HasStoppingHalvings y Sy ∧ (bitLen y ≤ Sy → y ∈ bad2List) := by
    intro y hy hodd hp
    obtain ⟨S, hS, hst, hm⟩ := popcount_two_stopping hy hodd hp
    exact ⟨S, hS, hst, fun hbl => by rcases hm hbl with rfl | rfl <;> simp [bad2List]⟩
  have h3 := pop_step_lift (by decide) (by decide) h2 pop_level_2_to_3_ok
  intro n hn hodd hp
  obtain ⟨S, hS, hst, hm⟩ := h3 n hn hodd hp
  exact ⟨S, hS, hst, hm rfl⟩

private lemma popcount_four_bound :
    ∀ n : ℕ, 1 < n → n % 2 = 1 → popcount n = 4 →
      ∃ S ≤ 59, HasStoppingHalvings n S ∧ (bitLen n ≤ S → n ∈ bad4List) := by
  have h4 := pop_step_lift (by decide) (by decide) popcount_three_bound pop_level_3_to_4_ok
  intro n hn hodd hp
  obtain ⟨S, hS, hst, hm⟩ := h4 n hn hodd hp
  exact ⟨S, hS, hst, hm rfl⟩

private lemma popcount_five_bound :
    ∀ n : ℕ, 1 < n → n % 2 = 1 → popcount n = 5 →
      ∃ S ≤ 138, HasStoppingHalvings n S ∧ (bitLen n ≤ S → n ∈ bad5List) := by
  have h5 := pop_step_lift (by decide) (by decide) popcount_four_bound pop_level_4_to_5_ok
  intro n hn hodd hp
  obtain ⟨S, hS, hst, hm⟩ := h5 n hn hodd hp
  exact ⟨S, hS, hst, hm rfl⟩

private lemma popcount_six_bound :
    ∀ n : ℕ, 1 < n → n % 2 = 1 → popcount n = 6 →
      ∃ S ≤ 215, HasStoppingHalvings n S := by
  have h6 := pop_step_lift (by decide) (by decide) popcount_five_bound pop_level_5_to_6_ok
  intro n hn hodd hp
  obtain ⟨S, hS, hst, _⟩ := h6 n hn hodd hp
  exact ⟨S, hS, hst⟩

/-- **THEOREM 2 (Unconditional Uniform Stopping-Time Finiteness for ALL Odd `n > 1` with `popcount n ≤ 6`)**:
Every odd integer `n > 1` (arbitrarily large, up to `∞`!) having at most `6` binary `1`-bits
drops strictly below `n` within at most `215` halvings (`M(2..6) = (5, 7, 59, 138, 215)`)! -/
theorem uncond_popcount_le_six_stopping_bound {n : ℕ}
    (hn : 1 < n) (hodd : n % 2 = 1) (hp : popcount n ≤ 6) :
    ∃ S ≤ 215, HasStoppingHalvings n S := by
  have hp2 : 2 ≤ popcount n := by
    by_contra hlt
    have hp1 : popcount n = 0 ∨ popcount n = 1 := by omega
    rcases hp1 with h0 | h1
    · have := (popcount_eq_zero_iff n).mp h0; omega
    · have := popcount_eq_one_of_odd hodd h1; omega
  have hcases : popcount n = 2 ∨ popcount n = 3 ∨ popcount n = 4 ∨ popcount n = 5 ∨ popcount n = 6 := by omega
  rcases hcases with h2 | h3 | h4 | h5 | h6
  · obtain ⟨S, hS, hst, _⟩ := popcount_two_stopping hn hodd h2; exact ⟨S, by omega, hst⟩
  · obtain ⟨S, hS, hst, _⟩ := popcount_three_bound n hn hodd h3; exact ⟨S, by omega, hst⟩
  · obtain ⟨S, hS, hst, _⟩ := popcount_four_bound n hn hodd h4; exact ⟨S, by omega, hst⟩
  · obtain ⟨S, hS, hst, _⟩ := popcount_five_bound n hn hodd h5; exact ⟨S, by omega, hst⟩
  · exact popcount_six_bound n hn hodd h6

private lemma syrOddCycleAny_syr3Iter_mem {K : ℕ} (c : SyrOddCycleAny 3 1 K) :
    ∀ o : ℕ, ∀ i : Fin K, ∃ j : Fin K, syr3Iter o (c.x i) = c.x j := by
  intro o
  induction o with
  | zero => intro i; exact ⟨i, rfl⟩
  | succ o ih =>
    intro i
    have hstep : 2 ^ c.v i * c.x (nextIdx c.hk i) = 3 * c.x i + 1 := by
      have hz := c.hstep i
      have : ((3 * c.x i + 1 : ℕ) : ℤ) = ((2 ^ c.v i * c.x (nextIdx c.hk i) : ℕ) : ℤ) := by
        push_cast; exact hz
      exact (Nat.cast_injective this).symm
    have hnxt : syr3Next (c.x i) = c.x (nextIdx c.hk i) := by
      unfold syr3Next; rw [← hstep]
      exact (v2Nat_oddPartNat_of_pow_mul_odd (c.v i) (c.x (nextIdx c.hk i)) (c.hx_odd _)).2
    simp only [syr3Iter, hnxt]
    exact ih (nextIdx c.hk i)

/-- **THEOREM 3 (ALL-`K` Non-Sieve `3x + 1` Cycle Minimum Binary-Complexity Obstruction)**:
For **EVERY** `K ≥ 1` and **EVERY** nontrivial primitive `3x + 1` cycle `c : SyrOddCycleAny 3 1 K`
(`∃ i, c.x i ≠ 1`), its minimum element `c.x i_min` MUST satisfy **`7 ≤ popcount (c.x i_min)`**
(ZERO `K_max` limit, ZERO Baker, ZERO sieve!)! -/
theorem three_x_plus_one_cycle_min_popcount_ge_seven {K : ℕ} (c : SyrOddCycleAny 3 1 K)
    (hnontriv : ∃ i : Fin K, c.x i ≠ 1)
    {i_min : Fin K} (hmin : ∀ j : Fin K, c.x i_min ≤ c.x j) :
    7 ≤ popcount (c.x i_min) := by
  have hx_gt1 : 1 < c.x i_min := by
    by_contra hle
    have hx1 : c.x i_min = 1 := by have := c.hx_pos i_min; omega
    -- If c.x i_min = 1, then syr3Iter o 1 = 1 for all o, forcing K = 1 and all c.x j = 1!
    have hnext1 : c.x (nextIdx c.hk i_min) = 1 := by
      have hstep : 2 ^ c.v i_min * c.x (nextIdx c.hk i_min) = 4 := by
        have hz := c.hstep i_min
        have : ((3 * c.x i_min + 1 : ℕ) : ℤ) = ((2 ^ c.v i_min * c.x (nextIdx c.hk i_min) : ℕ) : ℤ) := by
          push_cast; exact hz
        have hn := (Nat.cast_injective this).symm; rw [hx1] at hn; exact hn
      have hf := v2Nat_oddPartNat_of_pow_mul_odd (c.v i_min) (c.x (nextIdx c.hk i_min)) (c.hx_odd _)
      rw [hstep] at hf
      have hodd4 : oddPartNat 4 = 1 := (v2Nat_oddPartNat_of_pow_mul_odd 2 1 (by decide)).2
      rw [hodd4] at hf; exact hf.2.symm
    have hi_eq : nextIdx c.hk i_min = i_min := c.hx_inj (hnext1.trans hx1.symm)
    have hK1 : K = 1 := by
      have hv := congrArg Fin.val hi_eq
      dsimp [nextIdx] at hv
      by_cases hlt : i_min.1 + 1 < K
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have hi0 : i_min.1 + 1 = K := by omega
        rw [hi0, Nat.mod_self] at hv; omega
    rcases hnontriv with ⟨j, hj⟩
    have hj_eq : j = i_min := by ext; omega
    exact hj (hj_eq ▸ hx1)
  by_contra hlt7
  obtain ⟨S, _, ⟨o, _, _, _, hdrop⟩⟩ :=
    uncond_popcount_le_six_stopping_bound hx_gt1 (c.hx_odd i_min) (by omega)
  obtain ⟨j, hj_eq⟩ := syrOddCycleAny_syr3Iter_mem c o i_min
  have := hmin j
  omega

/-- **Falsification Contrast 1 (`3x - 1`)**: Both nontrivial `3x - 1` cycles (`{5, 7}` of length `2` and
`{17, 25, 37, 55, 41, 61, 91}` of length `7`) have `popcount(x_min) = 2`, proving our `popcount ≥ 7`
obstruction genuinely distinguishes `3x + 1` from `3x - 1`! -/
theorem three_x_minus_one_cycles_popcount_eq_two :
    (∃ c : SyrOddCycleAny 3 (-1) 2, c.x ⟨0, by decide⟩ = 5 ∧ popcount (c.x ⟨0, by decide⟩) = 2) ∧
    (∃ c : SyrOddCycleAny 3 (-1) 7, c.x ⟨0, by decide⟩ = 17 ∧ popcount (c.x ⟨0, by decide⟩) = 2) := by
  constructor
  · refine ⟨{
      hk := by decide
      x := fun i => match i.1 with | 0 => 5 | _ => 7
      v := fun i => match i.1 with | 0 => 1 | _ => 2
      hx_pos := fun i => by fin_cases i <;> decide
      hx_odd := fun i => by fin_cases i <;> decide
      hv_pos := fun i => by fin_cases i <;> decide
      hx_inj := fun i j h => by fin_cases i <;> fin_cases j <;> simp_all
      hstep := fun i => by fin_cases i <;> decide
    }, rfl, by simpa [popcount_one] using popcount_add_pow_two 2 1 (by decide)⟩
  · refine ⟨{
      hk := by decide
      x := fun i => match i.1 with
        | 0 => 17 | 1 => 25 | 2 => 37 | 3 => 55 | 4 => 41 | 5 => 61 | _ => 91
      v := fun i => match i.1 with
        | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 1 | 5 => 1 | _ => 4
      hx_pos := fun i => by fin_cases i <;> decide
      hx_odd := fun i => by fin_cases i <;> decide
      hv_pos := fun i => by fin_cases i <;> decide
      hx_inj := fun i j h => by fin_cases i <;> fin_cases j <;> simp_all
      hstep := fun i => by fin_cases i <;> decide
    }, rfl, by simpa [popcount_one] using popcount_add_pow_two 4 1 (by decide)⟩

/-- **Falsification Contrast 2 (`5x + 1`)**: `5x + 1` has primitive cycles with `popcount(x_min) = 1`
(`{1, 3}`) and `popcount(x_min) = 2` (`{17, 43, 27}`), proving genuine `a = 3` specificity! -/
theorem five_x_plus_one_cycles_popcount_le_two :
    (∃ c : SyrOddCycleAny 5 1 2, c.x ⟨0, by decide⟩ = 1 ∧ popcount (c.x ⟨0, by decide⟩) = 1) ∧
    (∃ c : SyrOddCycleAny 5 1 3, c.x ⟨0, by decide⟩ = 17 ∧ popcount (c.x ⟨0, by decide⟩) = 2) := by
  constructor
  · refine ⟨{
      hk := by decide
      x := fun i => match i.1 with | 0 => 1 | _ => 3
      v := fun i => match i.1 with | 0 => 1 | _ => 4
      hx_pos := fun i => by fin_cases i <;> decide
      hx_odd := fun i => by fin_cases i <;> decide
      hv_pos := fun i => by fin_cases i <;> decide
      hx_inj := fun i j h => by fin_cases i <;> fin_cases j <;> simp_all
      hstep := fun i => by fin_cases i <;> decide
    }, rfl, popcount_one⟩
  · refine ⟨{
      hk := by decide
      x := fun i => match i.1 with | 0 => 17 | 1 => 43 | _ => 27
      v := fun i => match i.1 with | 0 => 1 | 1 => 3 | _ => 3
      hx_pos := fun i => by fin_cases i <;> decide
      hx_odd := fun i => by fin_cases i <;> decide
      hv_pos := fun i => by fin_cases i <;> decide
      hx_inj := fun i j h => by fin_cases i <;> fin_cases j <;> simp_all
      hstep := fun i => by fin_cases i <;> decide
    }, rfl, by simpa [popcount_one] using popcount_add_pow_two 4 1 (by decide)⟩

end PopcountCompactness

/-! ## §2. ALL-`K` Denominator `D = 2^S - 3^K` Modular & Prime-Power Obstructions -/

section DenominatorObstructions

private lemma two_pow_mod_three (S : ℕ) : 2 ^ S % 3 = if S % 2 = 0 then 1 else 2 := by
  induction S with
  | zero => decide
  | succ S ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    split_ifs <;> omega

private lemma three_pow_mod_eight (K : ℕ) : 3 ^ K % 8 = if K % 2 = 0 then 1 else 3 := by
  induction K with
  | zero => decide
  | succ K ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    split_ifs <;> omega

private lemma two_pow_mod_eight {S : ℕ} (hS : 3 ≤ S) : 2 ^ S % 8 = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, S = k + 3 := ⟨S - 3, by omega⟩
  rw [hk, pow_add]; omega

/-- **Elementary ALL-`K` `D = 1` Characterization (ZERO Catalan)**:
For EVERY `K ≥ 1`, `2^S = 3^K + 1 ↔ K = 1 ∧ S = 2`! (By contrast, `3^K = 2^S + 1` for `3x - 1`
has BOTH `(1, 1)` and `(2, 3)`!). -/
theorem two_pow_sub_three_pow_eq_one_iff {K S : ℕ} (hK : 1 ≤ K) :
    2 ^ S = 3 ^ K + 1 ↔ K = 1 ∧ S = 2 := by
  constructor
  · intro heq
    have h3 : 2 ^ S % 3 = 1 := by
      have h3k : 3 ∣ 3 ^ K := dvd_pow_self 3 (by omega)
      omega
    have hSeven : S % 2 = 0 := by
      rw [two_pow_mod_three] at h3; split_ifs at h3 with h; exact h; omega
    obtain ⟨r, rfl⟩ : ∃ r, S = 2 * r := ⟨S / 2, by omega⟩
    have hr1 : 1 ≤ r := by
      by_contra hr0; have : r = 0 := by omega
      subst this; have := Nat.one_le_pow K 3 (by decide); omega
    have h2r_ge2 : 2 ≤ 2 ^ r := by
      have h1 : (2 : ℕ) ^ 1 = 2 := by decide
      rw [← h1]; exact Nat.pow_le_pow_right (by decide) hr1
    have hfac : (2 ^ r - 1) * (2 ^ r + 1) = 3 ^ K := by
      have h2r2 : 2 ^ (2 * r) = 2 ^ r * 2 ^ r := by rw [two_mul, pow_add]
      zify [show 1 ≤ 2 ^ r by omega]; nlinarith [h2r2]
    have hdvd1 : 2 ^ r - 1 ∣ 3 ^ K := ⟨2 ^ r + 1, hfac.symm⟩
    have hdvd2 : 2 ^ r + 1 ∣ 3 ^ K := ⟨2 ^ r - 1, by rw [mul_comm]; exact hfac.symm⟩
    obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hdvd1
    obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hdvd2
    have hdiff : 3 ^ b = 3 ^ a + 2 := by omega
    have ha0 : a = 0 := by
      by_contra hne
      have h3a : 3 ∣ 3 ^ a := dvd_pow_self 3 hne
      have hb_pos : b ≠ 0 := by
        intro hb0; rw [hb0] at hdiff; have := Nat.one_le_pow a 3 (by decide); omega
      have h3b : 3 ∣ 3 ^ b := dvd_pow_self 3 hb_pos
      have h32 : 3 ∣ 2 := by
        have : 3 ^ b - 3 ^ a = 2 := by omega
        rw [← this]; exact Nat.dvd_sub h3b h3a
      omega
    subst ha0
    have h2r2 : 2 ^ r = 2 := by omega
    have hr_eq1 : r = 1 := by
      by_contra hne
      have hge2 : 2 ≤ r := by omega
      have : 4 ≤ 2 ^ r := by
        have h4 : (2 : ℕ) ^ 2 = 4 := by decide
        rw [← h4]; exact Nat.pow_le_pow_right (by decide) hge2
      omega
    subst hr_eq1
    have h3K3 : 3 ^ K = 3 := by omega
    have hK_eq1 : K = 1 := by
      by_contra hne
      have hge2 : 2 ≤ K := by omega
      have : 9 ≤ 3 ^ K := by
        have h9 : (3 : ℕ) ^ 2 = 9 := by decide
        rw [← h9]; exact Nat.pow_le_pow_right (by decide) hge2
      omega
    exact ⟨hK_eq1, rfl⟩
  · rintro ⟨rfl, rfl⟩; decide

/-- **ALL-`K` `3x + 1` vs `3x - 1` Denominator Congruence Separation (`mod 8` & `mod 24`)**:
For EVERY `K ≥ 2, S ≥ 4` with `3^K < 2^S`:
1. `(2^S - 3^K) % 8 ∈ {5, 7}` AND `(2^S - 3^K) % 24 ∈ {5, 7, 13, 23}`;
2. `(2^S - 3^K) % 24 = 7 ↔ K % 2 = 0 ∧ S % 2 = 0`;
3. **100% Disjoint from `3x - 1`**: for EVERY `K ≥ 2, S ≥ 3` with `2^S < 3^K`,
   `(3^K - 2^S) % 8 ∈ {1, 3}` (matching `{5, 7}` at `D = 1` and `{17..91}` at `D = 139 ≡ 3 mod 8`)! -/
theorem three_x_plus_one_denom_mod_24_filter :
    (∀ K S : ℕ, 2 ≤ K → 4 ≤ S → 3 ^ K < 2 ^ S →
      let D := 2 ^ S - 3 ^ K
      (D % 8 = 5 ∨ D % 8 = 7) ∧
      (D % 24 = 5 ∨ D % 24 = 7 ∨ D % 24 = 13 ∨ D % 24 = 23) ∧
      (D % 24 = 7 ↔ K % 2 = 0 ∧ S % 2 = 0)) ∧
    (∀ K S : ℕ, 2 ≤ K → 3 ≤ S → 2 ^ S < 3 ^ K →
      (3 ^ K - 2 ^ S) % 8 = 1 ∨ (3 ^ K - 2 ^ S) % 8 = 3) := by
  constructor
  · intro K S hK hS hlt D
    have h2_8 : 2 ^ S % 8 = 0 := two_pow_mod_eight (by omega)
    have h3_8 := three_pow_mod_eight K
    have h2_3 := two_pow_mod_three S
    have h3_3 : 3 ^ K % 3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 (by omega))
    have hD_add : D + 3 ^ K = 2 ^ S := Nat.sub_add_cancel (le_of_lt hlt)
    have hD8 : (D % 8 + 3 ^ K % 8) % 8 = 0 := by rw [← Nat.add_mod, hD_add, h2_8]
    have hD3 : D % 3 = 2 ^ S % 3 := by
      have : (D % 3 + 3 ^ K % 3) % 3 = 2 ^ S % 3 := by rw [← Nat.add_mod, hD_add]
      rw [h3_3, add_zero] at this; rw [Nat.mod_mod] at this; exact this
    have hD8_val : D % 8 = if K % 2 = 0 then 7 else 5 := by
      rw [h3_8] at hD8; split_ifs at hD8 ⊢ <;> omega
    have hD3_val : D % 3 = if S % 2 = 0 then 1 else 2 := by rw [hD3, h2_3]
    clear hD_add hD8 hD3 h2_8 h3_8 h2_3 h3_3 hlt hS hK
    set r24 := D % 24
    have hr24_lt : r24 < 24 := Nat.mod_lt D (by decide)
    have hmod8_24 : D % 8 = r24 % 8 := by dsimp [r24]; omega
    have hmod3_24 : D % 3 = r24 % 3 := by dsimp [r24]; omega
    refine ⟨?_, ?_, ?_⟩
    · split_ifs at hD8_val <;> omega
    · split_ifs at hD8_val hD3_val <;> omega
    · split_ifs at hD8_val hD3_val <;> constructor <;> intro h <;> omega
  · intro K S hK hS hlt
    have h2_8 : 2 ^ S % 8 = 0 := two_pow_mod_eight hS
    have h3_8 := three_pow_mod_eight K
    have hadd : (3 ^ K - 2 ^ S) + 2 ^ S = 3 ^ K := Nat.sub_add_cancel (le_of_lt hlt)
    have hmod : ((3 ^ K - 2 ^ S) % 8 + 2 ^ S % 8) % 8 = 3 ^ K % 8 := by rw [← Nat.add_mod, hadd]
    rw [h2_8, add_zero, Nat.mod_mod, h3_8] at hmod
    split_ifs at hmod <;> omega

private lemma sSumAny_eq_fin_sum_p25 {a K : ℕ} {b : ℤ} (c : SyrOddCycleAny a b K) :
    sSumAny c K = ∑ i : Fin K, c.v i := by
  unfold sSumAny vSeqAny
  symm
  have h1 : (∑ i : Fin K, c.v i) = ∑ i : Fin K, c.v ⟨i.1 % K, Nat.mod_lt i.1 c.hk⟩ :=
    Finset.sum_congr rfl (fun i _ => by congr 1; ext; exact (Nat.mod_eq_of_lt i.2).symm)
  rw [h1, Fin.sum_univ_eq_sum_range (fun r => c.v ⟨r % K, Nat.mod_lt r c.hk⟩) K]

private lemma nextIdx_bijective_p25 {K : ℕ} (hK : 1 ≤ K) : Function.Bijective (nextIdx hK) := by
  let prev : Fin K → Fin K := fun j => ⟨(j.1 + K - 1) % K, Nat.mod_lt _ hK⟩
  refine Function.bijective_iff_has_inverse.mpr ⟨prev, ?_, ?_⟩
  · intro i; ext; dsimp [nextIdx, prev]
    by_cases hlt : i.1 + 1 < K
    · rw [Nat.mod_eq_of_lt hlt, show i.1 + 1 + K - 1 = i.1 + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
    · have heq : i.1 + 1 = K := by omega
      rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  · intro j; ext; dsimp [nextIdx, prev]; rw [Nat.mod_add_mod]
    have h1 : j.1 + K - 1 + 1 = j.1 + K := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]

private lemma three_x_plus_one_cycle_three_pow_lt {K : ℕ} (c : SyrOddCycleAny 3 1 K) :
    3 ^ K < 2 ^ sSumAny c K := by
  have hstep : ∀ i : Fin K, 3 * c.x i + 1 = 2 ^ c.v i * c.x (nextIdx c.hk i) := by
    intro i; exact_mod_cast c.hstep i
  have hnext : (∏ i : Fin K, c.x (nextIdx c.hk i)) = ∏ i : Fin K, c.x i :=
    Fintype.prod_bijective (nextIdx c.hk) (nextIdx_bijective_p25 c.hk) _ _ (fun _ => rfl)
  have hpeq : 2 ^ sSumAny c K * (∏ i : Fin K, c.x i) = ∏ i : Fin K, (3 * c.x i + 1) := by
    rw [sSumAny_eq_fin_sum_p25, ← Finset.prod_pow_eq_pow_sum, ← hnext, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => (hstep i).symm)
  have h3p : 3 ^ K * (∏ i : Fin K, c.x i) = ∏ i : Fin K, (3 * c.x i) := by
    have : 3 ^ K = ∏ _i : Fin K, 3 := by simp
    rw [this, ← Finset.prod_mul_distrib]
  have hlt : ∏ i : Fin K, (3 * c.x i) < ∏ i : Fin K, (3 * c.x i + 1) := by
    let i0 : Fin K := ⟨0, c.hk⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
    have hrest : ∏ i ∈ Finset.univ.erase i0, (3 * c.x i) ≤ ∏ i ∈ Finset.univ.erase i0, (3 * c.x i + 1) :=
      Finset.prod_le_prod (fun i _ => Nat.le_succ _)
    have hpos : 0 < ∏ i ∈ Finset.univ.erase i0, (3 * c.x i + 1) :=
      Finset.prod_pos (fun i _ => Nat.succ_pos _)
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hrest)
      (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hpos)
  rw [← h3p, ← hpeq] at hlt
  exact Nat.lt_of_mul_lt_mul_right hlt

private lemma no_three_x_plus_one_two_cycle_S4 (c : SyrOddCycleAny 3 1 2)
    (hS : sSumAny c 2 = 4) : False := by
  have hs0 : 3 * c.x ⟨0, by decide⟩ + 1 = 2 ^ c.v ⟨0, by decide⟩ * c.x ⟨1, by decide⟩ := by
    have hnxt0 : nextIdx c.hk ⟨0, by decide⟩ = ⟨1, by decide⟩ := by ext; rfl
    have hz := c.hstep ⟨0, by decide⟩; rw [hnxt0] at hz; exact_mod_cast hz
  have hs1 : 3 * c.x ⟨1, by decide⟩ + 1 = 2 ^ c.v ⟨1, by decide⟩ * c.x ⟨0, by decide⟩ := by
    have hnxt1 : nextIdx c.hk ⟨1, by decide⟩ = ⟨0, by decide⟩ := by ext; rfl
    have hz := c.hstep ⟨1, by decide⟩; rw [hnxt1] at hz; exact_mod_cast hz
  have hv_sum : c.v ⟨0, by decide⟩ + c.v ⟨1, by decide⟩ = 4 := by
    rw [sSumAny_eq_fin_sum_p25] at hS; simpa [Fin.sum_univ_two] using hS
  have hv0_pos := c.hv_pos ⟨0, by decide⟩
  have hv1_pos := c.hv_pos ⟨1, by decide⟩
  have hlin : 7 * c.x ⟨0, by decide⟩ = 3 + 2 ^ c.v ⟨0, by decide⟩ := by
    have h1 : 3 * (3 * c.x ⟨0, by decide⟩ + 1) = 2 ^ c.v ⟨0, by decide⟩ * (3 * c.x ⟨1, by decide⟩) := by
      nlinarith [hs0]
    have h2 : 2 ^ c.v ⟨0, by decide⟩ * (3 * c.x ⟨1, by decide⟩) + 2 ^ c.v ⟨0, by decide⟩ = 16 * c.x ⟨0, by decide⟩ := by
      have : 2 ^ c.v ⟨0, by decide⟩ * 2 ^ c.v ⟨1, by decide⟩ = 16 := by
        rw [← pow_add, hv_sum]; decide
      nlinarith [hs1]
    linarith
  have hcases : c.v ⟨0, by decide⟩ = 1 ∨ c.v ⟨0, by decide⟩ = 2 ∨ c.v ⟨0, by decide⟩ = 3 := by omega
  rcases hcases with h1 | h2 | h3
  · rw [h1] at hlin; omega
  · rw [h2] at hlin
    have hx0 : c.x ⟨0, by decide⟩ = 1 := by omega
    rw [hx0, h2] at hs0
    have hx1 : c.x ⟨1, by decide⟩ = 1 := by omega
    have := c.hx_inj (hx0.trans hx1.symm); simp at this
  · rw [h3] at hlin; omega

/-- **THEOREM 4 (ALL-`K` Infinite Prime-Power Denominator Obstruction, `p ≡ 7 (mod 24)`)**:
For **EVERY** prime `p ≡ 7 (mod 24)` (`7, 31, 79, 103, 127, 151, 199, 223, ...`), **EVERY**
exponent `e ≥ 1`, and **EVERY** primitive `3x + 1` cycle `c : SyrOddCycleAny 3 1 K` of ANY length
`K ≥ 2`, **`2 ^ sSumAny c K - 3 ^ K ≠ p ^ e`**! -/
theorem three_x_plus_one_denom_ne_prime_pow_seven_mod_24 {K p e : ℕ}
    (hK : 2 ≤ K) (hp : Nat.Prime p) (hp24 : p % 24 = 7) (_he : 1 ≤ e)
    (c : SyrOddCycleAny 3 1 K) :
    2 ^ sSumAny c K - 3 ^ K ≠ p ^ e := by
  intro heq
  set S := sSumAny c K
  have hlt : 3 ^ K < 2 ^ S := three_x_plus_one_cycle_three_pow_lt c
  have hS4 : 4 ≤ S := by
    by_contra hlt4
    have hS3 : S ≤ 3 := by omega
    have h1 : 2 ^ S ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) hS3
    have h2 : 3 ^ 2 ≤ 3 ^ K := Nat.pow_le_pow_right (by decide) hK
    omega
  have hfilt := three_x_plus_one_denom_mod_24_filter.1 K S hK hS4 hlt
  have hpe_mod : p ^ e % 24 = if e % 2 = 0 then 1 else 7 := by
    clear heq hfilt _he
    induction e with
    | zero => simp
    | succ e ih =>
      rw [pow_succ, Nat.mul_mod, ih, hp24]
      split_ifs <;> omega
  have he_odd : e % 2 = 1 := by
    by_contra hev
    have he0 : e % 2 = 0 := by omega
    rw [he0] at hpe_mod; simp only [↓reduceIte] at hpe_mod
    have : (2 ^ S - 3 ^ K) % 24 = 1 := by rw [heq, hpe_mod]
    rcases hfilt.2.1 with h | h | h | h <;> omega
  have hD24 : (2 ^ S - 3 ^ K) % 24 = 7 := by
    rw [heq, hpe_mod]; simp [he_odd]
  obtain ⟨hKeven, hSeven⟩ := hfilt.2.2.mp hD24
  obtain ⟨m, rfl⟩ : ∃ m, K = 2 * m := ⟨K / 2, by omega⟩
  obtain ⟨r, hSr⟩ : ∃ r, S = 2 * r := ⟨S / 2, by omega⟩
  have hm1 : 1 ≤ m := by omega
  have hr2 : 2 ≤ r := by omega
  have h3m_lt : 3 ^ m < 2 ^ r := by
    by_contra hge
    have h1 : (2 ^ r) ^ 2 ≤ (3 ^ m) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    rw [← pow_mul, ← pow_mul, mul_comm r 2, mul_comm m 2, ← hSr] at h1
    omega
  have hfac : (2 ^ r - 3 ^ m) * (2 ^ r + 3 ^ m) = p ^ e := by
    have h2s : 2 ^ S = 2 ^ r * 2 ^ r := by rw [hSr, two_mul, pow_add]
    have h3k : 3 ^ (2 * m) = 3 ^ m * 3 ^ m := by rw [two_mul, pow_add]
    zify [le_of_lt h3m_lt, le_of_lt hlt] at heq ⊢
    nlinarith [h2s, h3k]
  have hdvd1 : 2 ^ r - 3 ^ m ∣ p ^ e := ⟨2 ^ r + 3 ^ m, hfac.symm⟩
  have hdvd2 : 2 ^ r + 3 ^ m ∣ p ^ e := ⟨2 ^ r - 3 ^ m, by rw [mul_comm]; exact hfac.symm⟩
  obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow hp).mp hdvd1
  obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow hp).mp hdvd2
  have ha0 : a = 0 := by
    by_contra hne
    have hpa : p ∣ 2 ^ r - 3 ^ m := by rw [ha]; exact dvd_pow_self p hne
    have hlt_ab : a < b := by
      have : p ^ a < p ^ b := by rw [← ha, ← hb]; have := Nat.one_le_pow m 3 (by decide); omega
      exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp this
    have hpb : p ∣ 2 ^ r + 3 ^ m := by rw [hb]; exact dvd_pow_self p (by omega)
    have hsum : p ∣ 2 ^ (r + 1) := by
      have : (2 ^ r - 3 ^ m) + (2 ^ r + 3 ^ m) = 2 ^ (r + 1) := by rw [pow_succ']; omega
      rw [← this]; exact Nat.dvd_add hpa hpb
    have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow hsum
    have := Nat.le_of_dvd (by decide) hp2
    omega
  subst ha0
  rw [pow_zero] at ha
  have hdiff1 : 2 ^ r = 3 ^ m + 1 := by omega
  obtain ⟨hm_eq, hr_eq⟩ := (two_pow_sub_three_pow_eq_one_iff hm1).mp hdiff1
  subst hm_eq; subst hr_eq
  exact no_three_x_plus_one_two_cycle_S4 c hSr

end DenominatorObstructions

/-! ## §3. ALL-`K` Exact `1`-Circuit Rigidity & Mersenne-Minimum / Mersenne-Prime Obstructions -/

section OneCircuitObstructions

/-- Predicate: `c` is a nontrivial `1`-circuit of `3x + 1` (`K = a + 1 ≥ 2`: `a` ascending `v = 1`
steps followed by a single descending step `v = b ≥ 2`). -/
def IsOneCircuit {K : ℕ} (c : SyrOddCycleAny 3 1 K) (a b : ℕ) : Prop :=
  K = a + 1 ∧ 1 ≤ a ∧ 2 ≤ b ∧
    (∀ i : Fin K, i.1 < a → c.v i = 1) ∧
    (∀ h : a < K, c.v ⟨a, h⟩ = b)

/-- **THEOREM 5 (ALL-`K` Exact `1`-Circuit Linear & Modular-Inverse Law, ZERO Baker)**:
For EVERY nontrivial `1`-circuit `c` of `3x + 1` (`K = a + 1 ≥ 2, b ≥ 2`), there exists an odd
integer `w ≥ 1` with `c.x 0 = 2^(a + 1) * w - 1` such that:
1. `(2^(a + b) - 3^(a + 1)) * w = 2^(b - 1) - 1`;
2. `(3^(a + 1) * w) % 2^(b - 1) = 1` (uniquely determining `w = 3^{-K} mod 2^{b - 1}`);
3. `(2^(a + 1) - 1) * 2^(b - 1) < 3^(a + 1) ∧ 3^(a + 1) < 2^(a + 1) * 2^(b - 1)` (uniquely pinning `b` from `a`)! -/
theorem one_circuit_exact_linear_law {K a b : ℕ} {c : SyrOddCycleAny 3 1 K}
    (h1c : IsOneCircuit c a b) :
    ∃ w : ℕ, 1 ≤ w ∧ w % 2 = 1 ∧
      c.x ⟨0, c.hk⟩ + 1 = 2 ^ (a + 1) * w ∧
      3 ^ (a + 1) < 2 ^ (a + b) ∧
      (2 ^ (a + b) - 3 ^ (a + 1)) * w = 2 ^ (b - 1) - 1 ∧
      (3 ^ (a + 1) * w) % 2 ^ (b - 1) = 1 ∧
      (2 ^ (a + 1) - 1) * 2 ^ (b - 1) < 3 ^ (a + 1) ∧
      3 ^ (a + 1) < 2 ^ (a + 1) * 2 ^ (b - 1) := by
  rcases h1c with ⟨hKa, ha1, hb2, hv1, hvb⟩
  have hstep : ∀ i : Fin K, 3 * c.x i + 1 = 2 ^ c.v i * c.x (nextIdx c.hk i) := by
    intro i; exact_mod_cast c.hstep i
  have hclim : ∀ j : ℕ, ∀ hj : j ≤ a,
      2 ^ j * (c.x ⟨j, by omega⟩ + 1) = 3 ^ j * (c.x ⟨0, c.hk⟩ + 1) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      have hs := hstep ⟨j, by omega⟩
      have hvj : c.v ⟨j, by omega⟩ = 1 := hv1 ⟨j, by omega⟩ (by dsimp; omega)
      have hnxt : nextIdx c.hk ⟨j, by omega⟩ = ⟨j + 1, by omega⟩ := by
        ext; dsimp [nextIdx]; exact Nat.mod_eq_of_lt (by omega)
      rw [hvj, hnxt, pow_one] at hs
      have hplus : 2 * (c.x ⟨j + 1, by omega⟩ + 1) = 3 * (c.x ⟨j, by omega⟩ + 1) := by omega
      calc 2 ^ (j + 1) * (c.x ⟨j + 1, by omega⟩ + 1)
          = 2 ^ j * (2 * (c.x ⟨j + 1, by omega⟩ + 1)) := by rw [pow_succ]; ring
        _ = 2 ^ j * (3 * (c.x ⟨j, by omega⟩ + 1)) := by rw [hplus]
        _ = 3 * (2 ^ j * (c.x ⟨j, by omega⟩ + 1)) := by ring
        _ = 3 * (3 ^ j * (c.x ⟨0, c.hk⟩ + 1)) := by rw [hprev]
        _ = 3 ^ (j + 1) * (c.x ⟨0, c.hk⟩ + 1) := by rw [pow_succ']; ring
  have htop := hclim a (le_refl a)
  have hdrop := hstep ⟨a, by omega⟩
  have hnxt_a : nextIdx c.hk ⟨a, by omega⟩ = ⟨0, c.hk⟩ := by
    ext; dsimp [nextIdx]; rw [show a + 1 = K by omega, Nat.mod_self]
  rw [hvb (by omega), hnxt_a] at hdrop
  have h4dvd : 4 ∣ 2 ^ b := by
    have h4 : (2 : ℕ) ^ 2 = 4 := by decide
    rw [← h4]; exact Nat.pow_dvd_pow 2 hb2
  have hxa_mod4 : c.x ⟨a, by omega⟩ % 4 = 1 := by
    have : 4 ∣ 3 * c.x ⟨a, by omega⟩ + 1 := by
      rw [hdrop]; exact dvd_mul_of_dvd_left h4dvd _
    omega
  have h2dvd_top : 2 ^ (a + 1) ∣ 3 ^ a * (c.x ⟨0, c.hk⟩ + 1) := by
    rw [← htop]
    obtain ⟨t, ht⟩ : ∃ t, c.x ⟨a, by omega⟩ + 1 = 2 * t := ⟨(c.x ⟨a, by omega⟩ + 1) / 2, by omega⟩
    rw [ht, ← mul_assoc, ← pow_succ]; exact dvd_mul_right _ _
  have hcop : Nat.Coprime (2 ^ (a + 1)) (3 ^ a) :=
    (by decide : Nat.Coprime 2 3).pow (a + 1) a
  obtain ⟨w, hw_eq⟩ := hcop.dvd_of_dvd_mul_left h2dvd_top
  have hw_pos : 1 ≤ w := by
    by_contra hw0; have : w = 0 := by omega
    rw [this, mul_zero] at hw_eq; omega
  have hxa_eq : c.x ⟨a, by omega⟩ + 1 = 2 * 3 ^ a * w := by
    have h1 : 2 ^ a * (c.x ⟨a, by omega⟩ + 1) = 2 ^ a * (2 * 3 ^ a * w) := by
      calc 2 ^ a * (c.x ⟨a, by omega⟩ + 1) = 3 ^ a * (2 ^ (a + 1) * w) := by rw [htop, hw_eq]
        _ = 2 ^ a * (2 * 3 ^ a * w) := by rw [pow_succ]; ring
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) a) h1
  have hw_odd : w % 2 = 1 := by
    have h3a_odd : 3 ^ a % 2 = 1 := by
      have : 3 ^ a % 2 = (3 % 2) ^ a % 2 := Nat.pow_mod 3 a 2
      simpa using this
    have hmod4 : (2 * 3 ^ a * w) % 4 = 2 := by rw [← hxa_eq]; omega
    have : (2 * (3 ^ a * w)) % 4 = 2 := by rwa [mul_assoc] at hmod4
    have hprod_odd : (3 ^ a * w) % 2 = 1 := by omega
    rw [Nat.mul_mod, h3a_odd, one_mul, Nat.mod_mod] at hprod_odd
    exact hprod_odd
  have hmain2 : 2 * (3 ^ (a + 1) * w - 1) = 2 * (2 ^ (b - 1) * (2 ^ (a + 1) * w - 1)) := by
    have h2b_split : 2 ^ b = 2 * 2 ^ (b - 1) := by
      obtain ⟨k, hk⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
      rw [hk, Nat.add_sub_cancel, pow_succ']
    have h1 : 1 ≤ 3 ^ (a + 1) * w := Nat.mul_pos (pow_pos (by decide) _) hw_pos
    have h2 : 1 ≤ 2 ^ (a + 1) * w := Nat.mul_pos (pow_pos (by decide) _) hw_pos
    have h3 : 1 ≤ 2 * 3 ^ a * w := by omega
    have hlhs : 3 * c.x ⟨a, by omega⟩ + 1 = 2 * (3 ^ (a + 1) * w - 1) := by
      have hxae : c.x ⟨a, by omega⟩ = 2 * 3 ^ a * w - 1 := by omega
      rw [hxae]
      zify [h1, h3]; rw [pow_succ']; ring
    have hrhs : 2 ^ b * c.x ⟨0, c.hk⟩ = 2 * (2 ^ (b - 1) * (2 ^ (a + 1) * w - 1)) := by
      have hx0e : c.x ⟨0, c.hk⟩ = 2 ^ (a + 1) * w - 1 := by omega
      rw [hx0e, h2b_split]; ring
    rw [← hlhs, ← hrhs]; exact hdrop
  have hmain : 3 ^ (a + 1) * w - 1 = 2 ^ (b - 1) * (2 ^ (a + 1) * w - 1) :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hmain2
  have h3a_lt_2ab : 3 ^ (a + 1) < 2 ^ (a + b) := by
    have h2ab : 2 ^ (b - 1) * 2 ^ (a + 1) = 2 ^ (a + b) := by
      rw [← pow_add]; congr 1; omega
    have h1 : 1 ≤ 3 ^ (a + 1) * w := Nat.mul_pos (pow_pos (by decide : 0 < 3) _) hw_pos
    have h2 : 1 ≤ 2 ^ (a + 1) * w := Nat.mul_pos (pow_pos (by decide : 0 < 2) _) hw_pos
    have h3 : 1 ≤ 2 ^ (b - 1) := pow_pos (by decide : 0 < 2) _
    have hmul_lt : 3 ^ (a + 1) * w < 2 ^ (a + b) * w := by
      have hle_ab : 2 ^ (b - 1) ≤ 2 ^ (a + b) * w := by
        calc 2 ^ (b - 1) = 2 ^ (b - 1) * 1 := (mul_one _).symm
          _ ≤ 2 ^ (b - 1) * (2 ^ (a + 1) * w) := Nat.mul_le_mul_left _ h2
          _ = 2 ^ (a + b) * w := by rw [← mul_assoc, h2ab]
      have hsub_eq : 2 ^ (b - 1) * (2 ^ (a + 1) * w - 1) = 2 ^ (a + b) * w - 2 ^ (b - 1) := by
        have h2ab_z : (2 : ℤ) ^ (b - 1) * (2 : ℤ) ^ (a + 1) = (2 : ℤ) ^ (a + b) := by
          exact_mod_cast h2ab
        zify [h2, hle_ab]
        rw [← h2ab_z]; ring
      have hb_ge2 : 2 ≤ 2 ^ (b - 1) := by
        have h21 : (2 : ℕ) ^ 1 = 2 := by decide
        rw [← h21]; exact Nat.pow_le_pow_right (by decide) (by omega)
      omega
    exact Nat.lt_of_mul_lt_mul_right hmul_lt
  have hDw : (2 ^ (a + b) - 3 ^ (a + 1)) * w = 2 ^ (b - 1) - 1 := by
    have h2ab : 2 ^ (b - 1) * 2 ^ (a + 1) = 2 ^ (a + b) := by
      rw [← pow_add]; congr 1; omega
    have h1 : 1 ≤ 3 ^ (a + 1) * w := Nat.mul_pos (pow_pos (by decide : 0 < 3) _) hw_pos
    have h2 : 1 ≤ 2 ^ (a + 1) * w := Nat.mul_pos (pow_pos (by decide : 0 < 2) _) hw_pos
    have h3 : 1 ≤ 2 ^ (b - 1) := pow_pos (by decide : 0 < 2) _
    zify [le_of_lt h3a_lt_2ab, h3]
    zify [h1, h2] at hmain
    have h2ab_z : ((2 ^ (b - 1) : ℕ) : ℤ) * ((2 ^ (a + 1) : ℕ) : ℤ) = ((2 ^ (a + b) : ℕ) : ℤ) := by
      exact_mod_cast h2ab
    nlinarith [hmain, h2ab_z]
  have hmod1 : (3 ^ (a + 1) * w) % 2 ^ (b - 1) = 1 := by
    have h1 : 1 ≤ 3 ^ (a + 1) * w := Nat.mul_pos (pow_pos (by decide) _) hw_pos
    have heq : 3 ^ (a + 1) * w = 2 ^ (b - 1) * (2 ^ (a + 1) * w - 1) + 1 := by omega
    have hgt1 : 1 < 2 ^ (b - 1) := by
      have h21 : (2 : ℕ) ^ 1 = 2 := by decide
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 1 ≤ b - 1 by omega)
      omega
    rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hgt1]
  have hpin_lo : (2 ^ (a + 1) - 1) * 2 ^ (b - 1) < 3 ^ (a + 1) := by
    have hD_le : 2 ^ (a + b) - 3 ^ (a + 1) ≤ 2 ^ (b - 1) - 1 := by
      calc 2 ^ (a + b) - 3 ^ (a + 1) = (2 ^ (a + b) - 3 ^ (a + 1)) * 1 := (mul_one _).symm
        _ ≤ (2 ^ (a + b) - 3 ^ (a + 1)) * w := Nat.mul_le_mul_left _ hw_pos
        _ = 2 ^ (b - 1) - 1 := hDw
    have h2ab : 2 ^ (a + 1) * 2 ^ (b - 1) = 2 ^ (a + b) := by
      rw [← pow_add]; congr 1; omega
    have h1 : 1 ≤ 2 ^ (a + 1) := pow_pos (by decide : 0 < 2) _
    have h2 : 1 ≤ 2 ^ (b - 1) := pow_pos (by decide : 0 < 2) _
    zify [h1]
    zify [le_of_lt h3a_lt_2ab, h2] at hD_le
    have h2ab_z : ((2 ^ (a + 1) : ℕ) : ℤ) * ((2 ^ (b - 1) : ℕ) : ℤ) = ((2 ^ (a + b) : ℕ) : ℤ) := by
      exact_mod_cast h2ab
    nlinarith [hD_le, h2ab_z]
  have hpin_hi : 3 ^ (a + 1) < 2 ^ (a + 1) * 2 ^ (b - 1) := by
    have h2ab : 2 ^ (a + 1) * 2 ^ (b - 1) = 2 ^ (a + b) := by
      rw [← pow_add]; congr 1; omega
    rw [h2ab]; exact h3a_lt_2ab
  exact ⟨w, hw_pos, hw_odd, hw_eq, h3a_lt_2ab, hDw, hmod1, hpin_lo, hpin_hi⟩

/-- **THEOREM 6 (ALL-`K` Zero Mersenne-Minimum `1`-Circuits, ZERO Baker)**:
NO nontrivial `1`-circuit of `3x + 1` of ANY length `K = a + 1 ≥ 2` can have `x_0 = 2^K - 1` (`w = 1`)!
(By contrast, `3x - 1`'s `{5, 7}` IS a `w = 1` `1`-circuit with `x_0 = 2^2 + 1 = 5`!) -/
theorem no_one_circuit_mersenne_min_all_K {K a b : ℕ} {c : SyrOddCycleAny 3 1 K}
    (h1c : IsOneCircuit c a b) (hmin : c.x ⟨0, c.hk⟩ + 1 = 2 ^ (a + 1)) : False := by
  obtain ⟨w, _, _, hw_eq, hlt, hDw, _, _, _⟩ := one_circuit_exact_linear_law h1c
  have hw1 : w = 1 := by
    have : 2 ^ (a + 1) * w = 2 ^ (a + 1) * 1 := by rw [← hw_eq, hmin, mul_one]
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) _) this
  subst hw1
  rw [mul_one] at hDw
  rcases h1c with ⟨_, ha1, hb2, _, _⟩
  have h2ab : 2 ^ (a + b) = 2 ^ (b - 1) * 2 ^ (a + 1) := by rw [← pow_add]; congr 1; omega
  have heq : 3 ^ (a + 1) = 2 ^ (b - 1) * (2 ^ (a + 1) - 1) + 1 := by
    have h1 : 1 ≤ 2 ^ (a + 1) := pow_pos (by decide : 0 < 2) _
    have h2 : 1 ≤ 2 ^ (b - 1) := pow_pos (by decide : 0 < 2) _
    zify [h1]
    zify [le_of_lt hlt, h2] at hDw
    have h2ab_z : ((2 ^ (a + b) : ℕ) : ℤ) = ((2 ^ (b - 1) : ℕ) : ℤ) * ((2 ^ (a + 1) : ℕ) : ℤ) := by
      exact_mod_cast h2ab
    linarith
  have h3dvd : 3 ∣ 3 ^ (a + 1) := dvd_pow_self 3 (by omega)
  have hmod3 : (2 ^ (b - 1) * (2 ^ (a + 1) - 1) + 1) % 3 = 0 := by
    rw [← heq]; exact Nat.mod_eq_zero_of_dvd h3dvd
  have ha1_odd : (a + 1) % 2 = 1 := by
    by_contra hev
    have he0 : (a + 1) % 2 = 0 := by omega
    have h2a3 : 2 ^ (a + 1) % 3 = 1 := by rw [two_pow_mod_three]; simp [he0]
    have h1 : 1 ≤ 2 ^ (a + 1) := pow_pos (by decide : 0 < 2) _
    have hsub3 : (2 ^ (a + 1) - 1) % 3 = 0 := by omega
    rw [Nat.add_mod, Nat.mul_mod, hsub3, mul_zero, Nat.zero_mod, zero_add] at hmod3
    omega
  have hb1_odd : (b - 1) % 2 = 1 := by
    by_contra hev
    have he0 : (b - 1) % 2 = 0 := by omega
    have h2a3 : 2 ^ (a + 1) % 3 = 2 := by rw [two_pow_mod_three]; simp [ha1_odd]
    have h2b3 : 2 ^ (b - 1) % 3 = 1 := by rw [two_pow_mod_three]; simp [he0]
    have h1 : 1 ≤ 2 ^ (a + 1) := pow_pos (by decide : 0 < 2) _
    have hsub3 : (2 ^ (a + 1) - 1) % 3 = 1 := by omega
    rw [Nat.add_mod, Nat.mul_mod, h2b3, hsub3] at hmod3
    omega
  by_cases hb_eq2 : b = 2
  · subst hb_eq2
    have hD1 : 2 ^ (a + 2) = 3 ^ (a + 1) + 1 := by omega
    have ⟨hK1, _⟩ := (two_pow_sub_three_pow_eq_one_iff (by omega)).mp hD1
    omega
  · have hb4 : 4 ≤ b := by omega
    have h2b8 : 2 ^ (b - 1) % 8 = 0 := two_pow_mod_eight (by omega)
    have h3_8 : 3 ^ (a + 1) % 8 = 1 := by
      rw [heq, Nat.add_mod, Nat.mul_mod, h2b8, zero_mul, Nat.zero_mod, zero_add]
    rw [three_pow_mod_eight] at h3_8
    simp [ha1_odd] at h3_8

/-- **THEOREM 7 (ALL-`K` Zero Mersenne-Prime `1`-Circuits, ZERO Baker)**:
NO nontrivial `1`-circuit of `3x + 1` of ANY length `K = a + 1 ≥ 2` can have `2^(b - 1) - 1` PRIME
(ruling out ALL Mersenne-prime exponents `b - 1 ∈ {2, 3, 5, 7, 13, 17, 19, 31, 61, 89, 107, 127, ...}`
unconditionally for ALL `K ≥ 2`!)! -/
theorem no_one_circuit_mersenne_prime_all_K {K a b : ℕ} {c : SyrOddCycleAny 3 1 K}
    (h1c : IsOneCircuit c a b) (hprime : Nat.Prime (2 ^ (b - 1) - 1)) : False := by
  obtain ⟨w, _, _, hw_eq, hlt, hDw, _, _, _⟩ := one_circuit_exact_linear_law h1c
  rcases h1c with ⟨hKa, ha1, hb2, hv1, hvb⟩
  rcases hprime.eq_one_or_self_of_dvd (2 ^ (a + b) - 3 ^ (a + 1)) ⟨w, hDw.symm⟩ with hD1 | hDp
  · have h2eq : 2 ^ (a + b) = 3 ^ (a + 1) + 1 := by omega
    have ⟨hK1, _⟩ := (two_pow_sub_three_pow_eq_one_iff (by omega)).mp h2eq
    omega
  · have hw1 : w = 1 := by
      rw [hDp] at hDw
      exact Nat.eq_of_mul_eq_mul_left hprime.pos (hDw.trans (mul_one _).symm)
    rw [hw1, mul_one] at hw_eq
    exact no_one_circuit_mersenne_min_all_K ⟨hKa, ha1, hb2, hv1, hvb⟩ hw_eq

end OneCircuitObstructions

/-! ## §4. ALL-`K` Cyclotomic `PhiBlock d r m ∣ C(v)` Single-Defect Obstruction & `ℤ_{(2)}` Contrast -/

section CyclotomicSingleDefect

/-- Cyclotomic / geometric block factor `Φ_d(2^r, 3^m) := ∑_{t < d} (2^r)^t * (3^m)^(d - 1 - t)`
dividing `2^(d * r) - 3^(d * m)`. -/
def PhiBlock (d r m : ℕ) : ℕ :=
  ∑ t ∈ Finset.range d, (2 ^ r) ^ t * (3 ^ m) ^ (d - 1 - t)

private lemma phiBlock_mul_sub (d r m : ℕ) (_hd : 1 ≤ d) (hle : 3 ^ m ≤ 2 ^ r) :
    (2 ^ r - 3 ^ m) * PhiBlock d r m = 2 ^ (d * r) - 3 ^ (d * m) := by
  have hz : (((2 ^ r : ℕ) : ℤ) - ((3 ^ m : ℕ) : ℤ)) * ((PhiBlock d r m : ℕ) : ℤ) =
      ((2 ^ r : ℕ) : ℤ) ^ d - ((3 ^ m : ℕ) : ℤ) ^ d := by
    unfold PhiBlock; push_cast
    clear hle _hd
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
      have hshift : ∑ x ∈ Finset.range d, ((2 : ℤ) ^ r) ^ x * ((3 : ℤ) ^ m) ^ (d - x) =
          (3 : ℤ) ^ m * ∑ x ∈ Finset.range d, ((2 : ℤ) ^ r) ^ x * ((3 : ℤ) ^ m) ^ (d - 1 - x) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x hx
        have hxd : x < d := Finset.mem_range.mp hx
        have heq : d - x = (d - 1 - x) + 1 := by omega
        rw [heq, pow_succ']; ring
      rw [hshift, mul_add, ← mul_assoc, mul_comm ((2 : ℤ) ^ r - (3 : ℤ) ^ m) ((3 : ℤ) ^ m),
          mul_assoc, ih]
      ring
  have hpow_le : 3 ^ (d * m) ≤ 2 ^ (d * r) := by
    rw [mul_comm d m, mul_comm d r, pow_mul, pow_mul]
    exact Nat.pow_le_pow_left hle d
  have hz2 : (((2 ^ r : ℕ) : ℤ) ^ d) = ((2 ^ (d * r) : ℕ) : ℤ) := by
    rw [mul_comm d r, pow_mul]; push_cast; rfl
  have hz3 : (((3 ^ m : ℕ) : ℤ) ^ d) = ((3 ^ (d * m) : ℕ) : ℤ) := by
    rw [mul_comm d m, pow_mul]; push_cast; rfl
  rw [hz2, hz3] at hz
  zify [hle, hpow_le]; exact hz

private lemma phiBlock_ge_five {d r m : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r) (hm : 1 ≤ m) :
    5 ≤ PhiBlock d r m := by
  unfold PhiBlock
  have h01 : ({0, 1} : Finset ℕ) ⊆ Finset.range d := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_range]; omega
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun t => (2 ^ r) ^ t * (3 ^ m) ^ (d - 1 - t))
    h01 (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)] at hle
  have ht0 : 3 ≤ (2 ^ r) ^ 0 * (3 ^ m) ^ (d - 1 - 0) := by
    simp only [pow_zero, one_mul, Nat.sub_zero]
    calc 3 = 3 ^ 1 := (pow_one 3).symm
      _ ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hm
      _ = (3 ^ m) ^ 1 := (pow_one _).symm
      _ ≤ (3 ^ m) ^ (d - 1) := Nat.pow_le_pow_right (Nat.one_le_pow m 3 (by decide)) (by omega)
  have ht1 : 2 ≤ (2 ^ r) ^ 1 * (3 ^ m) ^ (d - 1 - 1) := by
    simp only [pow_one]
    calc 2 = 2 ^ 1 * 1 := by decide
      _ ≤ 2 ^ r * (3 ^ m) ^ (d - 1 - 1) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hr) (Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by decide)))
  omega

private lemma phiBlock_coprime_two {d r m : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) :
    Nat.Coprime (PhiBlock d r m) 2 := by
  have hodd : PhiBlock d r m % 2 = 1 := by
    unfold PhiBlock
    have hsplit : Finset.range d = insert 0 ((Finset.range d).erase 0) :=
      (Finset.insert_erase (Finset.mem_range.mpr hd)).symm
    rw [hsplit, Finset.sum_insert (Finset.notMem_erase 0 _)]
    have h0 : ((2 ^ r) ^ 0 * (3 ^ m) ^ (d - 1 - 0)) % 2 = 1 := by
      simp only [pow_zero, one_mul, Nat.sub_zero, ← pow_mul]
      have : 3 ^ (m * (d - 1)) % 2 = (3 % 2) ^ (m * (d - 1)) % 2 := Nat.pow_mod 3 _ 2
      simpa using this
    have hrest : 2 ∣ ∑ t ∈ (Finset.range d).erase 0, (2 ^ r) ^ t * (3 ^ m) ^ (d - 1 - t) := by
      apply Finset.dvd_sum; intro t ht
      have ht1 : 1 ≤ t := by have := (Finset.mem_erase.mp ht).1; omega
      have h2r : 2 ∣ 2 ^ r := dvd_pow_self 2 (by omega)
      exact dvd_mul_of_dvd_left (dvd_trans h2r (dvd_pow_self _ (by omega))) _
    omega
  rw [Nat.coprime_comm]; exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)

private lemma phiBlock_coprime_three {d r m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) :
    Nat.Coprime (PhiBlock d r m) 3 := by
  have hnot : ¬ 3 ∣ PhiBlock d r m := by
    unfold PhiBlock
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    have hprev : 3 ∣ ∑ t ∈ Finset.range k, (2 ^ r) ^ t * (3 ^ m) ^ (k - t) := by
      apply Finset.dvd_sum; intro t ht
      have htk : t < k := Finset.mem_range.mp ht
      have h3m : 3 ∣ 3 ^ m := dvd_pow_self 3 (by omega)
      exact dvd_mul_of_dvd_right (dvd_trans h3m (dvd_pow_self _ (by omega))) _
    intro hdvd
    have hlast : 3 ∣ (2 ^ r) ^ k := (Nat.dvd_add_right hprev).mp hdvd
    rw [← pow_mul] at hlast
    have h32 : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow hlast
    omega
  rw [Nat.coprime_comm]; exact Nat.prime_three.coprime_iff_not_dvd.mpr hnot

private lemma syrOddCycleAny_linear_step {K : ℕ} (c : SyrOddCycleAny 3 1 K) :
    ∀ n : ℕ, n ≤ K →
      2 ^ sSumAny c n * c.x ⟨n % K, Nat.mod_lt n c.hk⟩ =
      3 ^ n * c.x ⟨0, c.hk⟩ + ∑ j ∈ Finset.range n, 3 ^ (n - 1 - j) * 2 ^ sSumAny c j := by
  intro n
  induction n with
  | zero => intro _; simp [sSumAny]
  | succ n ih =>
    intro hn
    have hprev := ih (by omega)
    have hstep : 3 * c.x ⟨n % K, Nat.mod_lt n c.hk⟩ + 1 =
        2 ^ c.v ⟨n % K, Nat.mod_lt n c.hk⟩ * c.x (nextIdx c.hk ⟨n % K, Nat.mod_lt n c.hk⟩) := by
      exact_mod_cast c.hstep ⟨n % K, Nat.mod_lt n c.hk⟩
    have hnxt : nextIdx c.hk ⟨n % K, Nat.mod_lt n c.hk⟩ = ⟨(n + 1) % K, Nat.mod_lt (n + 1) c.hk⟩ := by
      ext; dsimp [nextIdx]; rw [Nat.mod_add_mod]
    rw [hnxt] at hstep
    have hS_succ : sSumAny c (n + 1) = sSumAny c n + c.v ⟨n % K, Nat.mod_lt n c.hk⟩ := by
      unfold sSumAny vSeqAny; rw [Finset.sum_range_succ]
    have hsum_succ : ∑ j ∈ Finset.range (n + 1), 3 ^ (n - j) * 2 ^ sSumAny c j =
        3 * (∑ j ∈ Finset.range n, 3 ^ (n - 1 - j) * 2 ^ sSumAny c j) + 2 ^ sSumAny c n := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
      congr 1; apply Finset.sum_congr rfl; intro j hj
      have hjn : j < n := Finset.mem_range.mp hj
      have : n - j = (n - 1 - j) + 1 := by omega
      rw [this, pow_succ']; ring
    rw [hS_succ, pow_add, mul_assoc, ← hstep, mul_add, mul_one]
    calc 2 ^ sSumAny c n * (3 * c.x ⟨n % K, Nat.mod_lt n c.hk⟩) + 2 ^ sSumAny c n
        = 3 * (2 ^ sSumAny c n * c.x ⟨n % K, Nat.mod_lt n c.hk⟩) + 2 ^ sSumAny c n := by ring
      _ = 3 * (3 ^ n * c.x ⟨0, c.hk⟩ + ∑ j ∈ Finset.range n, 3 ^ (n - 1 - j) * 2 ^ sSumAny c j) +
          2 ^ sSumAny c n := by rw [hprev]
      _ = 3 ^ (n + 1) * c.x ⟨0, c.hk⟩ +
          (3 * (∑ j ∈ Finset.range n, 3 ^ (n - 1 - j) * 2 ^ sSumAny c j) + 2 ^ sSumAny c n) := by
          rw [pow_succ']; ring
      _ = 3 ^ (n + 1) * c.x ⟨0, c.hk⟩ + ∑ j ∈ Finset.range (n + 1), 3 ^ (n + 1 - 1 - j) * 2 ^ sSumAny c j := by
          simp only [Nat.add_sub_cancel]; rw [hsum_succ]

/-- **Exact Linear Cycle Equation (`∀ K ≥ 1`)**:
`(2 ^ sSumAny c K - 3 ^ K) * c.x 0 = ∑_{j < K} 3^(K - 1 - j) * 2^(sSumAny c j)`. -/
theorem three_x_plus_one_exact_cycle_eq {K : ℕ} (c : SyrOddCycleAny 3 1 K) :
    (2 ^ sSumAny c K - 3 ^ K) * c.x ⟨0, c.hk⟩ =
    ∑ j ∈ Finset.range K, 3 ^ (K - 1 - j) * 2 ^ sSumAny c j := by
  have hlin := syrOddCycleAny_linear_step c K (le_refl K)
  have hmod : (⟨K % K, Nat.mod_lt K c.hk⟩ : Fin K) = ⟨0, c.hk⟩ := by ext; exact Nat.mod_self K
  rw [hmod] at hlin
  have hlt := three_x_plus_one_cycle_three_pow_lt c
  rw [Nat.sub_mul]
  omega

/-- **THEOREM 8 (ALL-`K` Cyclotomic Single-`±1`-Defect Almost-Periodic Cycle Obstruction)**:
For **EVERY** `d ≥ 2`, `m ≥ 1`, `r ≥ 1`, NO primitive `3x + 1` cycle of length `K = d * m` and
total halvings `S = d * r` can satisfy `sSumAny c (t * m + j) = t * r + sSumAny c j` at all
positions `(t, j) ≠ (t₀, j₀)` with a single `±1` defect at `(t₀, j₀)` — because the cyclotomic
block factor `PhiBlock d r m ≥ 5` (coprime to `6`) would have to divide `3^A * 2^B`! -/
theorem no_single_pm1_defect_periodic_cycle_all_K {d m r t₀ j₀ : ℕ}
    (hd : 2 ≤ d) (hm : 1 ≤ m) (hr : 1 ≤ r) (ht₀ : t₀ < d) (hj₀ : j₀ < m)
    (c : SyrOddCycleAny 3 1 (d * m)) (hS : sSumAny c (d * m) = d * r)
    (hper : ∀ t < d, ∀ j < m, (t ≠ t₀ ∨ j ≠ j₀) → sSumAny c (t * m + j) = t * r + sSumAny c j)
    (hdef : sSumAny c (t₀ * m + j₀) = t₀ * r + sSumAny c j₀ + 1 ∨
            sSumAny c (t₀ * m + j₀) + 1 = t₀ * r + sSumAny c j₀) : False := by
  have hlt := three_x_plus_one_cycle_three_pow_lt c
  rw [hS] at hlt
  have h3m_le : 3 ^ m ≤ 2 ^ r := by
    by_contra hgt
    have h1 : (2 ^ r) ^ d < (3 ^ m) ^ d := Nat.pow_lt_pow_left (by omega) (by omega)
    rw [← pow_mul, ← pow_mul, mul_comm r d, mul_comm m d] at h1
    omega
  have hphi_dvd_D : PhiBlock d r m ∣ 2 ^ (d * r) - 3 ^ (d * m) :=
    ⟨2 ^ r - 3 ^ m, (phiBlock_mul_sub d r m (by omega) h3m_le).symm.trans (mul_comm _ _)⟩
  have hcyc := three_x_plus_one_exact_cycle_eq c
  rw [hS] at hcyc
  have hphi_dvd_C : PhiBlock d r m ∣ ∑ k ∈ Finset.range (d * m), 3 ^ (d * m - 1 - k) * 2 ^ sSumAny c k := by
    rw [← hcyc]; exact dvd_mul_of_dvd_left hphi_dvd_D _
  -- Reindex ∑_{k < d*m} as ∑_{t < d} ∑_{j < m} and subtract C_per!
  have hreindex_gen : ∀ n : ℕ, ∀ f : ℕ → ℕ,
      ∑ k ∈ Finset.range (n * m), f k =
      ∑ t ∈ Finset.range n, ∑ j ∈ Finset.range m, f (t * m + j) := by
    intro n
    induction n with
    | zero => intro f; simp
    | succ n ih =>
      intro f
      rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]
  have hreindex := hreindex_gen d
  let C_per : ℕ := ∑ t ∈ Finset.range d, ∑ j ∈ Finset.range m,
    3 ^ (d * m - 1 - (t * m + j)) * 2 ^ (t * r + sSumAny c j)
  have hphi_dvd_Cper : PhiBlock d r m ∣ C_per := by
    have hswap : C_per = ∑ j ∈ Finset.range m, (3 ^ (m - 1 - j) * 2 ^ sSumAny c j) * PhiBlock d r m := by
      dsimp [C_per]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j hj
      have hjm : j < m := Finset.mem_range.mp hj
      unfold PhiBlock; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro t ht
      have htd : t < d := Finset.mem_range.mp ht
      have hexp : d * m - 1 - (t * m + j) = (m - 1 - j) + m * (d - 1 - t) := by
        have h1 : t * m + m ≤ d * m := by
          calc t * m + m = (t + 1) * m := by ring
            _ ≤ d * m := Nat.mul_le_mul_right m htd
        have h2 : (d - 1 - t) * m = d * m - m - t * m := by
          rw [Nat.sub_mul, Nat.sub_mul, one_mul]
        have h3 : m * (d - 1 - t) = (d - 1 - t) * m := mul_comm _ _
        omega
      rw [hexp, pow_add, pow_add, ← pow_mul, ← pow_mul, mul_comm r t]; ring
    rw [hswap]
    exact Finset.dvd_sum (fun j _ => dvd_mul_left _ _)
  let A : ℕ := d * m - 1 - (t₀ * m + j₀)
  let B : ℕ := min (sSumAny c (t₀ * m + j₀)) (t₀ * r + sSumAny c j₀)
  have hC_split :
      ((∑ k ∈ Finset.range (d * m), 3 ^ (d * m - 1 - k) * 2 ^ sSumAny c k : ℕ) : ℤ) - (C_per : ℤ) =
      ((3 ^ A : ℕ) : ℤ) * (((2 ^ sSumAny c (t₀ * m + j₀) : ℕ) : ℤ) - ((2 ^ (t₀ * r + sSumAny c j₀) : ℕ) : ℤ)) := by
    rw [hreindex (fun k => 3 ^ (d * m - 1 - k) * 2 ^ sSumAny c k)]
    dsimp [C_per]; push_cast
    rw [← Finset.sum_sub_distrib]
    have houter : ∀ t ∈ Finset.range d, t ≠ t₀ →
        (∑ j ∈ Finset.range m, (3 : ℤ) ^ (d * m - 1 - (t * m + j)) * (2 : ℤ) ^ sSumAny c (t * m + j)) -
        (∑ j ∈ Finset.range m, (3 : ℤ) ^ (d * m - 1 - (t * m + j)) * (2 : ℤ) ^ (t * r + sSumAny c j)) = 0 := by
      intro t ht hne
      rw [sub_eq_zero]
      apply Finset.sum_congr rfl; intro j hj
      rw [hper t (Finset.mem_range.mp ht) j (Finset.mem_range.mp hj) (Or.inl hne)]
    rw [Finset.sum_eq_single t₀ houter (fun h => absurd (Finset.mem_range.mpr ht₀) h)]
    rw [← Finset.sum_sub_distrib]
    have hinner : ∀ j ∈ Finset.range m, j ≠ j₀ →
        (3 : ℤ) ^ (d * m - 1 - (t₀ * m + j)) * (2 : ℤ) ^ sSumAny c (t₀ * m + j) -
        (3 : ℤ) ^ (d * m - 1 - (t₀ * m + j)) * (2 : ℤ) ^ (t₀ * r + sSumAny c j) = 0 := by
      intro j hj hne
      rw [sub_eq_zero, hper t₀ ht₀ j (Finset.mem_range.mp hj) (Or.inr hne)]
    rw [Finset.sum_eq_single j₀ hinner (fun h => absurd (Finset.mem_range.mpr hj₀) h)]
    dsimp [A]; ring
  have hphi_dvd_term : PhiBlock d r m ∣ 3 ^ A * 2 ^ B := by
    have hzdvd : ((PhiBlock d r m : ℕ) : ℤ) ∣
        ((3 ^ A : ℕ) : ℤ) * (((2 ^ sSumAny c (t₀ * m + j₀) : ℕ) : ℤ) - ((2 ^ (t₀ * r + sSumAny c j₀) : ℕ) : ℤ)) := by
      rw [← hC_split]
      exact dvd_sub (Int.natCast_dvd_natCast.mpr hphi_dvd_C) (Int.natCast_dvd_natCast.mpr hphi_dvd_Cper)
    rcases hdef with hplus | hminus
    · have hB_eq : B = t₀ * r + sSumAny c j₀ := by dsimp [B]; omega
      have hpow : (((2 ^ sSumAny c (t₀ * m + j₀) : ℕ) : ℤ) - ((2 ^ (t₀ * r + sSumAny c j₀) : ℕ) : ℤ)) =
          ((2 ^ B : ℕ) : ℤ) := by
        rw [hplus, hB_eq, pow_succ]; push_cast; ring
      rw [hpow] at hzdvd
      exact Int.natCast_dvd_natCast.mp (by simpa [Nat.cast_mul] using hzdvd)
    · have hB_eq : B = sSumAny c (t₀ * m + j₀) := by dsimp [B]; omega
      have hpow : (((2 ^ sSumAny c (t₀ * m + j₀) : ℕ) : ℤ) - ((2 ^ (t₀ * r + sSumAny c j₀) : ℕ) : ℤ)) =
          -((2 ^ B : ℕ) : ℤ) := by
        rw [← hminus, hB_eq, pow_succ]; push_cast; ring
      rw [hpow, mul_neg, dvd_neg] at hzdvd
      exact Int.natCast_dvd_natCast.mp (by simpa [Nat.cast_mul] using hzdvd)
  have hcop3 : Nat.Coprime (PhiBlock d r m) (3 ^ A) :=
    (phiBlock_coprime_three (by omega) hm).pow_right A
  have hcop2 : Nat.Coprime (PhiBlock d r m) (2 ^ B) :=
    (phiBlock_coprime_two (by omega) hr).pow_right B
  have hcop : Nat.Coprime (PhiBlock d r m) (3 ^ A * 2 ^ B) := hcop3.mul_right hcop2
  have hdvd1 : PhiBlock d r m ∣ 1 :=
    hcop.dvd_of_dvd_mul_left (show PhiBlock d r m ∣ (3 ^ A * 2 ^ B) * 1 by simpa using hphi_dvd_term)
  have hle1 : PhiBlock d r m ≤ 1 := Nat.le_of_dvd (by decide) hdvd1
  have hge5 : 5 ≤ PhiBlock d r m := phiBlock_ge_five hd hr hm
  omega

/-- **Falsification Contrast 3 (`ℤ_{(2)}` Rational Cycle Existence for Single-`+1`-Defect Words)**:
For `(d, m, r) = (2, 2, 4)` (`K = 4, S = 8`) with `v = [1, 3, 2, 2]` (`s = [0, 1, 4, 6]`, single `+1`
defect at `(t₀, j₀) = (1, 1)`!), the positive `ℤ_{(2)}` rationals `{157/175, 323/175, 143/175, 151/175}`
form a GENUINE `4`-step primitive `3x + 1` cycle with odd denominator `175` — proving Theorem 8
genuinely exploits `ℤ`-integrality (`25 ∤ 157`) rather than positivity or `2`-adic conditions alone! -/
theorem single_defect_rational_z2_cycle_exists :
    let x : Fin 4 → ℚ := fun i => match i.1 with
      | 0 => 157 / 175 | 1 => 323 / 175 | 2 => 143 / 175 | _ => 151 / 175
    let v : Fin 4 → ℕ := fun i => match i.1 with
      | 0 => 1 | 1 => 3 | 2 => 2 | _ => 2
    (∀ i : Fin 4, 0 < x i) ∧
    (∀ i : Fin 4, (x i).den % 2 = 1) ∧
    Function.Injective x ∧
    (∀ i : Fin 4, 3 * x i + 1 = (2 : ℚ) ^ (v i) * x (nextIdx (by decide) i)) := by
  refine ⟨fun i => by fin_cases i <;> norm_num,
          fun i => by fin_cases i <;> norm_num,
          fun i j h => by fin_cases i <;> fin_cases j <;> simp_all,
          fun i => by fin_cases i <;> norm_num [nextIdx]⟩

end CyclotomicSingleDefect

/-! ## §5. Master Capstone -/

/-- **MASTER CAPSTONE (Phase 25 Pillar 2: Pure-Theory ALL-`K` `3x + 1` Cycle Obstructions & Popcount Compactness)**:
Unifies all four falsification-verified non-sieve ALL-`K` `3x + 1` breakthroughs (ZERO Baker, ZERO `K_max`):
1. Binary Hamming-weight compactness equivalence + unconditional `popcount(x_min) ≥ 7` (`∀ K ≥ 1`, contrasted with `3x - 1` & `5x + 1`);
2. ALL-`K` denominator `D = 2^S - 3^K` mod `24` separation & `D ≠ p^e` (`∀ p ≡ 7 mod 24, ∀ e ≥ 1`);
3. ALL-`K` exact `1`-circuit rigidity + ZERO Mersenne-minimum (`w = 1`) and ZERO Mersenne-prime `1`-circuits (`∀ K ≥ 2`);
4. ALL-`K` cyclotomic `PhiBlock d r m ∣ C(v)` single-`±1`-defect obstruction (`∀ d ≥ 2, m ≥ 1, r ≥ 1`, contrasted with `157/175 ∈ ℤ_{(2)}`)! -/
theorem phase25_pillar2_all_K_three_x_plus_one_obstructions_master :
    ((∀ n : ℕ, 1 < n → n % 2 = 1 → ∃ S : ℕ, HasStoppingHalvings n S) ↔
      (∀ w : ℕ, 2 ≤ w → ∃ M : ℕ, ∀ n : ℕ, 1 < n → n % 2 = 1 → popcount n = w →
        ∃ S ≤ M, HasStoppingHalvings n S)) ∧
    (∀ K : ℕ, ∀ c : SyrOddCycleAny 3 1 K, (∃ i : Fin K, c.x i ≠ 1) →
      ∀ i_min : Fin K, (∀ j : Fin K, c.x i_min ≤ c.x j) → 7 ≤ popcount (c.x i_min)) ∧
    (∀ K p e : ℕ, 2 ≤ K → Nat.Prime p → p % 24 = 7 → 1 ≤ e →
      ∀ c : SyrOddCycleAny 3 1 K, 2 ^ sSumAny c K - 3 ^ K ≠ p ^ e) ∧
    (∀ K a b : ℕ, ∀ c : SyrOddCycleAny 3 1 K, IsOneCircuit c a b →
      Nat.Prime (2 ^ (b - 1) - 1) → False) ∧
    (∀ d m r t₀ j₀ : ℕ, 2 ≤ d → 1 ≤ m → 1 ≤ r → t₀ < d → j₀ < m →
      ∀ c : SyrOddCycleAny 3 1 (d * m), sSumAny c (d * m) = d * r →
      (∀ t < d, ∀ j < m, (t ≠ t₀ ∨ j ≠ j₀) → sSumAny c (t * m + j) = t * r + sSumAny c j) →
      (sSumAny c (t₀ * m + j₀) = t₀ * r + sSumAny c j₀ + 1 ∨
       sSumAny c (t₀ * m + j₀) + 1 = t₀ * r + sSumAny c j₀) → False) :=
  ⟨collatz_stopping_iff_uniform_popcount_bound,
   fun _ c hn _ hm => three_x_plus_one_cycle_min_popcount_ge_seven c hn hm,
   fun _ _ _ hK hp hp24 he c => three_x_plus_one_denom_ne_prime_pow_seven_mod_24 hK hp hp24 he c,
   fun _ _ _ _ h1c hp => no_one_circuit_mersenne_prime_all_K h1c hp,
   fun _ _ _ _ _ hd hm hr ht hj c hS hp hdf =>
     no_single_pm1_defect_periodic_cycle_all_K hd hm hr ht hj c hS hp hdf⟩

end ThreeXPlusOneAllKObstructionsAndPopcountCompactnessZeroPNT

end
