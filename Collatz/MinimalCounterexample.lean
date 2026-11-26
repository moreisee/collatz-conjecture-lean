module

public import Collatz.Core

import Mathlib.Tactic.Ring

/-!
# Minimal Counterexample Theory, Infinite-Family Coalescence, and Mod-`2^k` Barriers

Building on `Collatz.Core`, this file formalizes structural obstructions on any hypothetical
minimal counterexample `n*` to the Collatz conjecture, together with general `3`-adic coalescence
and the pure mod-`2^k` coalescence barrier:

1. **Coalescence closure**: `ReachesOne n ↔ ReachesOne (collatzStep n)` and
   `MinimalCounterexample.no_coalesce : 0 < m → m < n → compIter k n ≠ compIter j m`.
2. **Elementary CRT / inverse-tree exclusions**: `n* % 4 = 3`, `n* % 3 ≠ 2`, `n* % 9 ≠ 4`,
   restricting `n* % 9 ∈ {0, 1, 3, 6, 7}` (`5/9` classes; multiples of `3` have no odd preimages)
   and `n* % 36 ∈ {3, 7, 15, 19, 27}` (`5/36` classes).
3. **Trailing-1 runs & Fixed-Horizon Barrier**: exact formula
   `compIter j (2^K * u - 1) = 3^j * 2^(K - j) * u - 1` (`j ≤ K`), proving `2^k * q + (2^k - 1)`
   strictly increases across all `1 ≤ j ≤ k`.
4. **Infinite-Family Trailing-1 Run-Parity Coalescence Theorem**:
   `compIter (m + 2) (2^m * q - 1) = compIter (m + 1) (2^(m - 1) * q - 1)` whenever `m ≥ 1`,
   `q ≥ 1`, and `3^m * q % 4 = 1`, eliminating density `1/8` across all `v₂(n + 1) = m ≥ 2`
   strata in a single theorem and locking every minimal counterexample's initial run to
   `3^m * q % 4 = 3` (parity prefix `(1^m, 0, 1)`).
5. **Iterated Band Lock-In**: every odd iterate `y = compIter j n* < 2 * n* + 1` must exit its
   trailing-1 run with exact `v₂ = 1` (`3^r * u % 4 = 3`), and every iterate `y ≡ 5 [MOD 8]`
   must satisfy `4 * n* < y`.
6. **General `3`-adic Coalescence Lemma & Pure Mod-`2^k` Coalescence Barrier**:
   `3^(wordOddCount w) * m' + wordConst w = 2^w.length * compIter k n → compIter w.length m' = compIter k n`,
   and the unconditional no-go bound `2^k ≤ 2^w.length * 3^(k - wordOddCount w)` for `wordOddCount w ≤ k`.
-/

@[expose] public section

/-!
## 1. Coalescence Closure and Minimal Counterexamples
-/

/-- `n` is the minimal positive counterexample to the Collatz conjecture. -/
def MinimalCounterexample (n : ℕ) : Prop :=
  1 < n ∧ ¬ ReachesOne n ∧ ∀ m : ℕ, 0 < m → m < n → ReachesOne m

section CoalescenceClosure

theorem exists_minimalCounterexample (hfail : ¬ CollatzConjecture) :
    ∃ n : ℕ, MinimalCounterexample n := by
  rcases exists_minimal_counterexample hfail with ⟨n, hgt, _, hnr, hmin, _⟩
  exact ⟨n, hgt, hnr, hmin⟩

theorem reachesOne_collatzStep_of_reachesOne {n : ℕ} (h : ReachesOne n) :
    ReachesOne (collatzStep n) := by
  rcases h with ⟨k, hk⟩
  cases k with
  | zero =>
    have h1 : n = 1 := hk
    subst h1
    exact ⟨2, rfl⟩
  | succ k =>
    rw [collatzIter_succ] at hk
    exact ⟨k, hk⟩

theorem reachesOne_iff_reachesOne_collatzStep (n : ℕ) :
    ReachesOne n ↔ ReachesOne (collatzStep n) :=
  ⟨reachesOne_collatzStep_of_reachesOne, reachesOne_of_collatzStep⟩

theorem reachesOne_iff_reachesOne_collatzIter (k n : ℕ) :
    ReachesOne n ↔ ReachesOne (collatzIter k n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [collatzIter_succ]
    exact (reachesOne_iff_reachesOne_collatzStep n).trans (ih (collatzStep n))

theorem reachesOne_iff_reachesOne_compIter (k n : ℕ) :
    ReachesOne n ↔ ReachesOne (compIter k n) := by
  rw [← collatzIter_compIter k n]
  exact reachesOne_iff_reachesOne_collatzIter (k + compOddCount k n) n

theorem reachesOne_of_compIter_eq {n m k j : ℕ}
    (heq : compIter k n = compIter j m) (hm : ReachesOne m) : ReachesOne n := by
  rw [reachesOne_iff_reachesOne_compIter k n, heq, ← reachesOne_iff_reachesOne_compIter j m]
  exact hm

theorem compIter_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < compIter k n := by
  induction k generalizing n with
  | zero => exact hn
  | succ k ih =>
    rw [compIter_succ]
    exact ih (compStep_pos hn)

theorem MinimalCounterexample.pos {n : ℕ} (h : MinimalCounterexample n) : 0 < n := by
  have := h.1
  omega

theorem MinimalCounterexample.no_coalesce {n m k j : ℕ} (h : MinimalCounterexample n)
    (hm0 : 0 < m) (hmn : m < n) : compIter k n ≠ compIter j m := by
  intro heq
  exact h.2.1 (reachesOne_of_compIter_eq heq (h.2.2 m hm0 hmn))

theorem MinimalCounterexample.no_drop {n : ℕ} (h : MinimalCounterexample n) (k : ℕ) :
    n ≤ compIter k n := by
  by_contra hlt
  push Not at hlt
  exact h.no_coalesce (k := k) (j := 0) (compIter_pos h.pos k) hlt rfl

end CoalescenceClosure

/-!
## 2. Elementary Mod-4, Mod-9, and Mod-36 Exclusions
-/

section ElementaryModularExclusions

theorem MinimalCounterexample.odd {n : ℕ} (h : MinimalCounterexample n) : n % 2 = 1 := by
  by_contra hne
  have heven : n % 2 = 0 := by omega
  have hnd := h.no_drop 1
  rw [compIter_succ, compIter_zero, compStep_even heven] at hnd
  have := h.1
  omega

theorem MinimalCounterexample.mod_four {n : ℕ} (h : MinimalCounterexample n) : n % 4 = 3 := by
  have hodd := h.odd
  by_contra hne
  have h1 : n % 4 = 1 := by omega
  have hstep1 : compStep n = (3 * n + 1) / 2 := compStep_odd hodd
  have hstep1_even : compStep n % 2 = 0 := by omega
  have hnd := h.no_drop 2
  rw [compIter_succ, compIter_succ, compIter_zero, compStep_even hstep1_even, hstep1] at hnd
  have := h.1
  omega

theorem MinimalCounterexample.ge_three {n : ℕ} (h : MinimalCounterexample n) : 3 ≤ n := by
  have h4 := h.mod_four
  omega

theorem MinimalCounterexample.mod_three_ne_two {n : ℕ} (h : MinimalCounterexample n) :
    n % 3 ≠ 2 := by
  intro h2
  let q := n / 3
  have hn : n = 3 * q + 2 := by omega
  let m := 2 * q + 1
  have hm0 : 0 < m := by omega
  have hmn : m < n := by omega
  have hstep : compIter 0 n = compIter 1 m := by
    rw [compIter_zero, compIter_succ, compIter_zero, compStep_odd (by omega)]
    omega
  exact h.no_coalesce hm0 hmn hstep

theorem MinimalCounterexample.mod_nine_ne_four {n : ℕ} (h : MinimalCounterexample n) :
    n % 9 ≠ 4 := by
  intro h4
  let q := n / 9
  have hn : n = 9 * q + 4 := by omega
  let m := 8 * q + 3
  have hm0 : 0 < m := by omega
  have hmn : m < n := by omega
  have h1 : compStep m = 12 * q + 5 := by
    rw [compStep_odd (by omega)]; omega
  have h2 : compStep (12 * q + 5) = 18 * q + 8 := by
    rw [compStep_odd (by omega)]; omega
  have h3 : compStep (18 * q + 8) = 9 * q + 4 := by
    rw [compStep_even (by omega)]; omega
  have hcoal : compIter 0 n = compIter 3 m := by
    rw [compIter_zero, compIter_succ, compIter_succ, compIter_succ, compIter_zero, h1, h2, h3]
    exact hn
  exact h.no_coalesce hm0 hmn hcoal

/-- Modulo `9`, every minimal counterexample lies in `{0, 1, 3, 6, 7}` (`5/9` of residues;
multiples of `3` have no odd preimages in the inverse Collatz tree). -/
theorem MinimalCounterexample.mod_nine_cases {n : ℕ} (h : MinimalCounterexample n) :
    n % 9 = 0 ∨ n % 9 = 1 ∨ n % 9 = 3 ∨ n % 9 = 6 ∨ n % 9 = 7 := by
  have h3 := h.mod_three_ne_two
  have h9 := h.mod_nine_ne_four
  omega

/-- Modulo `36`, every minimal counterexample lies in `{3, 7, 15, 19, 27}` (`5/36` of residues). -/
theorem MinimalCounterexample.mod_36_cases {n : ℕ} (h : MinimalCounterexample n) :
    n % 36 = 3 ∨ n % 36 = 7 ∨ n % 36 = 15 ∨ n % 36 = 19 ∨ n % 36 = 27 := by
  have h4 := h.mod_four
  rcases h.mod_nine_cases with h9 | h9 | h9 | h9 | h9 <;> omega

end ElementaryModularExclusions

/-!
## 3. Trailing-1 Runs, Fixed-Horizon Barrier, and Infinite-Family Coalescence
-/

section TrailingOnesAndCoalescence

private theorem three_pow_mod_two (k : ℕ) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

/-- Exact trajectory of an integer ending in at least `K` trailing `1`-bits in binary:
`compIter j (2^K * u - 1) = 3^j * 2^(K - j) * u - 1` for all `j ≤ K` and `u > 0`. -/
theorem compIter_pow_two_sub_one (K u j : ℕ) (hu : 0 < u) (hj : j ≤ K) :
    compIter j (2 ^ K * u - 1) = 3 ^ j * 2 ^ (K - j) * u - 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hjK : j ≤ K := Nat.le_of_succ_le hj
    rw [compIter_succ', ih hjK]
    have hsub : K - j = (K - (j + 1)) + 1 := by omega
    have hpow2 : 0 < 2 ^ (K - (j + 1)) := Nat.two_pow_pos _
    have hpow3 : 0 < 3 ^ j := Nat.pow_pos (by decide)
    have hpos_prod : 1 ≤ 3 ^ j * 2 ^ (K - (j + 1)) * u :=
      Nat.mul_pos (Nat.mul_pos hpow3 hpow2) hu
    have hrew : 3 ^ j * 2 ^ (K - j) * u = 2 * (3 ^ j * 2 ^ (K - (j + 1)) * u) := by
      rw [hsub, pow_succ]
      ring
    have hodd : (3 ^ j * 2 ^ (K - j) * u - 1) % 2 = 1 := by
      rw [hrew]; omega
    rw [compStep_odd hodd, hrew]
    have hnext : 3 ^ (j + 1) * 2 ^ (K - (j + 1)) * u =
        3 * (3 ^ j * 2 ^ (K - (j + 1)) * u) := by
      rw [pow_succ]; ring
    rw [hnext]
    omega

/-- **Fixed-Horizon Barrier** (general residue class form): for every `k ≥ 1` and `q ≥ 0`,
`2^k * q + (2^k - 1)` strictly increases at every compressed step `1 ≤ j ≤ k`, so no fixed
horizon `k` eliminates all residue classes mod `2^k`. -/
theorem compIter_pow_two_sub_one_gt (k q j : ℕ) (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    2 ^ k * q + (2 ^ k - 1) < compIter j (2 ^ k * q + (2 ^ k - 1)) := by
  have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hrewrite : 2 ^ k * q + (2 ^ k - 1) = 2 ^ k * (q + 1) - 1 := by
    have : 2 ^ k * (q + 1) = 2 ^ k * q + 2 ^ k := by ring
    omega
  rw [hrewrite, compIter_pow_two_sub_one k (q + 1) j (Nat.succ_pos q) hjk]
  have hpow_lt : 2 ^ j < 3 ^ j := Nat.pow_lt_pow_left (by decide) (by omega)
  have hfac_pos : 0 < 2 ^ (k - j) * (q + 1) :=
    Nat.mul_pos (Nat.two_pow_pos _) (Nat.succ_pos q)
  have hmul_lt : 2 ^ j * (2 ^ (k - j) * (q + 1)) < 3 ^ j * (2 ^ (k - j) * (q + 1)) :=
    Nat.mul_lt_mul_of_pos_right hpow_lt hfac_pos
  have hleft : 2 ^ j * (2 ^ (k - j) * (q + 1)) = 2 ^ k * (q + 1) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hjk]
  have hright : 3 ^ j * (2 ^ (k - j) * (q + 1)) = 3 ^ j * 2 ^ (k - j) * (q + 1) := by ring
  rw [hleft, hright] at hmul_lt
  have hge1 : 1 ≤ 2 ^ k * (q + 1) := Nat.mul_pos (Nat.two_pow_pos _) (Nat.succ_pos q)
  omega

/-- **Infinite-Family Trailing-1 Run-Parity Coalescence Theorem**:
for every `m ≥ 1` and `q ≥ 1` with `3^m * q ≡ 1 [MOD 4]` (meaning the initial run of `m` odd
steps is followed by at least two even steps), `2^m * q - 1` coalesces into its strictly smaller
predecessor `2^(m - 1) * q - 1` (`m + 2` steps vs `m + 1` steps). -/
theorem compIter_trailing_ones_coalesce (m q : ℕ) (hm : 1 ≤ m) (hq : 1 ≤ q)
    (hmod : 3 ^ m * q % 4 = 1) :
    compIter (m + 2) (2 ^ m * q - 1) = compIter (m + 1) (2 ^ (m - 1) * q - 1) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hsub : m' + 1 - 1 = m' := by omega
  rw [hsub]
  -- Left-hand side: m' + 1 odd steps followed by 2 even steps
  have hlhs_m : compIter (m' + 1) (2 ^ (m' + 1) * q - 1) = 3 ^ (m' + 1) * q - 1 := by
    simpa using compIter_pow_two_sub_one (m' + 1) q (m' + 1) hq (le_refl _)
  have h3pow_pos : 1 ≤ 3 ^ (m' + 1) * q := Nat.mul_pos (Nat.pow_pos (by decide)) hq
  have hlhs_step1 : compStep (3 ^ (m' + 1) * q - 1) = (3 ^ (m' + 1) * q - 1) / 2 :=
    compStep_even (by omega)
  have hlhs_step2 : compStep ((3 ^ (m' + 1) * q - 1) / 2) = (3 ^ (m' + 1) * q - 1) / 4 := by
    rw [compStep_even (by omega)]
    omega
  have hlhs : compIter (m' + 1 + 2) (2 ^ (m' + 1) * q - 1) = (3 ^ (m' + 1) * q - 1) / 4 := by
    rw [show m' + 1 + 2 = 2 + (m' + 1) by omega, compIter_add, hlhs_m,
      compIter_succ, compIter_succ, compIter_zero, hlhs_step1, hlhs_step2]
  -- Right-hand side: m' odd steps, then 1 even step, then 1 odd step
  have hrhs_m : compIter m' (2 ^ m' * q - 1) = 3 ^ m' * q - 1 := by
    simpa using compIter_pow_two_sub_one m' q m' hq (le_refl _)
  have hpow_succ : 3 ^ (m' + 1) * q = 3 * (3 ^ m' * q) := by
    rw [pow_succ]; ring
  have h3m'_pos : 1 ≤ 3 ^ m' * q := Nat.mul_pos (Nat.pow_pos (by decide)) hq
  have hmod' : 3 ^ m' * q % 4 = 3 := by omega
  have hrhs_step1 : compStep (3 ^ m' * q - 1) = (3 ^ m' * q - 1) / 2 :=
    compStep_even (by omega)
  have hrhs_step2 : compStep ((3 ^ m' * q - 1) / 2) = (3 ^ (m' + 1) * q - 1) / 4 := by
    rw [compStep_odd (by omega), hpow_succ]
    omega
  have hrhs : compIter (m' + 1 + 1) (2 ^ m' * q - 1) = (3 ^ (m' + 1) * q - 1) / 4 := by
    rw [show m' + 1 + 1 = 2 + m' by omega, compIter_add, hrhs_m,
      compIter_succ, compIter_succ, compIter_zero, hrhs_step1, hrhs_step2]
  rw [hlhs, hrhs]

/-- Every minimal counterexample `n*` with `n* + 1 = 2^m * q` (`q` odd) satisfies `m ≥ 2` and
`3^m * q ≡ 3 [MOD 4]`: its initial run of `m` odd steps is followed by **exact** `v₂ = 1`
(parity prefix `(1^m, 0, 1)`), eliminating density `1/8` across all `v₂(n + 1) = m ≥ 2` strata. -/
theorem MinimalCounterexample.trailing_ones_mod_four {n m q : ℕ}
    (h : MinimalCounterexample n) (hdecomp : n + 1 = 2 ^ m * q) (hq_odd : q % 2 = 1) :
    2 ≤ m ∧ 3 ^ m * q % 4 = 3 := by
  have h4 := h.mod_four
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have hm_le : m = 0 ∨ m = 1 := by omega
    rcases hm_le with rfl | rfl
    · simp at hdecomp; omega
    · simp at hdecomp; omega
  refine ⟨hm2, ?_⟩
  have h3odd : 3 ^ m % 2 = 1 := three_pow_mod_two m
  have hprod_odd : (3 ^ m * q) % 2 = 1 := by
    rw [Nat.mul_mod, h3odd, hq_odd]
  by_contra hne3
  have hmod1 : 3 ^ m * q % 4 = 1 := by omega
  have hq1 : 1 ≤ q := by omega
  have hn_eq : n = 2 ^ m * q - 1 := by omega
  let m' := 2 ^ (m - 1) * q - 1
  have h2m1_ge2 : 2 ≤ 2 ^ (m - 1) := by
    have : 1 ≤ m - 1 := by omega
    calc
      2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by decide) this
  have hm'_pos : 0 < m' := by
    have : 2 ≤ 2 ^ (m - 1) * q := by
      calc
        2 ≤ 2 ^ (m - 1) := h2m1_ge2
        _ ≤ 2 ^ (m - 1) * q := Nat.le_mul_of_pos_right _ hq1
    omega
  have h2m_split : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  have hm'_lt : m' < n := by
    have : 2 ^ m * q = 2 * (2 ^ (m - 1) * q) := by rw [h2m_split]; ring
    omega
  have hcoal : compIter (m + 2) n = compIter (m + 1) m' := by
    rw [hn_eq]
    exact compIter_trailing_ones_coalesce m q (by omega) hq1 hmod1
  exact h.no_coalesce hm'_pos hm'_lt hcoal

/-- **Iterated Band Lock-In Theorem**: for every `j` such that `y = compIter j n*` is odd and lies
in the band `[n*, 2 * n*]`, writing `y + 1 = 2^r * u` (`r ≥ 1`, `u` odd), we must have
`3^r * u % 4 = 3` (its trailing-1 run is followed by exact `v₂ = 1`). -/
theorem MinimalCounterexample.band_lock_in {n j r u : ℕ}
    (h : MinimalCounterexample n) (hband : compIter j n < 2 * n + 1)
    (hdecomp : compIter j n + 1 = 2 ^ r * u) (hr : 1 ≤ r) (hu_odd : u % 2 = 1) :
    3 ^ r * u % 4 = 3 := by
  have h3odd : 3 ^ r % 2 = 1 := three_pow_mod_two r
  have hprod_odd : (3 ^ r * u) % 2 = 1 := by
    rw [Nat.mul_mod, h3odd, hu_odd]
  by_contra hne3
  have hmod1 : 3 ^ r * u % 4 = 1 := by omega
  have hu1 : 1 ≤ u := by omega
  have hy_ge_n : n ≤ compIter j n := h.no_drop j
  have hn3 : 3 ≤ n := h.ge_three
  have hy_eq : compIter j n = 2 ^ r * u - 1 := by omega
  have h2r_split : 2 ^ r * u = 2 * (2 ^ (r - 1) * u) := by
    have : 2 ^ r = 2 * 2 ^ (r - 1) := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
    rw [this]; ring
  let y' := 2 ^ (r - 1) * u - 1
  have hy'_pos : 0 < y' := by omega
  have hy'_lt : y' < n := by omega
  have hcoal : compIter (r + 2 + j) n = compIter (r + 1) y' := by
    rw [compIter_add, hy_eq]
    exact compIter_trailing_ones_coalesce r u hr hu1 hmod1
  exact h.no_coalesce hy'_pos hy'_lt hcoal

/-- **`4n*`-Band Exclusion for `5 mod 8`**: no iterate `y = compIter j n*` of a minimal
counterexample satisfying `y ≡ 5 [MOD 8]` can satisfy `y ≤ 4 * n*` (via `T³(8t + 5) = T(2t + 1)`). -/
theorem MinimalCounterexample.mod_eight_five_gt_four_mul {n j : ℕ}
    (h : MinimalCounterexample n) (h5 : compIter j n % 8 = 5) :
    4 * n < compIter j n := by
  by_contra hle
  push Not at hle
  let t := compIter j n / 8
  have hy : compIter j n = 8 * t + 5 := by omega
  let m := 2 * t + 1
  have hm0 : 0 < m := by omega
  have hmn : m < n := by omega
  have hstep1 : compStep (8 * t + 5) = 12 * t + 8 := by
    rw [compStep_odd (by omega)]; omega
  have hstep2 : compStep (12 * t + 8) = 6 * t + 4 := by
    rw [compStep_even (by omega)]; omega
  have hstep3 : compStep (6 * t + 4) = 3 * t + 2 := by
    rw [compStep_even (by omega)]; omega
  have hm_step : compStep m = 3 * t + 2 := by
    rw [compStep_odd (by omega)]; omega
  have hcoal : compIter (3 + j) n = compIter 1 m := by
    rw [compIter_add, hy, compIter_succ, compIter_succ, compIter_succ, compIter_zero,
      hstep1, hstep2, hstep3, compIter_succ, compIter_zero, hm_step]
  exact h.no_coalesce hm0 hmn hcoal

end TrailingOnesAndCoalescence

/-!
## 4. General `3`-adic Coalescence Lemma and Pure Mod-`2^k` Coalescence Barrier
-/

/-- Odd-step count of a binary parity word `w : List Bool` (`true` = odd step, `false` = even step). -/
def wordOddCount : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + wordOddCount bs

/-- Affine additive constant `c(w)` of a binary parity word `w : List Bool` matching `compConst`. -/
def wordConst : List Bool → ℕ
  | [] => 0
  | b :: bs =>
    if b then 3 ^ wordOddCount bs + 2 * wordConst bs
    else 2 * wordConst bs

section GeneralThreeAdicCoalescence

theorem wordOddCount_le_length (w : List Bool) : wordOddCount w ≤ w.length := by
  induction w with
  | nil => exact le_rfl
  | cons b bs ih =>
    simp only [wordOddCount, List.length_cons]
    cases b <;> simp <;> omega

/-- **Constructive Parity-Word Inverse Theorem**:
if `3^(wordOddCount w) * m + wordConst w = 2^w.length * y`, then `compIter w.length m = y`
(with `m` automatically realizing the exact parity word `w`). -/
theorem compIter_eq_of_word_eq (w : List Bool) (m y : ℕ)
    (heq : 3 ^ wordOddCount w * m + wordConst w = 2 ^ w.length * y) :
    compIter w.length m = y := by
  induction w generalizing m with
  | nil =>
    simp only [wordOddCount, wordConst, List.length_nil, pow_zero, one_mul, add_zero] at heq
    exact heq
  | cons b bs ih =>
    simp only [List.length_cons, compIter_succ]
    simp only [List.length_cons] at heq
    have h3odd : 3 ^ wordOddCount bs % 2 = 1 := three_pow_mod_two _
    cases b with
    | false =>
      simp only [wordOddCount, wordConst, Bool.false_eq_true, ↓reduceIte, zero_add] at heq
      have hpow2 : 2 ^ (bs.length + 1) * y = 2 * (2 ^ bs.length * y) := by
        rw [pow_succ']; ring
      rw [hpow2] at heq
      have hm_even : m % 2 = 0 := by
        have hmod2 : (3 ^ wordOddCount bs * m) % 2 = 0 := by omega
        rw [Nat.mul_mod, h3odd] at hmod2
        omega
      have hstep : 2 * compStep m = m := by
        rw [compStep_even hm_even]; omega
      apply ih (compStep m)
      have h2 : 2 * (3 ^ wordOddCount bs * compStep m + wordConst bs) = 2 * (2 ^ bs.length * y) := by
        calc
          2 * (3 ^ wordOddCount bs * compStep m + wordConst bs)
              = 3 ^ wordOddCount bs * (2 * compStep m) + 2 * wordConst bs := by ring
          _ = 3 ^ wordOddCount bs * m + 2 * wordConst bs := by rw [hstep]
          _ = 2 * (2 ^ bs.length * y) := heq
      omega
    | true =>
      simp only [wordOddCount, wordConst, ↓reduceIte] at heq
      have hpow2 : 2 ^ (bs.length + 1) * y = 2 * (2 ^ bs.length * y) := by
        rw [pow_succ']; ring
      have hrew : 3 ^ (1 + wordOddCount bs) * m + (3 ^ wordOddCount bs + 2 * wordConst bs) =
          3 ^ wordOddCount bs * (3 * m + 1) + 2 * wordConst bs := by
        rw [pow_add, pow_one]; ring
      rw [hpow2, hrew] at heq
      have hm_odd : m % 2 = 1 := by
        have hmod2 : (3 ^ wordOddCount bs * (3 * m + 1)) % 2 = 0 := by omega
        rw [Nat.mul_mod, h3odd] at hmod2
        omega
      have hstep : 2 * compStep m = 3 * m + 1 := by
        rw [compStep_odd hm_odd]; omega
      apply ih (compStep m)
      have h2 : 2 * (3 ^ wordOddCount bs * compStep m + wordConst bs) = 2 * (2 ^ bs.length * y) := by
        calc
          2 * (3 ^ wordOddCount bs * compStep m + wordConst bs)
              = 3 ^ wordOddCount bs * (2 * compStep m) + 2 * wordConst bs := by ring
          _ = 3 ^ wordOddCount bs * (3 * m + 1) + 2 * wordConst bs := by rw [hstep]
          _ = 2 * (2 ^ bs.length * y) := heq
      omega

/-- **General `3`-adic Coalescence Lemma**: if `m'` solves the backward affine equation
`3^(wordOddCount w) * m' + wordConst w = 2^w.length * compIter k n`, then `m'` coalesces with `n`. -/
theorem coalesce_of_word_eq {k n m' : ℕ} (w : List Bool)
    (heq : 3 ^ wordOddCount w * m' + wordConst w = 2 ^ w.length * compIter k n) :
    compIter w.length m' = compIter k n :=
  compIter_eq_of_word_eq w m' (compIter k n) heq

/-- **General `3`-adic Divisibility Coalescence Criterion for Minimal Counterexamples**:
if `wordConst w ≤ 2^w.length * compIter k n`, `3^(wordOddCount w) ∣ (2^w.length * compIter k n - wordConst w)`,
and the resulting quotient `m' = (2^w.length * compIter k n - wordConst w) / 3^(wordOddCount w)`
satisfies `0 < m' < n`, then `n` cannot be a minimal counterexample. -/
theorem MinimalCounterexample.no_word_coalesce {k n : ℕ} (h : MinimalCounterexample n)
    (w : List Bool)
    (hle : wordConst w ≤ 2 ^ w.length * compIter k n)
    (hdvd : 3 ^ wordOddCount w ∣ 2 ^ w.length * compIter k n - wordConst w)
    (hpos : 0 < (2 ^ w.length * compIter k n - wordConst w) / 3 ^ wordOddCount w)
    (hlt : (2 ^ w.length * compIter k n - wordConst w) / 3 ^ wordOddCount w < n) :
    False := by
  let m' := (2 ^ w.length * compIter k n - wordConst w) / 3 ^ wordOddCount w
  have hmul : 3 ^ wordOddCount w * m' = 2 ^ w.length * compIter k n - wordConst w :=
    Nat.mul_div_cancel' hdvd
  have heq : 3 ^ wordOddCount w * m' + wordConst w = 2 ^ w.length * compIter k n := by omega
  exact h.no_coalesce hpos hlt (coalesce_of_word_eq w heq).symm

/-- **Pure Mod-`2^k` Coalescence Barrier (Unconditional No-Go Theorem)**:
against the all-odd parity vector `(1^k)` (residue class `n ≡ -1 [MOD 2^k]`), NO purely mod-`2^k`
affine coalescence rule (`wordOddCount w ≤ k`) can achieve relative slope `< 1`:
the slope `(3^(k - m_w) / 2^(k - r)) = (2^r * 3^(k - m_w)) / 2^k` is ALWAYS `≥ 1`, with equality
iff `wordOddCount w = w.length = k` (i.e., `w = (1^k)` and `m' = n` itself). -/
theorem pure_mod_pow_two_coalesce_barrier (k : ℕ) (w : List Bool) (hm : wordOddCount w ≤ k) :
    2 ^ k ≤ 2 ^ w.length * 3 ^ (k - wordOddCount w) := by
  have h1 : 2 ^ wordOddCount w ≤ 2 ^ w.length :=
    Nat.pow_le_pow_right (by decide) (wordOddCount_le_length w)
  have h2 : 2 ^ (k - wordOddCount w) ≤ 3 ^ (k - wordOddCount w) :=
    Nat.pow_le_pow_left (by decide) _
  calc
    2 ^ k = 2 ^ wordOddCount w * 2 ^ (k - wordOddCount w) := by
      rw [← pow_add, Nat.add_sub_of_le hm]
    _ ≤ 2 ^ w.length * 3 ^ (k - wordOddCount w) := Nat.mul_le_mul h1 h2

end GeneralThreeAdicCoalescence

end
