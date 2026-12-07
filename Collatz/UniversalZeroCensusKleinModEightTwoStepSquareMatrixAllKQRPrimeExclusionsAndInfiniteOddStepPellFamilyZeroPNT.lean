module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Zify

@[expose] public section

namespace UniversalZeroCensusKleinModEightAllKQRAndInfiniteOddStepPell

/-!
# Phase 25 Pillar 2 — Wave 39 (`100%` ZERO-CENSUS Pure `ℕ / ℤ / ℚ` Algebraic Number Theory):
# Complete Klein `(ℤ/8ℤ)^×` Mod-8 `2`-Step Square Classification (`q x ± 1`, ZERO Primality!),
# Universal All-`k` / All-`q` Quadratic-Reciprocity Prime-Factor Exclusions (`[MB2B]` + Twins),
# & Complete All-`t ≥ 0` Odd-Step `(2t + 1)`-Step `3x + 1` Square Parity Dichotomy + Infinite Pell Family!

## 100% Pure-Theory Standalone Architecture (`0` Census, `0` `Collatz/` Deps, `0` `ℝ`, `0` Baker/PNT/Sieves)
- **§1. Klein `(ℤ/8ℤ)^×` Subgroup Prime-Factor Extraction & Complete `8`-Class `2`-Step Square Matrix**
  (`universal_zero_census_complete_klein_mod8_all_q_two_step_square_matrix`):
  Drops the primality hypothesis of Report `MB` `[MB2A]` completely and classifies ALL `8` classes of
  `(ℤ/8ℤ)^× × {+1, -1}` across ALL odd `q ≥ 3` (prime OR composite!) and ALL `v_1 ≥ 1`:
  - **`q x + 1`, `q ≡ 1 (mod 8)` (`q ≥ 9`)**: `v_0 = 1, v_1 = 1` forced mod `4` ⇒ `ZERO` solutions!
  - **`q x + 1`, `q ≡ 3 (mod 8)` (`q ≥ 3`)**: index-2 subgroup `{1, 7}` extracts `r ∣ q` with `(2/r) = -1`
    (killing ALL odd `v_1`), and difference of squares kills ALL even `v_1` ⇒ `(q, y_0, y_2) = (3, 1, 1)` UNIQUE!
  - **`q x - 1`, `q ≡ 3 (mod 4)` (`q ≡ 3, 7 mod 8`, `50%` of all odd `q`)**: index-2 subgroup `{1, 5}`
    extracts `r ∣ q` with `(-1/r) = -1` (killing ALL even `v_1`), and difference of squares kills ALL odd `v_1`
    ⇒ `(q, y_0, y_2) = (3, 1, 1)` UNIQUE!
  - **`q x - 1`, `q ≡ 5 (mod 8)` (`25%` of all odd `q`)**: index-2 subgroup `{1, 3}` extracts `r ∣ q`
    with `(-2/r) = -1` (killing ALL odd `v_1`), and difference of squares kills ALL even `v_1`
    ⇒ `(q, y_0, y_2) = (5, 1, 1)` UNIQUE (`75%` of ALL odd `q` unconditionally killed on `q x - 1`!)!
- **§2. Universal All-`k` / All-`q` Quadratic-Reciprocity Prime-Factor Exclusions & `m`-Circuit Corollaries**
  (`universal_zero_census_all_k_all_q_qr_prime_factor_exclusions_and_m_circuit_square_valleys`):
  Master QR exclusion `(-C/p) = -1 ∧ M X = A^2 + C ⇒ p ∤ X`, all-`t` even/odd constant-`v` exclusions,
  explicit `50%`-prime residue laws (`3x+1` `1`-step `p ≡ 2 mod 3`; `[MB2B]` `3x+1` `2`-step `p ≡ 3,5,6 mod 7`;
  surprise twin `5x+1` `2`-step `p ≡ 3,5,6 mod 7`; surprise twin `3x+1` `4`-step `(2,2,2,v_3)` `p ≠ 5, p ≡ 3,5,6 mod 7`;
  `3x-1` `2`-step `p ≡ 2,3 mod 5`; `3x+1` `3`-step `(2,2,v_2)` `(-111/p) = -1`; general `q x ± 1`), AND global
  `m`-circuit square-valley successor & `2`-step-successor `50%`-prime exclusion laws!
- **§3. Complete All-`t ≥ 0` Odd-Step `(2t + 1)`-Step `3x + 1` Square Parity Dichotomy & Infinite Pell Family**
  (`universal_zero_census_all_odd_step_square_to_square_parity_dichotomy_and_infinite_pell_family`):
  Generalizes `[MB2C]` from `3`-step (`t = 1`) to EVERY odd step length `2t + 1 = 1, 3, 5, 7, ...`:
  - **Odd final valuation `v_{2t} = 2s - 1`**: `100%` KILLED `mod 3` (`∀ t ≥ 0, ∀ s ≥ 1`)!
  - **Even final valuation `v_{2t} = 2s`**: **UNCONDITIONALLY INFINITELY MANY** genuine odd `(2t + 1)`-step
    `(2, 2, ..., 2, 2s)` `3x + 1` Syracuse square-to-square orbits (`∀ t : ℕ, ∀ N : ℕ, ∃ y_0 > N`) via
    Pell `(2 + √3)^n` + Pigeonhole mod `2^{2t+1} · 3^t`, explicitly generating BOTH Giant Pell `X^2 - 3Y^2 = 37`
    witnesses (`1,969,759^2 → 319,849^2` & `9,270,561^2 → 3,010,703^2`) at `t = 1`!
- **§4. Mandatory 12-Witness Multi-System & Giant Pell Falsification + Unified Wave 39 Master Capstone**.
-/

-- ============================================================================
-- §0. STANDALONE `m`-CIRCUIT STRUCTURE & ELEMENTARY HELPERS
-- ============================================================================

/-- Standalone `m`-circuit of `3x + 1` (zero `Collatz/` dependencies). -/
structure MCircuitW39 (m : ℕ) where
  hm : 1 ≤ m
  x : Fin m → ℕ
  a : Fin m → ℕ
  d : Fin m → ℕ
  hx_ge3 : ∀ j, 3 ≤ x j
  hx_odd : ∀ j, x j % 2 = 1
  ha_pos : ∀ j, 1 ≤ a j
  hd_pos : ∀ j, 1 ≤ d j
  hx_val : ∀ j, 2 ^ (a j) ∣ x j + 1 ∧ ¬ 2 ^ (a j + 1) ∣ x j + 1
  hstep : ∀ j,
    x ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ * 2 ^ (a j + d j) =
      3 ^ (a j) * x j + (3 ^ (a j) - 2 ^ (a j))

/-- Cyclic successor index in `Fin m`. -/
def nextIdxW39 {m : ℕ} (hm : 1 ≤ m) (j : Fin m) : Fin m :=
  ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩

private lemma diff_sq_bound_w39 {A B C : ℕ} (hC : 1 ≤ C) (h : B ^ 2 = A ^ 2 + C) :
    2 * A + 1 ≤ C := by
  have hlt : A < B := by
    by_contra hle
    have hle' : B ≤ A := by omega
    have hsq : B ^ 2 ≤ A ^ 2 := Nat.pow_le_pow_left hle' 2
    omega
  have hA1 : A + 1 ≤ B := by omega
  have hsq : (A + 1) ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left hA1 2
  have hexp : (A + 1) ^ 2 = A ^ 2 + 2 * A + 1 := by ring
  omega

private lemma eq_of_sq_eq_sq_w39 {A B : ℕ} (h : A ^ 2 = B ^ 2) : A = B := by
  rcases lt_trichotomy A B with hlt | heq | hgt
  · have := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0); omega
  · exact heq
  · have := Nat.pow_lt_pow_left hgt (by decide : 2 ≠ 0); omega

-- ============================================================================
-- §1. KLEIN `(ℤ/8ℤ)^×` SUBGROUP PRIME-FACTOR EXTRACTION & QUADRATIC RESIDUES
-- ============================================================================

/-- Index-2 subgroup `{1, 7}` of `(ℤ/8ℤ)^×`: every `q ≡ 3, 5 (mod 8)` has a prime factor `r ≡ 3, 5 (mod 8)`. -/
private lemma exists_prime_dvd_mod8_3_or_5_w39 :
    ∀ q : ℕ, (q % 8 = 3 ∨ q % 8 = 5) → ∃ r : ℕ, Nat.Prime r ∧ r ∣ q ∧ (r % 8 = 3 ∨ r % 8 = 5) := by
  intro q
  induction q using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have hn2 : 2 ≤ n := by omega
    by_cases hp : Nat.Prime n
    · exact ⟨n, hp, dvd_refl n, hn⟩
    · obtain ⟨a, ha_dvd, ha1, han⟩ : ∃ a, a ∣ n ∧ 1 < a ∧ a < n := by
        have hmin := Nat.minFac_prime (by omega : n ≠ 1)
        have hd := Nat.minFac_dvd n
        have hlt : Nat.minFac n < n := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun heq => hp (heq ▸ hmin))
        exact ⟨Nat.minFac n, hd, hmin.one_lt, hlt⟩
      obtain ⟨b, hb⟩ := ha_dvd
      have hb1 : 1 < b := by
        by_contra hle
        have : b = 0 ∨ b = 1 := by omega
        rcases this with rfl | rfl <;> omega
      have hbn : b < n := by nlinarith
      have hmod : n % 8 = ((a % 8) * (b % 8)) % 8 := by rw [hb, Nat.mul_mod]
      by_cases ha35 : a % 8 = 3 ∨ a % 8 = 5
      · obtain ⟨r, hrp, hra, hrm⟩ := ih a han ha35
        exact ⟨r, hrp, dvd_trans hra ⟨b, hb⟩, hrm⟩
      · have ha_odd : a % 2 = 1 := by
          by_contra h
          have h2a : a % 2 = 0 := by omega
          have h2n : n % 2 = 0 := by rw [hb, Nat.mul_mod, h2a, zero_mul]; rfl
          omega
        have ha17 : a % 8 = 1 ∨ a % 8 = 7 := by omega
        have hb35 : b % 8 = 3 ∨ b % 8 = 5 := by
          rcases ha17 with ha1' | ha7'
          · rw [ha1', one_mul] at hmod; omega
          · rw [ha7'] at hmod; omega
        obtain ⟨r, hrp, hrb, hrm⟩ := ih b hbn hb35
        exact ⟨r, hrp, dvd_trans hrb ⟨a, by rw [hb, mul_comm]⟩, hrm⟩

/-- Index-2 subgroup `{1, 5}` of `(ℤ/8ℤ)^×`: every `q ≡ 3 (mod 4)` has a prime factor `r ≡ 3 (mod 4)`. -/
private lemma exists_prime_dvd_mod4_3_w39 :
    ∀ q : ℕ, q % 4 = 3 → ∃ r : ℕ, Nat.Prime r ∧ r ∣ q ∧ r % 4 = 3 := by
  intro q
  induction q using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have hn2 : 2 ≤ n := by omega
    by_cases hp : Nat.Prime n
    · exact ⟨n, hp, dvd_refl n, hn⟩
    · have hmin := Nat.minFac_prime (by omega : n ≠ 1)
      have hd := Nat.minFac_dvd n
      have hlt : Nat.minFac n < n := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun heq => hp (heq ▸ hmin))
      set a := Nat.minFac n
      have ha1 : 1 < a := hmin.one_lt
      obtain ⟨b, hb⟩ := hd
      have hb1 : 1 < b := by
        by_contra hle
        have : b = 0 ∨ b = 1 := by omega
        rcases this with rfl | rfl <;> omega
      have hbn : b < n := by nlinarith
      have hmod : n % 4 = ((a % 4) * (b % 4)) % 4 := by rw [hb, Nat.mul_mod]
      by_cases ha3 : a % 4 = 3
      · obtain ⟨r, hrp, hra, hrm⟩ := ih a hlt ha3
        exact ⟨r, hrp, dvd_trans hra ⟨b, hb⟩, hrm⟩
      · have ha_odd : a % 2 = 1 := by
          by_contra h
          have h2a : a % 2 = 0 := by omega
          have h2n : n % 2 = 0 := by rw [hb, Nat.mul_mod, h2a, zero_mul]; rfl
          omega
        have ha1' : a % 4 = 1 := by omega
        rw [ha1', one_mul] at hmod
        have hb3 : b % 4 = 3 := by omega
        obtain ⟨r, hrp, hrb, hrm⟩ := ih b hbn hb3
        exact ⟨r, hrp, dvd_trans hrb ⟨a, by rw [hb, mul_comm]⟩, hrm⟩

/-- Index-2 subgroup `{1, 3}` of `(ℤ/8ℤ)^×`: every `q ≡ 5, 7 (mod 8)` has a prime factor `r ≡ 5, 7 (mod 8)`. -/
private lemma exists_prime_dvd_mod8_5_or_7_w39 :
    ∀ q : ℕ, (q % 8 = 5 ∨ q % 8 = 7) → ∃ r : ℕ, Nat.Prime r ∧ r ∣ q ∧ (r % 8 = 5 ∨ r % 8 = 7) := by
  intro q
  induction q using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have hn2 : 2 ≤ n := by omega
    by_cases hp : Nat.Prime n
    · exact ⟨n, hp, dvd_refl n, hn⟩
    · have hmin := Nat.minFac_prime (by omega : n ≠ 1)
      have hd := Nat.minFac_dvd n
      have hlt : Nat.minFac n < n := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun heq => hp (heq ▸ hmin))
      set a := Nat.minFac n
      have ha1 : 1 < a := hmin.one_lt
      obtain ⟨b, hb⟩ := hd
      have hb1 : 1 < b := by
        by_contra hle
        have : b = 0 ∨ b = 1 := by omega
        rcases this with rfl | rfl <;> omega
      have hbn : b < n := by nlinarith
      have hmod : n % 8 = ((a % 8) * (b % 8)) % 8 := by rw [hb, Nat.mul_mod]
      by_cases ha57 : a % 8 = 5 ∨ a % 8 = 7
      · obtain ⟨r, hrp, hra, hrm⟩ := ih a hlt ha57
        exact ⟨r, hrp, dvd_trans hra ⟨b, hb⟩, hrm⟩
      · have ha_odd : a % 2 = 1 := by
          by_contra h
          have h2a : a % 2 = 0 := by omega
          have h2n : n % 2 = 0 := by rw [hb, Nat.mul_mod, h2a, zero_mul]; rfl
          omega
        have ha13 : a % 8 = 1 ∨ a % 8 = 3 := by omega
        have hb57 : b % 8 = 5 ∨ b % 8 = 7 := by
          rcases ha13 with ha1' | ha3'
          · rw [ha1', one_mul] at hmod; omega
          · rw [ha3'] at hmod; omega
        obtain ⟨r, hrp, hrb, hrm⟩ := ih b hbn hb57
        exact ⟨r, hrp, dvd_trans hrb ⟨a, by rw [hb, mul_comm]⟩, hrm⟩

private lemma legendreSym_neg_one_mod4_w39 {p : ℕ} (hp : Nat.Prime p) (_hp3 : 3 ≤ p) :
    (p % 4 = 1 → @legendreSym p ⟨hp⟩ (-1) = 1) ∧
    (p % 4 = 3 → @legendreSym p ⟨hp⟩ (-1) = -1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hne : ((-1 : ℤ) : ZMod p) ≠ 0 := by simp
  have hsq_iff := ZMod.exists_sq_eq_neg_one_iff (p := p)
  have hleg_one : legendreSym p (-1) = 1 ↔ IsSquare (-1 : ZMod p) := by
    simpa using legendreSym.eq_one_iff p hne
  refine ⟨fun h1 => hleg_one.mpr (hsq_iff.mpr (by omega)), fun h3 => ?_⟩
  rw [legendreSym.eq_neg_one_iff_not_one p hne, hleg_one, hsq_iff]
  omega

private lemma legendreSym_two_mod8_w39 {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    (p % 8 = 1 ∨ p % 8 = 7 → @legendreSym p ⟨hp⟩ 2 = 1) ∧
    (p % 8 = 3 ∨ p % 8 = 5 → @legendreSym p ⟨hp⟩ 2 = -1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hne : ((2 : ℤ) : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  have hsq_iff := ZMod.exists_sq_eq_two_iff (p := p) (by omega : p ≠ 2)
  have hleg_one : legendreSym p 2 = 1 ↔ IsSquare (2 : ZMod p) := by
    simpa using legendreSym.eq_one_iff p hne
  refine ⟨fun h17 => hleg_one.mpr (hsq_iff.mpr h17), fun h35 => ?_⟩
  rw [legendreSym.eq_neg_one_iff_not_one p hne, hleg_one, hsq_iff]
  omega

private lemma legendreSym_neg_two_mod8_5_7_w39 {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (h57 : p % 8 = 5 ∨ p % 8 = 7) : @legendreSym p ⟨hp⟩ (-2) = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hmul : legendreSym p (-2) = legendreSym p (-1) * legendreSym p 2 := by
    have : (-2 : ℤ) = (-1 : ℤ) * 2 := by norm_num
    rw [this, legendreSym.mul]
  rw [hmul]
  rcases h57 with h5 | h7
  · rw [(legendreSym_neg_one_mod4_w39 hp hp3).1 (by omega),
        (legendreSym_two_mod8_w39 hp hp3).2 (Or.inr h5)]
    norm_num
  · rw [(legendreSym_neg_one_mod4_w39 hp hp3).2 (by omega),
        (legendreSym_two_mod8_w39 hp hp3).1 (Or.inr h7)]
    norm_num

private lemma not_isSquare_of_legendreSym_neg_one_w39 {p : ℕ} (hp : Nat.Prime p) {a : ℤ}
    (hleg : @legendreSym p ⟨hp⟩ a = -1) : ¬ IsSquare ((a : ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  intro hsq
  by_cases ha0 : (a : ZMod p) = 0
  · have h0 : legendreSym p a = 0 := (legendreSym.eq_zero_iff p a).mpr ha0
    omega
  · have h1 : legendreSym p a = 1 := (legendreSym.eq_one_iff p ha0).mpr hsq
    omega

/-- Master QR prime-factor exclusion: if `(-C / p) = -1` and `M * X = A^2 + C` in `ℤ`, then `p ∤ X`! -/
private lemma qr_not_dvd_of_sq_add_w39 {p : ℕ} (hp : Nat.Prime p) {C : ℤ} {A M X : ℕ}
    (hleg : @legendreSym p ⟨hp⟩ (-C) = -1)
    (heq : ((M * X : ℕ) : ℤ) = (A : ℤ) ^ 2 + C) : ¬ p ∣ X := by
  intro hpX
  have : Fact p.Prime := ⟨hp⟩
  have hpMX : ((p : ℕ) : ℤ) ∣ ((M * X : ℕ) : ℤ) :=
    Int.ofNat_dvd.mpr (dvd_mul_of_dvd_right hpX M)
  have hmod0 : (((M * X : ℕ) : ℤ) : ZMod p) = 0 := by
    obtain ⟨k, hk⟩ := hpMX
    rw [hk]; push_cast; simp
  have hsqZ : ((A : ℤ) : ZMod p) ^ 2 = ((-C : ℤ) : ZMod p) := by
    have hcast : (((M * X : ℕ) : ℤ) : ZMod p) = (((A : ℤ) ^ 2 + C : ℤ) : ZMod p) := by
      rw [heq]
    rw [hmod0] at hcast
    push_cast at hcast ⊢
    linear_combination -hcast
  have hsq : IsSquare ((-C : ℤ) : ZMod p) := ⟨((A : ℤ) : ZMod p), by rw [← sq, hsqZ]⟩
  exact not_isSquare_of_legendreSym_neg_one_w39 hp hleg hsq

-- ============================================================================
-- §2. HEADLINE THEOREM 1: COMPLETE KLEIN `(ℤ/8ℤ)^×` `2`-STEP SQUARE MATRIX
--     (`q x + 1` & `q x - 1`, ALL `v_1 ≥ 1`, ZERO PRIMALITY ON `q`!)
-- ============================================================================

/-- **Headline Theorem 1 (Complete Klein `(ℤ/8ℤ)^×` All-`q`, All-`v_1 ≥ 1` `2`-Step Square Matrix —
ZERO Primality on `q`!)**:
Completely drops primality from Report `MB` `[MB2A]` and resolves ALL killed cells of the `8`-class
`(ℤ/8ℤ)^× × {+1, -1}` matrix using all three index-2 subgroups of the Klein four-group `(ℤ/8ℤ)^×`:
1. **`q x + 1`, `q ≡ 1 (mod 8)` (`q ≥ 9`, `25%` of odd `q`, pure `mod 4`)**:
   `v_0 = v_1 = 1` forced ⇒ **ZERO** odd `2`-step square-to-square transitions (`∀ v_1 ≥ 1`)!
2. **`q x + 1`, `q ≡ 3 (mod 8)` (`q ≥ 3`, `25%` of odd `q`, subgroup `{1, 7}` ⇒ `(2/r) = -1`)**:
   `4 * x_1 = q * y_0^2 + 1 ∧ 2^{v_1} * y_2^2 = q * x_1 + 1 ↔ q = 3 ∧ y_0 = 1 ∧ y_2 = 1 ∧ x_1 = 1 ∧ v_1 = 2`
   (kills `100%` of `q ≡ 3 mod 8`, prime OR composite, for ALL `v_1 ≥ 1` — `50%` of ALL odd `q` killed on `q x + 1`!)!
3. **`q x - 1`, `q ≡ 3 (mod 4)` (`q ≡ 3, 7 mod 8`, `50%` of odd `q`, subgroup `{1, 5}` ⇒ `(-1/r) = -1`)**:
   `2 * x_1 + 1 = q * y_0^2 ∧ 2^{v_1} * y_2^2 + 1 = q * x_1 ↔ q = 3 ∧ y_0 = 1 ∧ y_2 = 1 ∧ x_1 = 1 ∧ v_1 = 1`
   (kills ALL `v_1 ≥ 1`, prime OR composite!)!
4. **`q x - 1`, `q ≡ 5 (mod 8)` (`25%` of odd `q`, subgroup `{1, 3}` ⇒ `(-2/r) = -1`)**:
   `4 * x_1 + 1 = q * y_0^2 ∧ 2^{v_1} * y_2^2 + 1 = q * x_1 ↔ q = 5 ∧ y_0 = 1 ∧ y_2 = 1 ∧ x_1 = 1 ∧ v_1 = 2`
   (kills ALL `v_1 ≥ 1`, prime OR composite — **`75%` of ALL odd `q` unconditionally killed on `q x - 1`!**)! -/
theorem universal_zero_census_complete_klein_mod8_all_q_two_step_square_matrix :
    (∀ {q y0 y2 x1 v1 : ℕ}, q % 8 = 1 → 9 ≤ q → y0 % 2 = 1 → y2 % 2 = 1 → 1 ≤ v1 →
      ¬ (2 * x1 = q * y0 ^ 2 + 1 ∧ 2 ^ v1 * y2 ^ 2 = q * x1 + 1)) ∧
    (∀ {q y0 y2 x1 v1 : ℕ}, q % 8 = 3 → 1 ≤ v1 →
      (4 * x1 = q * y0 ^ 2 + 1 ∧ 2 ^ v1 * y2 ^ 2 = q * x1 + 1 ↔
        q = 3 ∧ y0 = 1 ∧ y2 = 1 ∧ x1 = 1 ∧ v1 = 2)) ∧
    (∀ {q y0 y2 x1 v1 : ℕ}, q % 4 = 3 → 1 ≤ v1 →
      (2 * x1 + 1 = q * y0 ^ 2 ∧ 2 ^ v1 * y2 ^ 2 + 1 = q * x1 ↔
        q = 3 ∧ y0 = 1 ∧ y2 = 1 ∧ x1 = 1 ∧ v1 = 1)) ∧
    (∀ {q y0 y2 x1 v1 : ℕ}, q % 8 = 5 → 1 ≤ v1 →
      (4 * x1 + 1 = q * y0 ^ 2 ∧ 2 ^ v1 * y2 ^ 2 + 1 = q * x1 ↔
        q = 5 ∧ y0 = 1 ∧ y2 = 1 ∧ x1 = 1 ∧ v1 = 2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: q ≡ 1 (mod 8), q ≥ 9 on qx + 1 (pure mod 4 forces v1 = 1!)
    intro q y0 y2 x1 v1 hq8 hq9 hy0 hy2 hv1 ⟨h1, h2⟩
    have hy0_sq : y0 ^ 2 % 8 = 1 := by
      have : y0 % 8 = 1 ∨ y0 % 8 = 3 ∨ y0 % 8 = 5 ∨ y0 % 8 = 7 := by omega
      rw [sq, Nat.mul_mod]; rcases this with h | h | h | h <;> rw [h]
    have hx1_mod4 : x1 % 4 = 1 := by
      have h8 : (q * y0 ^ 2 + 1) % 8 = 2 := by
        rw [Nat.add_mod, Nat.mul_mod, hq8, hy0_sq]
      omega
    have hqx1_mod4 : (q * x1 + 1) % 4 = 2 := by
      rw [Nat.add_mod, Nat.mul_mod, show q % 4 = 1 by omega, hx1_mod4]
    have hv1_eq1 : v1 = 1 := by
      by_contra hne
      have hv2 : 2 ≤ v1 := by omega
      have h4dvd : 4 ∣ 2 ^ v1 := by
        have hpow : 2 ^ 2 ∣ 2 ^ v1 := Nat.pow_dvd_pow 2 hv2
        simpa using hpow
      have h4lhs : (2 ^ v1 * y2 ^ 2) % 4 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h4dvd _)
      rw [h2] at h4lhs
      omega
    subst hv1_eq1
    have hcomb : (2 * y2) ^ 2 = (q * y0) ^ 2 + (q + 2) := by
      calc
        (2 * y2) ^ 2 = 2 * (2 ^ 1 * y2 ^ 2) := by ring
        _ = 2 * (q * x1 + 1) := by rw [h2]
        _ = q * (2 * x1) + 2 := by ring
        _ = q * (q * y0 ^ 2 + 1) + 2 := by rw [h1]
        _ = (q * y0) ^ 2 + (q + 2) := by ring
    have hb := diff_sq_bound_w39 (by omega) hcomb
    have hy0_ge1 : 1 ≤ y0 := by omega
    have hqy : q ≤ q * y0 := Nat.le_mul_of_pos_right q hy0_ge1
    omega
  · -- Part 2: q ≡ 3 (mod 8) on qx + 1 (ALL v1 ≥ 1, prime OR composite!)
    intro q y0 y2 x1 v1 hq8 hv1
    constructor
    · rintro ⟨h1, h2⟩
      have hq3 : 3 ≤ q := by omega
      have hy0_pos : 1 ≤ y0 := by
        by_contra h0
        have : y0 = 0 := by omega
        subst this; omega
      have hy2_pos : 1 ≤ y2 := by
        by_contra h0
        have : y2 = 0 := by omega
        subst this; simp at h2
      rcases Nat.even_or_odd v1 with ⟨s, hs⟩ | ⟨s, hs⟩
      · -- Even v1 = 2s (s ≥ 1): difference of squares forces q = 3, y0 = 1, y2 = 1, s = 1
        have hs1 : 1 ≤ s := by omega
        have hv1_eq : v1 = 2 * s := by omega
        rw [hv1_eq] at h2
        have hcomb : (2 ^ (s + 1) * y2) ^ 2 = (q * y0) ^ 2 + (q + 4) := by
          have hpow : (2 ^ (s + 1)) ^ 2 = 4 * 2 ^ (2 * s) := by
            rw [← pow_mul, show (s + 1) * 2 = 2 + 2 * s by ring, pow_add]; norm_num
          calc
            (2 ^ (s + 1) * y2) ^ 2 = (2 ^ (s + 1)) ^ 2 * y2 ^ 2 := by rw [mul_pow]
            _ = 4 * (2 ^ (2 * s) * y2 ^ 2) := by rw [hpow]; ring
            _ = 4 * (q * x1 + 1) := by rw [h2]
            _ = q * (4 * x1) + 4 := by ring
            _ = q * (q * y0 ^ 2 + 1) + 4 := by rw [h1]
            _ = (q * y0) ^ 2 + (q + 4) := by ring
        have hb := diff_sq_bound_w39 (by omega) hcomb
        have hqy : q ≤ q * y0 := Nat.le_mul_of_pos_right q hy0_pos
        have hq_eq3 : q = 3 := by omega
        subst hq_eq3
        have hy0_eq1 : y0 = 1 := by omega
        subst hy0_eq1
        have h16 : (2 ^ (s + 1) * y2) ^ 2 = 4 ^ 2 := by simpa using hcomb
        have h4 : 2 ^ (s + 1) * y2 = 4 := eq_of_sq_eq_sq_w39 h16
        have hs_eq1 : s = 1 := by
          by_contra hne
          have hs2 : 2 ≤ s := by omega
          have h8 : 8 ≤ 2 ^ (s + 1) :=
            le_trans (by norm_num : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by omega) (by omega))
          nlinarith
        subst hs_eq1
        exact ⟨rfl, rfl, by omega, by omega, by omega⟩
      · -- Odd v1 = 2s + 1: Klein subgroup {1, 7} gives prime r ∣ q with (2/r) = -1, contradicting (2^(s+1) y2)^2 ≡ 2 (mod r)!
        exfalso
        obtain ⟨r, hrp, hrq, hr35⟩ := exists_prime_dvd_mod8_3_or_5_w39 q (Or.inl hq8)
        have hr3 : 3 ≤ r := by omega
        have hcomb : 2 * (2 ^ (s + 1) * y2) ^ 2 = q * (q * y0 ^ 2 + 1) + 4 := by
          have hpow : 2 * (2 ^ (s + 1)) ^ 2 = 4 * 2 ^ (2 * s + 1) := by
            calc
              2 * (2 ^ (s + 1)) ^ 2 = 2 * 2 ^ ((s + 1) * 2) := by rw [← pow_mul]
              _ = 2 ^ (1 + (s + 1) * 2) := by rw [pow_add, pow_one]
              _ = 2 ^ (2 + (2 * s + 1)) := by congr 1; ring
              _ = 4 * 2 ^ (2 * s + 1) := by rw [pow_add]; norm_num
          calc
            2 * (2 ^ (s + 1) * y2) ^ 2 = (2 * (2 ^ (s + 1)) ^ 2) * y2 ^ 2 := by rw [mul_pow]; ring
            _ = 4 * (2 ^ (2 * s + 1) * y2 ^ 2) := by rw [hpow]; ring
            _ = 4 * (q * x1 + 1) := by rw [← hs, h2]
            _ = q * (4 * x1) + 4 := by ring
            _ = q * (q * y0 ^ 2 + 1) + 4 := by rw [h1]
        have h4eq : ((4 * (2 ^ (s + 1) * y2) ^ 2 : ℕ) : ℤ) =
            ((2 * q * (q * y0 ^ 2 + 1) : ℕ) : ℤ) + 8 := by
          have : 4 * (2 ^ (s + 1) * y2) ^ 2 = 2 * (2 * (2 ^ (s + 1) * y2) ^ 2) := by ring
          rw [this, hcomb]; push_cast; ring
        -- Hence (2^(s+1) y2)^2 ≡ 2 (mod r), since 4 = 2^2 and r is odd!
        have : Fact r.Prime := ⟨hrp⟩
        have hr_ne2 : (2 : ZMod r) ≠ 0 := by
          intro h; have hd := (ZMod.natCast_eq_zero_iff 2 r).mp h
          have := Nat.le_of_dvd (by norm_num) hd; omega
        have hq0 : (q : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff q r).mpr hrq
        have hsq2 : ((2 ^ (s + 1) * y2 : ℕ) : ZMod r) ^ 2 = 2 := by
          have hcast : ((2 * (2 ^ (s + 1) * y2) ^ 2 : ℕ) : ZMod r) =
              ((q * (q * y0 ^ 2 + 1) + 4 : ℕ) : ZMod r) := by rw [hcomb]
          push_cast at hcast
          rw [hq0] at hcast
          have h2eq : (2 : ZMod r) * ((2 ^ (s + 1) * y2 : ℕ) : ZMod r) ^ 2 = (2 : ZMod r) * 2 := by
            push_cast; linear_combination hcast
          exact mul_left_cancel₀ hr_ne2 h2eq
        have hleg := (legendreSym_two_mod8_w39 hrp hr3).2 hr35
        exact not_isSquare_of_legendreSym_neg_one_w39 hrp hleg
          ⟨((2 ^ (s + 1) * y2 : ℕ) : ZMod r), by rw [← sq, hsq2]; norm_cast⟩
    · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩; norm_num
  · -- Part 3: q ≡ 3 (mod 4) on qx - 1 (ALL v1 ≥ 1, prime OR composite!)
    intro q y0 y2 x1 v1 hq4 hv1
    constructor
    · rintro ⟨h1, h2⟩
      have hq3 : 3 ≤ q := by omega
      have hy0_pos : 1 ≤ y0 := by
        by_contra h0
        have hy00 : y0 = 0 := by omega
        subst hy00
        simp at h1
      have hy2_pos : 1 ≤ y2 := by
        by_contra h0
        have hy20 : y2 = 0 := by omega
        subst hy20
        simp at h2
        have hq1 : q ∣ 1 := ⟨x1, h2⟩
        have := Nat.le_of_dvd (by norm_num) hq1; omega
      rcases Nat.even_or_odd v1 with ⟨s, hs⟩ | ⟨s, hs⟩
      · -- Even v1 = 2s: Klein subgroup {1, 5} gives prime r ∣ q with r ≡ 3 (mod 4), contradicting (2^s y2)^2 ≡ -1 (mod r)!
        exfalso
        obtain ⟨r, hrp, hrq, hr3m4⟩ := exists_prime_dvd_mod4_3_w39 q hq4
        have hr3 : 3 ≤ r := by omega
        have hcomb : 2 * (2 ^ s * y2) ^ 2 + q + 2 = (q * y0) ^ 2 := by
          have hpow : (2 ^ s) ^ 2 = 2 ^ (s + s) := by rw [← pow_mul, mul_two]
          calc
            2 * (2 ^ s * y2) ^ 2 + q + 2 = 2 * (2 ^ (s + s) * y2 ^ 2 + 1) + q := by
              rw [mul_pow, hpow]; ring
            _ = 2 * (q * x1) + q := by rw [← hs, h2]
            _ = q * (2 * x1 + 1) := by ring
            _ = q * (q * y0 ^ 2) := by rw [h1]
            _ = (q * y0) ^ 2 := by ring
        have : Fact r.Prime := ⟨hrp⟩
        have hr_ne2 : (2 : ZMod r) ≠ 0 := by
          intro h; have hd := (ZMod.natCast_eq_zero_iff 2 r).mp h
          have := Nat.le_of_dvd (by norm_num) hd; omega
        have hq0 : (q : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff q r).mpr hrq
        have hsq_neg1 : ((2 ^ s * y2 : ℕ) : ZMod r) ^ 2 = -1 := by
          have hcast : ((2 * (2 ^ s * y2) ^ 2 + q + 2 : ℕ) : ZMod r) =
              (((q * y0) ^ 2 : ℕ) : ZMod r) := by rw [hcomb]
          push_cast at hcast
          rw [hq0] at hcast
          have h2eq : (2 : ZMod r) * ((2 ^ s * y2 : ℕ) : ZMod r) ^ 2 = (2 : ZMod r) * (-1) := by
            push_cast; linear_combination hcast
          exact mul_left_cancel₀ hr_ne2 h2eq
        have hleg := (legendreSym_neg_one_mod4_w39 hrp hr3).2 hr3m4
        exact not_isSquare_of_legendreSym_neg_one_w39 hrp hleg
          ⟨((2 ^ s * y2 : ℕ) : ZMod r), by rw [← sq, hsq_neg1]; norm_cast⟩
      · -- Odd v1 = 2s + 1: difference of squares (q y0)^2 - (2^(s+1) y2)^2 = q + 2 forces q = 3, y0 = 1, y2 = 1, s = 0!
        have hcomb : (q * y0) ^ 2 = (2 ^ (s + 1) * y2) ^ 2 + (q + 2) := by
          have hpow : (2 ^ (s + 1)) ^ 2 = 2 * 2 ^ (2 * s + 1) := by
            rw [← pow_mul, show (s + 1) * 2 = 1 + (2 * s + 1) by ring, pow_add, pow_one]
          calc
            (q * y0) ^ 2 = q * (q * y0 ^ 2) := by ring
            _ = q * (2 * x1 + 1) := by rw [← h1]
            _ = 2 * (q * x1) + q := by ring
            _ = 2 * (2 ^ (2 * s + 1) * y2 ^ 2 + 1) + q := by rw [← hs, ← h2]
            _ = (2 ^ (s + 1) * y2) ^ 2 + (q + 2) := by rw [mul_pow, hpow]; ring
        have hlt : 2 ^ (s + 1) * y2 < q * y0 := by
          by_contra hle
          have hsq := Nat.pow_le_pow_left (by omega : q * y0 ≤ 2 ^ (s + 1) * y2) 2
          omega
        have hfac : (q * y0 - 2 ^ (s + 1) * y2) * (q * y0 + 2 ^ (s + 1) * y2) = q + 2 := by
          zify [le_of_lt hlt]
          have hZ : ((q * y0 : ℕ) : ℤ) ^ 2 = ((2 ^ (s + 1) * y2 : ℕ) : ℤ) ^ 2 + ((q + 2 : ℕ) : ℤ) := by
            exact_mod_cast hcomb
          linarith
        have hge1 : 1 ≤ q * y0 - 2 ^ (s + 1) * y2 := by omega
        have hsum_le : q * y0 + 2 ^ (s + 1) * y2 ≤ q + 2 := by
          calc
            q * y0 + 2 ^ (s + 1) * y2 ≤ (q * y0 - 2 ^ (s + 1) * y2) * (q * y0 + 2 ^ (s + 1) * y2) :=
              Nat.le_mul_of_pos_left _ hge1
            _ = q + 2 := hfac
        have h2s_ge2 : 2 ≤ 2 ^ (s + 1) :=
          le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega))
        have h2sy : 2 ≤ 2 ^ (s + 1) * y2 := by nlinarith
        have hy0_eq1 : y0 = 1 := by nlinarith
        subst hy0_eq1
        have h2sy_eq2 : 2 ^ (s + 1) * y2 = 2 := by omega
        have hq_eq3 : q = 3 := by
          have h9 : q ^ 2 = 4 + (q + 2) := by
            have := hcomb; rw [mul_one, h2sy_eq2] at this; norm_num at this; exact this
          nlinarith
        subst hq_eq3
        have hs0 : s = 0 := by
          by_contra hne
          have h4 : 4 ≤ 2 ^ (s + 1) :=
            le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) (by omega))
          nlinarith
        subst hs0
        exact ⟨rfl, rfl, by omega, by omega, by omega⟩
    · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩; norm_num
  · -- Part 4: q ≡ 5 (mod 8) on qx - 1 (ALL v1 ≥ 1, prime OR composite — 75% of ALL odd q killed!)
    intro q y0 y2 x1 v1 hq8 hv1
    constructor
    · rintro ⟨h1, h2⟩
      have hq5 : 5 ≤ q := by omega
      have hy0_pos : 1 ≤ y0 := by
        by_contra h0
        have hy00 : y0 = 0 := by omega
        subst hy00
        simp at h1
      have hy2_pos : 1 ≤ y2 := by
        by_contra h0
        have hy20 : y2 = 0 := by omega
        subst hy20
        simp at h2
        have hq1 : q ∣ 1 := ⟨x1, h2⟩
        have := Nat.le_of_dvd (by norm_num) hq1; omega
      rcases Nat.even_or_odd v1 with ⟨s, hs⟩ | ⟨s, hs⟩
      · -- Even v1 = 2s (s ≥ 1): difference of squares (q y0)^2 - (2^(s+1) y2)^2 = q + 4 forces q = 5, y0 = 1, y2 = 1, s = 1!
        have hs1 : 1 ≤ s := by omega
        have hv1_eq : v1 = 2 * s := by omega
        rw [hv1_eq] at h2
        have hcomb : (q * y0) ^ 2 = (2 ^ (s + 1) * y2) ^ 2 + (q + 4) := by
          have hpow : (2 ^ (s + 1)) ^ 2 = 4 * 2 ^ (2 * s) := by
            rw [← pow_mul, show (s + 1) * 2 = 2 + 2 * s by ring, pow_add]; norm_num
          calc
            (q * y0) ^ 2 = q * (q * y0 ^ 2) := by ring
            _ = q * (4 * x1 + 1) := by rw [← h1]
            _ = 4 * (q * x1) + q := by ring
            _ = 4 * (2 ^ (2 * s) * y2 ^ 2 + 1) + q := by rw [← h2]
            _ = (2 ^ (s + 1) * y2) ^ 2 + (q + 4) := by rw [mul_pow, hpow]; ring
        have hlt : 2 ^ (s + 1) * y2 < q * y0 := by
          by_contra hle
          have hsq := Nat.pow_le_pow_left (by omega : q * y0 ≤ 2 ^ (s + 1) * y2) 2
          omega
        have hfac : (q * y0 - 2 ^ (s + 1) * y2) * (q * y0 + 2 ^ (s + 1) * y2) = q + 4 := by
          zify [le_of_lt hlt]
          have hZ : ((q * y0 : ℕ) : ℤ) ^ 2 = ((2 ^ (s + 1) * y2 : ℕ) : ℤ) ^ 2 + ((q + 4 : ℕ) : ℤ) := by
            exact_mod_cast hcomb
          linarith
        have hge1 : 1 ≤ q * y0 - 2 ^ (s + 1) * y2 := by omega
        have hsum_le : q * y0 + 2 ^ (s + 1) * y2 ≤ q + 4 := by
          calc
            q * y0 + 2 ^ (s + 1) * y2 ≤ (q * y0 - 2 ^ (s + 1) * y2) * (q * y0 + 2 ^ (s + 1) * y2) :=
              Nat.le_mul_of_pos_left _ hge1
            _ = q + 4 := hfac
        have h2s_ge4 : 4 ≤ 2 ^ (s + 1) :=
          le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) (by omega))
        have h2sy : 4 ≤ 2 ^ (s + 1) * y2 :=
          le_trans h2s_ge4 (Nat.le_mul_of_pos_right _ hy2_pos)
        have hqy_le : q * y0 ≤ q := by omega
        have hy0_eq1 : y0 = 1 := by
          by_contra hne
          have hy2' : 2 ≤ y0 := by omega
          have h2q : q * 2 ≤ q * y0 := Nat.mul_le_mul_left q hy2'
          omega
        subst hy0_eq1
        have h2sy_eq4 : 2 ^ (s + 1) * y2 = 4 := by omega
        have hq_eq5 : q = 5 := by
          have h25 : q ^ 2 = q + 20 := by
            have := hcomb; rw [mul_one, h2sy_eq4] at this; norm_num at this; omega
          rcases lt_trichotomy q 5 with hlt' | heq' | hgt'
          · omega
          · exact heq'
          · have hq6 : 6 ≤ q := by omega
            have hmul6 : q * 6 ≤ q * q := Nat.mul_le_mul_left q hq6
            rw [← sq] at hmul6
            omega
        subst hq_eq5
        have hs_eq1 : s = 1 := by
          by_contra hne
          have h8 : 8 ≤ 2 ^ (s + 1) :=
            le_trans (by norm_num : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by omega) (by omega))
          have h8y : 8 ≤ 2 ^ (s + 1) * y2 := le_trans h8 (Nat.le_mul_of_pos_right _ hy2_pos)
          omega
        subst hs_eq1
        exact ⟨rfl, rfl, by omega, by omega, by omega⟩
      · -- Odd v1 = 2s + 1: Klein subgroup {1, 3} gives prime r ∣ q with r ≡ 5, 7 (mod 8) ⇒ (-2/r) = -1, contradicting (2^(s+1) y2)^2 ≡ -2 (mod r)!
        exfalso
        obtain ⟨r, hrp, hrq, hr57⟩ := exists_prime_dvd_mod8_5_or_7_w39 q (Or.inl hq8)
        have hr3 : 3 ≤ r := by omega
        have hcomb : 2 * (2 ^ (s + 1) * y2) ^ 2 + q + 4 = (q * y0) ^ 2 := by
          have hpow : 2 * (2 ^ (s + 1)) ^ 2 = 4 * 2 ^ (2 * s + 1) := by
            calc
              2 * (2 ^ (s + 1)) ^ 2 = 2 * 2 ^ ((s + 1) * 2) := by rw [← pow_mul]
              _ = 2 ^ (1 + (s + 1) * 2) := by rw [pow_add, pow_one]
              _ = 2 ^ (2 + (2 * s + 1)) := by congr 1; ring
              _ = 4 * 2 ^ (2 * s + 1) := by rw [pow_add]; norm_num
          calc
            2 * (2 ^ (s + 1) * y2) ^ 2 + q + 4
                = (2 * (2 ^ (s + 1)) ^ 2) * y2 ^ 2 + 4 + q := by rw [mul_pow]; ring
            _ = 4 * (2 ^ (2 * s + 1) * y2 ^ 2 + 1) + q := by rw [hpow]; ring
            _ = 4 * (q * x1) + q := by rw [← hs, h2]
            _ = q * (4 * x1 + 1) := by ring
            _ = q * (q * y0 ^ 2) := by rw [h1]
            _ = (q * y0) ^ 2 := by ring
        have : Fact r.Prime := ⟨hrp⟩
        have hr_ne2 : (2 : ZMod r) ≠ 0 := by
          intro h; have hd := (ZMod.natCast_eq_zero_iff 2 r).mp h
          have := Nat.le_of_dvd (by norm_num) hd; omega
        have hq0 : (q : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff q r).mpr hrq
        have hsq_neg2 : ((2 ^ (s + 1) * y2 : ℕ) : ZMod r) ^ 2 = -2 := by
          have hcast : ((2 * (2 ^ (s + 1) * y2) ^ 2 + q + 4 : ℕ) : ZMod r) =
              (((q * y0) ^ 2 : ℕ) : ZMod r) := by rw [hcomb]
          push_cast at hcast
          rw [hq0] at hcast
          have h2eq : (2 : ZMod r) * ((2 ^ (s + 1) * y2 : ℕ) : ZMod r) ^ 2 = (2 : ZMod r) * (-2) := by
            push_cast; linear_combination hcast
          exact mul_left_cancel₀ hr_ne2 h2eq
        have hleg := legendreSym_neg_two_mod8_5_7_w39 hrp hr3 hr57
        exact not_isSquare_of_legendreSym_neg_one_w39 hrp hleg
          ⟨((2 ^ (s + 1) * y2 : ℕ) : ZMod r), by rw [← sq, hsq_neg2]; norm_cast⟩
    · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩; norm_num

-- ============================================================================
-- §3. HEADLINE THEOREM 2: UNIVERSAL ALL-`k`, ALL-`q` QR PRIME-FACTOR EXCLUSIONS
--     (`-3`, `-7`, `5`, `-111`, `5x+1` TWIN, `4`-STEP TWIN, & `m`-CIRCUIT LAWS)
-- ============================================================================

private lemma legendreSym_three_two_w39 : @legendreSym 3 ⟨by decide⟩ 2 = -1 := by
  have hne0 : ((2 : ℤ) : ZMod 3) ≠ 0 := by decide
  have hbad : (1 : ZMod 3) ≠ 2 := by decide
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hpow := legendreSym.eq_pow (p := 3) 2
  have h13 : (3 : ℕ) / 2 = 1 := rfl
  rw [h13, pow_one] at hpow
  rcases legendreSym.eq_one_or_neg_one (p := 3) (a := 2) hne0 with hpos | hneg
  · rw [hpos] at hpow; exact absurd (by simpa using hpow) hbad
  · exact hneg

private lemma legendreSym_five_two_w39 : @legendreSym 5 ⟨by decide⟩ 2 = -1 := by
  have hne0 : ((2 : ℤ) : ZMod 5) ≠ 0 := by decide
  have hbad : (1 : ZMod 5) ≠ 2 ^ 2 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hpow := legendreSym.eq_pow (p := 5) 2
  have h25 : (5 : ℕ) / 2 = 2 := rfl
  rw [h25] at hpow
  rcases legendreSym.eq_one_or_neg_one (p := 5) (a := 2) hne0 with hpos | hneg
  · rw [hpos] at hpow; exact absurd (by simpa using hpow) hbad
  · exact hneg

private lemma legendreSym_five_three_w39 : @legendreSym 5 ⟨by decide⟩ 3 = -1 := by
  have hne0 : ((3 : ℤ) : ZMod 5) ≠ 0 := by decide
  have hbad : (1 : ZMod 5) ≠ 3 ^ 2 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hpow := legendreSym.eq_pow (p := 5) 3
  have h25 : (5 : ℕ) / 2 = 2 := rfl
  rw [h25] at hpow
  rcases legendreSym.eq_one_or_neg_one (p := 5) (a := 3) hne0 with hpos | hneg
  · rw [hpos] at hpow; exact absurd (by simpa using hpow) hbad
  · exact hneg

private lemma legendreSym_seven_three_w39 : @legendreSym 7 ⟨by decide⟩ 3 = -1 := by
  have hne0 : ((3 : ℤ) : ZMod 7) ≠ 0 := by decide
  have hbad : (1 : ZMod 7) ≠ 3 ^ 3 := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hpow := legendreSym.eq_pow (p := 7) 3
  have h37 : (7 : ℕ) / 2 = 3 := rfl
  rw [h37] at hpow
  rcases legendreSym.eq_one_or_neg_one (p := 7) (a := 3) hne0 with hpos | hneg
  · rw [hpos] at hpow; exact absurd (by simpa using hpow) hbad
  · exact hneg

private lemma legendreSym_seven_five_w39 : @legendreSym 7 ⟨by decide⟩ 5 = -1 := by
  have hne0 : ((5 : ℤ) : ZMod 7) ≠ 0 := by decide
  have hbad : (1 : ZMod 7) ≠ 5 ^ 3 := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hpow := legendreSym.eq_pow (p := 7) 5
  have h37 : (7 : ℕ) / 2 = 3 := rfl
  rw [h37] at hpow
  rcases legendreSym.eq_one_or_neg_one (p := 7) (a := 5) hne0 with hpos | hneg
  · rw [hpos] at hpow; exact absurd (by simpa using hpow) hbad
  · exact hneg

private lemma legendreSym_seven_six_w39 : @legendreSym 7 ⟨by decide⟩ 6 = -1 := by
  have hne0 : ((6 : ℤ) : ZMod 7) ≠ 0 := by decide
  have hbad : (1 : ZMod 7) ≠ 6 ^ 3 := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hpow := legendreSym.eq_pow (p := 7) 6
  have h37 : (7 : ℕ) / 2 = 3 := rfl
  rw [h37] at hpow
  rcases legendreSym.eq_one_or_neg_one (p := 7) (a := 6) hne0 with hpos | hneg
  · rw [hpos] at hpow; exact absurd (by simpa using hpow) hbad
  · exact hneg

private lemma neg_one_pow_mul_legendreSym_neg_one_w39 {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    (-1 : ℤ) ^ (p / 2) * @legendreSym p ⟨hp⟩ (-1) = 1 := by
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h2 | ho
    · omega
    · exact ho
  have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hmod4 with h1 | h3
  · rw [(legendreSym_neg_one_mod4_w39 hp hp3).1 h1, mul_one]
    have heven : (p / 2) % 2 = 0 := by omega
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero heven
    rw [hk, pow_mul]; norm_num
  · rw [(legendreSym_neg_one_mod4_w39 hp hp3).2 h3]
    have hodd : p / 2 = 2 * (p / 4) + 1 := by omega
    rw [hodd, pow_add, pow_mul]; norm_num

private lemma legendreSym_neg_three_eq_mod3_w39 {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (hp_mod3 : p % 3 = 2) : @legendreSym p ⟨hp⟩ (-3) = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hqr := legendreSym.quadratic_reciprocity' (p := p) (q := 3) (by omega) (by decide)
  have h32 : 3 / 2 = 1 := rfl
  rw [h32, mul_one] at hqr
  push_cast at hqr
  have hmul : legendreSym p (-3) = legendreSym p (-1) * legendreSym p 3 := by
    have : (-3 : ℤ) = (-1 : ℤ) * 3 := by norm_num
    rw [this, legendreSym.mul]
  have hp3_eq : legendreSym 3 (p : ℤ) = -1 := by
    have hcast : ((p : ℤ) : ZMod 3) = ((2 : ℤ) : ZMod 3) := by
      have : (p : ZMod 3) = (2 : ZMod 3) := by rw [← ZMod.natCast_mod p 3, hp_mod3]; rfl
      simpa using this
    rw [legendreSym, hcast]
    exact legendreSym_three_two_w39
  have hsign := neg_one_pow_mul_legendreSym_neg_one_w39 hp hp3
  have hsq : (-1 : ℤ) ^ (p / 2) * (-1 : ℤ) ^ (p / 2) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hneg1_eq : legendreSym p (-1) = (-1 : ℤ) ^ (p / 2) := by
    calc
      legendreSym p (-1) = ((-1 : ℤ) ^ (p / 2) * (-1 : ℤ) ^ (p / 2)) * legendreSym p (-1) := by
        rw [hsq, one_mul]
      _ = (-1 : ℤ) ^ (p / 2) * ((-1 : ℤ) ^ (p / 2) * legendreSym p (-1)) := by ring
      _ = (-1 : ℤ) ^ (p / 2) * 1 := by rw [hsign]
      _ = (-1 : ℤ) ^ (p / 2) := mul_one _
  rw [hmul, hneg1_eq, ← hqr, hp3_eq]

private lemma legendreSym_neg_seven_eq_mod7_w39 {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (hp_mod7 : p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6) : @legendreSym p ⟨hp⟩ (-7) = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hqr := legendreSym.quadratic_reciprocity' (p := p) (q := 7) (by omega) (by decide)
  have h72 : 7 / 2 = 3 := rfl
  rw [h72] at hqr
  have hpow3 : (-1 : ℤ) ^ (p / 2 * 3) = (-1 : ℤ) ^ (p / 2) := by
    rw [mul_comm, pow_mul]; norm_num
  rw [hpow3] at hqr
  push_cast at hqr
  have hmul : legendreSym p (-7) = legendreSym p (-1) * legendreSym p 7 := by
    have : (-7 : ℤ) = (-1 : ℤ) * 7 := by norm_num
    rw [this, legendreSym.mul]
  have hp7_eq : legendreSym 7 (p : ℤ) = -1 := by
    rcases hp_mod7 with h3 | h5 | h6
    · have hcast : ((p : ℤ) : ZMod 7) = ((3 : ℤ) : ZMod 7) := by
        have : (p : ZMod 7) = (3 : ZMod 7) := by rw [← ZMod.natCast_mod p 7, h3]; rfl
        simpa using this
      rw [legendreSym, hcast]; exact legendreSym_seven_three_w39
    · have hcast : ((p : ℤ) : ZMod 7) = ((5 : ℤ) : ZMod 7) := by
        have : (p : ZMod 7) = (5 : ZMod 7) := by rw [← ZMod.natCast_mod p 7, h5]; rfl
        simpa using this
      rw [legendreSym, hcast]; exact legendreSym_seven_five_w39
    · have hcast : ((p : ℤ) : ZMod 7) = ((6 : ℤ) : ZMod 7) := by
        have : (p : ZMod 7) = (6 : ZMod 7) := by rw [← ZMod.natCast_mod p 7, h6]; rfl
        simpa using this
      rw [legendreSym, hcast]; exact legendreSym_seven_six_w39
  have hsign := neg_one_pow_mul_legendreSym_neg_one_w39 hp hp3
  have hsq : (-1 : ℤ) ^ (p / 2) * (-1 : ℤ) ^ (p / 2) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hneg1_eq : legendreSym p (-1) = (-1 : ℤ) ^ (p / 2) := by
    calc
      legendreSym p (-1) = ((-1 : ℤ) ^ (p / 2) * (-1 : ℤ) ^ (p / 2)) * legendreSym p (-1) := by
        rw [hsq, one_mul]
      _ = (-1 : ℤ) ^ (p / 2) * ((-1 : ℤ) ^ (p / 2) * legendreSym p (-1)) := by ring
      _ = (-1 : ℤ) ^ (p / 2) * 1 := by rw [hsign]
      _ = (-1 : ℤ) ^ (p / 2) := mul_one _
  rw [hmul, hneg1_eq, ← hqr, hp7_eq]

private lemma legendreSym_five_eq_mod5_w39 {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (hp_mod5 : p % 5 = 2 ∨ p % 5 = 3) : @legendreSym p ⟨hp⟩ 5 = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hqr := legendreSym.quadratic_reciprocity' (p := p) (q := 5) (by omega) (by decide)
  have h52 : 5 / 2 = 2 := rfl
  rw [h52] at hqr
  have hpow2 : (-1 : ℤ) ^ (p / 2 * 2) = 1 := by rw [mul_comm, pow_mul]; norm_num
  rw [hpow2, one_mul] at hqr
  push_cast at hqr
  rw [← hqr]
  rcases hp_mod5 with h2 | h3
  · have hcast : ((p : ℤ) : ZMod 5) = ((2 : ℤ) : ZMod 5) := by
      have : (p : ZMod 5) = (2 : ZMod 5) := by rw [← ZMod.natCast_mod p 5, h2]; rfl
      simpa using this
    rw [legendreSym, hcast]; exact legendreSym_five_two_w39
  · have hcast : ((p : ℤ) : ZMod 5) = ((3 : ℤ) : ZMod 5) := by
      have : (p : ZMod 5) = (3 : ZMod 5) := by rw [← ZMod.natCast_mod p 5, h3]; rfl
      simpa using this
    rw [legendreSym, hcast]; exact legendreSym_five_three_w39

private lemma circuit_a_eq_one_of_mod4_w39 {m : ℕ} (c : MCircuitW39 m) (j : Fin m)
    (hmod4 : c.x j % 4 = 1) : c.a j = 1 := by
  have ha1 := c.ha_pos j
  by_contra hne
  have ha2 : 2 ≤ c.a j := by omega
  have h4 : 4 ∣ c.x j + 1 := dvd_trans (by simpa using Nat.pow_dvd_pow 2 ha2) (c.hx_val j).1
  omega

/-- **Headline Theorem 2 (`[MB2B]` + Universal All-`k`, All-`q`, & `m`-Circuit QR Prime-Factor Exclusions)**:
1. **Master QR Prime-Factor Exclusion**: `∀ p` prime, `∀ C : ℤ`, `∀ A M X : ℕ`,
   `legendreSym p (-C) = -1 → ((M * X : ℕ) : ℤ) = (A : ℤ)^2 + C → ¬ p ∣ X`!
2. **Universal All-`t` Even-Step (`2t`) & Odd-Step (`2t + 1`) Constant-`v` QR Exclusions**:
   For ANY `t, q, v, w, y_0, x_f` with `q < 2^v`:
   - Even `2t`-step: `2^{2vt - v + w} x_{2t} = q^{2t} y_0^2 + (2^{2vt} - q^{2t})` &
     `legendreSym p (-(2^{2vt} - q^{2t})) = -1` ⇒ `¬ p ∣ x_{2t}`;
   - Odd `(2t+1)`-step: `2^{2vt + w} x_{2t+1} = q^{2t+1} y_0^2 + (2^{v(2t+1)} - q^{2t+1})` &
     `legendreSym p (-(q * (2^{v(2t+1)} - q^{2t+1}))) = -1` ⇒ `¬ p ∣ x_{2t+1}`!
3. **Explicit `50%`-Prime Residue-Class Laws (`3x+1`, `5x+1`, `3x-1`, & `4`-Step Twin)**:
   - `3x + 1` `1`-step (`4 x_1 = 3 y_0^2 + 1`): EVERY odd prime `p ≡ 2 (mod 3)` satisfies `¬ p ∣ x_1`!
   - `[MB2B]` `3x + 1` `2`-step (`4 x_1 = 3 y_0^2 + 1 ∧ 2^{v_1} x_2 = 3 x_1 + 1`):
     EVERY odd prime `p ≡ 3, 5, 6 (mod 7)` satisfies `¬ p ∣ x_2`!
   - **Surprise `5x + 1` Twin** (`2 x_1 = 5 y_0^2 + 1 ∧ 2^{v_1} x_2 = 5 x_1 + 1`):
     EVERY odd prime `p ≡ 3, 5, 6 (mod 7)` ALSO satisfies `¬ p ∣ x_2`!
   - **Surprise `4`-Step `(2, 2, 2, v_3)` `3x + 1` Twin** (`4^4 - 3^4 = 5^2 · 7`):
     EVERY odd prime `p ≠ 5` with `p ≡ 3, 5, 6 (mod 7)` satisfies `¬ p ∣ x_4`!
   - **`3x - 1` `2`-Step** (`2 x_1 + 1 = 3 y_0^2 ∧ 2^{v_1} x_2 + 1 = 3 x_1`):
     EVERY odd prime `p ≡ 2, 3 (mod 5)` satisfies `¬ p ∣ x_2`!
   - **`3x + 1` `3`-Step `(2, 2, v_2)`**: EVERY odd prime `p` with `legendreSym p (-111) = -1` satisfies `¬ p ∣ x_3`!
4. **Global `3x + 1` `m`-Circuit Square-Valley Prime-Factor Law (`∀ m ≥ 1`)**:
   On ANY `m`-circuit `c`, if valley `c.x j = y^2` is an odd square:
   - `c.a j = 1 ∧ c.d j = 1` AND EVERY odd prime `p ∣ c.x (next j)` satisfies `p % 3 = 1`!
   - If additionally `c.x (next j) % 4 = 1`, then EVERY odd prime `p ∣ c.x (next (next j))` satisfies
     `p % 7 ≠ 3 ∧ p % 7 ≠ 5 ∧ p % 7 ≠ 6`! -/
theorem universal_zero_census_all_k_all_q_qr_prime_factor_exclusions_and_m_circuit_square_valleys :
    (∀ {p : ℕ} (hp : Nat.Prime p) {C : ℤ} {A M X : ℕ},
      @legendreSym p ⟨hp⟩ (-C) = -1 → ((M * X : ℕ) : ℤ) = (A : ℤ) ^ 2 + C → ¬ p ∣ X) ∧
    (∀ {p t q v w y0 xf : ℕ} (hp : Nat.Prime p), 1 ≤ t → q < 2 ^ v →
      2 ^ (2 * v * t - v + w) * xf = q ^ (2 * t) * y0 ^ 2 + (2 ^ (2 * v * t) - q ^ (2 * t)) →
      @legendreSym p ⟨hp⟩ (-((2 ^ (2 * v * t) - q ^ (2 * t) : ℕ) : ℤ)) = -1 → ¬ p ∣ xf) ∧
    (∀ {p t q v w y0 xf : ℕ} (hp : Nat.Prime p), q < 2 ^ v →
      2 ^ (2 * v * t + w) * xf = q ^ (2 * t + 1) * y0 ^ 2 + (2 ^ (v * (2 * t + 1)) - q ^ (2 * t + 1)) →
      @legendreSym p ⟨hp⟩ (-((q * (2 ^ (v * (2 * t + 1)) - q ^ (2 * t + 1)) : ℕ) : ℤ)) = -1 → ¬ p ∣ xf) ∧
    (∀ {p y0 x1 : ℕ}, Nat.Prime p → 3 ≤ p → p % 3 = 2 → 4 * x1 = 3 * y0 ^ 2 + 1 → ¬ p ∣ x1) ∧
    (∀ {p y0 x1 x2 v1 : ℕ}, Nat.Prime p → 3 ≤ p → (p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6) →
      4 * x1 = 3 * y0 ^ 2 + 1 → 2 ^ v1 * x2 = 3 * x1 + 1 → ¬ p ∣ x2) ∧
    (∀ {p y0 x1 x2 v1 : ℕ}, Nat.Prime p → 3 ≤ p → (p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6) →
      2 * x1 = 5 * y0 ^ 2 + 1 → 2 ^ v1 * x2 = 5 * x1 + 1 → ¬ p ∣ x2) ∧
    (∀ {p y0 x1 x2 x3 x4 v3 : ℕ}, Nat.Prime p → 3 ≤ p → p ≠ 5 → (p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6) →
      4 * x1 = 3 * y0 ^ 2 + 1 → 4 * x2 = 3 * x1 + 1 → 4 * x3 = 3 * x2 + 1 →
      2 ^ v3 * x4 = 3 * x3 + 1 → ¬ p ∣ x4) ∧
    (∀ {p y0 x1 x2 v1 : ℕ}, Nat.Prime p → 3 ≤ p → (p % 5 = 2 ∨ p % 5 = 3) →
      2 * x1 + 1 = 3 * y0 ^ 2 → 2 ^ v1 * x2 + 1 = 3 * x1 → ¬ p ∣ x2) ∧
    (∀ {p y0 x1 x2 x3 v2 : ℕ} (hp : Nat.Prime p), @legendreSym p ⟨hp⟩ (-111) = -1 →
      4 * x1 = 3 * y0 ^ 2 + 1 → 4 * x2 = 3 * x1 + 1 → 2 ^ v2 * x3 = 3 * x2 + 1 → ¬ p ∣ x3) ∧
    (∀ {m : ℕ} (c : MCircuitW39 m) (j : Fin m) {y : ℕ}, c.x j = y ^ 2 →
      c.a j = 1 ∧ c.d j = 1 ∧
      (∀ p : ℕ, Nat.Prime p → 3 ≤ p → p ∣ c.x (nextIdxW39 c.hm j) → p % 3 = 1) ∧
      (c.x (nextIdxW39 c.hm j) % 4 = 1 →
        ∀ p : ℕ, Nat.Prime p → 3 ≤ p → p ∣ c.x (nextIdxW39 c.hm (nextIdxW39 c.hm j)) →
          p % 7 ≠ 3 ∧ p % 7 ≠ 5 ∧ p % 7 ≠ 6)) := by
  refine ⟨fun {_} hp {_ _ _ _} hleg heq => qr_not_dvd_of_sq_add_w39 hp hleg heq,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Universal even-2t-step QR exclusion
    intro p t q v w y0 xf hp ht hqlt heq hleg
    have hsq : q ^ (2 * t) * y0 ^ 2 = (q ^ t * y0) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm t 2]
    rw [hsq] at heq
    have hZ : ((2 ^ (2 * v * t - v + w) * xf : ℕ) : ℤ) =
        ((q ^ t * y0 : ℕ) : ℤ) ^ 2 + ((2 ^ (2 * v * t) - q ^ (2 * t) : ℕ) : ℤ) := by
      exact_mod_cast heq
    exact qr_not_dvd_of_sq_add_w39 hp hleg hZ
  · -- Universal odd-(2t+1)-step QR exclusion
    intro p t q v w y0 xf hp hqlt heq hleg
    have hmul : (q * 2 ^ (2 * v * t + w)) * xf =
        (q ^ (t + 1) * y0) ^ 2 + q * (2 ^ (v * (2 * t + 1)) - q ^ (2 * t + 1)) := by
      have hqsq : q * (q ^ (2 * t + 1) * y0 ^ 2) = (q ^ (t + 1) * y0) ^ 2 := by
        rw [mul_pow, ← pow_mul]
        have : q * q ^ (2 * t + 1) = q ^ ((t + 1) * 2) := by
          symm
          rw [show (t + 1) * 2 = 1 + (2 * t + 1) by ring, pow_add, pow_one]
        calc
          q * (q ^ (2 * t + 1) * y0 ^ 2) = (q * q ^ (2 * t + 1)) * y0 ^ 2 := by ring
          _ = q ^ ((t + 1) * 2) * y0 ^ 2 := by rw [this]
      calc
        (q * 2 ^ (2 * v * t + w)) * xf = q * (2 ^ (2 * v * t + w) * xf) := by ring
        _ = q * (q ^ (2 * t + 1) * y0 ^ 2 + (2 ^ (v * (2 * t + 1)) - q ^ (2 * t + 1))) := by rw [heq]
        _ = q * (q ^ (2 * t + 1) * y0 ^ 2) + q * (2 ^ (v * (2 * t + 1)) - q ^ (2 * t + 1)) := by rw [mul_add]
        _ = (q ^ (t + 1) * y0) ^ 2 + q * (2 ^ (v * (2 * t + 1)) - q ^ (2 * t + 1)) := by rw [hqsq]
    have hZ : (((q * 2 ^ (2 * v * t + w)) * xf : ℕ) : ℤ) =
        ((q ^ (t + 1) * y0 : ℕ) : ℤ) ^ 2 +
          ((q * (2 ^ (v * (2 * t + 1)) - q ^ (2 * t + 1)) : ℕ) : ℤ) := by
      exact_mod_cast hmul
    exact qr_not_dvd_of_sq_add_w39 hp hleg hZ
  · -- 3x + 1 1-step: p % 3 = 2 → ¬ p ∣ x1
    intro p y0 x1 hp hp3 hpmod3 h1
    have hZ : ((12 * x1 : ℕ) : ℤ) = ((3 * y0 : ℕ) : ℤ) ^ 2 + (3 : ℤ) := by
      have : 12 * x1 = (3 * y0) ^ 2 + 3 := by
        calc 12 * x1 = 3 * (4 * x1) := by ring
        _ = 3 * (3 * y0 ^ 2 + 1) := by rw [h1]
        _ = (3 * y0) ^ 2 + 3 := by ring
      exact_mod_cast this
    exact qr_not_dvd_of_sq_add_w39 hp (legendreSym_neg_three_eq_mod3_w39 hp hp3 hpmod3) hZ
  · -- [MB2B] 3x + 1 2-step: p % 7 ∈ {3, 5, 6} → ¬ p ∣ x2
    intro p y0 x1 x2 v1 hp hp3 hpmod7 h1 h2
    have hZ : (((4 * 2 ^ v1) * x2 : ℕ) : ℤ) = ((3 * y0 : ℕ) : ℤ) ^ 2 + (7 : ℤ) := by
      have : (4 * 2 ^ v1) * x2 = (3 * y0) ^ 2 + 7 := by
        calc (4 * 2 ^ v1) * x2 = 4 * (2 ^ v1 * x2) := by ring
        _ = 4 * (3 * x1 + 1) := by rw [h2]
        _ = 3 * (4 * x1) + 4 := by ring
        _ = 3 * (3 * y0 ^ 2 + 1) + 4 := by rw [h1]
        _ = (3 * y0) ^ 2 + 7 := by ring
      exact_mod_cast this
    exact qr_not_dvd_of_sq_add_w39 hp (legendreSym_neg_seven_eq_mod7_w39 hp hp3 hpmod7) hZ
  · -- Surprise 5x + 1 2-step twin: p % 7 ∈ {3, 5, 6} → ¬ p ∣ x2
    intro p y0 x1 x2 v1 hp hp3 hpmod7 h1 h2
    have hZ : (((2 * 2 ^ v1) * x2 : ℕ) : ℤ) = ((5 * y0 : ℕ) : ℤ) ^ 2 + (7 : ℤ) := by
      have : (2 * 2 ^ v1) * x2 = (5 * y0) ^ 2 + 7 := by
        calc (2 * 2 ^ v1) * x2 = 2 * (2 ^ v1 * x2) := by ring
        _ = 2 * (5 * x1 + 1) := by rw [h2]
        _ = 5 * (2 * x1) + 2 := by ring
        _ = 5 * (5 * y0 ^ 2 + 1) + 2 := by rw [h1]
        _ = (5 * y0) ^ 2 + 7 := by ring
      exact_mod_cast this
    exact qr_not_dvd_of_sq_add_w39 hp (legendreSym_neg_seven_eq_mod7_w39 hp hp3 hpmod7) hZ
  · -- Surprise 4-step (2, 2, 2, v3) 3x + 1 twin: 4^4 - 3^4 = 175 = 5^2 * 7!
    intro p y0 x1 x2 x3 x4 v3 hp hp3 hpne5 hpmod7 h1 h2 h3 h4
    have hcomb : (64 * 2 ^ v3) * x4 = (9 * y0) ^ 2 + 175 := by
      calc
        (64 * 2 ^ v3) * x4 = 64 * (2 ^ v3 * x4) := by ring
        _ = 64 * (3 * x3 + 1) := by rw [h4]
        _ = 48 * (4 * x3) + 64 := by ring
        _ = 48 * (3 * x2 + 1) + 64 := by rw [h3]
        _ = 36 * (4 * x2) + 112 := by ring
        _ = 36 * (3 * x1 + 1) + 112 := by rw [h2]
        _ = 27 * (4 * x1) + 148 := by ring
        _ = 27 * (3 * y0 ^ 2 + 1) + 148 := by rw [h1]
        _ = (9 * y0) ^ 2 + 175 := by ring
    have hZ : (((64 * 2 ^ v3) * x4 : ℕ) : ℤ) = ((9 * y0 : ℕ) : ℤ) ^ 2 + (175 : ℤ) := by
      exact_mod_cast hcomb
    have hleg175 : @legendreSym p ⟨hp⟩ (-175) = -1 := by
      have : Fact p.Prime := ⟨hp⟩
      have hfac : (-175 : ℤ) = (5 : ℤ) * 5 * (-7) := by norm_num
      rw [hfac, legendreSym.mul, legendreSym.mul]
      have h5ne : ((5 : ℤ) : ZMod p) ≠ 0 := by
        intro h
        have hd : p ∣ 5 := (ZMod.natCast_eq_zero_iff 5 p).mp (by simpa using h)
        have hle := Nat.le_of_dvd (by norm_num) hd
        have : p = 5 := by
          have := (Nat.prime_five.eq_one_or_self_of_dvd p hd)
          omega
        exact hpne5 this
      have h5sq : legendreSym p 5 * legendreSym p 5 = 1 := by
        rcases legendreSym.eq_one_or_neg_one p h5ne with h | h <;> rw [h] <;> norm_num
      rw [h5sq, one_mul]
      exact legendreSym_neg_seven_eq_mod7_w39 hp hp3 hpmod7
    exact qr_not_dvd_of_sq_add_w39 hp hleg175 hZ
  · -- 3x - 1 2-step: p % 5 ∈ {2, 3} → ¬ p ∣ x2
    intro p y0 x1 x2 v1 hp hp3 hpmod5 h1 h2
    have hZ : (((2 * 2 ^ v1) * x2 : ℕ) : ℤ) = ((3 * y0 : ℕ) : ℤ) ^ 2 + (-5 : ℤ) := by
      have hnat : (2 * 2 ^ v1) * x2 + 5 = (3 * y0) ^ 2 := by
        calc
          (2 * 2 ^ v1) * x2 + 5 = 2 * (2 ^ v1 * x2 + 1) + 3 := by ring
          _ = 2 * (3 * x1) + 3 := by rw [h2]
          _ = 3 * (2 * x1 + 1) := by ring
          _ = 3 * (3 * y0 ^ 2) := by rw [h1]
          _ = (3 * y0) ^ 2 := by ring
      have hcast : (((2 * 2 ^ v1) * x2 + 5 : ℕ) : ℤ) = (((3 * y0) ^ 2 : ℕ) : ℤ) := by
        exact_mod_cast hnat
      push_cast at hcast ⊢
      linarith
    have hleg : @legendreSym p ⟨hp⟩ (-(-5 : ℤ)) = -1 := by
      simpa using legendreSym_five_eq_mod5_w39 hp hp3 hpmod5
    exact qr_not_dvd_of_sq_add_w39 hp hleg hZ
  · -- 3x + 1 3-step (2, 2, v2): (-111/p) = -1 → ¬ p ∣ x3
    intro p y0 x1 x2 x3 v2 hp hleg h1 h2 h3
    have hcomb : (48 * 2 ^ v2) * x3 = (9 * y0) ^ 2 + 111 := by
      calc
        (48 * 2 ^ v2) * x3 = 48 * (2 ^ v2 * x3) := by ring
        _ = 48 * (3 * x2 + 1) := by rw [h3]
        _ = 36 * (4 * x2) + 48 := by ring
        _ = 36 * (3 * x1 + 1) + 48 := by rw [h2]
        _ = 27 * (4 * x1) + 84 := by ring
        _ = 27 * (3 * y0 ^ 2 + 1) + 84 := by rw [h1]
        _ = (9 * y0) ^ 2 + 111 := by ring
    have hZ : (((48 * 2 ^ v2) * x3 : ℕ) : ℤ) = ((9 * y0 : ℕ) : ℤ) ^ 2 + (111 : ℤ) := by
      exact_mod_cast hcomb
    exact qr_not_dvd_of_sq_add_w39 hp hleg hZ
  · -- Global m-circuit square-valley prime-factor law!
    intro m c j y hxy
    have hy_odd : y % 2 = 1 := by
      have ho := c.hx_odd j
      rw [hxy, sq, Nat.mul_mod] at ho
      rcases (by omega : y % 2 = 0 ∨ y % 2 = 1) with h0 | h1
      · rw [h0] at ho; omega
      · exact h1
    have hy2_mod8 : y ^ 2 % 8 = 1 := by
      have : y % 8 = 1 ∨ y % 8 = 3 ∨ y % 8 = 5 ∨ y % 8 = 7 := by omega
      rw [sq, Nat.mul_mod]; rcases this with h | h | h | h <;> rw [h]
    have ha1 : c.a j = 1 := circuit_a_eq_one_of_mod4_w39 c j (by rw [hxy]; omega)
    have hstep1 := c.hstep j
    change c.x (nextIdxW39 c.hm j) * 2 ^ (c.a j + c.d j) =
        3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j)) at hstep1
    rw [ha1, hxy] at hstep1
    norm_num at hstep1
    have hd1 : c.d j = 1 := by
      have hpos := c.hd_pos j
      by_contra hne
      have hd2 : 2 ≤ c.d j := by omega
      have h8dvd : 8 ∣ 2 ^ (1 + c.d j) := by
        simpa using Nat.pow_dvd_pow 2 (by omega : 3 ≤ 1 + c.d j)
      have h0 : (c.x (nextIdxW39 c.hm j) * 2 ^ (1 + c.d j)) % 8 = 0 :=
        Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h8dvd _)
      rw [hstep1] at h0
      omega
    have h4x1 : 4 * c.x (nextIdxW39 c.hm j) = 3 * y ^ 2 + 1 := by
      rw [hd1] at hstep1; norm_num at hstep1; linarith
    refine ⟨ha1, hd1, ?_, ?_⟩
    · intro p hp hp3 hpdvd
      have hnot2 : p % 3 ≠ 2 := by
        intro h2
        have hZ : ((12 * c.x (nextIdxW39 c.hm j) : ℕ) : ℤ) = ((3 * y : ℕ) : ℤ) ^ 2 + (3 : ℤ) := by
          have : 12 * c.x (nextIdxW39 c.hm j) = (3 * y) ^ 2 + 3 := by linarith
          exact_mod_cast this
        exact qr_not_dvd_of_sq_add_w39 hp (legendreSym_neg_three_eq_mod3_w39 hp hp3 h2) hZ hpdvd
      have hnot0 : p % 3 ≠ 0 := by
        intro h0
        have hp3_eq : p = 3 := by
          have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
          rcases hp.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
        subst hp3_eq
        have h3_dvd : 3 ∣ 4 * c.x (nextIdxW39 c.hm j) := dvd_mul_of_dvd_right hpdvd 4
        rw [h4x1] at h3_dvd
        omega
      omega
    · intro hx1_mod4 p hp hp3 hpdvd
      have ha_next : c.a (nextIdxW39 c.hm j) = 1 :=
        circuit_a_eq_one_of_mod4_w39 c (nextIdxW39 c.hm j) hx1_mod4
      have hstep2 := c.hstep (nextIdxW39 c.hm j)
      change c.x (nextIdxW39 c.hm (nextIdxW39 c.hm j)) *
          2 ^ (c.a (nextIdxW39 c.hm j) + c.d (nextIdxW39 c.hm j)) =
        3 ^ (c.a (nextIdxW39 c.hm j)) * c.x (nextIdxW39 c.hm j) +
          (3 ^ (c.a (nextIdxW39 c.hm j)) - 2 ^ (c.a (nextIdxW39 c.hm j))) at hstep2
      rw [ha_next] at hstep2
      norm_num at hstep2
      have h2x2 : 2 ^ (1 + c.d (nextIdxW39 c.hm j)) *
          c.x (nextIdxW39 c.hm (nextIdxW39 c.hm j)) = 3 * c.x (nextIdxW39 c.hm j) + 1 := by
        linarith
      have hnot : ¬ (p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6) := by
        intro h356
        have hZ : (((4 * 2 ^ (1 + c.d (nextIdxW39 c.hm j))) *
            c.x (nextIdxW39 c.hm (nextIdxW39 c.hm j)) : ℕ) : ℤ) =
            ((3 * y : ℕ) : ℤ) ^ 2 + (7 : ℤ) := by
          have : (4 * 2 ^ (1 + c.d (nextIdxW39 c.hm j))) *
              c.x (nextIdxW39 c.hm (nextIdxW39 c.hm j)) = (3 * y) ^ 2 + 7 := by
            calc
              (4 * 2 ^ (1 + c.d (nextIdxW39 c.hm j))) *
                  c.x (nextIdxW39 c.hm (nextIdxW39 c.hm j))
                  = 4 * (2 ^ (1 + c.d (nextIdxW39 c.hm j)) *
                      c.x (nextIdxW39 c.hm (nextIdxW39 c.hm j))) := by ring
              _ = 4 * (3 * c.x (nextIdxW39 c.hm j) + 1) := by rw [h2x2]
              _ = 3 * (4 * c.x (nextIdxW39 c.hm j)) + 4 := by ring
              _ = 3 * (3 * y ^ 2 + 1) + 4 := by rw [h4x1]
              _ = (3 * y) ^ 2 + 7 := by ring
          exact_mod_cast this
        exact qr_not_dvd_of_sq_add_w39 hp (legendreSym_neg_seven_eq_mod7_w39 hp hp3 h356) hZ hpdvd
      exact ⟨fun h => hnot (Or.inl h), fun h => hnot (Or.inr (Or.inl h)),
        fun h => hnot (Or.inr (Or.inr h))⟩

-- ============================================================================
-- §4. HEADLINE THEOREM 3: ALL-`t ≥ 0` ODD-STEP `(2t + 1)`-STEP `3x + 1` SQUARE
--     PARITY DICHOTOMY & UNCONDITIONAL INFINITE PELL FAMILY (`(2 + √3)^n`)
-- ============================================================================

/-- Fundamental Pell sequence `(u_n, v_n)` for `u^2 - 3 v^2 = 1`: `(2 + √3)^n`. -/
def pellUV3W39 : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | n + 1 =>
      let p := pellUV3W39 n
      (2 * p.1 + 3 * p.2, p.1 + 2 * p.2)

private lemma pellUV3_norm_w39 (n : ℕ) :
    (pellUV3W39 n).1 ^ 2 = 3 * (pellUV3W39 n).2 ^ 2 + 1 := by
  induction n with
  | zero => decide
  | succ k ih =>
      simp only [pellUV3W39]
      nlinarith

private lemma pellUV3_pos_w39 (n : ℕ) :
    1 ≤ (pellUV3W39 n).1 ∧ (1 ≤ n → 2 ≤ (pellUV3W39 n).1 ∧ 1 ≤ (pellUV3W39 n).2) := by
  induction n with
  | zero => exact ⟨by decide, fun h => by omega⟩
  | succ k ih =>
      simp only [pellUV3W39]
      have h1 := ih.1
      exact ⟨by omega, fun _ => ⟨by omega, by omega⟩⟩

private lemma pellUV3_add_w39 (a b : ℕ) :
    (pellUV3W39 (a + b)).1 =
      (pellUV3W39 a).1 * (pellUV3W39 b).1 + 3 * (pellUV3W39 a).2 * (pellUV3W39 b).2 ∧
    (pellUV3W39 (a + b)).2 =
      (pellUV3W39 a).2 * (pellUV3W39 b).1 + (pellUV3W39 a).1 * (pellUV3W39 b).2 := by
  induction b with
  | zero => simp [pellUV3W39]
  | succ k ih =>
      rw [← Nat.add_assoc]
      simp only [pellUV3W39, ih.1, ih.2]
      constructor <;> ring

private lemma pellUV3_sub_v_w39 {i j : ℕ} (hij : i ≤ j) :
    ((pellUV3W39 (j - i)).2 : ℤ) =
      ((pellUV3W39 j).2 : ℤ) * ((pellUV3W39 i).1 : ℤ) -
      ((pellUV3W39 j).1 : ℤ) * ((pellUV3W39 i).2 : ℤ) := by
  set d := j - i
  have hj : j = i + d := by omega
  rw [hj]
  have hadd := pellUV3_add_w39 i d
  have hnorm : ((pellUV3W39 i).1 : ℤ) ^ 2 - 3 * ((pellUV3W39 i).2 : ℤ) ^ 2 = 1 := by
    have := pellUV3_norm_w39 i
    have hZ : ((pellUV3W39 i).1 : ℤ) ^ 2 = 3 * ((pellUV3W39 i).2 : ℤ) ^ 2 + 1 := by
      exact_mod_cast this
    linarith
  have h1 : ((pellUV3W39 (i + d)).1 : ℤ) =
      ((pellUV3W39 i).1 : ℤ) * ((pellUV3W39 d).1 : ℤ) +
        3 * ((pellUV3W39 i).2 : ℤ) * ((pellUV3W39 d).2 : ℤ) := by exact_mod_cast hadd.1
  have h2 : ((pellUV3W39 (i + d)).2 : ℤ) =
      ((pellUV3W39 i).2 : ℤ) * ((pellUV3W39 d).1 : ℤ) +
        ((pellUV3W39 i).1 : ℤ) * ((pellUV3W39 d).2 : ℤ) := by exact_mod_cast hadd.2
  rw [h1, h2]
  linear_combination -((pellUV3W39 d).2 : ℤ) * hnorm

/-- Pigeonhole mod `M`: for EVERY `M ≥ 1`, there exists `d ≥ 1` with `M ∣ (pellUV3W39 d).2`! -/
private lemma exists_pellUV3_dvd_w39 {M : ℕ} (hM : 1 ≤ M) :
    ∃ d : ℕ, 1 ≤ d ∧ M ∣ (pellUV3W39 d).2 := by
  let f : Fin (M * M + 1) → Fin M × Fin M := fun k =>
    (⟨(pellUV3W39 k.1).1 % M, Nat.mod_lt _ (by omega)⟩,
     ⟨(pellUV3W39 k.1).2 % M, Nat.mod_lt _ (by omega)⟩)
  have hcard : Fintype.card (Fin M × Fin M) < Fintype.card (Fin (M * M + 1)) := by
    simp
  obtain ⟨k1, k2, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hneq : k1.1 ≠ k2.1 := fun h => hne (Fin.ext h)
  have hpair : ∀ i j : ℕ, i < j →
      (pellUV3W39 i).1 % M = (pellUV3W39 j).1 % M →
      (pellUV3W39 i).2 % M = (pellUV3W39 j).2 % M →
      ∃ d : ℕ, 1 ≤ d ∧ M ∣ (pellUV3W39 d).2 := by
    intro i j hij hu hv
    refine ⟨j - i, by omega, ?_⟩
    have hsub := pellUV3_sub_v_w39 (le_of_lt hij)
    have hmod_dvd : ∀ {a b : ℕ}, a % M = b % M → (M : ℤ) ∣ (b : ℤ) - (a : ℤ) := by
      intro a b hab
      refine ⟨((b / M : ℕ) : ℤ) - ((a / M : ℕ) : ℤ), ?_⟩
      have haZ : (M : ℤ) * ((a / M : ℕ) : ℤ) + ((a % M : ℕ) : ℤ) = (a : ℤ) := by
        exact_mod_cast Nat.div_add_mod a M
      have hbZ : (M : ℤ) * ((b / M : ℕ) : ℤ) + ((b % M : ℕ) : ℤ) = (b : ℤ) := by
        exact_mod_cast Nat.div_add_mod b M
      have habZ : ((a % M : ℕ) : ℤ) = ((b % M : ℕ) : ℤ) := by exact_mod_cast hab
      linarith
    have hMu : (M : ℤ) ∣ ((pellUV3W39 j).1 : ℤ) - ((pellUV3W39 i).1 : ℤ) := hmod_dvd hu
    have hMv : (M : ℤ) ∣ ((pellUV3W39 j).2 : ℤ) - ((pellUV3W39 i).2 : ℤ) := hmod_dvd hv
    have hMdvdZ : (M : ℤ) ∣ ((pellUV3W39 (j - i)).2 : ℤ) := by
      rw [hsub]
      have hid : ((pellUV3W39 j).2 : ℤ) * ((pellUV3W39 i).1 : ℤ) -
          ((pellUV3W39 j).1 : ℤ) * ((pellUV3W39 i).2 : ℤ) =
          (((pellUV3W39 j).2 : ℤ) - ((pellUV3W39 i).2 : ℤ)) * ((pellUV3W39 i).1 : ℤ) -
          (((pellUV3W39 j).1 : ℤ) - ((pellUV3W39 i).1 : ℤ)) * ((pellUV3W39 i).2 : ℤ) := by ring
      rw [hid]
      exact dvd_sub (dvd_mul_of_dvd_left hMv _) (dvd_mul_of_dvd_left hMu _)
    exact Int.ofNat_dvd.mp hMdvdZ
  have hu : (pellUV3W39 k1.1).1 % M = (pellUV3W39 k2.1).1 % M := congrArg (fun p => p.1.1) hfeq
  have hv : (pellUV3W39 k1.1).2 % M = (pellUV3W39 k2.1).2 % M := congrArg (fun p => p.2.1) hfeq
  rcases lt_or_gt_of_ne hneq with hlt | hgt
  · exact hpair k1.1 k2.1 hlt hu hv
  · exact hpair k2.1 k1.1 hgt hu.symm hv.symm

/-- Extract exact `2`-adic valuation and odd part of any even positive integer `Z`. -/
private lemma extract_even_pow_odd_w39 :
    ∀ Z : ℕ, 1 ≤ Z → 2 ∣ Z → ∃ s y : ℕ, 1 ≤ s ∧ y % 2 = 1 ∧ Z = 2 ^ s * y := by
  intro Z
  induction Z using Nat.strong_induction_on with
  | ind n ih =>
    intro hn h2
    obtain ⟨m, hm⟩ := h2
    have hm_pos : 1 ≤ m := by omega
    have hm_lt : m < n := by omega
    by_cases hmod : m % 2 = 1
    · exact ⟨1, m, le_refl 1, hmod, by rw [pow_one]; exact hm⟩
    · have h2m : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
      obtain ⟨s, y, hs, hy, hmy⟩ := ih m hm_lt hm_pos h2m
      refine ⟨s + 1, y, by omega, hy, ?_⟩
      rw [hm, hmy, pow_succ]; ring

/-- Iterated Pell orbit `(X_n, Y_n)` for `X^2 - 3 Y^2 = 4^{2t+1} - 3^{2t+1}` starting at `(2^{2t+1}, 3^t)`. -/
def pellOrbitOddStepW39 (t u v : ℕ) : ℕ → ℕ × ℕ
  | 0 => (2 ^ (2 * t + 1), 3 ^ t)
  | n + 1 =>
      let p := pellOrbitOddStepW39 t u v n
      (u * p.1 + 3 * v * p.2, v * p.1 + u * p.2)

/-- **Headline Theorem 3 (Complete All-`t ≥ 0` Odd-Step `(2t + 1)`-Step `3x + 1` Square Parity Dichotomy
& Unconditional Infinite Pell Family — `[MB2C]` + All-`t` Generalization!)**:
1. **Unconditional All-`t ≥ 0` Odd-`v_{2t}` Kill (`mod 3`)**:
   For EVERY `t ≥ 0`, `s ≥ 1`, and `y_0, y_f : ℕ`,
   `2 ^ (4 * t + (2 * s - 1)) * y_f ^ 2 ≠ 3 ^ (2 * t + 1) * y_0 ^ 2 + (4 ^ (2 * t + 1) - 3 ^ (2 * t + 1))`!
   (Specializing `t = 1` kills ALL odd `v_2` on `3`-step `(2, 2, v_2)` `[MB2C]`!)
2. **Exact `3`-Step `(2, 2, 2s)` Pell Equivalence (`X^2 - 3 Y^2 = 37`)**:
   `2 ^ (4 + 2 * s) * y_3 ^ 2 = 27 * y_0 ^ 2 + 37 ↔ (2 ^ (s + 2) * y_3) ^ 2 = 3 * (3 * y_0) ^ 2 + 37`!
3. **Algebraic Pell Unit `(u_{12}, v_{12}) = (3650401, 2107560)` Generating BOTH Report `MB` Giant Pell Witnesses**:
   `3650401 ^ 2 = 3 * 2107560 ^ 2 + 1`, `24 ∣ 2107560`, mapping `(8, 3) ↦ (16 * 3010703, 3 * 9270561)`
   AND `(-8, 3) ↦ (-32 * 319849, -3 * 1969759)`!
4. **UNCONDITIONAL ALL-`t ≥ 0` INFINITE EXISTENCE THEOREM (`∀ t : ℕ, ∀ N : ℕ`)**:
   For EVERY odd step count `2 * t + 1` (`1, 3, 5, 7, ...`) and EVERY lower bound `N : ℕ`, there EXIST
   odd `y_0 > N`, odd `y_f ≥ 1`, `s ≥ 1`, and an exact odd `(2t + 1)`-step `3x + 1` Syracuse orbit
   `x : ℕ → ℕ` such that `x 0 = y_0 ^ 2`, `∀ j ≤ 2 * t, x j % 2 = 1`,
   `∀ j < 2 * t, 4 * x (j + 1) = 3 * x j + 1`, and `3 * x (2 * t) + 1 = 2 ^ (2 * s) * y_f ^ 2`!
   (Completing the razor-sharp all-`k` even-vs-odd parity dichotomy with Wave 38's all-`2t` uniqueness!) -/
theorem universal_zero_census_all_odd_step_square_to_square_parity_dichotomy_and_infinite_pell_family :
    (∀ {t s y0 yf : ℕ}, 1 ≤ s →
      2 ^ (4 * t + (2 * s - 1)) * yf ^ 2 ≠
        3 ^ (2 * t + 1) * y0 ^ 2 + (4 ^ (2 * t + 1) - 3 ^ (2 * t + 1))) ∧
    (∀ {s y0 y3 : ℕ},
      2 ^ (4 + 2 * s) * y3 ^ 2 = 27 * y0 ^ 2 + 37 ↔
        (2 ^ (s + 2) * y3) ^ 2 = 3 * (3 * y0) ^ 2 + 37) ∧
    (3650401 ^ 2 = 3 * 2107560 ^ 2 + 1 ∧ 24 ∣ 2107560 ∧
      3650401 * 8 + 3 * 2107560 * 3 = 16 * 3010703 ∧
      2107560 * 8 + 3650401 * 3 = 3 * 9270561 ∧
      (3650401 : ℤ) * (-8) + 3 * 2107560 * 3 = -(32 * 319849 : ℤ) ∧
      (2107560 : ℤ) * (-8) + 3650401 * 3 = -(3 * 1969759 : ℤ)) ∧
    (∀ t N : ℕ, ∃ y0 yf s : ℕ, ∃ x : ℕ → ℕ,
      N < y0 ∧ y0 % 2 = 1 ∧ yf % 2 = 1 ∧ 1 ≤ s ∧
      x 0 = y0 ^ 2 ∧
      (∀ j ≤ 2 * t, x j % 2 = 1) ∧
      (∀ j < 2 * t, 4 * x (j + 1) = 3 * x j + 1) ∧
      3 * x (2 * t) + 1 = 2 ^ (2 * s) * yf ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: All-t odd-v_{2t} kill mod 3
    intro t s y0 yf hs heq
    have h4mod3 : 4 ^ (2 * t + 1) % 3 = 1 := by
      rw [Nat.pow_mod]; norm_num
    have h3dvd : 3 ∣ 3 ^ (2 * t + 1) := dvd_pow_self 3 (by omega)
    have h3lt4 : 3 ^ (2 * t + 1) < 4 ^ (2 * t + 1) :=
      Nat.pow_lt_pow_left (by decide : 3 < 4) (by omega)
    have hrhs_mod3 : (3 ^ (2 * t + 1) * y0 ^ 2 + (4 ^ (2 * t + 1) - 3 ^ (2 * t + 1))) % 3 = 1 := by
      have hsub : (4 ^ (2 * t + 1) - 3 ^ (2 * t + 1)) % 3 = 1 := by
        obtain ⟨k, hk⟩ := h3dvd
        omega
      have hm0 : (3 ^ (2 * t + 1) * y0 ^ 2) % 3 = 0 :=
        Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h3dvd _)
      rw [Nat.add_mod, hm0, hsub]
    have h2pow_mod3 : 2 ^ (4 * t + (2 * s - 1)) % 3 = 2 := by
      have hexp : 4 * t + (2 * s - 1) = 2 * (2 * t + s - 1) + 1 := by omega
      rw [hexp, pow_add, pow_mul, pow_one, Nat.mul_mod, Nat.pow_mod]
      norm_num
    have hlhs_mod3 : (2 ^ (4 * t + (2 * s - 1)) * yf ^ 2) % 3 = (2 * (yf % 3) ^ 2) % 3 := by
      rw [Nat.mul_mod, h2pow_mod3, Nat.pow_mod, Nat.mul_mod_mod]
    rw [heq] at hlhs_mod3
    have hyf3 : yf % 3 = 0 ∨ yf % 3 = 1 ∨ yf % 3 = 2 := by omega
    rcases hyf3 with h | h | h <;> rw [h] at hlhs_mod3 <;> omega
  · -- Part 2: Exact 3-step (2, 2, 2s) Pell equivalence
    intro s y0 y3
    have hpow : (2 ^ (s + 2) * y3) ^ 2 = 2 ^ (4 + 2 * s) * y3 ^ 2 := by
      rw [mul_pow, ← pow_mul, show (s + 2) * 2 = 4 + 2 * s by ring]
    have h27 : 3 * (3 * y0) ^ 2 = 27 * y0 ^ 2 := by ring
    rw [hpow, h27]
  · -- Part 3: Explicit (u_12, v_12) generating BOTH Giant Pell witnesses
    refine ⟨by norm_num, ⟨87815, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · -- Part 4: Unconditional all-t ≥ 0 infinite Pell family of (2t + 1)-step square-to-square orbits!
    intro t N
    set M := 2 ^ (2 * t + 1) * 3 ^ t
    have hM_pos : 1 ≤ M := Nat.succ_le_of_lt (by positivity)
    obtain ⟨d, hd_pos, hMdvd⟩ := exists_pellUV3_dvd_w39 hM_pos
    set u := (pellUV3W39 d).1
    set v := (pellUV3W39 d).2
    have huv_norm : u ^ 2 = 3 * v ^ 2 + 1 := pellUV3_norm_w39 d
    have hu_ge2 : 2 ≤ u := ((pellUV3_pos_w39 d).2 hd_pos).1
    have hv_ge1 : 1 ≤ v := ((pellUV3_pos_w39 d).2 hd_pos).2
    have h2dvd_v : 2 ^ (2 * t + 1) ∣ v := dvd_trans (dvd_mul_right _ _) hMdvd
    have h3dvd_v : 3 ^ t ∣ v := dvd_trans (dvd_mul_left _ _) hMdvd
    have h3lt4 : 3 ^ (2 * t + 1) < 4 ^ (2 * t + 1) :=
      Nat.pow_lt_pow_left (by decide : 3 < 4) (by omega)
    -- Prove orbit invariants for all n
    have horb : ∀ n : ℕ,
        let X := (pellOrbitOddStepW39 t u v n).1
        let Y := (pellOrbitOddStepW39 t u v n).2
        X ^ 2 = 3 * Y ^ 2 + (4 ^ (2 * t + 1) - 3 ^ (2 * t + 1)) ∧
        2 ^ (2 * t + 1) ∣ X ∧ 3 ^ t ∣ Y ∧ 3 ^ t * 2 ^ n ≤ Y := by
      intro n
      induction n with
      | zero =>
          simp only [pellOrbitOddStepW39, pow_zero, mul_one]
          refine ⟨?_, dvd_refl _, dvd_refl _, le_refl _⟩
          have h2sq : (2 ^ (2 * t + 1)) ^ 2 = 4 ^ (2 * t + 1) := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
          have h3sq : 3 * (3 ^ t) ^ 2 = 3 ^ (2 * t + 1) := by
            rw [← pow_mul, show t * 2 = 2 * t by ring, show 2 * t + 1 = 1 + 2 * t by ring,
                pow_add, pow_one]
          rw [h2sq, h3sq]; omega
      | succ k ih =>
          dsimp only at ih ⊢
          rcases ih with ⟨hnorm, h2X, h3Y, hgrow⟩
          simp only [pellOrbitOddStepW39]
          set Xk := (pellOrbitOddStepW39 t u v k).1
          set Yk := (pellOrbitOddStepW39 t u v k).2
          refine ⟨?_, ?_, ?_, ?_⟩
          · -- Norm preservation: (u X + 3 v Y)^2 - 3 (v X + u Y)^2 = (u^2 - 3 v^2)(X^2 - 3 Y^2)
            have hZ : ((u * Xk + 3 * v * Yk : ℕ) : ℤ) ^ 2 -
                3 * ((v * Xk + u * Yk : ℕ) : ℤ) ^ 2 =
                (((4 ^ (2 * t + 1) - 3 ^ (2 * t + 1)) : ℕ) : ℤ) := by
              have huZ : (u : ℤ) ^ 2 - 3 * (v : ℤ) ^ 2 = 1 := by
                have : (u : ℤ) ^ 2 = 3 * (v : ℤ) ^ 2 + 1 := by exact_mod_cast huv_norm
                linarith
              have hXZ : (Xk : ℤ) ^ 2 - 3 * (Yk : ℤ) ^ 2 =
                  (((4 ^ (2 * t + 1) - 3 ^ (2 * t + 1)) : ℕ) : ℤ) := by
                have : (Xk : ℤ) ^ 2 = 3 * (Yk : ℤ) ^ 2 +
                    (((4 ^ (2 * t + 1) - 3 ^ (2 * t + 1)) : ℕ) : ℤ) := by exact_mod_cast hnorm
                linarith
              push_cast
              calc
                ((u : ℤ) * (Xk : ℤ) + 3 * (v : ℤ) * (Yk : ℤ)) ^ 2 -
                    3 * ((v : ℤ) * (Xk : ℤ) + (u : ℤ) * (Yk : ℤ)) ^ 2
                    = ((u : ℤ) ^ 2 - 3 * (v : ℤ) ^ 2) * ((Xk : ℤ) ^ 2 - 3 * (Yk : ℤ) ^ 2) := by ring
                _ = 1 * (((4 ^ (2 * t + 1) - 3 ^ (2 * t + 1)) : ℕ) : ℤ) := by rw [huZ, hXZ]
                _ = (((4 ^ (2 * t + 1) - 3 ^ (2 * t + 1)) : ℕ) : ℤ) := one_mul _
            have hnat : ((u * Xk + 3 * v * Yk : ℕ) : ℤ) ^ 2 =
                3 * ((v * Xk + u * Yk : ℕ) : ℤ) ^ 2 +
                  (((4 ^ (2 * t + 1) - 3 ^ (2 * t + 1)) : ℕ) : ℤ) := by linarith
            exact_mod_cast hnat
          · exact dvd_add (dvd_mul_of_dvd_right h2X u)
              (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h2dvd_v 3) Yk)
          · exact dvd_add (dvd_mul_of_dvd_left h3dvd_v Xk) (dvd_mul_of_dvd_right h3Y u)
          · calc
              3 ^ t * 2 ^ (k + 1) = 2 * (3 ^ t * 2 ^ k) := by rw [pow_succ]; ring
              _ ≤ 2 * Yk := Nat.mul_le_mul_left 2 hgrow
              _ ≤ u * Yk := Nat.mul_le_mul_right Yk hu_ge2
              _ ≤ v * Xk + u * Yk := Nat.le_add_left _ _
    -- Pick n = N + 1 so y0 ≥ 2^(N + 1) > N!
    rcases horb (N + 1) with ⟨hnorm, h2X, h3Y, hgrow⟩
    set X := (pellOrbitOddStepW39 t u v (N + 1)).1
    set Y := (pellOrbitOddStepW39 t u v (N + 1)).2
    obtain ⟨y0, hy0_def⟩ := h3Y
    have hy0_gtN : N < y0 := by
      have h2N : N < 2 ^ (N + 1) := lt_trans (Nat.lt_succ_self N) (Nat.lt_two_pow_self)
      have hle : 2 ^ (N + 1) ≤ y0 := by
        have hmul : 3 ^ t * 2 ^ (N + 1) ≤ 3 ^ t * y0 := by rw [← hy0_def]; exact hgrow
        exact Nat.le_of_mul_le_mul_left hmul (by positivity)
      omega
    -- Show 4^(2t+1) ∣ (y0^2 - 1)
    have hX2 : X ^ 2 = 3 ^ (2 * t + 1) * y0 ^ 2 + (4 ^ (2 * t + 1) - 3 ^ (2 * t + 1)) := by
      rw [hnorm, hy0_def, mul_pow]
      have h3pow : 3 * ((3 ^ t) ^ 2 * y0 ^ 2) = 3 ^ (2 * t + 1) * y0 ^ 2 := by
        rw [← pow_mul, show t * 2 = 2 * t by ring]
        calc
          3 * (3 ^ (2 * t) * y0 ^ 2) = (3 * 3 ^ (2 * t)) * y0 ^ 2 := by ring
          _ = 3 ^ (2 * t + 1) * y0 ^ 2 := by
              rw [show 2 * t + 1 = 1 + 2 * t by ring, pow_add, pow_one]
      rw [h3pow]
    have h4dvd_X2 : 4 ^ (2 * t + 1) ∣ X ^ 2 := by
      obtain ⟨w, hw⟩ := h2X
      refine ⟨w ^ 2, ?_⟩
      rw [hw, mul_pow, ← pow_mul, mul_comm (2 * t + 1) 2, pow_mul]; norm_num
    have hy0_ge1 : 1 ≤ y0 := by omega
    have hy0sq_ge1 : 1 ≤ y0 ^ 2 := by nlinarith
    have hX2_rewrite : X ^ 2 = 3 ^ (2 * t + 1) * (y0 ^ 2 - 1) + 4 ^ (2 * t + 1) := by
      rw [hX2, Nat.mul_sub, mul_one]
      have hle1 : 3 ^ (2 * t + 1) ≤ 3 ^ (2 * t + 1) * y0 ^ 2 :=
        Nat.le_mul_of_pos_right _ hy0sq_ge1
      omega
    have h4dvd_3y : 4 ^ (2 * t + 1) ∣ 3 ^ (2 * t + 1) * (y0 ^ 2 - 1) := by
      have h1 : 4 ^ (2 * t + 1) ∣ (3 ^ (2 * t + 1) * (y0 ^ 2 - 1) + 4 ^ (2 * t + 1)) - 4 ^ (2 * t + 1) :=
        Nat.dvd_sub (hX2_rewrite ▸ h4dvd_X2) (dvd_refl _)
      simpa using h1
    have hcop43 : Nat.Coprime (4 ^ (2 * t + 1)) (3 ^ (2 * t + 1)) :=
      ((by decide : Nat.Coprime 4 3).pow_left _).pow_right _
    have h4dvd_y0 : 4 ^ (2 * t + 1) ∣ y0 ^ 2 - 1 := hcop43.dvd_of_dvd_mul_left h4dvd_3y
    obtain ⟨q0, hq0⟩ := h4dvd_y0
    have hy0_odd : y0 % 2 = 1 := by
      have h4_1 : 4 ∣ y0 ^ 2 - 1 := dvd_trans (dvd_pow_self 4 (by omega)) ⟨q0, hq0⟩
      have : y0 % 2 = 0 ∨ y0 % 2 = 1 := by omega
      rcases this with he | ho
      · have h2y : 2 ∣ y0 := Nat.dvd_of_mod_eq_zero he
        have h4y2 : 4 ∣ y0 ^ 2 := by obtain ⟨k, hk⟩ := h2y; exact ⟨k ^ 2, by rw [hk]; ring⟩
        omega
      · exact ho
    -- Extract final odd square yf and even valuation 2*s from X = 2^(2t) * Z with 2 ∣ Z!
    obtain ⟨W, hW⟩ := h2X
    have hW_pos : 1 ≤ W := by
      by_contra h0
      have hW0 : W = 0 := by omega
      rw [hW0, mul_zero] at hW
      rw [hW] at hnorm
      simp at hnorm
      omega
    have hZ_eq : X = 2 ^ (2 * t) * (2 * W) := by
      rw [hW, pow_succ]; ring
    obtain ⟨s, yf, hs_pos, hyf_odd, h2W⟩ :=
      extract_even_pow_odd_w39 (2 * W) (by omega) (dvd_mul_right 2 W)
    -- Define the exact (2t + 1)-step odd orbit x(j) := 3^j * (4^(2t + 1 - j) * q0) + 1!
    let x : ℕ → ℕ := fun j => 3 ^ j * (4 ^ (2 * t + 1 - j) * q0) + 1
    refine ⟨y0, yf, s, x, hy0_gtN, hy0_odd, hyf_odd, hs_pos, ?_, ?_, ?_, ?_⟩
    · -- x 0 = y0 ^ 2
      simp only [x, pow_zero, one_mul, Nat.sub_zero]
      rw [← hq0]
      omega
    · -- ∀ j ≤ 2 * t, x j % 2 = 1
      intro j hj
      simp only [x]
      have h2dvd4 : 2 ∣ 4 ^ (2 * t + 1 - j) :=
        dvd_trans (by decide : 2 ∣ 4) (dvd_pow_self 4 (by omega))
      have heven : 2 ∣ 3 ^ j * (4 ^ (2 * t + 1 - j) * q0) :=
        dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h2dvd4 q0) _
      omega
    · -- ∀ j < 2 * t, 4 * x (j + 1) = 3 * x j + 1
      intro j hj
      simp only [x]
      have hexp : 2 * t + 1 - j = (2 * t + 1 - (j + 1)) + 1 := by omega
      rw [hexp, pow_succ, pow_succ]
      ring
    · -- Final step: 3 * x (2 * t) + 1 = 2 ^ (2 * s) * yf ^ 2!
      have h4pow_eq : 4 ^ (2 * t) * (3 * x (2 * t) + 1) = 4 ^ (2 * t) * (2 ^ (2 * s) * yf ^ 2) := by
        have hLHS : 4 ^ (2 * t) * (3 * x (2 * t) + 1) = X ^ 2 := by
          simp only [x, show 2 * t + 1 - 2 * t = 1 by omega, pow_one]
          have h1 : 4 ^ (2 * t) * (3 * (3 ^ (2 * t) * (4 * q0) + 1) + 1) =
              3 ^ (2 * t + 1) * (4 ^ (2 * t + 1) * q0) + 4 ^ (2 * t + 1) := by
            rw [pow_succ 3 (2 * t), pow_succ 4 (2 * t)]; ring
          rw [h1, ← hq0, hX2_rewrite]
        have hRHS : X ^ 2 = 4 ^ (2 * t) * (2 ^ (2 * s) * yf ^ 2) := by
          rw [hZ_eq, h2W, mul_pow, mul_pow]
          have h24 : (2 ^ (2 * t)) ^ 2 = 4 ^ (2 * t) := by
            rw [← pow_mul, mul_comm (2 * t) 2, pow_mul]; norm_num
          have h2s : (2 ^ s) ^ 2 = 2 ^ (2 * s) := by rw [← pow_mul, mul_comm s 2]
          rw [h24, h2s]
        exact hLHS.trans hRHS
      exact Nat.eq_of_mul_eq_mul_left (by positivity) h4pow_eq

-- ============================================================================
-- §5. HEADLINE THEOREM 4: MANDATORY 12-WITNESS MULTI-SYSTEM & GIANT PELL
--     FALSIFICATION + UNIFIED WAVE 39 MASTER CAPSTONE
-- ============================================================================

/-- **Headline Theorem 4 (Mandatory 12-Witness Multi-System & Giant Pell Falsification)**:
Proves EVERY cell of the `8`-class Klein matrix, EVERY QR prime-factor exclusion, and the
`3`-step odd/even parity dichotomy is 100% razor-sharp:
1–2. **`q x + 1`, `q ≡ 5 (mod 8)` even `v_1`**: `5x+1` (`13^2 → 23^2`) & `21x+1` (`7^2 → 13^2`);
3–4. **`q x + 1`, `q ≡ 7 (mod 8)`**: `7x+1` (`3^2→1^2`, `21^2→13^2`, `29^2→9^2`) & `23x+1` (`167^2→679^2`);
5–6. **`q x - 1`, `q ≡ 1 (mod 8)` (SOLE surviving `q x - 1` class!)**: `9x-1` (`171^2→17^2`) & `17x-1` (`5^2→15^2`);
7. **`[MB2B]` QR sharpness (`p = 7` & `p ≡ 1, 2, 4 mod 7`)**: `7^2→7`, `3^2→11`, `9^2→23`, `5^2→29`;
8. **`4`-step `(2, 2, 2, 1)` `p = 5` sharpness**: `65^2 → 3169 → 2377 → 1783 → 2675 = 5 · 535`;
9. **`3x - 1` `(5/p) = +1` QR sharpness (`p = 11, 19, 29`)**: `5^2→55`, `3^2→19`, `23^2→1189`;
10–11. **`[MB2C]` BOTH Giant Pell `X^2 - 3Y^2 = 37` `3`-step `(2, 2, 2s)` witnesses**:
   `1,969,759^2 → 2,909,962,888,561 → 2,182,472,166,421 → 319,849^2` (`v = (2, 2, 6)`) AND
   `9,270,561^2 → 64,457,475,941,041 → 48,343,106,955,781 → 3,010,703^2` (`v = (2, 2, 4)`);
12. **Unique fixed-point attainments**: `3x + 1` `(1, 1)`, `3x - 1` `(1, 1)`, & `5x - 1` `(1, 1)`! -/
theorem wave39_mandatory_multi_system_and_giant_pell_falsification :
    (5 * 13 ^ 2 + 1 = 2 * 423 ∧ 5 * 423 + 1 = 4 * 23 ^ 2 ∧
      21 * 7 ^ 2 + 1 = 2 * 515 ∧ 21 * 515 + 1 = 64 * 13 ^ 2) ∧
    (7 * 3 ^ 2 + 1 = 64 * 1 ∧ 7 * 1 + 1 = 8 * 1 ^ 2 ∧
      7 * 21 ^ 2 + 1 = 16 * 193 ∧ 7 * 193 + 1 = 8 * 13 ^ 2 ∧
      7 * 29 ^ 2 + 1 = 256 * 23 ∧ 7 * 23 + 1 = 2 * 9 ^ 2) ∧
    (23 * 167 ^ 2 + 1 = 8 * 80181 ∧ 23 * 80181 + 1 = 4 * 679 ^ 2) ∧
    (9 * 171 ^ 2 = 1024 * 257 + 1 ∧ 9 * 257 = 8 * 17 ^ 2 + 1 ∧
      17 * 5 ^ 2 = 8 * 53 + 1 ∧ 17 * 53 = 4 * 15 ^ 2 + 1) ∧
    (3 * 7 ^ 2 + 1 = 4 * 37 ∧ 3 * 37 + 1 = 16 * 7 ∧
      3 * 3 ^ 2 + 1 = 4 * 7 ∧ 3 * 7 + 1 = 2 * 11 ∧
      3 * 9 ^ 2 + 1 = 4 * 61 ∧ 3 * 61 + 1 = 8 * 23 ∧
      3 * 5 ^ 2 + 1 = 4 * 19 ∧ 3 * 19 + 1 = 2 * 29) ∧
    (3 * 65 ^ 2 + 1 = 4 * 3169 ∧ 3 * 3169 + 1 = 4 * 2377 ∧
      3 * 2377 + 1 = 4 * 1783 ∧ 3 * 1783 + 1 = 2 * (5 * 535)) ∧
    (3 * 5 ^ 2 = 2 * 37 + 1 ∧ 3 * 37 = 2 * (11 * 5) + 1 ∧
      3 * 3 ^ 2 = 2 * 13 + 1 ∧ 3 * 13 = 2 * 19 + 1 ∧
      3 * 23 ^ 2 = 2 * 793 + 1 ∧ 3 * 793 = 2 * (29 * 41) + 1) ∧
    (3 * 1969759 ^ 2 + 1 = 4 * 2909962888561 ∧
      3 * 2909962888561 + 1 = 4 * 2182472166421 ∧
      3 * 2182472166421 + 1 = 64 * 319849 ^ 2) ∧
    (3 * 9270561 ^ 2 + 1 = 4 * 64457475941041 ∧
      3 * 64457475941041 + 1 = 4 * 48343106955781 ∧
      3 * 48343106955781 + 1 = 16 * 3010703 ^ 2) ∧
    (3 * 1 ^ 2 + 1 = 4 * 1 ^ 2 ∧ 3 * 1 ^ 2 = 2 * 1 ^ 2 + 1 ∧ 5 * 1 ^ 2 = 4 * 1 ^ 2 + 1) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num,
     by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num⟩⟩

/-- **Unified Wave 39 Master Capstone**: bundles the complete Klein `(ℤ/8ℤ)^×` all-`q` `2`-step square
matrix (zero primality on `q` — killing `50%` of odd `q` on `q x + 1` and `75%` of odd `q` on `q x - 1`),
the universal all-`k`/all-`q`/m-circuit QR prime-factor exclusions (`(-3/p)`, `(-7/p)` on `3x+1`/`5x+1`/`4`-step,
`(5/p)` on `3x-1`, `(-111/p)` on `3`-step), the all-`t ≥ 0` odd-step `(2t + 1)`-step parity dichotomy +
unconditional infinite Pell family (`∀ t, ∀ N`), and the mandatory 12-witness falsification! -/
theorem universal_zero_census_wave39_master_capstone :
    (∀ {q y0 y2 x1 v1 : ℕ}, q % 8 = 1 → 9 ≤ q → y0 % 2 = 1 → y2 % 2 = 1 → 1 ≤ v1 →
      ¬ (2 * x1 = q * y0 ^ 2 + 1 ∧ 2 ^ v1 * y2 ^ 2 = q * x1 + 1)) ∧
    (∀ {q y0 y2 x1 v1 : ℕ}, q % 8 = 3 → 1 ≤ v1 →
      (4 * x1 = q * y0 ^ 2 + 1 ∧ 2 ^ v1 * y2 ^ 2 = q * x1 + 1 ↔
        q = 3 ∧ y0 = 1 ∧ y2 = 1 ∧ x1 = 1 ∧ v1 = 2)) ∧
    (∀ {q y0 y2 x1 v1 : ℕ}, q % 4 = 3 → 1 ≤ v1 →
      (2 * x1 + 1 = q * y0 ^ 2 ∧ 2 ^ v1 * y2 ^ 2 + 1 = q * x1 ↔
        q = 3 ∧ y0 = 1 ∧ y2 = 1 ∧ x1 = 1 ∧ v1 = 1)) ∧
    (∀ {q y0 y2 x1 v1 : ℕ}, q % 8 = 5 → 1 ≤ v1 →
      (4 * x1 + 1 = q * y0 ^ 2 ∧ 2 ^ v1 * y2 ^ 2 + 1 = q * x1 ↔
        q = 5 ∧ y0 = 1 ∧ y2 = 1 ∧ x1 = 1 ∧ v1 = 2)) ∧
    (∀ {p y0 x1 x2 v1 : ℕ}, Nat.Prime p → 3 ≤ p → (p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6) →
      4 * x1 = 3 * y0 ^ 2 + 1 → 2 ^ v1 * x2 = 3 * x1 + 1 → ¬ p ∣ x2) ∧
    (∀ {t s y0 yf : ℕ}, 1 ≤ s →
      2 ^ (4 * t + (2 * s - 1)) * yf ^ 2 ≠
        3 ^ (2 * t + 1) * y0 ^ 2 + (4 ^ (2 * t + 1) - 3 ^ (2 * t + 1))) ∧
    (∀ t N : ℕ, ∃ y0 yf s : ℕ, ∃ x : ℕ → ℕ,
      N < y0 ∧ y0 % 2 = 1 ∧ yf % 2 = 1 ∧ 1 ≤ s ∧
      x 0 = y0 ^ 2 ∧
      (∀ j ≤ 2 * t, x j % 2 = 1) ∧
      (∀ j < 2 * t, 4 * x (j + 1) = 3 * x j + 1) ∧
      3 * x (2 * t) + 1 = 2 ^ (2 * s) * yf ^ 2) ∧
    (3 * 1969759 ^ 2 + 1 = 4 * 2909962888561 ∧
      3 * 2182472166421 + 1 = 64 * 319849 ^ 2 ∧
      3 * 9270561 ^ 2 + 1 = 4 * 64457475941041 ∧
      3 * 48343106955781 + 1 = 16 * 3010703 ^ 2 ∧
      9 * 171 ^ 2 = 1024 * 257 + 1 ∧ 9 * 257 = 8 * 17 ^ 2 + 1) := by
  have h1 := universal_zero_census_complete_klein_mod8_all_q_two_step_square_matrix
  have h2 := universal_zero_census_all_k_all_q_qr_prime_factor_exclusions_and_m_circuit_square_valleys
  have h3 := universal_zero_census_all_odd_step_square_to_square_parity_dichotomy_and_infinite_pell_family
  have h4 := wave39_mandatory_multi_system_and_giant_pell_falsification
  exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, h2.2.2.2.2.1, h3.1, h3.2.2.2,
    ⟨h4.2.2.2.2.2.2.2.1.1, h4.2.2.2.2.2.2.2.1.2.2,
     h4.2.2.2.2.2.2.2.2.1.1, h4.2.2.2.2.2.2.2.2.1.2.2,
     h4.2.2.2.1.1, h4.2.2.2.1.2.1⟩⟩

end UniversalZeroCensusKleinModEightAllKQRAndInfiniteOddStepPell
end
