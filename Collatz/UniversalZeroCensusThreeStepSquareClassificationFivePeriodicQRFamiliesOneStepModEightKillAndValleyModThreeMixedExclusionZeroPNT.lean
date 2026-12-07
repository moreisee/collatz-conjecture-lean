module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Zify

@[expose] public section

namespace UniversalZeroCensusThreeStepSquarePeriodicQRAndValleyModThree

/-!
# Phase 25 Pillar 2 — Milestone Wave 40 (`100%` ZERO-CENSUS Pure `ℕ / ℤ / ℚ` Algebraic Number Theory):
# Universal `1`-Step Square-Target Parity & `r ≡ 7 (mod 8)` Total Annihilation on `q x - 1`,
# Complete `[MC2A]` `3`-Step Square Classification (`8/8` of `v_1 = 1..8` + `5` Periodic QR-Killed Families),
# & Universal `[MC2B]` `m`-Circuit Valley `mod 3` Congruence, Global `M_2` Budget, `y^2 + 2` Rigidity,
# & Mixed `{x ≡ 1 mod 8} ∪ {x ≡ 2 mod 3 ∧ a ≤ 3}` All-`m` Exclusion!

## 100% Pure-Theory Standalone Architecture (`0` Census, `0` `Collatz/` Deps, `0` `ℝ`, `0` Baker/PNT/Sieves)
- **§1. Universal `1`-Step Square-Target Parity & `r ≡ 7 (mod 8)` Total Annihilation**:
  - `3x + 1`: `2^v * y^2 = 3 * x + 1 → v % 2 = 0 ∧ ¬ 3 ∣ y`;
  - `q x + 1` (`q ≡ 3, 5 mod 8`, ZERO primality on `q`): `2^v * y^2 = q * x + 1 → v % 2 = 0`;
  - `q x - 1` (`q ≡ 3 mod 4`, ZERO primality on `q`): `2^v * y^2 + 1 = q * x → v % 2 = 1`;
  - **`q x - 1` Total Annihilation** (`∃ r ∣ q` prime, `r ≡ 7 mod 8` — ALL primes `q ≡ 7 mod 8` & ALL
    Mersenne primes `2^p - 1`, `p ≥ 3`): **`∀ v x y, 2 ^ v * y ^ 2 + 1 ≠ q * x`** (`0` solutions ever!).
- **§2. Complete `[MC2A]` `3`-Step Square Classification & `5` Infinite Periodic QR-Killed Families**:
  - Universal `p`-adic `v_p = 1` local Pell obstruction engine (`(D/p) = -1 ∧ p ∥ N ⇒ A^2 ≠ D B^2 + N`);
  - `50%` universal odd-`v_2` kill (`∀ v_1 ≥ 1`);
  - **FIVE infinite periodic QR-killed families of `v_1` (`∀ v_2 ≥ 1`)**:
    `p = 5` (`v_1 ≡ 4, 8, 12, 16 mod 20`), `p = 17` (`v_1 ≡ 4 mod 8, ≢ 84 mod 136`),
    `p = 13` (`v_1 ≡ 7 mod 12, ≢ 151 mod 156`), `p = 19` (`v_1 ≡ 8 mod 18, ≢ 116 mod 342`),
    AND **original 5th family `p = 41`** (`v_1 ≡ 7 mod 20, ≢ 587 mod 820`);
  - **`8/8` (`100%`) razor-sharp closure of `v_1 = 1..8`**: `v_1 ∈ {4, 7, 8}` PROVEN IMPOSSIBLE, while
    ALL FIVE open classes `v_1 ∈ {1, 2, 3, 5, 6}` are explicitly attained by exact odd Pell orbits!
- **§3. Universal `[MC2B]` `m`-Circuit Valley `mod 3` Congruence, Global `M_2` Budget, `y^2 + c_0` Rigidity,
  & Mixed `{x ≡ 1 mod 8} ∪ {x ≡ 2 mod 3 ∧ a ≤ 3}` All-`m` Exclusion (`∀ m ≥ 1`)**:
  - Universal `1`-line valley congruence `(2^{d_j} x_{j+1}) % 3 = 2`, exact parity `x_{j+1} % 3 = 2 ↔ 2 ∣ d_j`,
    global `M_2` budget `m + M_2.card ≤ B`, `B % 2 = M_1.card % 2`, `4 m + 4 M_2.card < 3 K`;
  - All-`m` `x_j ≡ 2 mod 3` witness law (`∃ j, 4 ≤ a_j ∧ x_j ≡ 47 mod 48`, killing `a_j ≤ 3`);
  - Quadratic-offset `y^2 + c_0` (`c_0 % 24 = 2`) rigidity (`y % 6 = 3, a_j = 2, x_j % 24 = 11`, and `x_j % 72 = 11` for `y^2 + 2`);
  - **Original Mixed `{x ≡ 1 mod 8} ∪ {x ≡ 2 mod 3 ∧ a ≤ 3}` All-`m` Kill**, simultaneously killing ALL pure
    odd squares `y_j^2`, ALL pure `y_j^2 + 2`, AND ALL arbitrary mixtures of them!
- **§4. Mandatory Multi-System & Five-Pell Falsification + Unified Milestone Wave 40 Master Capstone**.
-/

-- ============================================================================
-- §0. STANDALONE `m`-CIRCUIT STRUCTURE & MODULAR-POWER / KLEIN HELPERS
-- ============================================================================

/-- Standalone `m`-circuit of `3x + 1` (zero `Collatz/` dependencies). -/
structure MCircuitW40 (m : ℕ) where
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
def nextIdxW40 {m : ℕ} (hm : 1 ≤ m) (j : Fin m) : Fin m :=
  ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩

/-- Total ascent count `K = ∑ a_j`. -/
def totalKW40 {m : ℕ} (c : MCircuitW40 m) : ℕ := ∑ j : Fin m, c.a j

/-- Total extra descent count `B = ∑ d_j`. -/
def totalBW40 {m : ℕ} (c : MCircuitW40 m) : ℕ := ∑ j : Fin m, c.d j

/-- Total `2`-adic shift `S = K + B`. -/
def totalSW40 {m : ℕ} (c : MCircuitW40 m) : ℕ := totalKW40 c + totalBW40 c

/-- Fast tail-safe modular exponentiation `a ^ e % m` for small-modulus periodicity checks. -/
private def modPowW40 (a : ℕ) : ℕ → ℕ → ℕ
  | 0, m => 1 % m
  | e + 1, m => (a * modPowW40 a e m) % m

private lemma modPow_eq_w40 (a e m : ℕ) : modPowW40 a e m = a ^ e % m := by
  induction e with
  | zero => simp [modPowW40]
  | succ k ih =>
      simp only [modPowW40, ih, pow_succ', Nat.mul_mod, Nat.mod_mod]

private lemma two_pow_period_mod_w40 {T m : ℕ} (_hT : 1 ≤ T) (hper : 2 ^ T % m = 1 % m) (e : ℕ) :
    2 ^ e % m = 2 ^ (e % T) % m := by
  have hdiv : e = T * (e / T) + e % T := (Nat.div_add_mod e T).symm
  conv_lhs => rw [hdiv, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, hper]
  have h1 : (1 % m) ^ (e / T) % m = 1 % m := by rw [← Nat.pow_mod, one_pow]
  rw [h1, ← Nat.mul_mod, one_mul]

private lemma exists_prime_dvd_mod8_3_or_5_w40 :
    ∀ q : ℕ, (q % 8 = 3 ∨ q % 8 = 5) → ∃ r : ℕ, Nat.Prime r ∧ r ∣ q ∧ (r % 8 = 3 ∨ r % 8 = 5) := by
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
      by_cases ha35 : a % 8 = 3 ∨ a % 8 = 5
      · obtain ⟨r, hrp, hra, hrm⟩ := ih a hlt ha35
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

private lemma exists_prime_dvd_mod4_3_w40 :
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

private lemma legendreSym_neg_one_mod4_w40 {p : ℕ} (hp : Nat.Prime p) :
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

private lemma legendreSym_two_mod8_w40 {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    (p % 8 = 1 ∨ p % 8 = 7 → @legendreSym p ⟨hp⟩ 2 = 1) ∧
    (p % 8 = 3 ∨ p % 8 = 5 → @legendreSym p ⟨hp⟩ 2 = -1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hne : ((2 : ℤ) : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have := Nat.le_of_dvd (by norm_num) hd; omega
  have hsq_iff := ZMod.exists_sq_eq_two_iff (p := p) (by omega : p ≠ 2)
  have hleg_one : legendreSym p 2 = 1 ↔ IsSquare (2 : ZMod p) := by
    simpa using legendreSym.eq_one_iff p hne
  refine ⟨fun h17 => hleg_one.mpr (hsq_iff.mpr h17), fun h35 => ?_⟩
  rw [legendreSym.eq_neg_one_iff_not_one p hne, hleg_one, hsq_iff]
  omega

private lemma not_isSquare_of_legendreSym_neg_one_w40 {p : ℕ} (hp : Nat.Prime p) {a : ℤ}
    (hleg : @legendreSym p ⟨hp⟩ a = -1) : ¬ IsSquare ((a : ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  intro hsq
  by_cases ha0 : (a : ZMod p) = 0
  · have h0 : legendreSym p a = 0 := (legendreSym.eq_zero_iff p a).mpr ha0; omega
  · have h1 : legendreSym p a = 1 := (legendreSym.eq_one_iff p ha0).mpr hsq; omega

-- ============================================================================
-- §1. HEADLINE THEOREM 1: UNIVERSAL `1`-STEP SQUARE-TARGET PARITY &
--     `r ≡ 7 (mod 8)` TOTAL ANNIHILATION ON `q x - 1`
-- ============================================================================

/-- **Headline Theorem 1 (Universal `1`-Step Square-Target Parity & `r ≡ 7 (mod 8)` Total Annihilation)**:
1. **`3x + 1`**: `∀ v x y, 2 ^ v * y ^ 2 = 3 * x + 1 → v % 2 = 0 ∧ ¬ 3 ∣ y`!
2. **`q x + 1` (`q ≡ 3, 5 mod 8`, ZERO primality on `q`!)**:
   `∀ v x y, 2 ^ v * y ^ 2 = q * x + 1 → v % 2 = 0` (via Klein subgroup `{1, 7}` ⇒ `(2/r) = -1`)!
3. **`q x - 1` (`q ≡ 3 mod 4`, ZERO primality on `q`!)**:
   `∀ v x y, 2 ^ v * y ^ 2 + 1 = q * x → v % 2 = 1` (via Klein subgroup `{1, 5}` ⇒ `(-1/r) = -1`)!
4. **`q x - 1` TOTAL ANNIHILATION (`∃ r ∣ q` prime with `r ≡ 7 mod 8` — including ALL primes `q ≡ 7 mod 8`
   AND ALL Mersenne primes `2^p - 1`, `p ≥ 3`!)**:
   `∀ v x y : ℕ, 2 ^ v * y ^ 2 + 1 ≠ q * x` (`0` solutions for ALL `v, x, y` — NOT EVEN A `1`-STEP
   TRANSITION ONTO ANY SQUARE CAN EVER EXIST!)! -/
theorem universal_zero_census_one_step_square_target_parity_and_mod8_seven_annihilation :
    (∀ {v x y : ℕ}, 2 ^ v * y ^ 2 = 3 * x + 1 → v % 2 = 0 ∧ ¬ 3 ∣ y) ∧
    (∀ {q v x y : ℕ}, (q % 8 = 3 ∨ q % 8 = 5) → 2 ^ v * y ^ 2 = q * x + 1 → v % 2 = 0) ∧
    (∀ {q v x y : ℕ}, q % 4 = 3 → 2 ^ v * y ^ 2 + 1 = q * x → v % 2 = 1) ∧
    (∀ {q r v x y : ℕ}, Nat.Prime r → r ∣ q → r % 8 = 7 → 2 ^ v * y ^ 2 + 1 ≠ q * x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v x y heq
    have hnd3 : ¬ 3 ∣ y := by
      intro h3y
      have h3lhs : 3 ∣ 2 ^ v * y ^ 2 := dvd_mul_of_dvd_right (by rw [sq]; exact dvd_mul_of_dvd_left h3y y) _
      rw [heq] at h3lhs; omega
    have hveven : v % 2 = 0 := by
      by_contra hne
      have hv_odd : v = 2 * (v / 2) + 1 := by omega
      have h2v : 2 ^ v % 3 = 2 := by
        rw [hv_odd, pow_add, pow_mul, pow_one, Nat.mul_mod, Nat.pow_mod]; norm_num
      have hy2 : y ^ 2 % 3 = 1 := by
        have hy3 : y % 3 = 1 ∨ y % 3 = 2 := by omega
        rw [sq, Nat.mul_mod]; rcases hy3 with h | h <;> rw [h]
      have hlhs : (2 ^ v * y ^ 2) % 3 = 2 := by rw [Nat.mul_mod, h2v, hy2]
      rw [heq] at hlhs; omega
    exact ⟨hveven, hnd3⟩
  · intro q v x y hq35 heq
    by_contra hne
    obtain ⟨r, hrp, hrq, hr35⟩ := exists_prime_dvd_mod8_3_or_5_w40 q hq35
    have hr3 : 3 ≤ r := by omega
    have hv_odd : v = 2 * (v / 2) + 1 := by omega
    have : Fact r.Prime := ⟨hrp⟩
    have hq0 : (q : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff q r).mpr hrq
    have hpow : 2 * (2 ^ (v / 2 + 1) * y) ^ 2 = 4 * (2 ^ v * y ^ 2) := by
      calc
        2 * (2 ^ (v / 2 + 1) * y) ^ 2 = (2 * (2 ^ (v / 2 + 1)) ^ 2) * y ^ 2 := by rw [mul_pow]; ring
        _ = (2 * 2 ^ ((v / 2 + 1) * 2)) * y ^ 2 := by rw [← pow_mul]
        _ = 2 ^ (1 + (v / 2 + 1) * 2) * y ^ 2 := by rw [pow_add, pow_one]
        _ = 2 ^ (2 + (2 * (v / 2) + 1)) * y ^ 2 := by congr 2; ring
        _ = 4 * (2 ^ v * y ^ 2) := by rw [← hv_odd, pow_add]; ring
    have hcast : ((2 * (2 ^ (v / 2 + 1) * y) ^ 2 : ℕ) : ZMod r) = ((4 * (q * x + 1) : ℕ) : ZMod r) := by
      rw [hpow, heq]
    push_cast at hcast
    rw [hq0] at hcast
    have hr_ne2 : (2 : ZMod r) ≠ 0 := by
      intro h; have hd := (ZMod.natCast_eq_zero_iff 2 r).mp h
      have := Nat.le_of_dvd (by norm_num) hd; omega
    have h2eq : (2 : ZMod r) * ((2 ^ (v / 2 + 1) * y : ℕ) : ZMod r) ^ 2 = (2 : ZMod r) * 2 := by
      push_cast; linear_combination hcast
    have hsq2 : ((2 ^ (v / 2 + 1) * y : ℕ) : ZMod r) ^ 2 = 2 := mul_left_cancel₀ hr_ne2 h2eq
    exact not_isSquare_of_legendreSym_neg_one_w40 hrp ((legendreSym_two_mod8_w40 hrp hr3).2 hr35)
      ⟨((2 ^ (v / 2 + 1) * y : ℕ) : ZMod r), by rw [← sq, hsq2]; norm_cast⟩
  · intro q v x y hq4 heq
    by_contra hne
    obtain ⟨r, hrp, hrq, hr3⟩ := exists_prime_dvd_mod4_3_w40 q hq4
    have hv_even : v = 2 * (v / 2) := by omega
    have : Fact r.Prime := ⟨hrp⟩
    have hq0 : (q : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff q r).mpr hrq
    have hpow : (2 ^ (v / 2) * y) ^ 2 + 1 = q * x := by
      rw [mul_pow, ← pow_mul, mul_comm (v / 2) 2, ← hv_even]; exact heq
    have hcast : (((2 ^ (v / 2) * y) ^ 2 + 1 : ℕ) : ZMod r) = ((q * x : ℕ) : ZMod r) := by rw [hpow]
    push_cast at hcast
    rw [hq0] at hcast
    have hsq_neg1 : ((2 ^ (v / 2) * y : ℕ) : ZMod r) ^ 2 = -1 := by
      push_cast; linear_combination hcast
    exact not_isSquare_of_legendreSym_neg_one_w40 hrp ((legendreSym_neg_one_mod4_w40 hrp).2 hr3)
      ⟨((2 ^ (v / 2) * y : ℕ) : ZMod r), by rw [← sq, hsq_neg1]; norm_cast⟩
  · intro q r v x y hrp hrq hr7 heq
    have hr3 : 3 ≤ r := by omega
    have : Fact r.Prime := ⟨hrp⟩
    have hq0 : (q : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff q r).mpr hrq
    rcases Nat.even_or_odd v with ⟨s, hs⟩ | ⟨s, hs⟩
    · -- Even v = 2s: (2^s y)^2 ≡ -1 (mod r), contradicting (-1/r) = -1 (r ≡ 3 mod 4)!
      have hpow : (2 ^ s * y) ^ 2 + 1 = q * x := by
        rw [mul_pow, ← pow_mul, mul_two, ← hs]; exact heq
      have hcast : (((2 ^ s * y) ^ 2 + 1 : ℕ) : ZMod r) = ((q * x : ℕ) : ZMod r) := by rw [hpow]
      push_cast at hcast
      rw [hq0] at hcast
      have hsq : ((2 ^ s * y : ℕ) : ZMod r) ^ 2 = -1 := by push_cast; linear_combination hcast
      exact not_isSquare_of_legendreSym_neg_one_w40 hrp ((legendreSym_neg_one_mod4_w40 hrp).2 (by omega))
        ⟨((2 ^ s * y : ℕ) : ZMod r), by rw [← sq, hsq]; norm_cast⟩
    · -- Odd v = 2s + 1: (2^(s+1) y)^2 ≡ -2 (mod r), contradicting (-2/r) = (-1/r)(2/r) = (-1)(+1) = -1!
      have hpow : (2 ^ (s + 1) * y) ^ 2 + 2 = 2 * (q * x) := by
        have hp2 : (2 ^ (s + 1)) ^ 2 = 2 * 2 ^ (2 * s + 1) := by
          rw [← pow_mul, show (s + 1) * 2 = 1 + (2 * s + 1) by ring, pow_add, pow_one]
        calc
          (2 ^ (s + 1) * y) ^ 2 + 2 = 2 * (2 ^ (2 * s + 1) * y ^ 2 + 1) := by rw [mul_pow, hp2]; ring
          _ = 2 * (q * x) := by rw [← hs, heq]
      have hcast : (((2 ^ (s + 1) * y) ^ 2 + 2 : ℕ) : ZMod r) = ((2 * (q * x) : ℕ) : ZMod r) := by
        rw [hpow]
      push_cast at hcast
      rw [hq0] at hcast
      have hsq : ((2 ^ (s + 1) * y : ℕ) : ZMod r) ^ 2 = -2 := by push_cast; linear_combination hcast
      have hleg_neg2 : legendreSym r (-2) = -1 := by
        have hmul : (-2 : ℤ) = (-1 : ℤ) * 2 := by norm_num
        rw [hmul, legendreSym.mul, (legendreSym_neg_one_mod4_w40 hrp).2 (by omega),
            (legendreSym_two_mod8_w40 hrp hr3).1 (Or.inr hr7)]
        norm_num
      exact not_isSquare_of_legendreSym_neg_one_w40 hrp hleg_neg2
        ⟨((2 ^ (s + 1) * y : ℕ) : ZMod r), by rw [← sq, hsq]; norm_cast⟩

-- ============================================================================
-- §2. HEADLINE THEOREM 2: COMPLETE `[MC2A]` `3`-STEP SQUARE CLASSIFICATION,
--     LOCAL `v_p = 1` PELL OBSTRUCTION ENGINE, `5` PERIODIC QR FAMILIES, &
--     `8/8` (`100%`) CLOSURE OF `v_1 = 1..8`
-- ============================================================================

/-- Universal `p`-adic `v_p = 1` local Pell obstruction:
if `(D / p) = -1` and `p ∥ N` (`p ∣ N ∧ ¬ p^2 ∣ N`), then `A^2 ≠ D * B^2 + N`! -/
private lemma local_vp_one_pell_obstruction_w40 {p : ℕ} (hp : Nat.Prime p) {D : ℤ} {A B N : ℕ}
    (hleg : @legendreSym p ⟨hp⟩ D = -1) (hpN : p ∣ N) (hp2N : ¬ p ^ 2 ∣ N) :
    (A : ℤ) ^ 2 ≠ D * (B : ℤ) ^ 2 + (N : ℤ) := by
  intro heq
  have : Fact p.Prime := ⟨hp⟩
  have hN0 : ((N : ℤ) : ZMod p) = 0 := by
    obtain ⟨k, hk⟩ := hpN; rw [hk]; push_cast; simp
  have hmod : (A : ZMod p) ^ 2 = (D : ZMod p) * (B : ZMod p) ^ 2 := by
    have hcast : (((A : ℤ) ^ 2 : ℤ) : ZMod p) = (((D * (B : ℤ) ^ 2 + (N : ℤ)) : ℤ) : ZMod p) := by
      rw [heq]
    push_cast at hcast
    rw [show ((N : ℕ) : ZMod p) = 0 from (ZMod.natCast_eq_zero_iff N p).mpr hpN] at hcast
    linear_combination hcast
  have hpB : p ∣ B := by
    by_contra hndB
    have hBne : (B : ZMod p) ≠ 0 := fun h0 => hndB ((ZMod.natCast_eq_zero_iff B p).mp h0)
    have hsqD : ((A : ZMod p) * (B : ZMod p)⁻¹) ^ 2 = (D : ZMod p) := by
      rw [mul_pow, hmod]
      calc
        (D : ZMod p) * (B : ZMod p) ^ 2 * ((B : ZMod p)⁻¹) ^ 2
            = (D : ZMod p) * ((B : ZMod p) * (B : ZMod p)⁻¹) ^ 2 := by rw [mul_pow]; ring
        _ = (D : ZMod p) * 1 ^ 2 := by rw [mul_inv_cancel₀ hBne]
        _ = (D : ZMod p) := by ring
    exact not_isSquare_of_legendreSym_neg_one_w40 hp hleg
      ⟨(A : ZMod p) * (B : ZMod p)⁻¹, by rw [← sq, hsqD]⟩
  have hpA : p ∣ A := by
    have hB0 : (B : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff B p).mpr hpB
    rw [hB0] at hmod
    have hA20 : (A : ZMod p) ^ 2 = 0 := by linear_combination hmod
    have hA0 : (A : ZMod p) = 0 := by rw [sq] at hA20; exact mul_self_eq_zero.mp hA20
    exact (ZMod.natCast_eq_zero_iff A p).mp hA0
  have hp2A : ((p ^ 2 : ℕ) : ℤ) ∣ (A : ℤ) ^ 2 := by
    obtain ⟨k, hk⟩ := hpA; refine ⟨(k : ℤ) ^ 2, ?_⟩; rw [hk]; push_cast; ring
  have hp2B : ((p ^ 2 : ℕ) : ℤ) ∣ D * (B : ℤ) ^ 2 := by
    obtain ⟨k, hk⟩ := hpB; refine ⟨D * (k : ℤ) ^ 2, ?_⟩; rw [hk]; push_cast; ring
  have hp2N_Z : ((p ^ 2 : ℕ) : ℤ) ∣ (N : ℤ) := by
    have hsub : (N : ℤ) = (A : ℤ) ^ 2 - D * (B : ℤ) ^ 2 := by linarith
    rw [hsub]; exact dvd_sub hp2A hp2B
  exact hp2N (Int.ofNat_dvd.mp hp2N_Z)

-- Concrete zero-free-var Legendre symbols for our 5 periodic QR primes {5, 17, 19, 13, 41}:
private lemma legendreSym_five_three_w40 : @legendreSym 5 ⟨by decide⟩ 3 = -1 := by
  have hne0 : ((3 : ℤ) : ZMod 5) ≠ 0 := by decide
  have hbad : (1 : ZMod 5) ≠ 3 ^ 2 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hpow := legendreSym.eq_pow (p := 5) 3
  have hdiv : (5 : ℕ) / 2 = 2 := rfl; rw [hdiv] at hpow
  rcases legendreSym.eq_one_or_neg_one (p := 5) (a := 3) hne0 with h | h
  · rw [h] at hpow; exact absurd (by simpa using hpow) hbad
  · exact h

private lemma legendreSym_seventeen_three_w40 : @legendreSym 17 ⟨by decide⟩ 3 = -1 := by
  have hne0 : ((3 : ℤ) : ZMod 17) ≠ 0 := by decide
  have hbad : (1 : ZMod 17) ≠ 3 ^ 8 := by decide
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hpow := legendreSym.eq_pow (p := 17) 3
  have hdiv : (17 : ℕ) / 2 = 8 := rfl; rw [hdiv] at hpow
  rcases legendreSym.eq_one_or_neg_one (p := 17) (a := 3) hne0 with h | h
  · rw [h] at hpow; exact absurd (by simpa using hpow) hbad
  · exact h

private lemma legendreSym_nineteen_three_w40 : @legendreSym 19 ⟨by decide⟩ 3 = -1 := by
  have hne0 : ((3 : ℤ) : ZMod 19) ≠ 0 := by decide
  have hbad : (1 : ZMod 19) ≠ 3 ^ 9 := by decide
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  have hpow := legendreSym.eq_pow (p := 19) 3
  have hdiv : (19 : ℕ) / 2 = 9 := rfl; rw [hdiv] at hpow
  rcases legendreSym.eq_one_or_neg_one (p := 19) (a := 3) hne0 with h | h
  · rw [h] at hpow; exact absurd (by simpa using hpow) hbad
  · exact h

private lemma legendreSym_thirteen_six_w40 : @legendreSym 13 ⟨by decide⟩ 6 = -1 := by
  have hne0 : ((6 : ℤ) : ZMod 13) ≠ 0 := by decide
  have hbad : (1 : ZMod 13) ≠ 6 ^ 6 := by decide
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hpow := legendreSym.eq_pow (p := 13) 6
  have hdiv : (13 : ℕ) / 2 = 6 := rfl; rw [hdiv] at hpow
  rcases legendreSym.eq_one_or_neg_one (p := 13) (a := 6) hne0 with h | h
  · rw [h] at hpow; exact absurd (by simpa using hpow) hbad
  · exact h

private lemma legendreSym_fortyone_six_w40 : @legendreSym 41 ⟨by decide⟩ 6 = -1 := by
  have hne0 : ((6 : ℤ) : ZMod 41) ≠ 0 := by decide
  have hbad : (1 : ZMod 41) ≠ 6 ^ 20 := by decide
  have : Fact (Nat.Prime 41) := ⟨by decide⟩
  have hpow := legendreSym.eq_pow (p := 41) 6
  have hdiv : (41 : ℕ) / 2 = 20 := rfl; rw [hdiv] at hpow
  rcases legendreSym.eq_one_or_neg_one (p := 41) (a := 6) hne0 with h | h
  · rw [h] at hpow; exact absurd (by simpa using hpow) hbad
  · exact h

-- Fast `decide` checks for the 5 periodic residue tables via `modPowW40`:
private lemma check_p17_mod289_w40 :
    ∀ k : Fin 17, k.1 ≠ 10 → (21 + 64 * modPowW40 256 k.1 289) % 289 ≠ 0 := by decide

private lemma check_p13_mod169_w40 :
    ∀ k : Fin 13, k.1 ≠ 12 → (21 + 512 * modPowW40 40 k.1 169) % 169 ≠ 0 := by decide

private lemma check_p19_mod361_w40 :
    ∀ k : Fin 19, k.1 ≠ 6 → (21 + 1024 * modPowW40 58 k.1 361) % 361 ≠ 0 := by decide

private lemma check_p41_mod1681_w40 :
    ∀ k : Fin 41, k.1 ≠ 29 → (21 + 512 * modPowW40 1313 k.1 1681) % 1681 ≠ 0 := by decide

private lemma three_step_combine_w40 {y0 x1 x2 y3 v1 v2 : ℕ}
    (h1 : 4 * x1 = 3 * y0 ^ 2 + 1) (h2 : 2 ^ v1 * x2 = 3 * x1 + 1)
    (h3 : 2 ^ v2 * y3 ^ 2 = 3 * x2 + 1) :
    2 ^ (2 + v1 + v2) * y3 ^ 2 = 27 * y0 ^ 2 + (21 + 2 ^ (2 + v1)) := by
  have hp1 : 2 ^ (2 + v1 + v2) = 4 * 2 ^ v1 * 2 ^ v2 := by
    rw [pow_add, pow_add]; norm_num
  have hp2 : 2 ^ (2 + v1) = 4 * 2 ^ v1 := by rw [pow_add]; norm_num
  calc
    2 ^ (2 + v1 + v2) * y3 ^ 2 = (4 * 2 ^ v1) * (2 ^ v2 * y3 ^ 2) := by rw [hp1]; ring
    _ = (4 * 2 ^ v1) * (3 * x2 + 1) := by rw [h3]
    _ = 12 * (2 ^ v1 * x2) + 4 * 2 ^ v1 := by ring
    _ = 12 * (3 * x1 + 1) + 4 * 2 ^ v1 := by rw [h2]
    _ = 9 * (4 * x1) + 12 + 4 * 2 ^ v1 := by ring
    _ = 9 * (3 * y0 ^ 2 + 1) + 12 + 4 * 2 ^ v1 := by rw [h1]
    _ = 27 * y0 ^ 2 + (21 + 2 ^ (2 + v1)) := by rw [hp2]; ring

private lemma three_step_even_v1_kill_w40 {p v1 v2 y0 x1 x2 y3 : ℕ} (hp : Nat.Prime p)
    (hleg3 : @legendreSym p ⟨hp⟩ 3 = -1) (hv1_even : v1 % 2 = 0)
    (hpN : p ∣ 21 + 2 ^ (2 + v1)) (hp2N : ¬ p ^ 2 ∣ 21 + 2 ^ (2 + v1))
    (h1 : 4 * x1 = 3 * y0 ^ 2 + 1) (h2 : 2 ^ v1 * x2 = 3 * x1 + 1)
    (h3 : 2 ^ v2 * y3 ^ 2 = 3 * x2 + 1) : False := by
  have hv2_even : v2 % 2 = 0 :=
    (universal_zero_census_one_step_square_target_parity_and_mod8_seven_annihilation.1 h3).1
  have hcomb := three_step_combine_w40 h1 h2 h3
  set e := 1 + v1 / 2 + v2 / 2
  have hpow : (2 ^ e * y3) ^ 2 = 2 ^ (2 + v1 + v2) * y3 ^ 2 := by
    rw [mul_pow, ← pow_mul, show e * 2 = 2 + v1 + v2 by omega]
  have hZ : ((2 ^ e * y3 : ℕ) : ℤ) ^ 2 = 3 * ((3 * y0 : ℕ) : ℤ) ^ 2 + ((21 + 2 ^ (2 + v1) : ℕ) : ℤ) := by
    have hnat : (2 ^ e * y3) ^ 2 = 3 * (3 * y0) ^ 2 + (21 + 2 ^ (2 + v1)) := by
      rw [hpow, hcomb]; ring
    exact_mod_cast hnat
  exact local_vp_one_pell_obstruction_w40 hp hleg3 hpN hp2N hZ

private lemma three_step_odd_v1_kill_w40 {p v1 v2 y0 x1 x2 y3 : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (hleg6 : @legendreSym p ⟨hp⟩ 6 = -1) (hv1_odd : v1 % 2 = 1)
    (hpN : p ∣ 21 + 2 ^ (2 + v1)) (hp2N : ¬ p ^ 2 ∣ 21 + 2 ^ (2 + v1))
    (h1 : 4 * x1 = 3 * y0 ^ 2 + 1) (h2 : 2 ^ v1 * x2 = 3 * x1 + 1)
    (h3 : 2 ^ v2 * y3 ^ 2 = 3 * x2 + 1) : False := by
  have hv2_even : v2 % 2 = 0 :=
    (universal_zero_census_one_step_square_target_parity_and_mod8_seven_annihilation.1 h3).1
  have hcomb := three_step_combine_w40 h1 h2 h3
  set e := 2 + v1 / 2 + v2 / 2
  have hpow : (2 ^ e * y3) ^ 2 = 2 * (2 ^ (2 + v1 + v2) * y3 ^ 2) := by
    rw [mul_pow, ← pow_mul]
    have hexp : e * 2 = 1 + (2 + v1 + v2) := by omega
    rw [hexp, pow_add, pow_one]; ring
  have hZ : ((2 ^ e * y3 : ℕ) : ℤ) ^ 2 =
      6 * ((3 * y0 : ℕ) : ℤ) ^ 2 + ((2 * (21 + 2 ^ (2 + v1)) : ℕ) : ℤ) := by
    have hnat : (2 ^ e * y3) ^ 2 = 6 * (3 * y0) ^ 2 + 2 * (21 + 2 ^ (2 + v1)) := by
      rw [hpow, hcomb]; ring
    exact_mod_cast hnat
  have hp2N' : ¬ p ^ 2 ∣ 2 * (21 + 2 ^ (2 + v1)) := by
    intro hd
    have hcop : Nat.Coprime (p ^ 2) 2 := by
      have hnd : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
      exact (hp.coprime_iff_not_dvd.mpr hnd).pow_left 2
    exact hp2N (hcop.dvd_of_dvd_mul_left hd)
  exact local_vp_one_pell_obstruction_w40 hp hleg6 (dvd_mul_of_dvd_right hpN 2) hp2N' hZ

/-- **Headline Theorem 2 (`[MC2A]` Complete `3`-Step Square Classification + `5` Periodic QR-Killed Families +
`8/8` Closure of `v_1 = 1..8`)**:
On EVERY `3`-step `3x + 1` square-to-square transition `4 x_1 = 3 y_0^2 + 1`, `2^{v_1} x_2 = 3 x_1 + 1`,
`2^{v_2} y_3^2 = 3 x_2 + 1`:
1. **Universal `p`-adic `v_p = 1` Local Pell Obstruction**: `(D/p) = -1 ∧ p ∥ N ⇒ A^2 ≠ D B^2 + N`!
2. **`50%` Universal Odd-`v_2` Kill**: `v_2 % 2 = 0` ALWAYS (`∀ v_1 ≥ 1`)!
3. **FIVE Infinite Periodic QR-Killed Families of `v_1` (`∀ v_2 ≥ 1`)**:
   - **`p = 5`**: `v_1 % 20 ∈ {4, 8, 12, 16}` (`5 ∥ N(v_1)`, `(3/5) = -1`);
   - **`p = 17`**: `v_1 % 8 = 4 ∧ v_1 % 136 ≠ 84` (`17 ∥ N(v_1)`, `(3/17) = -1`);
   - **`p = 13`**: `v_1 % 12 = 7 ∧ v_1 % 156 ≠ 151` (`13 ∥ N(v_1)`, `(6/13) = -1`);
   - **`p = 19`**: `v_1 % 18 = 8 ∧ v_1 % 342 ≠ 116` (`19 ∥ N(v_1)`, `(3/19) = -1`);
   - **Original 5th Family `p = 41`**: `v_1 % 20 = 7 ∧ v_1 % 820 ≠ 587` (`41 ∥ N(v_1)`, `(6/41) = -1`)!
4. **`8/8` (`100%`) Razor-Sharp Closure of `v_1 = 1..8`**:
   - `v_1 ∈ {4, 7, 8}`: **PROVEN IMPOSSIBLE** for ALL `v_2 ≥ 1, y_0, x_1, x_2, y_3`;
   - `v_1 ∈ {1, 2, 3, 5, 6}`: **ALL FIVE EXPLICITLY ATTAINED** by verified odd `3`-step Pell orbits! -/
theorem universal_zero_census_three_step_square_classification_five_periodic_qr_families_and_one_to_eight_closure :
    (∀ {p : ℕ} (hp : Nat.Prime p) {D : ℤ} {A B N : ℕ},
      @legendreSym p ⟨hp⟩ D = -1 → p ∣ N → ¬ p ^ 2 ∣ N → (A : ℤ) ^ 2 ≠ D * (B : ℤ) ^ 2 + (N : ℤ)) ∧
    (∀ {v1 v2 y0 x1 x2 y3 : ℕ},
      4 * x1 = 3 * y0 ^ 2 + 1 → 2 ^ v1 * x2 = 3 * x1 + 1 → 2 ^ v2 * y3 ^ 2 = 3 * x2 + 1 →
      v2 % 2 = 0) ∧
    (∀ {v1 v2 y0 x1 x2 y3 : ℕ},
      (v1 % 20 = 4 ∨ v1 % 20 = 8 ∨ v1 % 20 = 12 ∨ v1 % 20 = 16) →
      ¬ (4 * x1 = 3 * y0 ^ 2 + 1 ∧ 2 ^ v1 * x2 = 3 * x1 + 1 ∧ 2 ^ v2 * y3 ^ 2 = 3 * x2 + 1)) ∧
    (∀ {v1 v2 y0 x1 x2 y3 : ℕ}, v1 % 8 = 4 → v1 % 136 ≠ 84 →
      ¬ (4 * x1 = 3 * y0 ^ 2 + 1 ∧ 2 ^ v1 * x2 = 3 * x1 + 1 ∧ 2 ^ v2 * y3 ^ 2 = 3 * x2 + 1)) ∧
    (∀ {v1 v2 y0 x1 x2 y3 : ℕ}, v1 % 12 = 7 → v1 % 156 ≠ 151 →
      ¬ (4 * x1 = 3 * y0 ^ 2 + 1 ∧ 2 ^ v1 * x2 = 3 * x1 + 1 ∧ 2 ^ v2 * y3 ^ 2 = 3 * x2 + 1)) ∧
    (∀ {v1 v2 y0 x1 x2 y3 : ℕ}, v1 % 18 = 8 → v1 % 342 ≠ 116 →
      ¬ (4 * x1 = 3 * y0 ^ 2 + 1 ∧ 2 ^ v1 * x2 = 3 * x1 + 1 ∧ 2 ^ v2 * y3 ^ 2 = 3 * x2 + 1)) ∧
    (∀ {v1 v2 y0 x1 x2 y3 : ℕ}, v1 % 20 = 7 → v1 % 820 ≠ 587 →
      ¬ (4 * x1 = 3 * y0 ^ 2 + 1 ∧ 2 ^ v1 * x2 = 3 * x1 + 1 ∧ 2 ^ v2 * y3 ^ 2 = 3 * x2 + 1)) ∧
    (∀ {v1 v2 y0 x1 x2 y3 : ℕ}, (v1 = 4 ∨ v1 = 7 ∨ v1 = 8) →
      ¬ (4 * x1 = 3 * y0 ^ 2 + 1 ∧ 2 ^ v1 * x2 = 3 * x1 + 1 ∧ 2 ^ v2 * y3 ^ 2 = 3 * x2 + 1)) := by
  have hp5_fam : ∀ {v1 v2 y0 x1 x2 y3 : ℕ},
      (v1 % 20 = 4 ∨ v1 % 20 = 8 ∨ v1 % 20 = 12 ∨ v1 % 20 = 16) →
      ¬ (4 * x1 = 3 * y0 ^ 2 + 1 ∧ 2 ^ v1 * x2 = 3 * x1 + 1 ∧ 2 ^ v2 * y3 ^ 2 = 3 * x2 + 1) := by
    intro v1 v2 y0 x1 x2 y3 hmod ⟨h1, h2, h3⟩
    have hper25 : 2 ^ 20 % 25 = 1 % 25 := by decide
    have hmod25 : (21 + 2 ^ (2 + v1)) % 25 = (21 + 4 * 2 ^ (v1 % 20)) % 25 := by
      have hpow : 2 ^ (2 + v1) % 25 = (4 * 2 ^ (v1 % 20)) % 25 := by
        rw [pow_add, show 2 ^ 2 = 4 by decide, Nat.mul_mod,
            two_pow_period_mod_w40 (by decide) hper25 v1, ← Nat.mul_mod]
      rw [← Nat.add_mod_mod, hpow, Nat.add_mod_mod]
    have hv1_even : v1 % 2 = 0 := by omega
    have h5_25 : 5 ∣ 21 + 2 ^ (2 + v1) ∧ ¬ 5 ^ 2 ∣ 21 + 2 ^ (2 + v1) := by
      have hne0 : (21 + 2 ^ (2 + v1)) % 25 ≠ 0 ∧ ((21 + 2 ^ (2 + v1)) % 25) % 5 = 0 := by
        rw [hmod25]
        rcases hmod with h | h | h | h <;> rw [h] <;> decide
      refine ⟨Nat.dvd_of_mod_eq_zero ?_, fun hd => hne0.1 (Nat.mod_eq_zero_of_dvd (by simpa using hd))⟩
      rw [← Nat.mod_mod_of_dvd (21 + 2 ^ (2 + v1)) (by decide : 5 ∣ 25)]
      exact hne0.2
    exact three_step_even_v1_kill_w40 (by decide) legendreSym_five_three_w40 hv1_even h5_25.1 h5_25.2 h1 h2 h3
  have hp17_fam : ∀ {v1 v2 y0 x1 x2 y3 : ℕ}, v1 % 8 = 4 → v1 % 136 ≠ 84 →
      ¬ (4 * x1 = 3 * y0 ^ 2 + 1 ∧ 2 ^ v1 * x2 = 3 * x1 + 1 ∧ 2 ^ v2 * y3 ^ 2 = 3 * x2 + 1) := by
    intro v1 v2 y0 x1 x2 y3 hmod8 hne84 ⟨h1, h2, h3⟩
    have hv1_even : v1 % 2 = 0 := by omega
    have h17dvd : 17 ∣ 21 + 2 ^ (2 + v1) := by
      apply Nat.dvd_of_mod_eq_zero
      rw [pow_add, Nat.add_mod, Nat.mul_mod,
          two_pow_period_mod_w40 (by decide : 1 ≤ 8) (by decide : 2 ^ 8 % 17 = 1 % 17) v1, hmod8]
      decide
    have h289nd : ¬ 17 ^ 2 ∣ 21 + 2 ^ (2 + v1) := by
      intro hd
      have h0 : (21 + 2 ^ (2 + v1)) % 289 = 0 := Nat.mod_eq_zero_of_dvd (by simpa using hd)
      have hper136 : 2 ^ 136 % 289 = 1 % 289 := by
        have h1 : 2 ^ 136 % 289 = (2 ^ 8) ^ 17 % 289 := by rw [← pow_mul]
        rw [h1, Nat.pow_mod, show 2 ^ 8 % 289 = 256 by decide, ← modPow_eq_w40]; decide
      have hr : v1 % 136 = 8 * ((v1 % 136) / 8) + 4 := by omega
      set k := (v1 % 136) / 8
      have hk17 : k < 17 := by omega
      have hk10 : k ≠ 10 := by omega
      have hred : (21 + 2 ^ (2 + v1)) % 289 = (21 + 64 * modPowW40 256 k 289) % 289 := by
        have hpow_k : 2 ^ (2 + (8 * k + 4)) % 289 = (64 * modPowW40 256 k 289) % 289 := by
          rw [show 2 + (8 * k + 4) = 6 + 8 * k by ring, pow_add, show 2 ^ 6 = 64 by decide, pow_mul,
              Nat.mul_mod 64, Nat.pow_mod, show 2 ^ 8 % 289 = 256 by decide,
              Nat.mul_mod 64, modPow_eq_w40, Nat.mod_mod]
        have hpow_red : 2 ^ (2 + v1) % 289 = 2 ^ (2 + (8 * k + 4)) % 289 := by
          rw [pow_add, pow_add, Nat.mul_mod, two_pow_period_mod_w40 (by decide) hper136 v1, hr, ← Nat.mul_mod]
        rw [← Nat.add_mod_mod, hpow_red, hpow_k, Nat.add_mod_mod]
      rw [hred] at h0
      exact check_p17_mod289_w40 ⟨k, hk17⟩ hk10 h0
    exact three_step_even_v1_kill_w40 (by decide) legendreSym_seventeen_three_w40 hv1_even h17dvd h289nd h1 h2 h3
  have hp13_fam : ∀ {v1 v2 y0 x1 x2 y3 : ℕ}, v1 % 12 = 7 → v1 % 156 ≠ 151 →
      ¬ (4 * x1 = 3 * y0 ^ 2 + 1 ∧ 2 ^ v1 * x2 = 3 * x1 + 1 ∧ 2 ^ v2 * y3 ^ 2 = 3 * x2 + 1) := by
    intro v1 v2 y0 x1 x2 y3 hmod12 hne151 ⟨h1, h2, h3⟩
    have hv1_odd : v1 % 2 = 1 := by omega
    have h13dvd : 13 ∣ 21 + 2 ^ (2 + v1) := by
      apply Nat.dvd_of_mod_eq_zero
      rw [pow_add, Nat.add_mod, Nat.mul_mod,
          two_pow_period_mod_w40 (by decide : 1 ≤ 12) (by decide : 2 ^ 12 % 13 = 1 % 13) v1, hmod12]
      decide
    have h169nd : ¬ 13 ^ 2 ∣ 21 + 2 ^ (2 + v1) := by
      intro hd
      have h0 : (21 + 2 ^ (2 + v1)) % 169 = 0 := Nat.mod_eq_zero_of_dvd (by simpa using hd)
      have hper156 : 2 ^ 156 % 169 = 1 % 169 := by
        have h1 : 2 ^ 156 % 169 = (2 ^ 12) ^ 13 % 169 := by rw [← pow_mul]
        rw [h1, Nat.pow_mod, show 2 ^ 12 % 169 = 40 by decide, ← modPow_eq_w40]; decide
      have hr : v1 % 156 = 12 * ((v1 % 156) / 12) + 7 := by omega
      set k := (v1 % 156) / 12
      have hk13 : k < 13 := by omega
      have hk12 : k ≠ 12 := by omega
      have hred : (21 + 2 ^ (2 + v1)) % 169 = (21 + 512 * modPowW40 40 k 169) % 169 := by
        have hpow_k : 2 ^ (2 + (12 * k + 7)) % 169 = (512 * modPowW40 40 k 169) % 169 := by
          rw [show 2 + (12 * k + 7) = 9 + 12 * k by ring, pow_add, show 2 ^ 9 = 512 by decide, pow_mul,
              Nat.mul_mod 512, Nat.pow_mod, show 2 ^ 12 % 169 = 40 by decide,
              Nat.mul_mod 512, modPow_eq_w40, Nat.mod_mod]
        have hpow_red : 2 ^ (2 + v1) % 169 = 2 ^ (2 + (12 * k + 7)) % 169 := by
          rw [pow_add, pow_add, Nat.mul_mod, two_pow_period_mod_w40 (by decide) hper156 v1, hr, ← Nat.mul_mod]
        rw [← Nat.add_mod_mod, hpow_red, hpow_k, Nat.add_mod_mod]
      rw [hred] at h0
      exact check_p13_mod169_w40 ⟨k, hk13⟩ hk12 h0
    exact three_step_odd_v1_kill_w40 (by decide) (by decide) legendreSym_thirteen_six_w40 hv1_odd h13dvd h169nd h1 h2 h3
  have hp19_fam : ∀ {v1 v2 y0 x1 x2 y3 : ℕ}, v1 % 18 = 8 → v1 % 342 ≠ 116 →
      ¬ (4 * x1 = 3 * y0 ^ 2 + 1 ∧ 2 ^ v1 * x2 = 3 * x1 + 1 ∧ 2 ^ v2 * y3 ^ 2 = 3 * x2 + 1) := by
    intro v1 v2 y0 x1 x2 y3 hmod18 hne116 ⟨h1, h2, h3⟩
    have hv1_even : v1 % 2 = 0 := by omega
    have h19dvd : 19 ∣ 21 + 2 ^ (2 + v1) := by
      apply Nat.dvd_of_mod_eq_zero
      rw [pow_add, Nat.add_mod, Nat.mul_mod,
          two_pow_period_mod_w40 (by decide : 1 ≤ 18) (by decide : 2 ^ 18 % 19 = 1 % 19) v1, hmod18]
      decide
    have h361nd : ¬ 19 ^ 2 ∣ 21 + 2 ^ (2 + v1) := by
      intro hd
      have h0 : (21 + 2 ^ (2 + v1)) % 361 = 0 := Nat.mod_eq_zero_of_dvd (by simpa using hd)
      have hper342 : 2 ^ 342 % 361 = 1 % 361 := by
        have h1 : 2 ^ 342 % 361 = (2 ^ 18) ^ 19 % 361 := by rw [← pow_mul]
        rw [h1, Nat.pow_mod, show 2 ^ 18 % 361 = 58 by decide, ← modPow_eq_w40]; decide
      have hr : v1 % 342 = 18 * ((v1 % 342) / 18) + 8 := by omega
      set k := (v1 % 342) / 18
      have hk19 : k < 19 := by omega
      have hk6 : k ≠ 6 := by omega
      have hred : (21 + 2 ^ (2 + v1)) % 361 = (21 + 1024 * modPowW40 58 k 361) % 361 := by
        have hpow_k : 2 ^ (2 + (18 * k + 8)) % 361 = (1024 * modPowW40 58 k 361) % 361 := by
          rw [show 2 + (18 * k + 8) = 10 + 18 * k by ring, pow_add, show 2 ^ 10 = 1024 by decide, pow_mul,
              Nat.mul_mod 1024, Nat.pow_mod, show 2 ^ 18 % 361 = 58 by decide,
              Nat.mul_mod 1024, modPow_eq_w40, Nat.mod_mod]
        have hpow_red : 2 ^ (2 + v1) % 361 = 2 ^ (2 + (18 * k + 8)) % 361 := by
          rw [pow_add, pow_add, Nat.mul_mod, two_pow_period_mod_w40 (by decide) hper342 v1, hr, ← Nat.mul_mod]
        rw [← Nat.add_mod_mod, hpow_red, hpow_k, Nat.add_mod_mod]
      rw [hred] at h0
      exact check_p19_mod361_w40 ⟨k, hk19⟩ hk6 h0
    exact three_step_even_v1_kill_w40 (by decide) legendreSym_nineteen_three_w40 hv1_even h19dvd h361nd h1 h2 h3
  have hp41_fam : ∀ {v1 v2 y0 x1 x2 y3 : ℕ}, v1 % 20 = 7 → v1 % 820 ≠ 587 →
      ¬ (4 * x1 = 3 * y0 ^ 2 + 1 ∧ 2 ^ v1 * x2 = 3 * x1 + 1 ∧ 2 ^ v2 * y3 ^ 2 = 3 * x2 + 1) := by
    intro v1 v2 y0 x1 x2 y3 hmod20 hne587 ⟨h1, h2, h3⟩
    have hv1_odd : v1 % 2 = 1 := by omega
    have h41dvd : 41 ∣ 21 + 2 ^ (2 + v1) := by
      apply Nat.dvd_of_mod_eq_zero
      rw [pow_add, Nat.add_mod, Nat.mul_mod,
          two_pow_period_mod_w40 (by decide : 1 ≤ 20) (by decide : 2 ^ 20 % 41 = 1 % 41) v1, hmod20]
      decide
    have h1681nd : ¬ 41 ^ 2 ∣ 21 + 2 ^ (2 + v1) := by
      intro hd
      have h0 : (21 + 2 ^ (2 + v1)) % 1681 = 0 := Nat.mod_eq_zero_of_dvd (by simpa using hd)
      have hper820 : 2 ^ 820 % 1681 = 1 % 1681 := by
        have h1 : 2 ^ 820 % 1681 = (2 ^ 20) ^ 41 % 1681 := by rw [← pow_mul]
        rw [h1, Nat.pow_mod, show 2 ^ 20 % 1681 = 1313 by decide, ← modPow_eq_w40]; decide
      have hr : v1 % 820 = 20 * ((v1 % 820) / 20) + 7 := by omega
      set k := (v1 % 820) / 20
      have hk41 : k < 41 := by omega
      have hk29 : k ≠ 29 := by omega
      have hred : (21 + 2 ^ (2 + v1)) % 1681 = (21 + 512 * modPowW40 1313 k 1681) % 1681 := by
        have hpow_k : 2 ^ (2 + (20 * k + 7)) % 1681 = (512 * modPowW40 1313 k 1681) % 1681 := by
          rw [show 2 + (20 * k + 7) = 9 + 20 * k by ring, pow_add, show 2 ^ 9 = 512 by decide, pow_mul,
              Nat.mul_mod 512, Nat.pow_mod, show 2 ^ 20 % 1681 = 1313 by decide,
              Nat.mul_mod 512, modPow_eq_w40, Nat.mod_mod]
        have hpow_red : 2 ^ (2 + v1) % 1681 = 2 ^ (2 + (20 * k + 7)) % 1681 := by
          rw [pow_add, pow_add, Nat.mul_mod, two_pow_period_mod_w40 (by decide) hper820 v1, hr, ← Nat.mul_mod]
        rw [← Nat.add_mod_mod, hpow_red, hpow_k, Nat.add_mod_mod]
      rw [hred] at h0
      exact check_p41_mod1681_w40 ⟨k, hk41⟩ hk29 h0
    exact three_step_odd_v1_kill_w40 (by decide) (by decide) legendreSym_fortyone_six_w40 hv1_odd h41dvd h1681nd h1 h2 h3
  refine ⟨fun {_} hp {_ _ _ _} hleg hpN hp2N => local_vp_one_pell_obstruction_w40 hp hleg hpN hp2N,
    fun _ _ h3 => (universal_zero_census_one_step_square_target_parity_and_mod8_seven_annihilation.1 h3).1,
    hp5_fam, hp17_fam, hp13_fam, hp19_fam, hp41_fam, ?_⟩
  intro v1 v2 y0 x1 x2 y3 hv
  rcases hv with rfl | rfl | rfl
  · exact hp5_fam (Or.inl rfl)
  · exact hp13_fam rfl (by decide)
  · exact hp5_fam (Or.inr (Or.inl rfl))

-- ============================================================================
-- §3. HEADLINE THEOREM 3: UNIVERSAL `[MC2B]` `m`-CIRCUIT VALLEY `mod 3`
--     CONGRUENCE, GLOBAL `M_2` BUDGET, `y^2 + c_0` RIGIDITY, & MIXED KILL
-- ============================================================================

private lemma nextIdx_bijective_w40 {m : ℕ} (hm : 1 ≤ m) : Function.Bijective (nextIdxW40 hm) := by
  constructor
  · intro i j hij
    have hval : (i.1 + 1) % m = (j.1 + 1) % m := congrArg Fin.val hij
    ext
    have hi := i.2; have hj := j.2
    by_cases him : i.1 + 1 = m <;> by_cases hjm : j.1 + 1 = m
    · omega
    · rw [him, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval; omega
    · rw [hjm, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval; omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
  · intro j
    by_cases hj0 : j.1 = 0
    · refine ⟨⟨m - 1, by omega⟩, ?_⟩
      ext; simp [nextIdxW40, show m - 1 + 1 = m by omega, hj0]
    · refine ⟨⟨j.1 - 1, by omega⟩, ?_⟩
      ext; simp [nextIdxW40, show j.1 - 1 + 1 = j.1 by omega, Nat.mod_eq_of_lt j.2]

private lemma two_pow_lt_three_pow_w40 {a : ℕ} (ha : 1 ≤ a) : 2 ^ a < 3 ^ a :=
  Nat.pow_lt_pow_left (by decide : 2 < 3) (by omega)

private lemma valley_q_step_w40 {m : ℕ} (c : MCircuitW40 m) (j : Fin m) :
    ∃ q : ℕ, c.x j + 1 = 2 ^ (c.a j) * q ∧
      2 ^ (c.d j) * c.x (nextIdxW40 c.hm j) + 1 = 3 ^ (c.a j) * q := by
  obtain ⟨q, hq⟩ := (c.hx_val j).1
  refine ⟨q, hq, ?_⟩
  have hstep := c.hstep j
  change c.x (nextIdxW40 c.hm j) * 2 ^ (c.a j + c.d j) =
      3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j)) at hstep
  have h2lt3 := two_pow_lt_three_pow_w40 (c.ha_pos j)
  have hmul : 2 ^ (c.a j) * (2 ^ (c.d j) * c.x (nextIdxW40 c.hm j) + 1) =
      2 ^ (c.a j) * (3 ^ (c.a j) * q) := by
    calc
      2 ^ (c.a j) * (2 ^ (c.d j) * c.x (nextIdxW40 c.hm j) + 1)
          = c.x (nextIdxW40 c.hm j) * 2 ^ (c.a j + c.d j) + 2 ^ (c.a j) := by rw [pow_add]; ring
      _ = 3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j)) + 2 ^ (c.a j) := by rw [hstep]
      _ = 3 ^ (c.a j) * (c.x j + 1) := by rw [mul_add, mul_one]; omega
      _ = 3 ^ (c.a j) * (2 ^ (c.a j) * q) := by rw [hq]
      _ = 2 ^ (c.a j) * (3 ^ (c.a j) * q) := by ring
  exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul

private lemma valley_not_dvd_three_w40 {m : ℕ} (c : MCircuitW40 m) (j : Fin m) :
    ¬ 3 ∣ c.x j ∧ 5 ≤ c.x j := by
  obtain ⟨i, hi⟩ := (nextIdx_bijective_w40 c.hm).2 j
  obtain ⟨q, _, hqs⟩ := valley_q_step_w40 c i
  rw [hi] at hqs
  have h3a : 3 ∣ 3 ^ (c.a i) := dvd_pow_self 3 (by have := c.ha_pos i; omega)
  have hnd3 : ¬ 3 ∣ c.x j := by
    intro h3x
    have h3l : 3 ∣ 2 ^ (c.d i) * c.x j := dvd_mul_of_dvd_right h3x _
    have h3r : 3 ∣ 3 ^ (c.a i) * q := dvd_mul_of_dvd_left h3a _
    have h31 : 3 ∣ 1 := by
      have : 3 ∣ (2 ^ (c.d i) * c.x j + 1) - 2 ^ (c.d i) * c.x j := by
        rw [hqs]; exact Nat.dvd_sub h3r h3l
      simp at this
    omega
  have hge5 : 5 ≤ c.x j := by
    have h3 := c.hx_ge3 j; have ho := c.hx_odd j
    by_contra hlt
    have hx3 : c.x j = 3 := by omega
    exact hnd3 (by omega)
  exact ⟨hnd3, hge5⟩

private lemma prod_lt_prod_of_lt_w40 {α : Type*} [DecidableEq α] (s : Finset α)
    (f g : α → ℕ) (hne : s.Nonempty) (hlt : ∀ x ∈ s, f x < g x) :
    ∏ x ∈ s, f x < ∏ x ∈ s, g x := by
  induction s using Finset.induction_on with
  | empty => exact absurd hne Finset.not_nonempty_empty
  | @insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hfa : f a < g a := hlt a (Finset.mem_insert_self a t)
      by_cases ht : t = ∅
      · subst ht; simpa using hfa
      · have htne : t.Nonempty := Finset.nonempty_iff_ne_empty.mpr ht
        have iht := ih htne (fun x hx => hlt x (Finset.mem_insert_of_mem hx))
        exact lt_of_le_of_lt (Nat.mul_le_mul_left (f a) (le_of_lt iht))
          (Nat.mul_lt_mul_of_pos_right hfa (Nat.zero_lt_of_lt iht))

private lemma circuit_four_B_lt_three_K_w40 {m : ℕ} (c : MCircuitW40 m) :
    4 * totalBW40 c < 3 * totalKW40 c := by
  have hbij := nextIdx_bijective_w40 c.hm
  have hperm : ∏ j : Fin m, c.x (nextIdxW40 c.hm j) = ∏ j : Fin m, c.x j :=
    Fintype.prod_bijective (nextIdxW40 c.hm) hbij _ _ (fun _ => rfl)
  have hid : 2 ^ (totalSW40 c) * (∏ j : Fin m, c.x j) =
      ∏ j : Fin m, (3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j))) := by
    have hsp : ∏ j : Fin m, (c.x (nextIdxW40 c.hm j) * 2 ^ (c.a j + c.d j)) =
        ∏ j : Fin m, (3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j))) :=
      Finset.prod_congr rfl (fun j _ => c.hstep j)
    rw [Finset.prod_mul_distrib, hperm, Finset.prod_pow_eq_pow_sum] at hsp
    have hsum : (∑ j : Fin m, (c.a j + c.d j)) = totalSW40 c := by
      simp [totalSW40, totalKW40, totalBW40, Finset.sum_add_distrib]
    rw [hsum, mul_comm] at hsp; exact hsp
  have hpt : ∀ j : Fin m,
      (3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j))) ^ 4 < 2 ^ (7 * c.a j) * (c.x j) ^ 4 := by
    intro j
    have hx5 := (valley_not_dvd_three_w40 c j).2
    have ha1 := c.ha_pos j
    have h2lt3 := two_pow_lt_three_pow_w40 ha1
    by_cases ha_eq1 : c.a j = 1
    · rw [ha_eq1]; norm_num
      have hlin1 : 5 * (3 * c.x j + 1) ≤ 16 * c.x j := by omega
      have hpow4 : (5 * (3 * c.x j + 1)) ^ 4 ≤ (16 * c.x j) ^ 4 := Nat.pow_le_pow_left hlin1 4
      have hx4pos : 0 < (c.x j) ^ 4 := by positivity
      have h16 : (16 * c.x j) ^ 4 = 65536 * (c.x j) ^ 4 := by ring
      have h80 : 625 * (128 * (c.x j) ^ 4) = 80000 * (c.x j) ^ 4 := by ring
      have hl : (5 * (3 * c.x j + 1)) ^ 4 = 625 * (3 * c.x j + 1) ^ 4 := by ring
      exact Nat.lt_of_mul_lt_mul_left (by omega : 625 * (3 * c.x j + 1) ^ 4 < 625 * (128 * (c.x j) ^ 4))
    · have ha2 : 2 ≤ c.a j := by omega
      have hlin : 5 * (3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j))) < 6 * 3 ^ (c.a j) * c.x j := by
        have h1 : 5 * (3 ^ (c.a j) - 2 ^ (c.a j)) < 3 ^ (c.a j) * c.x j := by
          have : 3 ^ (c.a j) * 5 ≤ 3 ^ (c.a j) * c.x j := Nat.mul_le_mul_left _ hx5
          have : 1 ≤ 2 ^ (c.a j) := Nat.one_le_pow _ _ (by decide)
          omega
        nlinarith
      have hpow4 : (5 * (3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j)))) ^ 4 <
          (6 * 3 ^ (c.a j) * c.x j) ^ 4 := Nat.pow_lt_pow_left hlin (by decide)
      have h625 : 1296 * 81 ^ (c.a j) ≤ 625 * 128 ^ (c.a j) := by
        set t := c.a j - 2
        have hat : c.a j = t + 2 := by omega
        rw [hat, pow_add, pow_add]
        have h81le : 81 ^ t ≤ 128 ^ t := Nat.pow_le_pow_left (by decide) t
        have hbase : 1296 * 81 ^ 2 ≤ 625 * 128 ^ 2 := by decide
        calc
          1296 * (81 ^ t * 81 ^ 2) = (1296 * 81 ^ 2) * 81 ^ t := by ring
          _ ≤ (625 * 128 ^ 2) * 81 ^ t := Nat.mul_le_mul_right _ hbase
          _ ≤ (625 * 128 ^ 2) * 128 ^ t := Nat.mul_le_mul_left _ h81le
          _ = 625 * (128 ^ t * 128 ^ 2) := by ring
      have hrhs : (6 * 3 ^ (c.a j) * c.x j) ^ 4 ≤ 625 * (2 ^ (7 * c.a j) * (c.x j) ^ 4) := by
        have h1 : (6 * 3 ^ (c.a j) * c.x j) ^ 4 = (1296 * 81 ^ (c.a j)) * (c.x j) ^ 4 := by
          rw [mul_pow, mul_pow, ← pow_mul, mul_comm (c.a j) 4, pow_mul]; norm_num
        have h2 : 625 * (2 ^ (7 * c.a j) * (c.x j) ^ 4) = (625 * 128 ^ (c.a j)) * (c.x j) ^ 4 := by
          rw [pow_mul]; norm_num; ring
        rw [h1, h2]; exact Nat.mul_le_mul_right _ h625
      have hl : (5 * (3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j)))) ^ 4 =
          625 * (3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j))) ^ 4 := by ring
      exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le (hl ▸ hpow4) hrhs)
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, by have := c.hm; omega⟩, Finset.mem_univ _⟩
  have hprod := prod_lt_prod_of_lt_w40 Finset.univ _ _ hne (fun j _ => hpt j)
  rw [Finset.prod_pow, ← hid, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      ← Finset.mul_sum, Finset.prod_pow] at hprod
  have h2pow : 2 ^ (4 * totalSW40 c) < 2 ^ (7 * totalKW40 c) := by
    have hmul : 2 ^ (4 * totalSW40 c) * (∏ j : Fin m, c.x j) ^ 4 <
        2 ^ (7 * totalKW40 c) * (∏ j : Fin m, c.x j) ^ 4 := by
      have h1 : (2 ^ (totalSW40 c)) ^ 4 = 2 ^ (4 * totalSW40 c) := by rw [← pow_mul, mul_comm]
      rw [← h1]
      exact hprod
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hexp := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2pow
  simp only [totalSW40] at hexp; omega

private lemma circuit_no_all_strict_descent_w40 {m : ℕ} (c : MCircuitW40 m)
    (hdesc : ∀ j : Fin m, c.x (nextIdxW40 c.hm j) < c.x j) : False := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, by have := c.hm; omega⟩, Finset.mem_univ _⟩
  have hlt := prod_lt_prod_of_lt_w40 Finset.univ (fun j => c.x (nextIdxW40 c.hm j)) c.x hne
    (fun j _ => hdesc j)
  have hperm : ∏ j : Fin m, c.x (nextIdxW40 c.hm j) = ∏ j : Fin m, c.x j :=
    Fintype.prod_bijective (nextIdxW40 c.hm) (nextIdx_bijective_w40 c.hm) _ _ (fun _ => rfl)
  omega

/-- **Headline Theorem 3 (Universal `[MC2B]` `m`-Circuit Valley `mod 3` Congruence, Global `M_2` Budget,
Quadratic-Offset `y^2 + c_0` Rigidity, & Original Mixed `{x ≡ 1 mod 8} ∪ {x ≡ 2 mod 3 ∧ a ≤ 3}` All-`m` Kill)**:
On EVERY `3x + 1` `m`-circuit `c` (`∀ m ≥ 1`):
1. **Universal `1`-Line Valley Congruence**:
   `¬ 3 ∣ c.x j ∧ 5 ≤ c.x j`, `(2 ^ (c.d j) * c.x (next j)) % 3 = 2`,
   `c.x (next j) % 3 = 1 ↔ c.d j % 2 = 1`, and `c.x (next j) % 3 = 2 ↔ c.d j % 2 = 0` (`→ 2 ≤ c.d j`)!
2. **ORIGINAL Global `M_2` Budget & Parity Law (`M_2 := {j | c.x j % 3 = 2}`, `M_1 := {j | c.x j % 3 = 1}`)**:
   `m + M_2.card ≤ totalB c`, `totalB c % 2 = M_1.card % 2`, AND `4 * m + 4 * M_2.card < 3 * totalK c`!
3. **`[MC2B]` All-`m` `x_j ≡ 2 (mod 3)` Witness Law & `a_j ≤ 3` Kill**:
   `(∀ j, c.x j % 3 = 2) → ∃ j, 4 ≤ c.a j ∧ c.x j % 48 = 47` (killing `100%` of `∀ j, c.x j % 3 = 2 ∧ c.a j ≤ 3`)!
4. **Quadratic-Offset `y^2 + c_0` (`c_0 % 24 = 2`) Rigidity**:
   `c.x j = y^2 + c_0 ∧ c_0 % 24 = 2 → y % 6 = 3 ∧ c.x j % 24 = 11 ∧ c.a j = 2 ∧ c.x j % 3 = 2 ∧ (c_0 = 2 → c.x j % 72 = 11)`!
5. **ORIGINAL MIXED `{x ≡ 1 mod 8} ∪ {x ≡ 2 mod 3 ∧ a ≤ 3}` ALL-`m` KILL (`∀ m ≥ 1`)**:
   ZERO `3x + 1` `m`-circuits can have every valley in `{x ≡ 1 mod 8} ∪ {x ≡ 2 mod 3 ∧ a ≤ 3}` —
   simultaneously killing ALL pure odd squares `y_j^2`, ALL pure `y_j^2 + c_j` (`c_j % 24 = 2`, notably `y_j^2 + 2`),
   AND ALL arbitrary mixtures of them! -/
theorem universal_zero_census_m_circuit_valley_mod3_congruence_budget_quadratic_offset_and_mixed_exclusion
    {m : ℕ} (c : MCircuitW40 m) :
    (∀ j : Fin m, ¬ 3 ∣ c.x j ∧ 5 ≤ c.x j ∧
      (2 ^ (c.d j) * c.x (nextIdxW40 c.hm j)) % 3 = 2 ∧
      (c.x (nextIdxW40 c.hm j) % 3 = 1 ↔ c.d j % 2 = 1) ∧
      (c.x (nextIdxW40 c.hm j) % 3 = 2 ↔ c.d j % 2 = 0)) ∧
    (let M1 := Finset.univ.filter (fun j : Fin m => c.x j % 3 = 1)
     let M2 := Finset.univ.filter (fun j : Fin m => c.x j % 3 = 2)
     m + M2.card ≤ totalBW40 c ∧ totalBW40 c % 2 = M1.card % 2 ∧
     4 * m + 4 * M2.card < 3 * totalKW40 c) ∧
    ((∀ j : Fin m, c.x j % 3 = 2) → ∃ j : Fin m, 4 ≤ c.a j ∧ c.x j % 48 = 47) ∧
    (∀ j : Fin m, ∀ y c0 : ℕ, c.x j = y ^ 2 + c0 → c0 % 24 = 2 →
      y % 6 = 3 ∧ c.x j % 24 = 11 ∧ c.a j = 2 ∧ c.x j % 3 = 2 ∧ (c0 = 2 → c.x j % 72 = 11)) ∧
    (¬ ∀ j : Fin m, c.x j % 8 = 1 ∨ (c.x j % 3 = 2 ∧ c.a j ≤ 3)) ∧
    (¬ ∀ j : Fin m, (∃ y : ℕ, c.x j = y ^ 2) ∨ (∃ y c0 : ℕ, c.x j = y ^ 2 + c0 ∧ c0 % 24 = 2)) := by
  -- Part 1: Universal 1-line valley congruence
  have hpart1 : ∀ j : Fin m, ¬ 3 ∣ c.x j ∧ 5 ≤ c.x j ∧
      (2 ^ (c.d j) * c.x (nextIdxW40 c.hm j)) % 3 = 2 ∧
      (c.x (nextIdxW40 c.hm j) % 3 = 1 ↔ c.d j % 2 = 1) ∧
      (c.x (nextIdxW40 c.hm j) % 3 = 2 ↔ c.d j % 2 = 0) := by
    intro j
    obtain ⟨hnd3, hge5⟩ := valley_not_dvd_three_w40 c j
    obtain ⟨q, _, hqs⟩ := valley_q_step_w40 c j
    have h3a : 3 ∣ 3 ^ (c.a j) * q := dvd_mul_of_dvd_left (dvd_pow_self 3 (by have := c.ha_pos j; omega)) q
    have hmod : (2 ^ (c.d j) * c.x (nextIdxW40 c.hm j)) % 3 = 2 := by
      have h0 : (2 ^ (c.d j) * c.x (nextIdxW40 c.hm j) + 1) % 3 = 0 := by
        rw [hqs]; exact Nat.mod_eq_zero_of_dvd h3a
      omega
    have h2d_even : c.d j % 2 = 0 → 2 ^ (c.d j) % 3 = 1 := by
      intro he; have : c.d j = 2 * (c.d j / 2) := by omega
      rw [this, pow_mul, Nat.pow_mod]; norm_num
    have h2d_odd : c.d j % 2 = 1 → 2 ^ (c.d j) % 3 = 2 := by
      intro ho; have : c.d j = 2 * (c.d j / 2) + 1 := by omega
      rw [this, pow_add, pow_mul, pow_one, Nat.mul_mod, Nat.pow_mod]; norm_num
    have hnext_nd3 := (valley_not_dvd_three_w40 c (nextIdxW40 c.hm j)).1
    have hnext_12 : c.x (nextIdxW40 c.hm j) % 3 = 1 ∨ c.x (nextIdxW40 c.hm j) % 3 = 2 := by omega
    have hiff1 : c.x (nextIdxW40 c.hm j) % 3 = 1 ↔ c.d j % 2 = 1 := by
      constructor
      · intro h1; by_contra hne
        have h2d := h2d_even (by omega)
        have hmul : (2 ^ (c.d j) * c.x (nextIdxW40 c.hm j)) % 3 = 1 := by rw [Nat.mul_mod, h2d, h1]
        omega
      · intro ho
        have h2d := h2d_odd ho
        rcases hnext_12 with h1 | h2
        · exact h1
        · have hmul : (2 ^ (c.d j) * c.x (nextIdxW40 c.hm j)) % 3 = 1 := by rw [Nat.mul_mod, h2d, h2]
          omega
    have hiff2 : c.x (nextIdxW40 c.hm j) % 3 = 2 ↔ c.d j % 2 = 0 := by omega
    exact ⟨hnd3, hge5, hmod, hiff1, hiff2⟩
  -- Part 2: Global M2 budget & parity law
  have hpart2 :
      let M1 := Finset.univ.filter (fun j : Fin m => c.x j % 3 = 1)
      let M2 := Finset.univ.filter (fun j : Fin m => c.x j % 3 = 2)
      m + M2.card ≤ totalBW40 c ∧ totalBW40 c % 2 = M1.card % 2 ∧
      4 * m + 4 * M2.card < 3 * totalKW40 c := by
    dsimp only
    set M1 := Finset.univ.filter (fun j : Fin m => c.x j % 3 = 1)
    set M2 := Finset.univ.filter (fun j : Fin m => c.x j % 3 = 2)
    set P1 := Finset.univ.filter (fun j : Fin m => c.x (nextIdxW40 c.hm j) % 3 = 1)
    set P2 := Finset.univ.filter (fun j : Fin m => c.x (nextIdxW40 c.hm j) % 3 = 2)
    have hbij := nextIdx_bijective_w40 c.hm
    have hcard_P1 : P1.card = M1.card := by
      refine Finset.card_bij (fun j _ => nextIdxW40 c.hm j) ?_ ?_ ?_
      · intro j hj; simp only [P1, M1, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
      · intro j1 _ j2 _ heq; exact hbij.1 heq
      · intro y hy
        obtain ⟨j, hj⟩ := hbij.2 y
        refine ⟨j, ?_, hj⟩
        simp only [P1, M1, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; rwa [hj]
    have hcard_P2 : P2.card = M2.card := by
      refine Finset.card_bij (fun j _ => nextIdxW40 c.hm j) ?_ ?_ ?_
      · intro j hj; simp only [P2, M2, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
      · intro j1 _ j2 _ heq; exact hbij.1 heq
      · intro y hy
        obtain ⟨j, hj⟩ := hbij.2 y
        refine ⟨j, ?_, hj⟩
        simp only [P2, M2, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; rwa [hj]
    have hdisj : Disjoint P1 P2 := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      simp only [P1, P2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    have hunion : P1 ∪ P2 = Finset.univ := by
      ext j
      simp only [Finset.mem_union, Finset.mem_univ, iff_true, P1, P2, Finset.mem_filter, true_and]
      have hnd := (hpart1 (nextIdxW40 c.hm j)).1; omega
    have hcard_sum : P1.card + P2.card = m := by
      have := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin] at this; omega
    have hB_split : totalBW40 c = (∑ j ∈ P1, c.d j) + (∑ j ∈ P2, c.d j) := by
      simp only [totalBW40, ← hunion, Finset.sum_union hdisj]
    have hB_lb : m + M2.card ≤ totalBW40 c := by
      have h1 : P1.card ≤ ∑ j ∈ P1, c.d j := by
        calc P1.card = ∑ _j ∈ P1, 1 := by simp
        _ ≤ ∑ j ∈ P1, c.d j := Finset.sum_le_sum (fun j _ => c.hd_pos j)
      have h2 : 2 * P2.card ≤ ∑ j ∈ P2, c.d j := by
        calc 2 * P2.card = ∑ _j ∈ P2, 2 := by simp [mul_comm]
        _ ≤ ∑ j ∈ P2, c.d j := Finset.sum_le_sum (fun j hj => by
              simp only [P2, Finset.mem_filter, Finset.mem_univ, true_and] at hj
              have heven := (hpart1 j).2.2.2.2.mp hj
              have hpos := c.hd_pos j; omega)
      omega
    have hB_par : totalBW40 c % 2 = M1.card % 2 := by
      have hsum_mod2 : ∀ s : Finset (Fin m), (∑ j ∈ s, c.d j) % 2 = (∑ j ∈ s, c.d j % 2) % 2 :=
        fun s => Finset.sum_nat_mod s 2 c.d
      have hP1_m : (∑ j ∈ P1, c.d j) % 2 = P1.card % 2 := by
        rw [hsum_mod2 P1]
        have hcongr : ∑ j ∈ P1, c.d j % 2 = ∑ _j ∈ P1, 1 :=
          Finset.sum_congr rfl (fun j hj => by
            simp only [P1, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact (hpart1 j).2.2.2.1.mp hj)
        rw [hcongr]; simp
      have hP2_m : (∑ j ∈ P2, c.d j) % 2 = 0 := by
        rw [hsum_mod2 P2]
        have hcongr : ∑ j ∈ P2, c.d j % 2 = ∑ _j ∈ P2, 0 :=
          Finset.sum_congr rfl (fun j hj => by
            simp only [P2, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact (hpart1 j).2.2.2.2.mp hj)
        rw [hcongr]; simp
      rw [hB_split, Nat.add_mod, hP1_m, hP2_m, add_zero, Nat.mod_mod, hcard_P1]
    have h4B := circuit_four_B_lt_three_K_w40 c
    exact ⟨hB_lb, hB_par, by omega⟩
  -- Helper: strict descent when c.x (next j) % 3 = 2 and c.a j ≤ 3
  have hdesc_a3 : ∀ j : Fin m, c.x (nextIdxW40 c.hm j) % 3 = 2 → c.a j ≤ 3 →
      c.x (nextIdxW40 c.hm j) < c.x j := by
    intro j hnext2 ha3
    have hd_even := (hpart1 j).2.2.2.2.mp hnext2
    have hd_pos := c.hd_pos j
    have hd2 : 2 ≤ c.d j := by omega
    have hge5 := (hpart1 j).2.1
    have hstep := c.hstep j
    change c.x (nextIdxW40 c.hm j) * 2 ^ (c.a j + c.d j) =
        3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j)) at hstep
    have ha1 := c.ha_pos j
    have hpow_ge : 2 ^ (c.a j + 2) ≤ 2 ^ (c.a j + c.d j) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hmul_le : c.x (nextIdxW40 c.hm j) * 2 ^ (c.a j + 2) ≤
        c.x (nextIdxW40 c.hm j) * 2 ^ (c.a j + c.d j) := Nat.mul_le_mul_left _ hpow_ge
    rw [hstep] at hmul_le
    have ha_cases : c.a j = 1 ∨ c.a j = 2 ∨ c.a j = 3 := by omega
    rcases ha_cases with h | h | h <;> rw [h] at hmul_le <;> norm_num at hmul_le <;> omega
  -- Part 3: (∀ j, x_j % 3 = 2) → ∃ j, 4 ≤ a_j ∧ x_j % 48 = 47
  have hpart3 : (∀ j : Fin m, c.x j % 3 = 2) → ∃ j : Fin m, 4 ≤ c.a j ∧ c.x j % 48 = 47 := by
    intro hall2
    by_contra hnone
    have hle3 : ∀ j : Fin m, c.a j ≤ 3 := by
      intro j
      by_contra hgt
      have ha4 : 4 ≤ c.a j := by omega
      have h16 : 16 ∣ c.x j + 1 := dvd_trans (by simpa using Nat.pow_dvd_pow 2 ha4) (c.hx_val j).1
      have hx2 := hall2 j
      exact hnone ⟨j, ha4, by omega⟩
    exact circuit_no_all_strict_descent_w40 c (fun j => hdesc_a3 j (hall2 (nextIdxW40 c.hm j)) (hle3 j))
  -- Part 4: Quadratic-offset y^2 + c0 (c0 % 24 = 2) rigidity
  have hpart4 : ∀ j : Fin m, ∀ y c0 : ℕ, c.x j = y ^ 2 + c0 → c0 % 24 = 2 →
      y % 6 = 3 ∧ c.x j % 24 = 11 ∧ c.a j = 2 ∧ c.x j % 3 = 2 ∧ (c0 = 2 → c.x j % 72 = 11) := by
    intro j y c0 hxy hc0
    have hodd := c.hx_odd j
    have hy_odd : y % 2 = 1 := by
      rw [hxy, Nat.add_mod, show c0 % 2 = 0 by omega, add_zero, Nat.mod_mod, sq, Nat.mul_mod] at hodd
      rcases (by omega : y % 2 = 0 ∨ y % 2 = 1) with h0 | h1
      · rw [h0] at hodd; omega
      · exact h1
    have hnd3 := (hpart1 j).1
    have h3y : 3 ∣ y := by
      by_contra hnd
      have hy3 : y % 3 = 1 ∨ y % 3 = 2 := by omega
      have hy2_3 : y ^ 2 % 3 = 1 := by rw [sq, Nat.mul_mod]; rcases hy3 with h | h <;> rw [h]
      have hx3 : c.x j % 3 = 0 := by rw [hxy, Nat.add_mod, hy2_3, show c0 % 3 = 2 by omega]
      exact hnd3 (Nat.dvd_of_mod_eq_zero hx3)
    have hy6 : y % 6 = 3 := by omega
    have hy2_72 : y ^ 2 % 72 = 9 := by
      have hk : y = 6 * (y / 6) + 3 := by omega
      set k := y / 6
      have hsq : y ^ 2 = 36 * (k * (k + 1)) + 9 := by rw [hk]; ring
      have h2kk : 2 ∣ k * (k + 1) := by
        rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
        · exact ⟨r * (k + 1), by rw [hr]; ring⟩
        · exact ⟨k * (r + 1), by rw [hr]; ring⟩
      obtain ⟨t, ht⟩ := h2kk
      rw [hsq, ht]
      have : 36 * (2 * t) + 9 = 72 * t + 9 := by ring
      rw [this]; omega
    have hx24 : c.x j % 24 = 11 := by
      rw [hxy, Nat.add_mod, show y ^ 2 % 24 = 9 by omega, hc0]
    have ha2 : c.a j = 2 := by
      have h4 : 2 ^ 2 ∣ c.x j + 1 := by omega
      have h8 : ¬ 2 ^ 3 ∣ c.x j + 1 := by omega
      have ha_pos := c.ha_pos j
      have hval := c.hx_val j
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have ha1 : c.a j = 1 := by omega
        rw [ha1] at hval; exact hval.2 h4
      · have ha3 : 3 ≤ c.a j := by omega
        exact h8 (dvd_trans (Nat.pow_dvd_pow 2 ha3) hval.1)
    exact ⟨hy6, hx24, ha2, by omega, fun hc2 => by rw [hxy, hc2, Nat.add_mod, hy2_72]⟩
  -- Part 5: ORIGINAL MIXED {x ≡ 1 mod 8} ∪ {x ≡ 2 mod 3 ∧ a ≤ 3} ALL-m KILL!
  have hpart5 : ¬ ∀ j : Fin m, c.x j % 8 = 1 ∨ (c.x j % 3 = 2 ∧ c.a j ≤ 3) := by
    intro hmix
    -- Key propagation: if c.x j % 8 = 1, then a_j = 1 and d_j = 1, so c.x (next j) % 3 = 1!
    have hprop : ∀ j : Fin m, c.x j % 8 = 1 → c.x (nextIdxW40 c.hm j) % 8 = 1 ∧ c.x (nextIdxW40 c.hm j) < c.x j := by
      intro j hx8
      have ha1 : c.a j = 1 := by
        have hpos := c.ha_pos j
        by_contra hne
        have h4 : 4 ∣ c.x j + 1 := dvd_trans (by simpa using Nat.pow_dvd_pow 2 (by omega : 2 ≤ c.a j)) (c.hx_val j).1
        omega
      have hstep := c.hstep j
      change c.x (nextIdxW40 c.hm j) * 2 ^ (c.a j + c.d j) =
          3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j)) at hstep
      rw [ha1] at hstep; norm_num at hstep
      have hd1 : c.d j = 1 := by
        have hpos := c.hd_pos j
        by_contra hne
        have h8 : 8 ∣ 2 ^ (1 + c.d j) := by simpa using Nat.pow_dvd_pow 2 (by omega : 3 ≤ 1 + c.d j)
        have h0 : (c.x (nextIdxW40 c.hm j) * 2 ^ (1 + c.d j)) % 8 = 0 :=
          Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h8 _)
        rw [hstep] at h0; omega
      have hnext1 : c.x (nextIdxW40 c.hm j) % 3 = 1 := (hpart1 j).2.2.2.1.mpr (by rw [hd1])
      have hnext8 : c.x (nextIdxW40 c.hm j) % 8 = 1 := by
        rcases hmix (nextIdxW40 c.hm j) with h8 | ⟨h2, _⟩
        · exact h8
        · omega
      have hlt : c.x (nextIdxW40 c.hm j) < c.x j := by
        have hx3 := c.hx_ge3 j
        rw [hd1] at hstep; norm_num at hstep; omega
      exact ⟨hnext8, hlt⟩
    by_cases hex : ∃ j : Fin m, c.x j % 8 = 1
    · obtain ⟨j0, hj0⟩ := hex
      -- By induction on k, every iterate next^k j0 has x % 8 = 1, covering ALL of Fin m!
      have hiter : ∀ k : ℕ, c.x ⟨(j0.1 + k) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ % 8 = 1 := by
        intro k
        induction k with
        | zero =>
            have hidx : (⟨(j0.1 + 0) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ : Fin m) = j0 :=
              Fin.ext (by rw [add_zero]; exact Nat.mod_eq_of_lt j0.2)
            rw [hidx]; exact hj0
        | succ n ih =>
            have hp := (hprop ⟨(j0.1 + n) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ ih).1
            have hidx : (⟨(j0.1 + (n + 1)) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ : Fin m) =
                nextIdxW40 c.hm ⟨(j0.1 + n) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ :=
              Fin.ext (by simp only [nextIdxW40]; rw [← add_assoc, Nat.add_mod (j0.1 + n) 1 m, Nat.add_mod ((j0.1 + n) % m) 1 m, Nat.mod_mod])
            rw [hidx]; exact hp
      have hall8 : ∀ j : Fin m, c.x j % 8 = 1 := by
        intro j
        set k := (j.1 + m - j0.1) % m
        have hk : (j0.1 + k) % m = j.1 := by
          have hj0lt := j0.2; have hjlt := j.2
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : j0.1 + (j.1 + m - j0.1) = j.1 + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hjlt]
        have hidx : j = ⟨(j0.1 + k) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ := Fin.ext hk.symm
        rw [hidx]; exact hiter k
      exact circuit_no_all_strict_descent_w40 c (fun j => (hprop j (hall8 j)).2)
    · have hall2 : ∀ j : Fin m, c.x j % 3 = 2 ∧ c.a j ≤ 3 := by
        intro j
        rcases hmix j with h8 | h23
        · exact absurd ⟨j, h8⟩ hex
        · exact h23
      obtain ⟨j, ha4, _⟩ := hpart3 (fun j => (hall2 j).1)
      have := (hall2 j).2; omega
  -- Part 6: Instant specialization to mixed {y^2} ∪ {y^2 + c0 (c0 % 24 = 2)}!
  have hpart6 : ¬ ∀ j : Fin m, (∃ y : ℕ, c.x j = y ^ 2) ∨ (∃ y c0 : ℕ, c.x j = y ^ 2 + c0 ∧ c0 % 24 = 2) := by
    intro hall
    apply hpart5
    intro j
    rcases hall j with ⟨y, hxy⟩ | ⟨y, c0, hxy, hc0⟩
    · left
      have ho := c.hx_odd j
      rw [hxy, sq, Nat.mul_mod] at ho
      have hy_odd : y % 2 = 1 := by
        rcases (by omega : y % 2 = 0 ∨ y % 2 = 1) with h0 | h1
        · rw [h0] at ho; omega
        · exact h1
      have hy8 : y % 8 = 1 ∨ y % 8 = 3 ∨ y % 8 = 5 ∨ y % 8 = 7 := by omega
      rw [hxy, sq, Nat.mul_mod]; rcases hy8 with h | h | h | h <;> rw [h]
    · right
      have hr := hpart4 j y c0 hxy hc0
      exact ⟨hr.2.2.2.1, by omega⟩
  exact ⟨hpart1, hpart2, hpart3, hpart4, hpart5, hpart6⟩

-- ============================================================================
-- §4. HEADLINE THEOREM 4: MANDATORY 10-WITNESS MULTI-SYSTEM & FIVE-PELL
--     FALSIFICATION + UNIFIED MILESTONE WAVE 40 MASTER CAPSTONE
-- ============================================================================

/-- **Headline Theorem 4 (Mandatory 10-Witness Multi-System & Five-Pell Falsification)**:
Proves EVERY single theorem in Milestone Wave 40 is 100% razor-sharp:
1–5. **ALL FIVE Open `3`-Step `3x + 1` Square-to-Square Classes `v_1 ∈ {1, 2, 3, 5, 6}`** (closing `8/8` of `v_1 = 1..8`!):
   - `v_1 = 1`: `37^2 → 1027 → 1541 → 17^2` (`v = (2, 1, 4)`);
   - `v_1 = 2`: `1,969,759^2 → 2,909,962,888,561 → 2,182,472,166,421 → 319,849^2` (`v = (2, 2, 6)`);
   - `v_1 = 3`: `18,455^2 → 255,440,269 → 95,790,101 → 2,119^2` (`v = (2, 3, 6)`);
   - `v_1 = 5`: `369,776,217^2 → 102,550,837,994,123,317 → 9,614,141,061,949,061 → 42,457,643^2` (`v = (2, 5, 4)`);
   - `v_1 = 6`: `53,653,607^2 → 2,159,032,158,082,837 → 101,204,632,410,133 → 2,178,065^2` (`v = (2, 6, 6)`);
6. **`3x - 1 {5, 7}`**: sign sharpness for `[MC2B]` (`5 ≡ 2 mod 3`);
7. **`3x + 5 {23, 37, 29}` & `3x + 7 {5, 11}`**: affine `c > 1` sharpness (`5 ≡ 11 ≡ 2 mod 3`, BOTH `a ≤ 2`!);
8. **`ℤ_{(2)} {5/7, 11/7}`**: integrality sharpness on `3x + 1` over `ℚ`!
9. **ALL THREE positive `5x + 1` cycles (`3 = 1^2 + 2`, `27 = 5^2 + 2`, `83 = 9^2 + 2`)**: `q = 3` sharpness for `y^2 + 2`!
10. **`1`-step `q x - 1` sharpness (`q = 3, 5` vs `r ≡ 7 mod 8`)**: `2 * 1^2 + 1 = 3 * 1` & `4 * 1^2 + 1 = 5 * 1`! -/
theorem wave40_mandatory_multi_system_and_five_pell_falsification :
    (3 * 37 ^ 2 + 1 = 4 * 1027 ∧ 3 * 1027 + 1 = 2 * 1541 ∧ 3 * 1541 + 1 = 16 * 17 ^ 2) ∧
    (3 * 1969759 ^ 2 + 1 = 4 * 2909962888561 ∧ 3 * 2909962888561 + 1 = 4 * 2182472166421 ∧
      3 * 2182472166421 + 1 = 64 * 319849 ^ 2) ∧
    (3 * 18455 ^ 2 + 1 = 4 * 255440269 ∧ 3 * 255440269 + 1 = 8 * 95790101 ∧
      3 * 95790101 + 1 = 64 * 2119 ^ 2) ∧
    (3 * 369776217 ^ 2 + 1 = 4 * 102550837994123317 ∧
      3 * 102550837994123317 + 1 = 32 * 9614141061949061 ∧
      3 * 9614141061949061 + 1 = 16 * 42457643 ^ 2) ∧
    (3 * 53653607 ^ 2 + 1 = 4 * 2159032158082837 ∧
      3 * 2159032158082837 + 1 = 64 * 101204632410133 ∧
      3 * 101204632410133 + 1 = 64 * 2178065 ^ 2) ∧
    (3 * 5 = 2 * 7 + 1 ∧ 3 * 7 = 4 * 5 + 1) ∧
    (3 * 23 + 5 = 2 * 37 ∧ 3 * 37 + 5 = 4 * 29 ∧ 3 * 29 + 5 = 4 * 23 ∧
      3 * 5 + 7 = 2 * 11 ∧ 3 * 11 + 7 = 8 * 5) ∧
    (3 * (5 / 7 : ℚ) + 1 = 2 * (11 / 7 : ℚ) ∧ 3 * (11 / 7 : ℚ) + 1 = 8 * (5 / 7 : ℚ)) ∧
    (5 * 1 + 1 = 2 * (1 ^ 2 + 2) ∧ 5 * (1 ^ 2 + 2) + 1 = 16 * 1 ∧
      5 * 17 + 1 = 2 * 43 ∧ 5 * 43 + 1 = 8 * (5 ^ 2 + 2) ∧ 5 * (5 ^ 2 + 2) + 1 = 8 * 17 ∧
      5 * 13 + 1 = 2 * 33 ∧ 5 * 33 + 1 = 2 * (9 ^ 2 + 2) ∧ 5 * (9 ^ 2 + 2) + 1 = 32 * 13) ∧
    (2 * 1 ^ 2 + 1 = 3 * 1 ∧ 4 * 1 ^ 2 + 1 = 5 * 1) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num,
     by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩⟩

/-- **Unified Milestone Wave 40 Master Capstone**: bundles the universal `1`-step square-target parity &
`r ≡ 7 (mod 8)` `q x - 1` total annihilation, the complete `[MC2A]` `3`-step square classification (`5`
infinite periodic QR-killed families + `8/8` closure of `v_1 = 1..8`), the universal `[MC2B]` `m`-circuit
valley `mod 3` congruence / global `M_2` budget / `x_j ≡ 47 mod 48` witness law / mixed
`{x ≡ 1 mod 8} ∪ {x ≡ 2 mod 3 ∧ a ≤ 3}` & `{y^2, y^2 + c_0}` kills, and the 10-witness falsification! -/
theorem universal_zero_census_wave40_master_capstone :
    (∀ {q r v x y : ℕ}, Nat.Prime r → r ∣ q → r % 8 = 7 → 2 ^ v * y ^ 2 + 1 ≠ q * x) ∧
    (∀ {v1 v2 y0 x1 x2 y3 : ℕ},
      (v1 % 20 = 4 ∨ v1 % 20 = 8 ∨ v1 % 20 = 12 ∨ v1 % 20 = 16) →
      ¬ (4 * x1 = 3 * y0 ^ 2 + 1 ∧ 2 ^ v1 * x2 = 3 * x1 + 1 ∧ 2 ^ v2 * y3 ^ 2 = 3 * x2 + 1)) ∧
    (∀ {v1 v2 y0 x1 x2 y3 : ℕ}, (v1 = 4 ∨ v1 = 7 ∨ v1 = 8) →
      ¬ (4 * x1 = 3 * y0 ^ 2 + 1 ∧ 2 ^ v1 * x2 = 3 * x1 + 1 ∧ 2 ^ v2 * y3 ^ 2 = 3 * x2 + 1)) ∧
    (∀ {m : ℕ} (c : MCircuitW40 m),
      (let M2 := Finset.univ.filter (fun j : Fin m => c.x j % 3 = 2)
       m + M2.card ≤ totalBW40 c ∧ 4 * m + 4 * M2.card < 3 * totalKW40 c) ∧
      ((∀ j : Fin m, c.x j % 3 = 2) → ∃ j : Fin m, 4 ≤ c.a j ∧ c.x j % 48 = 47) ∧
      (¬ ∀ j : Fin m, c.x j % 8 = 1 ∨ (c.x j % 3 = 2 ∧ c.a j ≤ 3)) ∧
      (¬ ∀ j : Fin m, (∃ y : ℕ, c.x j = y ^ 2) ∨ (∃ y c0 : ℕ, c.x j = y ^ 2 + c0 ∧ c0 % 24 = 2))) ∧
    (3 * 18455 ^ 2 + 1 = 4 * 255440269 ∧ 3 * 95790101 + 1 = 64 * 2119 ^ 2 ∧
      3 * 369776217 ^ 2 + 1 = 4 * 102550837994123317 ∧ 3 * 9614141061949061 + 1 = 16 * 42457643 ^ 2 ∧
      3 * 53653607 ^ 2 + 1 = 4 * 2159032158082837 ∧ 3 * 101204632410133 + 1 = 64 * 2178065 ^ 2 ∧
      3 * (5 / 7 : ℚ) + 1 = 2 * (11 / 7 : ℚ) ∧ 3 * (11 / 7 : ℚ) + 1 = 8 * (5 / 7 : ℚ)) := by
  have h1 := universal_zero_census_one_step_square_target_parity_and_mod8_seven_annihilation
  have h2 := universal_zero_census_three_step_square_classification_five_periodic_qr_families_and_one_to_eight_closure
  have h4 := wave40_mandatory_multi_system_and_five_pell_falsification
  refine ⟨h1.2.2.2, h2.2.2.1, h2.2.2.2.2.2.2.2, fun c => ?_,
    ⟨h4.2.2.1.1, h4.2.2.1.2.2, h4.2.2.2.1.1, h4.2.2.2.1.2.2,
     h4.2.2.2.2.1.1, h4.2.2.2.2.1.2.2, h4.2.2.2.2.2.2.2.1.1, h4.2.2.2.2.2.2.2.1.2⟩⟩
  have h3 := universal_zero_census_m_circuit_valley_mod3_congruence_budget_quadratic_offset_and_mixed_exclusion c
  exact ⟨⟨h3.2.1.1, h3.2.1.2.2⟩, h3.2.2.1, h3.2.2.2.2.1, h3.2.2.2.2.2⟩

end UniversalZeroCensusThreeStepSquarePeriodicQRAndValleyModThree
end
