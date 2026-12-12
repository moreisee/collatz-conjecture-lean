module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Zify

@[expose] public section

namespace UniversalZeroCensusModThreePowRAllKthPowerAndPrimeObstructions

/-!
# Phase 25 Pillar 2 — Wave 42 (`100%` ZERO-CENSUS Pure `ℕ / ℤ / ℚ` Algebraic Number Theory):
# General `mod 3^r` Valley-Carry Rigidity (`∀ r ≥ 1`), Universal `2^s` / `3^s` / Arbitrary Odd-Prime `p ∣ k`
# Cyclotomic & Non-Wieferich `m`-Circuit Carry-Locks, Arbitrary-Offset `x_j = y_j^k + c_0` Annihilation,
# & Prime-Factorization / Smooth / Single-Base / Legendre / Mersenne Obstructions!

## 100% Pure-Theory Standalone Architecture (`0` Census, `0` `Collatz/` Deps, `0` `ℝ`, `0` Baker/PNT/Sieves)
- **§1. General `mod 3^r` Valley-Carry Rigidity & Exponential Tower Barriers (`∀ r ≥ 1`)**:
  - Exact primitive-root `2` order `mod 3^r`: `3^r ∣ 2^k - 1 ↔ 2 * 3^(r-1) ∣ k` & `3^r ∣ 2^(3^(r-1)) + 1`;
  - Constructive unique Hensel discrete log `∃! δ ∈ [1, 2 * 3^(r-1)], 3^r ∣ 2^δ * u + 1` (`∀ r ≥ 1, ¬ 3 ∣ u`);
  - Pure-`ℕ` universal strict-descent laws: `3 * a + 1 ≤ 5 * d → x_{j+1} < x_j` (every valley `x_j ≥ 5`!)
    and zero-loss `3 * a ≤ 5 * d → 3^a < 2^(a+d)`;
  - Universal Level-Safe `mod 3^r` single-residue barrier, unconditional exponential all-`(-1 mod 3^r)`
    (`∃ j, 10 * 3^(r-1) ≤ 3 * a_j`) & all-`(±1 mod 3^r)` (`∃ j, 5 * 3^(r-1) ≤ 3 * a_j`) towers,
    zero-case-split `15/18` `mod 27` (`R % 9 ≠ 4`) corollary, AND `[MG2A]` arbitrary-mixture `5`-tier
    nested `mod 9` filtration (`{1,2,5,7,8}`/`{1,5,7,8}`/`{5,7,8}`/`{7,8}`/`{8}` `⇒ a_j ≥ 4/6/7/9/11`)
    + constant `a_j = 3` (`x_j % 16 = 7 ⇒ ∃ j, x_j % 27 = 13 ∧ x_j % 432 = 391`)!
- **§2. Universal `2^s`-th, `3^s`-th, & Even/Odd `k`-th Power Dichotomy (`∀ k ≥ 1`)**:
  - **Even `k` (`2 ∣ k` — squares, 4th, 6th, 8th, `2^s`-th powers)**: local `a_j = 1 ∧ d_j = 1 ∧ x_{j+1} < x_j`,
    `100%` global annihilation (`¬ ∀ j, ∃ y, x_j = y^k`), and universal `2`-adic LTE `2^(s+2) ∣ y^(2^s) - 1`;
  - **Odd `k` (`k % 2 = 1` — cubes, 5th, 7th, 9th, `p`-th powers)**: exact `2`-adic valuation preservation
    `v_2(y^k + 1) = v_2(y + 1)`, exponential floor `(2^(a_j) - 1)^k ≤ x_j` (`3^(a_j) - 2^(a_j) < x_j` for `k ≥ 3`),
    and sharp zero-loss strict descent `3 * a_j ≤ 5 * d_j → x_{j+1} < x_j`;
  - **All `3^s ∣ k` (`s ≥ 1`)**: local `3^s ∣ d_j`, sharp exponential global exclusion `∃ j, 5 * 3^s < 3 * a_j`
    (`s = 1 ⇒ a_j ≥ 6`, `s = 2 ⇒ a_j ≥ 16`, `s = 3 ⇒ a_j ≥ 46`, ...), AND `[MG2A]` exact `2 * 3^s ∣ k`
    carry-lock `c.d j % (2 * 3^s) = 3^s`!
- **§3. Universal Arbitrary Odd-Prime `p ∣ k` Cyclotomic & Non-Wieferich `p^s`-adic Carry-Locks**:
  - **Cyclotomic Prime Carry-Lock (`∀ odd prime p, ∀ odd k` with `p ∣ k`)**: `Φ_p(-y^(k/p))` is odd, `> p`,
    not divisible by `p^2`, divides `2^(d_j) x_{j+1} + 1`, and ALWAYS has a prime divisor `q ≡ 1 (mod 2p)`;
    whenever `x_{j+1}` is also a `p`-th power, `q ∣ 2^(d_j * ((q-1)/p)) - 1`, so if `2` is a `p`-th power
    non-residue mod `q`, then **`p ∣ d_j ∧ p ≤ d_j`**!
  - **Non-Wieferich `p^s`-adic Carry-Lock (`∀ odd prime p, ∀ s ≥ 1, ∀ odd k` with `p^s ∣ k`)**:
    first-principles general odd-prime `p`-adic LTE gives **`p^s ∣ d_j ∧ p^s ≤ d_j`** AT EVERY `a_j ≥ 1`
    (even `a_j = 1`!) whenever `¬ p^2 ∣ 2^(p-1) - 1` and `p ∣ y_j + 1`, plus global `∃ j, 5 * p^s < 3 * a_j`
    and explicit non-Wieferich verification for all `10` odd primes `p ∈ {3, 5, 7, 11, 13, 17, 19, 23, 29, 31}`!
- **§4. Arbitrary-Offset `x_j = y_j^k + c_0` (`c_0 : ℤ` even) Annihilation & `y_j^k - 2` Exponential Tower**:
  - `100%` kill for `4 ∣ c_0` (`∀ even k ≥ 2`); universal constant `a_j = v` rigidity for `2 ≤ v = v_2(c_0 + 2) ≤ s + 1`;
  - Exponential `2^s · 3^t ∣ k` offset annihilation (`7/9` killed for `y^6 + c_0`, `25/27 = 92.6%` killed for `y^36 + c_0`!);
  - Universal `y_j^k - 2` tower (`s + 2 ≤ a_j`, `2 * 3^(r-1) - 1 ≤ d_j`, `∃ j, 10 * 3^(r-1) - 5 ≤ 3 * a_j`,
    instantiating `y^6 - 2 ⇒ 3 ≤ a_j, 5 ≤ d_j, ∃ j, 9 ≤ a_j` & `y^18 - 2 ⇒ 3 ≤ a_j, 17 ≤ d_j, ∃ j, 28 ≤ a_j`)!
- **§5. Universal Prime-Factorization, Smooth, Single-Base `{q^e}`, `mod 8` Legendre, & Mersenne Obstructions**:
  - All-`1 mod 4` smooth annihilation, all-`±1 mod 3^r` smooth exponential barrier, pure single-base `{q^e}`
    total annihilation (`100%` of `q ≡ 1 mod 4` & exponential `v`-range for `q ≡ ±1 mod 3^r`), `mod 8` prime-carry
    Legendre laws (`q ≡ 7, 5, 3 mod 8`), and exact Mersenne-valley rigidity (`x_j = 2^n - 1` forces `n` odd,
    `a_j = n`, `d_j = 1`, `a_{j+1} = 1`, zero consecutive Mersenne valleys!).
- **§6. Mandatory 12-Witness Multi-System & Sharp Attainment Falsification + Unified Wave 42 Master Capstone**.
-/

-- ============================================================================
-- §0. STANDALONE `m`-CIRCUIT STRUCTURE, UNIVERSAL PURE-`ℕ` DESCENT LAWS,
--     GENERAL ODD-PRIME `p`-ADIC LTE, & PRIMITIVE-ROOT `2` `mod 3^r` ENGINE
-- ============================================================================

/-- Standalone `m`-circuit of `3x + 1` (zero `Collatz/` dependencies). -/
structure MCircuitW42 (m : ℕ) where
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
def nextIdxW42 {m : ℕ} (hm : 1 ≤ m) (j : Fin m) : Fin m :=
  ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩

/-- Exact odd quotient `u_j = (x_j + 1) / 2^{a_j}` at valley `j`. -/
def valleyOddQuotW42 {m : ℕ} (c : MCircuitW42 m) (j : Fin m) : ℕ :=
  (c.x j + 1) / 2 ^ (c.a j)

/-- Exact alternating cyclotomic factor `Φ_k(-z) = (z^k + 1) / (z + 1)` in pure `ℕ`. -/
def altCyclotomicW42 (k z : ℕ) : ℕ :=
  (z ^ k + 1) / (z + 1)

/-- Exact valley-carry equation `2^{d_j} x_{j+1} + 1 = 3^{a_j} u_j` with `u_j` odd. -/
private lemma valley_carry_exact_w42 {m : ℕ} (c : MCircuitW42 m) (j : Fin m) :
    2 ^ (c.a j) * valleyOddQuotW42 c j = c.x j + 1 ∧
    valleyOddQuotW42 c j % 2 = 1 ∧
    2 ^ (c.d j) * c.x (nextIdxW42 c.hm j) + 1 = 3 ^ (c.a j) * valleyOddQuotW42 c j := by
  have hval := c.hx_val j
  have hmul : 2 ^ (c.a j) * valleyOddQuotW42 c j = c.x j + 1 := Nat.mul_div_cancel' hval.1
  have hu_odd : valleyOddQuotW42 c j % 2 = 1 := by
    by_contra h
    have h2u : 2 ∣ valleyOddQuotW42 c j := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨w, hw⟩ := h2u
    apply hval.2
    refine ⟨w, ?_⟩
    rw [pow_succ, mul_assoc, ← hw, hmul]
  have hstep := c.hstep j
  change c.x (nextIdxW42 c.hm j) * 2 ^ (c.a j + c.d j) =
      3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j)) at hstep
  have hle : 2 ^ (c.a j) ≤ 3 ^ (c.a j) := Nat.pow_le_pow_left (by decide) _
  have h2a_pos : 0 < 2 ^ (c.a j) := by positivity
  have hmain : 2 ^ (c.a j) * (2 ^ (c.d j) * c.x (nextIdxW42 c.hm j) + 1) =
      2 ^ (c.a j) * (3 ^ (c.a j) * valleyOddQuotW42 c j) := by
    calc
      2 ^ (c.a j) * (2 ^ (c.d j) * c.x (nextIdxW42 c.hm j) + 1)
          = c.x (nextIdxW42 c.hm j) * (2 ^ (c.a j) * 2 ^ (c.d j)) + 2 ^ (c.a j) := by ring
      _ = c.x (nextIdxW42 c.hm j) * 2 ^ (c.a j + c.d j) + 2 ^ (c.a j) := by rw [pow_add]
      _ = 3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j)) + 2 ^ (c.a j) := by rw [hstep]
      _ = 3 ^ (c.a j) * (c.x j + 1) := by rw [Nat.add_assoc, Nat.sub_add_cancel hle]; ring
      _ = 3 ^ (c.a j) * (2 ^ (c.a j) * valleyOddQuotW42 c j) := by rw [← hmul]
      _ = 2 ^ (c.a j) * (3 ^ (c.a j) * valleyOddQuotW42 c j) := by ring
  exact ⟨hmul, hu_odd, Nat.eq_of_mul_eq_mul_left h2a_pos hmain⟩

/-- Every valley `c.x j` of a `3x + 1` `m`-circuit is coprime to `3` and satisfies `5 ≤ c.x j`. -/
private lemma valley_not_dvd_three_w42 {m : ℕ} (c : MCircuitW42 m) (j : Fin m) :
    ¬ 3 ∣ c.x j ∧ 5 ≤ c.x j := by
  have hm := c.hm
  let prev : Fin m := ⟨(j.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩
  have hnext_prev : nextIdxW42 c.hm prev = j := by
    apply Fin.ext
    change ((j.1 + m - 1) % m + 1) % m = j.1
    have hjm : j.1 < m := j.2
    have h1 : ((j.1 + m - 1) % m + 1) % m = (j.1 + m - 1 + 1) % m := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1, show j.1 + m - 1 + 1 = j.1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hjm]
  have hcarry := (valley_carry_exact_w42 c prev).2.2
  rw [hnext_prev] at hcarry
  have h3dvd : 3 ∣ 2 ^ (c.d prev) * c.x j + 1 := by
    rw [hcarry]
    exact dvd_mul_of_dvd_left (dvd_pow_self 3 (by have := c.ha_pos prev; omega)) _
  have hnd3 : ¬ 3 ∣ c.x j := by
    intro h3x
    have h1 : 3 ∣ 2 ^ (c.d prev) * c.x j := dvd_mul_of_dvd_right h3x _
    have h2 : 3 ∣ (2 ^ (c.d prev) * c.x j + 1) - 2 ^ (c.d prev) * c.x j := Nat.dvd_sub h3dvd h1
    have hsub : 2 ^ (c.d prev) * c.x j + 1 - 2 ^ (c.d prev) * c.x j = 1 := by omega
    rw [hsub] at h2
    omega
  have hge3 := c.hx_ge3 j
  have hodd := c.hx_odd j
  refine ⟨hnd3, ?_⟩
  by_contra hlt
  have : c.x j = 3 := by omega
  exact hnd3 (by rw [this])

/-- Global pigeonhole on `Fin m`: no `m`-circuit can strictly descend at every valley. -/
private lemma circuit_exists_non_descent_w42 {m : ℕ} (c : MCircuitW42 m) :
    ∃ j : Fin m, c.x j ≤ c.x (nextIdxW42 c.hm j) := by
  have hm := c.hm
  by_contra hnone
  have hstrict : ∀ j : Fin m, c.x (nextIdxW42 c.hm j) < c.x j := by
    intro j
    by_contra hle
    exact hnone ⟨j, by omega⟩
  have hiter : ∀ k : ℕ, k ≤ m →
      c.x ⟨k % m, Nat.mod_lt _ (by omega)⟩ ≤ c.x ⟨0, by omega⟩ - k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ r ih =>
        intro hr
        have hprev := ih (by omega)
        have hlt := hstrict ⟨r % m, Nat.mod_lt _ (by omega)⟩
        have heq : nextIdxW42 c.hm ⟨r % m, Nat.mod_lt _ (by omega)⟩ =
            ⟨(r + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext
          change (r % m + 1) % m = (r + 1) % m
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [heq] at hlt
        omega
  have hm_le := hiter m (le_refl m)
  have h0 : (⟨m % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨0, by omega⟩ := by
    apply Fin.ext; simp
  rw [h0] at hm_le
  have hm := c.hm
  have hge3 := c.hx_ge3 ⟨0, by omega⟩
  omega

/-- Pure-`ℕ` zero-loss inequality: `1 ≤ a → 3 * a ≤ 5 * d → 3 ^ a < 2 ^ (a + d)`. -/
private lemma three_pow_lt_two_pow_of_lin_w42 {a d : ℕ} (ha : 1 ≤ a) (hlin : 3 * a ≤ 5 * d) :
    3 ^ a < 2 ^ (a + d) := by
  set q := a / 5
  set r := a % 5
  have har : a = 5 * q + r := by omega
  have h243 : 243 ^ q ≤ 256 ^ q := Nat.pow_le_pow_left (by decide) q
  have h3p : 3 ^ (5 * q) = 243 ^ q := by rw [pow_mul]; norm_num
  have h2p : 2 ^ (8 * q) = 256 ^ q := by rw [pow_mul]; norm_num
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases hcases with hr0 | hr1 | hr2 | hr3 | hr4
  · have hq1 : 1 ≤ q := by omega
    have hd : 3 * q ≤ d := by omega
    have hlt_pow : 243 ^ q < 256 ^ q := Nat.pow_lt_pow_left (by decide) (by omega)
    calc
      3 ^ a = 3 ^ (5 * q) := by rw [har, hr0, add_zero]
      _ = 243 ^ q := h3p
      _ < 256 ^ q := hlt_pow
      _ = 2 ^ (8 * q) := h2p.symm
      _ ≤ 2 ^ (a + d) := Nat.pow_le_pow_right (by decide) (by omega)
  · have hd : 3 * q + 1 ≤ d := by omega
    calc
      3 ^ a = 3 ^ (5 * q) * 3 := by rw [har, hr1, pow_add]; norm_num
      _ = 243 ^ q * 3 := by rw [h3p]
      _ < 256 ^ q * 4 := by nlinarith [Nat.one_le_pow q 256 (by decide)]
      _ = 2 ^ (8 * q + 2) := by rw [pow_add, h2p]; norm_num
      _ ≤ 2 ^ (a + d) := Nat.pow_le_pow_right (by decide) (by omega)
  · have hd : 3 * q + 2 ≤ d := by omega
    calc
      3 ^ a = 3 ^ (5 * q) * 9 := by rw [har, hr2, pow_add]; norm_num
      _ = 243 ^ q * 9 := by rw [h3p]
      _ < 256 ^ q * 16 := by nlinarith [Nat.one_le_pow q 256 (by decide)]
      _ = 2 ^ (8 * q + 4) := by rw [pow_add, h2p]; norm_num
      _ ≤ 2 ^ (a + d) := Nat.pow_le_pow_right (by decide) (by omega)
  · have hd : 3 * q + 2 ≤ d := by omega
    calc
      3 ^ a = 3 ^ (5 * q) * 27 := by rw [har, hr3, pow_add]; norm_num
      _ = 243 ^ q * 27 := by rw [h3p]
      _ < 256 ^ q * 32 := by nlinarith [Nat.one_le_pow q 256 (by decide)]
      _ = 2 ^ (8 * q + 5) := by rw [pow_add, h2p]; norm_num
      _ ≤ 2 ^ (a + d) := Nat.pow_le_pow_right (by decide) (by omega)
  · have hd : 3 * q + 3 ≤ d := by omega
    calc
      3 ^ a = 3 ^ (5 * q) * 81 := by rw [har, hr4, pow_add]; norm_num
      _ = 243 ^ q * 81 := by rw [h3p]
      _ < 256 ^ q * 128 := by nlinarith [Nat.one_le_pow q 256 (by decide)]
      _ = 2 ^ (8 * q + 7) := by rw [pow_add, h2p]; norm_num
      _ ≤ 2 ^ (a + d) := Nat.pow_le_pow_right (by decide) (by omega)

/-- Pure-`ℕ` universal strict-descent law for EVERY valley (`x_j ≥ 5`):
`3 * c.a j + 1 ≤ 5 * c.d j → c.x (next j) < c.x j`! -/
private lemma universal_strict_descent_lin_w42 {m : ℕ} (c : MCircuitW42 m) (j : Fin m)
    (hlin : 3 * c.a j + 1 ≤ 5 * c.d j) : c.x (nextIdxW42 c.hm j) < c.x j := by
  have hstep := c.hstep j
  change c.x (nextIdxW42 c.hm j) * 2 ^ (c.a j + c.d j) =
      3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j)) at hstep
  have hx5 : 5 ≤ c.x j := (valley_not_dvd_three_w42 c j).2
  have ha1 : 1 ≤ c.a j := c.ha_pos j
  set a := c.a j
  set d := c.d j
  set q := a / 5
  set r := a % 5
  have har : a = 5 * q + r := by omega
  have h243 : 243 ^ q ≤ 256 ^ q := Nat.pow_le_pow_left (by decide) q
  have h3p : 3 ^ (5 * q) = 243 ^ q := by rw [pow_mul]; norm_num
  have h2p : 2 ^ (8 * q) = 256 ^ q := by rw [pow_mul]; norm_num
  have hlt_step : 3 ^ a * c.x j + (3 ^ a - 2 ^ a) < c.x j * 2 ^ (a + d) := by
    have h65 : ∀ h6 : 6 * 3 ^ a ≤ 5 * 2 ^ (a + d), 3 ^ a * c.x j + (3 ^ a - 2 ^ a) < c.x j * 2 ^ (a + d) := by
      intro h6
      have h2pos : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by decide)
      have h32 : 2 ^ a ≤ 3 ^ a := Nat.pow_le_pow_left (by decide) a
      have hmul5 : 5 * (3 ^ a * c.x j + (3 ^ a - 2 ^ a)) < 5 * (c.x j * 2 ^ (a + d)) := by
        have h1 : 5 * (3 ^ a - 2 ^ a) < 5 * 3 ^ a := by omega
        have h2 : 5 * 3 ^ a ≤ 3 ^ a * c.x j := by nlinarith
        have h3 : 6 * 3 ^ a * c.x j ≤ 5 * 2 ^ (a + d) * c.x j := Nat.mul_le_mul_right (c.x j) h6
        nlinarith
      exact lt_of_mul_lt_mul_left hmul5 (Nat.zero_le 5)
    have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
    rcases hcases with hr0 | hr1 | hr2 | hr3 | hr4
    · apply h65
      have hd : 3 * q + 1 ≤ d := by omega
      calc
        6 * 3 ^ a = 6 * 243 ^ q := by rw [har, hr0, add_zero, h3p]
        _ ≤ 5 * (256 ^ q * 2) := by omega
        _ = 5 * 2 ^ (8 * q + 1) := by rw [pow_add, h2p]; norm_num
        _ ≤ 5 * 2 ^ (a + d) := Nat.mul_le_mul_left 5 (Nat.pow_le_pow_right (by decide) (by omega))
    · apply h65
      have hd : 3 * q + 1 ≤ d := by omega
      calc
        6 * 3 ^ a = 18 * 243 ^ q := by rw [har, hr1, pow_add, h3p]; norm_num; ring
        _ ≤ 5 * (256 ^ q * 4) := by omega
        _ = 5 * 2 ^ (8 * q + 2) := by rw [pow_add, h2p]; norm_num
        _ ≤ 5 * 2 ^ (a + d) := Nat.mul_le_mul_left 5 (Nat.pow_le_pow_right (by decide) (by omega))
    · apply h65
      have hd : 3 * q + 2 ≤ d := by omega
      calc
        6 * 3 ^ a = 54 * 243 ^ q := by rw [har, hr2, pow_add, h3p]; norm_num; ring
        _ ≤ 5 * (256 ^ q * 16) := by omega
        _ = 5 * 2 ^ (8 * q + 4) := by rw [pow_add, h2p]; norm_num
        _ ≤ 5 * 2 ^ (a + d) := Nat.mul_le_mul_left 5 (Nat.pow_le_pow_right (by decide) (by omega))
    · have hd : 3 * q + 2 ≤ d := by omega
      by_cases hq0 : q = 0
      · have ha3 : a = 3 := by omega
        have hd2 : 2 ≤ d := by omega
        have h32 : 32 ≤ 2 ^ (a + d) :=
          le_trans (by decide : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
        rw [ha3] at h32 ⊢
        have hmul : 32 * c.x j ≤ c.x j * 2 ^ (3 + d) := by
          rw [mul_comm]; exact Nat.mul_le_mul_left _ h32
        have : 27 * c.x j + (27 - 8) < 32 * c.x j := by omega
        omega
      · apply h65
        have hq1 : 1 ≤ q := by omega
        have h243' : 243 ^ (q - 1) ≤ 256 ^ (q - 1) := Nat.pow_le_pow_left (by decide) (q - 1)
        have h243_split : 243 ^ q = 243 ^ (q - 1) * 243 := by
          conv_lhs => rw [show q = (q - 1) + 1 by omega]
          rw [pow_succ]
        have h256_split : 256 ^ q = 256 ^ (q - 1) * 256 := by
          conv_lhs => rw [show q = (q - 1) + 1 by omega]
          rw [pow_succ]
        calc
          6 * 3 ^ a = 162 * 243 ^ q := by rw [har, hr3, pow_add, h3p]; norm_num; ring
          _ = 162 * (243 ^ (q - 1) * 243) := by rw [h243_split]
          _ ≤ 160 * (256 ^ (q - 1) * 256) := by omega
          _ = 5 * (256 ^ q * 32) := by rw [← h256_split]; ring
          _ = 5 * 2 ^ (8 * q + 5) := by rw [pow_add, h2p]; norm_num
          _ ≤ 5 * 2 ^ (a + d) := Nat.mul_le_mul_left 5 (Nat.pow_le_pow_right (by decide) (by omega))
    · apply h65
      have hd : 3 * q + 3 ≤ d := by omega
      calc
        6 * 3 ^ a = 486 * 243 ^ q := by rw [har, hr4, pow_add, h3p]; norm_num; ring
        _ ≤ 5 * (256 ^ q * 128) := by omega
        _ = 5 * 2 ^ (8 * q + 7) := by rw [pow_add, h2p]; norm_num
        _ ≤ 5 * 2 ^ (a + d) := Nat.mul_le_mul_left 5 (Nat.pow_le_pow_right (by decide) (by omega))
  rw [← hstep] at hlt_step
  exact lt_of_mul_lt_mul_right hlt_step (Nat.zero_le _)

/-- Sharp zero-loss strict-descent law when `3 ^ (c.a j) - 2 ^ (c.a j) < c.x j`. -/
private lemma sharp_strict_descent_w42 {m : ℕ} (c : MCircuitW42 m) (j : Fin m)
    (hx_big : 3 ^ (c.a j) - 2 ^ (c.a j) < c.x j)
    (hpow : 3 ^ (c.a j) < 2 ^ (c.a j + c.d j)) : c.x (nextIdxW42 c.hm j) < c.x j := by
  have hstep := c.hstep j
  change c.x (nextIdxW42 c.hm j) * 2 ^ (c.a j + c.d j) =
      3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j)) at hstep
  have h1 : 3 ^ (c.a j) + 1 ≤ 2 ^ (c.a j + c.d j) := hpow
  have hlt : 3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j)) < c.x j * 2 ^ (c.a j + c.d j) := by
    nlinarith
  rw [← hstep] at hlt
  exact lt_of_mul_lt_mul_right hlt (Nat.zero_le _)

/-- First-principles geometric sum in `ℤ`: `A ^ r - 1 = (A - 1) * ∑ i ∈ range r, A ^ i`. -/
private lemma geom_sum_sub_one_int_w42 (A : ℤ) :
    ∀ r : ℕ, A ^ r - 1 = (A - 1) * (∑ i ∈ Finset.range r, A ^ i) := by
  intro r
  induction r with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ← ih, pow_succ]
      ring

/-- First-principles alternating geometric sum in `ℤ`:
`(z + 1) * ∑ i ∈ range k, (-z)^i = 1 - (-z)^k`, so for odd `k`, `(z + 1) * ∑ = z^k + 1`! -/
private lemma alt_geom_sum_int_w42 (z : ℤ) :
    ∀ k : ℕ, (z + 1) * (∑ i ∈ Finset.range k, (-z) ^ i) = 1 - (-z) ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring

/-- Exact alternating factorization in `ℕ`: for odd `k` and any `z : ℕ`,
`(z + 1) * altCyclotomicW42 k z = z ^ k + 1`, its `ℤ`-cast equals `∑ i ∈ range k, (-z)^i`,
and when `z` is odd, `altCyclotomicW42 k z` is odd! -/
private lemma alt_cyclotomic_exact_w42 {k z : ℕ} (hk_odd : k % 2 = 1) :
    (z + 1) * altCyclotomicW42 k z = z ^ k + 1 ∧
    ((altCyclotomicW42 k z : ℕ) : ℤ) = ∑ i ∈ Finset.range k, (-(z : ℤ)) ^ i ∧
    (z % 2 = 1 → altCyclotomicW42 k z % 2 = 1) := by
  have hodd : Odd k := Nat.odd_iff.mpr hk_odd
  have hZ : ((z + 1 : ℕ) : ℤ) * (∑ i ∈ Finset.range k, (-(z : ℤ)) ^ i) = ((z ^ k + 1 : ℕ) : ℤ) := by
    have h := alt_geom_sum_int_w42 (z : ℤ) k
    rw [hodd.neg_pow] at h
    push_cast; linarith
  have hdvd_Z : ((z + 1 : ℕ) : ℤ) ∣ ((z ^ k + 1 : ℕ) : ℤ) :=
    ⟨∑ i ∈ Finset.range k, (-(z : ℤ)) ^ i, hZ.symm⟩
  have hdvd : z + 1 ∣ z ^ k + 1 := Int.ofNat_dvd.mp hdvd_Z
  have hmul : (z + 1) * altCyclotomicW42 k z = z ^ k + 1 := Nat.mul_div_cancel' hdvd
  have hcast : ((altCyclotomicW42 k z : ℕ) : ℤ) = ∑ i ∈ Finset.range k, (-(z : ℤ)) ^ i := by
    have hmul_Z : ((z + 1 : ℕ) : ℤ) * ((altCyclotomicW42 k z : ℕ) : ℤ) =
        ((z + 1 : ℕ) : ℤ) * (∑ i ∈ Finset.range k, (-(z : ℤ)) ^ i) := by
      rw [hZ]; exact_mod_cast hmul
    exact mul_left_cancel₀ (by positivity : ((z + 1 : ℕ) : ℤ) ≠ 0) hmul_Z
  refine ⟨hmul, hcast, fun hz_odd => ?_⟩
  have hmod2 : (∑ i ∈ Finset.range k, (-(z : ℤ)) ^ i) ≡ (k : ℤ) [ZMOD 2] := by
    have hterm : ∀ i ∈ Finset.range k, (2 : ℤ) ∣ (-(z : ℤ)) ^ i - 1 := by
      intro i _
      rw [geom_sum_sub_one_int_w42]
      have h2 : (2 : ℤ) ∣ (-(z : ℤ)) - 1 := ⟨-((z / 2 + 1 : ℕ) : ℤ), by omega⟩
      exact dvd_mul_of_dvd_left h2 _
    rw [Int.modEq_iff_dvd]
    have hsum : (2 : ℤ) ∣ ∑ i ∈ Finset.range k, ((-(z : ℤ)) ^ i - 1) := Finset.dvd_sum hterm
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum
    have hneg : (k : ℤ) - ∑ i ∈ Finset.range k, (-(z : ℤ)) ^ i =
        -(∑ i ∈ Finset.range k, (-(z : ℤ)) ^ i - (k : ℤ)) := by ring
    rw [hneg]; exact dvd_neg.mpr hsum
  rw [← hcast, Int.modEq_iff_dvd] at hmod2
  obtain ⟨m, hm⟩ := hmod2
  omega

/-- Pure Euclidean exponent-GCD lemma in any commutative monoid (e.g. `ZMod q`):
`a ^ m = 1 → a ^ n = 1 → a ^ Nat.gcd m n = 1` (zero inverses needed!). -/
private lemma pow_gcd_eq_one_w42 {M : Type*} [CommMonoid M] (a : M) :
    ∀ m n : ℕ, a ^ m = 1 → a ^ n = 1 → a ^ Nat.gcd m n = 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro n hm hn
    by_cases hm0 : m = 0
    · subst hm0; simpa using hn
    · have hlt : n % m < m := Nat.mod_lt n (by omega)
      have hrem : a ^ (n % m) = 1 := by
        have hdiv : n % m + m * (n / m) = n := Nat.mod_add_div n m
        calc
          a ^ (n % m) = a ^ (n % m) * (a ^ m) ^ (n / m) := by rw [hm, one_pow, mul_one]
          _ = a ^ (n % m + m * (n / m)) := by rw [← pow_mul, ← pow_add]
          _ = a ^ n := by rw [hdiv]
          _ = 1 := hn
      rw [Nat.gcd_rec]
      exact ih (n % m) hlt m hrem hm

/-- First-principles general odd-prime `p`-adic LTE (Part 1 — Upper Lifting in `ℤ`):
for ANY odd prime `p`, `p ∣ z - 1 → p ^ (s + 1) ∣ z ^ (p ^ s) - 1`, and
`p ∣ z + 1 → p ^ (s + 1) ∣ z ^ (p ^ s) + 1`! -/
private lemma odd_prime_lte_lift_w42 {p : ℕ} (_hp : Nat.Prime p) (hp_odd : p % 2 = 1) :
    (∀ (s : ℕ) (z : ℤ), ((p : ℕ) : ℤ) ∣ z - 1 → ((p ^ (s + 1) : ℕ) : ℤ) ∣ z ^ (p ^ s) - 1) ∧
    (∀ (s : ℕ) (z : ℤ), ((p : ℕ) : ℤ) ∣ z + 1 → ((p ^ (s + 1) : ℕ) : ℤ) ∣ z ^ (p ^ s) + 1) := by
  have hstep : ∀ (k : ℕ) (w : ℤ), ((p ^ (k + 1) : ℕ) : ℤ) ∣ w - 1 →
      ((p ^ (k + 2) : ℕ) : ℤ) ∣ w ^ p - 1 := by
    intro k w hw
    obtain ⟨m, hm⟩ := hw
    have hsum_dvd : ((p : ℕ) : ℤ) ∣ ∑ i ∈ Finset.range p, w ^ i := by
      have hterm : ∀ i ∈ Finset.range p, ((p : ℕ) : ℤ) ∣ w ^ i - 1 := by
        intro i _
        rw [geom_sum_sub_one_int_w42]
        have hp_dvd_w : ((p : ℕ) : ℤ) ∣ w - 1 :=
          dvd_trans (Int.ofNat_dvd.mpr (dvd_pow_self p (by omega))) ⟨m, hm⟩
        exact dvd_mul_of_dvd_left hp_dvd_w _
      have hdiff : ((p : ℕ) : ℤ) ∣ ∑ i ∈ Finset.range p, (w ^ i - 1) := Finset.dvd_sum hterm
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range] at hdiff
      have hp_self : ((p : ℕ) : ℤ) ∣ (p : ℕ) • (1 : ℤ) := by simp
      simpa using dvd_add hdiff hp_self
    obtain ⟨u, hu⟩ := hsum_dvd
    rw [geom_sum_sub_one_int_w42, hm, hu]
    refine ⟨m * u, ?_⟩
    push_cast
    rw [pow_succ]
    ring
  have hlift : ∀ (s : ℕ) (z : ℤ), ((p : ℕ) : ℤ) ∣ z - 1 →
      ((p ^ (s + 1) : ℕ) : ℤ) ∣ z ^ (p ^ s) - 1 := by
    intro s
    induction s with
    | zero => intro z hz; simpa using hz
    | succ k ih =>
        intro z hz
        have hpow : z ^ (p ^ (k + 1)) = (z ^ (p ^ k)) ^ p := by rw [pow_succ, pow_mul]
        rw [hpow]
        exact hstep k (z ^ (p ^ k)) (ih z hz)
  refine ⟨hlift, ?_⟩
  intro s z hz
  have hneg : ((p : ℕ) : ℤ) ∣ (-z) - 1 := by
    obtain ⟨m, hm⟩ := hz
    exact ⟨-m, by linarith⟩
  have hd := hlift s (-z) hneg
  have hodd : Odd (p ^ s) := Odd.pow (Nat.odd_iff.mpr hp_odd)
  rw [hodd.neg_pow] at hd
  have heq : z ^ (p ^ s) + 1 = -(-(z ^ (p ^ s)) - 1) := by ring
  rw [heq]
  exact dvd_neg.mpr hd

/-- For any odd prime `p` and any `w : ℤ` with `p ∣ w - 1`, `∑_{i < p} w^i ≡ p (mod p^2)`! -/
private lemma geom_sum_mod_p_sq_w42 {p : ℕ} (hp : Nat.Prime p) (hp_odd : p % 2 = 1)
    {w : ℤ} (hw : ((p : ℕ) : ℤ) ∣ w - 1) :
    (∑ i ∈ Finset.range p, w ^ i) ≡ (p : ℤ) [ZMOD ((p ^ 2 : ℕ) : ℤ)] := by
  obtain ⟨m, hm⟩ := hw
  have hw_eq : w = 1 + (p : ℤ) * m := by linarith
  have hpow_mod : ∀ i : ℕ, w ^ i ≡ 1 + (i : ℤ) * (p : ℤ) * m [ZMOD ((p ^ 2 : ℕ) : ℤ)] := by
    intro i
    induction i with
    | zero => simp [Int.ModEq]
    | succ r ihr =>
        have hmul := ihr.mul_right w
        rw [← pow_succ] at hmul
        refine hmul.trans ?_
        rw [Int.modEq_iff_dvd, hw_eq]
        have hdiff : (1 + ((r + 1 : ℕ) : ℤ) * (p : ℤ) * m) -
            (1 + (r : ℤ) * (p : ℤ) * m) * (1 + (p : ℤ) * m) =
            -(r : ℤ) * ((p ^ 2 : ℕ) : ℤ) * m ^ 2 := by push_cast; ring
        rw [hdiff]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_refl _) _) _
  have hsum_mod : (∑ i ∈ Finset.range p, w ^ i) ≡
      (∑ i ∈ Finset.range p, (1 + (i : ℤ) * (p : ℤ) * m)) [ZMOD ((p ^ 2 : ℕ) : ℤ)] := by
    rw [Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
    exact Finset.dvd_sum (fun i _ => Int.modEq_iff_dvd.mp (hpow_mod i))
  have hsum_eval : ∑ i ∈ Finset.range p, (1 + (i : ℤ) * (p : ℤ) * m) =
      (p : ℤ) + ((∑ i ∈ Finset.range p, i : ℕ) : ℤ) * (p : ℤ) * m := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range]
    simp only [nsmul_eq_mul, mul_one]
    congr 1
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    push_cast; rfl
  have htri_dvd : p ∣ ∑ i ∈ Finset.range p, i := by
    have h2tri : 2 * (∑ i ∈ Finset.range p, i) = p * (p - 1) := by
      have h := Finset.sum_range_id_mul_two p; omega
    rcases hp.dvd_mul.mp ⟨p - 1, h2tri⟩ with hp2 | hpt
    · exfalso; have := Nat.le_of_dvd (by decide) hp2; have := hp.two_le; omega
    · exact hpt
  refine hsum_mod.trans ?_
  rw [hsum_eval, Int.modEq_iff_dvd]
  have hsub : (p : ℤ) - ((p : ℤ) + ((∑ i ∈ Finset.range p, i : ℕ) : ℤ) * (p : ℤ) * m) =
      -(((∑ i ∈ Finset.range p, i : ℕ) : ℤ) * (p : ℤ) * m) := by ring
  rw [hsub]
  have hnat : p ^ 2 ∣ (∑ i ∈ Finset.range p, i) * p := by
    rw [sq]; exact mul_dvd_mul htri_dvd (dvd_refl p)
  have hz : ((p ^ 2 : ℕ) : ℤ) ∣ ((∑ i ∈ Finset.range p, i : ℕ) : ℤ) * (p : ℤ) := by exact_mod_cast hnat
  exact dvd_neg.mpr (dvd_mul_of_dvd_left hz _)

/-- Exact `p`-adic lifting step in `ℕ`: for odd prime `p` and `1 ≤ A` with `p ∣ A - 1` and `¬ p^2 ∣ A - 1`,
`p ^ (t + 1) ∣ A ^ (p ^ t) - 1` AND `¬ p ^ (t + 2) ∣ A ^ (p ^ t) - 1` (`∀ t : ℕ`)! -/
private lemma odd_prime_lte_exact_pow_w42 {p : ℕ} (hp : Nat.Prime p) (hp_odd : p % 2 = 1)
    {A : ℕ} (hA1 : 1 ≤ A) (hA_dvd : p ∣ A - 1) (hA_ndvd : ¬ p ^ 2 ∣ A - 1) :
    ∀ t : ℕ, ∃ m : ℕ, ¬ p ∣ m ∧ A ^ (p ^ t) = 1 + p ^ (t + 1) * m := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  intro t
  induction t with
  | zero =>
      obtain ⟨m, hm⟩ := hA_dvd
      refine ⟨m, ?_, ?_⟩
      · intro hpm
        obtain ⟨u, hu⟩ := hpm
        exact hA_ndvd ⟨u, by rw [hm, hu, sq]; ring⟩
      · rw [pow_zero, pow_one, pow_one]; omega
  | succ k ih =>
      obtain ⟨m, hndm, hmk⟩ := ih
      set B := A ^ (p ^ k)
      have hB1 : 1 ≤ B := Nat.one_le_pow _ _ hA1
      have hB_sub : B - 1 = p ^ (k + 1) * m := by omega
      have hApow : A ^ (p ^ (k + 1)) = B ^ p := by rw [pow_succ, pow_mul]
      have hB_dvd : ((p : ℕ) : ℤ) ∣ (B : ℤ) - 1 := by
        have hnat : p ∣ B - 1 := dvd_trans (dvd_pow_self p (by omega)) ⟨m, hB_sub⟩
        have := Int.ofNat_dvd.mpr hnat
        rwa [Nat.cast_sub hB1, Nat.cast_one] at this
      have hS_mod_p2 := geom_sum_mod_p_sq_w42 hp hp_odd hB_dvd
      set S_nat : ℕ := ∑ i ∈ Finset.range p, B ^ i
      have hS_cast : ((S_nat : ℕ) : ℤ) = ∑ i ∈ Finset.range p, (B : ℤ) ^ i := by dsimp only [S_nat]; push_cast; rfl
      have hS_dvd_p : p ∣ S_nat := by
        have h1 : ((p ^ 2 : ℕ) : ℤ) ∣ (p : ℤ) - (S_nat : ℤ) := by
          rw [hS_cast]; exact Int.modEq_iff_dvd.mp hS_mod_p2
        have h2 : ((p : ℕ) : ℤ) ∣ (p : ℤ) - (S_nat : ℤ) :=
          dvd_trans (Int.ofNat_dvd.mpr ⟨p, sq p⟩) h1
        have h3 : ((p : ℕ) : ℤ) ∣ (S_nat : ℤ) := by
          have : (S_nat : ℤ) = (p : ℤ) - ((p : ℤ) - (S_nat : ℤ)) := by ring
          rw [this]; exact dvd_sub (dvd_refl _) h2
        exact Int.ofNat_dvd.mp h3
      obtain ⟨q, hq⟩ := hS_dvd_p
      have hndq : ¬ p ∣ q := by
        intro hpq
        obtain ⟨u, hu⟩ := hpq
        have hp2_S : ((p ^ 2 : ℕ) : ℤ) ∣ (S_nat : ℤ) := by
          have : p ^ 2 ∣ S_nat := ⟨u, by rw [hq, hu, sq]; ring⟩
          exact_mod_cast this
        have h1 : ((p ^ 2 : ℕ) : ℤ) ∣ (p : ℤ) - (S_nat : ℤ) := by
          rw [hS_cast]; exact Int.modEq_iff_dvd.mp hS_mod_p2
        have h2 : ((p ^ 2 : ℕ) : ℤ) ∣ (p : ℤ) := by
          have : (p : ℤ) = ((p : ℤ) - (S_nat : ℤ)) + (S_nat : ℤ) := by ring
          rw [this]; exact dvd_add h1 hp2_S
        have hnat : p ^ 2 ∣ p := Int.ofNat_dvd.mp h2
        have := Nat.le_of_dvd (by omega) hnat
        nlinarith
      refine ⟨m * q, fun hpmq => ?_, ?_⟩
      · rcases hp.dvd_mul.mp hpmq with hpm | hpq
        · exact hndm hpm
        · exact hndq hpq
      · have hBp_Z : (B ^ p : ℤ) - 1 = ((B - 1 : ℕ) : ℤ) * (S_nat : ℤ) := by
          rw [geom_sum_sub_one_int_w42, Nat.cast_sub hB1, Nat.cast_one, hS_cast]
        have hBp_nat : B ^ p - 1 = (B - 1) * S_nat := by
          have hle : 1 ≤ B ^ p := Nat.one_le_pow _ _ hB1
          have hZ : ((B ^ p - 1 : ℕ) : ℤ) = (((B - 1) * S_nat : ℕ) : ℤ) := by
            rw [Nat.cast_sub hle, Nat.cast_one, Nat.cast_mul]; exact hBp_Z
          exact_mod_cast hZ
        have hle_Bp : 1 ≤ B ^ p := Nat.one_le_pow _ _ hB1
        rw [hApow]
        calc
          B ^ p = 1 + (B ^ p - 1) := by omega
          _ = 1 + (B - 1) * S_nat := by rw [hBp_nat]
          _ = 1 + p ^ (k + 1) * m * (p * q) := by rw [hB_sub, hq]
          _ = 1 + p ^ (k + 2) * (m * q) := by rw [pow_succ]; ring

/-- First-principles general odd-prime `p`-adic LTE (Part 2 — Exact Valuation Extraction):
for ANY odd prime `p`, ANY `A ≥ 1` with `p ∣ A - 1` and `¬ p^2 ∣ A - 1`, and ANY `d ≥ 1`:
`p ^ (s + 1) ∣ A ^ d - 1 ↔ p ^ s ∣ d`! -/
private lemma odd_prime_lte_iff_w42 {p : ℕ} (hp : Nat.Prime p) (hp_odd : p % 2 = 1)
    {A : ℕ} (hA1 : 1 ≤ A) (hA_dvd : p ∣ A - 1) (hA_ndvd : ¬ p ^ 2 ∣ A - 1)
    {s d : ℕ} (hd_pos : 1 ≤ d) :
    p ^ (s + 1) ∣ A ^ d - 1 ↔ p ^ s ∣ d := by
  constructor
  · intro hdvd
    have hextract : ∀ n : ℕ, 1 ≤ n → ∃ t k : ℕ, ¬ p ∣ k ∧ n = p ^ t * k := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind r ih =>
        intro hr
        by_cases hpr : p ∣ r
        · obtain ⟨u, hu⟩ := hpr
          have hu_pos : 1 ≤ u := by have := hp.two_le; nlinarith
          have hu_lt : u < r := by have := hp.two_le; nlinarith
          obtain ⟨t, k, hnd, htk⟩ := ih u hu_lt hu_pos
          exact ⟨t + 1, k, hnd, by rw [hu, htk, pow_succ]; ring⟩
        · exact ⟨0, r, hpr, by simp⟩
    obtain ⟨t, k, hndk, hdk⟩ := hextract d hd_pos
    by_cases hst : s ≤ t
    · exact dvd_trans (Nat.pow_dvd_pow p hst) ⟨k, hdk⟩
    · exfalso
      have hlt : t + 2 ≤ s + 1 := by omega
      have hdvd2 : p ^ (t + 2) ∣ A ^ d - 1 := dvd_trans (Nat.pow_dvd_pow p hlt) hdvd
      obtain ⟨m, hndm, hmt⟩ := odd_prime_lte_exact_pow_w42 hp hp_odd hA1 hA_dvd hA_ndvd t
      set B := A ^ (p ^ t)
      have hB1 : 1 ≤ B := Nat.one_le_pow _ _ hA1
      have hAd : A ^ d = B ^ k := by rw [hdk, pow_mul]
      rw [hAd] at hdvd2
      set S_nat : ℕ := ∑ i ∈ Finset.range k, B ^ i
      have hBk_sub : B ^ k - 1 = (B - 1) * S_nat := by
        have hle : 1 ≤ B ^ k := Nat.one_le_pow _ _ hB1
        have hZ : ((B ^ k - 1 : ℕ) : ℤ) = (((B - 1) * S_nat : ℕ) : ℤ) := by
          rw [Nat.cast_sub hle, Nat.cast_one, Nat.cast_mul, Nat.cast_sub hB1, Nat.cast_one]
          have hS : ((S_nat : ℕ) : ℤ) = ∑ i ∈ Finset.range k, (B : ℤ) ^ i := by dsimp only [S_nat]; push_cast; rfl
          rw [hS, ← geom_sum_sub_one_int_w42]; push_cast; rfl
        exact_mod_cast hZ
      have hB_sub : B - 1 = p ^ (t + 1) * m := by omega
      have hB_mod : B % p = 1 := by
        have hpd : p ∣ p ^ (t + 1) * m := dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) m
        rw [hmt, Nat.add_mod, Nat.mod_eq_zero_of_dvd hpd, add_zero, Nat.mod_mod,
          Nat.mod_eq_of_lt hp.one_lt]
      have hS_mod : S_nat % p = k % p := by
        dsimp [S_nat]
        rw [Finset.sum_nat_mod]
        have hcongr : ∑ i ∈ Finset.range k, B ^ i % p = ∑ _i ∈ Finset.range k, 1 :=
          Finset.sum_congr rfl (fun i _ => by
            rw [Nat.pow_mod, hB_mod, one_pow, Nat.mod_eq_of_lt hp.one_lt])
        rw [hcongr]; simp
      rw [hBk_sub, hB_sub] at hdvd2
      have hp_dvd_mS : p ∣ m * S_nat := by
        obtain ⟨w, hw⟩ := hdvd2
        refine ⟨w, ?_⟩
        have hmul : p ^ (t + 1) * (m * S_nat) = p ^ (t + 1) * (p * w) := by
          calc
            p ^ (t + 1) * (m * S_nat) = p ^ (t + 1) * m * S_nat := by ring
            _ = p ^ (t + 2) * w := hw
            _ = p ^ (t + 1) * (p * w) := by rw [pow_succ]; ring
        exact Nat.eq_of_mul_eq_mul_left (by have := hp.pos; positivity) hmul
      rcases hp.dvd_mul.mp hp_dvd_mS with hpm | hpS
      · exact hndm hpm
      · have h0 : S_nat % p = 0 := Nat.mod_eq_zero_of_dvd hpS
        rw [hS_mod] at h0
        exact hndk (Nat.dvd_of_mod_eq_zero h0)
  · intro hps
    obtain ⟨k, hk⟩ := hps
    have hZ : ((p ^ (s + 1) : ℕ) : ℤ) ∣ ((A : ℤ) ^ (p ^ s)) - 1 := by
      have hA_Z : ((p : ℕ) : ℤ) ∣ (A : ℤ) - 1 := by
        have := Int.ofNat_dvd.mpr hA_dvd
        rwa [Nat.cast_sub hA1, Nat.cast_one] at this
      exact (odd_prime_lte_lift_w42 hp hp_odd).1 s (A : ℤ) hA_Z
    have hAd_Z : ((p ^ (s + 1) : ℕ) : ℤ) ∣ (A : ℤ) ^ d - 1 := by
      rw [hk, pow_mul, geom_sum_sub_one_int_w42]
      exact dvd_mul_of_dvd_left hZ _
    have hle : 1 ≤ A ^ d := Nat.one_le_pow _ _ hA1
    have hcast : ((A ^ d - 1 : ℕ) : ℤ) = (A : ℤ) ^ d - 1 := by
      rw [Nat.cast_sub hle]; push_cast; rfl
    rw [← hcast] at hAd_Z
    exact Int.ofNat_dvd.mp hAd_Z

/-- Exact order of `2` modulo `3 ^ r` (`∀ r ≥ 1`):
`3 ^ r ∣ 2 ^ k - 1 ↔ 2 * 3 ^ (r - 1) ∣ k` AND `3 ^ r ∣ 2 ^ (3 ^ (r - 1)) + 1`! -/
private lemma two_pow_order_mod_three_pow_w42 {r : ℕ} (hr : 1 ≤ r) :
    (∀ k : ℕ, 3 ^ r ∣ 2 ^ k - 1 ↔ 2 * 3 ^ (r - 1) ∣ k) ∧
    3 ^ r ∣ 2 ^ (3 ^ (r - 1)) + 1 := by
  have h3p : Nat.Prime 3 := by decide
  have h3o : 3 % 2 = 1 := by decide
  have h4_iff : ∀ d : ℕ, 1 ≤ d → (3 ^ r ∣ 4 ^ d - 1 ↔ 3 ^ (r - 1) ∣ d) := by
    intro d hd
    have h := odd_prime_lte_iff_w42 h3p h3o (A := 4) (by decide) (by decide) (by decide) (s := r - 1) hd
    rwa [show r - 1 + 1 = r by omega] at h
  refine ⟨?_, ?_⟩
  · intro k
    by_cases hk0 : k = 0
    · subst hk0; simp
    · constructor
      · intro hdvd
        have h3_dvd : 3 ∣ 2 ^ k - 1 := dvd_trans (dvd_pow_self 3 (by omega)) hdvd
        have hk_even : 2 ∣ k := by
          by_contra hodd
          have hk_mod : k % 2 = 1 := by omega
          have h2k_mod : 2 ^ k % 3 = 2 := by
            have h2k : k = 2 * (k / 2) + 1 := by omega
            rw [h2k, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
            norm_num
          have h1le : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
          have h0 : (2 ^ k - 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3_dvd
          omega
        obtain ⟨d, hd⟩ := hk_even
        have hd_pos : 1 ≤ d := by omega
        have h4d : 2 ^ k = 4 ^ d := by rw [hd, pow_mul]; norm_num
        rw [h4d] at hdvd
        have h3d : 3 ^ (r - 1) ∣ d := (h4_iff d hd_pos).mp hdvd
        obtain ⟨u, hu⟩ := h3d
        exact ⟨u, by rw [hd, hu]; ring⟩
      · intro h23
        obtain ⟨u, hu⟩ := h23
        have hd_pos : 1 ≤ 3 ^ (r - 1) * u := by
          by_contra h0
          have : u = 0 := by
            have : 1 ≤ 3 ^ (r - 1) := Nat.one_le_pow _ _ (by decide)
            nlinarith
          subst this; omega
        have h4d : 2 ^ k = 4 ^ (3 ^ (r - 1) * u) := by
          rw [hu, show 2 * 3 ^ (r - 1) * u = 2 * (3 ^ (r - 1) * u) by ring, pow_mul]; norm_num
        rw [h4d]
        exact (h4_iff _ hd_pos).mpr (dvd_mul_right _ u)
  · have h4_dvd : 3 ^ r ∣ 4 ^ (3 ^ (r - 1)) - 1 :=
      (h4_iff (3 ^ (r - 1)) (Nat.one_le_pow _ _ (by decide))).mpr (dvd_refl _)
    have hfac : 4 ^ (3 ^ (r - 1)) - 1 = (2 ^ (3 ^ (r - 1)) - 1) * (2 ^ (3 ^ (r - 1)) + 1) := by
      have h1 : 1 ≤ 2 ^ (3 ^ (r - 1)) := Nat.one_le_pow _ _ (by decide)
      have hZ : ((4 ^ (3 ^ (r - 1)) - 1 : ℕ) : ℤ) =
          (((2 ^ (3 ^ (r - 1)) - 1) * (2 ^ (3 ^ (r - 1)) + 1) : ℕ) : ℤ) := by
        have h14 : 1 ≤ 4 ^ (3 ^ (r - 1)) := Nat.one_le_pow _ _ (by decide)
        rw [Nat.cast_sub h14, Nat.cast_mul, Nat.cast_sub h1]
        push_cast
        rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2, pow_mul]
        ring
      exact_mod_cast hZ
    rw [hfac] at h4_dvd
    have hodd3 : 3 ^ (r - 1) % 2 = 1 := by
      rw [Nat.pow_mod]; norm_num
    have h2_mod3 : 2 ^ (3 ^ (r - 1)) % 3 = 2 := by
      have h2k : 3 ^ (r - 1) = 2 * (3 ^ (r - 1) / 2) + 1 := by omega
      rw [h2k, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
    have hcop : Nat.Coprime (3 ^ r) (2 ^ (3 ^ (r - 1)) - 1) := by
      apply Nat.Coprime.pow_left
      rw [Nat.Prime.coprime_iff_not_dvd h3p]
      intro h3
      have h1le : 1 ≤ 2 ^ (3 ^ (r - 1)) := Nat.one_le_pow _ _ (by decide)
      have h0 : (2 ^ (3 ^ (r - 1)) - 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3
      omega
    exact hcop.dvd_of_dvd_mul_left h4_dvd

/-- Constructive Hensel discrete logarithm modulo `3 ^ r`: for EVERY `r ≥ 1` and EVERY `u` with `¬ 3 ∣ u`,
there exists a UNIQUE `δ ∈ [1, 2 * 3 ^ (r - 1)]` with `3 ^ r ∣ 2 ^ δ * u + 1`! -/
private lemma exists_unique_dlog_mod_three_pow_w42 :
    ∀ r : ℕ, 1 ≤ r → ∀ u : ℕ, ¬ 3 ∣ u →
      ∃! δ : ℕ, 1 ≤ δ ∧ δ ≤ 2 * 3 ^ (r - 1) ∧ 3 ^ r ∣ 2 ^ δ * u + 1 := by
  have huniq : ∀ (r : ℕ) (hr : 1 ≤ r) (u δ1 δ2 : ℕ), ¬ 3 ∣ u →
      1 ≤ δ1 → δ1 ≤ 2 * 3 ^ (r - 1) → 3 ^ r ∣ 2 ^ δ1 * u + 1 →
      1 ≤ δ2 → δ2 ≤ 2 * 3 ^ (r - 1) → 3 ^ r ∣ 2 ^ δ2 * u + 1 → δ1 = δ2 := by
    intro r hr u δ1 δ2 hnd3 h1l h1u hd1 h2l h2u hd2
    have hord := (two_pow_order_mod_three_pow_w42 hr).1
    have hsym : ∀ a b : ℕ, a ≤ b → 1 ≤ a → b ≤ 2 * 3 ^ (r - 1) →
        3 ^ r ∣ 2 ^ a * u + 1 → 3 ^ r ∣ 2 ^ b * u + 1 → a = b := by
      intro a b hab hal hbu hda hdb
      have hsub_dvd : 3 ^ r ∣ (2 ^ b * u + 1) - (2 ^ a * u + 1) := Nat.dvd_sub hdb hda
      have hle_ab : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hab
      have hsub_eq : (2 ^ b * u + 1) - (2 ^ a * u + 1) = (2 ^ a * u) * (2 ^ (b - a) - 1) := by
        have hba : 2 ^ b = 2 ^ a * 2 ^ (b - a) := by rw [← pow_add, Nat.add_sub_of_le hab]
        have h1 : 1 ≤ 2 ^ (b - a) := Nat.one_le_pow _ _ (by decide)
        have hZ : ((((2 ^ b * u + 1) - (2 ^ a * u + 1) : ℕ)) : ℤ) =
            (((2 ^ a * u) * (2 ^ (b - a) - 1) : ℕ) : ℤ) := by
          have hle2 : 2 ^ a * u + 1 ≤ 2 ^ b * u + 1 := by nlinarith
          rw [Nat.cast_sub hle2, Nat.cast_mul, Nat.cast_sub h1]
          push_cast; rw [show (2 : ℤ) ^ b = (2 : ℤ) ^ a * (2 : ℤ) ^ (b - a) by exact_mod_cast hba]; ring
        exact_mod_cast hZ
      rw [hsub_eq] at hsub_dvd
      have hcop : Nat.Coprime (3 ^ r) (2 ^ a * u) := by
        apply Nat.Coprime.pow_left
        apply Nat.Coprime.mul_right
        · exact Nat.Coprime.pow_right _ (by decide)
        · exact (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hnd3
      have h2ba : 3 ^ r ∣ 2 ^ (b - a) - 1 := hcop.dvd_of_dvd_mul_left hsub_dvd
      have h23 : 2 * 3 ^ (r - 1) ∣ b - a := (hord (b - a)).mp h2ba
      by_cases h0 : b - a = 0
      · omega
      · have := Nat.le_of_dvd (by omega) h23
        omega
    rcases le_total δ1 δ2 with h | h
    · exact hsym δ1 δ2 h h1l h2u hd1 hd2
    · exact (hsym δ2 δ1 h h2l h1u hd2 hd1).symm
  have hex : ∀ r : ℕ, 1 ≤ r → ∀ u : ℕ, ¬ 3 ∣ u →
      ∃ δ : ℕ, 1 ≤ δ ∧ δ ≤ 2 * 3 ^ (r - 1) ∧ 3 ^ r ∣ 2 ^ δ * u + 1 := by
    intro r
    induction r with
    | zero => intro hr; omega
    | succ k ih =>
        intro _ u hnd3
        by_cases hk0 : k = 0
        · subst hk0
          have hu3 : u % 3 = 1 ∨ u % 3 = 2 := by omega
          rcases hu3 with h1 | h2
          · exact ⟨1, by decide, by decide, Nat.dvd_of_mod_eq_zero (by omega)⟩
          · exact ⟨2, by decide, by decide, Nat.dvd_of_mod_eq_zero (by omega)⟩
        · have hk1 : 1 ≤ k := by omega
          obtain ⟨δ, hδl, hδu, hδd⟩ := ih hk1 u hnd3
          obtain ⟨m, hm⟩ := hδd
          obtain ⟨q, hndq, h4q⟩ := odd_prime_lte_exact_pow_w42 (by decide : Nat.Prime 3) (by decide)
            (A := 4) (by decide) (by decide) (by decide) (k - 1)
          have hksub : k - 1 + 1 = k := by omega
          rw [hksub] at h4q
          have h2pow : 2 ^ (2 * 3 ^ (k - 1)) = 1 + 3 ^ k * q := by
            rw [pow_mul]; simpa using h4q
          have hc_ex : ∃ c : ℕ, c ≤ 2 ∧ (m + 3 * q - c * q) % 3 = 0 := by
            have hq_mod : q % 3 = 1 ∨ q % 3 = 2 := by omega
            have hm_mod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
            rcases hq_mod with hq1 | hq2 <;> rcases hm_mod with hm0 | hm1 | hm2
            · exact ⟨0, by decide, by omega⟩
            · exact ⟨1, by decide, by omega⟩
            · exact ⟨2, by decide, by omega⟩
            · exact ⟨0, by decide, by omega⟩
            · exact ⟨2, by decide, by omega⟩
            · exact ⟨1, by decide, by omega⟩
          obtain ⟨c, hc2, hcm⟩ := hc_ex
          refine ⟨δ + c * (2 * 3 ^ (k - 1)), by omega, ?_, ?_⟩
          · have hpow_k : 2 * 3 ^ k = 3 * (2 * 3 ^ (k - 1)) := by
              conv_lhs => rw [show k = (k - 1) + 1 by omega]
              rw [pow_succ]; ring
            have : (k + 1) - 1 = k := by omega
            rw [this, hpow_k]
            nlinarith
          · have hZ : ((3 ^ (k + 1) : ℕ) : ℤ) ∣ ((2 ^ (δ + c * (2 * 3 ^ (k - 1))) * u + 1 : ℕ) : ℤ) := by
              have hbase : ((2 ^ (2 * 3 ^ (k - 1)) : ℕ) : ℤ) = 1 + ((3 ^ k : ℕ) : ℤ) * (q : ℤ) := by
                exact_mod_cast h2pow
              have hc_pow : ((2 ^ (c * (2 * 3 ^ (k - 1))) : ℕ) : ℤ) ≡
                  1 + (c : ℤ) * ((3 ^ k : ℕ) : ℤ) * (q : ℤ) [ZMOD ((3 ^ (k + 1) : ℕ) : ℤ)] := by
                have hc_cases : c = 0 ∨ c = 1 ∨ c = 2 := by omega
                rcases hc_cases with rfl | rfl | rfl
                · simp [Int.ModEq]
                · rw [one_mul, hbase]; simp [Int.ModEq]
                · have h2_2 : ((2 ^ (2 * (2 * 3 ^ (k - 1))) : ℕ) : ℤ) =
                      ((2 ^ (2 * 3 ^ (k - 1)) : ℕ) : ℤ) ^ 2 := by
                    rw [mul_comm 2, pow_mul]; push_cast; rfl
                  rw [h2_2, hbase, Int.modEq_iff_dvd]
                  have hdiff : (1 + ((2 : ℕ) : ℤ) * ((3 ^ k : ℕ) : ℤ) * (q : ℤ)) -
                      (1 + ((3 ^ k : ℕ) : ℤ) * (q : ℤ)) ^ 2 = -(((3 ^ k : ℕ) : ℤ) ^ 2 * (q : ℤ) ^ 2) := by
                    norm_num; ring
                  rw [hdiff]
                  have h3sq : 3 ^ (k + 1) ∣ (3 ^ k) ^ 2 := by
                    rw [← pow_mul]; exact Nat.pow_dvd_pow 3 (by omega)
                  have h3sq_Z : ((3 ^ (k + 1) : ℕ) : ℤ) ∣ ((3 ^ k : ℕ) : ℤ) ^ 2 := by exact_mod_cast h3sq
                  exact dvd_neg.mpr (dvd_mul_of_dvd_left h3sq_Z _)
              have hu_Z : ((2 ^ δ * u : ℕ) : ℤ) = ((3 ^ k : ℕ) : ℤ) * (m : ℤ) - 1 := by
                have : ((2 ^ δ * u + 1 : ℕ) : ℤ) = ((3 ^ k : ℕ) : ℤ) * (m : ℤ) := by exact_mod_cast hm
                rw [Nat.cast_add, Nat.cast_one] at this; linarith
              have hprod : ((2 ^ (δ + c * (2 * 3 ^ (k - 1))) * u + 1 : ℕ) : ℤ) =
                  ((2 ^ (c * (2 * 3 ^ (k - 1))) : ℕ) : ℤ) * ((2 ^ δ * u : ℕ) : ℤ) + 1 := by
                push_cast; rw [pow_add]; ring
              rw [hprod]
              have hmod := (hc_pow.mul_right ((2 ^ δ * u : ℕ) : ℤ)).add_right 1
              have hdvd_rhs : ((3 ^ (k + 1) : ℕ) : ℤ) ∣
                  (1 + (c : ℤ) * ((3 ^ k : ℕ) : ℤ) * (q : ℤ)) * ((2 ^ δ * u : ℕ) : ℤ) + 1 := by
                rw [hu_Z]
                have hexp : (1 + (c : ℤ) * ((3 ^ k : ℕ) : ℤ) * (q : ℤ)) * (((3 ^ k : ℕ) : ℤ) * (m : ℤ) - 1) + 1 =
                    ((3 ^ k : ℕ) : ℤ) * ((m : ℤ) - (c : ℤ) * (q : ℤ)) +
                    ((3 ^ k : ℕ) : ℤ) ^ 2 * ((c : ℤ) * (q : ℤ) * (m : ℤ)) := by ring
                rw [hexp]
                apply dvd_add
                · have h3mc : ((3 : ℕ) : ℤ) ∣ (m : ℤ) - (c : ℤ) * (q : ℤ) := by
                    have hnat : 3 ∣ m + 3 * q - c * q := Nat.dvd_of_mod_eq_zero hcm
                    have hle_cq : c * q ≤ m + 3 * q := by nlinarith
                    have hZ2 : ((3 : ℕ) : ℤ) ∣ ((m + 3 * q - c * q : ℕ) : ℤ) := Int.ofNat_dvd.mpr hnat
                    rw [Nat.cast_sub hle_cq] at hZ2; push_cast at hZ2
                    have heq : (m : ℤ) - (c : ℤ) * (q : ℤ) =
                        ((m : ℤ) + 3 * (q : ℤ) - (c : ℤ) * (q : ℤ)) - 3 * (q : ℤ) := by ring
                    rw [heq]; exact dvd_sub hZ2 (dvd_mul_of_dvd_left (dvd_refl 3) _)
                  obtain ⟨w, hw⟩ := h3mc
                  refine ⟨w, ?_⟩
                  rw [hw]; push_cast; rw [pow_succ]; ring
                · have h3sq : 3 ^ (k + 1) ∣ (3 ^ k) ^ 2 := by
                    rw [← pow_mul]; exact Nat.pow_dvd_pow 3 (by omega)
                  exact dvd_mul_of_dvd_left (by exact_mod_cast h3sq) _
              have hdiff := Int.modEq_iff_dvd.mp hmod
              have hfin : ((2 ^ (c * (2 * 3 ^ (k - 1))) : ℕ) : ℤ) * ((2 ^ δ * u : ℕ) : ℤ) + 1 =
                  ((1 + (c : ℤ) * ((3 ^ k : ℕ) : ℤ) * (q : ℤ)) * ((2 ^ δ * u : ℕ) : ℤ) + 1) -
                  (((1 + (c : ℤ) * ((3 ^ k : ℕ) : ℤ) * (q : ℤ)) * ((2 ^ δ * u : ℕ) : ℤ) + 1) -
                   (((2 ^ (c * (2 * 3 ^ (k - 1))) : ℕ) : ℤ) * ((2 ^ δ * u : ℕ) : ℤ) + 1)) := by ring
              rw [hfin]; exact dvd_sub hdvd_rhs hdiff
            exact Int.ofNat_dvd.mp hZ
  intro r hr u hnd3
  obtain ⟨δ, h1, h2, h3⟩ := hex r hr u hnd3
  exact ⟨δ, ⟨h1, h2, h3⟩, fun δ' ⟨h1', h2', h3'⟩ => huniq r hr u δ' δ hnd3 h1' h2' h3' h1 h2 h3⟩

/-- Universal `2`-adic LTE for odd bases: `∀ s ≥ 1, y % 2 = 1 → 2 ^ (s + 2) ∣ y ^ (2 ^ s) - 1`. -/
private lemma two_adic_lte_odd_base_w42 :
    ∀ (s : ℕ), 1 ≤ s → ∀ y : ℕ, y % 2 = 1 → 2 ^ (s + 2) ∣ y ^ (2 ^ s) - 1 := by
  intro s
  induction s with
  | zero => intro h; omega
  | succ k ih =>
      intro _ y hy
      by_cases hk0 : k = 0
      · subst hk0
        have hy8 : y % 8 = 1 ∨ y % 8 = 3 ∨ y % 8 = 5 ∨ y % 8 = 7 := by omega
        have hy1 : 1 ≤ y := by omega
        have h1 : 1 ≤ y ^ 2 := Nat.one_le_pow _ _ hy1
        have hmod : (y ^ 2 - 1) % 8 = 0 := by
          have hy2 : y ^ 2 % 8 = 1 := by
            rw [sq, Nat.mul_mod]
            rcases hy8 with h | h | h | h <;> rw [h]
          omega
        simpa using Nat.dvd_of_mod_eq_zero hmod
      · have hk1 : 1 ≤ k := by omega
        have hprev := ih hk1 y hy
        have h1 : 1 ≤ y ^ (2 ^ k) := Nat.one_le_pow _ _ (by omega)
        have hodd : y ^ (2 ^ k) % 2 = 1 := by rw [Nat.pow_mod, hy, one_pow]; rfl
        have h2p : 2 ∣ y ^ (2 ^ k) + 1 := Nat.dvd_of_mod_eq_zero (by omega)
        have hfac : y ^ (2 ^ (k + 1)) - 1 = (y ^ (2 ^ k) - 1) * (y ^ (2 ^ k) + 1) := by
          have h1' : 1 ≤ y ^ (2 ^ (k + 1)) := Nat.one_le_pow _ _ (by omega)
          have hZ : ((y ^ (2 ^ (k + 1)) - 1 : ℕ) : ℤ) =
              (((y ^ (2 ^ k) - 1) * (y ^ (2 ^ k) + 1) : ℕ) : ℤ) := by
            rw [Nat.cast_sub h1', Nat.cast_mul, Nat.cast_sub h1]; push_cast
            rw [pow_succ, pow_mul]; ring
          exact_mod_cast hZ
        rw [hfac, show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ]
        exact mul_dvd_mul hprev h2p

/-- Exact `mod 3^r` valley-carry lock helper used across §§1, 4, 5. -/
private lemma mod_three_pow_carry_lock_w42 {m : ℕ} (c : MCircuitW42 m) {r : ℕ} (j : Fin m) {δ : ℕ}
    (hr : 1 ≤ r) (hra : r ≤ c.a j) (_hδl : 1 ≤ δ) (hδu : δ ≤ 2 * 3 ^ (r - 1))
    (hδd : 3 ^ r ∣ 2 ^ δ * c.x (nextIdxW42 c.hm j) + 1) :
    δ ≤ c.d j ∧ 2 * 3 ^ (r - 1) ∣ c.d j - δ := by
  have hcarry : 3 ^ r ∣ 2 ^ (c.d j) * c.x (nextIdxW42 c.hm j) + 1 := by
    have h1 := (valley_carry_exact_w42 c j).2.2
    exact dvd_trans (Nat.pow_dvd_pow 3 hra) ⟨valleyOddQuotW42 c j, by rw [← h1]⟩
  have hnd3 : ¬ 3 ∣ c.x (nextIdxW42 c.hm j) := (valley_not_dvd_three_w42 c _).1
  have hord := (two_pow_order_mod_three_pow_w42 hr).1
  have hcop : ∀ e : ℕ, Nat.Coprime (3 ^ r) (2 ^ e * c.x (nextIdxW42 c.hm j)) := fun e => by
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.mul_right
    · exact Nat.Coprime.pow_right _ (by decide)
    · exact (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hnd3
  have hdiff_dvd : ∀ a b : ℕ, a ≤ b → 3 ^ r ∣ 2 ^ a * c.x (nextIdxW42 c.hm j) + 1 →
      3 ^ r ∣ 2 ^ b * c.x (nextIdxW42 c.hm j) + 1 → 2 * 3 ^ (r - 1) ∣ b - a := by
    intro a b hab hda hdb
    have hsub := Nat.dvd_sub hdb hda
    have h1 : 1 ≤ 2 ^ (b - a) := Nat.one_le_pow _ _ (by decide)
    have hba : 2 ^ b = 2 ^ a * 2 ^ (b - a) := by rw [← pow_add, Nat.add_sub_of_le hab]
    have hle2 : 2 ^ a * c.x (nextIdxW42 c.hm j) + 1 ≤ 2 ^ b * c.x (nextIdxW42 c.hm j) + 1 := by
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hab; nlinarith
    have heq : (2 ^ b * c.x (nextIdxW42 c.hm j) + 1) - (2 ^ a * c.x (nextIdxW42 c.hm j) + 1) =
        (2 ^ a * c.x (nextIdxW42 c.hm j)) * (2 ^ (b - a) - 1) := by
      have hZ : (((2 ^ b * c.x (nextIdxW42 c.hm j) + 1) - (2 ^ a * c.x (nextIdxW42 c.hm j) + 1) : ℕ) : ℤ) =
          (((2 ^ a * c.x (nextIdxW42 c.hm j)) * (2 ^ (b - a) - 1) : ℕ) : ℤ) := by
        rw [Nat.cast_sub hle2, Nat.cast_mul, Nat.cast_sub h1]; push_cast
        rw [show (2 : ℤ) ^ b = (2 : ℤ) ^ a * (2 : ℤ) ^ (b - a) by exact_mod_cast hba]; ring
      exact_mod_cast hZ
    rw [heq] at hsub
    exact (hord (b - a)).mp ((hcop a).dvd_of_dvd_mul_left hsub)
  by_cases hle : δ ≤ c.d j
  · exact ⟨hle, hdiff_dvd δ (c.d j) hle hδd hcarry⟩
  · exfalso
    have hlt : c.d j < δ := by omega
    have hdiv := hdiff_dvd (c.d j) δ (le_of_lt hlt) hcarry hδd
    have hle_per := Nat.le_of_dvd (by omega) hdiv
    have hd1 := c.hd_pos j
    omega

-- ============================================================================
-- §1. HEADLINE THEOREM 1: GENERAL `mod 3^r` VALLEY-CARRY RIGIDITY &
--     EXPONENTIAL TOWER BARRIERS (`∀ r ≥ 1`, ZERO FINITE TABLES!)
-- ============================================================================

/-- **Headline Theorem 1 (General `mod 3^r` Valley-Carry Rigidity & Exponential Tower Barriers, `∀ r ≥ 1`)**:
1. **Exact Primitive-Root `2` Order & Constructive Hensel Discrete Log (`∀ r ≥ 1`)**:
   `3^r ∣ 2^k - 1 ↔ 2 * 3^(r-1) ∣ k`, `3^r ∣ 2^(3^(r-1)) + 1`, and for EVERY `u` coprime to `3`,
   there exists a UNIQUE `δ ∈ [1, 2 * 3^(r-1)]` with `3^r ∣ 2^δ * u + 1`.
2. **Exact `mod 3^r` Valley-Carry Lock (`∀ r ≥ 1`)**:
   At every valley `j` with `r ≤ c.a j`, `c.d j` is locked to `δ` modulo `2 * 3^(r-1)`:
   `δ ≤ c.d j ∧ 2 * 3^(r-1) ∣ c.d j - δ`.
3. **Universal Level-Safe `mod 3^r` Single-Residue Exponential Barrier (`∀ r ≥ 2, ∀ R` with `¬ 3 ∣ R`)**:
   If at every level `t ∈ [2, r]` the discrete log `δ_t` of `R mod 3^t` satisfies `3 * t + 1 ≤ 5 * δ_t`,
   then `(∀ j, c.x j % 3^r = R % 3^r) → ∃ j, 5 * δ_r ≤ 3 * c.a j`!
4. **Unconditional Exponential All-`(-1 mod 3^r)` Tower (`∀ r ≥ 1`)**:
   `(∀ j, 3^r ∣ c.x j + 1) → (∀ j, r ≤ c.a j → 2 * 3^(r-1) ∣ c.d j) ∧ ∃ j, 10 * 3^(r-1) ≤ 3 * c.a j`!
5. **Unconditional Exponential All-`(±1 mod 3^r)` Tower (`∀ r ≥ 2`)**:
   `(∀ j, 3^r ∣ c.x j - 1 ∨ 3^r ∣ c.x j + 1) → (∀ j, r ≤ c.a j → 3^(r-1) ∣ c.d j) ∧ ∃ j, 5 * 3^(r-1) ≤ 3 * c.a j`!
6. **Zero-Case-Split `15/18` `mod 27` (`r = 3`) Universal Corollary**:
   For EVERY residue `R` with `¬ 3 ∣ R` and `R % 9 ≠ 4` (`15/18 = 83.3%` of `(ℤ/27ℤ)^×`!),
   if `1 ≤ δ ∧ δ ≤ 18 ∧ 27 ∣ 2^δ * R + 1` and `∀ j, c.x j % 27 = R % 27`, then **`∃ j, 5 * δ ≤ 3 * c.a j`**! -/
theorem universal_zero_census_mod_three_pow_r_valley_carry_rigidity_and_tower_barriers :
    (∀ r : ℕ, 1 ≤ r →
      (∀ k : ℕ, 3 ^ r ∣ 2 ^ k - 1 ↔ 2 * 3 ^ (r - 1) ∣ k) ∧
      3 ^ r ∣ 2 ^ (3 ^ (r - 1)) + 1 ∧
      ∀ u : ℕ, ¬ 3 ∣ u → ∃! δ : ℕ, 1 ≤ δ ∧ δ ≤ 2 * 3 ^ (r - 1) ∧ 3 ^ r ∣ 2 ^ δ * u + 1) ∧
    (∀ {m : ℕ} (c : MCircuitW42 m),
      (∀ (r : ℕ) (j : Fin m) (δ : ℕ), 1 ≤ r → r ≤ c.a j → 1 ≤ δ → δ ≤ 2 * 3 ^ (r - 1) →
        3 ^ r ∣ 2 ^ δ * c.x (nextIdxW42 c.hm j) + 1 →
        δ ≤ c.d j ∧ 2 * 3 ^ (r - 1) ∣ c.d j - δ) ∧
      (∀ (r R : ℕ) (δf : ℕ → ℕ), 2 ≤ r → ¬ 3 ∣ R →
        (∀ t, 2 ≤ t → t ≤ r → 1 ≤ δf t ∧ δf t ≤ 2 * 3 ^ (t - 1) ∧ 3 ^ t ∣ 2 ^ (δf t) * R + 1) →
        (∀ t, 2 ≤ t → t ≤ r → 3 * t + 1 ≤ 5 * δf t) →
        (∀ j : Fin m, c.x j % 3 ^ r = R % 3 ^ r) →
        ∃ j : Fin m, 5 * δf r ≤ 3 * c.a j) ∧
      (∀ r : ℕ, 1 ≤ r → (∀ j : Fin m, 3 ^ r ∣ c.x j + 1) →
        (∀ j : Fin m, r ≤ c.a j → 2 * 3 ^ (r - 1) ∣ c.d j) ∧
        ∃ j : Fin m, 10 * 3 ^ (r - 1) ≤ 3 * c.a j) ∧
      (∀ r : ℕ, 2 ≤ r → (∀ j : Fin m, 3 ^ r ∣ c.x j - 1 ∨ 3 ^ r ∣ c.x j + 1) →
        (∀ j : Fin m, r ≤ c.a j → 3 ^ (r - 1) ∣ c.d j) ∧
        ∃ j : Fin m, 5 * 3 ^ (r - 1) ≤ 3 * c.a j) ∧
      (∀ R δ : ℕ, ¬ 3 ∣ R → R % 9 ≠ 4 → 1 ≤ δ → δ ≤ 18 → 27 ∣ 2 ^ δ * R + 1 →
        (∀ j : Fin m, c.x j % 27 = R % 27) → ∃ j : Fin m, 5 * δ ≤ 3 * c.a j) ∧
      (((∀ j : Fin m, c.x j % 9 ≠ 4) → ∃ j : Fin m, 4 ≤ c.a j) ∧
       ((∀ j : Fin m, c.x j % 9 = 1 ∨ c.x j % 9 = 5 ∨ c.x j % 9 = 7 ∨ c.x j % 9 = 8) → ∃ j : Fin m, 6 ≤ c.a j) ∧
       ((∀ j : Fin m, c.x j % 9 = 5 ∨ c.x j % 9 = 7 ∨ c.x j % 9 = 8) → ∃ j : Fin m, 7 ≤ c.a j) ∧
       ((∀ j : Fin m, c.x j % 9 = 7 ∨ c.x j % 9 = 8) → ∃ j : Fin m, 9 ≤ c.a j) ∧
       ((∀ j : Fin m, c.x j % 9 = 8) → ∃ j : Fin m, 11 ≤ c.a j) ∧
       ((∀ j : Fin m, c.x j % 16 = 7) → ∃ j : Fin m, c.x j % 27 = 13 ∧ c.x j % 432 = 391))) := by
  refine ⟨fun r hr => ⟨(two_pow_order_mod_three_pow_w42 hr).1, (two_pow_order_mod_three_pow_w42 hr).2,
      exists_unique_dlog_mod_three_pow_w42 r hr⟩, fun {m} c => ?_⟩
  have hlevel : ∀ (r R : ℕ) (δf : ℕ → ℕ), 2 ≤ r → ¬ 3 ∣ R →
      (∀ t, 2 ≤ t → t ≤ r → 1 ≤ δf t ∧ δf t ≤ 2 * 3 ^ (t - 1) ∧ 3 ^ t ∣ 2 ^ (δf t) * R + 1) →
      (∀ t, 2 ≤ t → t ≤ r → 3 * t + 1 ≤ 5 * δf t) →
      (∀ j : Fin m, c.x j % 3 ^ r = R % 3 ^ r) →
      ∃ j : Fin m, 5 * δf r ≤ 3 * c.a j := by
    intro r R δf hr hnd3 hδ hsafe hall
    obtain ⟨j, hj⟩ := circuit_exists_non_descent_w42 c
    have hnot_lin : 5 * c.d j ≤ 3 * c.a j := by
      by_contra hgt
      exact absurd hj (not_le.mpr (universal_strict_descent_lin_w42 c j (by omega)))
    have ha2 : 2 ≤ c.a j := by
      have ha1 := c.ha_pos j; have hd1 := c.hd_pos j; omega
    have hdvd_next : ∀ t : ℕ, 2 ≤ t → t ≤ r → 3 ^ t ∣ 2 ^ (δf t) * c.x (nextIdxW42 c.hm j) + 1 := by
      intro t ht2 htr
      have h3tr : 3 ^ t ∣ 3 ^ r := Nat.pow_dvd_pow 3 htr
      have hmod_r := hall (nextIdxW42 c.hm j)
      have hmod_t : c.x (nextIdxW42 c.hm j) % 3 ^ t = R % 3 ^ t := by
        rw [← Nat.mod_mod_of_dvd (c.x (nextIdxW42 c.hm j)) h3tr, hmod_r, Nat.mod_mod_of_dvd R h3tr]
      have hR0 : (2 ^ (δf t) * R + 1) % 3 ^ t = 0 := Nat.mod_eq_zero_of_dvd (hδ t ht2 htr).2.2
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, Nat.mul_mod, hmod_t, ← Nat.mul_mod, ← Nat.add_mod, hR0]
    by_cases har : r ≤ c.a j
    · have hδr := (mod_three_pow_carry_lock_w42 c j (by omega) har (hδ r hr (le_refl r)).1
        (hδ r hr (le_refl r)).2.1 (hdvd_next r hr (le_refl r))).1
      exact ⟨j, by omega⟩
    · exfalso
      have ha_le : c.a j ≤ r := by omega
      have hδa := (mod_three_pow_carry_lock_w42 c j (by omega) (le_refl _)
        (hδ (c.a j) ha2 ha_le).1 (hδ (c.a j) ha2 ha_le).2.1
        (hdvd_next (c.a j) ha2 ha_le)).1
      have hsafe_a := hsafe (c.a j) ha2 ha_le
      omega
  have hneg1 : ∀ r : ℕ, 1 ≤ r → (∀ j : Fin m, 3 ^ r ∣ c.x j + 1) →
      (∀ j : Fin m, r ≤ c.a j → 2 * 3 ^ (r - 1) ∣ c.d j) ∧
      ∃ j : Fin m, 10 * 3 ^ (r - 1) ≤ 3 * c.a j := by
    intro r hr hall
    have hdvd_d : ∀ (t : ℕ) (j : Fin m), 1 ≤ t → t ≤ r → t ≤ c.a j →
        2 * 3 ^ (t - 1) ∣ c.d j ∧ 2 * 3 ^ (t - 1) ≤ c.d j := by
      intro t j ht1 htr hta
      have hx1 : 3 ^ t ∣ c.x (nextIdxW42 c.hm j) + 1 :=
        dvd_trans (Nat.pow_dvd_pow 3 htr) (hall (nextIdxW42 c.hm j))
      have h2t : 3 ^ t ∣ 2 ^ (2 * 3 ^ (t - 1)) - 1 :=
        ((two_pow_order_mod_three_pow_w42 ht1).1 _).mpr (dvd_refl _)
      have hδd : 3 ^ t ∣ 2 ^ (2 * 3 ^ (t - 1)) * c.x (nextIdxW42 c.hm j) + 1 := by
        have h1 : 1 ≤ 2 ^ (2 * 3 ^ (t - 1)) := Nat.one_le_pow _ _ (by decide)
        have hZ : ((3 ^ t : ℕ) : ℤ) ∣ ((2 ^ (2 * 3 ^ (t - 1)) * c.x (nextIdxW42 c.hm j) + 1 : ℕ) : ℤ) := by
          have hZ1 : ((3 ^ t : ℕ) : ℤ) ∣ (c.x (nextIdxW42 c.hm j) : ℤ) + 1 := by exact_mod_cast hx1
          have hZ2 : ((3 ^ t : ℕ) : ℤ) ∣ (2 : ℤ) ^ (2 * 3 ^ (t - 1)) - 1 := by
            have := Int.ofNat_dvd.mpr h2t; rwa [Nat.cast_sub h1, Nat.cast_one] at this
          have heq : ((2 ^ (2 * 3 ^ (t - 1)) * c.x (nextIdxW42 c.hm j) + 1 : ℕ) : ℤ) =
              ((2 : ℤ) ^ (2 * 3 ^ (t - 1)) - 1) * (c.x (nextIdxW42 c.hm j) : ℤ) + ((c.x (nextIdxW42 c.hm j) : ℤ) + 1) := by
            push_cast; ring
          rw [heq]; exact dvd_add (dvd_mul_of_dvd_left hZ2 _) hZ1
        exact Int.ofNat_dvd.mp hZ
      have hl := mod_three_pow_carry_lock_w42 c j ht1 hta
        (by have := Nat.one_le_pow (t - 1) 3 (by decide); omega) (le_refl _) hδd
      refine ⟨?_, hl.1⟩
      have hadd : c.d j = (c.d j - 2 * 3 ^ (t - 1)) + 2 * 3 ^ (t - 1) := by omega
      rw [hadd]; exact dvd_add hl.2 (dvd_refl _)
    refine ⟨fun j hra => (hdvd_d r j hr (le_refl r) hra).1, ?_⟩
    obtain ⟨j, hj⟩ := circuit_exists_non_descent_w42 c
    have hnot_lin : 5 * c.d j ≤ 3 * c.a j := by
      by_contra hgt
      exact absurd hj (not_le.mpr (universal_strict_descent_lin_w42 c j (by omega)))
    by_cases har : r ≤ c.a j
    · have hd := (hdvd_d r j hr (le_refl r) har).2
      exact ⟨j, by omega⟩
    · exfalso
      have ha1 := c.ha_pos j
      have hd := (hdvd_d (c.a j) j ha1 (by omega) (le_refl _)).2
      have hpow_ge : ∀ n : ℕ, 1 ≤ n → 3 * n < 10 * 3 ^ (n - 1) := by
        intro n
        induction n with
        | zero => intro h; omega
        | succ k ih =>
            intro _
            by_cases hk0 : k = 0
            · subst hk0; decide
            · have hk1 := ih (by omega)
              have h3p : 3 ^ k = 3 * 3 ^ (k - 1) := by
                conv_lhs => rw [show k = (k - 1) + 1 by omega]
                rw [pow_succ]; ring
              simp only [Nat.add_sub_cancel]
              rw [h3p]; omega
      have := hpow_ge (c.a j) ha1
      omega
  have hpm1 : ∀ r : ℕ, 2 ≤ r → (∀ j : Fin m, 3 ^ r ∣ c.x j - 1 ∨ 3 ^ r ∣ c.x j + 1) →
      (∀ j : Fin m, r ≤ c.a j → 3 ^ (r - 1) ∣ c.d j) ∧
      ∃ j : Fin m, 5 * 3 ^ (r - 1) ≤ 3 * c.a j := by
    intro r hr hall
    have hdvd_d : ∀ (t : ℕ) (j : Fin m), 1 ≤ t → t ≤ r → t ≤ c.a j →
        3 ^ (t - 1) ∣ c.d j ∧ 3 ^ (t - 1) ≤ c.d j := by
      intro t j ht1 htr hta
      have hcarry_Z : ((3 ^ t : ℕ) : ℤ) ∣ ((2 ^ (c.d j) * c.x (nextIdxW42 c.hm j) + 1 : ℕ) : ℤ) := by
        have h1 := (valley_carry_exact_w42 c j).2.2
        exact Int.ofNat_dvd.mpr (dvd_trans (Nat.pow_dvd_pow 3 hta) ⟨valleyOddQuotW42 c j, by rw [← h1]⟩)
      have h4d_Z : ((3 ^ t : ℕ) : ℤ) ∣ (2 : ℤ) ^ (2 * c.d j) - 1 := by
        rcases hall (nextIdxW42 c.hm j) with hm | hp
        · have hm' : ((3 ^ t : ℕ) : ℤ) ∣ (c.x (nextIdxW42 c.hm j) : ℤ) - 1 := by
            have h1 := dvd_trans (Nat.pow_dvd_pow 3 htr) hm
            have hge1 : 1 ≤ c.x (nextIdxW42 c.hm j) := by have := c.hx_ge3 (nextIdxW42 c.hm j); omega
            have := Int.ofNat_dvd.mpr h1; rwa [Nat.cast_sub hge1, Nat.cast_one] at this
          have h2p1 : ((3 ^ t : ℕ) : ℤ) ∣ (2 : ℤ) ^ (c.d j) + 1 := by
            have heq : (2 : ℤ) ^ (c.d j) + 1 =
                ((2 ^ (c.d j) * c.x (nextIdxW42 c.hm j) + 1 : ℕ) : ℤ) -
                (2 : ℤ) ^ (c.d j) * ((c.x (nextIdxW42 c.hm j) : ℤ) - 1) := by push_cast; ring
            rw [heq]; exact dvd_sub hcarry_Z (dvd_mul_of_dvd_right hm' _)
          rw [mul_comm 2, pow_mul, show ((2 : ℤ) ^ (c.d j)) ^ 2 - 1 = ((2 : ℤ) ^ (c.d j) - 1) * ((2 : ℤ) ^ (c.d j) + 1) by ring]
          exact dvd_mul_of_dvd_right h2p1 _
        · have hp' : ((3 ^ t : ℕ) : ℤ) ∣ (c.x (nextIdxW42 c.hm j) : ℤ) + 1 := by
            have h1 := dvd_trans (Nat.pow_dvd_pow 3 htr) hp
            exact_mod_cast h1
          have h2m1 : ((3 ^ t : ℕ) : ℤ) ∣ (2 : ℤ) ^ (c.d j) - 1 := by
            have heq : (2 : ℤ) ^ (c.d j) - 1 =
                (2 : ℤ) ^ (c.d j) * ((c.x (nextIdxW42 c.hm j) : ℤ) + 1) -
                ((2 ^ (c.d j) * c.x (nextIdxW42 c.hm j) + 1 : ℕ) : ℤ) := by push_cast; ring
            rw [heq]; exact dvd_sub (dvd_mul_of_dvd_right hp' _) hcarry_Z
          rw [mul_comm 2, pow_mul, show ((2 : ℤ) ^ (c.d j)) ^ 2 - 1 = ((2 : ℤ) ^ (c.d j) - 1) * ((2 : ℤ) ^ (c.d j) + 1) by ring]
          exact dvd_mul_of_dvd_left h2m1 _
      have h4d_nat : 3 ^ t ∣ 4 ^ (c.d j) - 1 := by
        have hle : 1 ≤ 4 ^ (c.d j) := Nat.one_le_pow _ _ (by decide)
        have hcast : ((4 ^ (c.d j) - 1 : ℕ) : ℤ) = (2 : ℤ) ^ (2 * c.d j) - 1 := by
          rw [Nat.cast_sub hle]; push_cast; rw [pow_mul]; norm_num
        rw [← hcast] at h4d_Z
        exact Int.ofNat_dvd.mp h4d_Z
      have hiff := odd_prime_lte_iff_w42 (by decide : Nat.Prime 3) (by decide) (A := 4)
        (by decide) (by decide) (by decide) (s := t - 1) (c.hd_pos j)
      rw [show t - 1 + 1 = t by omega] at hiff
      have h3d := hiff.mp h4d_nat
      exact ⟨h3d, Nat.le_of_dvd (by have := c.hd_pos j; omega) h3d⟩
    refine ⟨fun j hra => (hdvd_d r j (by omega) (le_refl r) hra).1, ?_⟩
    obtain ⟨j, hj⟩ := circuit_exists_non_descent_w42 c
    have hnot_lin : 5 * c.d j ≤ 3 * c.a j := by
      by_contra hgt
      exact absurd hj (not_le.mpr (universal_strict_descent_lin_w42 c j (by omega)))
    have ha2 : 2 ≤ c.a j := by have := c.ha_pos j; have := c.hd_pos j; omega
    by_cases har : r ≤ c.a j
    · exact ⟨j, by have := (hdvd_d r j (by omega) (le_refl r) har).2; omega⟩
    · exfalso
      have hd := (hdvd_d (c.a j) j (by omega) (by omega) (le_refl _)).2
      have hpow_ge : ∀ n : ℕ, 2 ≤ n → 3 * n < 5 * 3 ^ (n - 1) := by
        intro n
        induction n with
        | zero => intro h; omega
        | succ k ih =>
            intro hk
            by_cases hk1 : k = 1
            · subst hk1; decide
            · have hk2 := ih (by omega)
              have h3p : 3 ^ k = 3 * 3 ^ (k - 1) := by
                conv_lhs => rw [show k = (k - 1) + 1 by omega]
                rw [pow_succ]; ring
              simp only [Nat.add_sub_cancel]
              rw [h3p]; omega
      have := hpow_ge (c.a j) ha2
      omega
  have hmod27 : ∀ R δ : ℕ, ¬ 3 ∣ R → R % 9 ≠ 4 → 1 ≤ δ → δ ≤ 18 → 27 ∣ 2 ^ δ * R + 1 →
      (∀ j : Fin m, c.x j % 27 = R % 27) → ∃ j : Fin m, 5 * δ ≤ 3 * c.a j := by
    intro R δ hnd3 hne4 hδl hδu hδ27 hall
    obtain ⟨δ2, ⟨hδ2l, hδ2u, hδ2d⟩, _⟩ := exists_unique_dlog_mod_three_pow_w42 2 (by decide) R hnd3
    have hδ2_ge2 : 2 ≤ δ2 := by
      by_contra hlt
      have h1 : δ2 = 1 := by omega
      rw [h1] at hδ2d
      have h0 : (2 * R + 1) % 9 = 0 := Nat.mod_eq_zero_of_dvd (by simpa using hδ2d)
      omega
    have hδ_ge2 : 2 ≤ δ := by
      by_contra hlt
      have h1 : δ = 1 := by omega
      rw [h1] at hδ27
      have h9 : 9 ∣ 2 * R + 1 := dvd_trans (by decide : 9 ∣ 27) (by simpa using hδ27)
      have h0 : (2 * R + 1) % 9 = 0 := Nat.mod_eq_zero_of_dvd h9
      omega
    let δf : ℕ → ℕ := fun t => if t = 2 then δ2 else δ
    have hres := hlevel 3 R δf (by decide) hnd3
      (fun t ht2 ht3 => by
        have hcases : t = 2 ∨ t = 3 := by omega
        rcases hcases with rfl | rfl
        · exact ⟨hδ2l, by simpa [δf] using hδ2u, by simpa [δf] using hδ2d⟩
        · exact ⟨hδl, by simpa [δf] using hδu, by simpa [δf] using hδ27⟩)
      (fun t ht2 ht3 => by
        have hcases : t = 2 ∨ t = 3 := by omega
        rcases hcases with rfl | rfl
        · dsimp [δf]; omega
        · dsimp [δf]; omega)
      hall
    simpa [δf] using hres
  -- Part 2F ([MG2A]): Arbitrary-Mixture 5-Tier Nested mod 9 Filtration + Constant a_j = 3 mod 432 Localization
  have hd_mod9 : ∀ j : Fin m, 2 ≤ c.a j →
      (c.x (nextIdxW42 c.hm j) % 9 ≠ 4 → 2 ≤ c.d j) ∧
      ((c.x (nextIdxW42 c.hm j) % 9 = 1 ∨ c.x (nextIdxW42 c.hm j) % 9 = 5 ∨
        c.x (nextIdxW42 c.hm j) % 9 = 7 ∨ c.x (nextIdxW42 c.hm j) % 9 = 8) → 3 ≤ c.d j) ∧
      ((c.x (nextIdxW42 c.hm j) % 9 = 5 ∨ c.x (nextIdxW42 c.hm j) % 9 = 7 ∨
        c.x (nextIdxW42 c.hm j) % 9 = 8) → 4 ≤ c.d j) ∧
      ((c.x (nextIdxW42 c.hm j) % 9 = 7 ∨ c.x (nextIdxW42 c.hm j) % 9 = 8) → 5 ≤ c.d j) ∧
      (c.x (nextIdxW42 c.hm j) % 9 = 8 → 6 ≤ c.d j) := by
    intro j ha2
    have h9 : 9 ∣ 2 ^ (c.d j) * c.x (nextIdxW42 c.hm j) + 1 := by
      have h1 := (valley_carry_exact_w42 c j).2.2
      exact dvd_trans (Nat.pow_dvd_pow 3 ha2) ⟨valleyOddQuotW42 c j, by rw [← h1]⟩
    have h2per : 2 ^ (c.d j) % 9 = 2 ^ (c.d j % 6) % 9 := by
      have hdiv : c.d j = 6 * (c.d j / 6) + c.d j % 6 := (Nat.div_add_mod (c.d j) 6).symm
      conv_lhs => rw [hdiv, pow_add, pow_mul]
      rw [Nat.mul_mod, Nat.pow_mod]
      norm_num
    have h0 : (2 ^ (c.d j % 6) % 9 * (c.x (nextIdxW42 c.hm j) % 9) + 1) % 9 = 0 := by
      have hm0 : (2 ^ (c.d j) * c.x (nextIdxW42 c.hm j) + 1) % 9 = 0 := Nat.mod_eq_zero_of_dvd h9
      rw [Nat.add_mod, Nat.mul_mod, h2per] at hm0
      simpa [Nat.add_mod] using hm0
    have hd1 := c.hd_pos j
    have hnd3 := (valley_not_dvd_three_w42 c (nextIdxW42 c.hm j)).1
    have hx9 : c.x (nextIdxW42 c.hm j) % 9 = 1 ∨ c.x (nextIdxW42 c.hm j) % 9 = 2 ∨
        c.x (nextIdxW42 c.hm j) % 9 = 4 ∨ c.x (nextIdxW42 c.hm j) % 9 = 5 ∨
        c.x (nextIdxW42 c.hm j) % 9 = 7 ∨ c.x (nextIdxW42 c.hm j) % 9 = 8 := by omega
    have hd6 : c.d j % 6 = 0 ∨ c.d j % 6 = 1 ∨ c.d j % 6 = 2 ∨
        c.d j % 6 = 3 ∨ c.d j % 6 = 4 ∨ c.d j % 6 = 5 := by omega
    have hmap : (c.x (nextIdxW42 c.hm j) % 9 = 2 → c.d j % 6 = 2) ∧
        (c.x (nextIdxW42 c.hm j) % 9 = 1 → c.d j % 6 = 3) ∧
        (c.x (nextIdxW42 c.hm j) % 9 = 5 → c.d j % 6 = 4) ∧
        (c.x (nextIdxW42 c.hm j) % 9 = 7 → c.d j % 6 = 5) ∧
        (c.x (nextIdxW42 c.hm j) % 9 = 8 → c.d j % 6 = 0) := by
      refine ⟨fun hr => ?_, fun hr => ?_, fun hr => ?_, fun hr => ?_, fun hr => ?_⟩ <;>
        (rw [hr] at h0; rcases hd6 with h | h | h | h | h | h <;> rw [h] at h0 <;> omega)
    refine ⟨fun hne => ?_, fun hs => ?_, fun hs => ?_, fun hs => ?_, fun hs => ?_⟩
    · rcases hx9 with h | h | h | h | h | h
      · have := hmap.2.1 h; omega
      · have := hmap.1 h; omega
      · exact absurd h hne
      · have := hmap.2.2.1 h; omega
      · have := hmap.2.2.2.1 h; omega
      · have := hmap.2.2.2.2 h; omega
    · rcases hs with h | h | h | h
      · have := hmap.2.1 h; omega
      · have := hmap.2.2.1 h; omega
      · have := hmap.2.2.2.1 h; omega
      · have := hmap.2.2.2.2 h; omega
    · rcases hs with h | h | h
      · have := hmap.2.2.1 h; omega
      · have := hmap.2.2.2.1 h; omega
      · have := hmap.2.2.2.2 h; omega
    · rcases hs with h | h
      · have := hmap.2.2.2.1 h; omega
      · have := hmap.2.2.2.2 h; omega
    · have := hmap.2.2.2.2 hs; omega
  have hmg2a :
      ((∀ j : Fin m, c.x j % 9 ≠ 4) → ∃ j : Fin m, 4 ≤ c.a j) ∧
      ((∀ j : Fin m, c.x j % 9 = 1 ∨ c.x j % 9 = 5 ∨ c.x j % 9 = 7 ∨ c.x j % 9 = 8) → ∃ j : Fin m, 6 ≤ c.a j) ∧
      ((∀ j : Fin m, c.x j % 9 = 5 ∨ c.x j % 9 = 7 ∨ c.x j % 9 = 8) → ∃ j : Fin m, 7 ≤ c.a j) ∧
      ((∀ j : Fin m, c.x j % 9 = 7 ∨ c.x j % 9 = 8) → ∃ j : Fin m, 9 ≤ c.a j) ∧
      ((∀ j : Fin m, c.x j % 9 = 8) → ∃ j : Fin m, 11 ≤ c.a j) ∧
      ((∀ j : Fin m, c.x j % 16 = 7) → ∃ j : Fin m, c.x j % 27 = 13 ∧ c.x j % 432 = 391) := by
    have hstep_desc : ∀ (j : Fin m), c.x j ≤ c.x (nextIdxW42 c.hm j) →
        5 * c.d j ≤ 3 * c.a j ∧ 2 ≤ c.a j := by
      intro j hj
      have h1 : 5 * c.d j ≤ 3 * c.a j := by
        by_contra hgt; exact absurd hj (not_le.mpr (universal_strict_descent_lin_w42 c j (by omega)))
      have := c.hd_pos j
      exact ⟨h1, by omega⟩
    refine ⟨fun hall => ?_, fun hall => ?_, fun hall => ?_, fun hall => ?_, fun hall => ?_, fun hall => ?_⟩
    · obtain ⟨j, hj⟩ := circuit_exists_non_descent_w42 c
      obtain ⟨h5, ha2⟩ := hstep_desc j hj
      have := (hd_mod9 j ha2).1 (hall _)
      exact ⟨j, by omega⟩
    · obtain ⟨j, hj⟩ := circuit_exists_non_descent_w42 c
      obtain ⟨h5, ha2⟩ := hstep_desc j hj
      have hd3 := (hd_mod9 j ha2).2.1 (hall _)
      by_cases ha5 : c.a j = 5
      · exfalso
        have hx31 : 31 ≤ c.x j := by
          have := Nat.le_of_dvd (by omega) (c.hx_val j).1
          rw [ha5] at this; norm_num at this; omega
        have hst := c.hstep j
        change c.x (nextIdxW42 c.hm j) * 2 ^ (c.a j + c.d j) =
            3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j)) at hst
        have h256 : 256 ≤ 2 ^ (c.a j + c.d j) :=
          le_trans (by decide : 256 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by omega))
        have hmul : c.x (nextIdxW42 c.hm j) * 256 ≤ 3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j)) := by
          rw [← hst]; exact Nat.mul_le_mul_left _ h256
        rw [ha5] at hmul; norm_num at hmul; omega
      · exact ⟨j, by omega⟩
    · obtain ⟨j, hj⟩ := circuit_exists_non_descent_w42 c
      obtain ⟨h5, ha2⟩ := hstep_desc j hj
      have := (hd_mod9 j ha2).2.2.1 (hall _)
      exact ⟨j, by omega⟩
    · obtain ⟨j, hj⟩ := circuit_exists_non_descent_w42 c
      obtain ⟨h5, ha2⟩ := hstep_desc j hj
      have := (hd_mod9 j ha2).2.2.2.1 (hall _)
      exact ⟨j, by omega⟩
    · obtain ⟨j, hj⟩ := circuit_exists_non_descent_w42 c
      obtain ⟨h5, ha2⟩ := hstep_desc j hj
      have hd6 := (hd_mod9 j ha2).2.2.2.2 (hall _)
      by_cases ha10 : c.a j = 10
      · exfalso
        have hx1023 : 1023 ≤ c.x j := by
          have := Nat.le_of_dvd (by omega) (c.hx_val j).1
          rw [ha10] at this; norm_num at this; omega
        have hst := c.hstep j
        change c.x (nextIdxW42 c.hm j) * 2 ^ (c.a j + c.d j) =
            3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j)) at hst
        have h65536 : 65536 ≤ 2 ^ (c.a j + c.d j) :=
          le_trans (by decide : 65536 ≤ 2 ^ 16) (Nat.pow_le_pow_right (by decide) (by omega))
        have hmul : c.x (nextIdxW42 c.hm j) * 65536 ≤ 3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j)) := by
          rw [← hst]; exact Nat.mul_le_mul_left _ h65536
        rw [ha10] at hmul; norm_num at hmul; omega
      · exact ⟨j, by omega⟩
    · obtain ⟨j, hj⟩ := circuit_exists_non_descent_w42 c
      have h16 := hall j
      have ha3 : c.a j = 3 := by
        have hval := c.hx_val j
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hval.2 (dvd_trans (Nat.pow_dvd_pow 2 (by omega : c.a j + 1 ≤ 3)) (Nat.dvd_of_mod_eq_zero (by omega : (c.x j + 1) % 8 = 0)))
        · have h16d : 16 ∣ c.x j + 1 := dvd_trans (Nat.pow_dvd_pow 2 (by omega : 4 ≤ c.a j)) hval.1
          omega
      obtain ⟨h5, _⟩ := hstep_desc j hj
      have hd1 : c.d j = 1 := by have := c.hd_pos j; omega
      have h27 : 27 ∣ 2 * c.x (nextIdxW42 c.hm j) + 1 := by
        have h1 := (valley_carry_exact_w42 c j).2.2
        rw [ha3, hd1, pow_one] at h1
        exact ⟨valleyOddQuotW42 c j, by simpa using h1⟩
      have hmod27 : c.x (nextIdxW42 c.hm j) % 27 = 13 := by
        have h0 : (2 * c.x (nextIdxW42 c.hm j) + 1) % 27 = 0 := Nat.mod_eq_zero_of_dvd h27
        omega
      have hmod16 := hall (nextIdxW42 c.hm j)
      exact ⟨nextIdxW42 c.hm j, hmod27, by omega⟩
  exact ⟨fun r j δ hr hra hδl hδu hδd => mod_three_pow_carry_lock_w42 c j hr hra hδl hδu hδd,
    hlevel, hneg1, hpm1, hmod27, hmg2a⟩

-- ============================================================================
-- §2. HEADLINE THEOREM 2: UNIVERSAL `2^s`-th, `3^s`-th, & EVEN/ODD `k`-th POWER
--     `m`-CIRCUIT DICHOTOMY (`∀ k ≥ 1`, SHARP EXPONENTIAL `3^s` TOWER!)
-- ============================================================================

/-- Exponential lower bound `(2^a - 1)^k > 3^a - 2^a` for all `k ≥ 3` and `a ≥ 2`. -/
private lemma two_pow_sub_one_pow_gt_w42 {a k : ℕ} (ha : 2 ≤ a) (hk : 3 ≤ k) :
    3 ^ a - 2 ^ a < (2 ^ a - 1) ^ k := by
  have hsq : 3 ^ a - 2 ^ a < (2 ^ a - 1) ^ 2 := by
    induction a with
    | zero => omega
    | succ n ih =>
        by_cases hn1 : n = 1
        · subst hn1; decide
        · have hn2 : 2 ≤ n := by omega
          have h3gt : ∀ m : ℕ, 3 ≤ m → 3 ^ m < (2 ^ m - 1) ^ 2 := by
            intro m
            induction m with
            | zero => intro h; omega
            | succ r ihr =>
                intro hr
                by_cases hr2 : r = 2
                · subst hr2; decide
                · have hprev := ihr (by omega)
                  have h2r : 8 ≤ 2 ^ r := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
                  have hsq_step : 3 * (2 ^ r - 1) ^ 2 < (2 ^ (r + 1) - 1) ^ 2 := by
                    have h2s : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ]; ring
                    rw [h2s]
                    have hZ : (3 * ((2 ^ r - 1) ^ 2 : ℕ) : ℤ) < ((2 * 2 ^ r - 1) ^ 2 : ℕ) := by
                      have h1 : 1 ≤ 2 ^ r := by omega
                      have h2 : 1 ≤ 2 * 2 ^ r := by omega
                      rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_sub h1, Nat.cast_sub h2]
                      push_cast
                      have h2z : (8 : ℤ) ≤ (2 : ℤ) ^ r := by exact_mod_cast h2r
                      nlinarith
                    exact_mod_cast hZ
                  rw [pow_succ, mul_comm]
                  exact lt_trans (Nat.mul_lt_mul_of_pos_left hprev (by decide)) hsq_step
          have hge3 : 3 ≤ n + 1 := by omega
          have h3 := h3gt (n + 1) hge3
          have hsub : 3 ^ (n + 1) - 2 ^ (n + 1) ≤ 3 ^ (n + 1) := Nat.sub_le _ _
          omega
  have hbase : 1 ≤ 2 ^ a - 1 := by
    have : 4 ≤ 2 ^ a := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) ha)
    omega
  exact lt_of_lt_of_le hsq (Nat.pow_le_pow_right hbase (by omega))

/-- **Headline Theorem 2 (Universal `2^s`-th, `3^s`-th, & Even/Odd `k`-th Power Dichotomy, `∀ k ≥ 1`)**:
1. **Universal `2`-adic LTE (`∀ s ≥ 1`)**: for every odd `y`, `2 ^ (s + 2) ∣ y ^ (2 ^ s) - 1`.
2. **Even `k` (`2 ∣ k`, covering squares, 4th, 6th, 8th, `2^s`-th powers)**:
   - Local rigidity: `c.x j = y ^ k → c.a j = 1 ∧ c.d j = 1 ∧ c.x (next j) < c.x j`;
   - **100% Global Annihilation**: `¬ ∀ j, ∃ y, c.x j = y ^ k`!
3. **Odd `k` (`k % 2 = 1`, covering cubes, 5th, 7th, 9th, `p`-th powers)**:
   - Exact `2`-adic valuation preservation: `c.x j = y ^ k → 2 ^ (c.a j) ∣ y + 1 ∧ ¬ 2 ^ (c.a j + 1) ∣ y + 1`;
   - Exponential size floor (`3 ≤ k`): `(2 ^ (c.a j) - 1) ^ k ≤ c.x j ∧ 3 ^ (c.a j) - 2 ^ (c.a j) < c.x j`;
   - Sharp zero-loss strict descent (`3 ≤ k`): `3 ^ (c.a j) < 2 ^ (c.a j + c.d j) → c.x (next j) < c.x j`
     (in particular `3 * c.a j ≤ 5 * c.d j → c.x (next j) < c.x j`)!
4. **Universal `3^s ∣ k` Exponential Tower (`∀ s ≥ 1, ∀ k` with `3^s ∣ k`)**:
   - Local carry-lock: `c.x (next j) = y ^ k ∧ s + 1 ≤ c.a j → 3 ^ s ∣ c.d j ∧ 3 ^ s ≤ c.d j`;
   - Sharp exponential global exclusion: `(∀ j, ∃ y, c.x j = y ^ k) → ∃ j, 5 * 3 ^ s < 3 * c.a j`
     (`s = 1 ⇒ a_j ≥ 6`, `s = 2 ⇒ a_j ≥ 16`, `s = 3 ⇒ a_j ≥ 46`, ...)! -/
theorem universal_zero_census_all_kth_power_two_adic_dichotomy_and_three_pow_s_tower :
    (∀ s : ℕ, 1 ≤ s → ∀ y : ℕ, y % 2 = 1 → 2 ^ (s + 2) ∣ y ^ (2 ^ s) - 1) ∧
    (∀ {m : ℕ} (c : MCircuitW42 m),
      (∀ (k : ℕ), 2 ≤ k → 2 ∣ k →
        (∀ (j : Fin m) (y : ℕ), c.x j = y ^ k → c.a j = 1 ∧ c.d j = 1 ∧ c.x (nextIdxW42 c.hm j) < c.x j) ∧
        ¬ ∀ j : Fin m, ∃ y : ℕ, c.x j = y ^ k) ∧
      (∀ (k : ℕ), k % 2 = 1 →
        (∀ (j : Fin m) (y : ℕ), c.x j = y ^ k → 2 ^ (c.a j) ∣ y + 1 ∧ ¬ 2 ^ (c.a j + 1) ∣ y + 1) ∧
        (3 ≤ k → ∀ (j : Fin m) (y : ℕ), c.x j = y ^ k →
          (2 ^ (c.a j) - 1) ^ k ≤ c.x j ∧ 3 ^ (c.a j) - 2 ^ (c.a j) < c.x j ∧
          (3 ^ (c.a j) < 2 ^ (c.a j + c.d j) → c.x (nextIdxW42 c.hm j) < c.x j) ∧
          (3 * c.a j ≤ 5 * c.d j → c.x (nextIdxW42 c.hm j) < c.x j))) ∧
      (∀ (s k : ℕ), 1 ≤ s → 3 ^ s ∣ k →
        (∀ (j : Fin m) (y : ℕ), c.x (nextIdxW42 c.hm j) = y ^ k → s + 1 ≤ c.a j →
          3 ^ s ∣ c.d j ∧ 3 ^ s ≤ c.d j) ∧
        ((∀ j : Fin m, ∃ y : ℕ, c.x j = y ^ k) → ∃ j : Fin m, 5 * 3 ^ s < 3 * c.a j) ∧
        (2 * 3 ^ s ∣ k → ∀ (j : Fin m) (y : ℕ), c.x (nextIdxW42 c.hm j) = y ^ k → s + 1 ≤ c.a j →
          c.d j % (2 * 3 ^ s) = 3 ^ s))) := by
  refine ⟨two_adic_lte_odd_base_w42, fun {m} c => ?_⟩
  -- Part 2: Even k
  have heven : ∀ (k : ℕ), 2 ≤ k → 2 ∣ k →
      (∀ (j : Fin m) (y : ℕ), c.x j = y ^ k → c.a j = 1 ∧ c.d j = 1 ∧ c.x (nextIdxW42 c.hm j) < c.x j) ∧
      ¬ ∀ j : Fin m, ∃ y : ℕ, c.x j = y ^ k := by
    intro k hk2 h2k
    obtain ⟨t, rfl⟩ := h2k
    have ht1 : 1 ≤ t := by omega
    have hloc : ∀ (j : Fin m) (y : ℕ), c.x j = y ^ (2 * t) →
        c.a j = 1 ∧ c.d j = 1 ∧ c.x (nextIdxW42 c.hm j) < c.x j := by
      intro j y hxy
      set z := y ^ t
      have hsq : c.x j = z ^ 2 := by rw [hxy, mul_comm 2 t, pow_mul]
      have hz_odd : z % 2 = 1 := by
        by_contra h
        have h2z : z % 2 = 0 := by omega
        have hx0 : c.x j % 2 = 0 := by rw [hsq, sq, Nat.mul_mod, h2z]
        have := c.hx_odd j; omega
      have h8 : 8 ∣ z ^ 2 - 1 := by simpa using two_adic_lte_odd_base_w42 1 (le_refl 1) z hz_odd
      have h1 : 1 ≤ z ^ 2 := by rw [← hsq]; have := c.hx_ge3 j; omega
      have hmod8 : c.x j % 8 = 1 := by
        rw [hsq]; have h0 : (z ^ 2 - 1) % 8 = 0 := Nat.mod_eq_zero_of_dvd h8; omega
      have ha1 : c.a j = 1 := by
        have hval := c.hx_val j
        have ha_pos := c.ha_pos j
        by_contra hne
        have h4 : 4 ∣ c.x j + 1 := dvd_trans (Nat.pow_dvd_pow 2 (by omega : 2 ≤ c.a j)) hval.1
        omega
      have hexact := valley_carry_exact_w42 c j
      have hu_mod4 : valleyOddQuotW42 c j % 4 = 1 := by
        have hm := hexact.1
        rw [ha1] at hm
        omega
      have hd1 : c.d j = 1 := by
        have hcar := hexact.2.2
        rw [ha1] at hcar
        have hmod4 : (2 ^ (c.d j) * c.x (nextIdxW42 c.hm j) + 1) % 4 = 3 := by
          rw [hcar, pow_one, Nat.mul_mod, hu_mod4]
        by_contra hne
        have hd2 : 2 ≤ c.d j := by have := c.hd_pos j; omega
        have h4d : 4 ∣ 2 ^ (c.d j) := Nat.pow_dvd_pow 2 hd2
        have h0 : (2 ^ (c.d j) * c.x (nextIdxW42 c.hm j)) % 4 = 0 :=
          Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h4d _)
        omega
      refine ⟨ha1, hd1, universal_strict_descent_lin_w42 c j (by omega)⟩
    refine ⟨hloc, fun hall => ?_⟩
    obtain ⟨j, hj⟩ := circuit_exists_non_descent_w42 c
    obtain ⟨y, hy⟩ := hall j
    exact absurd hj (not_le.mpr (hloc j y hy).2.2)
  -- Part 3: Odd k
  have hodd : ∀ (k : ℕ), k % 2 = 1 →
      (∀ (j : Fin m) (y : ℕ), c.x j = y ^ k → 2 ^ (c.a j) ∣ y + 1 ∧ ¬ 2 ^ (c.a j + 1) ∣ y + 1) ∧
      (3 ≤ k → ∀ (j : Fin m) (y : ℕ), c.x j = y ^ k →
        (2 ^ (c.a j) - 1) ^ k ≤ c.x j ∧ 3 ^ (c.a j) - 2 ^ (c.a j) < c.x j ∧
        (3 ^ (c.a j) < 2 ^ (c.a j + c.d j) → c.x (nextIdxW42 c.hm j) < c.x j) ∧
        (3 * c.a j ≤ 5 * c.d j → c.x (nextIdxW42 c.hm j) < c.x j)) := by
    intro k hk_odd
    have hval_pres : ∀ (j : Fin m) (y : ℕ), c.x j = y ^ k →
        2 ^ (c.a j) ∣ y + 1 ∧ ¬ 2 ^ (c.a j + 1) ∣ y + 1 := by
      intro j y hxy
      have hy_odd : y % 2 = 1 := by
        by_contra h
        have h2y : y % 2 = 0 := by omega
        have hk1 : 1 ≤ k := by omega
        have hx0 : c.x j % 2 = 0 := by
          rw [hxy, Nat.pow_mod, h2y, zero_pow (by omega)]; rfl
        have := c.hx_odd j; omega
      have hfac := alt_cyclotomic_exact_w42 (z := y) hk_odd
      have hcop : ∀ e : ℕ, Nat.Coprime (2 ^ e) (altCyclotomicW42 k y) := fun e => by
        apply Nat.Coprime.pow_left
        rw [Nat.Prime.coprime_iff_not_dvd (by decide)]
        have := hfac.2.2 hy_odd; omega
      have hv := c.hx_val j
      rw [hxy, ← hfac.1] at hv
      refine ⟨(hcop (c.a j)).dvd_of_dvd_mul_right hv.1, fun hbad => hv.2 (dvd_mul_of_dvd_left hbad _)⟩
    refine ⟨hval_pres, fun hk3 j y hxy => ?_⟩
    have hv := (hval_pres j y hxy).1
    have h2le : 2 ^ (c.a j) ≤ y + 1 := Nat.le_of_dvd (by omega) hv
    have hfloor : (2 ^ (c.a j) - 1) ^ k ≤ c.x j := by
      rw [hxy]; exact Nat.pow_le_pow_left (by omega) k
    have hx_big : 3 ^ (c.a j) - 2 ^ (c.a j) < c.x j := by
      by_cases ha1 : c.a j = 1
      · rw [ha1]; have := c.hx_ge3 j; omega
      · have ha2 : 2 ≤ c.a j := by have := c.ha_pos j; omega
        exact lt_of_lt_of_le (two_pow_sub_one_pow_gt_w42 ha2 hk3) hfloor
    exact ⟨hfloor, hx_big, sharp_strict_descent_w42 c j hx_big,
      fun hlin => sharp_strict_descent_w42 c j hx_big (three_pow_lt_two_pow_of_lin_w42 (c.ha_pos j) hlin)⟩
  -- Part 4: Universal 3^s ∣ k exponential tower
  have h3s : ∀ (s k : ℕ), 1 ≤ s → 3 ^ s ∣ k →
      (∀ (j : Fin m) (y : ℕ), c.x (nextIdxW42 c.hm j) = y ^ k → s + 1 ≤ c.a j →
        3 ^ s ∣ c.d j ∧ 3 ^ s ≤ c.d j) ∧
      ((∀ j : Fin m, ∃ y : ℕ, c.x j = y ^ k) → ∃ j : Fin m, 5 * 3 ^ s < 3 * c.a j) ∧
      (2 * 3 ^ s ∣ k → ∀ (j : Fin m) (y : ℕ), c.x (nextIdxW42 c.hm j) = y ^ k → s + 1 ≤ c.a j →
        c.d j % (2 * 3 ^ s) = 3 ^ s) := by
    intro s k hs h3sk
    obtain ⟨q, hkq⟩ := h3sk
    have hpm : ∀ (j : Fin m) (y : ℕ), c.x j = y ^ k →
        3 ^ (s + 1) ∣ c.x j - 1 ∨ 3 ^ (s + 1) ∣ c.x j + 1 := by
      intro j y hxy
      have hnd3_x := (valley_not_dvd_three_w42 c j).1
      have h3s_pos : 1 ≤ 3 ^ s := Nat.one_le_pow _ _ (by decide)
      have hk_pos : 1 ≤ k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        rw [hk0, pow_zero] at hxy; have := c.hx_ge3 j; omega
      have hnd3_y : ¬ 3 ∣ y := by
        intro h3y
        exact hnd3_x (by rw [hxy]; exact dvd_trans h3y (dvd_pow_self y (by omega)))
      set z := y ^ q
      have hxz : c.x j = z ^ (3 ^ s) := by rw [hxy, hkq, mul_comm (3 ^ s) q, pow_mul]
      have hnd3_z : ¬ 3 ∣ z := by
        intro h3z
        exact hnd3_x (by rw [hxz]; exact dvd_trans h3z (dvd_pow_self z (by omega)))
      have hz3 : z % 3 = 1 ∨ z % 3 = 2 := by omega
      have hge1 : 1 ≤ c.x j := by have := c.hx_ge3 j; omega
      rcases hz3 with h1 | h2
      · left
        have hz_dvd : ((3 : ℕ) : ℤ) ∣ (z : ℤ) - 1 := ⟨(z / 3 : ℕ), by omega⟩
        have hZ := (odd_prime_lte_lift_w42 (by decide : Nat.Prime 3) (by decide)).1 s (z : ℤ) hz_dvd
        have hcast : ((c.x j - 1 : ℕ) : ℤ) = (z : ℤ) ^ (3 ^ s) - 1 := by
          rw [Nat.cast_sub hge1, hxz]; push_cast; rfl
        rw [← hcast] at hZ
        exact Int.ofNat_dvd.mp hZ
      · right
        have hz_dvd : ((3 : ℕ) : ℤ) ∣ (z : ℤ) + 1 := ⟨(z / 3 + 1 : ℕ), by omega⟩
        have hZ := (odd_prime_lte_lift_w42 (by decide : Nat.Prime 3) (by decide)).2 s (z : ℤ) hz_dvd
        have hcast : ((c.x j + 1 : ℕ) : ℤ) = (z : ℤ) ^ (3 ^ s) + 1 := by rw [hxz]; push_cast; rfl
        rw [← hcast] at hZ
        exact Int.ofNat_dvd.mp hZ
    -- Helper: local carry-lock at any level t ∈ [1, s+1]
    have hloc_t : ∀ (t : ℕ) (j : Fin m) (y : ℕ), 1 ≤ t → t ≤ s + 1 →
        c.x (nextIdxW42 c.hm j) = y ^ k → t ≤ c.a j → 3 ^ (t - 1) ∣ c.d j ∧ 3 ^ (t - 1) ≤ c.d j := by
      intro t j y ht1 hts hxy hta
      have hcarry_Z : ((3 ^ t : ℕ) : ℤ) ∣ ((2 ^ (c.d j) * c.x (nextIdxW42 c.hm j) + 1 : ℕ) : ℤ) := by
        have h1 := (valley_carry_exact_w42 c j).2.2
        exact Int.ofNat_dvd.mpr (dvd_trans (Nat.pow_dvd_pow 3 hta) ⟨valleyOddQuotW42 c j, by rw [← h1]⟩)
      have h4d_Z : ((3 ^ t : ℕ) : ℤ) ∣ (2 : ℤ) ^ (2 * c.d j) - 1 := by
        rcases hpm (nextIdxW42 c.hm j) y hxy with hm | hp
        · have hm' : ((3 ^ t : ℕ) : ℤ) ∣ (c.x (nextIdxW42 c.hm j) : ℤ) - 1 := by
            have h1 := dvd_trans (Nat.pow_dvd_pow 3 hts) hm
            have hge1 : 1 ≤ c.x (nextIdxW42 c.hm j) := by have := c.hx_ge3 (nextIdxW42 c.hm j); omega
            have := Int.ofNat_dvd.mpr h1; rwa [Nat.cast_sub hge1, Nat.cast_one] at this
          have h2p1 : ((3 ^ t : ℕ) : ℤ) ∣ (2 : ℤ) ^ (c.d j) + 1 := by
            have heq : (2 : ℤ) ^ (c.d j) + 1 =
                ((2 ^ (c.d j) * c.x (nextIdxW42 c.hm j) + 1 : ℕ) : ℤ) -
                (2 : ℤ) ^ (c.d j) * ((c.x (nextIdxW42 c.hm j) : ℤ) - 1) := by push_cast; ring
            rw [heq]; exact dvd_sub hcarry_Z (dvd_mul_of_dvd_right hm' _)
          rw [mul_comm 2, pow_mul, show ((2 : ℤ) ^ (c.d j)) ^ 2 - 1 = ((2 : ℤ) ^ (c.d j) - 1) * ((2 : ℤ) ^ (c.d j) + 1) by ring]
          exact dvd_mul_of_dvd_right h2p1 _
        · have hp' : ((3 ^ t : ℕ) : ℤ) ∣ (c.x (nextIdxW42 c.hm j) : ℤ) + 1 := by
            exact_mod_cast dvd_trans (Nat.pow_dvd_pow 3 hts) hp
          have h2m1 : ((3 ^ t : ℕ) : ℤ) ∣ (2 : ℤ) ^ (c.d j) - 1 := by
            have heq : (2 : ℤ) ^ (c.d j) - 1 =
                (2 : ℤ) ^ (c.d j) * ((c.x (nextIdxW42 c.hm j) : ℤ) + 1) -
                ((2 ^ (c.d j) * c.x (nextIdxW42 c.hm j) + 1 : ℕ) : ℤ) := by push_cast; ring
            rw [heq]; exact dvd_sub (dvd_mul_of_dvd_right hp' _) hcarry_Z
          rw [mul_comm 2, pow_mul, show ((2 : ℤ) ^ (c.d j)) ^ 2 - 1 = ((2 : ℤ) ^ (c.d j) - 1) * ((2 : ℤ) ^ (c.d j) + 1) by ring]
          exact dvd_mul_of_dvd_left h2m1 _
      have h4d_nat : 3 ^ t ∣ 4 ^ (c.d j) - 1 := by
        have hle : 1 ≤ 4 ^ (c.d j) := Nat.one_le_pow _ _ (by decide)
        have hcast : ((4 ^ (c.d j) - 1 : ℕ) : ℤ) = (2 : ℤ) ^ (2 * c.d j) - 1 := by
          rw [Nat.cast_sub hle]; push_cast; rw [pow_mul]; norm_num
        rw [← hcast] at h4d_Z
        exact Int.ofNat_dvd.mp h4d_Z
      have hiff := odd_prime_lte_iff_w42 (by decide : Nat.Prime 3) (by decide) (A := 4)
        (by decide) (by decide) (by decide) (s := t - 1) (c.hd_pos j)
      rw [show t - 1 + 1 = t by omega] at hiff
      have h3d := hiff.mp h4d_nat
      exact ⟨h3d, Nat.le_of_dvd (by have := c.hd_pos j; omega) h3d⟩
    refine ⟨fun j y hxy ha => by simpa using hloc_t (s + 1) j y (by omega) (le_refl _) hxy ha, ?_, ?_⟩
    · intro hall
      by_cases hk_even : 2 ∣ k
      · exfalso
        have hk2 : 2 ≤ k := by
          by_contra hlt
          have hk0 : k = 0 := by omega
          have hm := c.hm
          obtain ⟨y, hy⟩ := hall ⟨0, by omega⟩
          rw [hk0, pow_zero] at hy; have := c.hx_ge3 ⟨0, by omega⟩; omega
        exact (heven k hk2 hk_even).2 hall
      · have hk_odd : k % 2 = 1 := by omega
        have hk3 : 3 ≤ k := by
          have h3s3 : 3 ≤ 3 ^ s := le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) hs)
          exact le_trans h3s3 (Nat.le_of_dvd (by omega) ⟨q, hkq⟩)
        obtain ⟨j, hj⟩ := circuit_exists_non_descent_w42 c
        obtain ⟨y, hy⟩ := hall j
        obtain ⟨y', hy'⟩ := hall (nextIdxW42 c.hm j)
        have hsharp := (hodd k hk_odd).2 hk3 j y hy
        have hnot_lin : 5 * c.d j < 3 * c.a j := by
          by_contra hle
          exact absurd hj (not_le.mpr (hsharp.2.2.2 (by omega)))
        have ha2 : 2 ≤ c.a j := by have := c.ha_pos j; have := c.hd_pos j; omega
        by_cases has : s + 1 ≤ c.a j
        · have hd := (hloc_t (s + 1) j y' (by omega) (le_refl _) hy' has).2
          simp only [Nat.add_sub_cancel] at hd
          exact ⟨j, by omega⟩
        · exfalso
          have hd := (hloc_t (c.a j) j y' (by omega) (by omega) hy' (le_refl _)).2
          have hpow_ge : ∀ n : ℕ, 2 ≤ n → 3 * n ≤ 5 * 3 ^ (n - 1) := by
            intro n
            induction n with
            | zero => intro h; omega
            | succ r ih =>
                intro hr
                by_cases hr1 : r = 1
                · subst hr1; decide
                · have hr2 := ih (by omega)
                  have h3p : 3 ^ r = 3 * 3 ^ (r - 1) := by
                    conv_lhs => rw [show r = (r - 1) + 1 by omega]
                    rw [pow_succ]; ring
                  simp only [Nat.add_sub_cancel]
                  rw [h3p]; omega
          have := hpow_ge (c.a j) ha2
          omega
    · -- Exact [MG2A] 2 * 3^s ∣ k carry-lock: d_j % (2 * 3^s) = 3^s!
      intro h23s j y hxy ha
      obtain ⟨u, hu⟩ := h23s
      have hnd3_x := (valley_not_dvd_three_w42 c (nextIdxW42 c.hm j)).1
      have hk_pos : 1 ≤ k := by
        by_contra h0; have hk0 : k = 0 := by omega
        rw [hk0, pow_zero] at hxy; have := c.hx_ge3 (nextIdxW42 c.hm j); omega
      have hnd3_y : ¬ 3 ∣ y := fun h3y =>
        hnd3_x (by rw [hxy]; exact dvd_trans h3y (dvd_pow_self y (by omega)))
      have hy2 : ((3 : ℕ) : ℤ) ∣ (y : ℤ) ^ 2 - 1 := by
        have hy3 : y % 3 = 1 ∨ y % 3 = 2 := by omega
        have hy1 : 1 ≤ y := by omega
        have h1 : 1 ≤ y ^ 2 := Nat.one_le_pow _ _ hy1
        have hnat : 3 ∣ y ^ 2 - 1 := Nat.dvd_of_mod_eq_zero (by
          have : y ^ 2 % 3 = 1 := by rw [sq, Nat.mul_mod]; rcases hy3 with h | h <;> rw [h]
          omega)
        have := Int.ofNat_dvd.mpr hnat
        rwa [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one] at this
      have hyk_m1 : ((3 ^ (s + 1) : ℕ) : ℤ) ∣ (c.x (nextIdxW42 c.hm j) : ℤ) - 1 := by
        have h1 := (odd_prime_lte_lift_w42 (by decide : Nat.Prime 3) (by decide)).1 s ((y : ℤ) ^ 2) hy2
        have hpow : (c.x (nextIdxW42 c.hm j) : ℤ) = (((y : ℤ) ^ 2) ^ (3 ^ s)) ^ u := by
          rw [hxy, hu]; push_cast; rw [← pow_mul, ← pow_mul]; congr 1; ring
        rw [hpow, geom_sum_sub_one_int_w42]
        exact dvd_mul_of_dvd_left h1 _
      have h2p1 : 3 ^ (s + 1) ∣ 2 ^ (3 ^ s) + 1 := by
        simpa using (two_pow_order_mod_three_pow_w42 (r := s + 1) (by omega)).2
      have hδd : 3 ^ (s + 1) ∣ 2 ^ (3 ^ s) * c.x (nextIdxW42 c.hm j) + 1 := by
        have hZ : ((3 ^ (s + 1) : ℕ) : ℤ) ∣ ((2 ^ (3 ^ s) * c.x (nextIdxW42 c.hm j) + 1 : ℕ) : ℤ) := by
          have h2p1_Z : ((3 ^ (s + 1) : ℕ) : ℤ) ∣ (2 : ℤ) ^ (3 ^ s) + 1 := by exact_mod_cast h2p1
          have heq : ((2 ^ (3 ^ s) * c.x (nextIdxW42 c.hm j) + 1 : ℕ) : ℤ) =
              (2 : ℤ) ^ (3 ^ s) * ((c.x (nextIdxW42 c.hm j) : ℤ) - 1) + ((2 : ℤ) ^ (3 ^ s) + 1) := by
            push_cast; ring
          rw [heq]; exact dvd_add (dvd_mul_of_dvd_right hyk_m1 _) h2p1_Z
        exact Int.ofNat_dvd.mp hZ
      have h3sp : 1 ≤ 3 ^ s := Nat.one_le_pow _ _ (by decide)
      have hl := mod_three_pow_carry_lock_w42 c j (r := s + 1) (δ := 3 ^ s)
        (by omega) ha h3sp (by simp) hδd
      simp only [Nat.add_sub_cancel] at hl
      obtain ⟨w, hw⟩ := hl.2
      have hdj : c.d j = 2 * 3 ^ s * w + 3 ^ s := by omega
      rw [hdj, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  exact ⟨heven, hodd, h3s⟩

-- ============================================================================
-- §3. HEADLINE THEOREM 3: UNIVERSAL ARBITRARY ODD-PRIME `p ∣ k` CYCLOTOMIC
--     & NON-WIEFERICH `p^s`-ADIC `m`-CIRCUIT CARRY-LOCKS (`∀ odd prime p`)
-- ============================================================================

/-- Every odd prime `p` and odd `z ≥ 3` yield `p < Φ_p(-z)`, `¬ p^2 ∣ Φ_p(-z)`,
and every prime `q ∣ Φ_p(-z)` satisfies `q = p ∨ q % (2 * p) = 1`! -/
private lemma alt_cyclotomic_prime_structure_w42 {p z : ℕ} (hp : Nat.Prime p) (hp_odd : p % 2 = 1)
    (hz3 : 3 ≤ z) (hz_odd : z % 2 = 1) :
    p < altCyclotomicW42 p z ∧
    ¬ p ^ 2 ∣ altCyclotomicW42 p z ∧
    (∀ q : ℕ, Nat.Prime q → q ∣ altCyclotomicW42 p z → q = p ∨ q % (2 * p) = 1) ∧
    (∃ q : ℕ, Nat.Prime q ∧ q ∣ altCyclotomicW42 p z ∧ q % (2 * p) = 1) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hfac := alt_cyclotomic_exact_w42 (z := z) hp_odd
  -- 1. p < altCyclotomicW42 p z (equivalent to p * (z + 1) < z^p + 1)
  have hgt_p : p < altCyclotomicW42 p z := by
    have hmul_lt : (z + 1) * p < (z + 1) * altCyclotomicW42 p z := by
      rw [hfac.1]
      have haux : ∀ n : ℕ, 3 ≤ n → (z + 1) * n ≤ z ^ n := by
        intro n
        induction n with
        | zero => intro h; omega
        | succ r ih =>
            intro hr
            by_cases hr2 : r = 2
            · subst hr2; have hz3_eq : z ^ (2 + 1) = z * z * z := by ring
              nlinarith
            · have hr3 : 3 ≤ r := by omega
              have hprev := ih hr3
              rw [pow_succ]
              have h3z : 3 ≤ z := hz3
              have hzp : (z + 1) * 3 ≤ z ^ r := le_trans (Nat.mul_le_mul_left _ hr3) hprev
              nlinarith
      exact lt_of_le_of_lt (haux p hp3) (Nat.lt_succ_self _)
    exact lt_of_mul_lt_mul_left hmul_lt (Nat.zero_le _)
  -- 2. ¬ p^2 ∣ altCyclotomicW42 p z
  have hndvd_p2 : ¬ p ^ 2 ∣ altCyclotomicW42 p z := by
    intro hp2
    have hp_dvd_phi : p ∣ altCyclotomicW42 p z := dvd_trans ⟨p, sq p⟩ hp2
    have hp_dvd_zp1 : p ∣ z ^ p + 1 := dvd_trans hp_dvd_phi ⟨z + 1, by rw [← hfac.1, mul_comm]⟩
    -- By Fermat's Little Theorem in ZMod p: z^p = z, so z + 1 = 0 in ZMod p, i.e., p ∣ z + 1!
    have hp_dvd_z1 : p ∣ z + 1 := by
      have : Fact p.Prime := ⟨hp⟩
      have hzp_mod : ((z ^ p + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hp_dvd_zp1
      have hflt : (z : ZMod p) ^ p = (z : ZMod p) := ZMod.pow_card (z : ZMod p)
      have hz1_mod : ((z + 1 : ℕ) : ZMod p) = 0 := by
        push_cast at hzp_mod ⊢
        rwa [hflt] at hzp_mod
      exact (ZMod.natCast_eq_zero_iff _ p).mp hz1_mod
    have hw : ((p : ℕ) : ℤ) ∣ (-(z : ℤ)) - 1 := by
      obtain ⟨u, hu⟩ := hp_dvd_z1
      refine ⟨-(u : ℤ), ?_⟩
      have hZ : ((z + 1 : ℕ) : ℤ) = (p : ℤ) * (u : ℤ) := by exact_mod_cast hu
      push_cast at hZ; linarith
    have hmod := geom_sum_mod_p_sq_w42 hp hp_odd hw
    rw [← hfac.2.1, Int.modEq_iff_dvd] at hmod
    have hp2_Z : ((p ^ 2 : ℕ) : ℤ) ∣ ((altCyclotomicW42 p z : ℕ) : ℤ) := by exact_mod_cast hp2
    have hp2_p : ((p ^ 2 : ℕ) : ℤ) ∣ (p : ℤ) := by
      have : (p : ℤ) = ((p : ℤ) - ((altCyclotomicW42 p z : ℕ) : ℤ)) + ((altCyclotomicW42 p z : ℕ) : ℤ) := by ring
      rw [this]; exact dvd_add hmod hp2_Z
    have hnat : p ^ 2 ∣ p := Int.ofNat_dvd.mp hp2_p
    have := Nat.le_of_dvd hp.pos hnat
    nlinarith
  -- 3. Every prime q ∣ altCyclotomicW42 p z satisfies q = p ∨ q % (2*p) = 1
  have hprime_mod : ∀ q : ℕ, Nat.Prime q → q ∣ altCyclotomicW42 p z → q = p ∨ q % (2 * p) = 1 := by
    intro q hq hqdvd
    by_cases hqp : q = p
    · exact Or.inl hqp
    · right
      have hq_odd : q % 2 = 1 := by
        have hphi_odd := hfac.2.2 hz_odd
        by_contra h
        have hq2 : q = 2 := by
          have h2q : 2 ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
          exact ((Nat.dvd_prime hq).mp h2q).resolve_left (by decide) |>.symm
        subst hq2
        omega
      have : Fact q.Prime := ⟨hq⟩
      set a : ZMod q := -(z : ZMod q)
      have ha_pow_p : a ^ p = 1 := by
        have hq_zp1 : q ∣ z ^ p + 1 := dvd_trans hqdvd ⟨z + 1, by rw [← hfac.1, mul_comm]⟩
        have h0 : ((z ^ p + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hq_zp1
        push_cast at h0
        have hodd : Odd p := Nat.odd_iff.mpr hp_odd
        dsimp [a]
        rw [hodd.neg_pow]
        exact neg_eq_iff_add_eq_zero.mpr h0
      have ha_ne0 : a ≠ 0 := by
        intro h0
        rw [h0, zero_pow hp.ne_zero] at ha_pow_p
        exact zero_ne_one ha_pow_p
      have ha_ne1 : a ≠ 1 := by
        intro h1
        have hsum_Z : ((altCyclotomicW42 p z : ℕ) : ZMod q) = ∑ i ∈ Finset.range p, a ^ i := by
          have hcast := congrArg (Int.cast : ℤ → ZMod q) hfac.2.1
          simpa [a] using hcast
        have h0 : ((altCyclotomicW42 p z : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hqdvd
        rw [h0, h1] at hsum_Z
        simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum_Z
        have hqp_dvd : q ∣ p := (ZMod.natCast_eq_zero_iff p q).mp hsum_Z.symm
        exact hqp (((Nat.dvd_prime hp).mp hqp_dvd).resolve_left hq.ne_one)
      have ha_flt : a ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha_ne0
      have ha_gcd : a ^ Nat.gcd p (q - 1) = 1 := pow_gcd_eq_one_w42 a p (q - 1) ha_pow_p ha_flt
      have hp_dvd_qm1 : p ∣ q - 1 := by
        rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left p (q - 1)) with h1 | hp_eq
        · rw [h1, pow_one] at ha_gcd; exact absurd ha_gcd ha_ne1
        · rw [← hp_eq]; exact Nat.gcd_dvd_right p (q - 1)
      have h2p_dvd : 2 * p ∣ q - 1 := by
        have h2_dvd : 2 ∣ q - 1 := Nat.dvd_of_mod_eq_zero (by have := hq.two_le; omega)
        have hcop : Nat.Coprime 2 p := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr (by omega)
        exact hcop.mul_dvd_of_dvd_of_dvd h2_dvd hp_dvd_qm1
      obtain ⟨t, ht⟩ := h2p_dvd
      have hq1 : 1 ≤ q := by have := hq.two_le; omega
      have hq_eq : q = 2 * p * t + 1 := by omega
      rw [hq_eq, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  -- 4. Existence of a prime q ∣ altCyclotomicW42 p z with q % (2*p) = 1
  have hex_q : ∃ q : ℕ, Nat.Prime q ∧ q ∣ altCyclotomicW42 p z ∧ q % (2 * p) = 1 := by
    by_cases hp_dvd : p ∣ altCyclotomicW42 p z
    · obtain ⟨M, hM⟩ := hp_dvd
      have hM1 : 1 < M := by nlinarith
      have hndp_M : ¬ p ∣ M := by
        intro hpM
        obtain ⟨u, hu⟩ := hpM
        exact hndvd_p2 ⟨u, by rw [hM, hu, sq]; ring⟩
      set q := Nat.minFac M
      have hqp : Nat.Prime q := Nat.minFac_prime (by omega)
      have hqM : q ∣ M := Nat.minFac_dvd M
      have hq_phi : q ∣ altCyclotomicW42 p z := dvd_trans hqM ⟨p, by rw [hM, mul_comm]⟩
      have hq_ne : q ≠ p := fun heq => hndp_M (heq ▸ hqM)
      exact ⟨q, hqp, hq_phi, (hprime_mod q hqp hq_phi).resolve_left hq_ne⟩
    · set q := Nat.minFac (altCyclotomicW42 p z)
      have hqp : Nat.Prime q := Nat.minFac_prime (by omega)
      have hq_phi : q ∣ altCyclotomicW42 p z := Nat.minFac_dvd _
      have hq_ne : q ≠ p := fun heq => hp_dvd (heq ▸ hq_phi)
      exact ⟨q, hqp, hq_phi, (hprime_mod q hqp hq_phi).resolve_left hq_ne⟩
  exact ⟨hgt_p, hndvd_p2, hprime_mod, hex_q⟩

/-- **Headline Theorem 3 (Universal Arbitrary Odd-Prime `p ∣ k` Cyclotomic & Non-Wieferich `p^s`-adic Carry-Locks)**:
1. **Universal Cyclotomic Prime Carry-Lock (`∀ odd prime p, ∀ odd k` with `p ∣ k`)**:
   At every valley `j` with `c.x j = y ^ k`, setting `z = y ^ (k / p)`:
   - `∃ q, Nat.Prime q ∧ q % (2 * p) = 1 ∧ q ∣ altCyclotomicW42 p z ∧ q ∣ 2 ^ (c.d j) * c.x (next j) + 1`;
   - For EVERY prime `q ∣ altCyclotomicW42 p z` with `q ≠ p`, we have `q % (2 * p) = 1`, AND whenever
     `c.x (next j) = w ^ p` (in particular `c.x (next j) = y' ^ k`):
     `q ∣ 2 ^ (c.d j * ((q - 1) / p)) - 1`, AND **`¬ q ∣ 2 ^ ((q - 1) / p) - 1 → p ∣ c.d j ∧ p ≤ c.d j`**!
2. **Universal Non-Wieferich `p^s`-adic Carry-Lock (`∀ odd prime p, ∀ s ≥ 1, ∀ odd k` with `p^s ∣ k`)**:
   Whenever `¬ p ^ 2 ∣ 2 ^ (p - 1) - 1`, `c.x j = y ^ k`, `c.x (next j) = y' ^ k`, and `p ∣ y + 1`:
   - **`p ^ s ∣ c.d j ∧ p ^ s ≤ c.d j`** AT EVERY `c.a j ≥ 1` (EVEN `c.a j = 1` — ZERO LOWER BOUND ON `a_j`!!);
   - Global exponential exclusion: if `∀ j, ∃ y, c.x j = y ^ k ∧ p ∣ y + 1`, then **`∃ j, 5 * p ^ s < 3 * c.a j`**!
3. **Explicit Non-Wieferich Instantiation for All First 10 Odd Primes `p ∈ {3, 5, 7, 11, 13, 17, 19, 23, 29, 31}`**! -/
theorem universal_zero_census_arbitrary_odd_prime_cyclotomic_and_non_wieferich_carry_locks :
    (∀ {m : ℕ} (c : MCircuitW42 m) {p k : ℕ}, Nat.Prime p → p % 2 = 1 → k % 2 = 1 → p ∣ k →
      ∀ (j : Fin m) (y : ℕ), c.x j = y ^ k →
        (∃ q : ℕ, Nat.Prime q ∧ q % (2 * p) = 1 ∧
          q ∣ altCyclotomicW42 p (y ^ (k / p)) ∧ q ∣ 2 ^ (c.d j) * c.x (nextIdxW42 c.hm j) + 1) ∧
        (∀ q : ℕ, Nat.Prime q → q ≠ p → q ∣ altCyclotomicW42 p (y ^ (k / p)) →
          q % (2 * p) = 1 ∧
          ∀ w : ℕ, c.x (nextIdxW42 c.hm j) = w ^ p →
            q ∣ 2 ^ (c.d j * ((q - 1) / p)) - 1 ∧
            (¬ q ∣ 2 ^ ((q - 1) / p) - 1 → p ∣ c.d j ∧ p ≤ c.d j))) ∧
    (∀ {m : ℕ} (c : MCircuitW42 m) {p s k : ℕ}, Nat.Prime p → p % 2 = 1 →
      ¬ p ^ 2 ∣ 2 ^ (p - 1) - 1 → 1 ≤ s → k % 2 = 1 → p ^ s ∣ k →
      (∀ (j : Fin m) (y y' : ℕ), c.x j = y ^ k → c.x (nextIdxW42 c.hm j) = y' ^ k → p ∣ y + 1 →
        p ^ s ∣ c.d j ∧ p ^ s ≤ c.d j) ∧
      ((∀ j : Fin m, ∃ y : ℕ, c.x j = y ^ k ∧ p ∣ y + 1) → ∃ j : Fin m, 5 * p ^ s < 3 * c.a j)) ∧
    (∀ p ∈ ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ),
      Nat.Prime p ∧ p % 2 = 1 ∧ ¬ p ^ 2 ∣ 2 ^ (p - 1) - 1) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Cyclotomic Prime Carry-Lock
    intro m c p k hp hp_odd hk_odd hpk j y hxy
    set z := y ^ (k / p)
    have hxz : c.x j = z ^ p := by
      rw [hxy, ← pow_mul, Nat.div_mul_cancel hpk]
    have hz_odd : z % 2 = 1 := by
      by_contra h
      have h2z : z % 2 = 0 := by omega
      have hx0 : c.x j % 2 = 0 := by rw [hxz, Nat.pow_mod, h2z, zero_pow hp.ne_zero]; rfl
      have := c.hx_odd j; omega
    have hz3 : 3 ≤ z := by
      by_contra hlt
      have : z = 1 := by omega
      rw [this, one_pow] at hxz
      have := c.hx_ge3 j; omega
    have hphi_struct := alt_cyclotomic_prime_structure_w42 hp hp_odd hz3 hz_odd
    have hphi_fac := alt_cyclotomic_exact_w42 (z := z) hp_odd
    -- Show altCyclotomicW42 p z ∣ valleyOddQuotW42 c j ∣ 2^(c.d j) * x_{j+1} + 1
    have hphi_dvd_step : altCyclotomicW42 p z ∣ 2 ^ (c.d j) * c.x (nextIdxW42 c.hm j) + 1 := by
      have hexact := valley_carry_exact_w42 c j
      have hphi_dvd_x1 : altCyclotomicW42 p z ∣ 2 ^ (c.a j) * valleyOddQuotW42 c j := by
        rw [hexact.1, hxz, ← hphi_fac.1]; exact dvd_mul_left _ _
      have hcop : Nat.Coprime (altCyclotomicW42 p z) (2 ^ (c.a j)) := by
        apply Nat.Coprime.pow_right
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (by decide)]
        have := hphi_fac.2.2 hz_odd; omega
      have hphi_u : altCyclotomicW42 p z ∣ valleyOddQuotW42 c j := hcop.dvd_of_dvd_mul_left hphi_dvd_x1
      rw [hexact.2.2]
      exact dvd_mul_of_dvd_right hphi_u _
    refine ⟨?_, ?_⟩
    · obtain ⟨q, hqp, hqphi, hqmod⟩ := hphi_struct.2.2.2
      exact ⟨q, hqp, hqmod, hqphi, dvd_trans hqphi hphi_dvd_step⟩
    · intro q hq hqne hqphi
      have hqmod : q % (2 * p) = 1 := (hphi_struct.2.2.1 q hq hqphi).resolve_left hqne
      refine ⟨hqmod, fun w hxnext => ?_⟩
      have hq_step : q ∣ 2 ^ (c.d j) * w ^ p + 1 := by
        rw [← hxnext]; exact dvd_trans hqphi hphi_dvd_step
      have : Fact q.Prime := ⟨hq⟩
      have hdm : 2 * p * (q / (2 * p)) + 1 = q := by
        have h := Nat.div_add_mod q (2 * p)
        rwa [hqmod] at h
      have hqdiv_pos : 1 ≤ q / (2 * p) :=
        Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero, zero_add] at hdm; exact hq.ne_one hdm.symm)
      have hq_gt : 2 * p < q := by
        have : 2 * p ≤ 2 * p * (q / (2 * p)) := Nat.le_mul_of_pos_right _ hqdiv_pos
        omega
      have h2p_dvd_qm1 : 2 * p ∣ q - 1 := ⟨q / (2 * p), Nat.sub_eq_of_eq_add hdm.symm⟩
      obtain ⟨t, ht⟩ := h2p_dvd_qm1
      have hqp_div : (q - 1) / p = 2 * t := by
        have hp_pos : 0 < p := hp.pos
        have heq : q - 1 = p * (2 * t) := by rw [ht]; ring
        rw [heq, Nat.mul_div_cancel_left _ hp_pos]
      have hw_ne0 : (w : ZMod q) ≠ 0 := by
        intro h0
        have hqw : q ∣ w := (ZMod.natCast_eq_zero_iff w q).mp h0
        have hq1 : q ∣ 1 := by
          have h1 : q ∣ 2 ^ (c.d j) * w ^ p := dvd_mul_of_dvd_right (dvd_trans hqw (dvd_pow_self w hp.ne_zero)) _
          have h2 := Nat.dvd_sub hq_step h1
          have hsub : 2 ^ (c.d j) * w ^ p + 1 - 2 ^ (c.d j) * w ^ p = 1 := by omega
          rwa [hsub] at h2
        exact hq.ne_one (Nat.dvd_one.mp hq1)
      have hcong : ((2 : ZMod q) ^ (c.d j)) * ((w : ZMod q) ^ p) = -1 := by
        have h0 : ((2 ^ (c.d j) * w ^ p + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hq_step
        push_cast at h0
        exact eq_neg_of_add_eq_zero_left h0
      have hpow_eq : (((2 : ZMod q) ^ (c.d j)) * ((w : ZMod q) ^ p)) ^ ((q - 1) / p) =
          (-1 : ZMod q) ^ ((q - 1) / p) := congrArg (· ^ ((q - 1) / p)) hcong
      rw [mul_pow, ← pow_mul, ← pow_mul, hqp_div] at hpow_eq
      have hneg1_even : (-1 : ZMod q) ^ (2 * t) = 1 := by rw [pow_mul]; norm_num
      have hw_flt : (w : ZMod q) ^ (p * (2 * t)) = 1 := by
        rw [show p * (2 * t) = q - 1 by rw [ht]; ring]
        exact ZMod.pow_card_sub_one_eq_one hw_ne0
      rw [hneg1_even, hw_flt, mul_one] at hpow_eq
      have h2pow_eq : (2 : ZMod q) ^ (c.d j * ((q - 1) / p)) = 1 := by rwa [hqp_div]
      have hdvd_main : q ∣ 2 ^ (c.d j * ((q - 1) / p)) - 1 := by
        have hle1 : 1 ≤ 2 ^ (c.d j * ((q - 1) / p)) := Nat.one_le_pow _ _ (by decide)
        apply (ZMod.natCast_eq_zero_iff _ q).mp
        rw [Nat.cast_sub hle1]; push_cast; rw [h2pow_eq, sub_self]
      refine ⟨hdvd_main, fun hnonres => ?_⟩
      set ζ : ZMod q := (2 : ZMod q) ^ ((q - 1) / p)
      have hζ_ne1 : ζ ≠ 1 := by
        intro h1
        apply hnonres
        have hle1 : 1 ≤ 2 ^ ((q - 1) / p) := Nat.one_le_pow _ _ (by decide)
        apply (ZMod.natCast_eq_zero_iff _ q).mp
        rw [Nat.cast_sub hle1]; push_cast; exact sub_eq_zero.mpr h1
      have hζ_pow_p : ζ ^ p = 1 := by
        dsimp [ζ]; rw [← pow_mul, hqp_div, show 2 * t * p = q - 1 by rw [ht]; ring]
        have h2_ne0 : (2 : ZMod q) ≠ 0 := by
          intro h0
          have hq2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h0
          have := Nat.le_of_dvd (by decide) hq2; omega
        exact ZMod.pow_card_sub_one_eq_one h2_ne0
      have hζ_pow_d : ζ ^ (c.d j) = 1 := by
        dsimp [ζ]; rw [← pow_mul, mul_comm]; exact h2pow_eq
      have hζ_gcd : ζ ^ Nat.gcd p (c.d j) = 1 := pow_gcd_eq_one_w42 ζ p (c.d j) hζ_pow_p hζ_pow_d
      have hpd : p ∣ c.d j := by
        rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left p (c.d j)) with h1 | hp_eq
        · rw [h1, pow_one] at hζ_gcd; exact absurd hζ_gcd hζ_ne1
        · rw [← hp_eq]; exact Nat.gcd_dvd_right p (c.d j)
      exact ⟨hpd, Nat.le_of_dvd (by have := c.hd_pos j; omega) hpd⟩
  · -- Part 2: Non-Wieferich p^s-adic Carry-Lock
    intro m c p s k hp hp_odd hnonwief hs hk_odd hpsk
    obtain ⟨q, hkq⟩ := hpsk
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hq_odd : q % 2 = 1 := by
      have : k % 2 = ((p ^ s % 2) * (q % 2)) % 2 := by rw [hkq, Nat.mul_mod]
      have hps_odd : p ^ s % 2 = 1 := by rw [Nat.pow_mod, hp_odd, one_pow]; rfl
      rw [hps_odd, one_mul] at this; omega
    have hloc : ∀ (j : Fin m) (y y' : ℕ), c.x j = y ^ k → c.x (nextIdxW42 c.hm j) = y' ^ k →
        p ∣ y + 1 → p ^ s ∣ c.d j ∧ p ^ s ≤ c.d j := by
      intro j y y' hxy hxy' hpy1
      set z := y ^ q
      have hxz : c.x j = z ^ (p ^ s) := by rw [hxy, hkq, mul_comm (p ^ s) q, pow_mul]
      have hp_dvd_z1 : ((p : ℕ) : ℤ) ∣ (z : ℤ) + 1 := by
        have hfac := alt_cyclotomic_exact_w42 (z := y) hq_odd
        have hnat : p ∣ z + 1 := dvd_trans hpy1 ⟨altCyclotomicW42 q y, hfac.1.symm⟩
        exact_mod_cast hnat
      have hps1_dvd_x1 : p ^ (s + 1) ∣ c.x j + 1 := by
        have hZ := (odd_prime_lte_lift_w42 hp hp_odd).2 s (z : ℤ) hp_dvd_z1
        have hcast : ((c.x j + 1 : ℕ) : ℤ) = (z : ℤ) ^ (p ^ s) + 1 := by rw [hxz]; push_cast; rfl
        rw [← hcast] at hZ
        exact Int.ofNat_dvd.mp hZ
      have hexact := valley_carry_exact_w42 c j
      have hcop : Nat.Coprime (p ^ (s + 1)) (2 ^ (c.a j)) := by
        apply Nat.Coprime.pow_left; apply Nat.Coprime.pow_right
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (by decide)]; omega
      have hps1_u : p ^ (s + 1) ∣ valleyOddQuotW42 c j := by
        rw [← hexact.1] at hps1_dvd_x1
        exact hcop.dvd_of_dvd_mul_left hps1_dvd_x1
      have hps1_step : ((p ^ (s + 1) : ℕ) : ℤ) ∣ ((2 ^ (c.d j) * y' ^ k + 1 : ℕ) : ℤ) := by
        have hnat : p ^ (s + 1) ∣ 2 ^ (c.d j) * c.x (nextIdxW42 c.hm j) + 1 := by
          rw [hexact.2.2]; exact dvd_mul_of_dvd_right hps1_u _
        rw [hxy'] at hnat
        exact_mod_cast hnat
      -- p ∤ y' since p ∣ 2^(d_j) * y'^k + 1
      have hndp_y' : ¬ p ∣ y' := by
        intro hpy'
        have h1 : p ∣ 2 ^ (c.d j) * y' ^ k + 1 := by
          rw [← hxy', hexact.2.2]
          exact dvd_mul_of_dvd_right (dvd_trans (dvd_pow_self p (by omega)) hps1_u) _
        have hk1 : 1 ≤ k := by omega
        have h2 : p ∣ 2 ^ (c.d j) * y' ^ k := dvd_mul_of_dvd_right (dvd_trans hpy' (dvd_pow_self y' (by omega))) _
        have h3 := Nat.dvd_sub h1 h2
        have hsub : 2 ^ (c.d j) * y' ^ k + 1 - 2 ^ (c.d j) * y' ^ k = 1 := by omega
        rw [hsub] at h3
        exact hp.ne_one (Nat.dvd_one.mp h3)
      -- By Fermat's Little Theorem: p ∣ y'^(p-1) - 1, so by p-adic LTE: p^(s+1) ∣ (y'^(p-1))^(p^s) - 1, hence p^(s+1) ∣ (y'^k)^(p-1) - 1!
      have hflt_y' : ((p : ℕ) : ℤ) ∣ (y' : ℤ) ^ (p - 1) - 1 := by
        have : Fact p.Prime := ⟨hp⟩
        have hy'_ne0 : (y' : ZMod p) ≠ 0 := fun h0 => hndp_y' ((ZMod.natCast_eq_zero_iff y' p).mp h0)
        have h1 : (y' : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hy'_ne0
        have hy'_pos : 1 ≤ y' := by
          by_contra h0
          have hy0 : y' = 0 := by omega
          exact hndp_y' (by rw [hy0]; exact dvd_zero p)
        have hle1 : 1 ≤ y' ^ (p - 1) := Nat.one_le_pow _ _ hy'_pos
        have hnat : p ∣ y' ^ (p - 1) - 1 := by
          apply (ZMod.natCast_eq_zero_iff _ p).mp
          rw [Nat.cast_sub hle1]; push_cast; rw [h1, sub_self]
        have := Int.ofNat_dvd.mpr hnat
        rwa [Nat.cast_sub hle1, Nat.cast_pow, Nat.cast_one] at this
      have hy'k_pow : ((p ^ (s + 1) : ℕ) : ℤ) ∣ ((y' : ℤ) ^ k) ^ (p - 1) - 1 := by
        have h1 := (odd_prime_lte_lift_w42 hp hp_odd).1 s ((y' : ℤ) ^ (p - 1)) hflt_y'
        have h2 : ((y' : ℤ) ^ k) ^ (p - 1) = (((y' : ℤ) ^ (p - 1)) ^ (p ^ s)) ^ q := by
          rw [hkq, ← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
        rw [h2, geom_sum_sub_one_int_w42]
        exact dvd_mul_of_dvd_left h1 _
      -- Raise 2^(d_j) * y'^k ≡ -1 (mod p^(s+1)) to the even power (p - 1)!
      have hcong : ((2 : ℤ) ^ (c.d j) * (y' : ℤ) ^ k) ≡ -1 [ZMOD ((p ^ (s + 1) : ℕ) : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        have heq : (-1 : ℤ) - (2 : ℤ) ^ (c.d j) * (y' : ℤ) ^ k = -(((2 ^ (c.d j) * y' ^ k + 1 : ℕ) : ℤ)) := by
          push_cast; ring
        rw [heq]; exact dvd_neg.mpr hps1_step
      have hpow_cong := hcong.pow (p - 1)
      have heven_pm1 : (-1 : ℤ) ^ (p - 1) = 1 := by
        have : Even (p - 1) := Nat.even_iff.mpr (by omega)
        exact this.neg_one_pow
      rw [mul_pow, heven_pm1] at hpow_cong
      have hy'_cong : ((y' : ℤ) ^ k) ^ (p - 1) ≡ 1 [ZMOD ((p ^ (s + 1) : ℕ) : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        have heq : 1 - ((y' : ℤ) ^ k) ^ (p - 1) = -(((y' : ℤ) ^ k) ^ (p - 1) - 1) := by ring
        rw [heq]; exact dvd_neg.mpr hy'k_pow
      have h2_cong : ((2 : ℤ) ^ (c.d j)) ^ (p - 1) ≡ 1 [ZMOD ((p ^ (s + 1) : ℕ) : ℤ)] := by
        have h1 := (Int.ModEq.refl (((2 : ℤ) ^ (c.d j)) ^ (p - 1))).mul hy'_cong
        rw [mul_one] at h1
        exact h1.symm.trans hpow_cong
      have h2_dvd_Z : ((p ^ (s + 1) : ℕ) : ℤ) ∣ ((2 ^ (p - 1) : ℕ) : ℤ) ^ (c.d j) - 1 := by
        have hdiff := Int.modEq_iff_dvd.mp h2_cong.symm
        have heq : ((2 ^ (p - 1) : ℕ) : ℤ) ^ (c.d j) - 1 = ((2 : ℤ) ^ (c.d j)) ^ (p - 1) - 1 := by
          push_cast; rw [← pow_mul, ← pow_mul, mul_comm]
        rw [heq]; exact hdiff
      have h2_dvd_nat : p ^ (s + 1) ∣ (2 ^ (p - 1)) ^ (c.d j) - 1 := by
        have hle : 1 ≤ (2 ^ (p - 1)) ^ (c.d j) := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by decide))
        have hcast : (((2 ^ (p - 1)) ^ (c.d j) - 1 : ℕ) : ℤ) = ((2 ^ (p - 1) : ℕ) : ℤ) ^ (c.d j) - 1 := by
          rw [Nat.cast_sub hle]; push_cast; rfl
        rw [← hcast] at h2_dvd_Z
        exact Int.ofNat_dvd.mp h2_dvd_Z
      have hA_dvd : p ∣ 2 ^ (p - 1) - 1 := by
        have : Fact p.Prime := ⟨hp⟩
        have h2_ne0 : (2 : ZMod p) ≠ 0 := by
          intro h0
          have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h0)
          omega
        have h1 : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2_ne0
        have hle1 : 1 ≤ 2 ^ (p - 1) := Nat.one_le_pow _ _ (by decide)
        apply (ZMod.natCast_eq_zero_iff _ p).mp
        rw [Nat.cast_sub hle1]; push_cast; rw [h1, sub_self]
      have hpsd := (odd_prime_lte_iff_w42 hp hp_odd (A := 2 ^ (p - 1)) (Nat.one_le_pow _ _ (by decide))
        hA_dvd hnonwief (c.hd_pos j)).mp h2_dvd_nat
      exact ⟨hpsd, Nat.le_of_dvd (by have := c.hd_pos j; omega) hpsd⟩
    refine ⟨hloc, fun hall => ?_⟩
    obtain ⟨j, hj⟩ := circuit_exists_non_descent_w42 c
    obtain ⟨y, hy, hpy1⟩ := hall j
    obtain ⟨y', hy', _⟩ := hall (nextIdxW42 c.hm j)
    have hdk := (hloc j y y' hy hy' hpy1).2
    have hk3 : 3 ≤ k := by
      have hps3 : 3 ≤ p ^ s := le_trans hp3 (by simpa using Nat.pow_le_pow_right hp.pos hs)
      have hk_pos : 1 ≤ k := by omega
      exact le_trans hps3 (Nat.le_of_dvd hk_pos ⟨q, hkq⟩)
    have hsharp := (universal_zero_census_all_kth_power_two_adic_dichotomy_and_three_pow_s_tower.2 c).2.1 k hk_odd
    have hnot_lin : 5 * c.d j < 3 * c.a j := by
      by_contra hle
      exact absurd hj (not_le.mpr ((hsharp.2 hk3 j y hy).2.2.2 (by omega)))
    exact ⟨j, by omega⟩
  · -- Part 3: Explicit non-Wieferich verification for first 10 odd primes
    intro p hp_mem
    fin_cases hp_mem <;> decide

-- ============================================================================
-- §4. HEADLINE THEOREM 4: ARBITRARY-OFFSET `x_j = y_j^k + c_0` (`c_0 : ℤ` EVEN)
--     ANNIHILATION & UNIVERSAL `y_j^k - 2` EXPONENTIAL TOWER
-- ============================================================================

/-- **Headline Theorem 4 (Arbitrary-Offset `x_j = y_j^k + c_0` Annihilation & Universal `y_j^k - 2` Tower)**:
On EVERY `3x + 1` `m`-circuit `c` (`∀ m ≥ 1`):
1. **`100%` Kill for `4 ∣ c_0` (`∀ even k ≥ 2, ∀ c_0 : ℤ`)**:
   `4 ∣ c_0 → ¬ ∀ j, ∃ y : ℕ, (c.x j : ℤ) = (y : ℤ) ^ k + c_0`!
2. **Universal `v = v_2(c_0 + 2) ∈ [2, s + 1]` Constant-`a_j` & `2^s · 3^t ∣ k` Exponential Offset Annihilation**:
   Whenever `2^s ∣ k`, `3^t ∣ k` (`1 ≤ s, 1 ≤ t`), `2 ≤ v ≤ s + 1`, `((2^v : ℕ) : ℤ) ∣ c_0 + 2`,
   `¬ ((2^(v+1) : ℕ) : ℤ) ∣ c_0 + 2`, and `∀ j, ∃ y : ℕ, (c.x j : ℤ) = (y : ℤ) ^ k + c_0`:
   - `∀ j, c.a j = v` (constant exact `2`-adic valuation!);
   - Setting `r = min v (t + 1)`, there MUST exist `d` with `1 ≤ d ∧ 5 * d ≤ 3 * v` such that
     `((3 ^ r : ℕ) : ℤ) ∣ (2 : ℤ) ^ d * c_0 + 1 ∨ ((3 ^ r : ℕ) : ℤ) ∣ (2 : ℤ) ^ d * (c_0 + 1) + 1`!
3. **Sharp `y^6 + c_0` (`7/9` Killed) & `y^36 + c_0` (`25/27 = 92.6%` Killed) Offset Corollaries**:
   - `k = 6`, `c_0 % 8 = 2`: forces `c_0 % 9 = 3 ∨ c_0 % 9 = 4` (`7/9` KILLED!);
   - `k = 36`, `c_0 % 16 = 6`: forces `c_0 % 27 = 12 ∨ c_0 % 27 = 13` (`25/27` KILLED!)!
4. **Universal Negative-Offset `x_j = y_j^k - 2` (`2^s ∣ k`) Exponential Tower**:
   - `∀ s ≥ 1, 2^s ∣ k → (∀ j, ∃ y, c.x j + 2 = y ^ k) → ∀ j, s + 2 ≤ c.a j`;
   - When ALSO `3^t ∣ k` (`t ≥ 1`), with `r = min (s + 2) (t + 1)`:
     `∀ j, 2 * 3 ^ (r - 1) - 1 ≤ c.d j` AND **`∃ j, 10 * 3 ^ (r - 1) - 5 ≤ 3 * c.a j`**
     (giving `y^6 - 2 ⇒ ∀ j, 3 ≤ a_j ∧ 5 ≤ d_j ∧ ∃ j, 9 ≤ a_j` and
     `y^18 - 2 ⇒ ∀ j, 3 ≤ a_j ∧ 17 ≤ d_j ∧ ∃ j, 28 ≤ a_j`!)! -/
theorem universal_zero_census_arbitrary_offset_kth_power_annihilation_and_minus_two_tower
    {m : ℕ} (c : MCircuitW42 m) :
    (∀ (k : ℕ) (c0 : ℤ), 2 ≤ k → 2 ∣ k → (4 : ℤ) ∣ c0 →
      ¬ ∀ j : Fin m, ∃ y : ℕ, (c.x j : ℤ) = (y : ℤ) ^ k + c0) ∧
    (∀ (s t k v : ℕ) (c0 : ℤ), 1 ≤ s → 1 ≤ t → 2 ^ s ∣ k → 3 ^ t ∣ k → 2 ≤ v → v ≤ s + 1 →
      ((2 ^ v : ℕ) : ℤ) ∣ c0 + 2 → ¬ ((2 ^ (v + 1) : ℕ) : ℤ) ∣ c0 + 2 →
      (∀ j : Fin m, ∃ y : ℕ, (c.x j : ℤ) = (y : ℤ) ^ k + c0) →
      (∀ j : Fin m, c.a j = v) ∧
      ∃ d : ℕ, 1 ≤ d ∧ 5 * d ≤ 3 * v ∧
        (((3 ^ min v (t + 1) : ℕ) : ℤ) ∣ (2 : ℤ) ^ d * c0 + 1 ∨
         ((3 ^ min v (t + 1) : ℕ) : ℤ) ∣ (2 : ℤ) ^ d * (c0 + 1) + 1)) ∧
    ((∀ c0 : ℤ, c0 % 8 = 2 → (∀ j : Fin m, ∃ y : ℕ, (c.x j : ℤ) = (y : ℤ) ^ 6 + c0) →
        c0 % 9 = 3 ∨ c0 % 9 = 4) ∧
     (∀ c0 : ℤ, c0 % 16 = 6 → (∀ j : Fin m, ∃ y : ℕ, (c.x j : ℤ) = (y : ℤ) ^ 36 + c0) →
        c0 % 27 = 12 ∨ c0 % 27 = 13)) ∧
    (∀ (s k : ℕ), 1 ≤ s → 2 ^ s ∣ k → (∀ j : Fin m, ∃ y : ℕ, c.x j + 2 = y ^ k) →
      (∀ j : Fin m, s + 2 ≤ c.a j) ∧
      (∀ t : ℕ, 1 ≤ t → 3 ^ t ∣ k →
        (∀ j : Fin m, 2 * 3 ^ (min (s + 2) (t + 1) - 1) - 1 ≤ c.d j) ∧
        ∃ j : Fin m, 10 * 3 ^ (min (s + 2) (t + 1) - 1) - 5 ≤ 3 * c.a j)) := by
  -- Helper: for any y : ℕ and k ≥ 1 with 2 ∣ k and 3^t ∣ k (t ≥ 1), y^k ≡ 0 or 1 (mod 3^(t+1))!
  have hyk_mod3' : ∀ (t k y : ℕ), 1 ≤ t → 1 ≤ k → 2 ∣ k → 3 ^ t ∣ k →
      ((3 ^ (t + 1) : ℕ) : ℤ) ∣ (y : ℤ) ^ k ∨ ((3 ^ (t + 1) : ℕ) : ℤ) ∣ (y : ℤ) ^ k - 1 := by
    intro t k y ht hk1 h2k h3tk
    have hcop : Nat.Coprime 2 (3 ^ t) := Nat.Coprime.pow_right t (by decide)
    have h23k : 2 * 3 ^ t ∣ k := hcop.mul_dvd_of_dvd_of_dvd h2k h3tk
    obtain ⟨u, hu⟩ := h23k
    have hu1 : 1 ≤ u := by
      by_contra h0; have : u = 0 := by omega
      subst this; simp at hu; omega
    by_cases h3y : 3 ∣ y
    · left
      have hle : t + 1 ≤ k := by
        have h3t_ge : ∀ n : ℕ, n + 1 ≤ 2 * 3 ^ n := by
          intro n
          induction n with
          | zero => decide
          | succ r ih => rw [pow_succ]; have := Nat.one_le_pow r 3 (by decide); omega
        have : 2 * 3 ^ t ≤ 2 * 3 ^ t * u := Nat.le_mul_of_pos_right _ hu1
        have := h3t_ge t
        omega
      have hnat : 3 ^ (t + 1) ∣ y ^ k := dvd_trans (Nat.pow_dvd_pow 3 hle) (pow_dvd_pow_of_dvd h3y k)
      exact_mod_cast hnat
    · right
      have hy2 : ((3 : ℕ) : ℤ) ∣ (y : ℤ) ^ 2 - 1 := by
        have hy3 : y % 3 = 1 ∨ y % 3 = 2 := by omega
        have hy1 : 1 ≤ y := by omega
        have h1 : 1 ≤ y ^ 2 := Nat.one_le_pow _ _ hy1
        have hnat : 3 ∣ y ^ 2 - 1 := Nat.dvd_of_mod_eq_zero (by
          have : y ^ 2 % 3 = 1 := by rw [sq, Nat.mul_mod]; rcases hy3 with h | h <;> rw [h]
          omega)
        have := Int.ofNat_dvd.mpr hnat
        rwa [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one] at this
      have h1 := (odd_prime_lte_lift_w42 (by decide : Nat.Prime 3) (by decide)).1 t ((y : ℤ) ^ 2) hy2
      have hpow : (y : ℤ) ^ k = (((y : ℤ) ^ 2) ^ (3 ^ t)) ^ u := by
        rw [hu, ← pow_mul, ← pow_mul]; congr 1; ring
      rw [hpow, geom_sum_sub_one_int_w42]
      exact dvd_mul_of_dvd_left h1 _
  -- Helper: 2^(s+2) ∣ y^k - 1 in ℤ for odd y and 2^s ∣ k (s ≥ 1)
  have hyk_mod2 : ∀ (s k y : ℕ), 1 ≤ s → 2 ^ s ∣ k → y % 2 = 1 →
      ((2 ^ (s + 2) : ℕ) : ℤ) ∣ (y : ℤ) ^ k - 1 := by
    intro s k y hs h2sk hy
    obtain ⟨u, hu⟩ := h2sk
    have h1 := two_adic_lte_odd_base_w42 s hs y hy
    have hle1 : 1 ≤ y ^ (2 ^ s) := Nat.one_le_pow _ _ (by omega)
    have hZ1 : ((2 ^ (s + 2) : ℕ) : ℤ) ∣ (y : ℤ) ^ (2 ^ s) - 1 := by
      have := Int.ofNat_dvd.mpr h1
      rwa [Nat.cast_sub hle1, Nat.cast_pow, Nat.cast_one] at this
    rw [hu, pow_mul, geom_sum_sub_one_int_w42]
    exact dvd_mul_of_dvd_left hZ1 _
  -- Part 1: 4 ∣ c0 kill
  have hc0_4 : ∀ (k : ℕ) (c0 : ℤ), 2 ≤ k → 2 ∣ k → (4 : ℤ) ∣ c0 →
      ¬ ∀ j : Fin m, ∃ y : ℕ, (c.x j : ℤ) = (y : ℤ) ^ k + c0 := by
    intro k c0 hk2 h2k h4c hall
    obtain ⟨j, hj⟩ := circuit_exists_non_descent_w42 c
    obtain ⟨y, hy⟩ := hall j
    obtain ⟨m0, hm0⟩ := h4c
    have hy_odd : y % 2 = 1 := by
      by_contra h
      have h2y : 2 ∣ y := Nat.dvd_of_mod_eq_zero (by omega)
      have h2yk : (2 : ℤ) ∣ (y : ℤ) ^ k := by
        exact_mod_cast dvd_trans h2y (dvd_pow_self y (by omega))
      have h2x : (2 : ℤ) ∣ (c.x j : ℤ) := by rw [hy]; exact dvd_add h2yk ⟨2 * m0, by linarith⟩
      have : 2 ∣ c.x j := Int.ofNat_dvd.mp h2x
      have := c.hx_odd j; omega
    have h8 : ((8 : ℕ) : ℤ) ∣ (y : ℤ) ^ k - 1 := by
      simpa using hyk_mod2 1 k y (le_refl 1) (by simpa using h2k) hy_odd
    obtain ⟨u, hu⟩ := h8
    push_cast at hu
    have hx4 : (c.x j : ℤ) + 1 = 4 * (2 * u + m0) + 2 := by linarith
    have ha1 : c.a j = 1 := by
      by_contra hne
      have ha2 : 2 ≤ c.a j := by have := c.ha_pos j; omega
      have h4x : 4 ∣ c.x j + 1 := dvd_trans (Nat.pow_dvd_pow 2 ha2) (c.hx_val j).1
      have h4x_Z : (4 : ℤ) ∣ (c.x j : ℤ) + 1 := by exact_mod_cast h4x
      omega
    have hlt := universal_strict_descent_lin_w42 c j (by have := c.hd_pos j; omega)
    exact absurd hj (not_le.mpr hlt)
  -- Part 2: Universal v = v_2(c0 + 2) ∈ [2, s+1] & 2^s * 3^t ∣ k offset annihilation
  have hoff_main : ∀ (s t k v : ℕ) (c0 : ℤ), 1 ≤ s → 1 ≤ t → 2 ^ s ∣ k → 3 ^ t ∣ k → 2 ≤ v → v ≤ s + 1 →
      ((2 ^ v : ℕ) : ℤ) ∣ c0 + 2 → ¬ ((2 ^ (v + 1) : ℕ) : ℤ) ∣ c0 + 2 →
      (∀ j : Fin m, ∃ y : ℕ, (c.x j : ℤ) = (y : ℤ) ^ k + c0) →
      (∀ j : Fin m, c.a j = v) ∧
      ∃ d : ℕ, 1 ≤ d ∧ 5 * d ≤ 3 * v ∧
        (((3 ^ min v (t + 1) : ℕ) : ℤ) ∣ (2 : ℤ) ^ d * c0 + 1 ∨
         ((3 ^ min v (t + 1) : ℕ) : ℤ) ∣ (2 : ℤ) ^ d * (c0 + 1) + 1) := by
    intro s t k v c0 hs ht h2sk h3tk hv2 hvs h2v h2v1 hall
    have ha_const : ∀ j : Fin m, c.a j = v := by
      intro j
      obtain ⟨y, hy⟩ := hall j
      have h2c0 : (2 : ℤ) ∣ c0 := by
        have h2c2 : (2 : ℤ) ∣ c0 + 2 :=
          dvd_trans (Int.ofNat_dvd.mpr (dvd_pow_self 2 (by omega))) h2v
        have : c0 = (c0 + 2) - 2 := by ring
        rw [this]; exact dvd_sub h2c2 (dvd_refl 2)
      have hyk_m1 : ((2 ^ (s + 2) : ℕ) : ℤ) ∣ (y : ℤ) ^ k - 1 := by
        by_cases hk0 : k = 0
        · subst hk0; simp
        · have hy_odd : y % 2 = 1 := by
            by_contra h
            have h2y : 2 ∣ y := Nat.dvd_of_mod_eq_zero (by omega)
            have h2yk : (2 : ℤ) ∣ (y : ℤ) ^ k := by exact_mod_cast dvd_trans h2y (dvd_pow_self y hk0)
            have h2x : (2 : ℤ) ∣ (c.x j : ℤ) := by rw [hy]; exact dvd_add h2yk h2c0
            have := Int.ofNat_dvd.mp h2x; have := c.hx_odd j; omega
          exact hyk_mod2 s k y hs h2sk hy_odd
      have h2v_x : ((2 ^ v : ℕ) : ℤ) ∣ (c.x j : ℤ) + 1 := by
        have heq : (c.x j : ℤ) + 1 = ((y : ℤ) ^ k - 1) + (c0 + 2) := by linarith
        rw [heq]
        exact dvd_add (dvd_trans (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow 2 (by omega))) hyk_m1) h2v
      have h2v1_nx : ¬ ((2 ^ (v + 1) : ℕ) : ℤ) ∣ (c.x j : ℤ) + 1 := by
        intro hbad
        apply h2v1
        have heq : c0 + 2 = ((c.x j : ℤ) + 1) - ((y : ℤ) ^ k - 1) := by linarith
        rw [heq]
        exact dvd_sub hbad (dvd_trans (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow 2 (by omega))) hyk_m1)
      have h2v_nat : 2 ^ v ∣ c.x j + 1 := Int.ofNat_dvd.mp (by exact_mod_cast h2v_x)
      have h2v1_nat : ¬ 2 ^ (v + 1) ∣ c.x j + 1 := fun h => h2v1_nx (by exact_mod_cast Int.ofNat_dvd.mpr h)
      have hval := c.hx_val j
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hval.2 (dvd_trans (Nat.pow_dvd_pow 2 (by omega)) h2v_nat)
      · exact h2v1_nat (dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hval.1)
    refine ⟨ha_const, ?_⟩
    obtain ⟨j, hj⟩ := circuit_exists_non_descent_w42 c
    have hav : c.a j = v := ha_const j
    have hnot_lin : 5 * c.d j ≤ 3 * v := by
      by_contra hgt
      exact absurd hj (not_le.mpr (universal_strict_descent_lin_w42 c j (by omega)))
    refine ⟨c.d j, c.hd_pos j, hnot_lin, ?_⟩
    obtain ⟨y', hy'⟩ := hall (nextIdxW42 c.hm j)
    set r := min v (t + 1)
    have hr_v : r ≤ v := Nat.min_le_left _ _
    have hr_t : r ≤ t + 1 := Nat.min_le_right _ _
    have hcarry_Z : ((3 ^ r : ℕ) : ℤ) ∣ (2 : ℤ) ^ (c.d j) * ((y' : ℤ) ^ k + c0) + 1 := by
      have h1 := (valley_carry_exact_w42 c j).2.2
      have hnat : 3 ^ r ∣ 2 ^ (c.d j) * c.x (nextIdxW42 c.hm j) + 1 :=
        dvd_trans (Nat.pow_dvd_pow 3 (by omega : r ≤ c.a j)) ⟨valleyOddQuotW42 c j, by rw [← h1]⟩
      have hZ := Int.ofNat_dvd.mpr hnat
      push_cast at hZ; rwa [hy'] at hZ
    have h2k : 2 ∣ k := dvd_trans (dvd_pow_self 2 (by omega)) h2sk
    have hbranch : ((3 ^ (t + 1) : ℕ) : ℤ) ∣ (y' : ℤ) ^ k ∨ ((3 ^ (t + 1) : ℕ) : ℤ) ∣ (y' : ℤ) ^ k - 1 := by
      by_cases hk0 : k = 0
      · right; rw [hk0, pow_zero, sub_self]; exact dvd_zero _
      · exact hyk_mod3' t k y' ht (by omega) h2k h3tk
    rcases hbranch with h0 | h1
    · left
      have h0r : ((3 ^ r : ℕ) : ℤ) ∣ (y' : ℤ) ^ k :=
        dvd_trans (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow 3 hr_t)) h0
      have heq : (2 : ℤ) ^ (c.d j) * c0 + 1 =
          ((2 : ℤ) ^ (c.d j) * ((y' : ℤ) ^ k + c0) + 1) - (2 : ℤ) ^ (c.d j) * (y' : ℤ) ^ k := by ring
      rw [heq]; exact dvd_sub hcarry_Z (dvd_mul_of_dvd_right h0r _)
    · right
      have h1r : ((3 ^ r : ℕ) : ℤ) ∣ (y' : ℤ) ^ k - 1 :=
        dvd_trans (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow 3 hr_t)) h1
      have heq : (2 : ℤ) ^ (c.d j) * (c0 + 1) + 1 =
          ((2 : ℤ) ^ (c.d j) * ((y' : ℤ) ^ k + c0) + 1) - (2 : ℤ) ^ (c.d j) * ((y' : ℤ) ^ k - 1) := by ring
      rw [heq]; exact dvd_sub hcarry_Z (dvd_mul_of_dvd_right h1r _)
  -- Part 3: Sharp y^6 + c0 (7/9 killed) and y^36 + c0 (25/27 killed)
  have hcor6 : ∀ c0 : ℤ, c0 % 8 = 2 → (∀ j : Fin m, ∃ y : ℕ, (c.x j : ℤ) = (y : ℤ) ^ 6 + c0) →
      c0 % 9 = 3 ∨ c0 % 9 = 4 := by
    intro c0 hc8 hall
    have h22 : ((2 ^ 2 : ℕ) : ℤ) ∣ c0 + 2 := ⟨(c0 + 2) / 4, by omega⟩
    have h23 : ¬ ((2 ^ 3 : ℕ) : ℤ) ∣ c0 + 2 := by intro ⟨w, hw⟩; norm_num at hw; omega
    obtain ⟨_, d, hd1, hd5, hdiv⟩ := hoff_main 1 1 6 2 c0 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) h22 h23 hall
    have hd_eq : d = 1 := by omega
    subst hd_eq
    norm_num at hdiv
    rcases hdiv with ⟨w, hw⟩ | ⟨w, hw⟩ <;> omega
  have hcor36 : ∀ c0 : ℤ, c0 % 16 = 6 → (∀ j : Fin m, ∃ y : ℕ, (c.x j : ℤ) = (y : ℤ) ^ 36 + c0) →
      c0 % 27 = 12 ∨ c0 % 27 = 13 := by
    intro c0 hc16 hall
    have h23 : ((2 ^ 3 : ℕ) : ℤ) ∣ c0 + 2 := ⟨(c0 + 2) / 8, by omega⟩
    have h24 : ¬ ((2 ^ 4 : ℕ) : ℤ) ∣ c0 + 2 := by intro ⟨w, hw⟩; norm_num at hw; omega
    obtain ⟨_, d, hd1, hd5, hdiv⟩ := hoff_main 2 2 36 3 c0 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) h23 h24 hall
    have hd_eq : d = 1 := by omega
    subst hd_eq
    norm_num at hdiv
    rcases hdiv with ⟨w, hw⟩ | ⟨w, hw⟩ <;> omega
  -- Part 4: Universal negative-offset y^k - 2 tower
  have hminus2 : ∀ (s k : ℕ), 1 ≤ s → 2 ^ s ∣ k → (∀ j : Fin m, ∃ y : ℕ, c.x j + 2 = y ^ k) →
      (∀ j : Fin m, s + 2 ≤ c.a j) ∧
      (∀ t : ℕ, 1 ≤ t → 3 ^ t ∣ k →
        (∀ j : Fin m, 2 * 3 ^ (min (s + 2) (t + 1) - 1) - 1 ≤ c.d j) ∧
        ∃ j : Fin m, 10 * 3 ^ (min (s + 2) (t + 1) - 1) - 5 ≤ 3 * c.a j) := by
    intro s k hs h2sk hall
    have hk_pos : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      have hm := c.hm
      obtain ⟨y, hy⟩ := hall ⟨0, by omega⟩
      rw [hk0, pow_zero] at hy; have := c.hx_ge3 ⟨0, by omega⟩; omega
    have ha_ge : ∀ j : Fin m, s + 2 ≤ c.a j := by
      intro j
      obtain ⟨y, hy⟩ := hall j
      have hy_odd : y % 2 = 1 := by
        by_contra h
        have h2y : 2 ∣ y := Nat.dvd_of_mod_eq_zero (by omega)
        have h2yk : 2 ∣ y ^ k := dvd_trans h2y (dvd_pow_self y (by omega))
        rw [← hy] at h2yk; have := c.hx_odd j; omega
      have hZ := hyk_mod2 s k y hs h2sk hy_odd
      have hcast : ((c.x j + 1 : ℕ) : ℤ) = (y : ℤ) ^ k - 1 := by
        have : ((c.x j + 2 : ℕ) : ℤ) = (y : ℤ) ^ k := by exact_mod_cast hy
        push_cast at this ⊢; linarith
      rw [← hcast] at hZ
      have hnat : 2 ^ (s + 2) ∣ c.x j + 1 := Int.ofNat_dvd.mp hZ
      by_contra hlt
      exact (c.hx_val j).2 (dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hnat)
    refine ⟨ha_ge, fun t ht h3tk => ?_⟩
    set r := min (s + 2) (t + 1)
    have hr2 : 2 ≤ r := by omega
    have hd_ge : ∀ j : Fin m, 2 * 3 ^ (r - 1) - 1 ≤ c.d j := by
      intro j
      obtain ⟨y', hy'⟩ := hall (nextIdxW42 c.hm j)
      have h2k : 2 ∣ k := dvd_trans (dvd_pow_self 2 (by omega)) h2sk
      have hra : r ≤ c.a j := le_trans (Nat.min_le_left _ _) (ha_ge j)
      have hr_t : r ≤ t + 1 := Nat.min_le_right _ _
      rcases hyk_mod3' t k y' ht hk_pos h2k h3tk with h0 | h1
      · -- y'^k ≡ 0 (mod 3^r) ⇒ x_{j+1} + 2 ≡ 0 (mod 3^r) ⇒ δ = 2*3^(r-1) - 1!
        have h0r : ((3 ^ r : ℕ) : ℤ) ∣ (c.x (nextIdxW42 c.hm j) : ℤ) + 2 := by
          have : ((c.x (nextIdxW42 c.hm j) + 2 : ℕ) : ℤ) = (y' : ℤ) ^ k := by exact_mod_cast hy'
          push_cast at this; rw [this]
          exact dvd_trans (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow 3 hr_t)) h0
        have h2ord : 3 ^ r ∣ 2 ^ (2 * 3 ^ (r - 1)) - 1 :=
          ((two_pow_order_mod_three_pow_w42 (by omega)).1 _).mpr (dvd_refl _)
        have h3p : 1 ≤ 3 ^ (r - 1) := Nat.one_le_pow _ _ (by decide)
        set δ := 2 * 3 ^ (r - 1) - 1
        have hδd : 3 ^ r ∣ 2 ^ δ * c.x (nextIdxW42 c.hm j) + 1 := by
          have hZ : ((3 ^ r : ℕ) : ℤ) ∣ ((2 ^ δ * c.x (nextIdxW42 c.hm j) + 1 : ℕ) : ℤ) := by
            have h2pow_eq : (2 : ℤ) ^ δ * 2 = (2 : ℤ) ^ (2 * 3 ^ (r - 1)) := by
              rw [← pow_succ, show δ + 1 = 2 * 3 ^ (r - 1) by omega]
            have h1' : 1 ≤ 2 ^ (2 * 3 ^ (r - 1)) := Nat.one_le_pow _ _ (by decide)
            have h2ord_Z : ((3 ^ r : ℕ) : ℤ) ∣ (2 : ℤ) ^ (2 * 3 ^ (r - 1)) - 1 := by
              have := Int.ofNat_dvd.mpr h2ord; rwa [Nat.cast_sub h1', Nat.cast_one] at this
            have heq : ((2 ^ δ * c.x (nextIdxW42 c.hm j) + 1 : ℕ) : ℤ) =
                (2 : ℤ) ^ δ * ((c.x (nextIdxW42 c.hm j) : ℤ) + 2) - ((2 : ℤ) ^ (2 * 3 ^ (r - 1)) - 1) := by
              push_cast; linarith [h2pow_eq]
            rw [heq]; exact dvd_sub (dvd_mul_of_dvd_right h0r _) h2ord_Z
          exact Int.ofNat_dvd.mp hZ
        exact (mod_three_pow_carry_lock_w42 c j (by omega) hra (by omega) (by omega) hδd).1
      · -- y'^k ≡ 1 (mod 3^r) ⇒ x_{j+1} + 1 ≡ 0 (mod 3^r) ⇒ δ = 2*3^(r-1) ≥ 2*3^(r-1) - 1!
        have h1r : ((3 ^ r : ℕ) : ℤ) ∣ (c.x (nextIdxW42 c.hm j) : ℤ) + 1 := by
          have : ((c.x (nextIdxW42 c.hm j) + 2 : ℕ) : ℤ) = (y' : ℤ) ^ k := by exact_mod_cast hy'
          have hsub : (c.x (nextIdxW42 c.hm j) : ℤ) + 1 = (y' : ℤ) ^ k - 1 := by push_cast at this; linarith
          rw [hsub]
          exact dvd_trans (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow 3 hr_t)) h1
        have h2ord : 3 ^ r ∣ 2 ^ (2 * 3 ^ (r - 1)) - 1 :=
          ((two_pow_order_mod_three_pow_w42 (by omega)).1 _).mpr (dvd_refl _)
        have h3p : 1 ≤ 3 ^ (r - 1) := Nat.one_le_pow _ _ (by decide)
        have hδd : 3 ^ r ∣ 2 ^ (2 * 3 ^ (r - 1)) * c.x (nextIdxW42 c.hm j) + 1 := by
          have hZ : ((3 ^ r : ℕ) : ℤ) ∣ ((2 ^ (2 * 3 ^ (r - 1)) * c.x (nextIdxW42 c.hm j) + 1 : ℕ) : ℤ) := by
            have h1' : 1 ≤ 2 ^ (2 * 3 ^ (r - 1)) := Nat.one_le_pow _ _ (by decide)
            have h2ord_Z : ((3 ^ r : ℕ) : ℤ) ∣ (2 : ℤ) ^ (2 * 3 ^ (r - 1)) - 1 := by
              have := Int.ofNat_dvd.mpr h2ord; rwa [Nat.cast_sub h1', Nat.cast_one] at this
            have heq : ((2 ^ (2 * 3 ^ (r - 1)) * c.x (nextIdxW42 c.hm j) + 1 : ℕ) : ℤ) =
                ((2 : ℤ) ^ (2 * 3 ^ (r - 1)) - 1) * (c.x (nextIdxW42 c.hm j) : ℤ) + ((c.x (nextIdxW42 c.hm j) : ℤ) + 1) := by
              push_cast; ring
            rw [heq]; exact dvd_add (dvd_mul_of_dvd_left h2ord_Z _) h1r
          exact Int.ofNat_dvd.mp hZ
        have hl := (mod_three_pow_carry_lock_w42 c j (by omega) hra (by omega) (le_refl _) hδd).1
        omega
    refine ⟨hd_ge, ?_⟩
    obtain ⟨j, hj⟩ := circuit_exists_non_descent_w42 c
    have hnot_lin : 5 * c.d j ≤ 3 * c.a j := by
      by_contra hgt
      exact absurd hj (not_le.mpr (universal_strict_descent_lin_w42 c j (by omega)))
    have hdj := hd_ge j
    exact ⟨j, by omega⟩
  exact ⟨hc0_4, hoff_main, ⟨hcor6, hcor36⟩, hminus2⟩

-- ============================================================================
-- §5. HEADLINE THEOREM 5: UNIVERSAL PRIME-FACTORIZATION, SMOOTH, SINGLE-BASE
--     `{q^e}`, `mod 8` LEGENDRE, & MERSENNE-VALLEY OBSTRUCTIONS
-- ============================================================================

/-- Strong induction: if every prime factor `p ∣ n` satisfies `p % 4 = 1`, then `n % 4 = 1` (`1 ≤ n`). -/
private lemma smooth_mod4_one_w42 :
    ∀ n : ℕ, 1 ≤ n → (∀ p : ℕ, Nat.Prime p → p ∣ n → p % 4 = 1) → n % 4 = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn hall
    by_cases hn1 : n = 1
    · subst hn1; decide
    · set p := Nat.minFac n
      have hp : Nat.Prime p := Nat.minFac_prime hn1
      have hpn : p ∣ n := Nat.minFac_dvd n
      obtain ⟨b, hb⟩ := hpn
      have hb1 : 1 ≤ b := by
        by_contra h0; have : b = 0 := by omega
        subst this; simp at hb; omega
      have hbn : b < n := by have := hp.one_lt; nlinarith
      have hbm : b % 4 = 1 := ih b hbn hb1 (fun q hq hqb => hall q hq (dvd_trans hqb ⟨p, by rw [hb, mul_comm]⟩))
      have hpm : p % 4 = 1 := hall p hp ⟨b, hb⟩
      rw [hb, Nat.mul_mod, hpm, hbm]

/-- Strong induction: if every prime factor `p ∣ n` satisfies `p % M = 1 ∨ p % M = M - 1` (`3 ≤ M`),
then `n % M = 1 ∨ n % M = M - 1` (`1 ≤ n`)! -/
private lemma smooth_mod_pm1_w42 (M : ℕ) (hM : 3 ≤ M) :
    ∀ n : ℕ, 1 ≤ n → (∀ p : ℕ, Nat.Prime p → p ∣ n → p % M = 1 ∨ p % M = M - 1) →
      n % M = 1 ∨ n % M = M - 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn hall
    by_cases hn1 : n = 1
    · subst hn1; left; exact Nat.mod_eq_of_lt (by omega)
    · set p := Nat.minFac n
      have hp : Nat.Prime p := Nat.minFac_prime hn1
      have hpn : p ∣ n := Nat.minFac_dvd n
      obtain ⟨b, hb⟩ := hpn
      have hb1 : 1 ≤ b := by
        by_contra h0; have : b = 0 := by omega
        subst this; simp at hb; omega
      have hbn : b < n := by have := hp.one_lt; nlinarith
      have hbm := ih b hbn hb1 (fun q hq hqb => hall q hq (dvd_trans hqb ⟨p, by rw [hb, mul_comm]⟩))
      have hpm := hall p hp ⟨b, hb⟩
      rw [hb, Nat.mul_mod]
      rcases hpm with h1 | h2 <;> rcases hbm with h3 | h4
      · left; rw [h1, h3, one_mul, Nat.mod_eq_of_lt (by omega)]
      · right; rw [h1, h4, one_mul, Nat.mod_eq_of_lt (by omega)]
      · right; rw [h2, h3, mul_one, Nat.mod_eq_of_lt (by omega)]
      · left
        rw [h2, h4]
        have hsq : (M - 1) * (M - 1) = M * (M - 2) + 1 := by
          have hZ : (((M - 1) * (M - 1) : ℕ) : ℤ) = ((M * (M - 2) + 1 : ℕ) : ℤ) := by
            rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ M),
              Nat.cast_sub (by omega : 2 ≤ M)]; push_cast; ring
          exact_mod_cast hZ
        rw [hsq, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]

/-- Legendre symbol of `-1` and `2` modulo an odd prime `q` via Mathlib `QuadraticReciprocity`. -/
private lemma legendreSym_neg_one_and_two_w42 {q : ℕ} (hq : Nat.Prime q) (hq_odd : q % 2 = 1) :
    (q % 4 = 1 → @legendreSym q ⟨hq⟩ (-1) = 1) ∧
    (q % 4 = 3 → @legendreSym q ⟨hq⟩ (-1) = -1) ∧
    ((q % 8 = 1 ∨ q % 8 = 7) → @legendreSym q ⟨hq⟩ 2 = 1) ∧
    ((q % 8 = 3 ∨ q % 8 = 5) → @legendreSym q ⟨hq⟩ 2 = -1) := by
  have : Fact q.Prime := ⟨hq⟩
  have hne2 : q ≠ 2 := by omega
  have hχ4 : legendreSym q (-1) = ZMod.χ₄ (q : ZMod 4) := legendreSym.at_neg_one hne2
  have hχ8 : legendreSym q 2 = ZMod.χ₈ (q : ZMod 8) := legendreSym.at_two hne2
  refine ⟨fun h1 => ?_, fun h3 => ?_, fun h17 => ?_, fun h35 => ?_⟩
  · rw [hχ4, ZMod.χ₄_nat_eq_if_mod_four]; simp [h1, hq_odd]
  · rw [hχ4, ZMod.χ₄_nat_eq_if_mod_four]; simp [h3, hq_odd]
  · rw [hχ8, ZMod.χ₈_nat_eq_if_mod_eight]; rcases h17 with h | h <;> simp [h, hq_odd]
  · rw [hχ8, ZMod.χ₈_nat_eq_if_mod_eight]; rcases h35 with h | h <;> simp [h, hq_odd]

/-- **Headline Theorem 5 (Universal Prime-Factorization, Smooth, Single-Base `{q^e}`, `mod 8` Legendre, & Mersenne Obstructions)**:
On EVERY `3x + 1` `m`-circuit `c` (`∀ m ≥ 1`):
1. **All-`1 mod 4` Smooth Annihilation**: `¬ ∀ j, ∀ p, Nat.Prime p → p ∣ c.x j → p % 4 = 1`.
2. **All-`±1 mod 3^r` Smooth Exponential Barrier (`∀ r ≥ 2`)**:
   `(∀ j, ∀ p, Nat.Prime p → p ∣ c.x j → p % 3^r = 1 ∨ p % 3^r = 3^r - 1) → ∃ j, 5 * 3^(r-1) ≤ 3 * c.a j`!
3. **Pure Single-Base Power `{q^e}` Total Annihilation (`∀ odd q`)**:
   - `q % 4 = 1 → ¬ ∀ j, ∃ e, c.x j = q ^ e` (`100%` of `q ≡ 1 mod 4`!);
   - `q % 4 = 3 ∧ 2 ≤ r ∧ r ≤ v ∧ 2^v ∣ q + 1 ∧ ¬ 2^(v+1) ∣ q + 1 ∧ 3 * v < 5 * 3^(r-1) ∧ (3^r ∣ q - 1 ∨ 3^r ∣ q + 1) → ¬ ∀ j, ∃ e, c.x j = q ^ e`!
4. **Universal `mod 8` Prime-Carry Legendre Obstruction (`∀ odd prime q`)**:
   - `q % 8 = 7 ∧ q ∣ c.x j + 1 → @legendreSym q ⟨hq⟩ (c.x (next j)) = -1 ∧ ∀ y t, 1 ≤ t → c.x (next j) ≠ y ^ (2 * t)`;
   - `q % 8 = 5 ∧ q ∣ c.x j + 1 → IsSquare (c.x (next j) : ZMod q) → 2 ∣ c.d j`;
   - `q % 8 = 3 ∧ q ∣ c.x j + 1 → IsSquare (c.x (next j) : ZMod q) → c.d j % 2 = 1`!
5. **Universal Mersenne-Valley Rigidity (`c.x j = 2^n - 1`)**:
   - `c.x j = 2^n - 1 → n % 2 = 1 ∧ 3 ≤ n ∧ c.a j = n ∧ c.d j = 1 ∧ c.x (next j) % 4 = 1 ∧ c.a (next j) = 1`;
   - **No Two Consecutive Mersenne Valleys**: `¬ (c.x j = 2^n - 1 ∧ c.x (next j) = 2^n' - 1)`! -/
theorem universal_zero_census_prime_factorization_smooth_single_base_legendre_and_mersenne_obstructions
    {m : ℕ} (c : MCircuitW42 m) :
    (¬ ∀ j : Fin m, ∀ p : ℕ, Nat.Prime p → p ∣ c.x j → p % 4 = 1) ∧
    (∀ r : ℕ, 2 ≤ r →
      (∀ j : Fin m, ∀ p : ℕ, Nat.Prime p → p ∣ c.x j → p % 3 ^ r = 1 ∨ p % 3 ^ r = 3 ^ r - 1) →
      ∃ j : Fin m, 5 * 3 ^ (r - 1) ≤ 3 * c.a j) ∧
    ((∀ q : ℕ, q % 4 = 1 → ¬ ∀ j : Fin m, ∃ e : ℕ, c.x j = q ^ e) ∧
     (∀ q r v : ℕ, q % 4 = 3 → 2 ≤ r → r ≤ v → 2 ^ v ∣ q + 1 → ¬ 2 ^ (v + 1) ∣ q + 1 →
        3 * v < 5 * 3 ^ (r - 1) → (3 ^ r ∣ q - 1 ∨ 3 ^ r ∣ q + 1) →
        ¬ ∀ j : Fin m, ∃ e : ℕ, c.x j = q ^ e)) ∧
    (∀ (q : ℕ) (hq : Nat.Prime q) (j : Fin m), q ∣ c.x j + 1 →
      (q % 8 = 7 → @legendreSym q ⟨hq⟩ (c.x (nextIdxW42 c.hm j)) = -1 ∧
        ∀ y t : ℕ, 1 ≤ t → c.x (nextIdxW42 c.hm j) ≠ y ^ (2 * t)) ∧
      (q % 8 = 5 → IsSquare (c.x (nextIdxW42 c.hm j) : ZMod q) → 2 ∣ c.d j) ∧
      (q % 8 = 3 → IsSquare (c.x (nextIdxW42 c.hm j) : ZMod q) → c.d j % 2 = 1)) ∧
    (∀ (j : Fin m) (n : ℕ), c.x j = 2 ^ n - 1 →
      (n % 2 = 1 ∧ 3 ≤ n ∧ c.a j = n ∧ c.d j = 1 ∧
        c.x (nextIdxW42 c.hm j) % 4 = 1 ∧ c.a (nextIdxW42 c.hm j) = 1) ∧
      ∀ n' : ℕ, c.x (nextIdxW42 c.hm j) ≠ 2 ^ n' - 1) := by
  -- Part 1: All-1 mod 4 smooth annihilation
  have hsm4 : ¬ ∀ j : Fin m, ∀ p : ℕ, Nat.Prime p → p ∣ c.x j → p % 4 = 1 := by
    intro hall
    obtain ⟨j, hj⟩ := circuit_exists_non_descent_w42 c
    have hx4 : c.x j % 4 = 1 := smooth_mod4_one_w42 (c.x j) (by have := c.hx_ge3 j; omega) (hall j)
    have ha1 : c.a j = 1 := by
      by_contra hne
      have h4 : 4 ∣ c.x j + 1 := dvd_trans (Nat.pow_dvd_pow 2 (by have := c.ha_pos j; omega : 2 ≤ c.a j)) (c.hx_val j).1
      omega
    exact absurd hj (not_le.mpr (universal_strict_descent_lin_w42 c j (by have := c.hd_pos j; omega)))
  -- Part 2: All-±1 mod 3^r smooth exponential barrier
  have hsm3r : ∀ r : ℕ, 2 ≤ r →
      (∀ j : Fin m, ∀ p : ℕ, Nat.Prime p → p ∣ c.x j → p % 3 ^ r = 1 ∨ p % 3 ^ r = 3 ^ r - 1) →
      ∃ j : Fin m, 5 * 3 ^ (r - 1) ≤ 3 * c.a j := by
    intro r hr hall
    have hM3 : 3 ≤ 3 ^ r := le_trans (by decide : 3 ≤ 3 ^ 2) (Nat.pow_le_pow_right (by decide) hr)
    have hpm : ∀ j : Fin m, 3 ^ r ∣ c.x j - 1 ∨ 3 ^ r ∣ c.x j + 1 := by
      intro j
      have hx1 : 1 ≤ c.x j := by have := c.hx_ge3 j; omega
      rcases smooth_mod_pm1_w42 (3 ^ r) hM3 (c.x j) hx1 (hall j) with h1 | h2
      · left; exact ⟨c.x j / 3 ^ r, by have := Nat.div_add_mod (c.x j) (3 ^ r); omega⟩
      · right; exact ⟨c.x j / 3 ^ r + 1, by have h := Nat.div_add_mod (c.x j) (3 ^ r); rw [mul_add, mul_one]; omega⟩
    exact ((universal_zero_census_mod_three_pow_r_valley_carry_rigidity_and_tower_barriers.2 c).2.2.2.1 r hr hpm).2
  -- Part 3: Pure single-base power {q^e} total annihilation
  have hbase1 : ∀ q : ℕ, q % 4 = 1 → ¬ ∀ j : Fin m, ∃ e : ℕ, c.x j = q ^ e := by
    intro q hq4 hall
    obtain ⟨j, hj⟩ := circuit_exists_non_descent_w42 c
    obtain ⟨e, he⟩ := hall j
    have hx4 : c.x j % 4 = 1 := by rw [he, Nat.pow_mod, hq4, one_pow]; rfl
    have ha1 : c.a j = 1 := by
      by_contra hne
      have h4 : 4 ∣ c.x j + 1 := dvd_trans (Nat.pow_dvd_pow 2 (by have := c.ha_pos j; omega : 2 ≤ c.a j)) (c.hx_val j).1
      omega
    exact absurd hj (not_le.mpr (universal_strict_descent_lin_w42 c j (by have := c.hd_pos j; omega)))
  have hbase3 : ∀ q r v : ℕ, q % 4 = 3 → 2 ≤ r → r ≤ v → 2 ^ v ∣ q + 1 → ¬ 2 ^ (v + 1) ∣ q + 1 →
      3 * v < 5 * 3 ^ (r - 1) → (3 ^ r ∣ q - 1 ∨ 3 ^ r ∣ q + 1) →
      ¬ ∀ j : Fin m, ∃ e : ℕ, c.x j = q ^ e := by
    intro q r v hq4 hr hrv h2v h2v1 hlt_v hq3r hall
    have hM3 : 3 ≤ 3 ^ r := le_trans (by decide : 3 ≤ 3 ^ 2) (Nat.pow_le_pow_right (by decide) hr)
    -- Every valley satisfies x_j ≡ ±1 (mod 3^r) AND c.a j ≤ v!
    have hpm : ∀ j : Fin m, 3 ^ r ∣ c.x j - 1 ∨ 3 ^ r ∣ c.x j + 1 := by
      intro j
      obtain ⟨e, he⟩ := hall j
      have hge1 : 1 ≤ c.x j := by have := c.hx_ge3 j; omega
      rcases hq3r with hm | hp
      · left
        have hq_Z : ((3 ^ r : ℕ) : ℤ) ∣ (q : ℤ) - 1 := by
          have := Int.ofNat_dvd.mpr hm; rwa [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one] at this
        have hZ : ((3 ^ r : ℕ) : ℤ) ∣ (q : ℤ) ^ e - 1 := by
          rw [geom_sum_sub_one_int_w42]; exact dvd_mul_of_dvd_left hq_Z _
        have hcast : ((c.x j - 1 : ℕ) : ℤ) = (q : ℤ) ^ e - 1 := by
          rw [Nat.cast_sub hge1, he]; push_cast; rfl
        rw [← hcast] at hZ; exact Int.ofNat_dvd.mp hZ
      · have hq_Z : ((3 ^ r : ℕ) : ℤ) ∣ (q : ℤ) + 1 := by exact_mod_cast hp
        by_cases he_even : e % 2 = 0
        · left
          have hq2 : ((3 ^ r : ℕ) : ℤ) ∣ (q : ℤ) ^ 2 - 1 := by
            rw [show (q : ℤ) ^ 2 - 1 = ((q : ℤ) - 1) * ((q : ℤ) + 1) by ring]
            exact dvd_mul_of_dvd_right hq_Z _
          have he2 : e = 2 * (e / 2) := by omega
          have hZ : ((3 ^ r : ℕ) : ℤ) ∣ (q : ℤ) ^ e - 1 := by
            rw [he2, pow_mul, geom_sum_sub_one_int_w42]; exact dvd_mul_of_dvd_left hq2 _
          have hcast : ((c.x j - 1 : ℕ) : ℤ) = (q : ℤ) ^ e - 1 := by
            rw [Nat.cast_sub hge1, he]; push_cast; rfl
          rw [← hcast] at hZ; exact Int.ofNat_dvd.mp hZ
        · right
          have he_odd : e % 2 = 1 := by omega
          have hfac := alt_cyclotomic_exact_w42 (z := q) he_odd
          rw [he, ← hfac.1]; exact dvd_mul_of_dvd_left hp _
    have ha_le_v : ∀ j : Fin m, c.a j ≤ v := by
      intro j
      obtain ⟨e, he⟩ := hall j
      by_cases he_even : e % 2 = 0
      · have he2 : e = 2 * (e / 2) := by omega
        have hx4 : c.x j % 4 = 1 := by
          rw [he, he2, pow_mul, Nat.pow_mod]
          have hq2 : q ^ 2 % 4 = 1 := by rw [sq, Nat.mul_mod, hq4]
          rw [hq2, one_pow]; rfl
        have ha1 : c.a j = 1 := by
          by_contra hne
          have h4 : 4 ∣ c.x j + 1 := dvd_trans (Nat.pow_dvd_pow 2 (by have := c.ha_pos j; omega : 2 ≤ c.a j)) (c.hx_val j).1
          omega
        omega
      · have he_odd : e % 2 = 1 := by omega
        have hv_pres := ((universal_zero_census_all_kth_power_two_adic_dichotomy_and_three_pow_s_tower.2 c).2.1 e he_odd).1 j q he
        by_contra hgt
        exact h2v1 (dvd_trans (Nat.pow_dvd_pow 2 (by omega : v + 1 ≤ c.a j)) hv_pres.1)
    obtain ⟨j, hj⟩ := ((universal_zero_census_mod_three_pow_r_valley_carry_rigidity_and_tower_barriers.2 c).2.2.2.1 r hr hpm).2
    have := ha_le_v j
    omega
  -- Part 4: Universal mod 8 prime-carry Legendre obstruction
  have hleg : ∀ (q : ℕ) (hq : Nat.Prime q) (j : Fin m), q ∣ c.x j + 1 →
      (q % 8 = 7 → @legendreSym q ⟨hq⟩ (c.x (nextIdxW42 c.hm j)) = -1 ∧
        ∀ y t : ℕ, 1 ≤ t → c.x (nextIdxW42 c.hm j) ≠ y ^ (2 * t)) ∧
      (q % 8 = 5 → IsSquare (c.x (nextIdxW42 c.hm j) : ZMod q) → 2 ∣ c.d j) ∧
      (q % 8 = 3 → IsSquare (c.x (nextIdxW42 c.hm j) : ZMod q) → c.d j % 2 = 1) := by
    intro q hq j hqx1
    have : Fact q.Prime := ⟨hq⟩
    -- Common helper: when q is odd and q ∣ c.x j + 1, legendreSym q (2^(d_j) * x_{j+1}) = legendreSym q (-1)!
    have hleg_eq : q % 2 = 1 →
        (legendreSym q 2) ^ (c.d j) * legendreSym q (c.x (nextIdxW42 c.hm j)) = legendreSym q (-1) := by
      intro hq_odd
      have hexact := valley_carry_exact_w42 c j
      have hcop : Nat.Coprime q (2 ^ (c.a j)) := by
        apply Nat.Coprime.pow_right
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (by decide)]; omega
      have hqu : q ∣ valleyOddQuotW42 c j := by
        rw [← hexact.1] at hqx1; exact hcop.dvd_of_dvd_mul_left hqx1
      have hq_step : q ∣ 2 ^ (c.d j) * c.x (nextIdxW42 c.hm j) + 1 := by
        rw [hexact.2.2]; exact dvd_mul_of_dvd_right hqu _
      have hmod : (((2 : ℤ) ^ (c.d j) * (c.x (nextIdxW42 c.hm j) : ℤ)) : ZMod q) = (-1 : ZMod q) := by
        have h0 : ((2 ^ (c.d j) * c.x (nextIdxW42 c.hm j) + 1 : ℕ) : ZMod q) = 0 :=
          (ZMod.natCast_eq_zero_iff _ q).mpr hq_step
        push_cast at h0 ⊢
        exact eq_neg_of_add_eq_zero_left h0
      have hls : legendreSym q ((2 : ℤ) ^ (c.d j) * (c.x (nextIdxW42 c.hm j) : ℤ)) = legendreSym q (-1) := by
        change quadraticChar (ZMod q) _ = quadraticChar (ZMod q) _
        push_cast at hmod ⊢
        rw [hmod]
      have hpow_leg : legendreSym q ((2 : ℤ) ^ (c.d j)) = (legendreSym q 2) ^ (c.d j) := by
        change quadraticChar (ZMod q) _ = (quadraticChar (ZMod q) _) ^ (c.d j)
        rw [Int.cast_pow, map_pow]
      rw [legendreSym.mul, hpow_leg] at hls
      exact hls
    have hx_ne0 : q % 2 = 1 → ((c.x (nextIdxW42 c.hm j) : ℤ) : ZMod q) ≠ 0 := by
      intro hq_odd h0
      have hqx : q ∣ c.x (nextIdxW42 c.hm j) := by
        have : ((c.x (nextIdxW42 c.hm j) : ℕ) : ZMod q) = 0 := by simpa using h0
        exact (ZMod.natCast_eq_zero_iff _ q).mp this
      have hexact := valley_carry_exact_w42 c j
      have hcop : Nat.Coprime q (2 ^ (c.a j)) := by
        apply Nat.Coprime.pow_right
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (by decide)]; omega
      have hqu : q ∣ valleyOddQuotW42 c j := by
        rw [← hexact.1] at hqx1; exact hcop.dvd_of_dvd_mul_left hqx1
      have hq_step : q ∣ 2 ^ (c.d j) * c.x (nextIdxW42 c.hm j) + 1 := by
        rw [hexact.2.2]; exact dvd_mul_of_dvd_right hqu _
      have hq1 : q ∣ 1 := by
        have h1 : q ∣ (2 ^ (c.d j) * c.x (nextIdxW42 c.hm j) + 1) - 2 ^ (c.d j) * c.x (nextIdxW42 c.hm j) :=
          Nat.dvd_sub hq_step (dvd_mul_of_dvd_right hqx (2 ^ (c.d j)))
        have hsub : 2 ^ (c.d j) * c.x (nextIdxW42 c.hm j) + 1 - 2 ^ (c.d j) * c.x (nextIdxW42 c.hm j) = 1 := by omega
        rwa [hsub] at h1
      exact hq.ne_one (Nat.dvd_one.mp hq1)
    refine ⟨fun h7 => ?_, fun h5 hsq => ?_, fun h3 hsq => ?_⟩
    · have hq_odd : q % 2 = 1 := by omega
      have hL := legendreSym_neg_one_and_two_w42 hq hq_odd
      have heq := hleg_eq hq_odd
      rw [hL.2.2.1 (Or.inr h7), one_pow, one_mul, hL.2.1 (by omega)] at heq
      refine ⟨heq, fun y t ht hxy => ?_⟩
      have hsq_next : IsSquare (((c.x (nextIdxW42 c.hm j) : ℤ) : ZMod q)) := by
        refine ⟨(y ^ t : ZMod q), ?_⟩
        have h1 : c.x (nextIdxW42 c.hm j) = y ^ t * y ^ t := by rw [hxy, mul_comm 2 t, pow_mul, sq]
        push_cast [h1]; rfl
      have h1_leg : legendreSym q (c.x (nextIdxW42 c.hm j)) = 1 :=
        (legendreSym.eq_one_iff q (hx_ne0 hq_odd)).mpr hsq_next
      omega
    · have hq_odd : q % 2 = 1 := by omega
      have hL := legendreSym_neg_one_and_two_w42 hq hq_odd
      have heq := hleg_eq hq_odd
      have h1_leg : legendreSym q (c.x (nextIdxW42 c.hm j)) = 1 :=
        (legendreSym.eq_one_iff q (hx_ne0 hq_odd)).mpr (by simpa using hsq)
      rw [hL.2.2.2 (Or.inr h5), h1_leg, mul_one, hL.1 (by omega)] at heq
      by_contra hodd
      have hd_odd : Odd (c.d j) := Nat.odd_iff.mpr (by omega)
      rw [hd_odd.neg_one_pow] at heq
      omega
    · have hq_odd : q % 2 = 1 := by omega
      have hL := legendreSym_neg_one_and_two_w42 hq hq_odd
      have heq := hleg_eq hq_odd
      have h1_leg : legendreSym q (c.x (nextIdxW42 c.hm j)) = 1 :=
        (legendreSym.eq_one_iff q (hx_ne0 hq_odd)).mpr (by simpa using hsq)
      rw [hL.2.2.2 (Or.inl h3), h1_leg, mul_one, hL.2.1 (by omega)] at heq
      by_contra heven
      have hd_even : Even (c.d j) := Nat.even_iff.mpr (by omega)
      rw [hd_even.neg_one_pow] at heq
      omega
  -- Part 5: Universal Mersenne-valley rigidity
  have hmers : ∀ (j : Fin m) (n : ℕ), c.x j = 2 ^ n - 1 →
      (n % 2 = 1 ∧ 3 ≤ n ∧ c.a j = n ∧ c.d j = 1 ∧
        c.x (nextIdxW42 c.hm j) % 4 = 1 ∧ c.a (nextIdxW42 c.hm j) = 1) ∧
      ∀ n' : ℕ, c.x (nextIdxW42 c.hm j) ≠ 2 ^ n' - 1 := by
    intro j n hxn
    have hge5 := (valley_not_dvd_three_w42 c j).2
    have hnd3 := (valley_not_dvd_three_w42 c j).1
    have hn3 : 3 ≤ n := by
      by_contra hlt
      have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
      rcases this with rfl | rfl | rfl <;> norm_num at hxn <;> omega
    have hn_odd : n % 2 = 1 := by
      by_contra h
      have hn2 : n = 2 * (n / 2) := by omega
      have h2n_mod3 : 2 ^ n % 3 = 1 := by rw [hn2, pow_mul, Nat.pow_mod]; norm_num
      have h1le : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by decide)
      apply hnd3
      exact Nat.dvd_of_mod_eq_zero (by rw [hxn]; omega)
    have hx1 : c.x j + 1 = 2 ^ n := by
      have h1le : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by decide)
      omega
    have han : c.a j = n := by
      have hval := c.hx_val j
      rw [hx1] at hval
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hval.2 (Nat.pow_dvd_pow 2 (by omega))
      · have := Nat.le_of_dvd (by positivity) hval.1
        have hlt2 : 2 ^ n < 2 ^ (c.a j) := Nat.pow_lt_pow_right (by decide) hgt
        omega
    have hexact := valley_carry_exact_w42 c j
    have hu1 : valleyOddQuotW42 c j = 1 := by
      have hm := hexact.1
      rw [han, hx1] at hm
      exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ n) (by simpa using hm)
    have hcar := hexact.2.2
    rw [han, hu1, mul_one] at hcar
    have h3n_mod8 : 3 ^ n % 8 = 3 := by
      have hn2 : n = 2 * (n / 2) + 1 := by omega
      rw [hn2, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
    have hd1 : c.d j = 1 := by
      by_contra hne
      have hd2 : 2 ≤ c.d j := by have := c.hd_pos j; omega
      have h4 : 4 ∣ 2 ^ (c.d j) := Nat.pow_dvd_pow 2 hd2
      have h0 : (2 ^ (c.d j) * c.x (nextIdxW42 c.hm j)) % 4 = 0 :=
        Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h4 _)
      have hcar4 : (2 ^ (c.d j) * c.x (nextIdxW42 c.hm j) + 1) % 4 = 3 := by
        rw [hcar]; omega
      omega
    rw [hd1, pow_one] at hcar
    have hxnext4 : c.x (nextIdxW42 c.hm j) % 4 = 1 := by omega
    have hanext1 : c.a (nextIdxW42 c.hm j) = 1 := by
      by_contra hne
      have h4 : 4 ∣ c.x (nextIdxW42 c.hm j) + 1 :=
        dvd_trans (Nat.pow_dvd_pow 2 (by have := c.ha_pos (nextIdxW42 c.hm j); omega : 2 ≤ c.a (nextIdxW42 c.hm j)))
          (c.hx_val (nextIdxW42 c.hm j)).1
      omega
    refine ⟨⟨hn_odd, hn3, han, hd1, hxnext4, hanext1⟩, fun n' hbad => ?_⟩
    have hge5' := (valley_not_dvd_three_w42 c (nextIdxW42 c.hm j)).2
    have hn'3 : 3 ≤ n' := by
      by_contra hlt
      have : n' = 0 ∨ n' = 1 ∨ n' = 2 := by omega
      rcases this with rfl | rfl | rfl <;> norm_num at hbad <;> omega
    have h4n' : 4 ∣ 2 ^ n' := by simpa using Nat.pow_dvd_pow 2 (by omega : 2 ≤ n')
    have h1le' : 1 ≤ 2 ^ n' := Nat.one_le_pow _ _ (by decide)
    have hmod4' : (2 ^ n' - 1) % 4 = 3 := by
      have h0 : 2 ^ n' % 4 = 0 := Nat.mod_eq_zero_of_dvd h4n'
      omega
    rw [hbad] at hxnext4
    omega
  exact ⟨hsm4, hsm3r, ⟨hbase1, hbase3⟩, hleg, hmers⟩

-- ============================================================================
-- §6. HEADLINE THEOREM 6: MANDATORY 12-WITNESS MULTI-SYSTEM & SHARP ATTAINMENT
--     FALSIFICATION + UNIFIED WAVE 42 MASTER CAPSTONE
-- ============================================================================

/-- **Headline Theorem 6 (Mandatory 12-Witness Multi-System & Sharp Attainment Falsification)**:
1–3. **Trivial & Negative `ℤ` `3x + 1` falsification**: `{1}` (`1 = 1^k`, `1 ≡ 1 mod 3^r`), `{-1}`
   (`-1 = (-1)^(2t+1)`, `-1 ≡ -1 mod 3^r`), `{-5, -7}` (`-7 = -(2^3 - 1)`), &
   `{-17, -25, -37, -55, -41, -61, -91}` (`-25 = -(5^2)`, `-17 ≡ 1 mod 9`);
4–5. **`3x - 1` falsification**: `{5, 7}` (`5 ≡ 1 mod 4`, `7 = 2^3 - 1` Mersenne) &
   `{17, 25, 37, 55, 41, 61, 91}` (`25 = 5^2`, `17 ≡ 8 mod 9`);
6–7. **`5x + 1` falsification**: `{1, 3}` (`1 = 1^k`, `3 = 2^2 - 1`) & `{17, 43, 27}` (`27 = 3^3`);
8–9. **`3x + 5` falsification**: `{1}` (`3*1+5 = 8*1`), `{19, 31, 49}` (`49 = 7^2`, `31 = 2^5 - 1`),
   & `{23, 37, 29}` (all `3` prime!);
10. **`ℤ_{(2)}` rational falsification**: `{1/5}`, `{5/7, 11/7}`, & `{1/13}`;
11–12. **Exact Sharp Attainment of Surviving `y^6 + c_0` (`c_0 % 9 ∈ {3, 4}`) & `y^36 + c_0` (`c_0 % 27 ∈ {12, 13}`) Classes**:
   `c_0 = 5818 ≡ 4 (mod 9)` (`9*(1^6 + 5818) + 5 = 8*(3^6 + 5818)`),
   `c_0 = 124986 ≡ 3 (mod 9)` (`9*(1^6 + 124986) + 5 = 8*(5^6 + 124986)`),
   plus exact `mod 27` carry-match `27 ∣ 2*(1 + 12) + 1` & `27 ∣ 2*(0 + 13) + 1`! -/
theorem wave42_mandatory_multi_system_and_sharp_attainment_falsification :
    (3 * 1 + 1 = 4 * 1 ∧ 3 * (-1 : ℤ) + 1 = 2 * (-1 : ℤ)) ∧
    (3 * (-5 : ℤ) + 1 = 2 * (-7 : ℤ) ∧ 3 * (-7 : ℤ) + 1 = 4 * (-5 : ℤ)) ∧
    (3 * (-17 : ℤ) + 1 = 2 * (-25 : ℤ) ∧ 3 * (-25 : ℤ) + 1 = 2 * (-37 : ℤ) ∧
      3 * (-37 : ℤ) + 1 = 2 * (-55 : ℤ) ∧ 3 * (-55 : ℤ) + 1 = 4 * (-41 : ℤ) ∧
      3 * (-41 : ℤ) + 1 = 2 * (-61 : ℤ) ∧ 3 * (-61 : ℤ) + 1 = 2 * (-91 : ℤ) ∧
      3 * (-91 : ℤ) + 1 = 16 * (-17 : ℤ)) ∧
    (3 * 5 - 1 = 2 * 7 ∧ 3 * 7 - 1 = 4 * 5 ∧ 7 = 2 ^ 3 - 1) ∧
    (3 * 17 - 1 = 2 * 5 ^ 2 ∧ 3 * 5 ^ 2 - 1 = 2 * 37 ∧ 3 * 37 - 1 = 2 * 55 ∧
      3 * 55 - 1 = 4 * 41 ∧ 3 * 41 - 1 = 2 * 61 ∧ 3 * 61 - 1 = 2 * 91 ∧ 3 * 91 - 1 = 16 * 17) ∧
    (5 * 1 + 1 = 2 * 3 ∧ 5 * 3 + 1 = 16 * 1) ∧
    (5 * 17 + 1 = 2 * 43 ∧ 5 * 43 + 1 = 8 * 3 ^ 3 ∧ 5 * 3 ^ 3 + 1 = 8 * 17) ∧
    (3 * 1 + 5 = 8 * 1 ∧ 3 * 19 + 5 = 2 * 31 ∧ 3 * 31 + 5 = 2 * 7 ^ 2 ∧ 3 * 7 ^ 2 + 5 = 8 * 19) ∧
    (3 * 23 + 5 = 2 * 37 ∧ 3 * 37 + 5 = 4 * 29 ∧ 3 * 29 + 5 = 4 * 23) ∧
    (3 * (1 / 5 : ℚ) + 1 = 8 * (1 / 5 : ℚ) ∧ 3 * (1 / 13 : ℚ) + 1 = 16 * (1 / 13 : ℚ) ∧
      3 * (5 / 7 : ℚ) + 1 = 2 * (11 / 7 : ℚ) ∧ 3 * (11 / 7 : ℚ) + 1 = 8 * (5 / 7 : ℚ)) ∧
    (9 * (1 ^ 6 + 5818) + 5 = 8 * (3 ^ 6 + 5818) ∧ 5818 % 8 = 2 ∧ 5818 % 9 = 4 ∧
      9 * (1 ^ 6 + 124986) + 5 = 8 * (5 ^ 6 + 124986) ∧ 124986 % 8 = 2 ∧ 124986 % 9 = 3) ∧
    (27 ∣ 2 * (1 + 12) + 1 ∧ 27 ∣ 2 * (0 + 13) + 1 ∧
      (12 : ℤ) % 27 = 12 ∧ (13 : ℤ) % 27 = 13) := by
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by decide, by decide, by norm_num, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide⟩⟩

/-- **Unified Wave 42 Master Capstone**: bundles the complete general `mod 3^r` valley-carry rigidity &
exponential tower barriers (`∀ r ≥ 1`, `15/18` `mod 27`), universal `2^s`/`3^s`/even-odd `k`-th power dichotomy
(`100%` even-power kill + sharp `5 * 3^s < 3 * a_j` tower), universal arbitrary odd-prime `p ∣ k` cyclotomic &
non-Wieferich `p^s`-adic carry-locks (all `a_j ≥ 1`, `p ∈ {3..31}`), arbitrary-offset `y^k + c_0` (`7/9` for `y^6`,
`25/27` for `y^36`) & `y^k - 2` exponential tower, prime-factorization / smooth / single-base `{q^e}` / `mod 8`
Legendre / Mersenne-valley obstructions, and the 12-witness falsification! -/
theorem universal_zero_census_wave42_master_capstone :
    (∀ r : ℕ, 1 ≤ r →
      (∀ k : ℕ, 3 ^ r ∣ 2 ^ k - 1 ↔ 2 * 3 ^ (r - 1) ∣ k) ∧
      ∀ u : ℕ, ¬ 3 ∣ u → ∃! δ : ℕ, 1 ≤ δ ∧ δ ≤ 2 * 3 ^ (r - 1) ∧ 3 ^ r ∣ 2 ^ δ * u + 1) ∧
    (∀ {m : ℕ} (c : MCircuitW42 m),
      (∀ r : ℕ, 1 ≤ r → (∀ j : Fin m, 3 ^ r ∣ c.x j + 1) → ∃ j : Fin m, 10 * 3 ^ (r - 1) ≤ 3 * c.a j) ∧
      ((∀ j : Fin m, c.x j % 16 = 7) → ∃ j : Fin m, c.x j % 27 = 13 ∧ c.x j % 432 = 391) ∧
      (∀ (k : ℕ), 2 ≤ k → 2 ∣ k → ¬ ∀ j : Fin m, ∃ y : ℕ, c.x j = y ^ k) ∧
      (∀ (s k : ℕ), 1 ≤ s → 3 ^ s ∣ k → (∀ j : Fin m, ∃ y : ℕ, c.x j = y ^ k) →
        ∃ j : Fin m, 5 * 3 ^ s < 3 * c.a j) ∧
      (∀ (s k : ℕ) (j : Fin m) (y : ℕ), 1 ≤ s → 2 * 3 ^ s ∣ k → c.x (nextIdxW42 c.hm j) = y ^ k →
        s + 1 ≤ c.a j → c.d j % (2 * 3 ^ s) = 3 ^ s) ∧
      (∀ {p k : ℕ}, Nat.Prime p → p % 2 = 1 → k % 2 = 1 → p ∣ k →
        ∀ (j : Fin m) (y w : ℕ) (q : ℕ), c.x j = y ^ k → c.x (nextIdxW42 c.hm j) = w ^ p →
          Nat.Prime q → q ≠ p → q ∣ altCyclotomicW42 p (y ^ (k / p)) →
          ¬ q ∣ 2 ^ ((q - 1) / p) - 1 → p ∣ c.d j ∧ p ≤ c.d j) ∧
      (∀ {p s k : ℕ}, Nat.Prime p → p % 2 = 1 → ¬ p ^ 2 ∣ 2 ^ (p - 1) - 1 →
        1 ≤ s → k % 2 = 1 → p ^ s ∣ k →
        ∀ (j : Fin m) (y y' : ℕ), c.x j = y ^ k → c.x (nextIdxW42 c.hm j) = y' ^ k → p ∣ y + 1 →
          p ^ s ∣ c.d j ∧ p ^ s ≤ c.d j) ∧
      (∀ c0 : ℤ, c0 % 16 = 6 → (∀ j : Fin m, ∃ y : ℕ, (c.x j : ℤ) = (y : ℤ) ^ 36 + c0) →
        c0 % 27 = 12 ∨ c0 % 27 = 13) ∧
      (¬ ∀ j : Fin m, ∀ p : ℕ, Nat.Prime p → p ∣ c.x j → p % 4 = 1) ∧
      (∀ (q : ℕ) (hq : Nat.Prime q) (j : Fin m), q ∣ c.x j + 1 → q % 8 = 7 →
        @legendreSym q ⟨hq⟩ (c.x (nextIdxW42 c.hm j)) = -1) ∧
      (∀ (j : Fin m) (n n' : ℕ), c.x j = 2 ^ n - 1 → c.x (nextIdxW42 c.hm j) ≠ 2 ^ n' - 1)) ∧
    (3 * (-17 : ℤ) + 1 = 2 * (-25 : ℤ) ∧ 3 * 5 - 1 = 2 * 7 ∧ 5 * 43 + 1 = 8 * 3 ^ 3 ∧
      3 * 31 + 5 = 2 * 7 ^ 2 ∧ 9 * (1 ^ 6 + 5818) + 5 = 8 * (3 ^ 6 + 5818) ∧
      9 * (1 ^ 6 + 124986) + 5 = 8 * (5 ^ 6 + 124986)) := by
  have h1 := universal_zero_census_mod_three_pow_r_valley_carry_rigidity_and_tower_barriers
  have h2 := universal_zero_census_all_kth_power_two_adic_dichotomy_and_three_pow_s_tower
  have h3 := universal_zero_census_arbitrary_odd_prime_cyclotomic_and_non_wieferich_carry_locks
  have h6 := wave42_mandatory_multi_system_and_sharp_attainment_falsification
  refine ⟨fun r hr => ⟨(h1.1 r hr).1, (h1.1 r hr).2.2⟩, fun c => ?_,
    ⟨h6.2.2.1.1, h6.2.2.2.1.1, h6.2.2.2.2.2.2.1.2.1, h6.2.2.2.2.2.2.2.1.2.2.1,
     h6.2.2.2.2.2.2.2.2.2.2.1.1, h6.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1⟩⟩
  have h4 := universal_zero_census_arbitrary_offset_kth_power_annihilation_and_minus_two_tower c
  have h5 := universal_zero_census_prime_factorization_smooth_single_base_legendre_and_mersenne_obstructions c
  exact ⟨fun r hr hall => ((h1.2 c).2.2.1 r hr hall).2,
    (h1.2 c).2.2.2.2.2.2.2.2.2.2,
    fun k hk2 h2k => ((h2.2 c).1 k hk2 h2k).2,
    fun s k hs h3sk => ((h2.2 c).2.2 s k hs h3sk).2.1,
    fun s k j y hs h23sk hxy ha =>
      ((h2.2 c).2.2 s k hs (dvd_trans (dvd_mul_left (3 ^ s) 2) h23sk)).2.2 h23sk j y hxy ha,
    fun hp hpo hko hpk j y w q hxy hxw hq hqne hqphi hnr =>
      (((h3.1 c hp hpo hko hpk j y hxy).2 q hq hqne hqphi).2 w hxw).2 hnr,
    fun hp hpo hnw hs hko hpsk => (h3.2.1 c hp hpo hnw hs hko hpsk).1,
    h4.2.2.1.2,
    h5.1,
    fun q hq j hqx hq7 => ((h5.2.2.2.1 q hq j hqx).1 hq7).1,
    fun j n n' hxn => (h5.2.2.2.2 j n hxn).2 n'⟩

end UniversalZeroCensusModThreePowRAllKthPowerAndPrimeObstructions
end
