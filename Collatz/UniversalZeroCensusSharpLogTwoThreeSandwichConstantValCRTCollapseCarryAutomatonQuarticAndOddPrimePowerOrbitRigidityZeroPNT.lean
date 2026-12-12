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

namespace UniversalZeroCensusSharpSandwichConstantValCRTCarryAutomatonAndPowerOrbits

/-!
# Phase 25 Pillar 2 — Wave 43 (`100%` ZERO-CENSUS Pure `ℕ / ℤ / ℚ` Algebraic Number Theory):
# Pure-`ℕ` Sharp `38/65 < B/K` & `10/17` Universal Strict-Descent Sandwich (`0` `ℝ`, `0` `Real.log`!),
# Universal Constant-`a_j = v` CRT Exponential Collapse (`v = 1..5` + Zero `1`-Circuits for `a_0 ≤ 28`),
# Exact `u_j` `2`-Step Carry-Automaton Rigidity, Quartic / `2^s`-th Power `q x ± 1` Annihilation via `r ≡ 5 (mod 8)`,
# Arbitrary Odd-Prime `p`-th Power `q x ± 1` (Cubic & Quintic) Kill, & `2`-Step `3x ± 1` Cube-Target Lock!

## 100% Pure-Theory Standalone Architecture (`0` Census, `0` `Collatz/` Deps, `0` `ℝ`, `0` Baker/PNT/Sieves)
- **§1. Pure-`ℕ` Sharp `38/65`–`10/17` Circuit Sandwich (`0` `ℝ`, `0` `Real.log`!)**:
  - Exact global product identity `2^(K+B) * ∏ x_j = ∏ (3^(a_j) x_j + (3^(a_j) - 2^(a_j)))` ⇒ `3^K < 2^(K+B)`
    ⇒ **`7 * K < 12 * B`** (`0.583333`) AND **`38 * K < 65 * B`** (`0.584615` vs `log_2(3/2) = 0.584963` via `2^103 < 3^65`);
  - Exact 3-line pure-`ℕ` induction proving `3^a ≤ (2^a - 1) * 2^d` for ALL `10 * a ≤ 17 * d` (except `a = d = 1`)
    ⇒ **zero-loss universal strict descent `10 * c.a j ≤ 17 * c.d j → c.x (next j) < c.x j`** (`0.588235`, tightening
    Wave 42's `3/5` by `77%` of the gap to `log_2(3/2)`!);
  - Two-sided circuit sandwich (`∃ j1, 17 * d_{j1} < 10 * a_{j1}` AND `∃ j2, 38 * a_{j2} < 65 * d_{j2}`),
    plus sharpened one-line `mod 3^r` exponential barriers (`34 * 3^(r-1) < 10 * a_j` & `17 * 3^(r-1) < 10 * a_j`)!
- **§2. Universal Constant-`a_j = v` CRT Collapse (`∀ v ≥ 1`), Zero `1`-Circuits (`a_0 ≤ 28`), & Exact `u_j` Carry-Automaton**:
  - `v = 1` `100%` killed; ANY `v ≥ 2`: `∃ j1, 17 * d_{j1} < 10 * v ∧ 3^v ∣ 2^(d_{j1}) x_{j1+1} + 1` AND `∃ j2, 38 * v < 65 * d_{j2}`;
  - **Zero `1`-Circuits for ALL `a_0 ≤ 28`**: pure-`ℕ` `38/65 < d/v < 10/17` gap forces `29 ≤ c.a 0` on EVERY `1`-circuit
    and forces `2 ≤ m ∧ ∃ j1 j2, c.d j1 < c.d j2` on EVERY constant-`a_j = v` circuit with `v ≤ 28`!
  - Explicit sharp CRT collapses: `v = 2` (`x % 72 = 67`, `83.33%` killed), `v = 3` (`x % 432 = 391`, `94.44%` killed),
    `v = 4` (`x % 2592 ∈ {911, 1903}`, `96.30%` killed), `v = 5` (`x % 15552 ∈ {607, 12575}`, `98.77%` killed)!
  - Exact `u_j → u_{j+1}` recurrence `2^(d_j + a_{j+1}) u_{j+1} = 3^(a_j) u_j + (2^(d_j) - 1)`, exact valuation
    `v_2(3^(a_j) u_j - 1) = d_j`, `mod 4` switch `d_j = 1 ↔ (3^(a_j) u_j) % 4 = 3`, & `2`-step `3^(a_j + a_{j+1})` carry law!
- **§3. Universal Quartic & `2^s`-th Power (`s ≥ 2`) `q x ± 1` Annihilation via `r ≡ 5 (mod 8)`**:
  - For ANY odd `q`, ANY prime `r ∣ q` with `r % 8 = 5`, and ANY `s ≥ 2`:
    `q x + 1 = 2^v y^(2^s) → 4 ∣ v` AND `q x = 2^v y^(2^s) + 1 → v % 4 = 2`;
  - Total `1`-step annihilation: `q % 16 ≠ 15 → q y_0^(2^s) + 1 ≠ 2^v y_1^(2^s)` (`100%` of primes `q ≡ 5 mod 8`!)
    AND `q % 16 ≠ 1 ∧ q % 16 ≠ 5 → q y_0^(2^s) ≠ 2^v y_1^(2^s) + 1` (`100%` of primes `q ≡ 13 mod 16`!)!
- **§4. Universal Arbitrary Odd-Prime `p`-th Power `q x ± 1` Lock & Cubic (`q ≡ 4,5 mod 9`) / Quintic (`8/20 mod 25`) Annihilation**:
  - For ANY odd prime `p` and ANY prime `r ∣ q` with `r % (2p) = 1` & `¬ r ∣ 2^((r-1)/p) - 1`: `q x ± 1 = 2^v y^p → p ∣ v`;
  - Total cubic kill (`q % 9 ∈ {4, 5}`, `¬ 3 ∣ y_0`) AND total quintic kill (`q % 25 ∈ {3, 4, 9, 12, 13, 16, 21, 22}`,
    `8/20 = 40%` of units, `¬ 5 ∣ y_0`) on BOTH `q x + 1` and `q x - 1` + explicit non-residue prime families!
- **§5. Universal `3x ± 1` `1`-Step (`3^s`-th Power) & `2`-Step Cube-Target Parity-Mod-3 Rigidity**:
  - `1`-step `3 y_0^(3^s) ± 1 = 2^v y_1^(3^s)` (`s ≥ 1`, `¬ 3 ∣ y_0`, `¬ 3 ∣ y_1`) `⇒ ¬ 3 ∣ v`;
  - `2`-step `3x + 1` AND `3x - 1` ending at ANY `3`-coprime cube `y_2^3` (ARBITRARY `x_0 : ℕ`!)
    `⇒ (v_0 % 2 = 1 → v_1 % 3 = 1) ∧ (v_0 % 2 = 0 → v_1 % 3 = 2) ∧ ¬ 3 ∣ v_1` (`2/3` of all `(v_0, v_1)` killed!)!
- **§6. Mandatory 12-Witness Multi-System & Sharp Attainment Falsification + Unified Wave 43 Master Capstone**.
-/

-- ============================================================================
-- §0. STANDALONE `m`-CIRCUIT STRUCTURE & PURE-`ℕ` ALGEBRAIC ENGINES
-- ============================================================================

/-- Standalone `m`-circuit of `3x + 1` (zero `Collatz/` dependencies). -/
structure MCircuitW43 (m : ℕ) where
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
def nextIdxW43 {m : ℕ} (hm : 1 ≤ m) (j : Fin m) : Fin m :=
  ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩

/-- Cyclic predecessor index in `Fin m`. -/
def prevIdxW43 {m : ℕ} (hm : 1 ≤ m) (j : Fin m) : Fin m :=
  ⟨(j.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩

/-- Total ascent count `K = ∑ a_j`. -/
def totalKW43 {m : ℕ} (c : MCircuitW43 m) : ℕ := ∑ j : Fin m, c.a j

/-- Total extra descent count `B = ∑ d_j`. -/
def totalBW43 {m : ℕ} (c : MCircuitW43 m) : ℕ := ∑ j : Fin m, c.d j

/-- Exact odd quotient `u_j = (x_j + 1) / 2^{a_j}` at valley `j`. -/
def valleyOddQuotW43 {m : ℕ} (c : MCircuitW43 m) (j : Fin m) : ℕ :=
  (c.x j + 1) / 2 ^ (c.a j)

private lemma next_prev_idx_w43 {m : ℕ} (hm : 1 ≤ m) (j : Fin m) :
    nextIdxW43 hm (prevIdxW43 hm j) = j ∧ prevIdxW43 hm (nextIdxW43 hm j) = j := by
  have hjm : j.1 < m := j.2
  constructor
  · apply Fin.ext
    change ((j.1 + m - 1) % m + 1) % m = j.1
    have h1 : ((j.1 + m - 1) % m + 1) % m = (j.1 + m - 1 + 1) % m := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1, show j.1 + m - 1 + 1 = j.1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hjm]
  · apply Fin.ext
    change ((j.1 + 1) % m + m - 1) % m = j.1
    by_cases hlast : j.1 + 1 = m
    · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
    · have hlt : j.1 + 1 < m := by omega
      rw [Nat.mod_eq_of_lt hlt, show j.1 + 1 + m - 1 = j.1 + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hjm]

/-- Exact valley-carry equation `2^{d_j} x_{j+1} + 1 = 3^{a_j} u_j` with `u_j` odd. -/
private lemma valley_carry_exact_w43 {m : ℕ} (c : MCircuitW43 m) (j : Fin m) :
    2 ^ (c.a j) * valleyOddQuotW43 c j = c.x j + 1 ∧
    valleyOddQuotW43 c j % 2 = 1 ∧
    2 ^ (c.d j) * c.x (nextIdxW43 c.hm j) + 1 = 3 ^ (c.a j) * valleyOddQuotW43 c j := by
  have hval := c.hx_val j
  have hmul : 2 ^ (c.a j) * valleyOddQuotW43 c j = c.x j + 1 := Nat.mul_div_cancel' hval.1
  have hu_odd : valleyOddQuotW43 c j % 2 = 1 := by
    by_contra h
    have h2u : 2 ∣ valleyOddQuotW43 c j := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨w, hw⟩ := h2u
    apply hval.2
    refine ⟨w, ?_⟩
    rw [pow_succ, mul_assoc, ← hw, hmul]
  have hstep := c.hstep j
  change c.x (nextIdxW43 c.hm j) * 2 ^ (c.a j + c.d j) =
      3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j)) at hstep
  have hle : 2 ^ (c.a j) ≤ 3 ^ (c.a j) := Nat.pow_le_pow_left (by decide) _
  have h2a_pos : 0 < 2 ^ (c.a j) := by positivity
  have hmain : 2 ^ (c.a j) * (2 ^ (c.d j) * c.x (nextIdxW43 c.hm j) + 1) =
      2 ^ (c.a j) * (3 ^ (c.a j) * valleyOddQuotW43 c j) := by
    calc
      2 ^ (c.a j) * (2 ^ (c.d j) * c.x (nextIdxW43 c.hm j) + 1)
          = c.x (nextIdxW43 c.hm j) * (2 ^ (c.a j) * 2 ^ (c.d j)) + 2 ^ (c.a j) := by ring
      _ = c.x (nextIdxW43 c.hm j) * 2 ^ (c.a j + c.d j) + 2 ^ (c.a j) := by rw [pow_add]
      _ = 3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j)) + 2 ^ (c.a j) := by rw [hstep]
      _ = 3 ^ (c.a j) * (c.x j + 1) := by rw [Nat.add_assoc, Nat.sub_add_cancel hle]; ring
      _ = 3 ^ (c.a j) * (2 ^ (c.a j) * valleyOddQuotW43 c j) := by rw [← hmul]
      _ = 2 ^ (c.a j) * (3 ^ (c.a j) * valleyOddQuotW43 c j) := by ring
  exact ⟨hmul, hu_odd, Nat.eq_of_mul_eq_mul_left h2a_pos hmain⟩

/-- Every valley `c.x j` satisfies `¬ 3 ∣ c.x j`, `5 ≤ c.x j`, and `2 ^ (c.a j) - 1 ≤ c.x j`. -/
private lemma valley_bounds_w43 {m : ℕ} (c : MCircuitW43 m) (j : Fin m) :
    ¬ 3 ∣ c.x j ∧ 5 ≤ c.x j ∧ 2 ^ (c.a j) - 1 ≤ c.x j := by
  have hm := c.hm
  let prev := prevIdxW43 hm j
  have hnext : nextIdxW43 hm prev = j := (next_prev_idx_w43 hm j).1
  have hcarry := (valley_carry_exact_w43 c prev).2.2
  rw [hnext] at hcarry
  have h3dvd : 3 ∣ 2 ^ (c.d prev) * c.x j + 1 := by
    rw [hcarry]
    exact dvd_mul_of_dvd_left (dvd_pow_self 3 (by have := c.ha_pos prev; omega)) _
  have hnd3 : ¬ 3 ∣ c.x j := by
    intro h3x
    have h1 := Nat.dvd_sub h3dvd (dvd_mul_of_dvd_right h3x (2 ^ (c.d prev)))
    have hsub : 2 ^ (c.d prev) * c.x j + 1 - 2 ^ (c.d prev) * c.x j = 1 := by omega
    rw [hsub] at h1; omega
  have hge3 := c.hx_ge3 j
  have hodd := c.hx_odd j
  have hge5 : 5 ≤ c.x j := by
    by_contra hlt
    have : c.x j = 3 := by omega
    exact hnd3 (by rw [this])
  have h2le : 2 ^ (c.a j) ≤ c.x j + 1 := Nat.le_of_dvd (by omega) (c.hx_val j).1
  exact ⟨hnd3, hge5, by omega⟩

/-- Global pigeonhole on `Fin m`: no `m`-circuit can strictly descend at every valley. -/
private lemma circuit_exists_non_descent_w43 {m : ℕ} (c : MCircuitW43 m) :
    ∃ j : Fin m, c.x j ≤ c.x (nextIdxW43 c.hm j) := by
  have hm := c.hm
  by_contra hnone
  have hstrict : ∀ j : Fin m, c.x (nextIdxW43 c.hm j) < c.x j := by
    intro j; by_contra hle; exact hnone ⟨j, by omega⟩
  have hiter : ∀ k : ℕ, k ≤ m →
      c.x ⟨k % m, Nat.mod_lt _ (by omega)⟩ ≤ c.x ⟨0, by omega⟩ - k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ r ih =>
        intro hr
        have hprev := ih (by omega)
        have hlt := hstrict ⟨r % m, Nat.mod_lt _ (by omega)⟩
        have heq : nextIdxW43 c.hm ⟨r % m, Nat.mod_lt _ (by omega)⟩ =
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
  have hge3 := c.hx_ge3 ⟨0, by omega⟩
  omega

/-- Pure-`ℕ` key inequality `3 ^ a ≤ (2 ^ a - 1) * 2 ^ d` for ALL `10 * a ≤ 17 * d` (except `a = 1, d = 1`)!
Proved by a 3-line induction on `a = 17 * q + r` using `3 ^ 17 < 2 ^ 27` (`0` `ℝ`, `0` `Real.log`!). -/
private lemma three_pow_le_sub_one_mul_two_pow_w43 :
    ∀ a d : ℕ, 1 ≤ a → 1 ≤ d → ¬ (a = 1 ∧ d = 1) → 10 * a ≤ 17 * d →
      3 ^ a ≤ (2 ^ a - 1) * 2 ^ d := by
  have hstep17 : ∀ a d : ℕ, 3 ^ a ≤ (2 ^ a - 1) * 2 ^ d →
      3 ^ (a + 17) ≤ (2 ^ (a + 17) - 1) * 2 ^ (d + 10) := by
    intro a d h
    have h17 : 3 ^ 17 ≤ 2 ^ 27 := by norm_num
    have h1 : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by decide)
    have hmul : (2 ^ a - 1) * 2 ^ 17 ≤ 2 ^ (a + 17) - 1 := by
      have hZ : (((2 ^ a - 1) * 2 ^ 17 : ℕ) : ℤ) ≤ ((2 ^ (a + 17) - 1 : ℕ) : ℤ) := by
        have h1' : 1 ≤ 2 ^ (a + 17) := Nat.one_le_pow _ _ (by decide)
        rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_sub h1']; push_cast
        rw [pow_add]; linarith
      exact_mod_cast hZ
    calc
      3 ^ (a + 17) = 3 ^ a * 3 ^ 17 := pow_add 3 a 17
      _ ≤ ((2 ^ a - 1) * 2 ^ d) * 2 ^ 27 := Nat.mul_le_mul h h17
      _ = ((2 ^ a - 1) * 2 ^ 17) * (2 ^ d * 2 ^ 10) := by rw [show (2 ^ 27 : ℕ) = 2 ^ 17 * 2 ^ 10 by norm_num]; ring
      _ ≤ (2 ^ (a + 17) - 1) * (2 ^ d * 2 ^ 10) := Nat.mul_le_mul_right _ hmul
      _ = (2 ^ (a + 17) - 1) * 2 ^ (d + 10) := by rw [← pow_add 2 d 10]
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro d ha hd hne hlin
    by_cases hge19 : 19 ≤ a
    · have ha' : 1 ≤ a - 17 := by omega
      have hd' : 1 ≤ d - 10 := by omega
      have hne' : ¬ (a - 17 = 1 ∧ d - 10 = 1) := by omega
      have hlin' : 10 * (a - 17) ≤ 17 * (d - 10) := by omega
      have hprev := ih (a - 17) (by omega) (d - 10) ha' hd' hne' hlin'
      have hnext := hstep17 (a - 17) (d - 10) hprev
      rwa [show a - 17 + 17 = a by omega, show d - 10 + 10 = d by omega] at hnext
    · -- Base cases 1 ≤ a ≤ 18 with minimal d = max (ceil(10*a/17)) (if a=1 then 2 else 1)
      have hmono : ∀ d0 : ℕ, d0 ≤ d → 3 ^ a ≤ (2 ^ a - 1) * 2 ^ d0 → 3 ^ a ≤ (2 ^ a - 1) * 2 ^ d :=
        fun d0 hdd h0 => le_trans h0 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hdd))
      have hcases : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 ∨
          a = 10 ∨ a = 11 ∨ a = 12 ∨ a = 13 ∨ a = 14 ∨ a = 15 ∨ a = 16 ∨ a = 17 ∨ a = 18 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hmono 2 (by omega) (by norm_num)
      · exact hmono 2 (by omega) (by norm_num)
      · exact hmono 2 (by omega) (by norm_num)
      · exact hmono 3 (by omega) (by norm_num)
      · exact hmono 3 (by omega) (by norm_num)
      · exact hmono 4 (by omega) (by norm_num)
      · exact hmono 5 (by omega) (by norm_num)
      · exact hmono 5 (by omega) (by norm_num)
      · exact hmono 6 (by omega) (by norm_num)
      · exact hmono 6 (by omega) (by norm_num)
      · exact hmono 7 (by omega) (by norm_num)
      · exact hmono 8 (by omega) (by norm_num)
      · exact hmono 8 (by omega) (by norm_num)
      · exact hmono 9 (by omega) (by norm_num)
      · exact hmono 9 (by omega) (by norm_num)
      · exact hmono 10 (by omega) (by norm_num)
      · exact hmono 10 (by omega) (by norm_num)
      · exact hmono 11 (by omega) (by norm_num)

/-- Pure-`ℕ` sharp `10/17` universal strict-descent law for EVERY valley of EVERY `3x + 1` `m`-circuit:
`10 * c.a j ≤ 17 * c.d j → c.x (next j) < c.x j` (`0` `ℝ`, `0` `Real.log`!)! -/
private lemma sharp_ten_seventeen_descent_w43 {m : ℕ} (c : MCircuitW43 m) (j : Fin m)
    (hlin : 10 * c.a j ≤ 17 * c.d j) : c.x (nextIdxW43 c.hm j) < c.x j := by
  have hstep := c.hstep j
  change c.x (nextIdxW43 c.hm j) * 2 ^ (c.a j + c.d j) =
      3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j)) at hstep
  have hbd := valley_bounds_w43 c j
  by_cases ha1d1 : c.a j = 1 ∧ c.d j = 1
  · rcases ha1d1 with ⟨ha1, hd1⟩
    rw [ha1, hd1] at hstep; norm_num at hstep; omega
  · have hkey := three_pow_le_sub_one_mul_two_pow_w43 (c.a j) (c.d j) (c.ha_pos j) (c.hd_pos j) ha1d1 hlin
    have h2a_pos : 1 ≤ 2 ^ (c.a j) := Nat.one_le_pow _ _ (by decide)
    have h32 : 2 ^ (c.a j) ≤ 3 ^ (c.a j) := Nat.pow_le_pow_left (by decide) _
    -- From 3^a ≤ (2^a - 1) * 2^d = 2^(a+d) - 2^d, we have 3^a + 2^d ≤ 2^(a+d), hence 3^a < 2^(a+d)
    -- AND 3^a - 2^a < (2^(a+d) - 3^a) * (2^a - 1) ≤ (2^(a+d) - 3^a) * c.x j!
    have hlt_Z : ((3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j)) : ℕ) : ℤ) <
        ((c.x j * 2 ^ (c.a j + c.d j) : ℕ) : ℤ) := by
      have hkey_Z : ((3 ^ (c.a j) : ℕ) : ℤ) ≤ (((2 ^ (c.a j) - 1) * 2 ^ (c.d j) : ℕ) : ℤ) := by
        exact_mod_cast hkey
      have hx_Z : ((2 ^ (c.a j) - 1 : ℕ) : ℤ) ≤ (c.x j : ℤ) := by exact_mod_cast hbd.2.2
      rw [Nat.cast_mul, Nat.cast_sub h2a_pos] at hkey_Z
      rw [Nat.cast_sub h2a_pos] at hx_Z
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub h32, Nat.cast_mul]
      push_cast at hkey_Z hx_Z ⊢
      rw [pow_add]
      have h2d_pos : (1 : ℤ) ≤ (2 : ℤ) ^ (c.d j) := by exact_mod_cast Nat.one_le_pow (c.d j) 2 (by decide)
      have h2a_Z : (1 : ℤ) ≤ (2 : ℤ) ^ (c.a j) := by exact_mod_cast h2a_pos
      have hdiff_ge : (2 : ℤ) ^ (c.d j) ≤ (2 : ℤ) ^ (c.a j) * (2 : ℤ) ^ (c.d j) - (3 : ℤ) ^ (c.a j) := by
        linarith
      have hprod : ((2 : ℤ) ^ (c.a j) * (2 : ℤ) ^ (c.d j) - (3 : ℤ) ^ (c.a j)) * ((2 : ℤ) ^ (c.a j) - 1) ≤
          ((2 : ℤ) ^ (c.a j) * (2 : ℤ) ^ (c.d j) - (3 : ℤ) ^ (c.a j)) * (c.x j : ℤ) := by
        nlinarith
      have hbase_lt : (3 : ℤ) ^ (c.a j) - (2 : ℤ) ^ (c.a j) <
          ((2 : ℤ) ^ (c.a j) * (2 : ℤ) ^ (c.d j) - (3 : ℤ) ^ (c.a j)) * ((2 : ℤ) ^ (c.a j) - 1) := by
        nlinarith
      linarith
    have hlt_nat : 3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j)) < c.x j * 2 ^ (c.a j + c.d j) := by
      exact_mod_cast hlt_Z
    rw [← hstep] at hlt_nat
    exact lt_of_mul_lt_mul_right hlt_nat (Nat.zero_le _)

/-- Pure Euclidean exponent-GCD lemma in any commutative monoid: `a^m = 1 → a^n = 1 → a^(gcd m n) = 1`. -/
private lemma pow_gcd_eq_one_w43 {M : Type*} [CommMonoid M] (a : M) :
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

/-- First-principles geometric sum in `ℤ`: `A ^ r - 1 = (A - 1) * ∑ i ∈ range r, A ^ i`. -/
private lemma geom_sum_sub_one_int_w43 (A : ℤ) :
    ∀ r : ℕ, A ^ r - 1 = (A - 1) * (∑ i ∈ Finset.range r, A ^ i) := by
  intro r
  induction r with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ← ih, pow_succ]; ring

/-- First-principles `3`-adic LTE on `4 ^ d - 1`: `3 ^ (s + 1) ∣ 4 ^ d - 1 → 3 ^ s ∣ d` (`∀ d ≥ 1`). -/
private lemma three_pow_dvd_of_four_pow_sub_one_w43 {s d : ℕ} (hd_pos : 1 ≤ d)
    (hdvd : 3 ^ (s + 1) ∣ 4 ^ d - 1) : 3 ^ s ∣ d := by
  have hbase : ∀ t : ℕ, ∃ m : ℕ, ¬ 3 ∣ m ∧ 4 ^ (3 ^ t) = 1 + 3 ^ (t + 1) * m := by
    intro t
    induction t with
    | zero => exact ⟨1, by decide, by decide⟩
    | succ k ih =>
        obtain ⟨m, hnd, hmk⟩ := ih
        have hpow : 4 ^ (3 ^ (k + 1)) = (4 ^ (3 ^ k)) ^ 3 := by rw [pow_succ, pow_mul]
        rw [hpow, hmk]
        refine ⟨m + 3 ^ (k + 1) * m ^ 2 + 3 ^ (2 * k + 1) * m ^ 3, ?_, ?_⟩
        · have h31 : 3 ∣ 3 ^ (k + 1) * m ^ 2 := dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
          have h32 : 3 ∣ 3 ^ (2 * k + 1) * m ^ 3 := dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
          intro h3sum
          have h1 := Nat.dvd_sub h3sum (dvd_add h31 h32)
          have hsub : m + 3 ^ (k + 1) * m ^ 2 + 3 ^ (2 * k + 1) * m ^ 3 -
              (3 ^ (k + 1) * m ^ 2 + 3 ^ (2 * k + 1) * m ^ 3) = m := by omega
          rw [hsub] at h1; exact hnd h1
        · have h3a : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := by rw [pow_succ]; ring
          have h3b : (3 ^ (k + 1)) ^ 2 * 3 = 3 ^ (k + 2) * 3 ^ (k + 1) := by rw [h3a]; ring
          have h3c : (3 ^ (k + 1)) ^ 3 = 3 ^ (k + 2) * 3 ^ (2 * k + 1) := by
            rw [← pow_mul, ← pow_add]; congr 1; ring
          calc
            (1 + 3 ^ (k + 1) * m) ^ 3
                = 1 + (3 * 3 ^ (k + 1)) * m + ((3 ^ (k + 1)) ^ 2 * 3) * m ^ 2 + (3 ^ (k + 1)) ^ 3 * m ^ 3 := by ring
            _ = 1 + 3 ^ (k + 2) * m + (3 ^ (k + 2) * 3 ^ (k + 1)) * m ^ 2 +
                (3 ^ (k + 2) * 3 ^ (2 * k + 1)) * m ^ 3 := by rw [← h3a, h3b, h3c]
            _ = 1 + 3 ^ (k + 2) * (m + 3 ^ (k + 1) * m ^ 2 + 3 ^ (2 * k + 1) * m ^ 3) := by ring
  have hextract : ∀ n : ℕ, 1 ≤ n → ∃ t k : ℕ, ¬ 3 ∣ k ∧ n = 3 ^ t * k := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind r ih =>
      intro hr
      by_cases h3r : 3 ∣ r
      · obtain ⟨u, hu⟩ := h3r
        obtain ⟨t, k, hnd, htk⟩ := ih u (by omega) (by omega)
        exact ⟨t + 1, k, hnd, by rw [hu, htk, pow_succ]; ring⟩
      · exact ⟨0, r, h3r, by simp⟩
  obtain ⟨t, k, hndk, hdk⟩ := hextract d hd_pos
  by_cases hst : s ≤ t
  · exact dvd_trans (Nat.pow_dvd_pow 3 hst) ⟨k, hdk⟩
  · exfalso
    have hdvd2 : 3 ^ (t + 2) ∣ 4 ^ d - 1 := dvd_trans (Nat.pow_dvd_pow 3 (by omega)) hdvd
    obtain ⟨m, hndm, hmt⟩ := hbase t
    set A := 4 ^ (3 ^ t)
    have hA1 : 1 ≤ A := Nat.one_le_pow _ _ (by decide)
    rw [show 4 ^ d = A ^ k by rw [hdk, pow_mul]] at hdvd2
    set S_nat := ∑ i ∈ Finset.range k, A ^ i
    have hAk : A ^ k - 1 = (A - 1) * S_nat := by
      have hle : 1 ≤ A ^ k := Nat.one_le_pow _ _ hA1
      have hZ : ((A ^ k - 1 : ℕ) : ℤ) = (((A - 1) * S_nat : ℕ) : ℤ) := by
        rw [Nat.cast_sub hle, Nat.cast_one, Nat.cast_mul, Nat.cast_sub hA1, Nat.cast_one]
        have hS : ((S_nat : ℕ) : ℤ) = ∑ i ∈ Finset.range k, (A : ℤ) ^ i := by dsimp only [S_nat]; push_cast; rfl
        rw [hS, ← geom_sum_sub_one_int_w43]; push_cast; rfl
      exact_mod_cast hZ
    have hA_sub : A - 1 = 3 ^ (t + 1) * m := by omega
    have hA_mod3 : A % 3 = 1 := by
      have h3d : 3 ∣ 3 ^ (t + 1) * m := dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) m
      omega
    have hS_mod3 : S_nat % 3 = k % 3 := by
      dsimp [S_nat]; rw [Finset.sum_nat_mod]
      have hcongr : ∑ i ∈ Finset.range k, A ^ i % 3 = ∑ _i ∈ Finset.range k, 1 :=
        Finset.sum_congr rfl (fun i _ => by rw [Nat.pow_mod, hA_mod3, one_pow]; rfl)
      rw [hcongr]; simp
    rw [hAk, hA_sub] at hdvd2
    have h3_dvd : 3 ∣ m * S_nat := by
      obtain ⟨w, hw⟩ := hdvd2
      refine ⟨w, ?_⟩
      have hmul : 3 ^ (t + 1) * (m * S_nat) = 3 ^ (t + 1) * (3 * w) := by
        calc
          3 ^ (t + 1) * (m * S_nat) = 3 ^ (t + 1) * m * S_nat := by ring
          _ = 3 ^ (t + 2) * w := hw
          _ = 3 ^ (t + 1) * (3 * w) := by rw [pow_succ]; ring
      exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul
    rcases (by decide : Nat.Prime 3).dvd_mul.mp h3_dvd with h3m | h3S
    · exact hndm h3m
    · have h0 : S_nat % 3 = 0 := Nat.mod_eq_zero_of_dvd h3S
      rw [hS_mod3] at h0; exact hndk (Nat.dvd_of_mod_eq_zero h0)

/-- `3`-adic upper lifting: `3 ∣ z - 1 → 3 ^ (s + 1) ∣ z ^ (3 ^ s) - 1` and `3 ∣ z + 1 → 3 ^ (s + 1) ∣ z ^ (3 ^ s) + 1`. -/
private lemma three_adic_lte_lift_w43 :
    (∀ (s : ℕ) (z : ℤ), ((3 : ℕ) : ℤ) ∣ z - 1 → ((3 ^ (s + 1) : ℕ) : ℤ) ∣ z ^ (3 ^ s) - 1) ∧
    (∀ (s : ℕ) (z : ℤ), ((3 : ℕ) : ℤ) ∣ z + 1 → ((3 ^ (s + 1) : ℕ) : ℤ) ∣ z ^ (3 ^ s) + 1) := by
  have hlift : ∀ (s : ℕ) (z : ℤ), ((3 : ℕ) : ℤ) ∣ z - 1 →
      ((3 ^ (s + 1) : ℕ) : ℤ) ∣ z ^ (3 ^ s) - 1 := by
    intro s
    induction s with
    | zero => intro z hz; simpa using hz
    | succ k ih =>
        intro z hz
        obtain ⟨m, hm⟩ := ih z hz
        have hz_eq : z ^ (3 ^ k) = 1 + ((3 ^ (k + 1) : ℕ) : ℤ) * m := by linarith
        have hpow : z ^ (3 ^ (k + 1)) = (z ^ (3 ^ k)) ^ 3 := by rw [pow_succ, pow_mul]
        rw [hpow, hz_eq]
        refine ⟨m + ((3 ^ (k + 1) : ℕ) : ℤ) * m ^ 2 + ((3 ^ (2 * k + 1) : ℕ) : ℤ) * m ^ 3, ?_⟩
        have h3a : ((3 ^ (k + 2) : ℕ) : ℤ) = 3 * ((3 ^ (k + 1) : ℕ) : ℤ) := by
          push_cast; rw [pow_succ]; ring
        have h3b : ((3 ^ (k + 1) : ℕ) : ℤ) ^ 2 * 3 = ((3 ^ (k + 2) : ℕ) : ℤ) * ((3 ^ (k + 1) : ℕ) : ℤ) := by
          rw [h3a]; ring
        have h3c : ((3 ^ (k + 1) : ℕ) : ℤ) ^ 3 = ((3 ^ (k + 2) : ℕ) : ℤ) * ((3 ^ (2 * k + 1) : ℕ) : ℤ) := by
          push_cast; rw [← pow_mul, ← pow_add]; congr 1; ring
        linear_combination m ^ 2 * h3b + m ^ 3 * h3c - m * h3a
  refine ⟨hlift, fun s z hz => ?_⟩
  obtain ⟨m, hm⟩ := hz
  have hd := hlift s (-z) ⟨-m, by linarith⟩
  have hodd : Odd (3 ^ s) := Odd.pow (by decide : Odd 3)
  rw [hodd.neg_pow] at hd
  have heq : z ^ (3 ^ s) + 1 = -(-(z ^ (3 ^ s)) - 1) := by ring
  rw [heq]; exact dvd_neg.mpr hd

-- ============================================================================
-- §1. HEADLINE THEOREM 1: PURE-`ℕ` SHARP `38/65`–`10/17` CIRCUIT SANDWICH
--     (`0` `ℝ`, `0` `Real.log`!) & SHARPENED `mod 3^r` EXPONENTIAL BARRIERS
-- ============================================================================

/-- **Headline Theorem 1 (Pure-`ℕ` Sharp `38/65`–`10/17` Circuit Sandwich & Sharpened `mod 3^r` Barriers)**:
On EVERY `3x + 1` `m`-circuit `c` (`∀ m ≥ 1`, ZERO `ℝ`, ZERO `Real.log`!):
1. **Exact Global Product & Sharp `38/65` Floor**:
   - `2 ^ (totalKW43 c + totalBW43 c) * ∏ j, c.x j = ∏ j, (3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j)))`;
   - `3 ^ (totalKW43 c) < 2 ^ (totalKW43 c + totalBW43 c)`;
   - **`7 * totalKW43 c < 12 * totalBW43 c`** (`0.583333`) AND **`38 * totalKW43 c < 65 * totalBW43 c`** (`0.584615`)!
2. **Sharp Zero-Loss `10/17` Universal Strict-Descent Law**:
   - `∀ j, 10 * c.a j ≤ 17 * c.d j → c.x (next j) < c.x j` (`0.588235`, tightening `3/5` by `77%`!);
3. **Two-Sided Pure-`ℕ` Circuit Sandwich**:
   - `∃ j1, 17 * c.d j1 < 10 * c.a j1` (sharp ascending valley!) AND `∃ j2, 38 * c.a j2 < 65 * c.d j2` (sharp descending valley!)!
4. **Sharpened One-Line Exponential `mod 3^r` Towers**:
   - `∀ r ≥ 1, (∀ j, 3^r ∣ c.x j + 1) → ∃ j, 34 * 3 ^ (r - 1) < 10 * c.a j` (`r=2 ⇒ a ≥ 11`, `r=3 ⇒ a ≥ 31`, `r=4 ⇒ a ≥ 92`!);
   - `∀ r ≥ 2, (∀ j, 3^r ∣ c.x j - 1 ∨ 3^r ∣ c.x j + 1) → ∃ j, 17 * 3 ^ (r - 1) < 10 * c.a j` (`r=2 ⇒ a ≥ 6`, `r=3 ⇒ a ≥ 16`, `r=4 ⇒ a ≥ 46`!)! -/
theorem universal_zero_census_sharp_pure_nat_log_sandwich_and_global_circuit_product
    {m : ℕ} (c : MCircuitW43 m) :
    (2 ^ (totalKW43 c + totalBW43 c) * ∏ j : Fin m, c.x j =
      ∏ j : Fin m, (3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j)))) ∧
    3 ^ (totalKW43 c) < 2 ^ (totalKW43 c + totalBW43 c) ∧
    7 * totalKW43 c < 12 * totalBW43 c ∧
    38 * totalKW43 c < 65 * totalBW43 c ∧
    (∀ j : Fin m, 10 * c.a j ≤ 17 * c.d j → c.x (nextIdxW43 c.hm j) < c.x j) ∧
    (∃ j1 : Fin m, 17 * c.d j1 < 10 * c.a j1) ∧
    (∃ j2 : Fin m, 38 * c.a j2 < 65 * c.d j2) ∧
    (∀ r : ℕ, 1 ≤ r → (∀ j : Fin m, 3 ^ r ∣ c.x j + 1) → ∃ j : Fin m, 34 * 3 ^ (r - 1) < 10 * c.a j) ∧
    (∀ r : ℕ, 2 ≤ r → (∀ j : Fin m, 3 ^ r ∣ c.x j - 1 ∨ 3 ^ r ∣ c.x j + 1) →
      ∃ j : Fin m, 17 * 3 ^ (r - 1) < 10 * c.a j) := by
  have hm := c.hm
  -- 1. Bijection product invariance: ∏ c.x (next j) = ∏ c.x j
  have hprod_shift : ∏ j : Fin m, c.x (nextIdxW43 hm j) = ∏ j : Fin m, c.x j := by
    refine Finset.prod_bijective (nextIdxW43 hm) ?_ ?_ (fun _ _ => rfl)
    · refine ⟨fun j1 j2 h => ?_, fun j => ⟨prevIdxW43 hm j, (next_prev_idx_w43 hm j).1⟩⟩
      have h1 := congrArg (prevIdxW43 hm) h
      rwa [(next_prev_idx_w43 hm j1).2, (next_prev_idx_w43 hm j2).2] at h1
    · intro j; simp
  have hprod_eq : 2 ^ (totalKW43 c + totalBW43 c) * ∏ j : Fin m, c.x j =
      ∏ j : Fin m, (3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j))) := by
    calc
      2 ^ (totalKW43 c + totalBW43 c) * ∏ j : Fin m, c.x j
          = (∏ j : Fin m, c.x (nextIdxW43 hm j)) * (∏ j : Fin m, 2 ^ (c.a j + c.d j)) := by
              rw [hprod_shift, mul_comm, Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib]; rfl
      _ = ∏ j : Fin m, (c.x (nextIdxW43 hm j) * 2 ^ (c.a j + c.d j)) := by rw [Finset.prod_mul_distrib]
      _ = ∏ j : Fin m, (3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j))) := by
            refine Finset.prod_congr rfl (fun j _ => ?_)
            exact c.hstep j
  -- 2. Strict global product inequality: 3^K < 2^(K + B)
  have hprod_x_pos : 0 < ∏ j : Fin m, c.x j :=
    Finset.prod_pos (fun j _ => by have := c.hx_ge3 j; omega)
  have h3K_lt : 3 ^ (totalKW43 c) < 2 ^ (totalKW43 c + totalBW43 c) := by
    have hlt_prod : ∏ j : Fin m, (3 ^ (c.a j) * c.x j) <
        ∏ j : Fin m, (3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j))) := by
      have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      have hstrict : ∀ j : Fin m, 3 ^ (c.a j) * c.x j < 3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j)) := by
        intro j
        have h2lt3 : 2 ^ (c.a j) < 3 ^ (c.a j) := Nat.pow_lt_pow_left (by decide) (by have := c.ha_pos j; omega)
        omega
      have haux : ∀ s : Finset (Fin m), s.Nonempty →
          ∏ j ∈ s, (3 ^ (c.a j) * c.x j) <
          ∏ j ∈ s, (3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j))) := by
        intro s
        refine Finset.induction_on s (fun h => by simp at h) ?_
        intro a s ha ih _
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        by_cases hs : s.Nonempty
        · exact Nat.mul_lt_mul_of_lt_of_lt (hstrict a) (ih hs)
        · have hs0 : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
          subst hs0; simpa using hstrict a
      exact haux Finset.univ hne
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← hprod_eq] at hlt_prod
    exact lt_of_mul_lt_mul_right hlt_prod (Nat.zero_le _)
  -- 3. Pure-ℕ rational floors 7*K < 12*B and 38*K < 65*B
  have h7_12 : 7 * totalKW43 c < 12 * totalBW43 c := by
    have h19 : 2 ^ (19 * totalKW43 c) < 2 ^ (12 * (totalKW43 c + totalBW43 c)) := by
      have hK_pos : 1 ≤ totalKW43 c := by
        have h0 : c.a ⟨0, by omega⟩ ≤ ∑ j : Fin m, c.a j :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
        have := c.ha_pos ⟨0, by omega⟩; exact le_trans this h0
      calc
        2 ^ (19 * totalKW43 c) = (2 ^ 19) ^ (totalKW43 c) := pow_mul 2 19 _
        _ < (3 ^ 12) ^ (totalKW43 c) := Nat.pow_lt_pow_left (by norm_num) (by omega)
        _ = (3 ^ (totalKW43 c)) ^ 12 := by rw [← pow_mul, mul_comm, pow_mul]
        _ < (2 ^ (totalKW43 c + totalBW43 c)) ^ 12 := Nat.pow_lt_pow_left h3K_lt (by decide)
        _ = 2 ^ (12 * (totalKW43 c + totalBW43 c)) := by rw [← pow_mul, mul_comm]
    have hexp : 19 * totalKW43 c < 12 * (totalKW43 c + totalBW43 c) :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h19
    omega
  have h38_65 : 38 * totalKW43 c < 65 * totalBW43 c := by
    have h103 : 2 ^ (103 * totalKW43 c) < 2 ^ (65 * (totalKW43 c + totalBW43 c)) := by
      have hK_pos : 1 ≤ totalKW43 c := by
        have h0 : c.a ⟨0, by omega⟩ ≤ ∑ j : Fin m, c.a j :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
        have := c.ha_pos ⟨0, by omega⟩; exact le_trans this h0
      calc
        2 ^ (103 * totalKW43 c) = (2 ^ 103) ^ (totalKW43 c) := pow_mul 2 103 _
        _ < (3 ^ 65) ^ (totalKW43 c) := Nat.pow_lt_pow_left (by norm_num) (by omega)
        _ = (3 ^ (totalKW43 c)) ^ 65 := by rw [← pow_mul, mul_comm, pow_mul]
        _ < (2 ^ (totalKW43 c + totalBW43 c)) ^ 65 := Nat.pow_lt_pow_left h3K_lt (by decide)
        _ = 2 ^ (65 * (totalKW43 c + totalBW43 c)) := by rw [← pow_mul, mul_comm]
    have hexp : 103 * totalKW43 c < 65 * (totalKW43 c + totalBW43 c) :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h103
    omega
  -- 4. Two-sided circuit sandwich
  have hj1 : ∃ j1 : Fin m, 17 * c.d j1 < 10 * c.a j1 := by
    obtain ⟨j, hj⟩ := circuit_exists_non_descent_w43 c
    refine ⟨j, ?_⟩
    by_contra hle
    exact absurd hj (not_le.mpr (sharp_ten_seventeen_descent_w43 c j (by omega)))
  have hj2 : ∃ j2 : Fin m, 38 * c.a j2 < 65 * c.d j2 := by
    by_contra hnone
    have hall : ∀ j : Fin m, 65 * c.d j ≤ 38 * c.a j := by
      intro j; by_contra hgt; exact hnone ⟨j, by omega⟩
    have hsum : ∑ j : Fin m, 65 * c.d j ≤ ∑ j : Fin m, 38 * c.a j :=
      Finset.sum_le_sum (fun j _ => hall j)
    rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum
    change 65 * totalBW43 c ≤ 38 * totalKW43 c at hsum
    omega
  -- 5. Sharpened mod 3^r exponential towers (using 17 * d_j < 10 * a_j directly!)
  have hd_pm1 : ∀ (r t : ℕ) (j : Fin m), 1 ≤ t → t ≤ r → t ≤ c.a j →
      (3 ^ r ∣ c.x (nextIdxW43 hm j) - 1 ∨ 3 ^ r ∣ c.x (nextIdxW43 hm j) + 1) →
      3 ^ (t - 1) ∣ c.d j ∧ 3 ^ (t - 1) ≤ c.d j := by
    intro r t j ht1 htr hta hpm
    have hcarry_Z : ((3 ^ t : ℕ) : ℤ) ∣ ((2 ^ (c.d j) * c.x (nextIdxW43 hm j) + 1 : ℕ) : ℤ) := by
      have h1 := (valley_carry_exact_w43 c j).2.2
      exact Int.ofNat_dvd.mpr (dvd_trans (Nat.pow_dvd_pow 3 hta) ⟨valleyOddQuotW43 c j, by rw [← h1]⟩)
    have h4d_Z : ((3 ^ t : ℕ) : ℤ) ∣ (2 : ℤ) ^ (2 * c.d j) - 1 := by
      rcases hpm with hm1 | hp1
      · have hm' : ((3 ^ t : ℕ) : ℤ) ∣ (c.x (nextIdxW43 hm j) : ℤ) - 1 := by
          have h1 := dvd_trans (Nat.pow_dvd_pow 3 htr) hm1
          have hge1 : 1 ≤ c.x (nextIdxW43 hm j) := by have := c.hx_ge3 (nextIdxW43 hm j); omega
          have := Int.ofNat_dvd.mpr h1; rwa [Nat.cast_sub hge1, Nat.cast_one] at this
        have h2p1 : ((3 ^ t : ℕ) : ℤ) ∣ (2 : ℤ) ^ (c.d j) + 1 := by
          have heq : (2 : ℤ) ^ (c.d j) + 1 =
              ((2 ^ (c.d j) * c.x (nextIdxW43 hm j) + 1 : ℕ) : ℤ) -
              (2 : ℤ) ^ (c.d j) * ((c.x (nextIdxW43 hm j) : ℤ) - 1) := by push_cast; ring
          rw [heq]; exact dvd_sub hcarry_Z (dvd_mul_of_dvd_right hm' _)
        rw [mul_comm 2, pow_mul, show ((2 : ℤ) ^ (c.d j)) ^ 2 - 1 = ((2 : ℤ) ^ (c.d j) - 1) * ((2 : ℤ) ^ (c.d j) + 1) by ring]
        exact dvd_mul_of_dvd_right h2p1 _
      · have hp' : ((3 ^ t : ℕ) : ℤ) ∣ (c.x (nextIdxW43 hm j) : ℤ) + 1 := by
          exact_mod_cast dvd_trans (Nat.pow_dvd_pow 3 htr) hp1
        have h2m1 : ((3 ^ t : ℕ) : ℤ) ∣ (2 : ℤ) ^ (c.d j) - 1 := by
          have heq : (2 : ℤ) ^ (c.d j) - 1 =
              (2 : ℤ) ^ (c.d j) * ((c.x (nextIdxW43 hm j) : ℤ) + 1) -
              ((2 ^ (c.d j) * c.x (nextIdxW43 hm j) + 1 : ℕ) : ℤ) := by push_cast; ring
          rw [heq]; exact dvd_sub (dvd_mul_of_dvd_right hp' _) hcarry_Z
        rw [mul_comm 2, pow_mul, show ((2 : ℤ) ^ (c.d j)) ^ 2 - 1 = ((2 : ℤ) ^ (c.d j) - 1) * ((2 : ℤ) ^ (c.d j) + 1) by ring]
        exact dvd_mul_of_dvd_left h2m1 _
    have h4d_nat : 3 ^ t ∣ 4 ^ (c.d j) - 1 := by
      have hle : 1 ≤ 4 ^ (c.d j) := Nat.one_le_pow _ _ (by decide)
      have hcast : ((4 ^ (c.d j) - 1 : ℕ) : ℤ) = (2 : ℤ) ^ (2 * c.d j) - 1 := by
        rw [Nat.cast_sub hle]; push_cast; rw [pow_mul]; norm_num
      rw [← hcast] at h4d_Z; exact Int.ofNat_dvd.mp h4d_Z
    have h3d : 3 ^ (t - 1) ∣ c.d j :=
      three_pow_dvd_of_four_pow_sub_one_w43 (s := t - 1) (c.hd_pos j) (by rwa [show t - 1 + 1 = t by omega])
    exact ⟨h3d, Nat.le_of_dvd (by have := c.hd_pos j; omega) h3d⟩
  have hneg1 : ∀ r : ℕ, 1 ≤ r → (∀ j : Fin m, 3 ^ r ∣ c.x j + 1) →
      ∃ j : Fin m, 34 * 3 ^ (r - 1) < 10 * c.a j := by
    intro r hr hall
    have hd_even : ∀ j : Fin m, 2 ∣ c.d j := by
      intro j
      have h3c : 3 ∣ 2 ^ (c.d j) * c.x (nextIdxW43 hm j) + 1 := by
        have h1 := (valley_carry_exact_w43 c j).2.2
        have h3a : 3 ∣ 3 ^ (c.a j) := dvd_pow_self 3 (by have := c.ha_pos j; omega)
        exact dvd_trans h3a ⟨valleyOddQuotW43 c j, by rw [← h1]⟩
      have h3x : 3 ∣ c.x (nextIdxW43 hm j) + 1 := dvd_trans (dvd_pow_self 3 (by omega)) (hall _)
      by_contra hodd
      have hd_mod : c.d j % 2 = 1 := by omega
      have h2d : 2 ^ (c.d j) % 3 = 2 := by
        have h2k : c.d j = 2 * (c.d j / 2) + 1 := by omega
        rw [h2k, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
      have hx3 : c.x (nextIdxW43 hm j) % 3 = 2 := by omega
      have h0 : (2 ^ (c.d j) * c.x (nextIdxW43 hm j) + 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3c
      rw [Nat.add_mod, Nat.mul_mod, h2d, hx3] at h0; norm_num at h0
    have hd23 : ∀ (t : ℕ) (j : Fin m), 1 ≤ t → t ≤ r → t ≤ c.a j → 2 * 3 ^ (t - 1) ≤ c.d j := by
      intro t j ht1 htr hta
      have h3d := (hd_pm1 r t j ht1 htr hta (Or.inr (hall _))).1
      have hcop : Nat.Coprime 2 (3 ^ (t - 1)) := Nat.Coprime.pow_right _ (by decide)
      have h23 := hcop.mul_dvd_of_dvd_of_dvd (hd_even j) h3d
      exact Nat.le_of_dvd (by have := c.hd_pos j; omega) h23
    obtain ⟨j, hj⟩ := hj1
    by_cases har : r ≤ c.a j
    · have := hd23 r j hr (le_refl r) har; exact ⟨j, by omega⟩
    · exfalso
      have ha1 := c.ha_pos j
      have hd := hd23 (c.a j) j ha1 (by omega) (le_refl _)
      have hpow : ∀ n : ℕ, 1 ≤ n → 10 * n ≤ 34 * 3 ^ (n - 1) := by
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
              simp only [Nat.add_sub_cancel]; rw [h3p]; omega
      have := hpow (c.a j) ha1; omega
  have hpm1 : ∀ r : ℕ, 2 ≤ r → (∀ j : Fin m, 3 ^ r ∣ c.x j - 1 ∨ 3 ^ r ∣ c.x j + 1) →
      ∃ j : Fin m, 17 * 3 ^ (r - 1) < 10 * c.a j := by
    intro r hr hall
    obtain ⟨j, hj⟩ := hj1
    have ha2 : 2 ≤ c.a j := by have := c.hd_pos j; omega
    by_cases har : r ≤ c.a j
    · have := (hd_pm1 r r j (by omega) (le_refl r) har (hall _)).2; exact ⟨j, by omega⟩
    · exfalso
      have hd := (hd_pm1 r (c.a j) j (by omega) (by omega) (le_refl _) (hall _)).2
      have hpow : ∀ n : ℕ, 2 ≤ n → 10 * n ≤ 17 * 3 ^ (n - 1) := by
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
              simp only [Nat.add_sub_cancel]; rw [h3p]; omega
      have := hpow (c.a j) ha2; omega
  exact ⟨hprod_eq, h3K_lt, h7_12, h38_65, sharp_ten_seventeen_descent_w43 c, hj1, hj2, hneg1, hpm1⟩

-- ============================================================================
-- §2. HEADLINE THEOREM 2: UNIVERSAL CONSTANT-`a_j = v` CRT EXPONENTIAL COLLAPSE,
--     ZERO `1`-CIRCUITS FOR `a_0 ≤ 28`, & EXACT `u_j` CARRY-AUTOMATON RIGIDITY
-- ============================================================================

/-- **Headline Theorem 2 (Universal Constant-`a_j = v` CRT Collapse, Zero `1`-Circuits `a_0 ≤ 28`, & Exact `u_j` Automaton)**:
1. **Universal Constant-`a_j = v` Exponential CRT Localization (`∀ v ≥ 1`)**:
   - `v = 1`: `¬ ∀ j, c.a j = 1` (`100%` killed!);
   - ANY `v ≥ 2`: `(∀ j, c.a j = v) → (∃ j1, 1 ≤ c.d j1 ∧ 17 * c.d j1 < 10 * v ∧ 3^v ∣ 2^(c.d j1) * c.x (next j1) + 1) ∧ (∃ j2, 38 * v < 65 * c.d j2)`;
   - **Zero `1`-Circuits for `a_0 ≤ 28` & Non-Constant `d_j` for `v ≤ 28`**:
     * On EVERY `1`-circuit `c : MCircuitW43 1`, **`29 ≤ c.a 0`** (`1 ≤ a_0 ≤ 28` `100%` killed in 3 lines!);
     * On EVERY constant-`a_j = v` `m`-circuit with `v ≤ 28`: **`2 ≤ m ∧ ∃ j1 j2, c.d j1 < c.d j2`**!
2. **Explicit Sharp CRT Collapses for `v = 2, 3, 4, 5`**:
   - `v = 2` (`x_j % 8 = 3`): `∃ j, x_j % 9 = 4 ∧ x_j % 72 = 67` (`83.33%` killed);
   - `v = 3` (`x_j % 16 = 7`): `∃ j, x_j % 27 = 13 ∧ x_j % 432 = 391` (`94.44%` killed);
   - `v = 4` (`x_j % 32 = 15`): `∃ j, (x_j % 81 = 40 ∧ x_j % 2592 = 1903) ∨ (x_j % 81 = 20 ∧ x_j % 2592 = 911)` (`96.30%` killed);
   - `v = 5` (`x_j % 64 = 31`): `∃ j, (x_j % 243 = 121 ∧ x_j % 15552 = 607) ∨ (x_j % 243 = 182 ∧ x_j % 15552 = 12575)` (`98.77%` killed)!
3. **Exact `u_j` `2`-Step Carry-Automaton Rigidity (`∀ m ≥ 1`)**:
   - Exact recurrence: `2 ^ (c.d j + c.a (next j)) * u_{j+1} = 3 ^ (c.a j) * u_j + (2 ^ (c.d j) - 1)`;
   - Exact `2`-adic valuation: `2 ^ (c.d j) ∣ 3 ^ (c.a j) * u_j - 1 ∧ ¬ 2 ^ (c.d j + 1) ∣ 3 ^ (c.a j) * u_j - 1`;
   - Exact `mod 4` switch: `c.d j = 1 ↔ (3 ^ (c.a j) * u_j) % 4 = 3`;
   - Exact `2`-step `3 ^ (c.a j + c.a (next j))` double-valley carry law in `ℤ`! -/
theorem universal_zero_census_constant_val_crt_exponential_collapse_and_carry_automaton :
    (∀ c : MCircuitW43 1, 29 ≤ c.a ⟨0, by decide⟩) ∧
    (∀ {m : ℕ} (c : MCircuitW43 m),
      (¬ ∀ j : Fin m, c.a j = 1) ∧
      (∀ v : ℕ, 2 ≤ v → (∀ j : Fin m, c.a j = v) →
        (∃ j1 : Fin m, 1 ≤ c.d j1 ∧ 17 * c.d j1 < 10 * v ∧
          3 ^ v ∣ 2 ^ (c.d j1) * c.x (nextIdxW43 c.hm j1) + 1) ∧
        (∃ j2 : Fin m, 38 * v < 65 * c.d j2) ∧
        (v ≤ 28 → 2 ≤ m ∧ ∃ j1 j2 : Fin m, c.d j1 < c.d j2)) ∧
      (((∀ j : Fin m, c.x j % 8 = 3) → ∃ j : Fin m, c.x j % 9 = 4 ∧ c.x j % 72 = 67) ∧
       ((∀ j : Fin m, c.x j % 16 = 7) → ∃ j : Fin m, c.x j % 27 = 13 ∧ c.x j % 432 = 391) ∧
       ((∀ j : Fin m, c.x j % 32 = 15) →
         ∃ j : Fin m, (c.x j % 81 = 40 ∧ c.x j % 2592 = 1903) ∨
                      (c.x j % 81 = 20 ∧ c.x j % 2592 = 911)) ∧
       ((∀ j : Fin m, c.x j % 64 = 31) →
         ∃ j : Fin m, (c.x j % 243 = 121 ∧ c.x j % 15552 = 607) ∨
                      (c.x j % 243 = 182 ∧ c.x j % 15552 = 12575))) ∧
      (∀ j : Fin m,
        2 ^ (c.d j + c.a (nextIdxW43 c.hm j)) * valleyOddQuotW43 c (nextIdxW43 c.hm j) =
          3 ^ (c.a j) * valleyOddQuotW43 c j + (2 ^ (c.d j) - 1) ∧
        (2 ^ (c.d j) ∣ 3 ^ (c.a j) * valleyOddQuotW43 c j - 1 ∧
          ¬ 2 ^ (c.d j + 1) ∣ 3 ^ (c.a j) * valleyOddQuotW43 c j - 1) ∧
        (c.d j = 1 ↔ (3 ^ (c.a j) * valleyOddQuotW43 c j) % 4 = 3) ∧
        ((3 ^ (c.a j + c.a (nextIdxW43 c.hm j)) : ℕ) : ℤ) ∣
          (2 : ℤ) ^ (c.d j + c.a (nextIdxW43 c.hm j) + c.d (nextIdxW43 c.hm j)) *
            (c.x (nextIdxW43 c.hm (nextIdxW43 c.hm j)) : ℤ) +
          (2 : ℤ) ^ (c.d j + c.a (nextIdxW43 c.hm j)) -
          (3 : ℤ) ^ (c.a (nextIdxW43 c.hm j)) * ((2 : ℤ) ^ (c.d j) - 1))) := by
  have hgap28 : ∀ v d : ℕ, 1 ≤ v → v ≤ 28 → ¬ (17 * d < 10 * v ∧ 38 * v < 65 * d) := by
    intro v d hv1 hv28 ⟨h1, h2⟩; interval_cases v <;> omega
  refine ⟨fun c => ?_, fun {m} c => ?_⟩
  · -- Zero 1-circuits for a_0 ≤ 28
    have hs := universal_zero_census_sharp_pure_nat_log_sandwich_and_global_circuit_product c
    obtain ⟨j1, hj1⟩ := hs.2.2.2.2.2.1
    obtain ⟨j2, hj2⟩ := hs.2.2.2.2.2.2.1
    have e1 : j1 = ⟨0, by decide⟩ := Subsingleton.elim _ _
    have e2 : j2 = ⟨0, by decide⟩ := Subsingleton.elim _ _
    subst e1; subst e2
    by_contra hlt
    exact hgap28 (c.a ⟨0, by decide⟩) (c.d ⟨0, by decide⟩) (c.ha_pos _) (by omega) ⟨hj1, hj2⟩
  · have hs := universal_zero_census_sharp_pure_nat_log_sandwich_and_global_circuit_product c
    have hno1 : ¬ ∀ j : Fin m, c.a j = 1 := by
      intro hall
      obtain ⟨j1, hj1⟩ := hs.2.2.2.2.2.1
      rw [hall j1] at hj1; have := c.hd_pos j1; omega
    have hconst : ∀ v : ℕ, 2 ≤ v → (∀ j : Fin m, c.a j = v) →
        (∃ j1 : Fin m, 1 ≤ c.d j1 ∧ 17 * c.d j1 < 10 * v ∧
          3 ^ v ∣ 2 ^ (c.d j1) * c.x (nextIdxW43 c.hm j1) + 1) ∧
        (∃ j2 : Fin m, 38 * v < 65 * c.d j2) ∧
        (v ≤ 28 → 2 ≤ m ∧ ∃ j1 j2 : Fin m, c.d j1 < c.d j2) := by
      intro v hv2 hall
      obtain ⟨j1, hj1⟩ := hs.2.2.2.2.2.1
      obtain ⟨j2, hj2⟩ := hs.2.2.2.2.2.2.1
      rw [hall j1] at hj1
      rw [hall j2] at hj2
      have hcar : 3 ^ v ∣ 2 ^ (c.d j1) * c.x (nextIdxW43 c.hm j1) + 1 := by
        have h1 := (valley_carry_exact_w43 c j1).2.2
        rw [hall j1] at h1
        exact ⟨valleyOddQuotW43 c j1, by rw [← h1]⟩
      refine ⟨⟨j1, c.hd_pos j1, hj1, hcar⟩, ⟨j2, hj2⟩, fun hv28 => ?_⟩
      have hlt_d : c.d j1 < c.d j2 := by
        by_contra hge
        exact hgap28 v (c.d j1) (by omega) hv28 ⟨hj1, by omega⟩
      have hm2 : 2 ≤ m := by
        by_contra hlt_m
        have hm1 : m = 1 := by have := c.hm; omega
        have heq : j1 = j2 := Fin.ext (by have := j1.2; have := j2.2; omega)
        rw [heq] at hlt_d; omega
      exact ⟨hm2, j1, j2, hlt_d⟩
    -- Helper: x_j % 2^(v+1) = 2^v - 1 implies c.a j = v
    have hval_of_mod : ∀ (v : ℕ) (j : Fin m), 1 ≤ v → c.x j % 2 ^ (v + 1) = 2 ^ v - 1 → c.a j = v := by
      intro v j hv hmod
      have h2v_pos : 1 ≤ 2 ^ v := Nat.one_le_pow _ _ (by decide)
      have h2v_dvd : 2 ^ v ∣ c.x j + 1 := by
        have hdm := Nat.div_add_mod (c.x j) (2 ^ (v + 1))
        rw [hmod] at hdm
        refine ⟨2 * (c.x j / 2 ^ (v + 1)) + 1, ?_⟩
        have h1 : c.x j + 1 = 2 ^ (v + 1) * (c.x j / 2 ^ (v + 1)) + 2 ^ v := by omega
        rw [h1, pow_succ]; ring
      have h2v1_ndvd : ¬ 2 ^ (v + 1) ∣ c.x j + 1 := by
        intro hbad
        have h0 : (c.x j + 1) % 2 ^ (v + 1) = 0 := Nat.mod_eq_zero_of_dvd hbad
        have h2v1 : 2 ^ (v + 1) = 2 * 2 ^ v := by rw [pow_succ]; ring
        have : (c.x j + 1) % 2 ^ (v + 1) = 2 ^ v := by
          rw [Nat.add_mod, hmod, Nat.mod_eq_of_lt (by omega : 1 < 2 ^ (v + 1)),
            show 2 ^ v - 1 + 1 = 2 ^ v by omega, Nat.mod_eq_of_lt (by omega)]
        omega
      have hval := c.hx_val j
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hval.2 (dvd_trans (Nat.pow_dvd_pow 2 (by omega)) h2v_dvd)
      · exact h2v1_ndvd (dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hval.1)
    have hcrt :
        ((∀ j : Fin m, c.x j % 8 = 3) → ∃ j : Fin m, c.x j % 9 = 4 ∧ c.x j % 72 = 67) ∧
        ((∀ j : Fin m, c.x j % 16 = 7) → ∃ j : Fin m, c.x j % 27 = 13 ∧ c.x j % 432 = 391) ∧
        ((∀ j : Fin m, c.x j % 32 = 15) →
          ∃ j : Fin m, (c.x j % 81 = 40 ∧ c.x j % 2592 = 1903) ∨
                       (c.x j % 81 = 20 ∧ c.x j % 2592 = 911)) ∧
        ((∀ j : Fin m, c.x j % 64 = 31) →
          ∃ j : Fin m, (c.x j % 243 = 121 ∧ c.x j % 15552 = 607) ∨
                       (c.x j % 243 = 182 ∧ c.x j % 15552 = 12575)) := by
      refine ⟨fun hall => ?_, fun hall => ?_, fun hall => ?_, fun hall => ?_⟩
      · obtain ⟨⟨j, hd1, hd17, hcar⟩, _, _⟩ := hconst 2 (by decide) (fun j => hval_of_mod 2 j (by decide) (hall j))
        have hdeq : c.d j = 1 := by omega
        rw [hdeq] at hcar; norm_num at hcar
        have h0 : (2 * c.x (nextIdxW43 c.hm j) + 1) % 9 = 0 := Nat.mod_eq_zero_of_dvd hcar
        have h8 := hall (nextIdxW43 c.hm j)
        exact ⟨nextIdxW43 c.hm j, by omega, by omega⟩
      · obtain ⟨⟨j, hd1, hd17, hcar⟩, _, _⟩ := hconst 3 (by decide) (fun j => hval_of_mod 3 j (by decide) (hall j))
        have hdeq : c.d j = 1 := by omega
        rw [hdeq] at hcar; norm_num at hcar
        have h0 : (2 * c.x (nextIdxW43 c.hm j) + 1) % 27 = 0 := Nat.mod_eq_zero_of_dvd hcar
        have h16 := hall (nextIdxW43 c.hm j)
        exact ⟨nextIdxW43 c.hm j, by omega, by omega⟩
      · obtain ⟨⟨j, hd1, hd17, hcar⟩, _, _⟩ := hconst 4 (by decide) (fun j => hval_of_mod 4 j (by decide) (hall j))
        have hd_cases : c.d j = 1 ∨ c.d j = 2 := by omega
        have h32 := hall (nextIdxW43 c.hm j)
        rcases hd_cases with h1 | h2
        · rw [h1] at hcar; norm_num at hcar
          have h0 : (2 * c.x (nextIdxW43 c.hm j) + 1) % 81 = 0 := Nat.mod_eq_zero_of_dvd hcar
          exact ⟨nextIdxW43 c.hm j, Or.inl ⟨by omega, by omega⟩⟩
        · rw [h2] at hcar; norm_num at hcar
          have h0 : (4 * c.x (nextIdxW43 c.hm j) + 1) % 81 = 0 := Nat.mod_eq_zero_of_dvd hcar
          exact ⟨nextIdxW43 c.hm j, Or.inr ⟨by omega, by omega⟩⟩
      · obtain ⟨⟨j, hd1, hd17, hcar⟩, _, _⟩ := hconst 5 (by decide) (fun j => hval_of_mod 5 j (by decide) (hall j))
        have hd_cases : c.d j = 1 ∨ c.d j = 2 := by omega
        have h64 := hall (nextIdxW43 c.hm j)
        rcases hd_cases with h1 | h2
        · rw [h1] at hcar; norm_num at hcar
          have h0 : (2 * c.x (nextIdxW43 c.hm j) + 1) % 243 = 0 := Nat.mod_eq_zero_of_dvd hcar
          exact ⟨nextIdxW43 c.hm j, Or.inl ⟨by omega, by omega⟩⟩
        · rw [h2] at hcar; norm_num at hcar
          have h0 : (4 * c.x (nextIdxW43 c.hm j) + 1) % 243 = 0 := Nat.mod_eq_zero_of_dvd hcar
          exact ⟨nextIdxW43 c.hm j, Or.inr ⟨by omega, by omega⟩⟩
    -- Exact u_j 2-step carry automaton
    have haut : ∀ j : Fin m,
        2 ^ (c.d j + c.a (nextIdxW43 c.hm j)) * valleyOddQuotW43 c (nextIdxW43 c.hm j) =
          3 ^ (c.a j) * valleyOddQuotW43 c j + (2 ^ (c.d j) - 1) ∧
        (2 ^ (c.d j) ∣ 3 ^ (c.a j) * valleyOddQuotW43 c j - 1 ∧
          ¬ 2 ^ (c.d j + 1) ∣ 3 ^ (c.a j) * valleyOddQuotW43 c j - 1) ∧
        (c.d j = 1 ↔ (3 ^ (c.a j) * valleyOddQuotW43 c j) % 4 = 3) ∧
        ((3 ^ (c.a j + c.a (nextIdxW43 c.hm j)) : ℕ) : ℤ) ∣
          (2 : ℤ) ^ (c.d j + c.a (nextIdxW43 c.hm j) + c.d (nextIdxW43 c.hm j)) *
            (c.x (nextIdxW43 c.hm (nextIdxW43 c.hm j)) : ℤ) +
          (2 : ℤ) ^ (c.d j + c.a (nextIdxW43 c.hm j)) -
          (3 : ℤ) ^ (c.a (nextIdxW43 c.hm j)) * ((2 : ℤ) ^ (c.d j) - 1) := by
      intro j
      have hex0 := valley_carry_exact_w43 c j
      have hex1 := valley_carry_exact_w43 c (nextIdxW43 c.hm j)
      have h2d_pos : 1 ≤ 2 ^ (c.d j) := Nat.one_le_pow _ _ (by decide)
      have hrec : 2 ^ (c.d j + c.a (nextIdxW43 c.hm j)) * valleyOddQuotW43 c (nextIdxW43 c.hm j) =
          3 ^ (c.a j) * valleyOddQuotW43 c j + (2 ^ (c.d j) - 1) := by
        calc
          2 ^ (c.d j + c.a (nextIdxW43 c.hm j)) * valleyOddQuotW43 c (nextIdxW43 c.hm j)
              = 2 ^ (c.d j) * (2 ^ (c.a (nextIdxW43 c.hm j)) * valleyOddQuotW43 c (nextIdxW43 c.hm j)) := by
                  rw [pow_add, mul_assoc]
          _ = 2 ^ (c.d j) * (c.x (nextIdxW43 c.hm j) + 1) := by rw [hex1.1]
          _ = (2 ^ (c.d j) * c.x (nextIdxW43 c.hm j) + 1) + (2 ^ (c.d j) - 1) := by rw [mul_add, mul_one]; omega
          _ = 3 ^ (c.a j) * valleyOddQuotW43 c j + (2 ^ (c.d j) - 1) := by rw [hex0.2.2]
      have hsub_eq : 3 ^ (c.a j) * valleyOddQuotW43 c j - 1 = 2 ^ (c.d j) * c.x (nextIdxW43 c.hm j) := by
        omega
      have hval_u : 2 ^ (c.d j) ∣ 3 ^ (c.a j) * valleyOddQuotW43 c j - 1 ∧
          ¬ 2 ^ (c.d j + 1) ∣ 3 ^ (c.a j) * valleyOddQuotW43 c j - 1 := by
        rw [hsub_eq]
        refine ⟨dvd_mul_right _ _, fun ⟨w, hw⟩ => ?_⟩
        rw [pow_succ, mul_assoc] at hw
        have h2x : c.x (nextIdxW43 c.hm j) = 2 * w := Nat.eq_of_mul_eq_mul_left (by positivity) hw
        have := c.hx_odd (nextIdxW43 c.hm j); omega
      have hsw : c.d j = 1 ↔ (3 ^ (c.a j) * valleyOddQuotW43 c j) % 4 = 3 := by
        have hxodd := c.hx_odd (nextIdxW43 c.hm j)
        have hcar := hex0.2.2
        constructor
        · intro hd1
          rw [hd1, pow_one] at hcar
          omega
        · intro hm4
          by_contra hne
          have hd2 : 2 ≤ c.d j := by have := c.hd_pos j; omega
          have h4 : 4 ∣ 2 ^ (c.d j) := by simpa using Nat.pow_dvd_pow 2 hd2
          have h0 : (2 ^ (c.d j) * c.x (nextIdxW43 c.hm j)) % 4 = 0 :=
            Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h4 _)
          omega
      have h2step : ((3 ^ (c.a j + c.a (nextIdxW43 c.hm j)) : ℕ) : ℤ) ∣
          (2 : ℤ) ^ (c.d j + c.a (nextIdxW43 c.hm j) + c.d (nextIdxW43 c.hm j)) *
            (c.x (nextIdxW43 c.hm (nextIdxW43 c.hm j)) : ℤ) +
          (2 : ℤ) ^ (c.d j + c.a (nextIdxW43 c.hm j)) -
          (3 : ℤ) ^ (c.a (nextIdxW43 c.hm j)) * ((2 : ℤ) ^ (c.d j) - 1) := by
        refine ⟨(valleyOddQuotW43 c j : ℤ), ?_⟩
        have hrec_Z : (2 : ℤ) ^ (c.d j + c.a (nextIdxW43 c.hm j)) * (valleyOddQuotW43 c (nextIdxW43 c.hm j) : ℤ) =
            (3 : ℤ) ^ (c.a j) * (valleyOddQuotW43 c j : ℤ) + ((2 : ℤ) ^ (c.d j) - 1) := by
          have h := congrArg (Nat.cast : ℕ → ℤ) hrec
          rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_sub h2d_pos] at h
          push_cast at h; exact h
        have hcar1_Z : (2 : ℤ) ^ (c.d (nextIdxW43 c.hm j)) * (c.x (nextIdxW43 c.hm (nextIdxW43 c.hm j)) : ℤ) + 1 =
            (3 : ℤ) ^ (c.a (nextIdxW43 c.hm j)) * (valleyOddQuotW43 c (nextIdxW43 c.hm j) : ℤ) := by
          exact_mod_cast hex1.2.2
        have hmul_Z := congrArg ((3 : ℤ) ^ (c.a (nextIdxW43 c.hm j)) * ·) hrec_Z
        have hmul2_Z := congrArg ((2 : ℤ) ^ (c.d j + c.a (nextIdxW43 c.hm j)) * ·) hcar1_Z
        push_cast
        rw [pow_add (3 : ℤ), pow_add (2 : ℤ) (c.d j + c.a (nextIdxW43 c.hm j))]
        linear_combination hmul2_Z + hmul_Z
      exact ⟨hrec, hval_u, hsw, h2step⟩
    exact ⟨hno1, hconst, hcrt, haut⟩

-- ============================================================================
-- §3. HEADLINE THEOREM 3: UNIVERSAL QUARTIC & `2^s`-th POWER (`s ≥ 2`)
--     `q x ± 1` ANNIHILATION VIA ANY PRIME FACTOR `r ≡ 5 (mod 8)`
-- ============================================================================

/-- Universal `2`-adic LTE for odd bases: `∀ s ≥ 1, y % 2 = 1 → 2 ^ (s + 2) ∣ y ^ (2 ^ s) - 1`. -/
private lemma two_adic_lte_odd_w43 :
    ∀ s : ℕ, 1 ≤ s → ∀ y : ℕ, y % 2 = 1 → 2 ^ (s + 2) ∣ y ^ (2 ^ s) - 1 := by
  intro s
  induction s with
  | zero => intro h; omega
  | succ k ih =>
      intro _ y hy
      by_cases hk0 : k = 0
      · subst hk0
        have hy1 : 1 ≤ y := by omega
        have h1 : 1 ≤ y ^ 2 := Nat.one_le_pow _ _ hy1
        have hy8 : y % 8 = 1 ∨ y % 8 = 3 ∨ y % 8 = 5 ∨ y % 8 = 7 := by omega
        have hy2 : y ^ 2 % 8 = 1 := by rw [sq, Nat.mul_mod]; rcases hy8 with h | h | h | h <;> rw [h]
        simpa using Nat.dvd_of_mod_eq_zero (by omega : (y ^ 2 - 1) % 8 = 0)
      · have hprev := ih (by omega) y hy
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

/-- For every prime `r ≡ 5 (mod 8)`, `(2 : ZMod r) ^ ((r - 1) / 2) = -1`! -/
private lemma two_pow_half_mod_five_mod8_w43 {r : ℕ} (hr : Nat.Prime r) (hr8 : r % 8 = 5) :
    ((2 : ZMod r) ^ ((r - 1) / 2)) = (-1 : ZMod r) := by
  have : Fact r.Prime := ⟨hr⟩
  have hne2 : r ≠ 2 := by omega
  have hleg : legendreSym r 2 = -1 := by
    rw [legendreSym.at_two hne2, ZMod.χ₈_nat_eq_if_mod_eight]; simp [hr8, (by omega : r % 2 = 1)]
  have heul := legendreSym.eq_pow r 2
  rw [hleg, show r / 2 = (r - 1) / 2 by omega] at heul
  simpa using heul.symm

/-- **Headline Theorem 3 (Universal Quartic & `2^s`-th Power `q x ± 1` Annihilation via `r ≡ 5 (mod 8)`)**:
For EVERY odd `q`, EVERY prime `r ∣ q` with `r % 8 = 5` (`5, 13, 29, 37, 53, 61, ...` — `25%` of all primes!),
and EVERY `s ≥ 2` (`4`-th, `8`-th, `16`-th, `2^s`-th powers):
1. **Exact Valuation Locks (ARBITRARY `x`)**:
   - `q * x + 1 = 2 ^ v * y ^ (2 ^ s) → 4 ∣ v`;
   - `q * x = 2 ^ v * y ^ (2 ^ s) + 1 → v % 4 = 2`!
2. **Total `1`-Step `2^s`-th Power-to-Power Annihilation (`∀ odd y_0, y_1, ∀ v ≥ 1`)**:
   - `q % 16 ≠ 15 → q * y_0 ^ (2 ^ s) + 1 ≠ 2 ^ v * y_1 ^ (2 ^ s)` (`100%` of all primes `q ≡ 5 mod 8` + composites!);
   - `q % 16 ≠ 1 → q % 16 ≠ 5 → q * y_0 ^ (2 ^ s) ≠ 2 ^ v * y_1 ^ (2 ^ s) + 1` (`100%` of all primes `q ≡ 13 mod 16` + composites!)! -/
theorem universal_zero_census_quartic_and_two_pow_s_qx_pm_one_annihilation_via_mod8_five :
    ∀ {q r s : ℕ}, Nat.Prime r → r % 8 = 5 → r ∣ q → 2 ≤ s →
      (∀ x y v : ℕ, q * x + 1 = 2 ^ v * y ^ (2 ^ s) → 4 ∣ v) ∧
      (∀ x y v : ℕ, q * x = 2 ^ v * y ^ (2 ^ s) + 1 → v % 4 = 2) ∧
      (q % 16 ≠ 15 → ∀ y0 y1 v : ℕ, y0 % 2 = 1 → y1 % 2 = 1 → 1 ≤ v →
        q * y0 ^ (2 ^ s) + 1 ≠ 2 ^ v * y1 ^ (2 ^ s)) ∧
      (q % 16 ≠ 1 → q % 16 ≠ 5 → ∀ y0 y1 v : ℕ, y0 % 2 = 1 → y1 % 2 = 1 → 1 ≤ v →
        q * y0 ^ (2 ^ s) ≠ 2 ^ v * y1 ^ (2 ^ s) + 1) := by
  intro q r s hr hr8 hrq hs2
  have : Fact r.Prime := ⟨hr⟩
  set k := (r - 1) / 4
  have hr_eq : r - 1 = 4 * k := by omega
  have hk_odd : k % 2 = 1 := by omega
  have hhalf : (r - 1) / 2 = 2 * k := by omega
  set ζ : ZMod r := (2 : ZMod r) ^ k
  have hζ_sq : ζ ^ 2 = -1 := by
    dsimp [ζ]; rw [← pow_mul, mul_comm k 2, ← hhalf]
    exact two_pow_half_mod_five_mod8_w43 hr hr8
  have hneg1_ne1 : (-1 : ZMod r) ≠ 1 := by
    intro h
    have h2 : (2 : ZMod r) = 0 := by linear_combination -h
    have hr2 : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp h2
    have := Nat.le_of_dvd (by decide) hr2; omega
  have hζ_ne1 : ζ ≠ 1 := by intro h; rw [h, one_pow] at hζ_sq; exact hneg1_ne1 hζ_sq.symm
  have hζ_ne_neg1 : ζ ≠ -1 := by intro h; rw [h] at hζ_sq; norm_num at hζ_sq; exact hneg1_ne1 hζ_sq.symm
  have hζ_pow4 : ζ ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hζ_sq]; norm_num
  have h4_dvd_2s : 4 ∣ 2 ^ s := by simpa using Nat.pow_dvd_pow 2 hs2
  obtain ⟨u, hu⟩ := h4_dvd_2s
  -- Helper: compute ζ ^ v mod 4
  have hζ_mod4 : ∀ v : ℕ, ζ ^ v = ζ ^ (v % 4) := by
    intro v
    conv_lhs => rw [← Nat.div_add_mod v 4]
    rw [pow_add, pow_mul, hζ_pow4, one_pow, one_mul]
  -- Part 1: q * x + 1 = 2^v * y^(2^s) ⇒ 4 ∣ v
  have hplus : ∀ x y v : ℕ, q * x + 1 = 2 ^ v * y ^ (2 ^ s) → 4 ∣ v := by
    intro x y v heq
    have hr_step : r ∣ 2 ^ v * y ^ (2 ^ s) - 1 := by
      have h1 : 2 ^ v * y ^ (2 ^ s) - 1 = q * x := by omega
      rw [h1]; exact dvd_mul_of_dvd_left hrq x
    have hle1 : 1 ≤ 2 ^ v * y ^ (2 ^ s) := by omega
    have hmod : (2 : ZMod r) ^ v * (y : ZMod r) ^ (2 ^ s) = 1 := by
      have h0 : ((2 ^ v * y ^ (2 ^ s) - 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ r).mpr hr_step
      rw [Nat.cast_sub hle1] at h0; push_cast at h0; exact sub_eq_zero.mp h0
    have hy_ne0 : (y : ZMod r) ≠ 0 := by
      intro h0
      have h2s_ne0 : 2 ^ s ≠ 0 := by positivity
      rw [h0, zero_pow h2s_ne0, mul_zero] at hmod
      exact zero_ne_one hmod
    have hpow := congrArg (· ^ k) hmod
    rw [mul_pow, ← pow_mul, ← pow_mul, one_pow, mul_comm v k, pow_mul] at hpow
    have hy_flt : (y : ZMod r) ^ (2 ^ s * k) = 1 := by
      rw [hu, show 4 * u * k = (r - 1) * u by rw [hr_eq]; ring, pow_mul,
        ZMod.pow_card_sub_one_eq_one hy_ne0, one_pow]
    rw [hy_flt, mul_one] at hpow
    change ζ ^ v = 1 at hpow
    rw [hζ_mod4] at hpow
    have hcases : v % 4 = 0 ∨ v % 4 = 1 ∨ v % 4 = 2 ∨ v % 4 = 3 := by omega
    rcases hcases with h0 | h1 | h2 | h3
    · exact Nat.dvd_of_mod_eq_zero h0
    · rw [h1, pow_one] at hpow; exact absurd hpow hζ_ne1
    · rw [h2, hζ_sq] at hpow; exact absurd hpow hneg1_ne1
    · rw [h3, show (3 : ℕ) = 2 + 1 by rfl, pow_add, hζ_sq, pow_one] at hpow
      have : ζ = -1 := by linear_combination -hpow
      exact absurd this hζ_ne_neg1
  -- Part 2: q * x = 2^v * y^(2^s) + 1 ⇒ v % 4 = 2
  have hminus : ∀ x y v : ℕ, q * x = 2 ^ v * y ^ (2 ^ s) + 1 → v % 4 = 2 := by
    intro x y v heq
    have hr_step : r ∣ 2 ^ v * y ^ (2 ^ s) + 1 := by rw [← heq]; exact dvd_mul_of_dvd_left hrq x
    have hmod : (2 : ZMod r) ^ v * (y : ZMod r) ^ (2 ^ s) = -1 := by
      have h0 : ((2 ^ v * y ^ (2 ^ s) + 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ r).mpr hr_step
      push_cast at h0; exact eq_neg_of_add_eq_zero_left h0
    have hy_ne0 : (y : ZMod r) ≠ 0 := by
      intro h0
      have h2s_ne0 : 2 ^ s ≠ 0 := by positivity
      rw [h0, zero_pow h2s_ne0, mul_zero] at hmod
      have : (1 : ZMod r) = 0 := by linear_combination hmod
      exact one_ne_zero this
    have hpow := congrArg (· ^ k) hmod
    rw [mul_pow, ← pow_mul, ← pow_mul, (Nat.odd_iff.mpr hk_odd).neg_one_pow, mul_comm v k, pow_mul] at hpow
    have hy_flt : (y : ZMod r) ^ (2 ^ s * k) = 1 := by
      rw [hu, show 4 * u * k = (r - 1) * u by rw [hr_eq]; ring, pow_mul,
        ZMod.pow_card_sub_one_eq_one hy_ne0, one_pow]
    rw [hy_flt, mul_one] at hpow
    change ζ ^ v = -1 at hpow
    rw [hζ_mod4] at hpow
    have hcases : v % 4 = 0 ∨ v % 4 = 1 ∨ v % 4 = 2 ∨ v % 4 = 3 := by omega
    rcases hcases with h0 | h1 | h2 | h3
    · rw [h0, pow_zero] at hpow; exact absurd hpow.symm hneg1_ne1
    · rw [h1, pow_one] at hpow; exact absurd hpow hζ_ne_neg1
    · exact h2
    · rw [h3, show (3 : ℕ) = 2 + 1 by rfl, pow_add, hζ_sq, pow_one] at hpow
      have : ζ = 1 := by linear_combination -hpow
      exact absurd this hζ_ne1
  -- Helper: odd y ⇒ y^(2^s) % 16 = 1 (since s ≥ 2 ⇒ 16 ∣ y^(2^s) - 1)
  have hy_mod16 : ∀ y : ℕ, y % 2 = 1 → y ^ (2 ^ s) % 16 = 1 := by
    intro y hy
    have h16 : 16 ∣ y ^ (2 ^ s) - 1 :=
      dvd_trans (Nat.pow_dvd_pow 2 (by omega : 4 ≤ s + 2)) (two_adic_lte_odd_w43 s (by omega) y hy)
    have h1 : 1 ≤ y ^ (2 ^ s) := Nat.one_le_pow _ _ (by omega)
    have h0 : (y ^ (2 ^ s) - 1) % 16 = 0 := Nat.mod_eq_zero_of_dvd h16
    omega
  refine ⟨hplus, hminus, ?_, ?_⟩
  · -- Part 3: q % 16 ≠ 15 ⇒ 100% kill on q * y0^(2^s) + 1 = 2^v * y1^(2^s)
    intro hq15 y0 y1 v hy0 hy1 hv1 heq
    have h4v := hplus (y0 ^ (2 ^ s)) y1 v heq
    have hv4 : 4 ≤ v := Nat.le_of_dvd (by omega) h4v
    have h16_rhs : 16 ∣ 2 ^ v * y1 ^ (2 ^ s) :=
      dvd_mul_of_dvd_left (by simpa using Nat.pow_dvd_pow 2 hv4) _
    rw [← heq] at h16_rhs
    have h0 : (q * y0 ^ (2 ^ s) + 1) % 16 = 0 := Nat.mod_eq_zero_of_dvd h16_rhs
    rw [Nat.add_mod, Nat.mul_mod, hy_mod16 y0 hy0, mul_one, Nat.mod_mod] at h0
    omega
  · -- Part 4: q % 16 ∉ {1, 5} ⇒ 100% kill on q * y0^(2^s) = 2^v * y1^(2^s) + 1
    intro hq1 hq5 y0 y1 v hy0 hy1 hv1 heq
    have hv4 := hminus (y0 ^ (2 ^ s)) y1 v heq
    have hmod_lhs : (q * y0 ^ (2 ^ s)) % 16 = q % 16 := by
      rw [Nat.mul_mod, hy_mod16 y0 hy0, mul_one, Nat.mod_mod]
    by_cases hv2 : v = 2
    · subst hv2
      have hmod_rhs : (2 ^ 2 * y1 ^ (2 ^ s) + 1) % 16 = 5 := by
        rw [Nat.add_mod, Nat.mul_mod, hy_mod16 y1 hy1]; norm_num
      rw [heq] at hmod_lhs; omega
    · have hv6 : 6 ≤ v := by omega
      have h16_dvd : 16 ∣ 2 ^ v * y1 ^ (2 ^ s) :=
        dvd_mul_of_dvd_left (by simpa using Nat.pow_dvd_pow 2 (by omega : 4 ≤ v)) _
      have hmod_rhs : (2 ^ v * y1 ^ (2 ^ s) + 1) % 16 = 1 := by
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h16_dvd]
      rw [heq] at hmod_lhs; omega

-- ============================================================================
-- §4. HEADLINE THEOREM 4: UNIVERSAL ARBITRARY ODD-PRIME `p`-th POWER `q x ± 1`
--     LOCK & TOTAL CUBIC (`q ≡ 4,5 mod 9`) / QUINTIC (`8/20 mod 25`) KILL
-- ============================================================================

/-- **Headline Theorem 4 (Universal Arbitrary Odd-Prime `p`-th Power `q x ± 1` Lock & Cubic/Quintic Annihilation)**:
1. **Universal `p`-th Power Valuation Lock (`∀ odd prime p, ∀ prime r ∣ q`)**:
   Whenever `r % (2 * p) = 1` and `¬ r ∣ 2 ^ ((r - 1) / p) - 1`:
   - `q * x + 1 = 2 ^ v * y ^ p → p ∣ v` AND `q * x = 2 ^ v * y ^ p + 1 → p ∣ v`!
2. **Total Cubic (`p = 3`) `1`-Step Annihilation on `q ≡ 4, 5 (mod 9)`**:
   For ANY `q` having a prime `r ≡ 1 (mod 6)` with `¬ r ∣ 2 ^ ((r - 1) / 3) - 1` and `q % 9 ∈ {4, 5}`,
   for ALL `y0, y1, v` with `¬ 3 ∣ y0`: `q * y0 ^ 3 + 1 ≠ 2 ^ v * y1 ^ 3` AND `q * y0 ^ 3 ≠ 2 ^ v * y1 ^ 3 + 1`!
3. **Total Quintic (`p = 5`) `1`-Step Annihilation on `8/20` (`40%`) of `q mod 25`**:
   For ANY `q` having a prime `r ≡ 1 (mod 10)` with `¬ r ∣ 2 ^ ((r - 1) / 5) - 1` and
   `q % 25 ∈ ({3, 4, 9, 12, 13, 16, 21, 22} : Finset ℕ)`, for ALL `y0, y1, v` with `¬ 5 ∣ y0`:
   `q * y0 ^ 5 + 1 ≠ 2 ^ v * y1 ^ 5` AND `q * y0 ^ 5 ≠ 2 ^ v * y1 ^ 5 + 1`!
4. **Explicit Non-Residue Prime Families**: `r ∈ {7, 13, 19, 37, 61, 67, 73, 79}` (`p = 3`)
   and `r ∈ {11, 31, 41, 61, 71, 101}` (`p = 5`)! -/
theorem universal_zero_census_arbitrary_odd_prime_p_power_qx_pm_one_and_cubic_quintic_annihilation :
    (∀ {p q r : ℕ}, Nat.Prime p → p % 2 = 1 → Nat.Prime r → r % (2 * p) = 1 →
      ¬ r ∣ 2 ^ ((r - 1) / p) - 1 → r ∣ q →
      (∀ x y v : ℕ, q * x + 1 = 2 ^ v * y ^ p → p ∣ v) ∧
      (∀ x y v : ℕ, q * x = 2 ^ v * y ^ p + 1 → p ∣ v)) ∧
    (∀ {q r : ℕ}, Nat.Prime r → r % 6 = 1 → ¬ r ∣ 2 ^ ((r - 1) / 3) - 1 → r ∣ q →
      (q % 9 = 4 ∨ q % 9 = 5) → ∀ y0 y1 v : ℕ, ¬ 3 ∣ y0 →
        q * y0 ^ 3 + 1 ≠ 2 ^ v * y1 ^ 3 ∧ q * y0 ^ 3 ≠ 2 ^ v * y1 ^ 3 + 1) ∧
    (∀ {q r : ℕ}, Nat.Prime r → r % 10 = 1 → ¬ r ∣ 2 ^ ((r - 1) / 5) - 1 → r ∣ q →
      q % 25 ∈ ({3, 4, 9, 12, 13, 16, 21, 22} : Finset ℕ) → ∀ y0 y1 v : ℕ, ¬ 5 ∣ y0 →
        q * y0 ^ 5 + 1 ≠ 2 ^ v * y1 ^ 5 ∧ q * y0 ^ 5 ≠ 2 ^ v * y1 ^ 5 + 1) ∧
    (∀ r ∈ ({7, 13, 19, 37, 61, 67, 73, 79} : Finset ℕ),
      Nat.Prime r ∧ r % 6 = 1 ∧ ¬ r ∣ 2 ^ ((r - 1) / 3) - 1) ∧
    (∀ r ∈ ({11, 31, 41, 61, 71, 101} : Finset ℕ),
      Nat.Prime r ∧ r % 10 = 1 ∧ ¬ r ∣ 2 ^ ((r - 1) / 5) - 1) := by
  -- Part 1: Universal p-th power valuation lock
  have hlock : ∀ {p q r : ℕ}, Nat.Prime p → p % 2 = 1 → Nat.Prime r → r % (2 * p) = 1 →
      ¬ r ∣ 2 ^ ((r - 1) / p) - 1 → r ∣ q →
      (∀ x y v : ℕ, q * x + 1 = 2 ^ v * y ^ p → p ∣ v) ∧
      (∀ x y v : ℕ, q * x = 2 ^ v * y ^ p + 1 → p ∣ v) := by
    intro p q r hp _hp_odd hr hr_mod hnr hrq
    have : Fact r.Prime := ⟨hr⟩
    have hdm : 2 * p * (r / (2 * p)) + 1 = r := by
      have h := Nat.div_add_mod r (2 * p); rwa [hr_mod] at h
    have hrdiv_pos : 1 ≤ r / (2 * p) :=
      Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero, zero_add] at hdm; exact hr.ne_one hdm.symm)
    have hr_gt : 2 * p < r := by
      have : 2 * p ≤ 2 * p * (r / (2 * p)) := Nat.le_mul_of_pos_right _ hrdiv_pos
      omega
    set t := r / (2 * p)
    have hr_sub : r - 1 = 2 * p * t := Nat.sub_eq_of_eq_add hdm.symm
    have hrp_div : (r - 1) / p = 2 * t := by
      rw [hr_sub, show 2 * p * t = p * (2 * t) by ring, Nat.mul_div_cancel_left _ hp.pos]
    set ζ : ZMod r := (2 : ZMod r) ^ ((r - 1) / p)
    have hζ_ne1 : ζ ≠ 1 := by
      intro h1; apply hnr
      have hle1 : 1 ≤ 2 ^ ((r - 1) / p) := Nat.one_le_pow _ _ (by decide)
      apply (ZMod.natCast_eq_zero_iff _ r).mp
      rw [Nat.cast_sub hle1]; push_cast; exact sub_eq_zero.mpr h1
    have hζ_pow_p : ζ ^ p = 1 := by
      dsimp [ζ]; rw [← pow_mul, hrp_div, show 2 * t * p = r - 1 by rw [hr_sub]; ring]
      have h2_ne0 : (2 : ZMod r) ≠ 0 := by
        intro h0; have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 r).mp h0); omega
      exact ZMod.pow_card_sub_one_eq_one h2_ne0
    have hcore : ∀ (y v : ℕ) (sgn : ZMod r), (sgn = 1 ∨ sgn = -1) →
        (2 : ZMod r) ^ v * (y : ZMod r) ^ p = sgn → p ∣ v := by
      intro y v sgn hsgn hmod
      have hy_ne0 : (y : ZMod r) ≠ 0 := by
        intro h0; rw [h0, zero_pow hp.ne_zero, mul_zero] at hmod
        rcases hsgn with rfl | rfl
        · exact zero_ne_one hmod
        · exact one_ne_zero (by linear_combination hmod : (1 : ZMod r) = 0)
      have hpow := congrArg (· ^ ((r - 1) / p)) hmod
      rw [mul_pow, ← pow_mul, ← pow_mul, hrp_div] at hpow
      have hsgn_pow : sgn ^ (2 * t) = 1 := by
        rcases hsgn with rfl | rfl
        · simp
        · rw [pow_mul]; norm_num
      have hy_flt : (y : ZMod r) ^ (p * (2 * t)) = 1 := by
        rw [show p * (2 * t) = r - 1 by rw [hr_sub]; ring]
        exact ZMod.pow_card_sub_one_eq_one hy_ne0
      rw [hsgn_pow, hy_flt, mul_one] at hpow
      have hζ_v : ζ ^ v = 1 := by
        dsimp [ζ]; rw [← pow_mul, hrp_div, mul_comm]; exact hpow
      have hgcd := pow_gcd_eq_one_w43 ζ p v hζ_pow_p hζ_v
      rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left p v) with h1 | hp_eq
      · rw [h1, pow_one] at hgcd; exact absurd hgcd hζ_ne1
      · rw [← hp_eq]; exact Nat.gcd_dvd_right p v
    refine ⟨fun x y v heq => ?_, fun x y v heq => ?_⟩
    · have hr_d : r ∣ 2 ^ v * y ^ p - 1 := by rw [show 2 ^ v * y ^ p - 1 = q * x by omega]; exact dvd_mul_of_dvd_left hrq x
      have hle1 : 1 ≤ 2 ^ v * y ^ p := by omega
      have h0 : ((2 ^ v * y ^ p - 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ r).mpr hr_d
      rw [Nat.cast_sub hle1] at h0; push_cast at h0
      exact hcore y v 1 (Or.inl rfl) (sub_eq_zero.mp h0)
    · have hr_d : r ∣ 2 ^ v * y ^ p + 1 := by rw [← heq]; exact dvd_mul_of_dvd_left hrq x
      have h0 : ((2 ^ v * y ^ p + 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ r).mpr hr_d
      push_cast at h0
      exact hcore y v (-1) (Or.inr rfl) (eq_neg_of_add_eq_zero_left h0)
  refine ⟨hlock, ?_, ?_, ?_, ?_⟩
  · -- Part 2: Total cubic annihilation on q % 9 ∈ {4, 5}
    intro q r hr hr6 hnr hrq hq9 y0 y1 v hnd3
    have hcube9 : ∀ z : ℕ, z ^ 3 % 9 = 0 ∨ z ^ 3 % 9 = 1 ∨ z ^ 3 % 9 = 8 := by
      intro z
      have hz9 : z % 9 = 0 ∨ z % 9 = 1 ∨ z % 9 = 2 ∨ z % 9 = 3 ∨ z % 9 = 4 ∨
          z % 9 = 5 ∨ z % 9 = 6 ∨ z % 9 = 7 ∨ z % 9 = 8 := by omega
      rw [Nat.pow_mod]; rcases hz9 with h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide
    have hy0_9 : y0 ^ 3 % 9 = 1 ∨ y0 ^ 3 % 9 = 8 := by
      have hz9 : y0 % 9 = 1 ∨ y0 % 9 = 2 ∨ y0 % 9 = 4 ∨ y0 % 9 = 5 ∨ y0 % 9 = 7 ∨ y0 % 9 = 8 := by omega
      rw [Nat.pow_mod]; rcases hz9 with h | h | h | h | h | h <;> rw [h] <;> decide
    have hL := hlock (by decide : Nat.Prime 3) (by decide) hr hr6 hnr hrq
    constructor
    · intro heq
      obtain ⟨w, rfl⟩ := hL.1 (y0 ^ 3) y1 v heq
      have hperf : 2 ^ (3 * w) * y1 ^ 3 = (2 ^ w * y1) ^ 3 := by rw [mul_pow, ← pow_mul, mul_comm w 3]
      rw [hperf] at heq
      have hrhs := hcube9 (2 ^ w * y1)
      have hlhs : (q * y0 ^ 3 + 1) % 9 = ((q % 9) * (y0 ^ 3 % 9) + 1) % 9 := by
        rw [Nat.add_mod, Nat.mul_mod]; simp [Nat.add_mod]
      rw [heq] at hlhs
      rcases hq9 with h | h <;> rcases hy0_9 with hy | hy <;>
        rw [h, hy] at hlhs <;> omega
    · intro heq
      obtain ⟨w, rfl⟩ := hL.2 (y0 ^ 3) y1 v heq
      have hperf : 2 ^ (3 * w) * y1 ^ 3 = (2 ^ w * y1) ^ 3 := by rw [mul_pow, ← pow_mul, mul_comm w 3]
      rw [hperf] at heq
      have hrhs := hcube9 (2 ^ w * y1)
      have hlhs : (q * y0 ^ 3) % 9 = ((q % 9) * (y0 ^ 3 % 9)) % 9 := by rw [Nat.mul_mod]
      rw [heq] at hlhs
      rcases hq9 with hq4 | hq5 <;> rcases hy0_9 with hy1' | hy8' <;>
        (try rw [hq4] at hlhs) <;> (try rw [hq5] at hlhs) <;>
        (try rw [hy1'] at hlhs) <;> (try rw [hy8'] at hlhs) <;>
        rcases hrhs with hr0 | hr1 | hr8 <;> omega
  · -- Part 3: Total quintic annihilation on 8/20 of q mod 25
    intro q r hr hr10 hnr hrq hq25 y0 y1 v hnd5
    have hpow5_25 : ∀ z : ℕ, z ^ 5 % 25 = 0 ∨ z ^ 5 % 25 = 1 ∨ z ^ 5 % 25 = 7 ∨
        z ^ 5 % 25 = 18 ∨ z ^ 5 % 25 = 24 := by
      intro z
      have hlt : z % 25 < 25 := Nat.mod_lt z (by decide)
      rw [Nat.pow_mod]
      interval_cases (z % 25) <;> decide
    have hy0_25 : y0 ^ 5 % 25 = 1 ∨ y0 ^ 5 % 25 = 7 ∨ y0 ^ 5 % 25 = 18 ∨ y0 ^ 5 % 25 = 24 := by
      have h5 : y0 % 25 % 5 ≠ 0 := by omega
      have hlt : y0 % 25 < 25 := Nat.mod_lt y0 (by decide)
      rw [Nat.pow_mod]
      interval_cases (y0 % 25) <;> simp_all
    have hL := hlock (by decide : Nat.Prime 5) (by decide) hr hr10 hnr hrq
    have hq_cases : q % 25 = 3 ∨ q % 25 = 4 ∨ q % 25 = 9 ∨ q % 25 = 12 ∨
        q % 25 = 13 ∨ q % 25 = 16 ∨ q % 25 = 21 ∨ q % 25 = 22 := by
      simpa using hq25
    constructor
    · intro heq
      obtain ⟨w, rfl⟩ := hL.1 (y0 ^ 5) y1 v heq
      have hperf : 2 ^ (5 * w) * y1 ^ 5 = (2 ^ w * y1) ^ 5 := by rw [mul_pow, ← pow_mul, mul_comm w 5]
      rw [hperf] at heq
      have hrhs := hpow5_25 (2 ^ w * y1)
      have hlhs : (q * y0 ^ 5 + 1) % 25 = ((q % 25) * (y0 ^ 5 % 25) + 1) % 25 := by
        rw [Nat.add_mod, Nat.mul_mod]; simp [Nat.add_mod]
      rw [heq] at hlhs
      rcases hq_cases with h | h | h | h | h | h | h | h <;> rw [h] at hlhs <;>
        rcases hy0_25 with hy | hy | hy | hy <;> rw [hy] at hlhs <;> omega
    · intro heq
      obtain ⟨w, rfl⟩ := hL.2 (y0 ^ 5) y1 v heq
      have hperf : 2 ^ (5 * w) * y1 ^ 5 = (2 ^ w * y1) ^ 5 := by rw [mul_pow, ← pow_mul, mul_comm w 5]
      rw [hperf] at heq
      have hrhs := hpow5_25 (2 ^ w * y1)
      have hlhs : (q * y0 ^ 5) % 25 = ((q % 25) * (y0 ^ 5 % 25)) % 25 := by rw [Nat.mul_mod]
      rw [heq] at hlhs
      rcases hq_cases with h | h | h | h | h | h | h | h <;> rw [h] at hlhs <;>
        rcases hy0_25 with hy | hy | hy | hy <;> rw [hy] at hlhs <;>
        rcases hrhs with hr0 | hr1 | hr7 | hr18 | hr24 <;> omega
  · intro r hr_mem; fin_cases hr_mem <;> decide
  · intro r hr_mem; fin_cases hr_mem <;> decide

-- ============================================================================
-- §5. HEADLINE THEOREM 5: UNIVERSAL `3x ± 1` `1`-STEP (`3^s`-th POWER) &
--     `2`-STEP CUBE-TARGET PARITY-MOD-3 RIGIDITY (`2/3` OF ALL `(v_0, v_1)` KILLED!)
-- ============================================================================

/-- **Headline Theorem 5 (Universal `3x ± 1` `1`-Step `3^s`-th Power & `2`-Step Cube-Target Parity-Mod-3 Lock)**:
1. **Universal `1`-Step `3 * y0^(3^s) ± 1 = 2^v * y1^(3^s)` Valuation Exclusion (`∀ s ≥ 1`)**:
   Whenever `¬ 3 ∣ y0` and `¬ 3 ∣ y1`, **`¬ 3 ∣ v`** on BOTH `3x + 1` and `3x - 1` (`1/3` of all valuations killed!)!
2. **Universal `2`-Step `3x + 1` AND `3x - 1` Cube-Target Parity-Mod-3 Lock (ARBITRARY `x0 : ℕ`, `¬ 3 ∣ y2`)**:
   - `3 * x0 + 1 = 2 ^ v0 * x1 ∧ 3 * x1 + 1 = 2 ^ v1 * y2 ^ 3 → (v0 % 2 = 1 → v1 % 3 = 1) ∧ (v0 % 2 = 0 → v1 % 3 = 2) ∧ ¬ 3 ∣ v1`;
   - `3 * x0 = 2 ^ v0 * x1 + 1 ∧ 3 * x1 = 2 ^ v1 * y2 ^ 3 + 1 → (v0 % 2 = 1 → v1 % 3 = 1) ∧ (v0 % 2 = 0 → v1 % 3 = 2) ∧ ¬ 3 ∣ v1`!
   (`24/36 = 2/3` of ALL `(v0, v1) mod 6` pairs killed unconditionally, for EVERY starting `x0 : ℕ`!) -/
theorem universal_zero_census_three_x_pm_one_one_step_and_two_step_cubic_target_rigidity :
    (∀ (s y0 y1 v : ℕ), 1 ≤ s → ¬ 3 ∣ y0 → ¬ 3 ∣ y1 →
      (3 * y0 ^ (3 ^ s) + 1 = 2 ^ v * y1 ^ (3 ^ s) → ¬ 3 ∣ v) ∧
      (3 * y0 ^ (3 ^ s) = 2 ^ v * y1 ^ (3 ^ s) + 1 → ¬ 3 ∣ v)) ∧
    (∀ (x0 x1 y2 v0 v1 : ℕ), ¬ 3 ∣ y2 →
      (3 * x0 + 1 = 2 ^ v0 * x1 → 3 * x1 + 1 = 2 ^ v1 * y2 ^ 3 →
        (v0 % 2 = 1 → v1 % 3 = 1) ∧ (v0 % 2 = 0 → v1 % 3 = 2) ∧ ¬ 3 ∣ v1) ∧
      (3 * x0 = 2 ^ v0 * x1 + 1 → 3 * x1 = 2 ^ v1 * y2 ^ 3 + 1 →
        (v0 % 2 = 1 → v1 % 3 = 1) ∧ (v0 % 2 = 0 → v1 % 3 = 2) ∧ ¬ 3 ∣ v1)) := by
  have hpow3s_9 : ∀ (s y : ℕ), 1 ≤ s → ¬ 3 ∣ y → y ^ (3 ^ s) % 9 = 1 ∨ y ^ (3 ^ s) % 9 = 8 := by
    intro s y hs hnd3
    have hy3 : y % 3 = 1 ∨ y % 3 = 2 := by omega
    have hge1 : 1 ≤ y ^ (3 ^ s) := Nat.one_le_pow _ _ (by omega)
    rcases hy3 with h1 | h2
    · left
      have hZ := three_adic_lte_lift_w43.1 s (y : ℤ) ⟨(y / 3 : ℕ), by omega⟩
      have h9Z : ((9 : ℕ) : ℤ) ∣ (y : ℤ) ^ (3 ^ s) - 1 :=
        dvd_trans (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow 3 (by omega : 2 ≤ s + 1))) hZ
      have h9 : 9 ∣ y ^ (3 ^ s) - 1 := by
        have hcast : ((y ^ (3 ^ s) - 1 : ℕ) : ℤ) = (y : ℤ) ^ (3 ^ s) - 1 := by
          rw [Nat.cast_sub hge1]; push_cast; rfl
        rw [← hcast] at h9Z; exact Int.ofNat_dvd.mp h9Z
      have h0 : (y ^ (3 ^ s) - 1) % 9 = 0 := Nat.mod_eq_zero_of_dvd h9
      omega
    · right
      have hZ := three_adic_lte_lift_w43.2 s (y : ℤ) ⟨(y / 3 + 1 : ℕ), by omega⟩
      have h9Z : ((9 : ℕ) : ℤ) ∣ (y : ℤ) ^ (3 ^ s) + 1 :=
        dvd_trans (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow 3 (by omega : 2 ≤ s + 1))) hZ
      have h9 : 9 ∣ y ^ (3 ^ s) + 1 := Int.ofNat_dvd.mp (by exact_mod_cast h9Z)
      have h0 : (y ^ (3 ^ s) + 1) % 9 = 0 := Nat.mod_eq_zero_of_dvd h9
      omega
  have h2_mod9_per : ∀ k : ℕ, 2 ^ k % 9 = 2 ^ (k % 6) % 9 := by
    intro k
    conv_lhs => rw [← Nat.div_add_mod k 6, pow_add, pow_mul]
    rw [Nat.mul_mod, Nat.pow_mod]; norm_num
  refine ⟨fun s y0 y1 v hs hnd0 hnd1 => ?_, fun x0 x1 y2 v0 v1 hnd2 => ?_⟩
  · have hy0 := hpow3s_9 s y0 hs hnd0
    have hy1 := hpow3s_9 s y1 hs hnd1
    constructor
    · intro heq h3v
      obtain ⟨w, rfl⟩ := h3v
      have h2w : 2 ^ (3 * w) % 9 = 1 ∨ 2 ^ (3 * w) % 9 = 8 := by
        rw [h2_mod9_per]
        have : (3 * w) % 6 = 0 ∨ (3 * w) % 6 = 3 := by omega
        rcases this with h | h <;> rw [h] <;> decide
      have hm := congrArg (· % 9) heq
      conv at hm => lhs; rw [Nat.add_mod, Nat.mul_mod]
      conv at hm => rhs; rw [Nat.mul_mod]
      rcases hy0 with h0 | h0 <;> rcases hy1 with h1 | h1 <;> rcases h2w with h2 | h2 <;>
        rw [h0, h1, h2] at hm <;> omega
    · intro heq h3v
      obtain ⟨w, rfl⟩ := h3v
      have h2w : 2 ^ (3 * w) % 9 = 1 ∨ 2 ^ (3 * w) % 9 = 8 := by
        rw [h2_mod9_per]
        have : (3 * w) % 6 = 0 ∨ (3 * w) % 6 = 3 := by omega
        rcases this with h | h <;> rw [h] <;> decide
      have hm := congrArg (· % 9) heq
      conv at hm => lhs; rw [Nat.mul_mod]
      conv at hm => rhs; rw [Nat.add_mod, Nat.mul_mod]
      rcases hy0 with h0 | h0 <;> rcases hy1 with h1 | h1 <;> rcases h2w with h2 | h2 <;>
        rw [h0, h1, h2] at hm <;> omega
  · have hy2 : y2 ^ 3 % 9 = 1 ∨ y2 ^ 3 % 9 = 8 := by
      simpa using hpow3s_9 1 y2 (le_refl 1) hnd2
    have hsolve : ∀ (lhs_mod rhs_mod : ℕ),
        (lhs_mod = (3 + 2 ^ (v0 % 6)) % 9 ∧ rhs_mod = (2 ^ ((v0 + v1) % 6) * (y2 ^ 3 % 9)) % 9 ∧ lhs_mod = rhs_mod) ∨
        (lhs_mod = (2 ^ (v0 % 6) + 3 + 2 ^ ((v0 + v1) % 6) * (y2 ^ 3 % 9)) % 9 ∧ lhs_mod = 0) →
        (v0 % 2 = 1 → v1 % 3 = 1) ∧ (v0 % 2 = 0 → v1 % 3 = 2) ∧ ¬ 3 ∣ v1 := by
      intro lm rm hcond
      have hsum_mod : (v0 + v1) % 6 = (v0 % 6 + v1 % 6) % 6 := Nat.add_mod v0 v1 6
      have hv0_c : v0 % 6 = 0 ∨ v0 % 6 = 1 ∨ v0 % 6 = 2 ∨ v0 % 6 = 3 ∨ v0 % 6 = 4 ∨ v0 % 6 = 5 := by omega
      have hv1_c : v1 % 6 = 0 ∨ v1 % 6 = 1 ∨ v1 % 6 = 2 ∨ v1 % 6 = 3 ∨ v1 % 6 = 4 ∨ v1 % 6 = 5 := by omega
      have hlock_v : (v0 % 2 = 1 → v1 % 3 = 1) ∧ (v0 % 2 = 0 → v1 % 3 = 2) := by
        rcases hcond with ⟨hl, hr, heq⟩ | ⟨hl, h0⟩
        · rw [hl, hr, hsum_mod] at heq
          rcases hy2 with hy | hy <;> rw [hy] at heq <;>
            rcases hv0_c with a | a | a | a | a | a <;>
            rcases hv1_c with b | b | b | b | b | b <;>
            (rw [a, b] at heq; norm_num at heq) <;> omega
        · rw [hl, hsum_mod] at h0
          rcases hy2 with hy | hy <;> rw [hy] at h0 <;>
            rcases hv0_c with a | a | a | a | a | a <;>
            rcases hv1_c with b | b | b | b | b | b <;>
            (rw [a, b] at h0; norm_num at h0) <;> omega
      refine ⟨hlock_v.1, hlock_v.2, fun h3v => ?_⟩
      have h0 : v1 % 3 = 0 := Nat.mod_eq_zero_of_dvd h3v
      by_cases hp : v0 % 2 = 1
      · have := hlock_v.1 hp; omega
      · have := hlock_v.2 (by omega); omega
    constructor
    · intro h1 h2
      have hcomb : 9 * x0 + 3 + 2 ^ v0 = 2 ^ (v0 + v1) * y2 ^ 3 := by
        calc
          9 * x0 + 3 + 2 ^ v0 = 3 * (3 * x0 + 1) + 2 ^ v0 := by ring
          _ = 3 * (2 ^ v0 * x1) + 2 ^ v0 := by rw [h1]
          _ = 2 ^ v0 * (3 * x1 + 1) := by ring
          _ = 2 ^ v0 * (2 ^ v1 * y2 ^ 3) := by rw [h2]
          _ = 2 ^ (v0 + v1) * y2 ^ 3 := by rw [pow_add]; ring
      have hm := congrArg (· % 9) hcomb
      have hl : (9 * x0 + 3 + 2 ^ v0) % 9 = (3 + 2 ^ (v0 % 6)) % 9 := by
        rw [show 9 * x0 + 3 + 2 ^ v0 = 9 * x0 + (3 + 2 ^ v0) by ring, Nat.add_mod,
          Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.add_mod, h2_mod9_per, ← Nat.add_mod]
      have hr : (2 ^ (v0 + v1) * y2 ^ 3) % 9 = (2 ^ ((v0 + v1) % 6) * (y2 ^ 3 % 9)) % 9 := by
        rw [Nat.mul_mod, h2_mod9_per]; conv_rhs => rw [Nat.mul_mod, Nat.mod_mod]
      exact hsolve ((9 * x0 + 3 + 2 ^ v0) % 9) ((2 ^ (v0 + v1) * y2 ^ 3) % 9) (Or.inl ⟨hl, hr, hm⟩)
    · intro h1 h2
      have hcomb : 9 * x0 = 2 ^ (v0 + v1) * y2 ^ 3 + 2 ^ v0 + 3 := by
        calc
          9 * x0 = 3 * (3 * x0) := by ring
          _ = 3 * (2 ^ v0 * x1 + 1) := by rw [h1]
          _ = 2 ^ v0 * (3 * x1) + 3 := by ring
          _ = 2 ^ v0 * (2 ^ v1 * y2 ^ 3 + 1) + 3 := by rw [h2]
          _ = 2 ^ (v0 + v1) * y2 ^ 3 + 2 ^ v0 + 3 := by rw [pow_add]; ring
      have h0 : (2 ^ v0 + 3 + 2 ^ (v0 + v1) * y2 ^ 3) % 9 = 0 := by
        have : 2 ^ v0 + 3 + 2 ^ (v0 + v1) * y2 ^ 3 = 9 * x0 := by linarith
        rw [this, Nat.mul_mod_right]
      have hl : (2 ^ v0 + 3 + 2 ^ (v0 + v1) * y2 ^ 3) % 9 =
          (2 ^ (v0 % 6) + 3 + 2 ^ ((v0 + v1) % 6) * (y2 ^ 3 % 9)) % 9 := by
        have h1m : (2 ^ v0 + 3) % 9 = (2 ^ (v0 % 6) + 3) % 9 := by
          rw [Nat.add_mod, h2_mod9_per, ← Nat.add_mod]
        have h2m : (2 ^ (v0 + v1) * y2 ^ 3) % 9 = (2 ^ ((v0 + v1) % 6) * (y2 ^ 3 % 9)) % 9 := by
          rw [Nat.mul_mod, h2_mod9_per]; conv_rhs => rw [Nat.mul_mod, Nat.mod_mod]
        rw [Nat.add_mod, h1m, h2m, ← Nat.add_mod]
      exact hsolve ((2 ^ v0 + 3 + 2 ^ (v0 + v1) * y2 ^ 3) % 9) 0 (Or.inr ⟨hl, h0⟩)

-- ============================================================================
-- §6. HEADLINE THEOREM 6: MANDATORY 12-WITNESS MULTI-SYSTEM & SHARP ATTAINMENT
--     FALSIFICATION + UNIFIED WAVE 43 MASTER CAPSTONE
-- ============================================================================

/-- **Headline Theorem 6 (Mandatory 12-Witness Multi-System & Sharp Attainment Falsification)**:
1–3. **Sharp Quartic `q x ± 1` Attainment**: `5 * 1^4 - 1 = 4 * 1^4` (`q = 5 ≡ 5 mod 16`, `v = 2`),
   `15 * 1^4 + 1 = 16 * 1^4` (`q = 15 ≡ 15 mod 16`, `v = 4`), `65 * 1^4 - 1 = 64 * 1^4` (`q = 65 ≡ 1 mod 16`, `v = 6`);
4–5. **Sharp Cubic & Quintic Attainment**: `7 * 1^3 + 1 = 8 * 1^3` (`q = 7 ≡ 7 mod 9`, `3 ∣ v = 3`) &
   `31 * 1^5 + 1 = 32 * 1^5` (`q = 31 ≡ 6 mod 25`, `5 ∣ v = 5`);
6–7. **Nontrivial `2`-Step `3x + 1` Cube-Target Witnesses**: `55 → 83 → 5^3` (`v_0 = 1` odd, `v_1 = 1 ≡ 1 mod 3`) &
   `1777 → 1333 → 5^3` (`v_0 = 2` even, `v_1 = 5 ≡ 2 mod 3`), plus `3x + 1 {1}` & `3x - 1 {1}`;
8–12. **Brutal 4-System Cycle Falsification**: `3x - 1 {5, 7}` (`1`-valley), `5x + 1 {1, 3}` & `{17, 43, 27 = 3^3}`,
   `3x + 5 {23, 37, 29}` (all `3` prime), `ℤ_{(2)} {1/5, 5/7, 11/7}`, & negative `3x + 1 {-1}`! -/
theorem wave43_mandatory_multi_system_and_sharp_attainment_falsification :
    (5 * 1 ^ 4 = 2 ^ 2 * 1 ^ 4 + 1 ∧ 5 % 8 = 5 ∧ 5 % 16 = 5) ∧
    (15 * 1 ^ 4 + 1 = 2 ^ 4 * 1 ^ 4 ∧ 5 ∣ 15 ∧ 15 % 16 = 15) ∧
    (65 * 1 ^ 4 = 2 ^ 6 * 1 ^ 4 + 1 ∧ 5 ∣ 65 ∧ 65 % 16 = 1) ∧
    (7 * 1 ^ 3 + 1 = 2 ^ 3 * 1 ^ 3 ∧ 7 % 9 = 7) ∧
    (31 * 1 ^ 5 + 1 = 2 ^ 5 * 1 ^ 5 ∧ 31 % 25 = 6) ∧
    (3 * 55 + 1 = 2 ^ 1 * 83 ∧ 3 * 83 + 1 = 2 ^ 1 * 5 ^ 3) ∧
    (3 * 1777 + 1 = 2 ^ 2 * 1333 ∧ 3 * 1333 + 1 = 2 ^ 5 * 5 ^ 3) ∧
    (3 * 1 ^ 3 + 1 = 2 ^ 2 * 1 ^ 3 ∧ 3 * 1 ^ 3 = 2 ^ 1 * 1 ^ 3 + 1) ∧
    (3 * 5 - 1 = 2 * 7 ∧ 3 * 7 - 1 = 4 * 5) ∧
    (5 * 1 + 1 = 2 * 3 ∧ 5 * 3 + 1 = 16 * 1 ∧ 5 * 17 + 1 = 2 * 43 ∧ 5 * 43 + 1 = 8 * 3 ^ 3 ∧ 5 * 3 ^ 3 + 1 = 8 * 17) ∧
    (3 * 23 + 5 = 2 * 37 ∧ 3 * 37 + 5 = 4 * 29 ∧ 3 * 29 + 5 = 4 * 23) ∧
    (3 * (-1 : ℤ) + 1 = 2 * (-1 : ℤ) ∧ 3 * (1 / 5 : ℚ) + 1 = 8 * (1 / 5 : ℚ) ∧
      3 * (5 / 7 : ℚ) + 1 = 2 * (11 / 7 : ℚ) ∧ 3 * (11 / 7 : ℚ) + 1 = 8 * (5 / 7 : ℚ)) := by
  refine ⟨⟨by norm_num, by decide, by decide⟩, ⟨by norm_num, by decide, by decide⟩,
    ⟨by norm_num, by decide, by decide⟩, ⟨by norm_num, by decide⟩, ⟨by norm_num, by decide⟩,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

/-- **Unified Wave 43 Master Capstone**: bundles the pure-`ℕ` `38/65`–`10/17` sharp circuit sandwich (`0` `ℝ`!),
zero `1`-circuits for `a_0 ≤ 28`, universal constant-`a_j = v` CRT collapses (`v = 2..5` + `u_j` carry-automaton),
quartic/`2^s`-th power `q x ± 1` annihilation via `r ≡ 5 mod 8`, arbitrary odd-prime `p`-th power `q x ± 1` lock
+ cubic (`q ≡ 4,5 mod 9`) & quintic (`8/20 mod 25`) total kill, `3x ± 1` `1`-step & `2`-step cube-target rigidity,
and the 12-witness falsification! -/
theorem universal_zero_census_wave43_master_capstone :
    (∀ c : MCircuitW43 1, 29 ≤ c.a ⟨0, by decide⟩) ∧
    (∀ {m : ℕ} (c : MCircuitW43 m),
      38 * totalKW43 c < 65 * totalBW43 c ∧
      (∀ j : Fin m, 10 * c.a j ≤ 17 * c.d j → c.x (nextIdxW43 c.hm j) < c.x j) ∧
      ((∀ j : Fin m, c.x j % 64 = 31) →
        ∃ j : Fin m, (c.x j % 243 = 121 ∧ c.x j % 15552 = 607) ∨
                     (c.x j % 243 = 182 ∧ c.x j % 15552 = 12575)) ∧
      (∀ j : Fin m, 2 ^ (c.d j) ∣ 3 ^ (c.a j) * valleyOddQuotW43 c j - 1 ∧
        ¬ 2 ^ (c.d j + 1) ∣ 3 ^ (c.a j) * valleyOddQuotW43 c j - 1)) ∧
    (∀ {q r s : ℕ}, Nat.Prime r → r % 8 = 5 → r ∣ q → 2 ≤ s → q % 16 ≠ 15 →
      ∀ y0 y1 v : ℕ, y0 % 2 = 1 → y1 % 2 = 1 → 1 ≤ v →
        q * y0 ^ (2 ^ s) + 1 ≠ 2 ^ v * y1 ^ (2 ^ s)) ∧
    (∀ {q r : ℕ}, Nat.Prime r → r % 6 = 1 → ¬ r ∣ 2 ^ ((r - 1) / 3) - 1 → r ∣ q →
      (q % 9 = 4 ∨ q % 9 = 5) → ∀ y0 y1 v : ℕ, ¬ 3 ∣ y0 →
        q * y0 ^ 3 + 1 ≠ 2 ^ v * y1 ^ 3 ∧ q * y0 ^ 3 ≠ 2 ^ v * y1 ^ 3 + 1) ∧
    (∀ {q r : ℕ}, Nat.Prime r → r % 10 = 1 → ¬ r ∣ 2 ^ ((r - 1) / 5) - 1 → r ∣ q →
      q % 25 ∈ ({3, 4, 9, 12, 13, 16, 21, 22} : Finset ℕ) → ∀ y0 y1 v : ℕ, ¬ 5 ∣ y0 →
        q * y0 ^ 5 + 1 ≠ 2 ^ v * y1 ^ 5 ∧ q * y0 ^ 5 ≠ 2 ^ v * y1 ^ 5 + 1) ∧
    (∀ (x0 x1 y2 v0 v1 : ℕ), ¬ 3 ∣ y2 → 3 * x0 + 1 = 2 ^ v0 * x1 → 3 * x1 + 1 = 2 ^ v1 * y2 ^ 3 →
      (v0 % 2 = 1 → v1 % 3 = 1) ∧ (v0 % 2 = 0 → v1 % 3 = 2) ∧ ¬ 3 ∣ v1) ∧
    (15 * 1 ^ 4 + 1 = 2 ^ 4 * 1 ^ 4 ∧ 7 * 1 ^ 3 + 1 = 2 ^ 3 * 1 ^ 3 ∧
      31 * 1 ^ 5 + 1 = 2 ^ 5 * 1 ^ 5 ∧ 3 * 55 + 1 = 2 ^ 1 * 83 ∧ 3 * 83 + 1 = 2 ^ 1 * 5 ^ 3) := by
  have h2 := universal_zero_census_constant_val_crt_exponential_collapse_and_carry_automaton
  have h4 := universal_zero_census_arbitrary_odd_prime_p_power_qx_pm_one_and_cubic_quintic_annihilation
  have h5 := universal_zero_census_three_x_pm_one_one_step_and_two_step_cubic_target_rigidity
  have h6 := wave43_mandatory_multi_system_and_sharp_attainment_falsification
  refine ⟨h2.1, fun c => ?_,
    fun hr hr8 hrq hs2 hq15 => (universal_zero_census_quartic_and_two_pow_s_qx_pm_one_annihilation_via_mod8_five hr hr8 hrq hs2).2.2.1 hq15,
    h4.2.1, h4.2.2.1, fun x0 x1 y2 v0 v1 hnd2 h1 h2' => (h5.2 x0 x1 y2 v0 v1 hnd2).1 h1 h2',
    ⟨h6.2.1.1, h6.2.2.2.1.1, h6.2.2.2.2.1.1, h6.2.2.2.2.2.1.1, h6.2.2.2.2.2.1.2⟩⟩
  have h1 := universal_zero_census_sharp_pure_nat_log_sandwich_and_global_circuit_product c
  exact ⟨h1.2.2.2.1, h1.2.2.2.2.1, (h2.2 c).2.2.1.2.2.2, fun j => ((h2.2 c).2.2.2 j).2.1⟩

end UniversalZeroCensusSharpSandwichConstantValCRTCarryAutomatonAndPowerOrbits
end
