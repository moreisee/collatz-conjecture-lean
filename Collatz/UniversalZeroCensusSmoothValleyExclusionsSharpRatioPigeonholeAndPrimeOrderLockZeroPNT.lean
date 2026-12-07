module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Phase 25 Pillar 2 Wave 31: 100% Zero-Census Pure `ℕ / ℤ / ℚ` Algebraic Number Theory — Sharp `4 B < 3 K` Excess-Ratio Law (`[LK2A]`), Constant-Drop Distinct-`a` Collision & `a_min`-Shifted `2`-Adic Pigeonhole (`[LK2B]`), `gcd(D, 2^S - 1)` Prime-Order Lock (`[LK2C]`), `8`-Line ALL-`m`, ALL-`K` `{2, 3}`-Smooth Valley Exclusion (`[LL2]`), & Zero-Exception ALL-`m`, ALL-`K`, ALL-PRIME `{2, 3, p}`-Smooth Valley Exclusion for EVERY Prime `p ≡ 5, 7 (mod 8)` (`[LM2]` + Pair-Accounting Extension!)

ZERO `ℝ`, ZERO `Real.log`, ZERO odd-integer census, ZERO Baker, ZERO Zsigmondy, ZERO PNT,
ZERO sieve! Every theorem in this module is proved in 100% standalone pure `ℕ / ℤ / ℚ`
algebraic number theory and paired with mandatory brutal double falsification against:
1. Razor-sharp `ℤ_{(2)}` `4 B = 3 K` boundary witness `65/47 ∈ (1, 3)` (`a = 4, d = 3`).
2. Sharp `a_min`-shifted pigeonhole `ℤ_{(2)}` `2`-circuit `7/23 ↔ 11/23` (`S = 5 = 1 + 0 + 1 + 3`).
3. Exact `p ∣ gcd(D, 2^S - 1) ∧ p ∣ 2^{g_d} - 1 ∧ p ∣ u` `ℤ_{(2)}` `1`-circuit `13/35` (`p = 5`).
4. Integral `3x - 1` `1`-circuit `{5, 7}` (`5 - 1 = 2^2 · 3^0`, `{2, 3}`-smooth valley!).
5. Integral `3x - 1` `2`-circuit `{17..91}` (EXACT `p = 5 ≡ 5 (mod 8), ε_j ∈ {0, 1}` `2`-circuit:
   `17 - 1 = 2^4 · 3^0 · 5^0`, `41 - 1 = 2^3 · 3^0 · 5^1`!).
6. `{2, 3, 5}`-smooth `p^2`-break witness `5^2 · 3^2 - 1 = 2^5 · 7` (`v_2 = 5 > (3/8) · 2`).

## Headline Public Theorems
1. **`universal_sharp_four_B_lt_three_K_distinct_a_pigeonhole_and_prime_order_lock`** (`[LK2]`):
   - Pure-`ℕ` `4 * B < 3 * K` (from `3^K · 2^B ≤ 5^K` and `625 < 648`), killing ALL `m`-circuits
     with `3 a_j ≤ 4 d_j` everywhere (`8 ≤ B ⇒ 11 ≤ K ∧ 19 ≤ S`; `63 ≤ B ⇒ 85 ≤ K ∧ 148 ≤ S`).
   - Distinct-`a` Diophantine inequality `3^{m(m+1)} < 2^{2B + m(m+1)}`, killing ALL constant-drop
     `d_j = 1` distinct-`a` `m`-circuits (`∀ m ≥ 3`) and forcing a collision `a_i = a_j` with
     `a_i + 2 ≤ v_2(|x_i - x_j|)`.
   - `a_min`-Shifted `2`-Adic Pigeonhole (`∀ m ≥ 2` with pairwise distinct valleys):
     `∃ i ≠ j, a_min + Nat.log 2 (m - 1) + 1_{const_a} ≤ v_2(|x_i - x_j|) ≤ S - 3`.
   - Universal `gcd(D, 2^S - 1) = gcd(3^K - 1, 2^S - 1)` Prime-Order Lock:
     `p ∣ gcd(D, 2^S - 1) ⇒ 5 ≤ p ∧ ord_p(2) ∣ S ∧ ord_p(3) ∣ K`, and if `p ∣ 2^{g_d} - 1`
     then `p ∣ gcd(2^K - 1, 3^K - 1)` AND `p ∣ u = (2^S - 1) / den(Φ)`.
2. **`universal_zero_census_two_three_smooth_all_valley_exclusion`** (`[LL2]`):
   - Exact `2`-adic LTE for `3^n - 1` (`v_2 = 1` if `n` odd, `2 + v_2(n)` if `n` even),
     exact `3`-adic LTE for `2^d - 1` (`v_3 = 1 + v_3(d)` for `d ≥ 2` even),
     pure-`ℕ` `8 * d ≤ 3 * n` (`∀ n ≥ 1, n ∉ {1, 2, 4, 6, 8}`) & `3 * (1 + v_3(d)) ≤ d` (`∀ d ≥ 4` even),
     and UNCONDITIONAL exclusion of `{2, 3}`-smooth all-valley `3x + 1` `m`-circuits (`∀ m ≥ 1, ∀ K ≥ 1`).
3. **`universal_zero_census_all_prime_five_seven_mod8_smooth_valley_exclusion`** (`[LM2]` + Extension):
   - Odd-Multiplicity Non-Persistence (`∀ p` prime, `p ≡ 5, 7 (mod 8)`, `f` odd ⇒ `d_j ∈ {1, 2}`
     and `¬(p ∣ x_{j+1} + 1)`, killing all-odd-`f_j` `m`-circuits & forcing `2 ∣ f` on `1`-circuits!).
   - Elementary Catalan-for-`{2, 3}` Theorem: `2^u - 1 = 3^r * p` (`r ≥ 1`, `p ≥ 5` prime)
     `↔ (u = 4 ∧ r = 1 ∧ p = 5) ∨ (u = 6 ∧ r = 2 ∧ p = 7)`.
   - **ZERO-EXCEPTION ALL-`m`, ALL-`K`, ALL-PRIME `{2, 3, p}`-Smooth (`p^2 ∤ x_j + 1`) Valley
     Exclusion Theorem for EVERY Prime `p ≡ 5 (mod 8)` AND EVERY Prime `p ≡ 7 (mod 8)`**
     (including ALL Mersenne primes `2^s - 1`, `∀ s ≥ 3`, via `33 + 8 · v_2(s - 1) ≤ 3 s`
     pair-accounting!).
4. **`wave31_mandatory_double_falsification`** (6 sharp witnesses) & Capstone
   **`phase25_pillar2_wave31_zero_census_smooth_valleys_sharp_ratio_pigeonhole_and_prime_order_lock_master`**.
-/

@[expose] public section

namespace UniversalZeroCensusSmoothValleyExclusionsSharpRatioPigeonhole

-- ============================================================================
-- §1. Standalone Pure-ℕ `m`-Circuit Framework & Shared Algebraic Machinery
-- ============================================================================

/-- Cyclic successor on `Fin m` (`1 ≤ m`). -/
def nextIdxW31 {m : ℕ} (hm : 1 ≤ m) (j : Fin m) : Fin m :=
  ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩

/-- Cyclic rotation by `r` on `Fin m` (`1 ≤ m`). -/
def rotIdxW31 {m : ℕ} (hm : 1 ≤ m) (r : ℕ) (j : Fin m) : Fin m :=
  ⟨(j.val + r) % m, Nat.mod_lt _ (by omega)⟩

/-- A nontrivial positive integer `3x + 1` `m`-circuit (`m ≥ 1`, all valleys `x_j ≥ 3` odd). -/
structure MCircuitW31 (m : ℕ) where
  hm : 1 ≤ m
  a : Fin m → ℕ
  d : Fin m → ℕ
  x : Fin m → ℕ
  ha_pos : ∀ j, 1 ≤ a j
  hd_pos : ∀ j, 1 ≤ d j
  hx_ge3 : ∀ j, 3 ≤ x j
  hx_odd : ∀ j, x j % 2 = 1
  hx_dvd : ∀ j, 2 ^ (a j) ∣ x j + 1
  hx_quot_odd : ∀ j, ((x j + 1) / 2 ^ (a j)) % 2 = 1
  hstep : ∀ j,
    x (nextIdxW31 hm j) * 2 ^ (a j + d j) = 3 ^ (a j) * x j + (3 ^ (a j) - 2 ^ (a j))

/-- A nontrivial positive integer `3x - 1` `m`-circuit (for mandatory double falsification). -/
structure NegMCircuitW31 (m : ℕ) where
  hm : 1 ≤ m
  a : Fin m → ℕ
  d : Fin m → ℕ
  x : Fin m → ℕ
  ha_pos : ∀ j, 1 ≤ a j
  hd_pos : ∀ j, 1 ≤ d j
  hx_ge3 : ∀ j, 3 ≤ x j
  hx_odd : ∀ j, x j % 2 = 1
  hx_dvd : ∀ j, 2 ^ (a j) ∣ x j - 1
  hx_quot_odd : ∀ j, ((x j - 1) / 2 ^ (a j)) % 2 = 1
  hstep : ∀ j,
    x (nextIdxW31 hm j) * 2 ^ (a j + d j) + (3 ^ (a j) - 2 ^ (a j)) = 3 ^ (a j) * x j

/-- A positive `ℤ_{(2)}` rational `3x + 1` `m`-circuit (for mandatory double falsification). -/
structure Z2RationalMCircuitW31 (m : ℕ) where
  hm : 1 ≤ m
  a : Fin m → ℕ
  d : Fin m → ℕ
  w : Fin m → ℚ
  ha_pos : ∀ j, 1 ≤ a j
  hd_pos : ∀ j, 1 ≤ d j
  hw_pos : ∀ j, 0 < w j
  hw_num_odd : ∀ j, (w j).num % 2 = 1
  hw_den_odd : ∀ j, (w j).den % 2 = 1
  hstep : ∀ j,
    w (nextIdxW31 hm j) * (2 : ℚ) ^ (a j + d j) =
      (3 : ℚ) ^ (a j) * w j + ((3 : ℚ) ^ (a j) - (2 : ℚ) ^ (a j))

/-- Odd valley quotient `q_j = (x_j + 1) / 2^{a_j}`. -/
def valleyQuotW31 {m : ℕ} (c : MCircuitW31 m) (j : Fin m) : ℕ :=
  (c.x j + 1) / 2 ^ (c.a j)

/-- Total odd steps `K = ∑ a_j`. -/
def circuitSumAW31 {m : ℕ} (c : MCircuitW31 m) : ℕ := ∑ j : Fin m, c.a j

/-- Total excess even drops `B = ∑ d_j`. -/
def circuitSumDW31 {m : ℕ} (c : MCircuitW31 m) : ℕ := ∑ j : Fin m, c.d j

/-- Total compressed steps `S = K + B`. -/
def circuitSumSW31 {m : ℕ} (c : MCircuitW31 m) : ℕ := circuitSumAW31 c + circuitSumDW31 c

/-- Drop-exponent GCD `g_d = gcd_j d_j`. -/
def circuitGcdDW31 {m : ℕ} (c : MCircuitW31 m) : ℕ := Finset.univ.gcd c.d

/-- Minimum odd run length `a_min = min_j a_j`. -/
def circuitMinAW31 {m : ℕ} (c : MCircuitW31 m) : ℕ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by have := c.hm; omega⟩⟩) c.a

/-- Compressed Collatz map `T(n) = n/2` if even, `(3n+1)/2` if odd. -/
def compTW31 (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Block parity word `1^a 0^d`. -/
def blockWordW31 (a d : ℕ) : List Bool :=
  List.replicate a true ++ List.replicate d false

/-- Full `S`-bit circuit parity word. -/
def circuitWordW31 {m : ℕ} (c : MCircuitW31 m) : List Bool :=
  (List.ofFn (fun j : Fin m => blockWordW31 (c.a j) (c.d j))).flatten

/-- LSB-first binary integer value of a bit word. -/
def wordValW31 : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * wordValW31 bs

/-- Number of `true` bits in a bit word. -/
def wordCountW31 : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + wordCountW31 bs

/-- Exact Collatz `W`-numerator of a parity word. -/
def wordStepW31 : List Bool → ℕ
  | [] => 0
  | false :: bs => 2 * wordStepW31 bs
  | true :: bs => 3 ^ (wordCountW31 bs) + 2 * wordStepW31 bs

/-- Exact `2`-adic periodic Syracuse conjugacy `Φ(w) = -wordVal(w) / (2^|w| - 1)`. -/
def phiWordW31 (w : List Bool) : ℚ :=
  -(wordValW31 w : ℚ) / ((2 ^ w.length - 1 : ℕ) : ℚ)

/-- Exact `2`-adic conjugacy `Φ(c)` of an `m`-circuit. -/
def phiCircW31 {m : ℕ} (c : MCircuitW31 m) : ℚ :=
  phiWordW31 (circuitWordW31 c)

/-- Exact `2`-adic conjugacy `Φ(c)` of a `ℤ_{(2)}` rational `m`-circuit. -/
def phiZ2CircW31 {m : ℕ} (c : Z2RationalMCircuitW31 m) : ℚ :=
  phiWordW31 ((List.ofFn (fun j : Fin m => blockWordW31 (c.a j) (c.d j))).flatten)

/-- Cyclic rotation of an `m`-circuit by `r` blocks. -/
def rotCircW31 {m : ℕ} (c : MCircuitW31 m) (r : ℕ) : MCircuitW31 m where
  hm := c.hm
  a := fun j => c.a (rotIdxW31 c.hm r j)
  d := fun j => c.d (rotIdxW31 c.hm r j)
  x := fun j => c.x (rotIdxW31 c.hm r j)
  ha_pos := fun j => c.ha_pos _
  hd_pos := fun j => c.hd_pos _
  hx_ge3 := fun j => c.hx_ge3 _
  hx_odd := fun j => c.hx_odd _
  hx_dvd := fun j => c.hx_dvd _
  hx_quot_odd := fun j => c.hx_quot_odd _
  hstep := fun j => by
    have hcomm : rotIdxW31 c.hm r (nextIdxW31 c.hm j) = nextIdxW31 c.hm (rotIdxW31 c.hm r j) := by
      apply Fin.ext
      dsimp only [rotIdxW31, nextIdxW31]
      rw [Nat.mod_add_mod, Nat.mod_add_mod]
      congr 1; ring
    rw [hcomm]
    exact c.hstep _

private lemma rotIdx_bijective_w31 {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    Function.Bijective (rotIdxW31 hm r) := by
  have hinv : Function.LeftInverse (rotIdxW31 hm (m - r % m)) (rotIdxW31 hm r) ∧
      Function.RightInverse (rotIdxW31 hm (m - r % m)) (rotIdxW31 hm r) := by
    constructor <;> intro j <;> apply Fin.ext <;> dsimp only [rotIdxW31]
    · rw [Nat.mod_add_mod]
      have hrm : r % m < m := Nat.mod_lt r (by omega)
      have h1 : j.val + r + (m - r % m) = j.val + m * (r / m + 1) := by
        have := Nat.div_add_mod r m; rw [mul_add, mul_one]; omega
      rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
    · rw [Nat.mod_add_mod]
      have hrm : r % m < m := Nat.mod_lt r (by omega)
      have h1 : j.val + (m - r % m) + r = j.val + m * (r / m + 1) := by
        have := Nat.div_add_mod r m; rw [mul_add, mul_one]; omega
      rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
  exact ⟨hinv.1.injective, hinv.2.surjective⟩

private lemma nextIdx_bijective_w31 {m : ℕ} (hm : 1 ≤ m) :
    Function.Bijective (nextIdxW31 hm) := by
  have heq : nextIdxW31 hm = rotIdxW31 hm 1 := by funext j; rfl
  rw [heq]; exact rotIdx_bijective_w31 hm 1

private lemma two_pow_lt_three_pow_w31 {k : ℕ} (hk : 1 ≤ k) : 2 ^ k < 3 ^ k :=
  Nat.pow_lt_pow_left (by decide) (by omega)

private lemma circuit_sumA_pos_w31 {m : ℕ} (c : MCircuitW31 m) : 1 ≤ circuitSumAW31 c := by
  have h0 : Fin m := ⟨0, by have := c.hm; omega⟩
  calc 1 ≤ c.a h0 := c.ha_pos h0
    _ ≤ ∑ j : Fin m, c.a j :=
        Finset.single_le_sum (f := c.a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ h0)

private lemma circuit_sumD_pos_w31 {m : ℕ} (c : MCircuitW31 m) : 1 ≤ circuitSumDW31 c := by
  have h0 : Fin m := ⟨0, by have := c.hm; omega⟩
  calc 1 ≤ c.d h0 := c.hd_pos h0
    _ ≤ ∑ j : Fin m, c.d j :=
        Finset.single_le_sum (f := c.d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ h0)

private lemma valley_eq_w31 {m : ℕ} (c : MCircuitW31 m) (j : Fin m) :
    c.x j + 1 = 2 ^ (c.a j) * valleyQuotW31 c j :=
  (Nat.mul_div_cancel' (c.hx_dvd j)).symm

private lemma valleyQuot_pos_w31 {m : ℕ} (c : MCircuitW31 m) (j : Fin m) :
    1 ≤ valleyQuotW31 c j := by
  have hodd : valleyQuotW31 c j % 2 = 1 := c.hx_quot_odd j
  omega

private lemma valley_q_step_w31 {m : ℕ} (c : MCircuitW31 m) (j : Fin m) :
    valleyQuotW31 c j * 3 ^ (c.a j) - 1 = 2 ^ (c.d j) * c.x (nextIdxW31 c.hm j) := by
  have hs := c.hstep j
  have hv := valley_eq_w31 c j
  have hle : 2 ^ (c.a j) ≤ 3 ^ (c.a j) := le_of_lt (two_pow_lt_three_pow_w31 (c.ha_pos j))
  have hq3_pos : 1 ≤ valleyQuotW31 c j * 3 ^ (c.a j) := by
    have hq1 := valleyQuot_pos_w31 c j
    have h31 : 1 ≤ 3 ^ (c.a j) := Nat.one_le_pow _ _ (by decide)
    exact Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by omega))
  have h2a_pos : 0 < 2 ^ (c.a j) := by positivity
  apply Nat.mul_left_cancel h2a_pos
  have h1 : 2 ^ (c.a j) * (valleyQuotW31 c j * 3 ^ (c.a j) - 1) =
      3 ^ (c.a j) * (2 ^ (c.a j) * valleyQuotW31 c j) - 2 ^ (c.a j) := by
    rw [Nat.mul_sub_left_distrib, mul_one]; ring_nf
  have h2 : 3 ^ (c.a j) * (c.x j + 1) - 2 ^ (c.a j) =
      3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j)) := by
    rw [mul_add, mul_one]; omega
  rw [h1, ← hv, h2, ← hs, pow_add]; ring

/-- No valley of ANY `3x + 1` `m`-circuit is divisible by `3`. -/
private lemma circuit_three_not_dvd_x_w31 {m : ℕ} (c : MCircuitW31 m) (j : Fin m) :
    ¬(3 ∣ c.x j) := by
  obtain ⟨i, hi⟩ := (nextIdx_bijective_w31 c.hm).surjective j
  have hs := valley_q_step_w31 c i
  rw [hi] at hs
  intro h3x
  have h3rhs : 3 ∣ 2 ^ (c.d i) * c.x j := dvd_mul_of_dvd_right h3x _
  rw [← hs] at h3rhs
  have h3a : 3 ∣ 3 ^ (c.a i) := dvd_pow_self 3 (by have := c.ha_pos i; omega)
  have h3lhs : 3 ∣ valleyQuotW31 c i * 3 ^ (c.a i) := dvd_mul_of_dvd_right h3a _
  have hpos : 1 ≤ valleyQuotW31 c i * 3 ^ (c.a i) :=
    Nat.succ_le_of_lt (Nat.mul_pos (valleyQuot_pos_w31 c i) (by positivity))
  obtain ⟨r, hr⟩ := h3lhs
  obtain ⟨s, hs'⟩ := h3rhs
  omega

private lemma finset_prod_pos_w31 {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → ℕ) (hf_pos : ∀ a ∈ s, 0 < f a) : 0 < ∏ a ∈ s, f a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    rw [Finset.prod_insert hx]
    exact Nat.mul_pos (hf_pos x (Finset.mem_insert_self x t))
      (ih (fun a ha => hf_pos a (Finset.mem_insert_of_mem ha)))

private lemma finset_prod_le_prod_w31 {α : Type*} [DecidableEq α] (s : Finset α)
    (f g : α → ℕ) (hle : ∀ a ∈ s, f a ≤ g a) : ∏ a ∈ s, f a ≤ ∏ a ∈ s, g a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    exact Nat.mul_le_mul (hle x (Finset.mem_insert_self x t))
      (ih (fun a ha => hle a (Finset.mem_insert_of_mem ha)))

private lemma finset_prod_lt_prod_pos_w31 {α : Type*} [DecidableEq α] (s : Finset α)
    (f g : α → ℕ) (hf_pos : ∀ a ∈ s, 0 < f a) (hle : ∀ a ∈ s, f a ≤ g a)
    (hlt : ∃ a ∈ s, f a < g a) : ∏ a ∈ s, f a < ∏ a ∈ s, g a := by
  induction s using Finset.induction_on with
  | empty => obtain ⟨_, hmem, _⟩ := hlt; simp at hmem
  | insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    have hfx : 0 < f x := hf_pos x (Finset.mem_insert_self x t)
    have hft : 0 < ∏ a ∈ t, f a := finset_prod_pos_w31 t f (fun a ha => hf_pos a (Finset.mem_insert_of_mem ha))
    have hgt : ∏ a ∈ t, f a ≤ ∏ a ∈ t, g a :=
      finset_prod_le_prod_w31 t f g (fun a ha => hle a (Finset.mem_insert_of_mem ha))
    obtain ⟨a0, ha0_mem, ha0_lt⟩ := hlt
    rcases Finset.mem_insert.mp ha0_mem with rfl | ha0_t
    · exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ha0_lt hft)
        (Nat.mul_le_mul_left (g a0) hgt)
    · have ht_lt := ih (fun a ha => hf_pos a (Finset.mem_insert_of_mem ha))
        (fun a ha => hle a (Finset.mem_insert_of_mem ha)) ⟨a0, ha0_t, ha0_lt⟩
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (hle x (Finset.mem_insert_self x t)))
        (Nat.mul_lt_mul_of_pos_left ht_lt (lt_of_lt_of_le hfx (hle x (Finset.mem_insert_self x t))))

/-- Pure-`ℕ` `3^K < 2^S` for every `m`-circuit. -/
private lemma circuit_three_pow_lt_two_pow_w31 {m : ℕ} (c : MCircuitW31 m) :
    3 ^ (circuitSumAW31 c) < 2 ^ (circuitSumSW31 c) := by
  have hstep_lt : ∀ j : Fin m, 3 ^ (c.a j) * c.x j < c.x (nextIdxW31 c.hm j) * 2 ^ (c.a j + c.d j) := by
    intro j
    have hs := c.hstep j
    have hlt := two_pow_lt_three_pow_w31 (c.ha_pos j)
    omega
  have hprod_lt : ∏ j : Fin m, (3 ^ (c.a j) * c.x j) <
      ∏ j : Fin m, (c.x (nextIdxW31 c.hm j) * 2 ^ (c.a j + c.d j)) :=
    finset_prod_lt_prod_pos_w31 Finset.univ _ _
      (fun j _ => Nat.mul_pos (by positivity) (by have := c.hx_ge3 j; omega))
      (fun j _ => le_of_lt (hstep_lt j))
      ⟨⟨0, by have := c.hm; omega⟩, Finset.mem_univ _, hstep_lt _⟩
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finset.prod_pow_eq_pow_sum] at hprod_lt
  have hx_perm : ∏ j : Fin m, c.x (nextIdxW31 c.hm j) = ∏ j : Fin m, c.x j :=
    Fintype.prod_bijective (nextIdxW31 c.hm) (nextIdx_bijective_w31 c.hm) _ _ (fun _ => rfl)
  rw [hx_perm, mul_comm (∏ j : Fin m, c.x j)] at hprod_lt
  have hsum_eq : ∑ j : Fin m, (c.a j + c.d j) = circuitSumSW31 c := by
    rw [Finset.sum_add_distrib]; rfl
  rw [hsum_eq] at hprod_lt
  have hx_pos : 0 < ∏ j : Fin m, c.x j :=
    finset_prod_pos_w31 Finset.univ c.x (fun j _ => by have := c.hx_ge3 j; omega)
  exact Nat.lt_of_mul_lt_mul_right hprod_lt

/-- Pure-`ℕ` `3^K · 2^B ≤ 5^K` (from `x_j ≥ 3`!). -/
private lemma circuit_three_pow_mul_two_pow_B_le_five_pow_w31 {m : ℕ} (c : MCircuitW31 m) :
    3 ^ (circuitSumAW31 c) * 2 ^ (circuitSumDW31 c) ≤ 5 ^ (circuitSumAW31 c) := by
  have hstep_le : ∀ (a x : ℕ), 1 ≤ a → 3 ≤ x →
      3 ^ a * (3 ^ a * x + (3 ^ a - 2 ^ a)) ≤ 10 ^ a * x := by
    intro a x ha hx
    induction a with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = 0
      · subst hk; norm_num; omega
      · have hih := ih (by omega)
        have h23 : 2 ^ k ≤ 3 ^ k := le_of_lt (two_pow_lt_three_pow_w31 (by omega))
        have hinner : 3 * (3 ^ (k + 1) * x + (3 ^ (k + 1) - 2 ^ (k + 1))) ≤
            10 * (3 ^ k * x + (3 ^ k - 2 ^ k)) := by
          have h1 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ]; ring
          have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
          have h3 : 4 * 2 ^ k ≤ 3 ^ k * (x + 1) := by
            calc 4 * 2 ^ k ≤ 4 * 3 ^ k := Nat.mul_le_mul_left 4 h23
              _ = 3 ^ k * 4 := mul_comm _ _
              _ ≤ 3 ^ k * (x + 1) := Nat.mul_le_mul_left _ (by omega)
          have h4 : 3 ^ k * (x + 1) = 3 ^ k * x + 3 ^ k := by ring
          have h5 : 3 ^ (k + 1) * x = 3 * (3 ^ k * x) := by rw [h1]; ring
          rw [h5, h1, h2]; omega
        calc 3 ^ (k + 1) * (3 ^ (k + 1) * x + (3 ^ (k + 1) - 2 ^ (k + 1)))
            = 3 ^ k * (3 * (3 ^ (k + 1) * x + (3 ^ (k + 1) - 2 ^ (k + 1)))) := by rw [pow_succ]; ring
          _ ≤ 3 ^ k * (10 * (3 ^ k * x + (3 ^ k - 2 ^ k))) := Nat.mul_le_mul_left _ hinner
          _ = 10 * (3 ^ k * (3 ^ k * x + (3 ^ k - 2 ^ k))) := by ring
          _ ≤ 10 * (10 ^ k * x) := Nat.mul_le_mul_left 10 hih
          _ = 10 ^ (k + 1) * x := by rw [pow_succ]; ring
  have hblk : ∀ j : Fin m,
      c.x (nextIdxW31 c.hm j) * (3 ^ (c.a j) * 2 ^ (c.a j + c.d j)) ≤ c.x j * 10 ^ (c.a j) := by
    intro j
    have hs := c.hstep j
    have hle := hstep_le (c.a j) (c.x j) (c.ha_pos j) (c.hx_ge3 j)
    calc c.x (nextIdxW31 c.hm j) * (3 ^ (c.a j) * 2 ^ (c.a j + c.d j))
        = 3 ^ (c.a j) * (c.x (nextIdxW31 c.hm j) * 2 ^ (c.a j + c.d j)) := by ring
      _ = 3 ^ (c.a j) * (3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j))) := by rw [hs]
      _ ≤ 10 ^ (c.a j) * c.x j := hle
      _ = c.x j * 10 ^ (c.a j) := mul_comm _ _
  have hprod : ∏ j : Fin m, (c.x (nextIdxW31 c.hm j) * (3 ^ (c.a j) * 2 ^ (c.a j + c.d j))) ≤
      ∏ j : Fin m, (c.x j * 10 ^ (c.a j)) :=
    finset_prod_le_prod_w31 Finset.univ _ _ (fun j _ => hblk j)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum] at hprod
  have hx_perm : ∏ j : Fin m, c.x (nextIdxW31 c.hm j) = ∏ j : Fin m, c.x j :=
    Fintype.prod_bijective (nextIdxW31 c.hm) (nextIdx_bijective_w31 c.hm) _ _ (fun _ => rfl)
  rw [hx_perm] at hprod
  have hsum_eq : ∑ j : Fin m, (c.a j + c.d j) = circuitSumAW31 c + circuitSumDW31 c := by
    rw [Finset.sum_add_distrib]; rfl
  rw [hsum_eq] at hprod
  have hx_pos : 0 < ∏ j : Fin m, c.x j :=
    finset_prod_pos_w31 Finset.univ c.x (fun j _ => by have := c.hx_ge3 j; omega)
  have h10 : 3 ^ (circuitSumAW31 c) * 2 ^ (circuitSumAW31 c + circuitSumDW31 c) ≤
      10 ^ (circuitSumAW31 c) := Nat.le_of_mul_le_mul_left hprod hx_pos
  have hsplit : 3 ^ (circuitSumAW31 c) * 2 ^ (circuitSumAW31 c + circuitSumDW31 c) =
      2 ^ (circuitSumAW31 c) * (3 ^ (circuitSumAW31 c) * 2 ^ (circuitSumDW31 c)) := by
    rw [pow_add]; ring
  have h10_eq : 10 ^ (circuitSumAW31 c) = 2 ^ (circuitSumAW31 c) * 5 ^ (circuitSumAW31 c) := by
    rw [show (10 : ℕ) = 2 * 5 by decide, mul_pow]
  rw [hsplit, h10_eq] at h10
  exact Nat.le_of_mul_le_mul_left h10 (by positivity)

private lemma two_pow_sub_one_dvd_of_dvd_w31 {a b : ℕ} (hab : a ∣ b) :
    (2 ^ a - 1) ∣ (2 ^ b - 1) := by
  obtain ⟨k, rfl⟩ := hab
  induction k with
  | zero => simp
  | succ n ih =>
    have hpow : 2 ^ (a * (n + 1)) = 2 ^ (a * n) * 2 ^ a := by rw [mul_add, mul_one, pow_add]
    have h1 : 1 ≤ 2 ^ (a * n) := Nat.one_le_pow _ _ (by decide)
    have h2 : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by decide)
    have hsplit : 2 ^ (a * (n + 1)) - 1 = (2 ^ (a * n) - 1) * 2 ^ a + (2 ^ a - 1) := by
      rw [hpow, Nat.sub_mul, one_mul]
      have hle : 2 ^ a ≤ 2 ^ (a * n) * 2 ^ a := Nat.le_mul_of_pos_left _ (by omega)
      omega
    rw [hsplit]
    exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_refl _)

private lemma wordVal_append_w31 (u v : List Bool) :
    wordValW31 (u ++ v) = wordValW31 u + 2 ^ u.length * wordValW31 v := by
  induction u with
  | nil => simp [wordValW31]
  | cons b bs ih =>
    simp only [List.cons_append, wordValW31, ih, List.length_cons, pow_succ]; ring

private lemma wordCount_append_w31 (u v : List Bool) :
    wordCountW31 (u ++ v) = wordCountW31 u + wordCountW31 v := by
  induction u with
  | nil => simp [wordCountW31]
  | cons b bs ih => simp only [List.cons_append, wordCountW31, ih]; ring

private lemma wordStepW_append_w31 (u v : List Bool) :
    wordStepW31 (u ++ v) = 3 ^ (wordCountW31 v) * wordStepW31 u + 2 ^ u.length * wordStepW31 v := by
  induction u with
  | nil => simp [wordStepW31]
  | cons b bs ih =>
    cases b with
    | false =>
      simp only [List.cons_append, wordStepW31, ih, List.length_cons, pow_succ]; ring
    | true =>
      simp only [List.cons_append, wordStepW31, wordCount_append_w31, ih, List.length_cons,
        pow_add, pow_succ]
      ring

private lemma wordVal_replicate_true_w31 (a : ℕ) :
    wordValW31 (List.replicate a true) = 2 ^ a - 1 := by
  induction a with
  | zero => simp [wordValW31]
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
    simp only [List.replicate_succ, wordValW31, ↓reduceIte, ih, pow_succ]; omega

private lemma wordVal_replicate_false_w31 (d : ℕ) :
    wordValW31 (List.replicate d false) = 0 := by
  induction d with
  | zero => simp [wordValW31]
  | succ k ih => simp [List.replicate_succ, wordValW31, ih]

private lemma wordCount_replicate_true_w31 (a : ℕ) :
    wordCountW31 (List.replicate a true) = a := by
  induction a with
  | zero => simp [wordCountW31]
  | succ k ih => simp [List.replicate_succ, wordCountW31, ih]; omega

private lemma wordCount_replicate_false_w31 (d : ℕ) :
    wordCountW31 (List.replicate d false) = 0 := by
  induction d with
  | zero => simp [wordCountW31]
  | succ k ih => simp [List.replicate_succ, wordCountW31, ih]

private lemma wordStepW_replicate_true_w31 (a : ℕ) :
    wordStepW31 (List.replicate a true) = 3 ^ a - 2 ^ a := by
  induction a with
  | zero => simp [wordStepW31]
  | succ k ih =>
    have hle : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by decide) k
    simp only [List.replicate_succ, wordStepW31, wordCount_replicate_true_w31, ih, pow_succ]
    omega

private lemma wordStepW_replicate_false_w31 (d : ℕ) :
    wordStepW31 (List.replicate d false) = 0 := by
  induction d with
  | zero => simp [wordStepW31]
  | succ k ih => simp [List.replicate_succ, wordStepW31, ih]

private lemma blockWord_props_w31 (a d : ℕ) :
    (blockWordW31 a d).length = a + d ∧
    wordCountW31 (blockWordW31 a d) = a ∧
    wordValW31 (blockWordW31 a d) = 2 ^ a - 1 ∧
    wordStepW31 (blockWordW31 a d) = 3 ^ a - 2 ^ a := by
  dsimp only [blockWordW31]
  refine ⟨by simp, ?_, ?_, ?_⟩
  · rw [wordCount_append_w31, wordCount_replicate_true_w31, wordCount_replicate_false_w31, add_zero]
  · rw [wordVal_append_w31, wordVal_replicate_true_w31, wordVal_replicate_false_w31, mul_zero, add_zero]
  · rw [wordStepW_append_w31, wordCount_replicate_false_w31, wordStepW_replicate_true_w31,
      wordStepW_replicate_false_w31, pow_zero, one_mul, mul_zero, add_zero]

private lemma blockWord_getElem_w31 (a d t : ℕ) (ht : t < (blockWordW31 a d).length) :
    (blockWordW31 a d)[t]'ht = decide (t < a) := by
  have hlen : (blockWordW31 a d).length = a + d := (blockWord_props_w31 a d).1
  by_cases hta : t < a
  · have hlt : t < (List.replicate a true).length := by simp; omega
    have hA : (List.replicate a true ++ List.replicate d false)[t]'(by simp; omega) =
        (List.replicate a true)[t]'hlt := List.getElem_append_left hlt
    simp only [List.getElem_replicate] at hA
    change (List.replicate a true ++ List.replicate d false)[t]'(by simp; omega) = decide (t < a)
    rw [hA]; simp [hta]
  · have hle : (List.replicate a true).length ≤ t := by simp; omega
    have hA : (List.replicate a true ++ List.replicate d false)[t]'(by simp; omega) =
        (List.replicate d false)[t - (List.replicate a true).length]'(by simp; omega) :=
      List.getElem_append_right hle
    simp only [List.getElem_replicate] at hA
    change (List.replicate a true ++ List.replicate d false)[t]'(by simp; omega) = decide (t < a)
    rw [hA]; simp [hta]

private lemma wordVal_lt_two_pow_w31 (w : List Bool) : wordValW31 w < 2 ^ w.length := by
  induction w with
  | nil => simp [wordValW31]
  | cons b bs ih => cases b <;> simp [wordValW31, pow_succ] <;> omega

private lemma wordVal_injective_of_length_eq_w31 {u v : List Bool}
    (hlen : u.length = v.length) (hval : wordValW31 u = wordValW31 v) : u = v := by
  induction u generalizing v with
  | nil => cases v with | nil => rfl | cons _ _ => simp at hlen
  | cons a u' ih =>
    cases v with
    | nil => simp at hlen
    | cons b v' =>
      have hab : a = b := by
        cases a <;> cases b <;> simp [wordValW31] at hval ⊢ <;> omega
      subst hab
      have hval' : wordValW31 u' = wordValW31 v' := by
        cases a <;> simp [wordValW31] at hval <;> omega
      exact congrArg (List.cons a) (ih (by simpa using hlen) hval')

private lemma circuitWord_length_count_w31 {m : ℕ} (c : MCircuitW31 m) :
    (circuitWordW31 c).length = circuitSumSW31 c ∧
    wordCountW31 (circuitWordW31 c) = circuitSumAW31 c := by
  have hgen : ∀ (k : ℕ) (a d : Fin k → ℕ),
      ((List.ofFn (fun j : Fin k => blockWordW31 (a j) (d j))).flatten).length =
        (∑ j : Fin k, a j) + (∑ j : Fin k, d j) ∧
      wordCountW31 ((List.ofFn (fun j : Fin k => blockWordW31 (a j) (d j))).flatten) =
        ∑ j : Fin k, a j := by
    intro k
    induction k with
    | zero => intro a d; simp [wordCountW31]
    | succ n ih =>
      intro a d
      rw [List.ofFn_succ, List.flatten_cons, List.length_append, wordCount_append_w31,
        Fin.sum_univ_succ, Fin.sum_univ_succ]
      obtain ⟨hl, hc⟩ := ih (fun j => a j.succ) (fun j => d j.succ)
      obtain ⟨hbl, hbc, _, _⟩ := blockWord_props_w31 (a 0) (d 0)
      rw [hl, hc, hbl, hbc]
      exact ⟨by omega, by omega⟩
  exact hgen m c.a c.d

private lemma circuitWord_step_identity_w31 {m : ℕ} (c : MCircuitW31 m) :
    c.x ⟨0, by have := c.hm; omega⟩ * (2 ^ (circuitSumSW31 c) - 3 ^ (circuitSumAW31 c)) =
      wordStepW31 (circuitWordW31 c) := by
  have hwalk : ∀ (k : ℕ) (hk : k ≤ m),
      let ws := (List.ofFn (fun i : Fin k =>
        blockWordW31 (c.a ⟨i.val, by omega⟩) (c.d ⟨i.val, by omega⟩))).flatten
      c.x ⟨k % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ * 2 ^ ws.length =
        3 ^ (wordCountW31 ws) * c.x ⟨0, by have := c.hm; omega⟩ + wordStepW31 ws := by
    intro k
    induction k with
    | zero => intro _; simp [wordCountW31, wordStepW31]
    | succ n ih =>
      intro hn
      have hih := ih (by omega)
      set prev := (List.ofFn (fun i : Fin n =>
        blockWordW31 (c.a ⟨i.val, by omega⟩) (c.d ⟨i.val, by omega⟩))).flatten
      set blk := blockWordW31 (c.a ⟨n, by omega⟩) (c.d ⟨n, by omega⟩)
      have hcat : (List.ofFn (fun i : Fin (n + 1) =>
          blockWordW31 (c.a ⟨i.val, by omega⟩) (c.d ⟨i.val, by omega⟩))).flatten =
          prev ++ blk := by
        rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_singleton]
        rfl
      dsimp only
      rw [hcat, List.length_append, wordCount_append_w31, wordStepW_append_w31]
      obtain ⟨hbl, hbc, _, hbw⟩ := blockWord_props_w31 (c.a ⟨n, by omega⟩) (c.d ⟨n, by omega⟩)
      rw [hbl, hbc, hbw]
      have hn_lt : n < m := by omega
      have hmod_n : (⟨n % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ : Fin m) = ⟨n, hn_lt⟩ := by
        apply Fin.ext; exact Nat.mod_eq_of_lt hn_lt
      rw [hmod_n] at hih
      have hs := c.hstep ⟨n, hn_lt⟩
      change c.x ⟨(n + 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ *
          2 ^ (c.a ⟨n, hn_lt⟩ + c.d ⟨n, hn_lt⟩) =
        3 ^ (c.a ⟨n, hn_lt⟩) * c.x ⟨n, hn_lt⟩ + (3 ^ (c.a ⟨n, hn_lt⟩) - 2 ^ (c.a ⟨n, hn_lt⟩)) at hs
      calc c.x ⟨(n + 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ *
              2 ^ (prev.length + (c.a ⟨n, hn_lt⟩ + c.d ⟨n, hn_lt⟩))
          = (c.x ⟨(n + 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ *
              2 ^ (c.a ⟨n, hn_lt⟩ + c.d ⟨n, hn_lt⟩)) * 2 ^ prev.length := by rw [pow_add]; ring
        _ = (3 ^ (c.a ⟨n, hn_lt⟩) * c.x ⟨n, hn_lt⟩ + (3 ^ (c.a ⟨n, hn_lt⟩) - 2 ^ (c.a ⟨n, hn_lt⟩))) *
              2 ^ prev.length := by rw [hs]
        _ = 3 ^ (c.a ⟨n, hn_lt⟩) * (c.x ⟨n, hn_lt⟩ * 2 ^ prev.length) +
              2 ^ prev.length * (3 ^ (c.a ⟨n, hn_lt⟩) - 2 ^ (c.a ⟨n, hn_lt⟩)) := by ring
        _ = 3 ^ (c.a ⟨n, hn_lt⟩) * (3 ^ (wordCountW31 prev) * c.x ⟨0, by have := c.hm; omega⟩ +
              wordStepW31 prev) + 2 ^ prev.length * (3 ^ (c.a ⟨n, hn_lt⟩) - 2 ^ (c.a ⟨n, hn_lt⟩)) := by
            rw [hih]
        _ = 3 ^ (wordCountW31 prev + c.a ⟨n, hn_lt⟩) * c.x ⟨0, by have := c.hm; omega⟩ +
              (3 ^ (c.a ⟨n, hn_lt⟩) * wordStepW31 prev +
                2 ^ prev.length * (3 ^ (c.a ⟨n, hn_lt⟩) - 2 ^ (c.a ⟨n, hn_lt⟩))) := by
            rw [pow_add]; ring
  have hfull := hwalk m (le_refl m)
  dsimp only at hfull
  have hmodm : (⟨m % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ : Fin m) =
      ⟨0, by have := c.hm; omega⟩ := by apply Fin.ext; exact Nat.mod_self m
  rw [hmodm] at hfull
  change c.x ⟨0, by have := c.hm; omega⟩ * 2 ^ (circuitWordW31 c).length =
      3 ^ (wordCountW31 (circuitWordW31 c)) * c.x ⟨0, by have := c.hm; omega⟩ +
        wordStepW31 (circuitWordW31 c) at hfull
  obtain ⟨hl, hc⟩ := circuitWord_length_count_w31 c
  rw [hl, hc] at hfull
  have h32 := circuit_three_pow_lt_two_pow_w31 c
  rw [mul_comm (3 ^ circuitSumAW31 c)] at hfull
  rw [Nat.mul_sub_left_distrib]
  omega

/-- Exact `M_0 ≡ 2^K - 1 (mod 2^{g_d} - 1)` for every `m`-circuit. -/
private lemma circuitWord_mersenne_mod_gd_w31 {m : ℕ} (c : MCircuitW31 m) :
    wordValW31 (circuitWordW31 c) % (2 ^ (circuitGcdDW31 c) - 1) =
      (2 ^ (circuitSumAW31 c) - 1) % (2 ^ (circuitGcdDW31 c) - 1) := by
  set gd := circuitGcdDW31 c
  have hgen : ∀ (k : ℕ) (a d : Fin k → ℕ), (∀ j, gd ∣ d j) →
      wordValW31 ((List.ofFn (fun j : Fin k => blockWordW31 (a j) (d j))).flatten) % (2 ^ gd - 1) =
        (2 ^ (∑ j : Fin k, a j) - 1) % (2 ^ gd - 1) := by
    intro k
    induction k with
    | zero => intro a d _; simp [wordValW31]
    | succ n ih =>
      intro a d hd
      rw [List.ofFn_succ, List.flatten_cons, wordVal_append_w31, Fin.sum_univ_succ]
      obtain ⟨hbl, _, hbv, _⟩ := blockWord_props_w31 (a 0) (d 0)
      rw [hbl, hbv]
      set W := wordValW31 ((List.ofFn (fun j : Fin n => blockWordW31 (a j.succ) (d j.succ))).flatten)
      set K' := ∑ j : Fin n, a j.succ
      have hih := ih (fun j => a j.succ) (fun j => d j.succ) (fun j => hd j.succ)
      change W % (2 ^ gd - 1) = (2 ^ K' - 1) % (2 ^ gd - 1) at hih
      have hmod2d : (2 ^ (d 0)) % (2 ^ gd - 1) = 1 % (2 ^ gd - 1) := by
        obtain ⟨q, hq⟩ := two_pow_sub_one_dvd_of_dvd_w31 (hd 0)
        have h1 : 1 ≤ 2 ^ (d 0) := Nat.one_le_pow _ _ (by decide)
        have heq : 2 ^ (d 0) = (2 ^ gd - 1) * q + 1 := by omega
        rw [heq, Nat.mul_add_mod]
      have h2a_mod : (2 ^ (a 0 + d 0)) % (2 ^ gd - 1) = (2 ^ (a 0)) % (2 ^ gd - 1) := by
        rw [pow_add, Nat.mul_mod, hmod2d, ← Nat.mul_mod, mul_one]
      have h2K' : 1 ≤ 2 ^ K' := Nat.one_le_pow _ _ (by decide)
      have h2a0 : 1 ≤ 2 ^ (a 0) := Nat.one_le_pow _ _ (by decide)
      have hsum_eq : (2 ^ (a 0) - 1) + 2 ^ (a 0) * (2 ^ K' - 1) = 2 ^ (a 0 + K') - 1 := by
        rw [pow_add, Nat.mul_sub_left_distrib, mul_one]
        have : 2 ^ (a 0) ≤ 2 ^ (a 0) * 2 ^ K' := Nat.le_mul_of_pos_right _ (by omega)
        omega
      calc ((2 ^ (a 0) - 1) + 2 ^ (a 0 + d 0) * W) % (2 ^ gd - 1)
          = ((2 ^ (a 0) - 1) % (2 ^ gd - 1) +
              ((2 ^ (a 0 + d 0) % (2 ^ gd - 1)) * (W % (2 ^ gd - 1))) % (2 ^ gd - 1)) % (2 ^ gd - 1) := by
            rw [Nat.add_mod, Nat.mul_mod]
        _ = ((2 ^ (a 0) - 1) % (2 ^ gd - 1) +
              ((2 ^ (a 0) % (2 ^ gd - 1)) * ((2 ^ K' - 1) % (2 ^ gd - 1))) % (2 ^ gd - 1)) % (2 ^ gd - 1) := by
            rw [h2a_mod, hih]
        _ = ((2 ^ (a 0) - 1) + 2 ^ (a 0) * (2 ^ K' - 1)) % (2 ^ gd - 1) := by
            rw [← Nat.mul_mod, ← Nat.add_mod]
        _ = (2 ^ (a 0 + K') - 1) % (2 ^ gd - 1) := by rw [hsum_eq]
  exact hgen m c.a c.d (fun j => Finset.gcd_dvd (Finset.mem_univ j))

/-- Exact denominator formula for `(a : ℚ) / (b : ℚ)` (`b > 0`). -/
private lemma rat_den_div_nat_eq_w31 (a : ℤ) {b : ℕ} (hb : 0 < b) :
    ((a : ℚ) / (b : ℚ)).den = b / Nat.gcd a.natAbs b := by
  set q : ℚ := (a : ℚ) / (b : ℚ)
  set g := Nat.gcd a.natAbs b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hb
  have ha_dvd : g ∣ a.natAbs := Nat.gcd_dvd_left _ _
  have hb_dvd : g ∣ b := Nat.gcd_dvd_right _ _
  have hq_mul : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
    have h1 := Rat.mul_den_eq_num q
    have hne : (b : ℚ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
    have h2 : q * (b : ℚ) = (a : ℚ) := div_mul_cancel₀ _ hne
    calc (q.num : ℚ) * (b : ℚ) = (q * (q.den : ℚ)) * (b : ℚ) := by rw [h1]
      _ = (q * (b : ℚ)) * (q.den : ℚ) := by ring
      _ = (a : ℚ) * (q.den : ℚ) := by rw [h2]
  have hint : q.num * (b : ℤ) = a * (q.den : ℤ) := by exact_mod_cast hq_mul
  have habs : q.num.natAbs * b = a.natAbs * q.den := by
    have := congrArg Int.natAbs hint
    simpa [Int.natAbs_mul, Int.natAbs_natCast] using this
  have hdiv : q.num.natAbs * (b / g) = (a.natAbs / g) * q.den := by
    apply Nat.mul_left_cancel hg_pos
    calc g * (q.num.natAbs * (b / g)) = q.num.natAbs * (g * (b / g)) := by ring
      _ = q.num.natAbs * b := by rw [Nat.mul_div_cancel' hb_dvd]
      _ = a.natAbs * q.den := habs
      _ = (g * (a.natAbs / g)) * q.den := by rw [Nat.mul_div_cancel' ha_dvd]
      _ = g * ((a.natAbs / g) * q.den) := by ring
  have hcop1 : Nat.Coprime (a.natAbs / g) (b / g) := Nat.coprime_div_gcd_div_gcd hg_pos
  have hdvd1 : q.den ∣ b / g :=
    q.reduced.symm.dvd_of_dvd_mul_left ⟨a.natAbs / g, by rw [hdiv, mul_comm]⟩
  have hdvd2 : b / g ∣ q.den :=
    hcop1.symm.dvd_of_dvd_mul_left ⟨q.num.natAbs, by rw [← hdiv, mul_comm]⟩
  exact Nat.dvd_antisymm hdvd1 hdvd2

-- Standalone 2-adic LCP bound v_2(|x_i - x_j|) ≤ S - 3 (for Headline Theorem 1 `[LK2B]`)
private lemma compT_step_v2_w31 {u v : ℕ} (hne : u ≠ v) :
    (u % 2 ≠ v % 2 → (Int.natAbs ((u : ℤ) - v)).factorization 2 = 0) ∧
    (u % 2 = v % 2 → compTW31 u ≠ compTW31 v ∧
      (Int.natAbs ((u : ℤ) - v)).factorization 2 =
        1 + (Int.natAbs ((compTW31 u : ℤ) - compTW31 v)).factorization 2) := by
  constructor
  · intro hpar
    have hodd : Int.natAbs ((u : ℤ) - v) % 2 = 1 := by omega
    exact Nat.factorization_eq_zero_of_not_dvd (by omega)
  · intro hpar
    have habs_ne : Int.natAbs ((u : ℤ) - v) ≠ 0 := by omega
    by_cases hev : u % 2 = 0
    · have hv : v % 2 = 0 := by omega
      have hcu : compTW31 u = u / 2 := by simp [compTW31, hev]
      have hcv : compTW31 v = v / 2 := by simp [compTW31, hv]
      have hne' : compTW31 u ≠ compTW31 v := by rw [hcu, hcv]; omega
      have hrel : Int.natAbs ((u : ℤ) - v) = 2 * Int.natAbs ((compTW31 u : ℤ) - compTW31 v) := by
        rw [hcu, hcv]; omega
      have hc_ne : Int.natAbs ((compTW31 u : ℤ) - compTW31 v) ≠ 0 := by omega
      refine ⟨hne', ?_⟩
      rw [hrel, Nat.factorization_mul (by decide) hc_ne, Finsupp.add_apply,
        Nat.Prime.factorization_self Nat.prime_two]
    · have hcu : compTW31 u = (3 * u + 1) / 2 := by simp [compTW31, hev]
      have hcv : compTW31 v = (3 * v + 1) / 2 := by simp [compTW31, show v % 2 ≠ 0 by omega]
      have hne' : compTW31 u ≠ compTW31 v := by rw [hcu, hcv]; omega
      have hrel : 2 * Int.natAbs ((compTW31 u : ℤ) - compTW31 v) = 3 * Int.natAbs ((u : ℤ) - v) := by
        rw [hcu, hcv]; omega
      have hc_ne : Int.natAbs ((compTW31 u : ℤ) - compTW31 v) ≠ 0 := by omega
      have hfac := congrArg (fun n => n.factorization 2) hrel
      rw [Nat.factorization_mul (by decide) hc_ne, Nat.factorization_mul (by decide) habs_ne,
        Finsupp.add_apply, Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_two,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(2 ∣ 3)), zero_add] at hfac
      exact ⟨hne', hfac.symm⟩

private lemma compT_block_walk_w31 {a d x x' q : ℕ} (hx : x + 1 = 2 ^ a * q)
    (hq : q % 2 = 1) (hstep : q * 3 ^ a - 1 = 2 ^ d * x') :
    compTW31^[a + d] x = x' ∧
    (∀ t : ℕ, (ht : t < a + d) →
      (compTW31^[t] x % 2 == 1) = (blockWordW31 a d)[t]'(by rw [(blockWord_props_w31 a d).1]; omega)) := by
  have hodd_phase : ∀ r : ℕ, r ≤ a → compTW31^[r] x = 2 ^ (a - r) * 3 ^ r * q - 1 := by
    intro r hr
    induction r with
    | zero => simp; omega
    | succ r' ih =>
      have hih := ih (by omega)
      rw [Function.iterate_succ_apply', hih]
      have hpow_split : 2 ^ (a - r') = 2 * 2 ^ (a - (r' + 1)) := by
        conv_lhs => rw [show a - r' = (a - (r' + 1)) + 1 by omega, pow_succ]
        ring
      have hpos : 1 ≤ 2 ^ (a - r') * 3 ^ r' * q := by
        have hq1 : 1 ≤ q := by omega
        have h21 : 1 ≤ 2 ^ (a - r') := Nat.one_le_pow _ _ (by decide)
        have h31 : 1 ≤ 3 ^ r' := Nat.one_le_pow _ _ (by decide)
        exact Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
      have hodd_cur : (2 ^ (a - r') * 3 ^ r' * q - 1) % 2 = 1 := by
        rw [hpow_split, mul_assoc, mul_assoc] at hpos ⊢; omega
      dsimp only [compTW31]
      simp only [show (2 ^ (a - r') * 3 ^ r' * q - 1) % 2 ≠ 0 by omega, ↓reduceIte]
      have hnum : 3 * (2 ^ (a - r') * 3 ^ r' * q - 1) + 1 =
          2 * (2 ^ (a - (r' + 1)) * 3 ^ (r' + 1) * q - 1) := by
        have h1 : 1 ≤ 2 ^ (a - (r' + 1)) * 3 ^ (r' + 1) * q := by
          have hq1 : 1 ≤ q := by omega
          have h21 : 1 ≤ 2 ^ (a - (r' + 1)) := Nat.one_le_pow _ _ (by decide)
          have h31 : 1 ≤ 3 ^ (r' + 1) := Nat.one_le_pow _ _ (by decide)
          exact Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
        have h2 : 3 * (2 ^ (a - r') * 3 ^ r' * q) = 2 * (2 ^ (a - (r' + 1)) * 3 ^ (r' + 1) * q) := by
          rw [hpow_split, pow_succ]; ring
        omega
      rw [hnum]; omega
  have hev_phase : ∀ r : ℕ, r ≤ d → compTW31^[a + r] x = 2 ^ (d - r) * x' := by
    intro r hr
    induction r with
    | zero =>
      simp only [add_zero, Nat.sub_zero]
      rw [hodd_phase a (le_refl a), Nat.sub_self, pow_zero, one_mul, mul_comm, hstep]
    | succ r' ih =>
      have hih := ih (by omega)
      rw [show a + (r' + 1) = (a + r') + 1 by omega, Function.iterate_succ_apply', hih]
      have hpow_split : 2 ^ (d - r') = 2 * 2 ^ (d - (r' + 1)) := by
        conv_lhs => rw [show d - r' = (d - (r' + 1)) + 1 by omega, pow_succ]
        ring
      dsimp only [compTW31]
      rw [hpow_split, mul_assoc]
      simp only [show (2 * (2 ^ (d - (r' + 1)) * x')) % 2 = 0 by omega, ↓reduceIte]
      omega
  refine ⟨by simpa using hev_phase d (le_refl d), ?_⟩
  intro t ht
  rw [blockWord_getElem_w31]
  by_cases hta : t < a
  · rw [hodd_phase t (le_of_lt hta)]
    have hpow_split : 2 ^ (a - t) = 2 * 2 ^ (a - t - 1) := by
      conv_lhs => rw [show a - t = (a - t - 1) + 1 by omega, pow_succ]
      ring
    have hpos : 1 ≤ 2 ^ (a - t) * 3 ^ t * q := by
      have hq1 : 1 ≤ q := by omega
      have h21 : 1 ≤ 2 ^ (a - t) := Nat.one_le_pow _ _ (by decide)
      have h31 : 1 ≤ 3 ^ t := Nat.one_le_pow _ _ (by decide)
      exact Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
    have hodd : (2 ^ (a - t) * 3 ^ t * q - 1) % 2 = 1 := by
      rw [hpow_split, mul_assoc, mul_assoc] at hpos ⊢; omega
    simp [hodd, hta]
  · have ht_eq : t = a + (t - a) := by omega
    conv_lhs => rw [ht_eq]
    rw [hev_phase (t - a) (by omega)]
    have hpow_split : 2 ^ (d - (t - a)) = 2 * 2 ^ (d - (t - a) - 1) := by
      conv_lhs => rw [show d - (t - a) = (d - (t - a) - 1) + 1 by omega, pow_succ]
      ring
    have hev : (2 ^ (d - (t - a)) * x') % 2 = 0 := by rw [hpow_split, mul_assoc]; omega
    simp [hev, hta]

private lemma circuitWord_matches_compT_w31 {m : ℕ} (c : MCircuitW31 m) :
    ∀ t : ℕ, (ht : t < (circuitWordW31 c).length) →
      (compTW31^[t] (c.x ⟨0, by have := c.hm; omega⟩) % 2 == 1) = (circuitWordW31 c)[t]'ht := by
  have hwalk : ∀ k : ℕ, (hk : k ≤ m) →
      let ws := (List.ofFn (fun i : Fin k =>
        blockWordW31 (c.a ⟨i.val, by omega⟩) (c.d ⟨i.val, by omega⟩))).flatten
      compTW31^[ws.length] (c.x ⟨0, by have := c.hm; omega⟩) =
        c.x ⟨k % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ ∧
      (∀ t : ℕ, (ht : t < ws.length) →
        (compTW31^[t] (c.x ⟨0, by have := c.hm; omega⟩) % 2 == 1) = ws[t]'ht) := by
    intro k hk
    induction k with
    | zero =>
      dsimp only
      simp only [List.ofFn_zero, List.flatten_nil, List.length_nil, Function.iterate_zero_apply, Nat.zero_mod]
      exact ⟨trivial, fun t ht => by omega⟩
    | succ k' ih =>
      obtain ⟨hcur, hprev⟩ := ih (by omega)
      set prev := (List.ofFn (fun i : Fin k' =>
        blockWordW31 (c.a ⟨i.val, by omega⟩) (c.d ⟨i.val, by omega⟩))).flatten
      set jk : Fin m := ⟨k', by omega⟩
      set blk := blockWordW31 (c.a jk) (c.d jk)
      have hcat : (List.ofFn (fun i : Fin (k' + 1) =>
          blockWordW31 (c.a ⟨i.val, by omega⟩) (c.d ⟨i.val, by omega⟩))).flatten = prev ++ blk := by
        rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_singleton]
        simp only [Fin.val_castSucc, Fin.val_last]; rfl
      have hjk_mod : (⟨k' % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ : Fin m) = jk := by
        apply Fin.ext; exact Nat.mod_eq_of_lt (by omega)
      rw [hjk_mod] at hcur
      obtain ⟨hblk_end, hblk_bits⟩ := compT_block_walk_w31
        (valley_eq_w31 c jk) (c.hx_quot_odd jk) (valley_q_step_w31 c jk)
      dsimp only
      rw [hcat]
      constructor
      · rw [List.length_append, add_comm, Function.iterate_add_apply, hcur, (blockWord_props_w31 _ _).1]
        exact hblk_end
      · intro t ht
        by_cases hlt : t < prev.length
        · rw [List.getElem_append_left hlt]; exact hprev t hlt
        · rw [List.getElem_append_right (by omega)]
          have ht_eq : t = (t - prev.length) + prev.length := by omega
          conv_lhs => rw [ht_eq]
          rw [Function.iterate_add_apply, hcur]
          have ht_blk : t - prev.length < c.a jk + c.d jk := by
            rw [List.length_append, (blockWord_props_w31 _ _).1] at ht; omega
          exact hblk_bits (t - prev.length) ht_blk
  exact (hwalk m (le_refl m)).2

private lemma list_first_diff_w31 :
    ∀ (u v : List Bool), (hlen : u.length = v.length) → u ≠ v →
      ∃ t : ℕ, ∃ ht : t < u.length,
        (∀ r : ℕ, (hr : r < t) → u[r]'(by omega) = v[r]'(by omega)) ∧
        u[t]'ht ≠ v[t]'(by omega) := by
  intro u
  induction u with
  | nil => intro v hlen hne; cases v with | nil => exact absurd rfl hne | cons _ _ => simp at hlen
  | cons a u' ih =>
    intro v hlen hne
    cases v with
    | nil => simp at hlen
    | cons b v' =>
      by_cases hab : a = b
      · subst hab
        have hne' : u' ≠ v' := fun h => hne (by rw [h])
        obtain ⟨t, ht, hpre, hdiff⟩ := ih v' (by simpa using hlen) hne'
        refine ⟨t + 1, by simp; omega, ?_, hdiff⟩
        intro r hr
        cases r with
        | zero => rfl
        | succ r' => exact hpre r' (by omega)
      · exact ⟨0, by simp, fun r hr => by omega, by simpa using hab⟩

/-- Standalone sharp `v_2(|x_i - x_j|) ≤ S - 3` & `5 ≤ S` for any distinct valleys `c.x i ≠ c.x j`. -/
private lemma two_adic_lcp_bound_w31 {m : ℕ} (c : MCircuitW31 m) (i j : Fin m)
    (hne : c.x i ≠ c.x j) :
    5 ≤ circuitSumSW31 c ∧
    (Int.natAbs ((c.x i : ℤ) - c.x j)).factorization 2 ≤ circuitSumSW31 c - 3 := by
  set ci := rotCircW31 c i.val
  set cj := rotCircW31 c j.val
  set wi := circuitWordW31 ci
  set wj := circuitWordW31 cj
  set S := circuitSumSW31 c
  set K := circuitSumAW31 c
  have hsumA_i : circuitSumAW31 ci = K :=
    Fintype.sum_bijective (rotIdxW31 c.hm i.val) (rotIdx_bijective_w31 c.hm i.val) _ _ (fun _ => rfl)
  have hsumD_i : circuitSumDW31 ci = circuitSumDW31 c :=
    Fintype.sum_bijective (rotIdxW31 c.hm i.val) (rotIdx_bijective_w31 c.hm i.val) _ _ (fun _ => rfl)
  have hsumA_j : circuitSumAW31 cj = K :=
    Fintype.sum_bijective (rotIdxW31 c.hm j.val) (rotIdx_bijective_w31 c.hm j.val) _ _ (fun _ => rfl)
  have hsumD_j : circuitSumDW31 cj = circuitSumDW31 c :=
    Fintype.sum_bijective (rotIdxW31 c.hm j.val) (rotIdx_bijective_w31 c.hm j.val) _ _ (fun _ => rfl)
  obtain ⟨hli, hci⟩ := circuitWord_length_count_w31 ci
  obtain ⟨hlj, hcj⟩ := circuitWord_length_count_w31 cj
  have hliS : wi.length = S := by rw [hli]; dsimp only [circuitSumSW31, S]; rw [hsumA_i, hsumD_i]
  have hljS : wj.length = S := by rw [hlj]; dsimp only [circuitSumSW31, S]; rw [hsumA_j, hsumD_j]
  have hciK : wordCountW31 wi = K := by rw [hci, hsumA_i]
  have hcjK : wordCountW31 wj = K := by rw [hcj, hsumA_j]
  have hxi0 : ci.x ⟨0, by have := c.hm; omega⟩ = c.x i := by
    dsimp only [ci, rotCircW31]; congr 1; apply Fin.ext
    dsimp only [rotIdxW31]; rw [zero_add, Nat.mod_eq_of_lt i.isLt]
  have hxj0 : cj.x ⟨0, by have := c.hm; omega⟩ = c.x j := by
    dsimp only [cj, rotCircW31]; congr 1; apply Fin.ext
    dsimp only [rotIdxW31]; rw [zero_add, Nat.mod_eq_of_lt j.isLt]
  have hw_ne : wi ≠ wj := by
    intro heq
    have hWi := circuitWord_step_identity_w31 ci
    have hWj := circuitWord_step_identity_w31 cj
    rw [hxi0] at hWi; rw [hxj0] at hWj
    have hSi : circuitSumSW31 ci = S := by dsimp only [circuitSumSW31, S]; rw [hsumA_i, hsumD_i]
    have hSj : circuitSumSW31 cj = S := by dsimp only [circuitSumSW31, S]; rw [hsumA_j, hsumD_j]
    rw [hSi, hsumA_i] at hWi; rw [hSj, hsumA_j] at hWj
    have hD_pos : 0 < 2 ^ S - 3 ^ K := by
      have := circuit_three_pow_lt_two_pow_w31 c; change 3 ^ K < 2 ^ S at this; omega
    have : c.x i * (2 ^ S - 3 ^ K) = c.x j * (2 ^ S - 3 ^ K) := by
      rw [hWi, hWj]; exact congrArg wordStepW31 heq
    exact hne (Nat.mul_right_cancel hD_pos this)
  obtain ⟨t, ht, hpre, hdiff⟩ := list_first_diff_w31 wi wj (hliS.trans hljS.symm) hw_ne
  have hbi : ∀ r : ℕ, (hr : r < wi.length) → (compTW31^[r] (c.x i) % 2 == 1) = wi[r]'hr := by
    intro r hr; rw [← hxi0]; exact circuitWord_matches_compT_w31 ci r hr
  have hbj : ∀ r : ℕ, (hr : r < wj.length) → (compTW31^[r] (c.x j) % 2 == 1) = wj[r]'hr := by
    intro r hr; rw [← hxj0]; exact circuitWord_matches_compT_w31 cj r hr
  have hv2_x_eq_t : (Int.natAbs ((c.x i : ℤ) - c.x j)).factorization 2 = t := by
    have haux : ∀ k : ℕ, k ≤ t →
        compTW31^[k] (c.x i) ≠ compTW31^[k] (c.x j) ∧
        (Int.natAbs ((c.x i : ℤ) - c.x j)).factorization 2 =
          k + (Int.natAbs ((compTW31^[k] (c.x i) : ℤ) - compTW31^[k] (c.x j))).factorization 2 := by
      intro k hk
      induction k with
      | zero => simp [hne]
      | succ k' ih =>
        obtain ⟨hne_k, hv2_k⟩ := ih (by omega)
        have h1 := hbi k' (by omega)
        have h2 := hbj k' (by omega)
        have hsame_b := hpre k' (by omega)
        have hpar : compTW31^[k'] (c.x i) % 2 = compTW31^[k'] (c.x j) % 2 := by
          have hb_eq : (compTW31^[k'] (c.x i) % 2 == 1) = (compTW31^[k'] (c.x j) % 2 == 1) := by
            rw [h1, h2]; exact hsame_b
          by_cases h1m : compTW31^[k'] (c.x i) % 2 = 1 <;>
            by_cases h2m : compTW31^[k'] (c.x j) % 2 = 1 <;>
            simp [h1m, h2m] at hb_eq <;> omega
        obtain ⟨hne_next, hstep_v2⟩ := (compT_step_v2_w31 hne_k).2 hpar
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact ⟨hne_next, by omega⟩
    obtain ⟨hne_t, hv2_t⟩ := haux t (le_refl t)
    have h1 := hbi t ht
    have h2 := hbj t (by omega)
    have hpar_ne : compTW31^[t] (c.x i) % 2 ≠ compTW31^[t] (c.x j) % 2 := by
      intro hpar; apply hdiff; rw [← h1, ← h2, hpar]
    have h0 := (compT_step_v2_w31 hne_t).1 hpar_ne
    omega
  have hlast_false : ∀ (c0 : MCircuitW31 m),
      (circuitWordW31 c0)[(circuitWordW31 c0).length - 1]'(by
        have h0 := (circuitWord_length_count_w31 c0).1
        have := circuit_sumA_pos_w31 c0; have := circuit_sumD_pos_w31 c0
        dsimp only [circuitSumSW31] at h0; omega) = false := by
    intro c0
    have hm1 : 1 ≤ m := c0.hm
    have hof : List.ofFn (fun r : Fin m => blockWordW31 (c0.a r) (c0.d r)) =
        List.ofFn (fun r : Fin (m - 1) => blockWordW31 (c0.a ⟨r.val, by omega⟩) (c0.d ⟨r.val, by omega⟩)) ++
          [blockWordW31 (c0.a ⟨m - 1, by omega⟩) (c0.d ⟨m - 1, by omega⟩)] := by
      apply List.ext_getElem
      · simp; omega
      · intro k h1 h2
        simp only [List.getElem_ofFn, List.getElem_append]
        split_ifs with hlt1
        · simp only [List.length_ofFn] at hlt1; simp
        · simp only [List.length_ofFn] at hlt1 h1
          have hk_eq : k = m - 1 := by omega
          simp only [List.getElem_singleton]
          congr 1 <;> congr 1 <;> apply Fin.ext <;> exact hk_eq
    have hlast : (circuitWordW31 c0).getLast? = some false := by
      dsimp only [circuitWordW31]; rw [hof, List.flatten_append, List.flatten_singleton]
      have hd_pos : 1 ≤ c0.d ⟨m - 1, by omega⟩ := c0.hd_pos _
      obtain ⟨k, hk⟩ : ∃ k, c0.d ⟨m - 1, by omega⟩ = k + 1 := ⟨c0.d ⟨m - 1, by omega⟩ - 1, by omega⟩
      dsimp only [blockWordW31]
      rw [hk, List.replicate_succ', ← List.append_assoc, ← List.append_assoc,
        List.getLast?_append_of_ne_nil _ (by simp)]
      simp
    have hne_nil : circuitWordW31 c0 ≠ [] := by
      intro hemp
      have h0 := (circuitWord_length_count_w31 c0).1
      rw [hemp] at h0; simp at h0
      have := circuit_sumA_pos_w31 c0; dsimp only [circuitSumSW31] at h0; omega
    have hgl := List.getLast?_eq_some_getLast hne_nil
    rw [hlast] at hgl
    have hval := Option.some.inj hgl
    rw [List.getLast_eq_getElem] at hval
    exact hval.symm
  have hS_ge5 : 5 ≤ S := by
    have hm2 : 2 ≤ m := by
      by_contra hlt2
      have hm1 : m = 1 := by have := c.hm; omega
      have hij : i = j := Fin.ext (by omega)
      exact hne (by rw [hij])
    have hK_ge2 : 2 ≤ K := by
      have hsub : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := c.a) hsub (fun _ _ _ => Nat.zero_le _)
      have hne01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := fun h => by
        have hv := congrArg Fin.val h; dsimp only at hv; omega
      rw [Finset.sum_pair hne01] at hle
      have := c.ha_pos ⟨0, by omega⟩; have := c.ha_pos ⟨1, by omega⟩
      dsimp only [K, circuitSumAW31]; omega
    have hB_ge2 : 2 ≤ circuitSumDW31 c := by
      have hsub : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := c.d) hsub (fun _ _ _ => Nat.zero_le _)
      have hne01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := fun h => by
        have hv := congrArg Fin.val h; dsimp only at hv; omega
      rw [Finset.sum_pair hne01] at hle
      have := c.hd_pos ⟨0, by omega⟩; have := c.hd_pos ⟨1, by omega⟩
      dsimp only [circuitSumDW31]; omega
    have hBK : circuitSumDW31 c < K := by
      have h5 := circuit_three_pow_mul_two_pow_B_le_five_pow_w31 c
      by_contra hge
      have hle : 2 ^ K ≤ 2 ^ (circuitSumDW31 c) := Nat.pow_le_pow_right (by decide) (by omega)
      have h6 : 6 ^ K ≤ 3 ^ K * 2 ^ (circuitSumDW31 c) := by
        rw [show (6 : ℕ) = 3 * 2 by decide, mul_pow]
        exact Nat.mul_le_mul_left _ hle
      have h56 : 5 ^ K < 6 ^ K := Nat.pow_lt_pow_left (by decide) (by omega)
      change 3 ^ K * 2 ^ (circuitSumDW31 c) ≤ 5 ^ K at h5
      omega
    have hS_def : S = K + circuitSumDW31 c := rfl
    omega
  have ht_le : t ≤ S - 3 := by
    by_contra hgt
    have ht_cases : t = S - 1 ∨ t = S - 2 := by omega
    rcases ht_cases with ht1 | ht2
    · have h1 := hlast_false ci
      have h2 := hlast_false cj
      have hEq1 : wi[t]'ht = false := by
        change wi[wi.length - 1]'_ = false at h1
        have hidx : t = wi.length - 1 := by omega
        subst hidx; exact h1
      have hEq2 : wj[t]'(by omega) = false := by
        change wj[wj.length - 1]'_ = false at h2
        have hidx : t = wj.length - 1 := by omega
        subst hidx; exact h2
      exact hdiff (hEq1.trans hEq2.symm)
    · have hcount_sum : ∀ l : List Bool, wordCountW31 l =
          ∑ r ∈ Finset.range l.length, if h : r < l.length then (if l[r]'h then 1 else 0) else 0 := by
        intro l
        induction l with
        | nil => simp [wordCountW31]
        | cons b bs ih =>
          simp only [wordCountW31, List.length_cons, Finset.sum_range_succ']
          simp only [Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero]
          rw [ih, add_comm]
          congr 1
          apply Finset.sum_congr rfl
          intro r hr
          have hr_lt : r < bs.length := Finset.mem_range.mp hr
          simp only [hr_lt, show r + 1 < bs.length + 1 by omega, ↓reduceDIte]; rfl
      have hci_s := hcount_sum wi
      have hcj_s := hcount_sum wj
      rw [hciK] at hci_s; rw [hcjK] at hcj_s
      have hsplit_sum : ∀ l : List Bool, (hlS : l.length = S) →
          (∑ r ∈ Finset.range l.length, if h : r < l.length then (if l[r]'h then 1 else 0) else 0) =
          (∑ r ∈ Finset.range (S - 2), if h : r < l.length then (if l[r]'h then 1 else 0) else 0) +
          (if l[S - 2]'(by omega) then 1 else 0) + (if l[S - 1]'(by omega) then 1 else 0) := by
        intro l hlS
        conv_lhs => arg 1; rw [show l.length = (S - 2) + 1 + 1 by omega]
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        simp only [show S - 2 < l.length by omega, show S - 1 < l.length by omega,
          show S - 2 + 1 = S - 1 by omega, ↓reduceDIte]
      rw [hsplit_sum wi hliS] at hci_s
      rw [hsplit_sum wj hljS] at hcj_s
      have hpre_sum : (∑ r ∈ Finset.range (S - 2), if h : r < wi.length then (if wi[r]'h then 1 else 0) else 0) =
          (∑ r ∈ Finset.range (S - 2), if h : r < wj.length then (if wj[r]'h then 1 else 0) else 0) := by
        apply Finset.sum_congr rfl
        intro r hr
        have hr_lt : r < S - 2 := Finset.mem_range.mp hr
        simp only [show r < wi.length by omega, show r < wj.length by omega, ↓reduceDIte,
          hpre r (by omega)]
      have hlast_i : wi[S - 1]'(by omega) = false := by
        have h1 := hlast_false ci; change wi[wi.length - 1]'_ = false at h1
        have hidx : S - 1 = wi.length - 1 := by omega
        convert h1 using 2
      have hlast_j : wj[S - 1]'(by omega) = false := by
        have h2 := hlast_false cj; change wj[wj.length - 1]'_ = false at h2
        have hidx : S - 1 = wj.length - 1 := by omega
        convert h2 using 2
      have hne_Sm2 : wi[S - 2]'(by omega) ≠ wj[S - 2]'(by omega) := by subst ht2; exact hdiff
      rw [hpre_sum, hlast_i] at hci_s
      rw [hlast_j] at hcj_s
      cases h1 : wi[S - 2]'(by omega) <;> cases h2 : wj[S - 2]'(by omega)
      · exact hne_Sm2 (h1.trans h2.symm)
      · rw [h1] at hci_s; rw [h2] at hcj_s; simp at hci_s hcj_s; omega
      · rw [h1] at hci_s; rw [h2] at hcj_s; simp at hci_s hcj_s; omega
      · exact hne_Sm2 (h1.trans h2.symm)
  exact ⟨hS_ge5, by omega⟩

-- ============================================================================
-- §2. Sharp `4 B < 3 K` Ratio Law (`[LK2A]`), Distinct-`a` Constant-Drop Collision
--     & `a_min`-Shifted `2`-Adic Pigeonhole (`[LK2B]`), & Prime-Order Lock (`[LK2C]`)
-- ============================================================================

/-- Pure-`ℕ` sum lower bound for `n` distinct positive integers: `s.card * (s.card + 1) ≤ 2 * ∑ x ∈ s, x`. -/
private lemma distinct_pos_sum_lower_w31 (s : Finset ℕ) (hpos : ∀ x ∈ s, 1 ≤ x) :
    s.card * (s.card + 1) ≤ 2 * ∑ x ∈ s, x := by
  induction hn : s.card generalizing s with
  | zero => simp
  | succ k ih =>
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    set M := s.max' hne
    have hM_mem : M ∈ s := Finset.max'_mem s hne
    have hsub : s ⊆ Finset.Icc 1 M := fun x hx =>
      Finset.mem_Icc.mpr ⟨hpos x hx, Finset.le_max' s x hx⟩
    have hM_ge : k + 1 ≤ M := by
      have hcard := Finset.card_le_card hsub
      rw [Nat.card_Icc, hn] at hcard; omega
    have hcard_er : (s.erase M).card = k := by
      rw [Finset.card_erase_of_mem hM_mem, hn]; omega
    have hih := ih (s.erase M) (fun x hx => hpos x (Finset.mem_of_mem_erase hx)) hcard_er
    have hsum : ∑ x ∈ s, x = M + ∑ x ∈ s.erase M, x := (Finset.add_sum_erase s id hM_mem).symm
    rw [hsum]
    nlinarith

/-- Pure-`ℕ` `2^{m + 3} < 3^{m + 1}` for all `m ≥ 3`. -/
private lemma two_pow_add3_lt_three_pow_add1_w31 {m : ℕ} (hm : 3 ≤ m) :
    2 ^ (m + 3) < 3 ^ (m + 1) := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 3
    · have hk2 : k = 2 := by omega
      subst hk2; decide
    · have hih := ih (by omega)
      calc 2 ^ (k + 1 + 3) = 2 * 2 ^ (k + 3) := by rw [show k + 1 + 3 = (k + 3) + 1 by omega, pow_succ]; ring
        _ < 2 * 3 ^ (k + 1) := Nat.mul_lt_mul_of_pos_left hih (by decide)
        _ ≤ 3 * 3 ^ (k + 1) := Nat.mul_le_mul_right _ (by decide)
        _ = 3 ^ (k + 1 + 1) := by rw [pow_succ]; ring

/-- **HEADLINE THEOREM 1 — SHARP `4 B < 3 K` EXCESS-RATIO LAW (`[LK2A]`), CONSTANT-DROP
DISTINCT-`a` COLLISION & `a_min`-SHIFTED `2`-ADIC PIGEONHOLE (`[LK2B]`), & UNIVERSAL
`gcd(D, 2^S - 1) = gcd(3^K - 1, 2^S - 1)` PRIME-ORDER LOCK (`[LK2C]`, `∀ m ≥ 1`, ZERO CENSUS!)**! -/
theorem universal_sharp_four_B_lt_three_K_distinct_a_pigeonhole_and_prime_order_lock
    {m : ℕ} (c : MCircuitW31 m) :
    let K := circuitSumAW31 c
    let B := circuitSumDW31 c
    let S := circuitSumSW31 c
    let D := 2 ^ S - 3 ^ K
    let gd := circuitGcdDW31 c
    let a_min := circuitMinAW31 c
    let u := (2 ^ S - 1) / (phiCircW31 c).den
    -- (1) [LK2A] Sharp 4 * B < 3 * K Excess-Ratio Law & instant corollaries
    4 * B < 3 * K ∧
    ¬(∀ j : Fin m, 3 * c.a j ≤ 4 * c.d j) ∧
    (8 ≤ B → 11 ≤ K ∧ 19 ≤ S) ∧
    (63 ≤ B → 85 ≤ K ∧ 148 ≤ S) ∧
    -- (2) [LK2B] Distinct-a Diophantine Law & Constant-Drop (d_j = 1, m ≥ 3) Forced Collision
    (Function.Injective c.a → 3 ^ (m * (m + 1)) < 2 ^ (2 * B + m * (m + 1))) ∧
    (3 ≤ m → (∀ j : Fin m, c.d j = 1) →
      ∃ i j : Fin m, i ≠ j ∧ c.a i = c.a j ∧
        (c.x i ≠ c.x j → c.a i + 2 ≤ (Int.natAbs ((c.x i : ℤ) - c.x j)).factorization 2)) ∧
    -- (3) [LK2B] a_min-Shifted 2-Adic Pigeonhole Theorem (∀ m ≥ 2, pairwise distinct valleys!)
    (2 ≤ m → (∀ i j : Fin m, i ≠ j → c.x i ≠ c.x j) →
      let bonus := if ∀ j : Fin m, c.a j = a_min then 1 else 0
      ∃ i j : Fin m, i ≠ j ∧
        a_min + Nat.log 2 (m - 1) + bonus ≤ (Int.natAbs ((c.x i : ℤ) - c.x j)).factorization 2 ∧
        a_min + Nat.log 2 (m - 1) + bonus + 3 ≤ S) ∧
    -- (4) [LK2C] Universal gcd(D, 2^S - 1) = gcd(3^K - 1, 2^S - 1) Prime-Order Lock!
    Nat.gcd D (2 ^ S - 1) = Nat.gcd (3 ^ K - 1) (2 ^ S - 1) ∧
    (∀ p : ℕ, p.Prime → p ∣ Nat.gcd D (2 ^ S - 1) →
      5 ≤ p ∧ orderOf (2 : ZMod p) ∣ S ∧ orderOf (3 : ZMod p) ∣ K ∧
      (p ∣ 2 ^ gd - 1 → p ∣ Nat.gcd (2 ^ K - 1) (3 ^ K - 1) ∧ p ∣ u)) := by
  dsimp only
  set K := circuitSumAW31 c
  set B := circuitSumDW31 c
  set S := circuitSumSW31 c
  set D := 2 ^ S - 3 ^ K
  set gd := circuitGcdDW31 c
  set a_min := circuitMinAW31 c
  set u := (2 ^ S - 1) / (phiCircW31 c).den
  have hK1 : 1 ≤ K := circuit_sumA_pos_w31 c
  have hB1 : 1 ≤ B := circuit_sumD_pos_w31 c
  have hS_def : S = K + B := rfl
  have h32 : 3 ^ K < 2 ^ S := circuit_three_pow_lt_two_pow_w31 c
  -- (1) 4 * B < 3 * K via (3^K * 2^B)^4 ≤ 5^{4K} = 625^K < 648^K = (3^4)^K * 2^{3K}!
  have h4B3K : 4 * B < 3 * K := by
    have h5 : 3 ^ K * 2 ^ B ≤ 5 ^ K := circuit_three_pow_mul_two_pow_B_le_five_pow_w31 c
    have hpow4 : (3 ^ K * 2 ^ B) ^ 4 ≤ (5 ^ K) ^ 4 := Nat.pow_le_pow_left h5 4
    have hL : (3 ^ K * 2 ^ B) ^ 4 = 81 ^ K * 2 ^ (4 * B) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm K 4, pow_mul, mul_comm B 4]; norm_num
    have hR : (5 ^ K) ^ 4 = 625 ^ K := by rw [← pow_mul, mul_comm K 4, pow_mul]; norm_num
    have h625 : 625 ^ K < 648 ^ K := Nat.pow_lt_pow_left (by decide) (by omega)
    have h648 : 648 ^ K = 81 ^ K * 2 ^ (3 * K) := by
      rw [show (648 : ℕ) = 81 * 2 ^ 3 by decide, mul_pow, ← pow_mul, mul_comm 3 K]
    have h2lt : 2 ^ (4 * B) < 2 ^ (3 * K) :=
      Nat.lt_of_mul_lt_mul_left (show 81 ^ K * 2 ^ (4 * B) < 81 ^ K * 2 ^ (3 * K) by
        rw [← hL, ← h648]; exact lt_of_le_of_lt (hR ▸ hpow4) h625)
    by_contra hge
    have : 2 ^ (3 * K) ≤ 2 ^ (4 * B) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hnot_all_34 : ¬(∀ j : Fin m, 3 * c.a j ≤ 4 * c.d j) := by
    intro hall
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hall j)
    rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum
    change 3 * K ≤ 4 * B at hsum; omega
  -- (2) Distinct-a Diophantine inequality & Constant-drop d_j = 1 forced collision!
  have hinj_ineq : Function.Injective c.a → 3 ^ (m * (m + 1)) < 2 ^ (2 * B + m * (m + 1)) := by
    intro hinj
    have hK_ge : m * (m + 1) ≤ 2 * K := by
      set s := Finset.univ.image c.a
      have hcard : s.card = m := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      have hsum_img : ∑ x ∈ s, x = K := by
        rw [Finset.sum_image (fun x _ y _ hxy => hinj hxy)]; rfl
      have hpos : ∀ x ∈ s, 1 ≤ x := by
        intro x hx; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx; exact c.ha_pos j
      have hlow := distinct_pos_sum_lower_w31 s hpos
      rw [hcard, hsum_img] at hlow; exact hlow
    set E := m * (m + 1)
    have hsq : 3 ^ (2 * K) < 2 ^ (2 * S) := by
      have : (3 ^ K) ^ 2 < (2 ^ S) ^ 2 := Nat.pow_lt_pow_left h32 (by decide)
      rwa [← pow_mul, ← pow_mul, mul_comm K 2, mul_comm S 2] at this
    have h2S : 2 * S = (2 * B + E) + (2 * K - E) := by omega
    have h2K : 2 * K = E + (2 * K - E) := by omega
    have hle_diff : 2 ^ (2 * K - E) ≤ 3 ^ (2 * K - E) := Nat.pow_le_pow_left (by decide) _
    have hmul_lt : 3 ^ E * 2 ^ (2 * K - E) < 2 ^ (2 * B + E) * 2 ^ (2 * K - E) := calc
      3 ^ E * 2 ^ (2 * K - E) ≤ 3 ^ E * 3 ^ (2 * K - E) := Nat.mul_le_mul_left _ hle_diff
      _ = 3 ^ (2 * K) := by rw [← pow_add, ← h2K]
      _ < 2 ^ (2 * S) := hsq
      _ = 2 ^ (2 * B + E) * 2 ^ (2 * K - E) := by rw [h2S, pow_add]
    exact Nat.lt_of_mul_lt_mul_right hmul_lt
  have hconst_d : 3 ≤ m → (∀ j : Fin m, c.d j = 1) →
      ∃ i j : Fin m, i ≠ j ∧ c.a i = c.a j ∧
        (c.x i ≠ c.x j → c.a i + 2 ≤ (Int.natAbs ((c.x i : ℤ) - c.x j)).factorization 2) := by
    intro hm3 hd1
    have hB_eq : B = m := by
      dsimp only [B, circuitSumDW31]
      rw [Finset.sum_congr rfl (fun j _ => hd1 j), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one]
    have hnot_inj : ¬Function.Injective c.a := by
      intro hinj
      have hlt := hinj_ineq hinj
      rw [hB_eq] at hlt
      have hexp : 2 * m + m * (m + 1) = m * (m + 3) := by ring
      rw [hexp] at hlt
      have hgt : 2 ^ (m * (m + 3)) < 3 ^ (m * (m + 1)) := by
        rw [mul_comm m (m + 3), pow_mul, mul_comm m (m + 1), pow_mul]
        exact Nat.pow_lt_pow_left (two_pow_add3_lt_three_pow_add1_w31 hm3) (by omega)
      omega
    have hex : ∃ i j : Fin m, i ≠ j ∧ c.a i = c.a j := by
      by_contra hno
      apply hnot_inj
      intro i j hij
      by_contra hne; exact hno ⟨i, j, hne, hij⟩
    obtain ⟨i, j, hne_ij, ha_eq⟩ := hex
    refine ⟨i, j, hne_ij, ha_eq, fun hne_x => ?_⟩
    -- Since a_i = a_j and d_i = d_j = 1: 3^{a_i} (x_i - x_j) = 2^{a_i + 1} (x_{i+1} - x_{j+1})!
    have hsi := c.hstep i
    have hsj := c.hstep j
    rw [hd1 i] at hsi
    rw [hd1 j, ← ha_eq] at hsj
    have hz : ((3 ^ (c.a i) : ℕ) : ℤ) * ((c.x i : ℤ) - c.x j) =
        ((2 ^ (c.a i + 1) : ℕ) : ℤ) * ((c.x (nextIdxW31 c.hm i) : ℤ) - c.x (nextIdxW31 c.hm j)) := by
      have hi_z : ((c.x (nextIdxW31 c.hm i) : ℤ) * ((2 ^ (c.a i + 1) : ℕ) : ℤ)) =
          ((3 ^ (c.a i) : ℕ) : ℤ) * (c.x i : ℤ) + ((3 ^ (c.a i) - 2 ^ (c.a i) : ℕ) : ℤ) := by
        exact_mod_cast hsi
      have hj_z : ((c.x (nextIdxW31 c.hm j) : ℤ) * ((2 ^ (c.a i + 1) : ℕ) : ℤ)) =
          ((3 ^ (c.a i) : ℕ) : ℤ) * (c.x j : ℤ) + ((3 ^ (c.a i) - 2 ^ (c.a i) : ℕ) : ℤ) := by
        exact_mod_cast hsj
      linarith
    have habs : 3 ^ (c.a i) * Int.natAbs ((c.x i : ℤ) - c.x j) =
        2 ^ (c.a i + 1) * Int.natAbs ((c.x (nextIdxW31 c.hm i) : ℤ) - c.x (nextIdxW31 c.hm j)) := by
      have := congrArg Int.natAbs hz
      simpa [Int.natAbs_mul, Int.natAbs_natCast] using this
    have hnx_ne : Int.natAbs ((c.x (nextIdxW31 c.hm i) : ℤ) - c.x (nextIdxW31 c.hm j)) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at habs
      have hpos : 0 < 3 ^ (c.a i) * Int.natAbs ((c.x i : ℤ) - c.x j) :=
        Nat.mul_pos (by positivity) (by omega)
      omega
    have hnx_even : 2 ∣ Int.natAbs ((c.x (nextIdxW31 c.hm i) : ℤ) - c.x (nextIdxW31 c.hm j)) := by
      have h1 := c.hx_odd (nextIdxW31 c.hm i)
      have h2 := c.hx_odd (nextIdxW31 c.hm j)
      omega
    have hnx_v2 : 1 ≤ (Int.natAbs ((c.x (nextIdxW31 c.hm i) : ℤ) - c.x (nextIdxW31 c.hm j))).factorization 2 :=
      Nat.Prime.factorization_pos_of_dvd Nat.prime_two hnx_ne hnx_even
    have hfac := congrArg (fun n => n.factorization 2) habs
    have h3_v2 : (3 ^ (c.a i)).factorization 2 = 0 := by
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(2 ∣ 3)), mul_zero]
    rw [Nat.factorization_mul (by positivity) (by omega),
      Nat.factorization_mul (by positivity) hnx_ne,
      Finsupp.add_apply, Finsupp.add_apply, h3_v2, zero_add,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same] at hfac
    omega
  -- (3) a_min-Shifted 2-Adic Pigeonhole Theorem (∀ m ≥ 2)!
  have hpigeon : 2 ≤ m → (∀ i j : Fin m, i ≠ j → c.x i ≠ c.x j) →
      let bonus := if ∀ j : Fin m, c.a j = a_min then 1 else 0
      ∃ i j : Fin m, i ≠ j ∧
        a_min + Nat.log 2 (m - 1) + bonus ≤ (Int.natAbs ((c.x i : ℤ) - c.x j)).factorization 2 ∧
        a_min + Nat.log 2 (m - 1) + bonus + 3 ≤ S := by
    intro hm2 hprim
    dsimp only
    set L := Nat.log 2 (m - 1)
    have h2L_lt : 2 ^ L < m := by
      have hle : 2 ^ L ≤ m - 1 := Nat.pow_log_le_self 2 (by omega : m - 1 ≠ 0)
      omega
    have hamin_le : ∀ j : Fin m, a_min ≤ c.a j := fun j =>
      Finset.inf'_le c.a (Finset.mem_univ j)
    have h2amin_dvd : ∀ j : Fin m, 2 ^ a_min ∣ c.x j + 1 := fun j =>
      dvd_trans (Nat.pow_dvd_pow 2 (hamin_le j)) (c.hx_dvd j)
    by_cases hconst : ∀ j : Fin m, c.a j = a_min
    · have hite : (if ∀ j : Fin m, c.a j = a_min then (1 : ℕ) else 0) = 1 := by
        split_ifs
        rfl
      rw [hite]
      -- All r_j = (x_j + 1) / 2^{a_min} = q_j are ODD; map j ↦ (r_j / 2) % 2^L ∈ Fin (2^L)!
      let f : Fin m → Fin (2 ^ L) := fun j =>
        ⟨(((c.x j + 1) / 2 ^ a_min) / 2) % 2 ^ L, Nat.mod_lt _ (by positivity)⟩
      have hcard : Fintype.card (Fin (2 ^ L)) < Fintype.card (Fin m) := by
        simp [Fintype.card_fin]; exact h2L_lt
      obtain ⟨i, j, hne_ij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
      have hmod_eq : (((c.x i + 1) / 2 ^ a_min) / 2) % 2 ^ L =
          (((c.x j + 1) / 2 ^ a_min) / 2) % 2 ^ L := congrArg Fin.val hfeq
      have hqi_odd : ((c.x i + 1) / 2 ^ a_min) % 2 = 1 := by rw [← hconst i]; exact c.hx_quot_odd i
      have hqj_odd : ((c.x j + 1) / 2 ^ a_min) % 2 = 1 := by rw [← hconst j]; exact c.hx_quot_odd j
      have hdvd_s : ((2 ^ L : ℕ) : ℤ) ∣
          ((((c.x i + 1) / 2 ^ a_min) / 2 : ℕ) : ℤ) - ((((c.x j + 1) / 2 ^ a_min) / 2 : ℕ) : ℤ) := by
        have h1 := Nat.div_add_mod (((c.x i + 1) / 2 ^ a_min) / 2) (2 ^ L)
        have h2 := Nat.div_add_mod (((c.x j + 1) / 2 ^ a_min) / 2) (2 ^ L)
        refine ⟨((((c.x i + 1) / 2 ^ a_min) / 2) / 2 ^ L : ℕ) -
          ((((c.x j + 1) / 2 ^ a_min) / 2) / 2 ^ L : ℕ), ?_⟩
        have hz1 : ((2 ^ L : ℕ) : ℤ) * (((((c.x i + 1) / 2 ^ a_min) / 2) / 2 ^ L : ℕ) : ℤ) +
            (((((c.x i + 1) / 2 ^ a_min) / 2) % 2 ^ L : ℕ) : ℤ) =
            ((((c.x i + 1) / 2 ^ a_min) / 2 : ℕ) : ℤ) := by exact_mod_cast h1
        have hz2 : ((2 ^ L : ℕ) : ℤ) * (((((c.x j + 1) / 2 ^ a_min) / 2) / 2 ^ L : ℕ) : ℤ) +
            (((((c.x j + 1) / 2 ^ a_min) / 2) % 2 ^ L : ℕ) : ℤ) =
            ((((c.x j + 1) / 2 ^ a_min) / 2 : ℕ) : ℤ) := by exact_mod_cast h2
        rw [hmod_eq] at hz1; linarith
      have hxi_eq : ((c.x i : ℤ) - c.x j) =
          ((2 ^ (a_min + 1) : ℕ) : ℤ) *
            (((((c.x i + 1) / 2 ^ a_min) / 2 : ℕ) : ℤ) - ((((c.x j + 1) / 2 ^ a_min) / 2 : ℕ) : ℤ)) := by
        have hi1 : c.x i + 1 = 2 ^ a_min * ((c.x i + 1) / 2 ^ a_min) := (Nat.mul_div_cancel' (h2amin_dvd i)).symm
        have hj1 : c.x j + 1 = 2 ^ a_min * ((c.x j + 1) / 2 ^ a_min) := (Nat.mul_div_cancel' (h2amin_dvd j)).symm
        have hi2 : (c.x i + 1) / 2 ^ a_min = 2 * (((c.x i + 1) / 2 ^ a_min) / 2) + 1 := by omega
        have hj2 : (c.x j + 1) / 2 ^ a_min = 2 * (((c.x j + 1) / 2 ^ a_min) / 2) + 1 := by omega
        have hi3n : c.x i + 1 = 2 ^ a_min * (2 * (((c.x i + 1) / 2 ^ a_min) / 2) + 1) :=
          hi1.trans (congrArg (2 ^ a_min * ·) hi2)
        have hj3n : c.x j + 1 = 2 ^ a_min * (2 * (((c.x j + 1) / 2 ^ a_min) / 2) + 1) :=
          hj1.trans (congrArg (2 ^ a_min * ·) hj2)
        have hi3 : (c.x i : ℤ) + 1 = ((2 ^ a_min : ℕ) : ℤ) * (2 * ((((c.x i + 1) / 2 ^ a_min) / 2 : ℕ) : ℤ) + 1) := by
          exact_mod_cast hi3n
        have hj3 : (c.x j : ℤ) + 1 = ((2 ^ a_min : ℕ) : ℤ) * (2 * ((((c.x j + 1) / 2 ^ a_min) / 2 : ℕ) : ℤ) + 1) := by
          exact_mod_cast hj3n
        rw [pow_succ]; push_cast at hi3 hj3 ⊢; linarith
      have hdvd_pow : 2 ^ (a_min + L + 1) ∣ Int.natAbs ((c.x i : ℤ) - c.x j) := by
        obtain ⟨k, hk⟩ := hdvd_s
        have hmul_z : ((2 ^ (a_min + L + 1) : ℕ) : ℤ) ∣ (c.x i : ℤ) - c.x j := by
          refine ⟨k, ?_⟩
          rw [hxi_eq, hk, show a_min + L + 1 = (a_min + 1) + L by omega, pow_add]
          push_cast; ring
        exact Int.natCast_dvd.mp hmul_z
      have hne_x : c.x i ≠ c.x j := hprim i j hne_ij
      have hv2_ge : a_min + L + 1 ≤ (Int.natAbs ((c.x i : ℤ) - c.x j)).factorization 2 :=
        (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp hdvd_pow
      obtain ⟨hS5, hv2_le⟩ := two_adic_lcp_bound_w31 c i j hne_x
      change 5 ≤ S at hS5; change _ ≤ S - 3 at hv2_le
      exact ⟨i, j, hne_ij, hv2_ge, by omega⟩
    · have hite : (if ∀ j : Fin m, c.a j = a_min then (1 : ℕ) else 0) = 0 := by
        split_ifs
        rfl
      rw [hite, add_zero]
      let f : Fin m → Fin (2 ^ L) := fun j =>
        ⟨((c.x j + 1) / 2 ^ a_min) % 2 ^ L, Nat.mod_lt _ (by positivity)⟩
      have hcard : Fintype.card (Fin (2 ^ L)) < Fintype.card (Fin m) := by
        simp [Fintype.card_fin]; exact h2L_lt
      obtain ⟨i, j, hne_ij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
      have hmod_eq : ((c.x i + 1) / 2 ^ a_min) % 2 ^ L = ((c.x j + 1) / 2 ^ a_min) % 2 ^ L :=
        congrArg Fin.val hfeq
      have hdvd_r : ((2 ^ L : ℕ) : ℤ) ∣
          (((c.x i + 1) / 2 ^ a_min : ℕ) : ℤ) - (((c.x j + 1) / 2 ^ a_min : ℕ) : ℤ) := by
        have h1 := Nat.div_add_mod ((c.x i + 1) / 2 ^ a_min) (2 ^ L)
        have h2 := Nat.div_add_mod ((c.x j + 1) / 2 ^ a_min) (2 ^ L)
        refine ⟨(((c.x i + 1) / 2 ^ a_min) / 2 ^ L : ℕ) - (((c.x j + 1) / 2 ^ a_min) / 2 ^ L : ℕ), ?_⟩
        have hz1 : ((2 ^ L : ℕ) : ℤ) * ((((c.x i + 1) / 2 ^ a_min) / 2 ^ L : ℕ) : ℤ) +
            ((((c.x i + 1) / 2 ^ a_min) % 2 ^ L : ℕ) : ℤ) =
            (((c.x i + 1) / 2 ^ a_min : ℕ) : ℤ) := by exact_mod_cast h1
        have hz2 : ((2 ^ L : ℕ) : ℤ) * ((((c.x j + 1) / 2 ^ a_min) / 2 ^ L : ℕ) : ℤ) +
            ((((c.x j + 1) / 2 ^ a_min) % 2 ^ L : ℕ) : ℤ) =
            (((c.x j + 1) / 2 ^ a_min : ℕ) : ℤ) := by exact_mod_cast h2
        rw [hmod_eq] at hz1; linarith
      have hxi_eq : ((c.x i : ℤ) - c.x j) =
          ((2 ^ a_min : ℕ) : ℤ) *
            ((((c.x i + 1) / 2 ^ a_min : ℕ) : ℤ) - (((c.x j + 1) / 2 ^ a_min : ℕ) : ℤ)) := by
        have hi1 : c.x i + 1 = 2 ^ a_min * ((c.x i + 1) / 2 ^ a_min) := (Nat.mul_div_cancel' (h2amin_dvd i)).symm
        have hj1 : c.x j + 1 = 2 ^ a_min * ((c.x j + 1) / 2 ^ a_min) := (Nat.mul_div_cancel' (h2amin_dvd j)).symm
        have hi3 : (c.x i : ℤ) + 1 = ((2 ^ a_min : ℕ) : ℤ) * (((c.x i + 1) / 2 ^ a_min : ℕ) : ℤ) := by
          exact_mod_cast hi1
        have hj3 : (c.x j : ℤ) + 1 = ((2 ^ a_min : ℕ) : ℤ) * (((c.x j + 1) / 2 ^ a_min : ℕ) : ℤ) := by
          exact_mod_cast hj1
        linarith
      have hdvd_pow : 2 ^ (a_min + L) ∣ Int.natAbs ((c.x i : ℤ) - c.x j) := by
        obtain ⟨k, hk⟩ := hdvd_r
        have hmul_z : ((2 ^ (a_min + L) : ℕ) : ℤ) ∣ (c.x i : ℤ) - c.x j := by
          refine ⟨k, ?_⟩; rw [hxi_eq, hk, pow_add]; push_cast; ring
        exact Int.natCast_dvd.mp hmul_z
      have hne_x : c.x i ≠ c.x j := hprim i j hne_ij
      have hv2_ge : a_min + L ≤ (Int.natAbs ((c.x i : ℤ) - c.x j)).factorization 2 :=
        (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp hdvd_pow
      obtain ⟨hS5, hv2_le⟩ := two_adic_lcp_bound_w31 c i j hne_x
      change 5 ≤ S at hS5; change _ ≤ S - 3 at hv2_le
      exact ⟨i, j, hne_ij, hv2_ge, by omega⟩
  -- (4) [LK2C] Universal gcd(D, 2^S - 1) = gcd(3^K - 1, 2^S - 1) Prime-Order Lock!
  have hgcd_D_S : Nat.gcd D (2 ^ S - 1) = Nat.gcd (3 ^ K - 1) (2 ^ S - 1) := by
    have h1 : 1 ≤ 3 ^ K := Nat.one_le_pow _ _ (by decide)
    have hsum : D + (3 ^ K - 1) = 2 ^ S - 1 := by dsimp only [D]; omega
    apply Nat.dvd_antisymm
    · apply Nat.dvd_gcd
      · have hd1 := Nat.gcd_dvd_left D (2 ^ S - 1)
        have hd2 : Nat.gcd D (2 ^ S - 1) ∣ D + (3 ^ K - 1) := hsum.symm ▸ Nat.gcd_dvd_right D (2 ^ S - 1)
        exact (Nat.dvd_add_right hd1).mp hd2
      · exact Nat.gcd_dvd_right _ _
    · apply Nat.dvd_gcd
      · have hd1 := Nat.gcd_dvd_left (3 ^ K - 1) (2 ^ S - 1)
        have hd2 : Nat.gcd (3 ^ K - 1) (2 ^ S - 1) ∣ D + (3 ^ K - 1) :=
          hsum.symm ▸ Nat.gcd_dvd_right (3 ^ K - 1) (2 ^ S - 1)
        exact (Nat.dvd_add_left hd1).mp hd2
      · exact Nat.gcd_dvd_right _ _
  have hu_eq : u = Nat.gcd (wordValW31 (circuitWordW31 c)) (2 ^ S - 1) := by
    obtain ⟨hl, _⟩ := circuitWord_length_count_w31 c
    have h2S_gt1 : 1 < 2 ^ S := calc 1 < 2 := by decide
      _ = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) (by omega)
    have heq : phiCircW31 c =
        ((-(wordValW31 (circuitWordW31 c) : ℤ) : ℤ) : ℚ) / ((2 ^ S - 1 : ℕ) : ℚ) := by
      dsimp only [phiCircW31, phiWordW31]; rw [hl, Int.cast_neg, Int.cast_natCast]
    have hden_eq : (phiCircW31 c).den = (2 ^ S - 1) / Nat.gcd (wordValW31 (circuitWordW31 c)) (2 ^ S - 1) := by
      have h1 := rat_den_div_nat_eq_w31 (-(wordValW31 (circuitWordW31 c) : ℤ)) (by omega : 0 < 2 ^ S - 1)
      rw [← heq] at h1; simpa [Int.natAbs_neg, Int.natAbs_natCast] using h1
    have hmul : (phiCircW31 c).den * Nat.gcd (wordValW31 (circuitWordW31 c)) (2 ^ S - 1) = 2 ^ S - 1 := by
      rw [hden_eq]; exact Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
    exact Nat.div_eq_of_eq_mul_right (phiCircW31 c).den_pos hmul.symm
  have hprime_lock : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd D (2 ^ S - 1) →
      5 ≤ p ∧ orderOf (2 : ZMod p) ∣ S ∧ orderOf (3 : ZMod p) ∣ K ∧
      (p ∣ 2 ^ gd - 1 → p ∣ Nat.gcd (2 ^ K - 1) (3 ^ K - 1) ∧ p ∣ u) := by
    intro p hp hpd
    have hp_2S : p ∣ 2 ^ S - 1 := dvd_trans hpd (Nat.gcd_dvd_right _ _)
    have hp_3K : p ∣ 3 ^ K - 1 := by
      rw [hgcd_D_S] at hpd; exact dvd_trans hpd (Nat.gcd_dvd_left _ _)
    have hp_ne2 : p ≠ 2 := by
      intro h2; subst h2
      have h2S : 2 ∣ 2 ^ S := dvd_pow_self 2 (by omega)
      have : 1 ≤ 2 ^ S := Nat.one_le_pow _ _ (by decide)
      omega
    have hp_ne3 : p ≠ 3 := by
      intro h3; subst h3
      have h3K : 3 ∣ 3 ^ K := dvd_pow_self 3 (by omega)
      have : 1 ≤ 3 ^ K := Nat.one_le_pow _ _ (by decide)
      omega
    have hp5 : 5 ≤ p := by
      have hge2 := hp.two_le
      have hne4 : p ≠ 4 := fun h => by subst h; exact absurd hp (by decide)
      omega
    have : NeZero p := ⟨by omega⟩
    have hord2 : orderOf (2 : ZMod p) ∣ S := by
      rw [orderOf_dvd_iff_pow_eq_one]
      have hz : ((2 ^ S - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hp_2S
      rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide))] at hz
      push_cast at hz; exact sub_eq_zero.mp hz
    have hord3 : orderOf (3 : ZMod p) ∣ K := by
      rw [orderOf_dvd_iff_pow_eq_one]
      have hz : ((3 ^ K - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hp_3K
      rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide))] at hz
      push_cast at hz; exact sub_eq_zero.mp hz
    refine ⟨hp5, hord2, hord3, ?_⟩
    intro hp_gd
    have hgd_B : gd ∣ B := Finset.dvd_sum (fun j _ => Finset.gcd_dvd (Finset.mem_univ j))
    have hp_2B : p ∣ 2 ^ B - 1 := dvd_trans hp_gd (two_pow_sub_one_dvd_of_dvd_w31 hgd_B)
    have h2S_split : 2 ^ S - 1 = (2 ^ K - 1) + 2 ^ K * (2 ^ B - 1) := by
      have h2K1 : 1 ≤ 2 ^ K := Nat.one_le_pow _ _ (by decide)
      have h2B1 : 1 ≤ 2 ^ B := Nat.one_le_pow _ _ (by decide)
      rw [hS_def, pow_add, Nat.mul_sub_left_distrib, mul_one]
      have : 2 ^ K ≤ 2 ^ K * 2 ^ B := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hp_2K : p ∣ 2 ^ K - 1 := by
      rw [h2S_split] at hp_2S
      exact (Nat.dvd_add_left (dvd_mul_of_dvd_right hp_2B _)).mp hp_2S
    have hp_M0 : p ∣ wordValW31 (circuitWordW31 c) := by
      have hmod := circuitWord_mersenne_mod_gd_w31 c
      apply Nat.dvd_of_mod_eq_zero
      rw [← Nat.mod_mod_of_dvd _ hp_gd, hmod, Nat.mod_mod_of_dvd _ hp_gd]
      exact Nat.mod_eq_zero_of_dvd hp_2K
    rw [hu_eq]
    exact ⟨Nat.dvd_gcd hp_2K hp_3K, Nat.dvd_gcd hp_M0 hp_2S⟩
  exact ⟨h4B3K, hnot_all_34, fun h8 => ⟨by omega, by omega⟩, fun h63 => ⟨by omega, by omega⟩,
    hinj_ineq, hconst_d, hpigeon, hgcd_D_S, hprime_lock⟩

-- ============================================================================
-- §3. BRAND-NEW `8`-Line `0`-Census ALL-`m`, ALL-`K` `{2, 3}`-Smooth Valley
--     Exclusion Theorem (`[LL2]`, Exact `2`-Adic & `3`-Adic LTE!)
-- ============================================================================

/-- Exact `2`-adic Lifting-the-Exponent Lemma for `3^n - 1` (`∀ n ≥ 1`):
`v_2(3^n - 1) = 1` if `n` is odd, and `2 + v_2(n)` if `n` is even! -/
private lemma two_adic_lte_three_pow_sub_one_w31 :
    ∀ n : ℕ, 1 ≤ n →
      (3 ^ n - 1).factorization 2 = if n % 2 = 1 then 1 else 2 + n.factorization 2 := by
  have h3_odd_mod8 : ∀ u : ℕ, u % 2 = 1 → 3 ^ u % 8 = 3 := by
    intro u hu
    obtain ⟨k, rfl⟩ : ∃ k, u = 2 * k + 1 := ⟨u / 2, by omega⟩
    rw [pow_succ, pow_mul]
    have h9 : ∀ m : ℕ, (3 ^ 2) ^ m % 8 = 1 := by
      intro m; induction m with | zero => decide | succ j ih => rw [pow_succ, Nat.mul_mod, ih]; decide
    rw [Nat.mul_mod, h9 k]
  have h3_even_mod4 : ∀ u : ℕ, u % 2 = 0 → 3 ^ u % 4 = 1 := by
    intro u hu
    obtain ⟨k, rfl⟩ : ∃ k, u = 2 * k := ⟨u / 2, by omega⟩
    clear hu
    rw [pow_mul]
    induction k with | zero => decide | succ j ih => rw [pow_succ, Nat.mul_mod, ih]; decide
  have haux : ∀ k u : ℕ, u % 2 = 1 →
      (3 ^ (2 ^ k * u) - 1).factorization 2 = if k = 0 then 1 else 2 + k := by
    intro k
    induction k with
    | zero =>
      intro u hu
      simp only [pow_zero, one_mul, ↓reduceIte]
      have hmod := h3_odd_mod8 u hu
      have h1 : 1 ≤ 3 ^ u := Nat.one_le_pow _ _ (by decide)
      have h2d : 2 ∣ 3 ^ u - 1 := by omega
      have h4nd : ¬(2 ^ 2 ∣ 3 ^ u - 1) := by omega
      have hne : 3 ^ u - 1 ≠ 0 := by
        have : 3 ≤ 3 ^ u := calc 3 = 3 ^ 1 := (pow_one 3).symm
          _ ≤ 3 ^ u := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hge1 : 1 ≤ (3 ^ u - 1).factorization 2 :=
        Nat.Prime.factorization_pos_of_dvd Nat.prime_two hne h2d
      have hlt2 : ¬(2 ≤ (3 ^ u - 1).factorization 2) := fun h =>
        h4nd ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne).mpr h)
      omega
    | succ k' ih =>
      intro u hu
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      set t := 2 ^ k' * u
      have ht_pos : 1 ≤ t := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
      have h3t_ge3 : 3 ≤ 3 ^ t := calc 3 = 3 ^ 1 := (pow_one 3).symm
        _ ≤ 3 ^ t := Nat.pow_le_pow_right (by decide) ht_pos
      have hfac : 3 ^ (2 ^ (k' + 1) * u) - 1 = (3 ^ t - 1) * (3 ^ t + 1) := by
        have hpow : 3 ^ (2 ^ (k' + 1) * u) = 3 ^ t * 3 ^ t := by
          rw [← pow_add]; congr 1; dsimp only [t]; rw [pow_succ]; ring
        rw [hpow, Nat.sub_mul, one_mul, mul_add, mul_one]
        have : 3 ^ t ≤ 3 ^ t * 3 ^ t := Nat.le_mul_of_pos_left _ (by omega)
        omega
      rw [hfac, Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, ih u hu]
      by_cases hk0 : k' = 0
      · subst hk0
        simp only [↓reduceIte]
        have ht_odd : t % 2 = 1 := by dsimp only [t]; simpa using hu
        have hmod := h3_odd_mod8 t ht_odd
        have h4d : 2 ^ 2 ∣ 3 ^ t + 1 := by omega
        have h8nd : ¬(2 ^ 3 ∣ 3 ^ t + 1) := by omega
        have hge2 : 2 ≤ (3 ^ t + 1).factorization 2 :=
          (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp h4d
        have hlt3 : ¬(3 ≤ (3 ^ t + 1).factorization 2) := fun h =>
          h8nd ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mpr h)
        omega
      · simp only [hk0, ↓reduceIte]
        have ht_ev : t % 2 = 0 := by
          dsimp only [t]
          have : 2 ∣ 2 ^ k' := dvd_pow_self 2 hk0
          obtain ⟨r, hr⟩ := this; rw [hr, mul_assoc]; omega
        have hmod := h3_even_mod4 t ht_ev
        have h2d : 2 ∣ 3 ^ t + 1 := by omega
        have h4nd : ¬(2 ^ 2 ∣ 3 ^ t + 1) := by omega
        have hge1 : 1 ≤ (3 ^ t + 1).factorization 2 :=
          Nat.Prime.factorization_pos_of_dvd Nat.prime_two (by omega) h2d
        have hlt2 : ¬(2 ≤ (3 ^ t + 1).factorization 2) := fun h =>
          h4nd ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mpr h)
        omega
  intro n hn
  set k := n.factorization 2
  have h2k_dvd : 2 ^ k ∣ n := Nat.ordProj_dvd n 2
  set u := n / 2 ^ k
  have hn_eq : n = 2 ^ k * u := (Nat.mul_div_cancel' h2k_dvd).symm
  have hu_odd : u % 2 = 1 := by
    by_contra hev
    have h2u : 2 ∣ u := by omega
    have h2kp1 : 2 ^ (k + 1) ∣ n := by
      obtain ⟨r, hr⟩ := h2u
      refine ⟨r, ?_⟩; rw [hn_eq, hr, pow_succ]; ring
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp h2kp1
    omega
  have hval := haux k u hu_odd
  rw [← hn_eq] at hval
  by_cases hk0 : k = 0
  · have hn_odd : n % 2 = 1 := by rw [hn_eq, hk0, pow_zero, one_mul]; exact hu_odd
    simp only [hn_odd, ↓reduceIte]; simp only [hk0, ↓reduceIte] at hval; exact hval
  · have hn_ev : n % 2 = 0 := by
      have : 2 ∣ 2 ^ k := dvd_pow_self 2 hk0
      obtain ⟨r, hr⟩ := this; rw [hn_eq, hr, mul_assoc]; omega
    simp only [show n % 2 ≠ 1 by omega, ↓reduceIte]
    simp only [hk0, ↓reduceIte] at hval; exact hval

/-- Exact `3`-adic Lifting-the-Exponent Lemma for `2^d - 1` (`∀ d ≥ 2` even):
`v_3(2^d - 1) = 1 + v_3(d)`! -/
private lemma three_adic_lte_two_pow_sub_one_w31 :
    ∀ d : ℕ, 2 ≤ d → d % 2 = 0 →
      (2 ^ d - 1).factorization 3 = 1 + d.factorization 3 := by
  have h4_mod9 : ∀ u : ℕ, (4 ^ u) % 9 = (1 + 3 * u) % 9 := by
    intro u
    induction u with
    | zero => decide
    | succ k ih =>
      rw [pow_succ, Nat.mul_mod, ih]
      have h1 : ((1 + 3 * k) % 9 * (4 % 9)) % 9 = ((1 + 3 * k) * 4) % 9 := (Nat.mul_mod _ _ 9).symm
      rw [h1]
      have h2 : (1 + 3 * k) * 4 = 9 * k + (1 + 3 * (k + 1)) := by ring
      rw [h2, Nat.mul_add_mod]
  have haux : ∀ r u : ℕ, 1 ≤ u → u % 3 ≠ 0 →
      (2 ^ (2 * 3 ^ r * u) - 1).factorization 3 = 1 + r := by
    intro r
    induction r with
    | zero =>
      intro u hu h3nu
      simp only [pow_zero, mul_one, add_zero]
      have hpow : 2 ^ (2 * u) = 4 ^ u := by rw [pow_mul]; norm_num
      have hmod := h4_mod9 u
      have h4_ge4 : 4 ≤ 4 ^ u := calc 4 = 4 ^ 1 := (pow_one 4).symm
        _ ≤ 4 ^ u := Nat.pow_le_pow_right (by decide) hu
      rw [hpow]
      have h3d : 3 ∣ 4 ^ u - 1 := by omega
      have h9nd : ¬(3 ^ 2 ∣ 4 ^ u - 1) := by omega
      have hge1 : 1 ≤ (4 ^ u - 1).factorization 3 :=
        Nat.Prime.factorization_pos_of_dvd Nat.prime_three (by omega) h3d
      have hlt2 : ¬(2 ≤ (4 ^ u - 1).factorization 3) := fun h =>
        h9nd ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by omega)).mpr h)
      omega
    | succ r' ih =>
      intro u hu h3nu
      set t := 2 * 3 ^ r' * u
      have ht_ge2 : 2 ≤ t := by
        have h1 : 1 ≤ 3 ^ r' := Nat.one_le_pow _ _ (by decide)
        have h2 : 1 ≤ 3 ^ r' * u := Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by omega))
        dsimp only [t]; rw [mul_assoc]; omega
      have h2t_ge4 : 4 ≤ 2 ^ t := calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) ht_ge2
      have hfac : 2 ^ (2 * 3 ^ (r' + 1) * u) - 1 = (2 ^ t - 1) * (2 ^ (2 * t) + 2 ^ t + 1) := by
        have hpow3 : 2 ^ (2 * 3 ^ (r' + 1) * u) = 2 ^ t * (2 ^ t * 2 ^ t) := by
          rw [← pow_add, ← pow_add]; congr 1; dsimp only [t]; rw [pow_succ]; ring
        have hpow2 : 2 ^ (2 * t) = 2 ^ t * 2 ^ t := by rw [two_mul, pow_add]
        have hbig1 : 1 ≤ 2 ^ (2 * 3 ^ (r' + 1) * u) := Nat.one_le_pow _ _ (by decide)
        have hz : ((2 ^ (2 * 3 ^ (r' + 1) * u) - 1 : ℕ) : ℤ) =
            (((2 ^ t - 1) * (2 ^ (2 * t) + 2 ^ t + 1) : ℕ) : ℤ) := by
          rw [Nat.cast_sub hbig1, Nat.cast_mul, Nat.cast_sub (by omega)]
          push_cast
          have h3z : (2 : ℤ) ^ (2 * 3 ^ (r' + 1) * u) = (2 : ℤ) ^ t * ((2 : ℤ) ^ t * (2 : ℤ) ^ t) := by
            exact_mod_cast hpow3
          have h2z : (2 : ℤ) ^ (2 * t) = (2 : ℤ) ^ t * (2 : ℤ) ^ t := by exact_mod_cast hpow2
          rw [h3z, h2z]; ring
        exact_mod_cast hz
      rw [hfac, Nat.factorization_mul (by omega) (by positivity), Finsupp.add_apply, ih u hu h3nu]
      -- Since t is even, 2^t = 3 * m + 1, so 2^(2t) + 2^t + 1 = 3 * (3m^2 + 3m + 1) has v_3 = 1!
      have ht_ev : 2 ∣ t := ⟨3 ^ r' * u, by dsimp only [t]; ring⟩
      have h3_dvd : 3 ∣ 2 ^ t - 1 := by
        have := two_pow_sub_one_dvd_of_dvd_w31 ht_ev; simpa using this
      obtain ⟨m, hm⟩ := h3_dvd
      have h2t_eq : 2 ^ t = 3 * m + 1 := by omega
      have hquad : 2 ^ (2 * t) + 2 ^ t + 1 = 3 * (3 * (m * m) + 3 * m + 1) := by
        rw [two_mul, pow_add, h2t_eq]; ring
      have hv3_quad : (2 ^ (2 * t) + 2 ^ t + 1).factorization 3 = 1 := by
        rw [hquad, Nat.factorization_mul (by decide) (by omega), Finsupp.add_apply,
          Nat.Prime.factorization_self Nat.prime_three,
          Nat.factorization_eq_zero_of_not_dvd (by omega : ¬(3 ∣ 3 * (m * m) + 3 * m + 1)), add_zero]
      omega
  intro d hd2 hdev
  set r := d.factorization 3
  have h3r_dvd : 3 ^ r ∣ d := Nat.ordProj_dvd d 3
  have hcop : Nat.Coprime 2 (3 ^ r) := (Nat.prime_two.coprime_iff_not_dvd.mpr (by decide)).pow_right r
  have h23_dvd : 2 * 3 ^ r ∣ d := hcop.mul_dvd_of_dvd_of_dvd (by omega) h3r_dvd
  set u := d / (2 * 3 ^ r)
  have hd_eq : d = 2 * 3 ^ r * u := (Nat.mul_div_cancel' h23_dvd).symm
  have hu_pos : 1 ≤ u := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hd_eq; omega)
  have hu_nd3 : u % 3 ≠ 0 := by
    intro h0
    have h3u : 3 ∣ u := by omega
    have h3rp1 : 3 ^ (r + 1) ∣ d := by
      obtain ⟨w, hw⟩ := h3u
      refine ⟨2 * w, ?_⟩; rw [hd_eq, hw, pow_succ]; ring
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by omega)).mp h3rp1
    omega
  rw [hd_eq, haux r u hu_pos hu_nd3]

/-- Pure-`ℕ` `2`-adic inequality `8 * v_2(3^n - 1) ≤ 3 * n` for ALL `n ≥ 1, n ∉ {1, 2, 4, 6, 8}`! -/
private lemma eight_v2_le_three_n_w31 {n : ℕ} (hn1 : 1 ≤ n)
    (hne1 : n ≠ 1) (hne2 : n ≠ 2) (hne4 : n ≠ 4) (hne6 : n ≠ 6) (hne8 : n ≠ 8) :
    8 * (3 ^ n - 1).factorization 2 ≤ 3 * n := by
  rw [two_adic_lte_three_pow_sub_one_w31 n hn1]
  by_cases hodd : n % 2 = 1
  · simp only [hodd, ↓reduceIte]; omega
  · simp only [hodd, ↓reduceIte]
    set k := n.factorization 2
    have h2k_dvd : 2 ^ k ∣ n := Nat.ordProj_dvd n 2
    have h2k_le : 2 ^ k ≤ n := Nat.le_of_dvd (by omega) h2k_dvd
    have hk_pos : 1 ≤ k := Nat.Prime.factorization_pos_of_dvd Nat.prime_two (by omega) (by omega)
    by_cases hk1 : k = 1
    · rw [hk1]; omega
    · by_cases hk2 : k = 2
      · rw [hk2]
        have h4d : 4 ∣ n := by
          have := h2k_dvd; rw [hk2] at this; exact this
        omega
      · by_cases hk3 : k = 3
        · rw [hk3]
          have h8d : 8 ∣ n := by
            have := h2k_dvd; rw [hk3] at this; exact this
          omega
        · have hk4 : 4 ≤ k := by omega
          have hpow : ∀ j : ℕ, 4 ≤ j → 8 * (2 + j) ≤ 3 * 2 ^ j := by
            intro j hj
            induction j with
            | zero => omega
            | succ j' ih =>
              by_cases hj4 : j' < 4
              · have : j' = 3 := by omega
                subst this; decide
              · have hih := ih (by omega)
                have h2j : 16 ≤ 2 ^ j' := calc 16 = 2 ^ 4 := by decide
                  _ ≤ 2 ^ j' := Nat.pow_le_pow_right (by decide) (by omega)
                rw [pow_succ]; omega
          have := hpow k hk4; omega

/-- Pure-`ℕ` `3`-adic inequality `3 * (1 + v_3(d)) ≤ d` for ALL even `d ≥ 4`! -/
private lemma three_one_add_v3_le_d_w31 {d : ℕ} (hd4 : 4 ≤ d) (hdev : d % 2 = 0) :
    3 * (1 + d.factorization 3) ≤ d := by
  set r := d.factorization 3
  have h3r_dvd : 3 ^ r ∣ d := Nat.ordProj_dvd d 3
  have hcop : Nat.Coprime 2 (3 ^ r) := (Nat.prime_two.coprime_iff_not_dvd.mpr (by decide)).pow_right r
  have h23_le : 2 * 3 ^ r ≤ d := Nat.le_of_dvd (by omega) (hcop.mul_dvd_of_dvd_of_dvd (by omega) h3r_dvd)
  by_cases hr0 : r = 0
  · rw [hr0]; omega
  · by_cases hr1 : r = 1
    · rw [hr1] at h23_le ⊢; omega
    · have hr2 : 2 ≤ r := by omega
      have hpow : ∀ j : ℕ, 2 ≤ j → 3 * (1 + j) ≤ 2 * 3 ^ j := by
        intro j hj
        induction j with
        | zero => omega
        | succ j' ih =>
          by_cases hj2 : j' < 2
          · have : j' = 1 := by omega
            subst this; decide
          · have hih := ih (by omega)
            rw [pow_succ]; omega
      have := hpow r hr2; omega

/-- Pure-`ℕ` `7 * B ≤ 3 * K` contradicts `3^K < 2^{K + B}` (`2,187^K < 1,024^K`)! -/
private lemma seven_B_le_three_K_contradiction_w31 {m : ℕ} (c : MCircuitW31 m)
    (h7B : 7 * circuitSumDW31 c ≤ 3 * circuitSumAW31 c) : False := by
  set K := circuitSumAW31 c
  set B := circuitSumDW31 c
  have hK1 : 1 ≤ K := circuit_sumA_pos_w31 c
  have h32 : 3 ^ K < 2 ^ (K + B) := circuit_three_pow_lt_two_pow_w31 c
  have hpow7 : (3 ^ K) ^ 7 < (2 ^ (K + B)) ^ 7 := Nat.pow_lt_pow_left h32 (by decide)
  have hL : (3 ^ K) ^ 7 = 2187 ^ K := by rw [← pow_mul, mul_comm K 7, pow_mul]; norm_num
  have hR : (2 ^ (K + B)) ^ 7 ≤ 1024 ^ K := by
    rw [← pow_mul]
    calc 2 ^ ((K + B) * 7) ≤ 2 ^ (10 * K) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (2 ^ 10) ^ K := by rw [← pow_mul, mul_comm 10 K]
      _ = 1024 ^ K := by norm_num
  have h1024 : 1024 ^ K < 2187 ^ K := Nat.pow_lt_pow_left (by decide) (by omega)
  omega

/-- Shared step lemma: if valley `j` has `q_j = 3^{e_j}` (`n_j = a_j + e_j`) and `n_j ∉ {1, 2, 4, 6, 8}`,
then `8 * d_j ≤ 3 * n_j`, and if `q_{j+1} = 3^{e'}` then `3 * e' ≤ d_j`! -/
private lemma smooth_step_bounds_w31 {m : ℕ} (c : MCircuitW31 m) (j : Fin m) (ej : ℕ)
    (hqj : valleyQuotW31 c j = 3 ^ ej)
    (hne2 : c.a j + ej ≠ 2) (hne4 : c.a j + ej ≠ 4) (hne6 : c.a j + ej ≠ 6) (hne8 : c.a j + ej ≠ 8) :
    8 * c.d j ≤ 3 * (c.a j + ej) ∧
    (∀ e' : ℕ, valleyQuotW31 c (nextIdxW31 c.hm j) = 3 ^ e' → 3 * e' ≤ c.d j) := by
  set n := c.a j + ej
  have hn1 : 1 ≤ n := by have := c.ha_pos j; omega
  have hst : 3 ^ n - 1 = 2 ^ (c.d j) * c.x (nextIdxW31 c.hm j) := by
    have hs := valley_q_step_w31 c j
    rw [hqj, ← pow_add, add_comm ej (c.a j)] at hs; exact hs
  have hne1 : n ≠ 1 := by
    intro h1; rw [h1] at hst
    have hx := c.hx_ge3 (nextIdxW31 c.hm j)
    have h2 : 2 ≤ 2 ^ (c.d j) := calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (c.d j) := Nat.pow_le_pow_right (by decide) (c.hd_pos j)
    have : 6 ≤ 2 ^ (c.d j) * c.x (nextIdxW31 c.hm j) := by nlinarith
    omega
  have hd_eq : c.d j = (3 ^ n - 1).factorization 2 := by
    have hodd := c.hx_odd (nextIdxW31 c.hm j)
    have hx_ne : c.x (nextIdxW31 c.hm j) ≠ 0 := by have := c.hx_ge3 (nextIdxW31 c.hm j); omega
    rw [hst, Nat.factorization_mul (by positivity) hx_ne, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by omega), add_zero]
  have h8d : 8 * c.d j ≤ 3 * n := by
    rw [hd_eq]; exact eight_v2_le_three_n_w31 hn1 hne1 hne2 hne4 hne6 hne8
  refine ⟨h8d, ?_⟩
  intro e' hq_nx
  by_cases he0 : e' = 0
  · subst he0; omega
  · have hsum : 2 ^ (c.d j + c.a (nextIdxW31 c.hm j)) * 3 ^ e' = 3 ^ n + (2 ^ (c.d j) - 1) := by
      have hv := valley_eq_w31 c (nextIdxW31 c.hm j)
      rw [hq_nx] at hv
      have hmul : 2 ^ (c.d j) * (c.x (nextIdxW31 c.hm j) + 1) =
          2 ^ (c.d j + c.a (nextIdxW31 c.hm j)) * 3 ^ e' := by
        rw [hv, pow_add]; ring
      have h1 : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by decide)
      have h2 : 1 ≤ 2 ^ (c.d j) := Nat.one_le_pow _ _ (by decide)
      rw [← hmul, mul_add, mul_one, ← hst]; omega
    -- Since e' ≥ 1, 3 ∣ 2^{d_j} - 1, so d_j is even; hence d_j ≥ 4!
    have h3_dvd_2d : 3 ∣ 2 ^ (c.d j) - 1 := by
      have h3L : 3 ∣ 2 ^ (c.d j + c.a (nextIdxW31 c.hm j)) * 3 ^ e' :=
        dvd_mul_of_dvd_right (dvd_pow_self 3 he0) _
      have h3n : 3 ∣ 3 ^ n := dvd_pow_self 3 (by omega)
      rw [hsum] at h3L
      exact (Nat.dvd_add_right h3n).mp h3L
    have hd_ev : c.d j % 2 = 0 := by
      have h3mod : ∀ k : ℕ, 2 ^ k % 3 = if k % 2 = 0 then 1 else 2 := by
        intro k; induction k with
        | zero => simp
        | succ k' ih =>
          rw [pow_succ, Nat.mul_mod, ih]
          by_cases hk : k' % 2 = 0
          · simp [hk, show (k' + 1) % 2 ≠ 0 by omega]
          · simp [hk, show (k' + 1) % 2 = 0 by omega]
      have hm := h3mod (c.d j)
      have h1 : 1 ≤ 2 ^ (c.d j) := Nat.one_le_pow _ _ (by decide)
      by_contra hodd; simp [hodd] at hm; omega
    have hd_ge4 : 4 ≤ c.d j := by
      rw [hd_eq, two_adic_lte_three_pow_sub_one_w31 n hn1] at hd_ev ⊢
      by_cases hno : n % 2 = 1
      · simp [hno] at hd_ev
      · simp only [hno, ↓reduceIte] at hd_ev ⊢
        have hk_pos : 1 ≤ n.factorization 2 :=
          Nat.Prime.factorization_pos_of_dvd Nat.prime_two (by omega) (by omega)
        omega
    have hv3_eq : (2 ^ (c.d j) - 1).factorization 3 = 1 + (c.d j).factorization 3 :=
      three_adic_lte_two_pow_sub_one_w31 (c.d j) (by omega) hd_ev
    have h3v_le_d : 3 * (1 + (c.d j).factorization 3) ≤ c.d j :=
      three_one_add_v3_le_d_w31 hd_ge4 hd_ev
    set v := 1 + (c.d j).factorization 3
    have hv_lt_n : v < n := by omega
    -- Show e' ≤ v: otherwise 3^{v+1} ∣ 3^n + (2^{d_j} - 1) and 3^{v+1} ∣ 3^n ⇒ 3^{v+1} ∣ 2^{d_j} - 1!
    have he_le_v : e' ≤ v := by
      by_contra hgt
      have h3vp1_L : 3 ^ (v + 1) ∣ 2 ^ (c.d j + c.a (nextIdxW31 c.hm j)) * 3 ^ e' :=
        dvd_mul_of_dvd_right (Nat.pow_dvd_pow 3 (by omega)) _
      have h3vp1_n : 3 ^ (v + 1) ∣ 3 ^ n := Nat.pow_dvd_pow 3 (by omega)
      rw [hsum] at h3vp1_L
      have h3vp1_2d : 3 ^ (v + 1) ∣ 2 ^ (c.d j) - 1 := (Nat.dvd_add_right h3vp1_n).mp h3vp1_L
      have h2d_ne : 2 ^ (c.d j) - 1 ≠ 0 := by
        have : 2 ≤ 2 ^ (c.d j) := calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ (c.d j) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three h2d_ne).mp h3vp1_2d
      omega
    omega

/-- **HEADLINE THEOREM 2 — BRAND-NEW `8`-LINE `0`-CENSUS ALL-`m`, ALL-`K` `{2, 3}`-SMOOTH
VALLEY EXCLUSION THEOREM (`[LL2]`, ZERO Baker / Zsigmondy / Census / `ℝ`)**:
Exposes the exact `2`-adic and `3`-adic LTE laws + pure-`ℕ` `8 * d ≤ 3 * n` and `3 * (1 + v_3(d)) ≤ d`
bounds, and proves unconditionally for EVERY `m ≥ 1` that NO nontrivial positive integer `3x + 1`
`m`-circuit can have all valleys `{2, 3}`-smooth (`x_j + 1 = 2^{a_j} · 3^{e_j}`)! -/
theorem universal_zero_census_two_three_smooth_all_valley_exclusion :
    -- (1) Exact 2-adic LTE for 3^n - 1 & pure-ℕ 8 * v_2(3^n - 1) ≤ 3 * n (∀ n ∉ {1, 2, 4, 6, 8})
    (∀ n : ℕ, 1 ≤ n →
      (3 ^ n - 1).factorization 2 = if n % 2 = 1 then 1 else 2 + n.factorization 2) ∧
    (∀ n : ℕ, 1 ≤ n → n ≠ 1 → n ≠ 2 → n ≠ 4 → n ≠ 6 → n ≠ 8 →
      8 * (3 ^ n - 1).factorization 2 ≤ 3 * n) ∧
    -- (2) Exact 3-adic LTE for 2^d - 1 & pure-ℕ 3 * (1 + v_3(d)) ≤ d (∀ d ≥ 4 even)
    (∀ d : ℕ, 2 ≤ d → d % 2 = 0 → (2 ^ d - 1).factorization 3 = 1 + d.factorization 3) ∧
    (∀ d : ℕ, 4 ≤ d → d % 2 = 0 → 3 * (1 + d.factorization 3) ≤ d) ∧
    -- (3) Universal ALL-m, ALL-K {2, 3}-Smooth All-Valley Exclusion!
    (∀ {m : ℕ} (c : MCircuitW31 m), ¬(∀ j : Fin m, ∃ e : ℕ, c.x j + 1 = 2 ^ (c.a j) * 3 ^ e)) := by
  refine ⟨two_adic_lte_three_pow_sub_one_w31,
    fun _ hn1 h1 h2 h4 h6 h8 => eight_v2_le_three_n_w31 hn1 h1 h2 h4 h6 h8,
    three_adic_lte_two_pow_sub_one_w31,
    fun _ hd4 hdev => three_one_add_v3_le_d_w31 hd4 hdev, ?_⟩
  intro m c hall
  choose e he using hall
  have hq : ∀ j : Fin m, valleyQuotW31 c j = 3 ^ (e j) := by
    intro j
    have hv := valley_eq_w31 c j
    rw [he j] at hv
    exact (Nat.mul_left_cancel (by positivity : 0 < 2 ^ (c.a j)) hv).symm
  -- Rule out n_j = 2, 4, 6, 8 at every valley j!
  have hne2 : ∀ j : Fin m, c.a j + e j ≠ 2 := by
    intro j h2
    have hs := valley_q_step_w31 c j
    rw [hq j, ← pow_add, add_comm (e j) (c.a j), h2] at hs
    norm_num at hs
    have hx := c.hx_ge3 (nextIdxW31 c.hm j)
    have hodd := c.hx_odd (nextIdxW31 c.hm j)
    have hdiv : c.x (nextIdxW31 c.hm j) ∣ 8 := ⟨2 ^ (c.d j), by rw [mul_comm]; exact hs⟩
    have hle8 : c.x (nextIdxW31 c.hm j) ≤ 8 := Nat.le_of_dvd (by decide) hdiv
    have hne5 : c.x (nextIdxW31 c.hm j) ≠ 5 := fun h => by rw [h] at hdiv; exact absurd hdiv (by decide)
    have hne7 : c.x (nextIdxW31 c.hm j) ≠ 7 := fun h => by rw [h] at hdiv; exact absurd hdiv (by decide)
    have hne3 : c.x (nextIdxW31 c.hm j) ≠ 3 := fun h => by rw [h] at hdiv; exact absurd hdiv (by decide)
    omega
  have hne4 : ∀ j : Fin m, c.a j + e j ≠ 4 := by
    intro j h4
    have hs := valley_q_step_w31 c j
    rw [hq j, ← pow_add, add_comm (e j) (c.a j), h4] at hs
    -- 3^4 - 1 = 80 = 2^4 * 5, x_{next} odd ⇒ x_{next} = 5 ⇒ x_{next} + 1 = 6 = 2^1 * 3^1 ⇒ n_{next} = 2!
    have hx_eq : c.x (nextIdxW31 c.hm j) = 5 := by
      have hodd := c.hx_odd (nextIdxW31 c.hm j)
      have hx_ne : c.x (nextIdxW31 c.hm j) ≠ 0 := by have := c.hx_ge3 (nextIdxW31 c.hm j); omega
      have hfac := congrArg (fun n => n.factorization 2) hs
      rw [Nat.factorization_mul (by positivity) hx_ne, Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by omega : ¬(2 ∣ c.x (nextIdxW31 c.hm j))), add_zero] at hfac
      have h80 : (3 ^ 4 - 1).factorization 2 = 4 := by
        rw [show (3 ^ 4 - 1 : ℕ) = 2 ^ 4 * 5 by decide,
          Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(2 ∣ 5)), add_zero]
      have hd4 : c.d j = 4 := by omega
      rw [hd4] at hs; norm_num at hs; omega
    have hv := he (nextIdxW31 c.hm j)
    rw [hx_eq] at hv
    have ha_nx : c.a (nextIdxW31 c.hm j) = 1 := by
      have h1 := c.ha_pos (nextIdxW31 c.hm j)
      have h2a : 2 ^ (c.a (nextIdxW31 c.hm j)) ∣ 6 := ⟨3 ^ (e (nextIdxW31 c.hm j)), hv⟩
      by_contra hne1
      have h4d : 4 ∣ 6 := dvd_trans (Nat.pow_dvd_pow 2 (by omega : 2 ≤ c.a (nextIdxW31 c.hm j))) h2a
      exact absurd h4d (by decide)
    rw [ha_nx] at hv
    have he_nx : e (nextIdxW31 c.hm j) = 1 := by
      have h3e : 3 ^ (e (nextIdxW31 c.hm j)) = 3 := by omega
      have hne0 : e (nextIdxW31 c.hm j) ≠ 0 := fun h0 => by rw [h0] at h3e; omega
      by_contra hne1
      have : 9 ≤ 3 ^ (e (nextIdxW31 c.hm j)) := calc 9 = 3 ^ 2 := by decide
        _ ≤ 3 ^ (e (nextIdxW31 c.hm j)) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    exact hne2 (nextIdxW31 c.hm j) (by omega)
  have hne6 : ∀ j : Fin m, c.a j + e j ≠ 6 := by
    intro j h6
    have hs := valley_q_step_w31 c j
    rw [hq j, ← pow_add, add_comm (e j) (c.a j), h6] at hs
    have hodd := c.hx_odd (nextIdxW31 c.hm j)
    have hx_ne : c.x (nextIdxW31 c.hm j) ≠ 0 := by have := c.hx_ge3 (nextIdxW31 c.hm j); omega
    have hfac := congrArg (fun n => n.factorization 2) hs
    rw [Nat.factorization_mul (by positivity) hx_ne, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by omega : ¬(2 ∣ c.x (nextIdxW31 c.hm j))), add_zero] at hfac
    have h728 : (3 ^ 6 - 1).factorization 2 = 3 := by
      rw [show (3 ^ 6 - 1 : ℕ) = 2 ^ 3 * 91 by decide,
        Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(2 ∣ 91)), add_zero]
    have hd3 : c.d j = 3 := by omega
    rw [hd3] at hs; norm_num at hs
    have hx91 : c.x (nextIdxW31 c.hm j) = 91 := by omega
    have hv := he (nextIdxW31 c.hm j)
    rw [hx91] at hv
    have h23 : 23 ∣ 2 ^ (c.a (nextIdxW31 c.hm j)) * 3 ^ (e (nextIdxW31 c.hm j)) := ⟨4, by omega⟩
    rcases (by norm_num : Nat.Prime 23).dvd_mul.mp h23 with h2 | h3
    · exact absurd ((by norm_num : Nat.Prime 23).dvd_of_dvd_pow h2) (by decide)
    · exact absurd ((by norm_num : Nat.Prime 23).dvd_of_dvd_pow h3) (by decide)
  have hne8 : ∀ j : Fin m, c.a j + e j ≠ 8 := by
    intro j h8
    have hs := valley_q_step_w31 c j
    rw [hq j, ← pow_add, add_comm (e j) (c.a j), h8] at hs
    have hodd := c.hx_odd (nextIdxW31 c.hm j)
    have hx_ne : c.x (nextIdxW31 c.hm j) ≠ 0 := by have := c.hx_ge3 (nextIdxW31 c.hm j); omega
    have hfac := congrArg (fun n => n.factorization 2) hs
    rw [Nat.factorization_mul (by positivity) hx_ne, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by omega : ¬(2 ∣ c.x (nextIdxW31 c.hm j))), add_zero] at hfac
    have h6560 : (3 ^ 8 - 1).factorization 2 = 5 := by
      rw [show (3 ^ 8 - 1 : ℕ) = 2 ^ 5 * 205 by decide,
        Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(2 ∣ 205)), add_zero]
    have hd5 : c.d j = 5 := by omega
    rw [hd5] at hs; norm_num at hs
    have hx205 : c.x (nextIdxW31 c.hm j) = 205 := by omega
    have hv := he (nextIdxW31 c.hm j)
    rw [hx205] at hv
    have h103 : 103 ∣ 2 ^ (c.a (nextIdxW31 c.hm j)) * 3 ^ (e (nextIdxW31 c.hm j)) := ⟨2, by omega⟩
    rcases (by norm_num : Nat.Prime 103).dvd_mul.mp h103 with h2 | h3
    · exact absurd ((by norm_num : Nat.Prime 103).dvd_of_dvd_pow h2) (by decide)
    · exact absurd ((by norm_num : Nat.Prime 103).dvd_of_dvd_pow h3) (by decide)
  -- Sum 8 * d_j ≤ 3 * (a_j + e_j) and 3 * e_{next j} ≤ d_j over Fin m ⇒ 7 * B ≤ 3 * K!
  have h8B : 8 * circuitSumDW31 c ≤ 3 * circuitSumAW31 c + 3 * (∑ j : Fin m, e j) := by
    have hsum := Finset.sum_le_sum (s := Finset.univ)
      (fun j _ => (smooth_step_bounds_w31 c j (e j) (hq j) (hne2 j) (hne4 j) (hne6 j) (hne8 j)).1)
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, mul_add] at hsum
    exact hsum
  have h3E : 3 * (∑ j : Fin m, e j) ≤ circuitSumDW31 c := by
    have hsum := Finset.sum_le_sum (s := Finset.univ)
      (fun j _ => (smooth_step_bounds_w31 c j (e j) (hq j) (hne2 j) (hne4 j) (hne6 j) (hne8 j)).2
        (e (nextIdxW31 c.hm j)) (hq (nextIdxW31 c.hm j)))
    rw [← Finset.mul_sum] at hsum
    have hperm : ∑ j : Fin m, e (nextIdxW31 c.hm j) = ∑ j : Fin m, e j :=
      Fintype.sum_bijective (nextIdxW31 c.hm) (nextIdx_bijective_w31 c.hm) _ _ (fun _ => rfl)
    rw [hperm] at hsum; exact hsum
  exact seven_B_le_three_K_contradiction_w31 c (by omega)

-- ============================================================================
-- §4. MONUMENTAL `0`-Census ZERO-EXCEPTION ALL-`m`, ALL-`K`, ALL-PRIME
--     `{2, 3, p}`-Smooth (`p^2 ∤ x_j + 1`) Valley Exclusion for EVERY Prime
--     `p ≡ 5 (mod 8)` AND EVERY Prime `p ≡ 7 (mod 8)` (`[LM2]` + Extension!)
-- ============================================================================

private lemma prime_not_dvd_two_three_p_w31 {q p a e ε : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    (hp : p.Prime) (hne : q ≠ p) : ¬(q ∣ 2 ^ a * 3 ^ e * p ^ ε) := by
  intro hd
  rcases hq.dvd_mul.mp hd with h23 | hpε
  · rcases hq.dvd_mul.mp h23 with h2 | h3
    · have := Nat.le_of_dvd (by decide) (hq.dvd_of_dvd_pow h2); omega
    · have := Nat.le_of_dvd (by decide) (hq.dvd_of_dvd_pow h3); omega
  · exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hpε))

/-- **`[LM2A]` ODD-MULTIPLICITY NON-PERSISTENCE (`∀ p` prime with `p ≡ 5, 7 mod 8`)**:
If `q_j = 3^{e_j} · p^{f_j}` with `f_j` odd, then `d_j ∈ {1, 2}` (exact parity law!) AND
`¬(p ∣ c.x (next j) + 1)`! -/
private lemma odd_multiplicity_non_persistence_w31 {m : ℕ} (c : MCircuitW31 m) (j : Fin m)
    {p e f : ℕ} (hp : p.Prime) (hp57 : p % 8 = 5 ∨ p % 8 = 7) (hf_odd : f % 2 = 1)
    (hqj : valleyQuotW31 c j = 3 ^ e * p ^ f) :
    (c.d j = 1 ∨ c.d j = 2) ∧
    (p % 8 = 5 → (c.a j + e) % 2 = 1 → c.d j = 1) ∧
    (p % 8 = 5 → (c.a j + e) % 2 = 0 → c.d j = 2) ∧
    (p % 8 = 7 → (c.a j + e) % 2 = 1 → c.d j = 2) ∧
    (p % 8 = 7 → (c.a j + e) % 2 = 0 → c.d j = 1) ∧
    ¬(p ∣ c.x (nextIdxW31 c.hm j) + 1) := by
  set n := c.a j + e
  have hn1 : 1 ≤ n := by have := c.ha_pos j; omega
  have hp5 : 5 ≤ p := by
    have hge2 := hp.two_le; omega
  have hst : 3 ^ n * p ^ f - 1 = 2 ^ (c.d j) * c.x (nextIdxW31 c.hm j) := by
    have hs := valley_q_step_w31 c j
    rw [hqj] at hs
    have hmul : 3 ^ e * p ^ f * 3 ^ (c.a j) = 3 ^ n * p ^ f := by
      dsimp only [n]; rw [pow_add]; ring
    rwa [hmul] at hs
  have h3_mod8 : 3 ^ n % 8 = if n % 2 = 0 then 1 else 3 := by
    induction n with
    | zero => decide
    | succ k ih =>
      rw [pow_succ, Nat.mul_mod, ih]
      by_cases hk : k % 2 = 0
      · simp [hk, show (k + 1) % 2 ≠ 0 by omega]
      · simp [hk, show (k + 1) % 2 = 0 by omega]
  have hp_mod8 : p ^ f % 8 = p % 8 := by
    obtain ⟨k, hk⟩ : ∃ k, f = 2 * k + 1 := ⟨f / 2, by omega⟩
    rw [hk, pow_succ, pow_mul]
    have hsq : p ^ 2 % 8 = 1 := by
      rw [sq, Nat.mul_mod]
      rcases hp57 with h5 | h7
      · simp [h5]
      · simp [h7]
    have hpow : ∀ t : ℕ, (p ^ 2) ^ t % 8 = 1 := by
      intro t
      induction t with
      | zero => simp
      | succ r ih => rw [pow_succ, Nat.mul_mod, ih, hsq]
    rw [Nat.mul_mod, hpow k]; omega
  have h1 : 1 ≤ 3 ^ n * p ^ f := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by positivity))
  have hmod_lhs : (3 ^ n * p ^ f - 1) % 8 =
      if p % 8 = 5 then (if n % 2 = 1 then 6 else 4)
      else (if n % 2 = 1 then 4 else 6) := by
    have hmul_m : (3 ^ n * p ^ f) % 8 = ((3 ^ n % 8) * (p ^ f % 8)) % 8 := Nat.mul_mod _ _ 8
    rw [h3_mod8, hp_mod8] at hmul_m
    rcases hp57 with h5 | h7
    · by_cases hno : n % 2 = 1 <;>
        simp [h5, hno, show (n % 2 = 0) ↔ ¬(n % 2 = 1) by omega] at hmul_m ⊢ <;> omega
    · by_cases hno : n % 2 = 1 <;>
        simp [h7, hno, show (n % 2 = 0) ↔ ¬(n % 2 = 1) by omega] at hmul_m ⊢ <;> omega
  have hodd_x := c.hx_odd (nextIdxW31 c.hm j)
  have hd_of_mod : ∀ (r : ℕ), (3 ^ n * p ^ f - 1) % 8 = r → (r = 6 → c.d j = 1) ∧ (r = 4 → c.d j = 2) := by
    intro r hr
    rw [hst] at hr
    constructor
    · intro hr6
      subst hr6
      have h2d : 2 ∣ 2 ^ (c.d j) * c.x (nextIdxW31 c.hm j) := by omega
      have h4nd : ¬(4 ∣ 2 ^ (c.d j) * c.x (nextIdxW31 c.hm j)) := by omega
      by_contra hne1
      have hge2 : 2 ≤ c.d j := by have := c.hd_pos j; omega
      exact h4nd (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hge2) _)
    · intro hr4
      subst hr4
      have h4d : 4 ∣ 2 ^ (c.d j) * c.x (nextIdxW31 c.hm j) := by omega
      have h8nd : ¬(8 ∣ 2 ^ (c.d j) * c.x (nextIdxW31 c.hm j)) := by omega
      have hge2 : 2 ≤ c.d j := by
        by_contra hlt2
        have hd1 : c.d j = 1 := by have := c.hd_pos j; omega
        rw [hd1, pow_one] at h4d; omega
      have hlt3 : c.d j < 3 := by
        by_contra hge3
        exact h8nd (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega : 3 ≤ c.d j)) _)
      omega
  have h5_o : p % 8 = 5 → n % 2 = 1 → c.d j = 1 := fun h5 hno =>
    (hd_of_mod 6 (by rw [hmod_lhs]; simp [h5, hno])).1 rfl
  have h5_e : p % 8 = 5 → n % 2 = 0 → c.d j = 2 := fun h5 hne =>
    (hd_of_mod 4 (by rw [hmod_lhs]; simp [h5, show n % 2 ≠ 1 by omega])).2 rfl
  have h7_o : p % 8 = 7 → n % 2 = 1 → c.d j = 2 := fun h7 hno =>
    (hd_of_mod 4 (by rw [hmod_lhs]; simp [h7, hno])).2 rfl
  have h7_e : p % 8 = 7 → n % 2 = 0 → c.d j = 1 := fun h7 hne =>
    (hd_of_mod 6 (by rw [hmod_lhs]; simp [h7, show n % 2 ≠ 1 by omega])).1 rfl
  have hd12 : c.d j = 1 ∨ c.d j = 2 := by
    rcases hp57 with h5 | h7 <;> by_cases hno : n % 2 = 1
    · exact Or.inl (h5_o h5 hno)
    · exact Or.inr (h5_e h5 (by omega))
    · exact Or.inr (h7_o h7 hno)
    · exact Or.inl (h7_e h7 (by omega))
  have hp_nd_nx : ¬(p ∣ c.x (nextIdxW31 c.hm j) + 1) := by
    intro hpd
    have hmul : 2 ^ (c.d j) * (c.x (nextIdxW31 c.hm j) + 1) = 3 ^ n * p ^ f + (2 ^ (c.d j) - 1) := by
      have h21 : 1 ≤ 2 ^ (c.d j) := Nat.one_le_pow _ _ (by decide)
      rw [mul_add, mul_one, ← hst]; omega
    have hpL : p ∣ 2 ^ (c.d j) * (c.x (nextIdxW31 c.hm j) + 1) := dvd_mul_of_dvd_right hpd _
    have hpR1 : p ∣ 3 ^ n * p ^ f := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _
    rw [hmul] at hpL
    have hp_2d : p ∣ 2 ^ (c.d j) - 1 := (Nat.dvd_add_right hpR1).mp hpL
    rcases hd12 with hd1 | hd2
    · rw [hd1] at hp_2d; have := Nat.le_of_dvd (by decide) hp_2d; omega
    · rw [hd2] at hp_2d; have := Nat.le_of_dvd (by decide) hp_2d; omega
  exact ⟨hd12, h5_o, h5_e, h7_o, h7_e, hp_nd_nx⟩

/-- **ELEMENTARY CATALAN-FOR-`{2, 3}` THEOREM (`0` Mihăilescu, `0` Baker — 100% Mod-8 & Mod-16/Mod-5!)**:
1. `2^t - 1 = 3^r` (`r ≥ 1`) `⇒ t = 2 ∧ r = 1`.
2. `2^t + 1 = 3^r` (`t ≥ 1`) `⇒ (t = 1 ∧ r = 1) ∨ (t = 3 ∧ r = 2)`.
3. `2^u - 1 = 3^r * p` (`r ≥ 1`, `p ≥ 5` prime) `↔ (u = 4 ∧ r = 1 ∧ p = 5) ∨ (u = 6 ∧ r = 2 ∧ p = 7)`! -/
private lemma elementary_catalan_two_three_prime_w31 :
    (∀ t r : ℕ, 1 ≤ r → 2 ^ t - 1 = 3 ^ r → t = 2 ∧ r = 1) ∧
    (∀ t r : ℕ, 1 ≤ t → 2 ^ t + 1 = 3 ^ r → (t = 1 ∧ r = 1) ∨ (t = 3 ∧ r = 2)) ∧
    (∀ u r p : ℕ, 1 ≤ r → p.Prime → 5 ≤ p →
      (2 ^ u - 1 = 3 ^ r * p ↔ (u = 4 ∧ r = 1 ∧ p = 5) ∨ (u = 6 ∧ r = 2 ∧ p = 7))) := by
  have hcat1 : ∀ t r : ℕ, 1 ≤ r → 2 ^ t - 1 = 3 ^ r → t = 2 ∧ r = 1 := by
    intro t r hr heq
    have h3_mod8 : ∀ k : ℕ, 3 ^ k % 8 = 1 ∨ 3 ^ k % 8 = 3 := by
      intro k; induction k with
      | zero => left; decide
      | succ k' ih => rcases ih with h1 | h3 <;> rw [pow_succ, Nat.mul_mod] <;> [right; left] <;> omega
    by_cases ht3 : 3 ≤ t
    · have h8d : 8 ∣ 2 ^ t := Nat.pow_dvd_pow 2 ht3
      have h1 : 8 ≤ 2 ^ t := Nat.le_of_dvd (by positivity) h8d
      have hmod7 : (2 ^ t - 1) % 8 = 7 := by omega
      rw [heq] at hmod7
      rcases h3_mod8 r with h1' | h3' <;> omega
    · have ht_cases : t = 0 ∨ t = 1 ∨ t = 2 := by omega
      rcases ht_cases with rfl | rfl | rfl
      · have : 3 ≤ 3 ^ r := calc 3 = 3 ^ 1 := (pow_one 3).symm
          _ ≤ 3 ^ r := Nat.pow_le_pow_right (by decide) hr
        omega
      · have : 3 ≤ 3 ^ r := calc 3 = 3 ^ 1 := (pow_one 3).symm
          _ ≤ 3 ^ r := Nat.pow_le_pow_right (by decide) hr
        omega
      · have hr1 : r = 1 := by
          by_contra hne1
          have : 9 ≤ 3 ^ r := calc 9 = 3 ^ 2 := by decide
            _ ≤ 3 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        exact ⟨rfl, hr1⟩
  have hcat2 : ∀ t r : ℕ, 1 ≤ t → 2 ^ t + 1 = 3 ^ r → (t = 1 ∧ r = 1) ∨ (t = 3 ∧ r = 2) := by
    intro t r ht heq
    have h3_mod16 : ∀ k : ℕ, 3 ^ k % 16 =
        if k % 4 = 0 then 1 else if k % 4 = 1 then 3 else if k % 4 = 2 then 9 else 11 := by
      intro k; induction k with
      | zero => decide
      | succ k' ih =>
        rw [pow_succ, Nat.mul_mod, ih]
        have hrem : k' % 4 = 0 ∨ k' % 4 = 1 ∨ k' % 4 = 2 ∨ k' % 4 = 3 := by omega
        rcases hrem with h0 | h1 | h2 | h3
        · simp [h0, show (k' + 1) % 4 = 1 by omega]
        · simp [h1, show (k' + 1) % 4 = 2 by omega]
        · simp [h2, show (k' + 1) % 4 = 3 by omega]
        · simp [h3, show (k' + 1) % 4 = 0 by omega]
    by_cases ht4 : 4 ≤ t
    · have h16d : 16 ∣ 2 ^ t := Nat.pow_dvd_pow 2 ht4
      have hmod1 : 3 ^ r % 16 = 1 := by rw [← heq]; omega
      have hm := h3_mod16 r
      have h4r : 4 ∣ r := by
        have hrem : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by omega
        rcases hrem with h0 | h1 | h2 | h3
        · omega
        · simp [h1] at hm; omega
        · simp [h2] at hm; omega
        · simp [h3] at hm; omega
      obtain ⟨k, rfl⟩ := h4r
      have h5d : 5 ∣ 3 ^ (4 * k) - 1 := by
        rw [pow_mul]
        have h81 : ∀ j : ℕ, 5 ∣ (3 ^ 4) ^ j - 1 := by
          intro j; induction j with
          | zero => simp
          | succ j' ih =>
            have h1 : 1 ≤ (3 ^ 4) ^ j' := Nat.one_le_pow _ _ (by decide)
            have hsp : (3 ^ 4) ^ (j' + 1) - 1 = ((3 ^ 4) ^ j' - 1) * 81 + 80 := by
              rw [pow_succ, show (3 ^ 4 : ℕ) = 81 by decide, Nat.sub_mul, one_mul]
              have : 81 ≤ 81 ^ j' * 81 := Nat.le_mul_of_pos_left 81 (by positivity)
              omega
            rw [hsp]; exact dvd_add (dvd_mul_of_dvd_left ih _) (by decide)
        exact h81 k
      have h5_2t : 5 ∣ 2 ^ t := by
        have h1 : 1 ≤ 3 ^ (4 * k) := Nat.one_le_pow _ _ (by decide)
        have : 2 ^ t = 3 ^ (4 * k) - 1 := by omega
        rwa [this]
      exact absurd ((by decide : Nat.Prime 5).dvd_of_dvd_pow h5_2t) (by decide)
    · have ht_cases : t = 1 ∨ t = 2 ∨ t = 3 := by omega
      rcases ht_cases with rfl | rfl | rfl
      · left; refine ⟨rfl, ?_⟩
        by_contra hne1
        by_cases hr0 : r = 0
        · subst hr0; omega
        · have : 9 ≤ 3 ^ r := calc 9 = 3 ^ 2 := by decide
            _ ≤ 3 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
          omega
      · exfalso
        by_cases hr1 : r ≤ 1
        · have : r = 0 ∨ r = 1 := by omega
          rcases this with rfl | rfl <;> omega
        · have : 9 ≤ 3 ^ r := calc 9 = 3 ^ 2 := by decide
            _ ≤ 3 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
          omega
      · right; refine ⟨rfl, ?_⟩
        by_contra hne2
        by_cases hr1 : r ≤ 1
        · have : r = 0 ∨ r = 1 := by omega
          rcases this with rfl | rfl <;> omega
        · have : 27 ≤ 3 ^ r := calc 27 = 3 ^ 3 := by decide
            _ ≤ 3 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
          omega
  refine ⟨hcat1, hcat2, ?_⟩
  intro u r p hr hp hp5
  constructor
  · intro heq
    have h3d : 3 ∣ 2 ^ u - 1 := by
      rw [heq]; exact dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
    have hu_ev : 2 ∣ u := by
      have h3mod : ∀ k : ℕ, 2 ^ k % 3 = if k % 2 = 0 then 1 else 2 := by
        intro k; induction k with
        | zero => simp
        | succ k' ih =>
          rw [pow_succ, Nat.mul_mod, ih]
          by_cases hk : k' % 2 = 0
          · simp [hk, show (k' + 1) % 2 ≠ 0 by omega]
          · simp [hk, show (k' + 1) % 2 = 0 by omega]
      have hm := h3mod u
      have h1 : 1 ≤ 2 ^ u := Nat.one_le_pow _ _ (by decide)
      by_contra hodd; simp [show u % 2 ≠ 0 by omega] at hm; omega
    obtain ⟨t, rfl⟩ := hu_ev
    have ht1 : 1 ≤ t := by
      by_contra h0; have : t = 0 := by omega
      subst this; simp at heq
      have : 15 ≤ 3 ^ r * p := by
        have : 3 ≤ 3 ^ r := calc 3 = 3 ^ 1 := (pow_one 3).symm
          _ ≤ 3 ^ r := Nat.pow_le_pow_right (by decide) hr
        nlinarith
      omega
    have hfac : (2 ^ t - 1) * (2 ^ t + 1) = 3 ^ r * p := by
      have h1 : 1 ≤ 2 ^ t := Nat.one_le_pow _ _ (by decide)
      have h2 : 2 ^ (2 * t) = 2 ^ t * 2 ^ t := by rw [two_mul, pow_add]
      have h3 : (2 ^ t - 1) * (2 ^ t + 1) = 2 ^ t * 2 ^ t - 1 := by
        rw [Nat.sub_mul, one_mul, mul_add, mul_one]
        have : 2 ^ t ≤ 2 ^ t * 2 ^ t := Nat.le_mul_of_pos_left _ (by omega)
        omega
      rw [h3, ← h2, heq]
    have hcop_2t : Nat.Coprime (2 ^ t - 1) (2 ^ t + 1) := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have h1 : 1 ≤ 2 ^ t := Nat.one_le_pow _ _ (by decide)
      have hg_dvd2 : Nat.gcd (2 ^ t - 1) (2 ^ t + 1) ∣ 2 := by
        have hd1 := Nat.gcd_dvd_left (2 ^ t - 1) (2 ^ t + 1)
        have hd2 := Nat.gcd_dvd_right (2 ^ t - 1) (2 ^ t + 1)
        have hsum : (2 ^ t - 1) + 2 = 2 ^ t + 1 := by omega
        exact (Nat.dvd_add_right hd1).mp (hsum.symm ▸ hd2)
      have hodd_m : (2 ^ t - 1) % 2 = 1 := by
        have : 2 ∣ 2 ^ t := dvd_pow_self 2 (by omega)
        omega
      have hg_odd : Nat.gcd (2 ^ t - 1) (2 ^ t + 1) % 2 = 1 := by
        by_contra hev
        have h2d : 2 ∣ 2 ^ t - 1 := dvd_trans (by omega : 2 ∣ Nat.gcd (2 ^ t - 1) (2 ^ t + 1))
          (Nat.gcd_dvd_left _ _)
        omega
      have hle2 := Nat.le_of_dvd (by decide) hg_dvd2
      omega
    have hcop_3p : Nat.Coprime (3 ^ r) p :=
      ((Nat.prime_three.coprime_iff_not_dvd.mpr (fun h => by
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h; omega))).pow_left r
    have h3_split : 3 ^ r ∣ 2 ^ t - 1 ∨ 3 ^ r ∣ 2 ^ t + 1 := by
      have h3d_prod : 3 ∣ (2 ^ t - 1) * (2 ^ t + 1) := by
        rw [hfac]; exact dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
      rcases Nat.prime_three.dvd_mul.mp h3d_prod with h3L | h3R
      · left
        have hcop_R : Nat.Coprime (3 ^ r) (2 ^ t + 1) :=
          (Nat.prime_three.coprime_iff_not_dvd.mpr (fun h3R => by
            have := Nat.dvd_gcd h3L h3R; rw [hcop_2t.gcd_eq_one] at this; omega)).pow_left r
        exact hcop_R.dvd_of_dvd_mul_right ⟨p, hfac⟩
      · right
        have hcop_L : Nat.Coprime (3 ^ r) (2 ^ t - 1) :=
          (Nat.prime_three.coprime_iff_not_dvd.mpr (fun h3L => by
            have := Nat.dvd_gcd h3L h3R; rw [hcop_2t.gcd_eq_one] at this; omega)).pow_left r
        exact hcop_L.dvd_of_dvd_mul_left ⟨p, hfac⟩
    have hp_split : p ∣ 2 ^ t - 1 ∨ p ∣ 2 ^ t + 1 :=
      hp.dvd_mul.mp (hfac.symm ▸ dvd_mul_left p (3 ^ r))
    rcases h3_split with h3L | h3R <;> rcases hp_split with hpL | hpR
    · -- Both divide 2^t - 1 ⇒ 3^r * p ∣ 2^t - 1 ⇒ 2^t + 1 = 1, impossible!
      have hprod_L : 3 ^ r * p ∣ 2 ^ t - 1 := hcop_3p.mul_dvd_of_dvd_of_dvd h3L hpL
      have hle := Nat.le_of_dvd (by have : 2 ≤ 2 ^ t := calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) ht1; omega) hprod_L
      have : 2 ^ t - 1 < (2 ^ t - 1) * (2 ^ t + 1) := by
        have h1 : 1 ≤ 2 ^ t - 1 := by
          have : 2 ≤ 2 ^ t := calc 2 = 2 ^ 1 := (pow_one 2).symm
            _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) ht1
          omega
        have h2 : 3 ≤ 2 ^ t + 1 := by
          have : 2 ≤ 2 ^ t := calc 2 = 2 ^ 1 := (pow_one 2).symm
            _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) ht1
          omega
        nlinarith
      omega
    · -- 3^r ∣ 2^t - 1 and p ∣ 2^t + 1 ⇒ 2^t - 1 = 3^r and 2^t + 1 = p!
      obtain ⟨a, ha⟩ := h3L
      obtain ⟨b, hb⟩ := hpR
      have hab : a * b = 1 := by
        have : (3 ^ r * p) * (a * b) = (3 ^ r * p) * 1 := by
          calc (3 ^ r * p) * (a * b) = (3 ^ r * a) * (p * b) := by ring
            _ = (2 ^ t - 1) * (2 ^ t + 1) := by rw [← ha, ← hb]
            _ = 3 ^ r * p := hfac
            _ = (3 ^ r * p) * 1 := (mul_one _).symm
        exact Nat.mul_left_cancel (Nat.mul_pos (by positivity) (by omega)) this
      have ha1 : a = 1 := Nat.eq_one_of_mul_eq_one_right hab
      have hb1 : b = 1 := Nat.eq_one_of_mul_eq_one_left hab
      rw [ha1, mul_one] at ha; rw [hb1, mul_one] at hb
      obtain ⟨rfl, rfl⟩ := hcat1 t r hr ha
      left; exact ⟨rfl, rfl, by omega⟩
    · -- 3^r ∣ 2^t + 1 and p ∣ 2^t - 1 ⇒ 2^t + 1 = 3^r and 2^t - 1 = p!
      obtain ⟨a, ha⟩ := h3R
      obtain ⟨b, hb⟩ := hpL
      have hab : a * b = 1 := by
        have : (3 ^ r * p) * (a * b) = (3 ^ r * p) * 1 := by
          calc (3 ^ r * p) * (a * b) = (p * b) * (3 ^ r * a) := by ring
            _ = (2 ^ t - 1) * (2 ^ t + 1) := by rw [← hb, ← ha]
            _ = 3 ^ r * p := hfac
            _ = (3 ^ r * p) * 1 := (mul_one _).symm
        exact Nat.mul_left_cancel (Nat.mul_pos (by positivity) (by omega)) this
      have ha1 : a = 1 := Nat.eq_one_of_mul_eq_one_right hab
      have hb1 : b = 1 := Nat.eq_one_of_mul_eq_one_left hab
      rw [ha1, mul_one] at ha; rw [hb1, mul_one] at hb
      rcases hcat2 t r ht1 ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · right; exact ⟨rfl, rfl, by omega⟩
    · -- Both divide 2^t + 1 ⇒ 3^r * p ∣ 2^t + 1 ⇒ 2^t - 1 = 1 ⇒ t = 1 ⇒ 3^r * p = 3, impossible!
      have hprod_R : 3 ^ r * p ∣ 2 ^ t + 1 := hcop_3p.mul_dvd_of_dvd_of_dvd h3R hpR
      have hle : 3 ^ r * p ≤ 2 ^ t + 1 := Nat.le_of_dvd (by positivity) hprod_R
      have ht1_eq : t = 1 := by
        by_contra hne1
        have h3le : 3 ≤ 2 ^ t - 1 := by
          have : 4 ≤ 2 ^ t := calc 4 = 2 ^ 2 := by decide
            _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have := Nat.mul_le_mul_right (2 ^ t + 1) h3le
        omega
      subst ht1_eq
      have : 15 ≤ 3 ^ r * p := by
        have : 3 ≤ 3 ^ r := calc 3 = 3 ^ 1 := (pow_one 3).symm
          _ ≤ 3 ^ r := Nat.pow_le_pow_right (by decide) hr
        nlinarith
      omega
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> decide

/-- Pure-`ℕ` pair-accounting inequality for ALL odd `s ≥ 19`:
`33 + 8 * v_2(s - 1) ≤ 3 * s`! -/
private lemma pair_accounting_mersenne_bound_w31 {s : ℕ} (hs19 : 19 ≤ s) (hs_odd : s % 2 = 1) :
    33 + 8 * (s - 1).factorization 2 ≤ 3 * s := by
  set k := (s - 1).factorization 2
  have h2k_dvd : 2 ^ k ∣ s - 1 := Nat.ordProj_dvd (s - 1) 2
  have h2k_le : 2 ^ k ≤ s - 1 := Nat.le_of_dvd (by omega) h2k_dvd
  by_cases hk3 : k ≤ 3
  · omega
  · by_cases hk4 : k = 4
    · rw [hk4] at h2k_dvd ⊢
      have h16d : 16 ∣ s - 1 := h2k_dvd
      omega
    · have hk5 : 5 ≤ k := by omega
      have hpow : ∀ j : ℕ, 5 ≤ j → 30 + 8 * j ≤ 3 * 2 ^ j := by
        intro j hj
        induction j with
        | zero => omega
        | succ j' ih =>
          by_cases hj5 : j' < 5
          · have : j' = 4 := by omega
            subst this; decide
          · have hih := ih (by omega)
            have h2j : 32 ≤ 2 ^ j' := calc 32 = 2 ^ 5 := by decide
              _ ≤ 2 ^ j' := Nat.pow_le_pow_right (by decide) (by omega)
            rw [pow_succ]; omega
      have := hpow k hk5; omega

/-- Helper: if `2 ∣ s` and `4 ≤ s`, then `2^s - 1` is NOT prime (`3 ∣ 2^s - 1` and `3 < 2^s - 1`). -/
private lemma two_pow_sub_one_not_prime_of_even_w31 {s : ℕ} (hs4 : 4 ≤ s) (hsev : 2 ∣ s) :
    ¬(2 ^ s - 1).Prime := by
  intro hp
  have h3d : 3 ∣ 2 ^ s - 1 := by have := two_pow_sub_one_dvd_of_dvd_w31 hsev; simpa using this
  have h16 : 16 ≤ 2 ^ s := calc 16 = 2 ^ 4 := by decide
    _ ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs4
  have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3d
  omega

/-- **HEADLINE THEOREM 3 — COMPLETE ZERO-EXCEPTION ALL-`m`, ALL-`K`, ALL-PRIME
`{2, 3, p}`-SMOOTH (`p^2 ∤ x_j + 1`) VALLEY EXCLUSION FOR *EVERY* PRIME `p ≡ 5 (mod 8)`
AND *EVERY* PRIME `p ≡ 7 (mod 8)` (`[LM2]` + PAIR-ACCOUNTING EXTENSION, ZERO CENSUS!)**:
1. **`[LM2A]` Odd-Multiplicity Non-Persistence**: for every prime `p ≡ 5, 7 (mod 8)`, odd `f_j`
   forces `d_j ∈ {1, 2}` and `¬(p ∣ x_{j+1} + 1)`, killing all-odd-`f_j` `m`-circuits AND
   unconditionally forcing `2 ∣ f` on `1`-circuits!
2. **Elementary Catalan-for-`{2, 3}` Theorem**: `2^u - 1 = 3^r * p` (`r ≥ 1, p ≥ 5` prime)
   `↔ (u = 4, r = 1, p = 5) ∨ (u = 6, r = 2, p = 7)`.
3. **ZERO-EXCEPTION ALL-PRIME `{2, 3, p}`-Smooth (`ε_j ≤ 1`) Valley Kill**:
   For **EVERY** prime `p` with `p % 8 = 5 ∨ p % 8 = 7` and **EVERY** `m ≥ 1`, NO nontrivial
   positive integer `3x + 1` `m`-circuit can satisfy
   `∀ j : Fin m, ∃ e ε : ℕ, ε ≤ 1 ∧ c.x j + 1 = 2 ^ (c.a j) * 3 ^ e * p ^ ε`! -/
theorem universal_zero_census_all_prime_five_seven_mod8_smooth_valley_exclusion :
    -- (1) [LM2A] Odd-Multiplicity Non-Persistence + all-odd kill + 1-circuit even-f law
    (∀ {m : ℕ} (c : MCircuitW31 m) (j : Fin m) {p e f : ℕ},
      p.Prime → (p % 8 = 5 ∨ p % 8 = 7) → f % 2 = 1 →
      valleyQuotW31 c j = 3 ^ e * p ^ f →
      (c.d j = 1 ∨ c.d j = 2) ∧ ¬(p ∣ c.x (nextIdxW31 c.hm j) + 1)) ∧
    (∀ {m : ℕ} (c : MCircuitW31 m) {p : ℕ}, p.Prime → (p % 8 = 5 ∨ p % 8 = 7) →
      ¬(∀ j : Fin m, ∃ e f : ℕ, f % 2 = 1 ∧ c.x j + 1 = 2 ^ (c.a j) * 3 ^ e * p ^ f)) ∧
    (∀ (c : MCircuitW31 1) {p e f : ℕ}, p.Prime → (p % 8 = 5 ∨ p % 8 = 7) →
      c.x 0 + 1 = 2 ^ (c.a 0) * 3 ^ e * p ^ f → 2 ∣ f) ∧
    -- (2) Elementary Catalan-for-{2, 3} Theorem
    (∀ u r p : ℕ, 1 ≤ r → p.Prime → 5 ≤ p →
      (2 ^ u - 1 = 3 ^ r * p ↔ (u = 4 ∧ r = 1 ∧ p = 5) ∨ (u = 6 ∧ r = 2 ∧ p = 7))) ∧
    -- (3) COMPLETE ZERO-EXCEPTION ALL-m, ALL-K, ALL-PRIME {2, 3, p}-Smooth (p^2 ∤ x_j+1) KILL
    --     for EVERY prime p ≡ 5 (mod 8) AND EVERY prime p ≡ 7 (mod 8)!
    (∀ {m : ℕ} (c : MCircuitW31 m) {p : ℕ}, p.Prime → (p % 8 = 5 ∨ p % 8 = 7) →
      ¬(∀ j : Fin m, ∃ e ε : ℕ, ε ≤ 1 ∧ c.x j + 1 = 2 ^ (c.a j) * 3 ^ e * p ^ ε)) := by
  refine ⟨fun {_m} c j {_p _e _f} hp h57 hf hq =>
      ⟨(odd_multiplicity_non_persistence_w31 c j hp h57 hf hq).1,
       (odd_multiplicity_non_persistence_w31 c j hp h57 hf hq).2.2.2.2.2⟩,
    ?_, ?_, elementary_catalan_two_three_prime_w31.2.2, ?_⟩
  · -- All-odd-f_j kill!
    intro m c p hp h57 hall
    have h0 : Fin m := ⟨0, by have := c.hm; omega⟩
    obtain ⟨e0, f0, hf0, hx0⟩ := hall h0
    have hq0 : valleyQuotW31 c h0 = 3 ^ e0 * p ^ f0 := by
      have hv := valley_eq_w31 c h0; rw [hx0] at hv
      have hmul : 2 ^ (c.a h0) * (3 ^ e0 * p ^ f0) = 2 ^ (c.a h0) * valleyQuotW31 c h0 := by
        rw [← hv]; ring
      exact (Nat.mul_left_cancel (by positivity : 0 < 2 ^ (c.a h0)) hmul).symm
    have hnd := (odd_multiplicity_non_persistence_w31 c h0 hp h57 hf0 hq0).2.2.2.2.2
    obtain ⟨e1, f1, hf1, hx1⟩ := hall (nextIdxW31 c.hm h0)
    exact hnd (by rw [hx1]; exact dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _)
  · -- 1-circuit even-f law!
    intro c p e f hp h57 hx0
    by_contra hodd
    have hf_odd : f % 2 = 1 := by omega
    have hq0 : valleyQuotW31 c 0 = 3 ^ e * p ^ f := by
      have hv := valley_eq_w31 c 0; rw [hx0] at hv
      have hmul : 2 ^ (c.a 0) * (3 ^ e * p ^ f) = 2 ^ (c.a 0) * valleyQuotW31 c 0 := by
        rw [← hv]; ring
      exact (Nat.mul_left_cancel (by positivity : 0 < 2 ^ (c.a 0)) hmul).symm
    have hnd := (odd_multiplicity_non_persistence_w31 c 0 hp h57 hf_odd hq0).2.2.2.2.2
    have hnx : nextIdxW31 c.hm 0 = 0 := Subsingleton.elim _ _
    rw [hnx, hx0] at hnd
    exact hnd (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _)
  · -- COMPLETE ZERO-EXCEPTION ALL-PRIME {2, 3, p}-Smooth (ε_j ≤ 1) KILL (p ≡ 5, 7 mod 8)!
    intro m c p hp h57 hall
    have hp5 : 5 ≤ p := by have := hp.two_le; omega
    choose e ε hε1 hx_eq using hall
    have hq : ∀ j : Fin m, valleyQuotW31 c j = 3 ^ (e j) * p ^ (ε j) := by
      intro j
      have hv := valley_eq_w31 c j; rw [hx_eq j] at hv
      have hmul : 2 ^ (c.a j) * (3 ^ (e j) * p ^ (ε j)) = 2 ^ (c.a j) * valleyQuotW31 c j := by
        rw [← hv]; ring
      exact (Nat.mul_left_cancel (by positivity : 0 < 2 ^ (c.a j)) hmul).symm
    -- If all ε j = 0, killed immediately by Headline Theorem 2 ([LL2])!
    by_cases hno1 : ∀ j : Fin m, ε j = 0
    · exact universal_zero_census_two_three_smooth_all_valley_exclusion.2.2.2.2 c
        (fun j => ⟨e j, by rw [hx_eq j, hno1 j, pow_zero, mul_one]⟩)
    -- Otherwise, some j0 has ε j0 = 1!
    have hex1 : ∃ j0 : Fin m, ε j0 = 1 := by
      by_contra hno; apply hno1; intro j
      have := hε1 j; by_contra hne0; exact hno ⟨j, by omega⟩
    -- Helper: classify EVERY valley j with ε j = 1!
    have hclass_eps1 : ∀ j : Fin m, ε j = 1 →
        p % 8 = 7 ∧ c.a j = 1 ∧ e j = 0 ∧ c.d j = 2 ∧
        ε (nextIdxW31 c.hm j) = 0 ∧ e (nextIdxW31 c.hm j) = 1 ∧
        p + 1 = 2 ^ (c.a (nextIdxW31 c.hm j) + 2) ∧
        19 ≤ c.a (nextIdxW31 c.hm j) + 2 := by
      intro j hj1
      have hnp := odd_multiplicity_non_persistence_w31 c j hp h57 (by omega) (hq j)
      have hd12 := hnp.1
      have hp_nd_nx := hnp.2.2.2.2.2
      have hε_nx : ε (nextIdxW31 c.hm j) = 0 := by
        by_contra hne0
        have he1 : ε (nextIdxW31 c.hm j) = 1 := by have := hε1 (nextIdxW31 c.hm j); omega
        exact hp_nd_nx (by rw [hx_eq (nextIdxW31 c.hm j), he1, pow_one]; exact dvd_mul_left p _)
      set j1 := nextIdxW31 c.hm j
      set a' := c.a j1
      set e' := e j1
      set n := c.a j + e j
      have hn1 : 1 ≤ n := by have := c.ha_pos j; omega
      have hst : 3 ^ n * p - 1 = 2 ^ (c.d j) * c.x j1 := by
        have hs := valley_q_step_w31 c j
        rw [hq j, hj1, pow_one] at hs
        have hmul : 3 ^ (e j) * p * 3 ^ (c.a j) = 3 ^ n * p := by dsimp only [n]; rw [pow_add]; ring
        rwa [hmul] at hs
      have hmain : 2 ^ (a' + c.d j) * 3 ^ e' = 3 ^ n * p + (2 ^ (c.d j) - 1) := by
        have hv1 := hx_eq j1
        rw [hε_nx, pow_zero, mul_one] at hv1
        have h1 : 1 ≤ 3 ^ n * p := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
        have h2 : 1 ≤ 2 ^ (c.d j) := Nat.one_le_pow _ _ (by decide)
        have hL : 2 ^ (c.d j) * (c.x j1 + 1) = 2 ^ (a' + c.d j) * 3 ^ e' := by
          rw [hv1, pow_add]; ring
        rw [← hL, mul_add, mul_one, ← hst]; omega
      -- Helper to kill x_{next j1} = 13 (p = 5) or x_{next j1} = 121 (p = 7)!
      have hkill_p5_n3 : p = 5 → c.a j1 + e j1 = 3 → False := by
        intro hp_eq hn3
        have hs1 := valley_q_step_w31 c j1
        rw [hq j1, hε_nx, pow_zero, mul_one, ← pow_add, add_comm (e j1) (c.a j1), hn3] at hs1
        have hodd := c.hx_odd (nextIdxW31 c.hm j1)
        have hd1 : c.d j1 = 1 := by
          have h26 : 3 ^ 3 - 1 = 26 := by decide
          rw [h26] at hs1
          by_contra hne1
          have h4d : 4 ∣ 26 := dvd_trans (Nat.pow_dvd_pow 2 (show 2 ≤ c.d j1 by have := c.hd_pos j1; omega))
            ⟨c.x (nextIdxW31 c.hm j1), hs1⟩
          exact absurd h4d (by decide)
        rw [hd1] at hs1; norm_num at hs1
        have hx13 : c.x (nextIdxW31 c.hm j1) = 13 := by omega
        have hv2 := hx_eq (nextIdxW31 c.hm j1)
        rw [hx13, hp_eq] at hv2
        have h7d : 7 ∣ 2 ^ (c.a (nextIdxW31 c.hm j1)) * 3 ^ (e (nextIdxW31 c.hm j1)) *
            5 ^ (ε (nextIdxW31 c.hm j1)) := ⟨2, by omega⟩
        exact prime_not_dvd_two_three_p_w31 (by norm_num) (by decide) (by norm_num) (by decide) h7d
      have hkill_p7_n5 : p = 7 → c.a j1 + e j1 = 5 → False := by
        intro hp_eq hn5
        have hs1 := valley_q_step_w31 c j1
        rw [hq j1, hε_nx, pow_zero, mul_one, ← pow_add, add_comm (e j1) (c.a j1), hn5] at hs1
        have hd1 : c.d j1 = 1 := by
          have h242 : 3 ^ 5 - 1 = 242 := by decide
          rw [h242] at hs1
          by_contra hne1
          have h4d : 4 ∣ 242 := dvd_trans (Nat.pow_dvd_pow 2 (show 2 ≤ c.d j1 by have := c.hd_pos j1; omega))
            ⟨c.x (nextIdxW31 c.hm j1), hs1⟩
          exact absurd h4d (by decide)
        rw [hd1] at hs1; norm_num at hs1
        have hx121 : c.x (nextIdxW31 c.hm j1) = 121 := by omega
        have hv2 := hx_eq (nextIdxW31 c.hm j1)
        rw [hx121, hp_eq] at hv2
        have h61d : 61 ∣ 2 ^ (c.a (nextIdxW31 c.hm j1)) * 3 ^ (e (nextIdxW31 c.hm j1)) *
            7 ^ (ε (nextIdxW31 c.hm j1)) := ⟨2, by omega⟩
        exact prime_not_dvd_two_three_p_w31 (by norm_num) (by decide) (by norm_num) (by decide) h61d
      rcases hd12 with hd1 | hd2
      · -- Case d_j = 1: 2^{a'+1} * 3^{e'} = 3^n * p + 1 ⇒ e' = 0, 2^{a'+1} - 1 = 3^n * p!
        exfalso
        rw [hd1] at hmain
        have he'0 : e' = 0 := by
          by_contra hne0
          have h3L : 3 ∣ 2 ^ (a' + 1) * 3 ^ e' := dvd_mul_of_dvd_right (dvd_pow_self 3 hne0) _
          have h3n : 3 ∣ 3 ^ n * p := dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
          rw [hmain] at h3L
          have : 3 ∣ 1 := (Nat.dvd_add_right h3n).mp h3L
          exact absurd this (by decide)
        rw [he'0, pow_zero, mul_one] at hmain
        have hcat := (elementary_catalan_two_three_prime_w31.2.2 (a' + 1) n p hn1 hp hp5).mp (by omega)
        rcases hcat with ⟨ha'4, _, hp5_eq⟩ | ⟨ha'6, _, hp7_eq⟩
        · exact hkill_p5_n3 hp5_eq (by dsimp only [a', e'] at ha'4 he'0; omega)
        · exact hkill_p7_n5 hp7_eq (by dsimp only [a', e'] at ha'6 he'0; omega)
      · -- Case d_j = 2: subcase n ≥ 2 vs n = 1!
        rw [hd2] at hmain
        by_cases hn2 : 2 ≤ n
        · exfalso
          have h3sp : 3 ^ n * p + (2 ^ 2 - 1) = 3 * (3 ^ (n - 1) * p + 1) := by
            have : 3 ^ n = 3 * 3 ^ (n - 1) := by
              conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
              ring
            rw [this]; norm_num; ring
          rw [h3sp] at hmain
          have he'1 : e' = 1 := by
            have h3L : 3 ∣ 2 ^ (a' + 2) * 3 ^ e' := ⟨3 ^ (n - 1) * p + 1, hmain⟩
            have he_pos : 1 ≤ e' := by
              by_contra h0; have : e' = 0 := by omega
              rw [this, pow_zero, mul_one] at h3L
              exact absurd (Nat.prime_three.dvd_of_dvd_pow h3L) (by decide)
            by_contra hne1
            have h9L : 9 ∣ 2 ^ (a' + 2) * 3 ^ e' :=
              dvd_mul_of_dvd_right (Nat.pow_dvd_pow 3 (by omega : 2 ≤ e')) _
            rw [hmain] at h9L
            have h3R : 3 ∣ 3 ^ (n - 1) * p + 1 := by
              obtain ⟨k, hk⟩ := h9L; exact ⟨k, by omega⟩
            have h3nm1 : 3 ∣ 3 ^ (n - 1) * p := dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
            have : 3 ∣ 1 := (Nat.dvd_add_right h3nm1).mp h3R
            exact absurd this (by decide)
          rw [he'1, pow_one] at hmain
          have h2eq : 2 ^ (a' + 2) - 1 = 3 ^ (n - 1) * p := by omega
          have hcat := (elementary_catalan_two_three_prime_w31.2.2 (a' + 2) (n - 1) p (by omega) hp hp5).mp h2eq
          rcases hcat with ⟨ha'4, _, hp5_eq⟩ | ⟨ha'6, _, hp7_eq⟩
          · exact hkill_p5_n3 hp5_eq (by dsimp only [a', e'] at ha'4 he'1; omega)
          · exact hkill_p7_n5 hp7_eq (by dsimp only [a', e'] at ha'6 he'1; omega)
        · -- Subcase d_j = 2 AND n = 1 (a_j = 1, e_j = 0)!
          have hn_eq1 : n = 1 := by omega
          have ha_eq1 : c.a j = 1 := by have := c.ha_pos j; omega
          have he_eq0 : e j = 0 := by omega
          have hp7 : p % 8 = 7 := by
            rcases h57 with h5 | h7
            · have hd1 := hnp.2.1 h5 (by dsimp only [n] at hn_eq1; omega)
              omega
            · exact h7
          have hxj : c.x j = 2 * p - 1 := by
            have hv := hx_eq j; rw [ha_eq1, he_eq0, hj1] at hv; norm_num at hv; omega
          have hp_mod3 : p % 3 = 1 := by
            have hnd3 := circuit_three_not_dvd_x_w31 c j
            have hp_ne3 : p ≠ 3 := by omega
            have hp_nd3 : ¬(3 ∣ p) := fun h => hp_ne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
            rw [hxj] at hnd3; omega
          rw [hn_eq1, pow_one] at hmain
          have hmain3 : 2 ^ (a' + 2) * 3 ^ e' = 3 * (p + 1) := by omega
          have he'1 : e' = 1 := by
            have h3L : 3 ∣ 2 ^ (a' + 2) * 3 ^ e' := ⟨p + 1, hmain3⟩
            have he_pos : 1 ≤ e' := by
              by_contra h0; have : e' = 0 := by omega
              rw [this, pow_zero, mul_one] at h3L
              exact absurd (Nat.prime_three.dvd_of_dvd_pow h3L) (by decide)
            by_contra hne1
            have h9L : 9 ∣ 2 ^ (a' + 2) * 3 ^ e' :=
              dvd_mul_of_dvd_right (Nat.pow_dvd_pow 3 (by omega : 2 ≤ e')) _
            rw [hmain3] at h9L
            obtain ⟨k, hk⟩ := h9L; omega
          rw [he'1, pow_one] at hmain3
          set s := a' + 2
          have hp_mers : p + 1 = 2 ^ s := by omega
          have hs3 : 3 ≤ s := by have := c.ha_pos j1; omega
          -- Rule out ALL 3 ≤ s ≤ 18 (non-prime 2^s-1 OR direct 1-step kill for s ∈ {3,5,7,13,17})!
          have hs19 : 19 ≤ s := by
            by_contra hlt19
            have hp_eq_mers : p = 2 ^ s - 1 := by omega
            have hs_mers : s = 3 ∨ s = 5 ∨ s = 7 ∨ s = 13 ∨ s = 17 := by
              have hsc : s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 10 ∨
                  s = 11 ∨ s = 12 ∨ s = 13 ∨ s = 14 ∨ s = 15 ∨ s = 16 ∨ s = 17 ∨ s = 18 := by omega
              have hp_s : (2 ^ s - 1).Prime := hp_eq_mers ▸ hp
              rcases hsc with h | h | h | h | h | h | h | h |
                h | h | h | h | h | h | h | h
              · exact Or.inl h
              · rw [h] at hp_s; exact absurd hp_s (two_pow_sub_one_not_prime_of_even_w31 (by decide) (by decide))
              · exact Or.inr (Or.inl h)
              · rw [h] at hp_s; exact absurd hp_s (two_pow_sub_one_not_prime_of_even_w31 (by decide) (by decide))
              · exact Or.inr (Or.inr (Or.inl h))
              · rw [h] at hp_s; exact absurd hp_s (two_pow_sub_one_not_prime_of_even_w31 (by decide) (by decide))
              · exfalso
                rw [h] at hp_s
                have h7d : 7 ∣ 2 ^ 9 - 1 := by decide
                have := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 7) hp_s).mp h7d
                norm_num at this
              · rw [h] at hp_s; exact absurd hp_s (two_pow_sub_one_not_prime_of_even_w31 (by decide) (by decide))
              · exfalso
                rw [h] at hp_s
                have h23d : 23 ∣ 2 ^ 11 - 1 := by decide
                have := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 23) hp_s).mp h23d
                norm_num at this
              · rw [h] at hp_s; exact absurd hp_s (two_pow_sub_one_not_prime_of_even_w31 (by decide) (by decide))
              · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
              · rw [h] at hp_s; exact absurd hp_s (two_pow_sub_one_not_prime_of_even_w31 (by decide) (by decide))
              · exfalso
                rw [h] at hp_s
                have h7d : 7 ∣ 2 ^ 15 - 1 := by decide
                have := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 7) hp_s).mp h7d
                norm_num at this
              · rw [h] at hp_s; exact absurd hp_s (two_pow_sub_one_not_prime_of_even_w31 (by decide) (by decide))
              · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
              · rw [h] at hp_s; exact absurd hp_s (two_pow_sub_one_not_prime_of_even_w31 (by decide) (by decide))
            -- Now kill each of the 5 small Mersenne primes s ∈ {3, 5, 7, 13, 17} via n_{j1} = s - 1!
            have hn_j1 : c.a j1 + e j1 = s - 1 := by dsimp only [s, a', e'] at he'1 ⊢; omega
            have hs1 := valley_q_step_w31 c j1
            rw [hq j1, hε_nx, pow_zero, mul_one, ← pow_add, add_comm (e j1) (c.a j1), hn_j1] at hs1
            have hodd2 := c.hx_odd (nextIdxW31 c.hm j1)
            have hx2_ne : c.x (nextIdxW31 c.hm j1) ≠ 0 := by have := c.hx_ge3 (nextIdxW31 c.hm j1); omega
            have hdj1_eq : c.d j1 = (3 ^ (s - 1) - 1).factorization 2 := by
              rw [hs1, Nat.factorization_mul (by positivity) hx2_ne, Finsupp.add_apply,
                Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
                Nat.factorization_eq_zero_of_not_dvd (by omega), add_zero]
            rcases hs_mers with hs3' | hs5' | hs7' | hs13' | hs17'
            · -- s = 3 (p = 7): n_{j1} = 2 ⇒ 2^{d} * x2 = 8 ⇒ x2 = 1 < 3!
              rw [hs3'] at hs1 hdj1_eq
              have hd3 : c.d j1 = 3 := by
                rw [hdj1_eq, two_adic_lte_three_pow_sub_one_w31 2 (by decide)]
                norm_num [Nat.Prime.factorization_self Nat.prime_two]
              rw [hd3] at hs1; norm_num at hs1
              have := c.hx_ge3 (nextIdxW31 c.hm j1); omega
            · -- s = 5 (p = 31): n_{j1} = 4 ⇒ x2 = 5 ⇒ x2 + 1 = 6 = 2*3 ⇒ n_{j2} = 2 ⇒ x3 = 1 < 3!
              rw [hs5'] at hs1 hdj1_eq hp_eq_mers
              have hd4 : c.d j1 = 4 := by
                rw [hdj1_eq, two_adic_lte_three_pow_sub_one_w31 4 (by decide)]
                have h4 : (4 : ℕ).factorization 2 = 2 := by
                  rw [show (4 : ℕ) = 2 ^ 2 by decide, Nat.Prime.factorization_pow Nat.prime_two,
                    Finsupp.single_eq_same]
                norm_num [h4]
              rw [hd4] at hs1; norm_num at hs1
              have hx2_5 : c.x (nextIdxW31 c.hm j1) = 5 := by omega
              set j2 := nextIdxW31 c.hm j1
              have hv2 := hx_eq j2; rw [hx2_5, hp_eq_mers] at hv2; norm_num at hv2
              have hε2 : ε j2 = 0 := by
                by_contra hne0; have h1 : ε j2 = 1 := by have := hε1 j2; omega
                rw [h1, pow_one] at hv2
                have : 31 ≤ 2 ^ (c.a j2) * 3 ^ (e j2) * 31 :=
                  Nat.le_mul_of_pos_left 31 (by positivity)
                omega
              rw [hε2, pow_zero, mul_one] at hv2
              have ha2 : c.a j2 = 1 := by
                have h1 := c.ha_pos j2
                have h2d : 2 ^ (c.a j2) ∣ 6 := ⟨3 ^ (e j2), hv2⟩
                by_contra hne1
                exact absurd (dvd_trans (Nat.pow_dvd_pow 2 (by omega : 2 ≤ c.a j2)) h2d) (by decide)
              rw [ha2] at hv2
              have he2 : e j2 = 1 := by
                have : 3 ^ (e j2) = 3 := by omega
                by_contra hne1
                by_cases h0 : e j2 = 0
                · rw [h0] at this; omega
                · have : 9 ≤ 3 ^ (e j2) := calc 9 = 3 ^ 2 := by decide
                    _ ≤ 3 ^ (e j2) := Nat.pow_le_pow_right (by decide) (by omega)
                  omega
              have hs2 := valley_q_step_w31 c j2
              rw [hq j2, hε2, pow_zero, mul_one, ha2, he2] at hs2; norm_num at hs2
              have hx3 := c.hx_ge3 (nextIdxW31 c.hm j2)
              have hdiv : c.x (nextIdxW31 c.hm j2) ∣ 8 := ⟨2 ^ (c.d j2), by rw [mul_comm]; exact hs2⟩
              have hle8 := Nat.le_of_dvd (by decide) hdiv
              have hodd3 := c.hx_odd (nextIdxW31 c.hm j2)
              have hne3 : c.x (nextIdxW31 c.hm j2) ≠ 3 := fun h => by rw [h] at hdiv; exact absurd hdiv (by decide)
              have hne5 : c.x (nextIdxW31 c.hm j2) ≠ 5 := fun h => by rw [h] at hdiv; exact absurd hdiv (by decide)
              have hne7 : c.x (nextIdxW31 c.hm j2) ≠ 7 := fun h => by rw [h] at hdiv; exact absurd hdiv (by decide)
              omega
            · -- s = 7 (p = 127): n_{j1} = 6 ⇒ x2 = 91, 92 = 4*23, 23 ∤ 2^a 3^e 127^ε!
              rw [hs7'] at hs1 hdj1_eq hp_eq_mers
              have hd3 : c.d j1 = 3 := by
                rw [hdj1_eq, two_adic_lte_three_pow_sub_one_w31 6 (by decide)]
                have h6 : (6 : ℕ).factorization 2 = 1 := by
                  rw [show (6 : ℕ) = 2 * 3 by decide, Nat.factorization_mul (by decide) (by decide),
                    Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_two,
                    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(2 ∣ 3)), add_zero]
                norm_num [h6]
              rw [hd3] at hs1; norm_num at hs1
              have hx2_91 : c.x (nextIdxW31 c.hm j1) = 91 := by omega
              have hv2 := hx_eq (nextIdxW31 c.hm j1); rw [hx2_91, hp_eq_mers] at hv2
              have h23d : 23 ∣ 2 ^ (c.a (nextIdxW31 c.hm j1)) * 3 ^ (e (nextIdxW31 c.hm j1)) *
                  (2 ^ 7 - 1) ^ (ε (nextIdxW31 c.hm j1)) := ⟨4, by omega⟩
              exact prime_not_dvd_two_three_p_w31 (by norm_num) (by decide) (hp_eq_mers ▸ hp) (by decide) h23d
            · -- s = 13 (p = 8191): n_{j1} = 12 ⇒ x2 = 33215, 33216 = 192 * 173, 173 ∤ 2^a 3^e 8191^ε!
              rw [hs13'] at hs1 hdj1_eq hp_eq_mers
              have hd4 : c.d j1 = 4 := by
                rw [hdj1_eq, two_adic_lte_three_pow_sub_one_w31 12 (by decide)]
                have h12 : (12 : ℕ).factorization 2 = 2 := by
                  rw [show (12 : ℕ) = 2 ^ 2 * 3 by decide, Nat.factorization_mul (by decide) (by decide),
                    Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
                    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(2 ∣ 3)), add_zero]
                norm_num [h12]
              rw [hd4] at hs1; norm_num at hs1
              have hx2_eq : c.x (nextIdxW31 c.hm j1) = 33215 := by omega
              have hv2 := hx_eq (nextIdxW31 c.hm j1); rw [hx2_eq, hp_eq_mers] at hv2
              have h173d : 173 ∣ 2 ^ (c.a (nextIdxW31 c.hm j1)) * 3 ^ (e (nextIdxW31 c.hm j1)) *
                  (2 ^ 13 - 1) ^ (ε (nextIdxW31 c.hm j1)) := ⟨192, by omega⟩
              exact prime_not_dvd_two_three_p_w31 (by norm_num) (by decide) (hp_eq_mers ▸ hp) (by decide) h173d
            · -- s = 17 (p = 131071): n_{j1} = 16 ⇒ x2 = 672605, 672606 = 11 * 61146, 11 ∤ 2^a 3^e 131071^ε!
              rw [hs17'] at hs1 hdj1_eq hp_eq_mers
              have hd6 : c.d j1 = 6 := by
                rw [hdj1_eq, two_adic_lte_three_pow_sub_one_w31 16 (by decide)]
                have h16 : (16 : ℕ).factorization 2 = 4 := by
                  rw [show (16 : ℕ) = 2 ^ 4 by decide, Nat.Prime.factorization_pow Nat.prime_two,
                    Finsupp.single_eq_same]
                norm_num [h16]
              rw [hd6] at hs1; norm_num at hs1
              have hx2_eq : c.x (nextIdxW31 c.hm j1) = 672605 := by omega
              have hv2 := hx_eq (nextIdxW31 c.hm j1); rw [hx2_eq, hp_eq_mers] at hv2
              have h11d : 11 ∣ 2 ^ (c.a (nextIdxW31 c.hm j1)) * 3 ^ (e (nextIdxW31 c.hm j1)) *
                  (2 ^ 17 - 1) ^ (ε (nextIdxW31 c.hm j1)) := ⟨61146, by omega⟩
              exact prime_not_dvd_two_three_p_w31 (by norm_num) (by decide) (hp_eq_mers ▸ hp) (by decide) h11d
          exact ⟨hp7, ha_eq1, he_eq0, hd2, hε_nx, he'1, hp_mers, hs19⟩
    -- Extract the UNIQUE Mersenne exponent s ≥ 19 from j0!
    obtain ⟨j0, hj0⟩ := hex1
    obtain ⟨_, _, _, _, _, _, hp_mers0, hs0_19⟩ := hclass_eps1 j0 hj0
    set s := c.a (nextIdxW31 c.hm j0) + 2
    have hs_odd : s % 2 = 1 := by
      by_contra hev
      exact two_pow_sub_one_not_prime_of_even_w31 (by omega : 4 ≤ s) (by omega)
        (by rw [show 2 ^ s - 1 = p by omega]; exact hp)
    have hp_gt103 : 103 < p := by
      have : 2 ^ 19 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs0_19
      norm_num at this; omega
    -- Every ε i = 0 valley has n_i ∉ {2, 4, 6, 8}, hence 8 * d_i ≤ 3 * (a_i + e_i) AND 3 * e_{next i} ≤ d_i!
    have heps0_bounds : ∀ i : Fin m, ε i = 0 →
        8 * c.d i ≤ 3 * (c.a i + e i) ∧ 3 * e (nextIdxW31 c.hm i) ≤ c.d i := by
      intro i hi0
      have hqi : valleyQuotW31 c i = 3 ^ (e i) := by rw [hq i, hi0, pow_zero, mul_one]
      have hne2 : c.a i + e i ≠ 2 := by
        intro h2
        have hs := valley_q_step_w31 c i
        rw [hqi, ← pow_add, add_comm (e i) (c.a i), h2] at hs
        norm_num at hs
        have hdiv : c.x (nextIdxW31 c.hm i) ∣ 8 := ⟨2 ^ (c.d i), by rw [mul_comm]; exact hs⟩
        have := Nat.le_of_dvd (by decide) hdiv
        have := c.hx_ge3 (nextIdxW31 c.hm i); have := c.hx_odd (nextIdxW31 c.hm i)
        have hne3 : c.x (nextIdxW31 c.hm i) ≠ 3 := fun h => by rw [h] at hdiv; exact absurd hdiv (by decide)
        have hne5 : c.x (nextIdxW31 c.hm i) ≠ 5 := fun h => by rw [h] at hdiv; exact absurd hdiv (by decide)
        have hne7 : c.x (nextIdxW31 c.hm i) ≠ 7 := fun h => by rw [h] at hdiv; exact absurd hdiv (by decide)
        omega
      have hne4 : c.a i + e i ≠ 4 := by
        intro h4
        have hs := valley_q_step_w31 c i
        rw [hqi, ← pow_add, add_comm (e i) (c.a i), h4] at hs
        have hodd := c.hx_odd (nextIdxW31 c.hm i)
        have hx_ne : c.x (nextIdxW31 c.hm i) ≠ 0 := by have := c.hx_ge3 (nextIdxW31 c.hm i); omega
        have hfac := congrArg (fun n => n.factorization 2) hs
        rw [Nat.factorization_mul (by positivity) hx_ne, Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd (by omega : ¬(2 ∣ c.x (nextIdxW31 c.hm i))), add_zero] at hfac
        have h80 : (3 ^ 4 - 1).factorization 2 = 4 := by
          rw [show (3 ^ 4 - 1 : ℕ) = 2 ^ 4 * 5 by decide,
            Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
            Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(2 ∣ 5)), add_zero]
        have hd4 : c.d i = 4 := by omega
        rw [hd4] at hs; norm_num at hs
        have hx5 : c.x (nextIdxW31 c.hm i) = 5 := by omega
        set i1 := nextIdxW31 c.hm i
        have hv1 := hx_eq i1; rw [hx5] at hv1
        have hε1_0 : ε i1 = 0 := by
          by_contra hne0; have h1 : ε i1 = 1 := by have := hε1 i1; omega
          rw [h1, pow_one] at hv1
          have : p ≤ 2 ^ (c.a i1) * 3 ^ (e i1) * p := Nat.le_mul_of_pos_left p (by positivity)
          omega
        rw [hε1_0, pow_zero, mul_one] at hv1
        have ha1 : c.a i1 = 1 := by
          have h1 := c.ha_pos i1; have h2d : 2 ^ (c.a i1) ∣ 6 := ⟨3 ^ (e i1), hv1⟩
          by_contra hne1
          exact absurd (dvd_trans (Nat.pow_dvd_pow 2 (by omega : 2 ≤ c.a i1)) h2d) (by decide)
        rw [ha1] at hv1
        have he1 : e i1 = 1 := by
          have : 3 ^ (e i1) = 3 := by omega
          by_contra hne1
          by_cases h0 : e i1 = 0
          · rw [h0] at this; omega
          · have : 9 ≤ 3 ^ (e i1) := calc 9 = 3 ^ 2 := by decide
              _ ≤ 3 ^ (e i1) := Nat.pow_le_pow_right (by decide) (by omega)
            omega
        have hs1 := valley_q_step_w31 c i1
        rw [hq i1, hε1_0, pow_zero, mul_one, ha1, he1] at hs1; norm_num at hs1
        have hdiv : c.x (nextIdxW31 c.hm i1) ∣ 8 := ⟨2 ^ (c.d i1), by rw [mul_comm]; exact hs1⟩
        have := Nat.le_of_dvd (by decide) hdiv
        have := c.hx_ge3 (nextIdxW31 c.hm i1); have := c.hx_odd (nextIdxW31 c.hm i1)
        have hne3 : c.x (nextIdxW31 c.hm i1) ≠ 3 := fun h => by rw [h] at hdiv; exact absurd hdiv (by decide)
        have hne5 : c.x (nextIdxW31 c.hm i1) ≠ 5 := fun h => by rw [h] at hdiv; exact absurd hdiv (by decide)
        have hne7 : c.x (nextIdxW31 c.hm i1) ≠ 7 := fun h => by rw [h] at hdiv; exact absurd hdiv (by decide)
        omega
      have hne6 : c.a i + e i ≠ 6 := by
        intro h6
        have hs := valley_q_step_w31 c i
        rw [hqi, ← pow_add, add_comm (e i) (c.a i), h6] at hs
        have hodd := c.hx_odd (nextIdxW31 c.hm i)
        have hx_ne : c.x (nextIdxW31 c.hm i) ≠ 0 := by have := c.hx_ge3 (nextIdxW31 c.hm i); omega
        have hfac := congrArg (fun n => n.factorization 2) hs
        rw [Nat.factorization_mul (by positivity) hx_ne, Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd (by omega : ¬(2 ∣ c.x (nextIdxW31 c.hm i))), add_zero] at hfac
        have h728 : (3 ^ 6 - 1).factorization 2 = 3 := by
          rw [show (3 ^ 6 - 1 : ℕ) = 2 ^ 3 * 91 by decide,
            Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
            Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(2 ∣ 91)), add_zero]
        have hd3 : c.d i = 3 := by omega
        rw [hd3] at hs; norm_num at hs
        have hx91 : c.x (nextIdxW31 c.hm i) = 91 := by omega
        have hv1 := hx_eq (nextIdxW31 c.hm i); rw [hx91] at hv1
        have h23d : 23 ∣ 2 ^ (c.a (nextIdxW31 c.hm i)) * 3 ^ (e (nextIdxW31 c.hm i)) *
            p ^ (ε (nextIdxW31 c.hm i)) := ⟨4, by omega⟩
        exact prime_not_dvd_two_three_p_w31 (by norm_num) (by decide) hp (by omega) h23d
      have hne8 : c.a i + e i ≠ 8 := by
        intro h8
        have hs := valley_q_step_w31 c i
        rw [hqi, ← pow_add, add_comm (e i) (c.a i), h8] at hs
        have hodd := c.hx_odd (nextIdxW31 c.hm i)
        have hx_ne : c.x (nextIdxW31 c.hm i) ≠ 0 := by have := c.hx_ge3 (nextIdxW31 c.hm i); omega
        have hfac := congrArg (fun n => n.factorization 2) hs
        rw [Nat.factorization_mul (by positivity) hx_ne, Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd (by omega : ¬(2 ∣ c.x (nextIdxW31 c.hm i))), add_zero] at hfac
        have h6560 : (3 ^ 8 - 1).factorization 2 = 5 := by
          rw [show (3 ^ 8 - 1 : ℕ) = 2 ^ 5 * 205 by decide,
            Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
            Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(2 ∣ 205)), add_zero]
        have hd5 : c.d i = 5 := by omega
        rw [hd5] at hs; norm_num at hs
        have hx205 : c.x (nextIdxW31 c.hm i) = 205 := by omega
        have hv1 := hx_eq (nextIdxW31 c.hm i); rw [hx205] at hv1
        have h103d : 103 ∣ 2 ^ (c.a (nextIdxW31 c.hm i)) * 3 ^ (e (nextIdxW31 c.hm i)) *
            p ^ (ε (nextIdxW31 c.hm i)) := ⟨2, by omega⟩
        exact prime_not_dvd_two_three_p_w31 (by norm_num) (by decide) hp (by omega) h103d
      obtain ⟨h8d, h3e_if⟩ := smooth_step_bounds_w31 c i (e i) hqi hne2 hne4 hne6 hne8
      refine ⟨h8d, ?_⟩
      by_cases hnx0 : ε (nextIdxW31 c.hm i) = 0
      · exact h3e_if (e (nextIdxW31 c.hm i)) (by rw [hq (nextIdxW31 c.hm i), hnx0, pow_zero, mul_one])
      · have hnx1 : ε (nextIdxW31 c.hm i) = 1 := by have := hε1 (nextIdxW31 c.hm i); omega
        have he_nx0 := (hclass_eps1 (nextIdxW31 c.hm i) hnx1).2.2.1
        rw [he_nx0]; omega
    -- Pair-accounting partition Finset.univ = P ⊔ Q ⊔ R!
    set P := Finset.univ.filter (fun j : Fin m => ε j = 1)
    set Q := P.image (nextIdxW31 c.hm)
    set R := Finset.univ \ (P ∪ Q)
    have hdisj_PQ : Disjoint P Q := by
      rw [Finset.disjoint_left]
      intro x hxP hxQ
      obtain ⟨j, hjP, rfl⟩ := Finset.mem_image.mp hxQ
      have hj1 : ε j = 1 := (Finset.mem_filter.mp hjP).2
      have hnx0 := (hclass_eps1 j hj1).2.2.2.2.1
      have hx1 : ε (nextIdxW31 c.hm j) = 1 := (Finset.mem_filter.mp hxP).2
      omega
    have hpair_le : ∀ j ∈ P,
        (7 * c.d j + 3 * e (nextIdxW31 c.hm j)) +
          (7 * c.d (nextIdxW31 c.hm j) + 3 * e (nextIdxW31 c.hm (nextIdxW31 c.hm j))) ≤
        3 * (c.a j + e j) + 3 * (c.a (nextIdxW31 c.hm j) + e (nextIdxW31 c.hm j)) := by
      intro j hjP
      have hj1 : ε j = 1 := (Finset.mem_filter.mp hjP).2
      obtain ⟨_, haj, hej, hdj, hε_nx, he_nx, hp_mers, _⟩ := hclass_eps1 j hj1
      have hs_eq : c.a (nextIdxW31 c.hm j) + 2 = s := by
        have hpow : 2 ^ (c.a (nextIdxW31 c.hm j) + 2) = 2 ^ s := hp_mers.symm.trans hp_mers0
        exact Nat.pow_right_injective (by decide : 2 ≤ 2) hpow
      have hnx_n : c.a (nextIdxW31 c.hm j) + e (nextIdxW31 c.hm j) = s - 1 := by omega
      have hdj_nx : c.d (nextIdxW31 c.hm j) = 2 + (s - 1).factorization 2 := by
        have hs1 := valley_q_step_w31 c (nextIdxW31 c.hm j)
        rw [hq (nextIdxW31 c.hm j), hε_nx, pow_zero, mul_one, ← pow_add,
          add_comm (e (nextIdxW31 c.hm j)) (c.a (nextIdxW31 c.hm j)), hnx_n] at hs1
        have hodd2 := c.hx_odd (nextIdxW31 c.hm (nextIdxW31 c.hm j))
        have hx2_ne : c.x (nextIdxW31 c.hm (nextIdxW31 c.hm j)) ≠ 0 := by
          have := c.hx_ge3 (nextIdxW31 c.hm (nextIdxW31 c.hm j)); omega
        have hfac := congrArg (fun n => n.factorization 2) hs1
        rw [Nat.factorization_mul (by positivity) hx2_ne, Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd
            (by omega : ¬(2 ∣ c.x (nextIdxW31 c.hm (nextIdxW31 c.hm j)))), add_zero,
          two_adic_lte_three_pow_sub_one_w31 (s - 1) (by omega)] at hfac
        simp only [show (s - 1) % 2 ≠ 1 by omega, ↓reduceIte] at hfac
        exact hfac.symm
      have h3e_nx2 : 3 * e (nextIdxW31 c.hm (nextIdxW31 c.hm j)) ≤ c.d (nextIdxW31 c.hm j) :=
        (heps0_bounds (nextIdxW31 c.hm j) hε_nx).2
      have hbound := pair_accounting_mersenne_bound_w31 hs0_19 hs_odd
      rw [hdj_nx] at h3e_nx2
      rw [hnx_n, haj, hej, hdj, he_nx, hdj_nx]
      omega
    have hR_le : ∀ i ∈ R, 7 * c.d i + 3 * e (nextIdxW31 c.hm i) ≤ 3 * (c.a i + e i) := by
      intro i hiR
      have hi_notP : i ∉ P := fun h => (Finset.mem_sdiff.mp hiR).2 (Finset.mem_union_left Q h)
      have hi0 : ε i = 0 := by
        have := hε1 i; by_contra hne0
        exact hi_notP (Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩)
      obtain ⟨h8d, h3e⟩ := heps0_bounds i hi0
      omega
    -- Sum over Finset.univ = (P ∪ Q) ⊔ R!
    set fL : Fin m → ℕ := fun i => 7 * c.d i + 3 * e (nextIdxW31 c.hm i)
    set fR : Fin m → ℕ := fun i => 3 * (c.a i + e i)
    have hPQ_sum : ∑ i ∈ P ∪ Q, fL i ≤ ∑ i ∈ P ∪ Q, fR i := by
      rw [Finset.sum_union hdisj_PQ, Finset.sum_union hdisj_PQ,
        Finset.sum_image (fun x _ y _ hxy => (nextIdx_bijective_w31 c.hm).injective hxy),
        Finset.sum_image (fun x _ y _ hxy => (nextIdx_bijective_w31 c.hm).injective hxy),
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun j hj => hpair_le j hj)
    have hR_sum : ∑ i ∈ R, fL i ≤ ∑ i ∈ R, fR i := Finset.sum_le_sum hR_le
    have huniv_eq : (P ∪ Q) ∪ R = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
    have hdisj_PQR : Disjoint (P ∪ Q) R := Finset.disjoint_sdiff
    have htot : ∑ i : Fin m, fL i ≤ ∑ i : Fin m, fR i := by
      rw [← huniv_eq, Finset.sum_union hdisj_PQR, Finset.sum_union hdisj_PQR]
      exact Nat.add_le_add hPQ_sum hR_sum
    have hL_eq : ∑ i : Fin m, fL i = 7 * circuitSumDW31 c + 3 * (∑ i : Fin m, e i) := by
      dsimp only [fL]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hperm : ∑ i : Fin m, e (nextIdxW31 c.hm i) = ∑ i : Fin m, e i :=
        Fintype.sum_bijective (nextIdxW31 c.hm) (nextIdx_bijective_w31 c.hm) _ _ (fun _ => rfl)
      rw [hperm]; rfl
    have hR_eq : ∑ i : Fin m, fR i = 3 * circuitSumAW31 c + 3 * (∑ i : Fin m, e i) := by
      dsimp only [fR]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, mul_add]; rfl
    rw [hL_eq, hR_eq] at htot
    exact seven_B_le_three_K_contradiction_w31 c (by omega)

-- ============================================================================
-- §5. Mandatory Brutal Double Falsification (6 Sharp Witnesses!) & Capstone
-- ============================================================================

private lemma rat_div_odd_of_odd_w31 {N D : ℕ} (hN : N % 2 = 1) (hD : D % 2 = 1) :
    ((N : ℚ) / (D : ℚ)).num % 2 = 1 ∧ ((N : ℚ) / (D : ℚ)).den % 2 = 1 := by
  have hD_pos : 0 < D := by omega
  have hN_pos : 0 < N := by omega
  set q := (N : ℚ) / (D : ℚ)
  have hq_pos : 0 < q := div_pos (by exact_mod_cast hN_pos) (by exact_mod_cast hD_pos)
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
  have hcross : (q.num : ℚ) * (D : ℚ) = (N : ℚ) * (q.den : ℚ) := by
    have h1 := Rat.mul_den_eq_num q
    have hne2 : (D : ℚ) ≠ 0 := by exact_mod_cast (by omega : D ≠ 0)
    have h2 : q * (D : ℚ) = (N : ℚ) := div_mul_cancel₀ _ hne2
    calc (q.num : ℚ) * (D : ℚ) = (q * (q.den : ℚ)) * (D : ℚ) := by rw [h1]
      _ = (q * (D : ℚ)) * (q.den : ℚ) := by ring
      _ = (N : ℚ) * (q.den : ℚ) := by rw [h2]
  have hcross_z : q.num * (D : ℤ) = (N : ℤ) * (q.den : ℤ) := by exact_mod_cast hcross
  have hcop := q.reduced
  have hnum_nat : q.num.natAbs * D = N * q.den := by
    have := congrArg Int.natAbs hcross_z; simpa [Int.natAbs_mul] using this
  have hden_odd : q.den % 2 = 1 := by
    by_contra hev
    have h2d : 2 ∣ q.den := by omega
    have h2n : 2 ∣ q.num.natAbs * D := by rw [hnum_nat]; exact dvd_mul_of_dvd_right h2d N
    have h2num : 2 ∣ q.num.natAbs := (Nat.prime_two.dvd_mul.mp h2n).resolve_right (by omega)
    have h2g : 2 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd h2num h2d
    rw [hcop.gcd_eq_one] at h2g; omega
  have hnum_odd : q.num % 2 = 1 := by
    have h1 : (q.num.natAbs * D) % 2 = (N * q.den) % 2 := congrArg (· % 2) hnum_nat
    rw [Nat.mul_mod q.num.natAbs D, Nat.mul_mod N q.den, hN, hD, hden_odd] at h1
    have hna : q.num.natAbs % 2 = 1 := by omega
    have hcast : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg (le_of_lt hnum_pos)
    omega
  exact ⟨hnum_odd, hden_odd⟩

/-- **HEADLINE THEOREM 4 — MANDATORY BRUTAL DOUBLE FALSIFICATION (6 RAZOR-SHARP WITNESSES!)**:
1. **`[LK2A]` Sharp `4 B = 3 K` Boundary Witness**: `ℤ_{(2)}` `1`-circuit `(a = 4, d = 3)` at
   **`w_0 = 65 / 47 ∈ (1, 3)`** attains `4 * d = 3 * a = 12` (showing `x ≥ 3` is sharp!).
2. **`[LK2B]` Sharp `a_min`-Shifted Pigeonhole Witness**: `ℤ_{(2)}` `2`-circuit `7/23 ↔ 11/23`
   (`a = [1, 1], d = [1, 2], S = 5 = 1 + Nat.log 2 1 + 1 + 3`, `v_2 = 2`).
3. **`[LK2C]` Exact Prime-Order Lock + `p ∣ u` Witness**: `ℤ_{(2)}` `1`-circuit `(a = 4, d = 4)` at
   **`w_0 = 13 / 35`** hits `p = 5 ∣ gcd(2^8 - 3^4, 2^8 - 1)`, `5 ∣ 2^4 - 1`, `5 ∣ gcd(2^4 - 1, 3^4 - 1)`,
   AND `5 ∣ (2^8 - 1) / den(Φ)` (`Φ = -1/17`, `u = 15`)!
4. **`[LL2B]` `{2, 3}`-Smooth Valley Falsification**: Integral `3x - 1` `1`-circuit **`{5, 7}`**
   HAS `{2, 3}`-smooth valley `x_0 = 5` (`5 - 1 = 2^2 · 3^0`, `2^3 < 3^2`)!
5. **`[LM2C]` Breathtaking `{2, 3, p}`-Smooth (`p = 5 ≡ 5 mod 8, ε_j ∈ {0, 1}`) Falsification**:
   Integral `3x - 1` `2`-circuit **`{17..91}`** IS LITERALLY an exact `p = 5, ε_j ∈ {0, 1}`
   `2`-circuit (`17 - 1 = 2^4 · 3^0 · 5^0`, `41 - 1 = 2^3 · 3^0 · 5^1`)!
6. **`[LL2B]` `{2, 3, 5}`-Smooth `p^2`-Break Witness**: `5^2 · 3^2 - 1 = 2^5 · 7` (`v_2 = 5`,
   breaking `8 * d ≤ 3 * n` when `p^2 ∣ q_j` is allowed)! -/
theorem wave31_mandatory_double_falsification :
    -- (1) [LK2A] Sharp 4*B = 3*K boundary witness: Z_(2) 65/47 ∈ (1, 3)
    (∃ c : Z2RationalMCircuitW31 1, c.w 0 = 65 / 47 ∧ c.a 0 = 4 ∧ c.d 0 = 3 ∧
      1 < c.w 0 ∧ c.w 0 < 3 ∧ 4 * c.d 0 = 3 * c.a 0) ∧
    -- (2) [LK2B] Sharp a_min-shifted pigeonhole witness: Z_(2) 7/23 ↔ 11/23 (S = 5 = 1 + 0 + 1 + 3)
    (∃ c : Z2RationalMCircuitW31 2, c.w 0 = 7 / 23 ∧ c.w 1 = 11 / 23 ∧
      c.a 0 = 1 ∧ c.a 1 = 1 ∧ c.d 0 = 1 ∧ c.d 1 = 2 ∧
      c.w 1 - c.w 0 = 4 / 23 ∧ 1 + Nat.log 2 (2 - 1) + 1 + 3 = c.a 0 + c.a 1 + c.d 0 + c.d 1) ∧
    -- (3) [LK2C] Exact p = 5 prime-order lock witness: Z_(2) 13/35 (a = 4, d = 4, Φ = -1/17, u = 15)
    (∃ c : Z2RationalMCircuitW31 1, c.w 0 = 13 / 35 ∧ c.a 0 = 4 ∧ c.d 0 = 4 ∧
      phiZ2CircW31 c = -1 / 17 ∧ 5 ∣ Nat.gcd (2 ^ 8 - 3 ^ 4) (2 ^ 8 - 1) ∧
      5 ∣ 2 ^ 4 - 1 ∧ 5 ∣ Nat.gcd (2 ^ 4 - 1) (3 ^ 4 - 1) ∧ 5 ∣ (2 ^ 8 - 1) / (phiZ2CircW31 c).den) ∧
    -- (4) [LL2B] 3x - 1 {5, 7} HAS {2, 3}-smooth valley x_0 = 5 (5 - 1 = 2^2 * 3^0)!
    (∃ c : NegMCircuitW31 1, c.x 0 = 5 ∧ c.a 0 = 2 ∧ c.d 0 = 1 ∧
      c.x 0 - 1 = 2 ^ (c.a 0) * 3 ^ 0) ∧
    -- (5) [LM2C] 3x - 1 {17..91} IS an exact p = 5 ≡ 5 (mod 8), ε_j ∈ {0, 1} 2-circuit!
    (∃ c : NegMCircuitW31 2, c.x 0 = 17 ∧ c.x 1 = 41 ∧
      (∀ j : Fin 2, ∃ e ε : ℕ, ε ≤ 1 ∧ c.x j - 1 = 2 ^ (c.a j) * 3 ^ e * 5 ^ ε)) ∧
    -- (6) [LL2B] {2, 3, 5}-smooth p^2-break witness: 5^2 * 3^2 - 1 = 2^5 * 7!
    (5 ^ 2 * 3 ^ 2 - 1 = 2 ^ 5 * 7 ∧ (5 ^ 2 * 3 ^ 2 - 1).factorization 2 = 5) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨{
      hm := by decide
      a := fun _ => 4, d := fun _ => 3, w := fun _ => 65 / 47
      ha_pos := fun _ => by decide, hd_pos := fun _ => by decide
      hw_pos := fun _ => by norm_num
      hw_num_odd := fun _ => (rat_div_odd_of_odd_w31 (N := 65) (D := 47) (by decide) (by decide)).1
      hw_den_odd := fun _ => (rat_div_odd_of_odd_w31 (N := 65) (D := 47) (by decide) (by decide)).2
      hstep := fun j => by fin_cases j; norm_num },
      rfl, rfl, rfl, by norm_num, by norm_num, by decide⟩
  · refine ⟨{
      hm := by decide
      a := ![1, 1], d := ![1, 2], w := ![7 / 23, 11 / 23]
      ha_pos := fun j => by fin_cases j <;> decide
      hd_pos := fun j => by fin_cases j <;> decide
      hw_pos := fun j => by fin_cases j <;> norm_num
      hw_num_odd := fun j => by
        fin_cases j
        · exact (rat_div_odd_of_odd_w31 (N := 7) (D := 23) (by decide) (by decide)).1
        · exact (rat_div_odd_of_odd_w31 (N := 11) (D := 23) (by decide) (by decide)).1
      hw_den_odd := fun j => by
        fin_cases j
        · exact (rat_div_odd_of_odd_w31 (N := 7) (D := 23) (by decide) (by decide)).2
        · exact (rat_div_odd_of_odd_w31 (N := 11) (D := 23) (by decide) (by decide)).2
      hstep := fun j => by fin_cases j <;> norm_num [nextIdxW31] },
      rfl, rfl, rfl, rfl, rfl, rfl, by norm_num, by decide⟩
  · let c13 : Z2RationalMCircuitW31 1 := {
      hm := by decide
      a := fun _ => 4, d := fun _ => 4, w := fun _ => 13 / 35
      ha_pos := fun _ => by decide, hd_pos := fun _ => by decide
      hw_pos := fun _ => by norm_num
      hw_num_odd := fun _ => (rat_div_odd_of_odd_w31 (N := 13) (D := 35) (by decide) (by decide)).1
      hw_den_odd := fun _ => (rat_div_odd_of_odd_w31 (N := 13) (D := 35) (by decide) (by decide)).2
      hstep := fun j => by fin_cases j; norm_num }
    have hphi13 : phiZ2CircW31 c13 = -1 / 17 := by
      norm_num [c13, phiZ2CircW31, phiWordW31, blockWordW31, wordValW31]
    have hden17 : (phiZ2CircW31 c13).den = 17 := by
      rw [hphi13]
      have h1 : (((-1 : ℤ) : ℚ) / ((17 : ℕ) : ℚ)).den = 17 := by
        rw [rat_den_div_nat_eq_w31 (-1) (by decide : 0 < 17)]; decide
      simpa using h1
    exact ⟨c13, rfl, rfl, rfl, hphi13, by decide, by decide, by decide, by rw [hden17]; decide⟩
  · refine ⟨{
      hm := by decide
      a := fun _ => 2, d := fun _ => 1, x := fun _ => 5
      ha_pos := fun _ => by decide, hd_pos := fun _ => by decide
      hx_ge3 := fun _ => by decide, hx_odd := fun _ => by decide
      hx_dvd := fun _ => by decide, hx_quot_odd := fun _ => by decide
      hstep := fun j => by fin_cases j; decide }, rfl, rfl, rfl, by decide⟩
  · refine ⟨{
      hm := by decide
      a := ![4, 3], d := ![1, 3], x := ![17, 41]
      ha_pos := fun j => by fin_cases j <;> decide
      hd_pos := fun j => by fin_cases j <;> decide
      hx_ge3 := fun j => by fin_cases j <;> decide
      hx_odd := fun j => by fin_cases j <;> decide
      hx_dvd := fun j => by fin_cases j <;> decide
      hx_quot_odd := fun j => by fin_cases j <;> decide
      hstep := fun j => by fin_cases j <;> decide }, rfl, rfl, ?_⟩
    intro j
    fin_cases j
    · exact ⟨0, 0, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide⟩
  · refine ⟨by decide, ?_⟩
    rw [show 5 ^ 2 * 3 ^ 2 - 1 = 2 ^ 5 * 7 by decide,
      Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(2 ∣ 7)), add_zero]

/-- **CAPSTONE MASTER THEOREM — PHASE 25 PILLAR 2 WAVE 31 (`100%` ZERO-CENSUS PURE `ℕ / ℤ / ℚ`
ALGEBRAIC NUMBER THEORY)**: Unifies Sharp `4 B < 3 K` Excess-Ratio (`[LK2A]`), Distinct-`a`
Constant-Drop Collision & `a_min`-Shifted `2`-Adic Pigeonhole (`[LK2B]`), `gcd(D, 2^S - 1)`
Prime-Order Lock (`[LK2C]`), `8`-Line ALL-`m`, ALL-`K` `{2, 3}`-Smooth Valley Exclusion (`[LL2]`),
COMPLETE ZERO-EXCEPTION ALL-`m`, ALL-`K`, ALL-PRIME `{2, 3, p}`-Smooth (`p^2 ∤ x_j + 1`) Valley
Exclusion for EVERY Prime `p ≡ 5 (mod 8)` AND EVERY Prime `p ≡ 7 (mod 8)` (`[LM2]` + Pair-Accounting
Extension!), and 6-Way Mandatory Brutal Double Falsification! -/
theorem phase25_pillar2_wave31_zero_census_smooth_valleys_sharp_ratio_pigeonhole_and_prime_order_lock_master :
    -- (1) Sharp 4*B < 3*K, constant-drop collision, a_min-shifted pigeonhole, & prime-order lock
    (∀ {m : ℕ} (c : MCircuitW31 m),
      4 * circuitSumDW31 c < 3 * circuitSumAW31 c ∧
      (3 ≤ m → (∀ j : Fin m, c.d j = 1) →
        ∃ i j : Fin m, i ≠ j ∧ c.a i = c.a j ∧
          (c.x i ≠ c.x j → c.a i + 2 ≤ (Int.natAbs ((c.x i : ℤ) - c.x j)).factorization 2)) ∧
      (2 ≤ m → (∀ i j : Fin m, i ≠ j → c.x i ≠ c.x j) →
        let a_min := circuitMinAW31 c
        let bonus := if ∀ j : Fin m, c.a j = a_min then 1 else 0
        ∃ i j : Fin m, i ≠ j ∧
          a_min + Nat.log 2 (m - 1) + bonus ≤ (Int.natAbs ((c.x i : ℤ) - c.x j)).factorization 2 ∧
          a_min + Nat.log 2 (m - 1) + bonus + 3 ≤ circuitSumSW31 c) ∧
      (∀ p : ℕ, p.Prime → p ∣ Nat.gcd (2 ^ (circuitSumSW31 c) - 3 ^ (circuitSumAW31 c))
          (2 ^ (circuitSumSW31 c) - 1) →
        5 ≤ p ∧ orderOf (2 : ZMod p) ∣ circuitSumSW31 c ∧ orderOf (3 : ZMod p) ∣ circuitSumAW31 c)) ∧
    -- (2) Universal ALL-m, ALL-K {2, 3}-Smooth All-Valley Exclusion ([LL2]!)
    (∀ {m : ℕ} (c : MCircuitW31 m),
      ¬(∀ j : Fin m, ∃ e : ℕ, c.x j + 1 = 2 ^ (c.a j) * 3 ^ e)) ∧
    -- (3) COMPLETE ZERO-EXCEPTION ALL-m, ALL-K, ALL-PRIME {2, 3, p}-Smooth (p^2 ∤ x_j+1) KILL
    --     for EVERY prime p ≡ 5 (mod 8) AND EVERY prime p ≡ 7 (mod 8)!
    (∀ {m : ℕ} (c : MCircuitW31 m) {p : ℕ}, p.Prime → (p % 8 = 5 ∨ p % 8 = 7) →
      ¬(∀ j : Fin m, ∃ e ε : ℕ, ε ≤ 1 ∧ c.x j + 1 = 2 ^ (c.a j) * 3 ^ e * p ^ ε)) ∧
    -- (4) Mandatory Double Falsification highlights (65/47, 3x-1 {5,7}, & 3x-1 {17..91}!)
    (∃ c : Z2RationalMCircuitW31 1, c.w 0 = 65 / 47 ∧ 4 * c.d 0 = 3 * c.a 0) ∧
    (∃ c : NegMCircuitW31 1, c.x 0 = 5 ∧ c.x 0 - 1 = 2 ^ (c.a 0) * 3 ^ 0) ∧
    (∃ c : NegMCircuitW31 2, c.x 0 = 17 ∧ c.x 1 = 41 ∧
      (∀ j : Fin 2, ∃ e ε : ℕ, ε ≤ 1 ∧ c.x j - 1 = 2 ^ (c.a j) * 3 ^ e * 5 ^ ε)) := by
  have hT2 := universal_zero_census_two_three_smooth_all_valley_exclusion
  have hT3 := universal_zero_census_all_prime_five_seven_mod8_smooth_valley_exclusion
  have hT4 := wave31_mandatory_double_falsification
  refine ⟨?_, hT2.2.2.2.2, hT3.2.2.2.2, ?_, ?_, hT4.2.2.2.2.1⟩
  · intro m c
    rcases universal_sharp_four_B_lt_three_K_distinct_a_pigeonhole_and_prime_order_lock c with
      ⟨h4B, _, _, _, _, hcd, hpig, _, hpl⟩
    exact ⟨h4B, hcd, hpig, fun p hp hpd =>
      ⟨(hpl p hp hpd).1, (hpl p hp hpd).2.1, (hpl p hp hpd).2.2.1⟩⟩
  · obtain ⟨c, hw, _, _, _, _, h43⟩ := hT4.1; exact ⟨c, hw, h43⟩
  · obtain ⟨c, hx, _, _, hsm⟩ := hT4.2.2.2.1; exact ⟨c, hx, hsm⟩

end UniversalZeroCensusSmoothValleyExclusionsSharpRatioPigeonhole
end