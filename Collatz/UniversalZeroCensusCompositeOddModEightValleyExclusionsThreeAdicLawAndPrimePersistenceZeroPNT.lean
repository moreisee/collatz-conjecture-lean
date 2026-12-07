module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Phase 25 Pillar 2 Wave 32: 100% Zero-Census Pure `ℕ / ℤ / ℚ` Algebraic Number Theory — Catalan-Free All-Prime `p ≥ 5` Infinite Varying-`D_j` `{2, 3, p·ℤ}`-Smooth Mod-`8` Valley Exclusion, Complete Composite Odd `D ≡ 5, 7 (mod 8)` (`3 ∤ D`) Odd-Power Tower Kill (`[LN2B]` + `[LO2]`), Zero-Mod-`8` Bounded-Drop `d_j ≤ 2` Kill, Universal `3`-Adic Valley-Exponent Law & Small-Drop Dichotomy, & Universal Prime-Persistence Order Law

ZERO `ℝ`, ZERO `Real.log`, ZERO odd-integer census, ZERO Catalan lemma, ZERO Baker,
ZERO Zsigmondy, ZERO PNT, ZERO sieve! Every theorem in this module is proved in 100%
standalone pure `ℕ / ℤ / ℚ` algebraic number theory and paired with mandatory brutal
double falsification against `ℤ_{(2)}` rational circuits AND integral `3x - 1` circuits.

## Headline Public Theorems
1. **`universal_zero_census_all_prime_infinite_composite_five_seven_mod8_valley_exclusion`** (`§2`):
   - **Master All-Prime `p ≥ 5` Infinite Varying-`D_j` Kill**: For EVERY `m ≥ 1`, EVERY
     nontrivial positive integer `3x + 1` `m`-circuit `c`, and EVERY prime `p ≥ 5`
     (100% of ALL primes `≥ 5`, including `p ≡ 1, 3 (mod 8)`!), NO `m`-circuit can have
     every valley satisfy `c.x j + 1 = 2^{a_j} · 3^{e_j} · D_j` with
     `D_j = 1 ∨ (p ∣ D_j ∧ (D_j % 8 = 5 ∨ D_j % 8 = 7) ∧ ¬(3 ∣ D_j))`!
   - **Complete Composite Odd `D ≡ 5, 7 (mod 8)` (`3 ∤ D`) Odd-Power Tower Kill**
     (`[LN2B]` + `[LO2]` + unbounded odd exponents!): For EVERY odd `D ≡ 5, 7 (mod 8)`
     with `3 ∤ D` (HALF of all `3`-coprime odd integers — prime OR composite!), NO
     `m`-circuit can have `c.x j + 1 = 2^{a_j} · 3^{e_j} · D^{f_j}` with
     `f_j = 0 ∨ f_j % 2 = 1` (and as an instant corollary `ε_j ≤ 1`)!
   - **Zero-Mod-`8` Bounded-Drop `d_j ≤ 2` Kill**: For EVERY prime `p ≥ 5` and EVERY
     `m`-circuit with `∀ j, c.d j ≤ 2`, NO `m`-circuit can have every `{2, 3}`-free
     valley part `D_j` satisfy `D_j = 1 ∨ p ∣ D_j` (regardless of `D_j mod 8`!).
2. **`universal_zero_census_three_adic_valley_law_and_small_drop_dichotomy`** (`§3`):
   - Exact universal parity–mod-`3` `IFF` (`d_j % 2 = 0 ↔ 3 ∣ x_{next j} + 1 ↔ x_{next j} % 3 = 2`),
   - Exact `d_j = 2` rigidity (`d_j = 2 → v_3(x_{next j} + 1) = 1`),
   - Exact non-resonance `v_3` transition & resonance divisibility obstruction
     (`1 + v_3(d_j) < e_{next j} → 4 ≤ d_j ∧ a_j + e_j = 1 + v_3(d_j) ∧ 2 · 3^{a_j + e_j - 1} ∣ d_j`),
   - Exact global `d_j ≤ 2` identity `∑ v_3(x_j + 1) = B - m = #{j : d_j = 2}`,
   - Exact `d_j = 1` density dichotomy (`4 m < 3 K`, `4 K < 7 m`, `m < 4 · #{a_j = 1}`,
     `1 ≤ #{2 ≤ a_j}`) and zero-smoothness mod-`8` all-valley kills
     (`3^{a_j} q_j % 8 = 7` and `3^{a_j} q_j % 8 = 3`).
3. **`universal_zero_census_prime_persistence_order_law_and_one_three_mod8_obstruction`** (`§4`):
   - Exact universal prime-persistence order `IFF` (`p ∣ x_j + 1 → (p ∣ x_{next j} + 1 ↔ ord_p(2) ∣ d_j)`),
   - Exact non-persistence below `ord_p(2)` & exact `p`-adic non-resonance valuation persistence,
   - Universal all-valley prime lock (`∀ j, p ∣ x_j + 1 → (∀ j, ord_p(2) ∣ d_j) ∧ 4 · ord_p(2) · m < 3 K`),
   - Exact `D ≡ 1, 3 (mod 8)` parity-forcing & `3 ≤ d_j` obstruction.
4. **`wave32_mandatory_double_falsification`** (`§5`) & Capstone
   **`phase25_pillar2_wave32_zero_census_composite_mod8_exclusions_three_adic_law_and_prime_persistence_master`**.
-/

@[expose] public section

namespace UniversalZeroCensusCompositeOddModEightValleyExclusions

-- ============================================================================
-- §1. Self-Contained `MCircuitW32` Infrastructure & Pure-`ℕ` Exact Tools
-- ============================================================================

/-- Cyclic successor on `Fin m` (`m ≥ 1`). -/
def nextIdxW32 {m : ℕ} (hm : 1 ≤ m) (j : Fin m) : Fin m :=
  ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩

/-- A nontrivial positive integer `3x + 1` `m`-circuit (`m ≥ 1` valleys `x_j ≥ 3` odd). -/
structure MCircuitW32 (m : ℕ) where
  hm : 1 ≤ m
  x : Fin m → ℕ
  a : Fin m → ℕ
  d : Fin m → ℕ
  hx_ge3 : ∀ j : Fin m, 3 ≤ x j
  hx_odd : ∀ j : Fin m, x j % 2 = 1
  ha_pos : ∀ j : Fin m, 1 ≤ a j
  hd_pos : ∀ j : Fin m, 1 ≤ d j
  hx_dvd : ∀ j : Fin m, 2 ^ (a j) ∣ x j + 1
  hx_quot_odd : ∀ j : Fin m, ((x j + 1) / 2 ^ (a j)) % 2 = 1
  hstep : ∀ j : Fin m,
    x (nextIdxW32 hm j) * 2 ^ (a j + d j) = 3 ^ (a j) * x j + (3 ^ (a j) - 2 ^ (a j))

/-- Total odd steps `K = ∑ a_j`. -/
def circuitSumAW32 {m : ℕ} (c : MCircuitW32 m) : ℕ := ∑ j : Fin m, c.a j

/-- Total down-run excess `B = ∑ d_j`. -/
def circuitSumDW32 {m : ℕ} (c : MCircuitW32 m) : ℕ := ∑ j : Fin m, c.d j

/-- Total even steps `S = K + B`. -/
def circuitSumSW32 {m : ℕ} (c : MCircuitW32 m) : ℕ := circuitSumAW32 c + circuitSumDW32 c

/-- Odd valley quotient `q_j = (x_j + 1) / 2^{a_j}`. -/
def valleyQuotW32 {m : ℕ} (c : MCircuitW32 m) (j : Fin m) : ℕ :=
  (c.x j + 1) / 2 ^ (c.a j)

/-- Global drop-length gcd `g_d = gcd_{j ∈ Fin m} d_j`. -/
def circuitGdW32 {m : ℕ} (c : MCircuitW32 m) : ℕ :=
  Finset.univ.gcd c.d

/-- Exact `3`-adic valley exponent `e_j = v_3(x_j + 1)`. -/
def valleyV3W32 {m : ℕ} (c : MCircuitW32 m) (j : Fin m) : ℕ :=
  (c.x j + 1).factorization 3

private lemma nextIdx_bijective_w32 {m : ℕ} (hm : 1 ≤ m) :
    Function.Bijective (nextIdxW32 hm) := by
  have hinj : Function.Injective (nextIdxW32 hm) := by
    intro i j hij
    have hval : (i.val + 1) % m = (j.val + 1) % m := congrArg Fin.val hij
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    by_cases hi' : i.val + 1 < m <;> by_cases hj' : j.val + 1 < m
    · rw [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] at hval; omega
    · have hj_eq : j.val + 1 = m := by omega
      rw [Nat.mod_eq_of_lt hi', hj_eq, Nat.mod_self] at hval; omega
    · have hi_eq : i.val + 1 = m := by omega
      rw [hi_eq, Nat.mod_self, Nat.mod_eq_of_lt hj'] at hval; omega
    · omega
  exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩

private lemma two_pow_lt_three_pow_w32 {a : ℕ} (ha : 1 ≤ a) : 2 ^ a < 3 ^ a := by
  induction a with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; decide
    · have hih := ih (by omega)
      rw [pow_succ, pow_succ]
      have hpos : 0 < 2 ^ k := by positivity
      omega

private lemma valley_eq_w32 {m : ℕ} (c : MCircuitW32 m) (j : Fin m) :
    2 ^ (c.a j) * valleyQuotW32 c j = c.x j + 1 :=
  Nat.mul_div_cancel' (c.hx_dvd j)

private lemma valleyQuot_pos_w32 {m : ℕ} (c : MCircuitW32 m) (j : Fin m) :
    0 < valleyQuotW32 c j := by
  have h := valley_eq_w32 c j
  have hge3 := c.hx_ge3 j
  by_contra h0
  have hq0 : valleyQuotW32 c j = 0 := by omega
  rw [hq0, mul_zero] at h
  omega

/-- Exact compressed valley transition `3^{a_j} · q_j - 1 = 2^{d_j} · x_{next j}`. -/
private lemma valley_q_step_w32 {m : ℕ} (c : MCircuitW32 m) (j : Fin m) :
    3 ^ (c.a j) * valleyQuotW32 c j - 1 = 2 ^ (c.d j) * c.x (nextIdxW32 c.hm j) := by
  have hs := c.hstep j
  have hv := valley_eq_w32 c j
  have hlt := two_pow_lt_three_pow_w32 (c.ha_pos j)
  have hmul : 2 ^ (c.a j) * (3 ^ (c.a j) * valleyQuotW32 c j - 1) =
      2 ^ (c.a j) * (2 ^ (c.d j) * c.x (nextIdxW32 c.hm j)) := by
    have hge1 : 1 ≤ 3 ^ (c.a j) * valleyQuotW32 c j :=
      Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (valleyQuot_pos_w32 c j))
    rw [Nat.mul_sub_left_distrib, mul_one]
    have hL : 2 ^ (c.a j) * (3 ^ (c.a j) * valleyQuotW32 c j) = 3 ^ (c.a j) * (c.x j + 1) := by
      calc 2 ^ (c.a j) * (3 ^ (c.a j) * valleyQuotW32 c j)
          = 3 ^ (c.a j) * (2 ^ (c.a j) * valleyQuotW32 c j) := by ring
        _ = 3 ^ (c.a j) * (c.x j + 1) := by rw [hv]
    have hR : 2 ^ (c.a j) * (2 ^ (c.d j) * c.x (nextIdxW32 c.hm j)) =
        c.x (nextIdxW32 c.hm j) * 2 ^ (c.a j + c.d j) := by
      rw [pow_add]; ring
    rw [hL, hR, hs, mul_add, mul_one]
    omega
  exact Nat.mul_left_cancel (by positivity : 0 < 2 ^ (c.a j)) hmul

/-- Exact `+1`-shifted universal valley transition `2^{d_j} · (x_{next j} + 1) = 3^{a_j} · q_j + (2^{d_j} - 1)`. -/
private lemma valley_q_step_add_one_w32 {m : ℕ} (c : MCircuitW32 m) (j : Fin m) :
    2 ^ (c.d j) * (c.x (nextIdxW32 c.hm j) + 1) =
      3 ^ (c.a j) * valleyQuotW32 c j + (2 ^ (c.d j) - 1) := by
  have hs := valley_q_step_w32 c j
  have h1 : 1 ≤ 3 ^ (c.a j) * valleyQuotW32 c j :=
    Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (valleyQuot_pos_w32 c j))
  have h2 : 1 ≤ 2 ^ (c.d j) := Nat.one_le_pow _ _ (by decide)
  rw [mul_add, mul_one, ← hs]
  omega

/-- No valley on an `m`-circuit is divisible by `3`. -/
private lemma circuit_three_not_dvd_x_w32 {m : ℕ} (c : MCircuitW32 m) (j : Fin m) :
    ¬(3 ∣ c.x j) := by
  obtain ⟨i, rfl⟩ := (nextIdx_bijective_w32 c.hm).surjective j
  intro h3x
  have hs := valley_q_step_w32 c i
  have h3rhs : 3 ∣ 2 ^ (c.d i) * c.x (nextIdxW32 c.hm i) := dvd_mul_of_dvd_right h3x _
  rw [← hs] at h3rhs
  have h3lhs : 3 ∣ 3 ^ (c.a i) * valleyQuotW32 c i :=
    dvd_mul_of_dvd_left (dvd_pow_self 3 (by have := c.ha_pos i; omega)) _
  have hpos : 1 ≤ 3 ^ (c.a i) * valleyQuotW32 c i :=
    Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (valleyQuot_pos_w32 c i))
  obtain ⟨r, hr⟩ := h3lhs
  obtain ⟨s, hs'⟩ := h3rhs
  omega

private lemma finset_prod_pos_w32 {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → ℕ) (hf_pos : ∀ a ∈ s, 0 < f a) : 0 < ∏ a ∈ s, f a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    rw [Finset.prod_insert hx]
    exact Nat.mul_pos (hf_pos x (Finset.mem_insert_self x t))
      (ih (fun a ha => hf_pos a (Finset.mem_insert_of_mem ha)))

private lemma finset_prod_le_prod_w32 {α : Type*} [DecidableEq α] (s : Finset α)
    (f g : α → ℕ) (hle : ∀ a ∈ s, f a ≤ g a) : ∏ a ∈ s, f a ≤ ∏ a ∈ s, g a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    exact Nat.mul_le_mul (hle x (Finset.mem_insert_self x t))
      (ih (fun a ha => hle a (Finset.mem_insert_of_mem ha)))

private lemma finset_prod_lt_prod_pos_w32 {α : Type*} [DecidableEq α] (s : Finset α)
    (f g : α → ℕ) (hf_pos : ∀ a ∈ s, 0 < f a) (hle : ∀ a ∈ s, f a ≤ g a)
    (hlt : ∃ a ∈ s, f a < g a) : ∏ a ∈ s, f a < ∏ a ∈ s, g a := by
  induction s using Finset.induction_on with
  | empty => obtain ⟨_, hmem, _⟩ := hlt; simp at hmem
  | insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    have hfx : 0 < f x := hf_pos x (Finset.mem_insert_self x t)
    have hft : 0 < ∏ a ∈ t, f a :=
      finset_prod_pos_w32 t f (fun a ha => hf_pos a (Finset.mem_insert_of_mem ha))
    have hgt : ∏ a ∈ t, f a ≤ ∏ a ∈ t, g a :=
      finset_prod_le_prod_w32 t f g (fun a ha => hle a (Finset.mem_insert_of_mem ha))
    obtain ⟨a0, ha0_mem, ha0_lt⟩ := hlt
    rcases Finset.mem_insert.mp ha0_mem with rfl | ha0_t
    · exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ha0_lt hft)
        (Nat.mul_le_mul_left (g a0) hgt)
    · have ht_lt := ih (fun a ha => hf_pos a (Finset.mem_insert_of_mem ha))
        (fun a ha => hle a (Finset.mem_insert_of_mem ha)) ⟨a0, ha0_t, ha0_lt⟩
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (hle x (Finset.mem_insert_self x t)))
        (Nat.mul_lt_mul_of_pos_left ht_lt (lt_of_lt_of_le hfx (hle x (Finset.mem_insert_self x t))))

private lemma circuit_K_pos_w32 {m : ℕ} (c : MCircuitW32 m) :
    1 ≤ circuitSumAW32 c := by
  have hm := c.hm
  have hsum : ∑ _j : Fin m, (1 : ℕ) ≤ ∑ j : Fin m, c.a j :=
    Finset.sum_le_sum (fun j _ => c.ha_pos j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum
  exact le_trans hm hsum

/-- Pure-`ℕ` `3^K < 2^S` for every `m`-circuit. -/
private lemma circuit_three_pow_lt_two_pow_w32 {m : ℕ} (c : MCircuitW32 m) :
    3 ^ (circuitSumAW32 c) < 2 ^ (circuitSumSW32 c) := by
  have hstep_lt : ∀ j : Fin m,
      3 ^ (c.a j) * c.x j < c.x (nextIdxW32 c.hm j) * 2 ^ (c.a j + c.d j) := by
    intro j
    have hs := c.hstep j
    have hlt := two_pow_lt_three_pow_w32 (c.ha_pos j)
    omega
  have hprod_lt : ∏ j : Fin m, (3 ^ (c.a j) * c.x j) <
      ∏ j : Fin m, (c.x (nextIdxW32 c.hm j) * 2 ^ (c.a j + c.d j)) :=
    finset_prod_lt_prod_pos_w32 Finset.univ _ _
      (fun j _ => Nat.mul_pos (by positivity) (by have := c.hx_ge3 j; omega))
      (fun j _ => le_of_lt (hstep_lt j))
      ⟨⟨0, by have := c.hm; omega⟩, Finset.mem_univ _, hstep_lt _⟩
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finset.prod_pow_eq_pow_sum] at hprod_lt
  have hx_perm : ∏ j : Fin m, c.x (nextIdxW32 c.hm j) = ∏ j : Fin m, c.x j :=
    Fintype.prod_bijective (nextIdxW32 c.hm) (nextIdx_bijective_w32 c.hm) _ _ (fun _ => rfl)
  rw [hx_perm, mul_comm (∏ j : Fin m, c.x j)] at hprod_lt
  have hsum_eq : ∑ j : Fin m, (c.a j + c.d j) = circuitSumSW32 c := by
    rw [Finset.sum_add_distrib]; rfl
  rw [hsum_eq] at hprod_lt
  exact Nat.lt_of_mul_lt_mul_right hprod_lt

/-- Pure-`ℕ` `4 * B < 3 * K` (from `3^K · 2^B ≤ 5^K` and `625 < 648`). -/
private lemma circuit_four_B_lt_three_K_w32 {m : ℕ} (c : MCircuitW32 m) :
    4 * circuitSumDW32 c < 3 * circuitSumAW32 c := by
  have hstep_le : ∀ (a x : ℕ), 1 ≤ a → 3 ≤ x →
      3 ^ a * (3 ^ a * x + (3 ^ a - 2 ^ a)) ≤ 10 ^ a * x := by
    intro a x ha hx
    induction a with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = 0
      · subst hk; norm_num; omega
      · have hih := ih (by omega)
        have h23 : 2 ^ k ≤ 3 ^ k := le_of_lt (two_pow_lt_three_pow_w32 (by omega))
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
      c.x (nextIdxW32 c.hm j) * (3 ^ (c.a j) * 2 ^ (c.a j + c.d j)) ≤ c.x j * 10 ^ (c.a j) := by
    intro j
    have hs := c.hstep j
    have hle := hstep_le (c.a j) (c.x j) (c.ha_pos j) (c.hx_ge3 j)
    calc c.x (nextIdxW32 c.hm j) * (3 ^ (c.a j) * 2 ^ (c.a j + c.d j))
        = 3 ^ (c.a j) * (c.x (nextIdxW32 c.hm j) * 2 ^ (c.a j + c.d j)) := by ring
      _ = 3 ^ (c.a j) * (3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j))) := by rw [hs]
      _ ≤ 10 ^ (c.a j) * c.x j := hle
      _ = c.x j * 10 ^ (c.a j) := mul_comm _ _
  have hprod : ∏ j : Fin m, (c.x (nextIdxW32 c.hm j) * (3 ^ (c.a j) * 2 ^ (c.a j + c.d j))) ≤
      ∏ j : Fin m, (c.x j * 10 ^ (c.a j)) :=
    finset_prod_le_prod_w32 Finset.univ _ _ (fun j _ => hblk j)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum] at hprod
  have hx_perm : ∏ j : Fin m, c.x (nextIdxW32 c.hm j) = ∏ j : Fin m, c.x j :=
    Fintype.prod_bijective (nextIdxW32 c.hm) (nextIdx_bijective_w32 c.hm) _ _ (fun _ => rfl)
  rw [hx_perm] at hprod
  have hsum_eq : ∑ j : Fin m, (c.a j + c.d j) = circuitSumAW32 c + circuitSumDW32 c := by
    rw [Finset.sum_add_distrib]; rfl
  rw [hsum_eq] at hprod
  have hx_pos : 0 < ∏ j : Fin m, c.x j :=
    finset_prod_pos_w32 Finset.univ c.x (fun j _ => by have := c.hx_ge3 j; omega)
  have h10 : 3 ^ (circuitSumAW32 c) * 2 ^ (circuitSumAW32 c + circuitSumDW32 c) ≤
      10 ^ (circuitSumAW32 c) := Nat.le_of_mul_le_mul_left hprod hx_pos
  have hsplit : 3 ^ (circuitSumAW32 c) * 2 ^ (circuitSumAW32 c + circuitSumDW32 c) =
      2 ^ (circuitSumAW32 c) * (3 ^ (circuitSumAW32 c) * 2 ^ (circuitSumDW32 c)) := by
    rw [pow_add]; ring
  have h10_eq : 10 ^ (circuitSumAW32 c) = 2 ^ (circuitSumAW32 c) * 5 ^ (circuitSumAW32 c) := by
    rw [show (10 : ℕ) = 2 * 5 by decide, mul_pow]
  rw [hsplit, h10_eq] at h10
  have h5K : 3 ^ (circuitSumAW32 c) * 2 ^ (circuitSumDW32 c) ≤ 5 ^ (circuitSumAW32 c) :=
    Nat.le_of_mul_le_mul_left h10 (by positivity)
  set K := circuitSumAW32 c
  set B := circuitSumDW32 c
  have hK1 : 1 ≤ K := circuit_K_pos_w32 c
  by_contra hge
  have h3K_le_4B : 3 * K ≤ 4 * B := by omega
  have hpow4 : (3 ^ K * 2 ^ B) ^ 4 ≤ (5 ^ K) ^ 4 := Nat.pow_le_pow_left h5K 4
  have hL : (3 ^ K * 2 ^ B) ^ 4 = 3 ^ (4 * K) * 2 ^ (4 * B) := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm K 4, mul_comm B 4]
  have hR : (5 ^ K) ^ 4 = 625 ^ K := by
    rw [← pow_mul, mul_comm K 4, pow_mul]; norm_num
  have hge648 : 648 ^ K ≤ 3 ^ (4 * K) * 2 ^ (4 * B) := by
    calc 648 ^ K = (3 ^ 4 * 2 ^ 3) ^ K := by norm_num
      _ = 3 ^ (4 * K) * 2 ^ (3 * K) := by rw [mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ 3 ^ (4 * K) * 2 ^ (4 * B) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h3K_le_4B)
  have hlt : 625 ^ K < 648 ^ K := Nat.pow_lt_pow_left (by decide) (by omega)
  rw [hL, hR] at hpow4
  omega

/-- Pure-`ℕ` `7 * B ≤ 4 * K → False` (`2^{11} = 2048 < 2187 = 3^7`). -/
private lemma seven_B_le_four_K_contradiction_w32 {m : ℕ} (c : MCircuitW32 m)
    (h7B : 7 * circuitSumDW32 c ≤ 4 * circuitSumAW32 c) : False := by
  set K := circuitSumAW32 c
  set B := circuitSumDW32 c
  have hK1 : 1 ≤ K := circuit_K_pos_w32 c
  have hlt : 3 ^ K < 2 ^ (K + B) := circuit_three_pow_lt_two_pow_w32 c
  have hpow7 : (3 ^ K) ^ 7 < (2 ^ (K + B)) ^ 7 := Nat.pow_lt_pow_left hlt (by decide)
  have hL : (3 ^ K) ^ 7 = 2187 ^ K := by
    rw [← pow_mul, mul_comm K 7, pow_mul]; norm_num
  have hR : (2 ^ (K + B)) ^ 7 ≤ 2048 ^ K := by
    rw [← pow_mul]
    have hexp : (K + B) * 7 ≤ 11 * K := by omega
    calc 2 ^ ((K + B) * 7) ≤ 2 ^ (11 * K) := Nat.pow_le_pow_right (by decide) hexp
      _ = (2 ^ 11) ^ K := by rw [pow_mul]
      _ = 2048 ^ K := by norm_num
  have h2048_lt : 2048 ^ K < 2187 ^ K := Nat.pow_lt_pow_left (by decide) (by omega)
  omega

private lemma two_pow_sub_one_dvd_of_dvd_w32 {a b : ℕ} (hab : a ∣ b) :
    2 ^ a - 1 ∣ 2 ^ b - 1 := by
  obtain ⟨k, rfl⟩ := hab
  induction k with
  | zero => simp
  | succ r ih =>
    have h1 : 1 ≤ 2 ^ (a * r) := Nat.one_le_pow _ _ (by decide)
    have h2 : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by decide)
    have hid : 2 ^ (a * (r + 1)) - 1 = 2 ^ a * (2 ^ (a * r) - 1) + (2 ^ a - 1) := by
      rw [mul_add, mul_one, pow_add, mul_comm (2 ^ (a * r)) (2 ^ a),
        Nat.mul_sub_left_distrib, mul_one]
      have : 2 ^ a ≤ 2 ^ a * 2 ^ (a * r) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    rw [hid]
    exact dvd_add (dvd_mul_of_dvd_right ih _) (dvd_refl _)

/-- Exact `2`-adic Lifting-the-Exponent Lemma for `3^n - 1` (`∀ n ≥ 1`). -/
private lemma two_adic_lte_three_pow_sub_one_w32 :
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

/-- Exact `3`-adic Lifting-the-Exponent Lemma for `2^d - 1` (`∀ d ≥ 2` even). -/
private lemma three_adic_lte_two_pow_sub_one_w32 :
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
        exact Int.ofNat.inj hz
      rw [hfac, Nat.factorization_mul (by omega) (by positivity), Finsupp.add_apply, ih u hu h3nu]
      have h3_dvd_2tm1 : 3 ∣ 2 ^ t - 1 := by
        have hte : 2 ∣ t := by dsimp only [t]; rw [mul_assoc]; exact dvd_mul_right 2 _
        have := two_pow_sub_one_dvd_of_dvd_w32 hte
        simpa using this
      obtain ⟨m, hm⟩ := h3_dvd_2tm1
      have h2t_eq : 2 ^ t = 3 * m + 1 := by omega
      have hquad : 2 ^ (2 * t) + 2 ^ t + 1 = 3 * (3 * (m * m) + 3 * m + 1) := by
        rw [two_mul, pow_add, h2t_eq]; ring
      rw [hquad, Nat.factorization_mul (by decide) (by omega), Finsupp.add_apply,
        Nat.Prime.factorization_self Nat.prime_three,
        Nat.factorization_eq_zero_of_not_dvd (by omega : ¬(3 ∣ 3 * (m * m) + 3 * m + 1)), add_zero]
      omega
  intro d hd2 hdev
  set r := d.factorization 3
  have h3r_dvd : 3 ^ r ∣ d := Nat.ordProj_dvd d 3
  have h2_dvd : 2 ∣ d := by omega
  have hcop : Nat.Coprime 2 (3 ^ r) := (by decide : Nat.Coprime 2 3).pow_right r
  have h23r_dvd : 2 * 3 ^ r ∣ d := hcop.mul_dvd_of_dvd_of_dvd h2_dvd h3r_dvd
  set u := d / (2 * 3 ^ r)
  have hd_eq : d = 2 * 3 ^ r * u := (Nat.mul_div_cancel' h23r_dvd).symm
  have hu_pos : 1 ≤ u :=
    Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hd_eq; omega)
  have hu_nd3 : u % 3 ≠ 0 := by
    intro h3u
    have h3d : 3 ∣ u := by omega
    have h3rp1 : 3 ^ (r + 1) ∣ d := by
      obtain ⟨k, hk⟩ := h3d
      refine ⟨2 * k, ?_⟩; rw [hd_eq, hk, pow_succ]; ring
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by omega)).mp h3rp1
    omega
  have hval := haux r u hu_pos hu_nd3
  rwa [← hd_eq] at hval

/-- Pure-`ℕ` `8 * v_2(3^n - 1) ≤ 3 * n` for ALL `n ≥ 1, n ∉ {1, 2, 4, 6, 8}`. -/
private lemma eight_v2_le_three_n_w32 {n : ℕ} (hn1 : 1 ≤ n)
    (hne1 : n ≠ 1) (hne2 : n ≠ 2) (hne4 : n ≠ 4) (hne6 : n ≠ 6) (hne8 : n ≠ 8) :
    8 * (3 ^ n - 1).factorization 2 ≤ 3 * n := by
  rw [two_adic_lte_three_pow_sub_one_w32 n hn1]
  by_cases hodd : n % 2 = 1
  · simp only [hodd, ↓reduceIte]; omega
  · simp only [hodd, ↓reduceIte]
    set k := n.factorization 2
    have h2k_dvd : 2 ^ k ∣ n := Nat.ordProj_dvd n 2
    have h2k_le : 2 ^ k ≤ n := Nat.le_of_dvd (by omega) h2k_dvd
    by_cases hk1 : k ≤ 1
    · omega
    · by_cases hk2 : k = 2
      · rw [hk2] at h2k_dvd ⊢
        have h4d : 4 ∣ n := h2k_dvd
        omega
      · by_cases hk3 : k = 3
        · rw [hk3] at h2k_dvd ⊢
          have h8d : 8 ∣ n := h2k_dvd
          omega
        · have hk4 : 4 ≤ k := by omega
          have hpow : ∀ j : ℕ, 4 ≤ j → 16 + 8 * j ≤ 3 * 2 ^ j := by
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

/-- Pure-`ℕ` `3 * (1 + v_3(d)) ≤ d` for ALL even `d ≥ 4`. -/
private lemma three_one_add_v3_le_d_w32 {d : ℕ} (hd4 : 4 ≤ d) (hdev : d % 2 = 0) :
    3 * (1 + d.factorization 3) ≤ d := by
  set r := d.factorization 3
  have h3r_dvd : 3 ^ r ∣ d := Nat.ordProj_dvd d 3
  have h2_dvd : 2 ∣ d := by omega
  have hcop : Nat.Coprime 2 (3 ^ r) := (by decide : Nat.Coprime 2 3).pow_right r
  have h23r_le : 2 * 3 ^ r ≤ d := Nat.le_of_dvd (by omega) (hcop.mul_dvd_of_dvd_of_dvd h2_dvd h3r_dvd)
  by_cases hr0 : r = 0
  · rw [hr0]; omega
  · have hr1 : 1 ≤ r := by omega
    have hpow : ∀ j : ℕ, 1 ≤ j → 3 * (1 + j) ≤ 2 * 3 ^ j := by
      intro j hj
      induction j with
      | zero => omega
      | succ j' ih =>
        by_cases hj0 : j' = 0
        · subst hj0; decide
        · have hih := ih (by omega)
          have h3j : 3 ≤ 3 ^ j' := calc 3 = 3 ^ 1 := (pow_one 3).symm
            _ ≤ 3 ^ j' := Nat.pow_le_pow_right (by decide) (by omega)
          rw [pow_succ]; omega
    exact le_trans (hpow r hr1) h23r_le

/-- Pure-`ℕ` pair-accounting inequality for ALL odd `s ≥ 11`:
`104 + 25 * v_2(s - 1) ≤ 12 * s` (sharp equality `204 = 204` at `s = 17`!). -/
private lemma pair_accounting_twelve_s_w32 {s : ℕ} (hs11 : 11 ≤ s) (hs_odd : s % 2 = 1) :
    104 + 25 * (s - 1).factorization 2 ≤ 12 * s := by
  set k := (s - 1).factorization 2
  have h2k_dvd : 2 ^ k ∣ s - 1 := Nat.ordProj_dvd (s - 1) 2
  have h2k_le : 2 ^ k ≤ s - 1 := Nat.le_of_dvd (by omega) h2k_dvd
  by_cases hk1 : k ≤ 1
  · omega
  · by_cases hk2 : k = 2
    · rw [hk2] at h2k_dvd ⊢
      have h4d : 4 ∣ s - 1 := h2k_dvd
      omega
    · by_cases hk3 : k = 3
      · rw [hk3] at h2k_dvd ⊢
        have h8d : 8 ∣ s - 1 := h2k_dvd
        omega
      · by_cases hk4 : k = 4
        · rw [hk4] at h2k_dvd ⊢
          have h16d : 16 ∣ s - 1 := h2k_dvd
          omega
        · have hk5 : 5 ≤ k := by omega
          have hpow : ∀ j : ℕ, 5 ≤ j → 92 + 25 * j ≤ 12 * 2 ^ j := by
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

private lemma three_pow_mod8_w32 (n : ℕ) :
    3 ^ n % 8 = if n % 2 = 0 then 1 else 3 := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    by_cases hk : k % 2 = 0
    · simp [hk, show (k + 1) % 2 ≠ 0 by omega]
    · simp [hk, show (k + 1) % 2 = 0 by omega]

private lemma two_pow_mod3_eq_one_iff_even_w32 (u : ℕ) :
    2 ^ u % 3 = 1 ↔ u % 2 = 0 := by
  have hmod : 2 ^ u % 3 = if u % 2 = 0 then 1 else 2 := by
    induction u with
    | zero => decide
    | succ k ih =>
      rw [pow_succ, Nat.mul_mod, ih]
      by_cases hk : k % 2 = 0
      · simp [hk, show (k + 1) % 2 ≠ 0 by omega]
      · simp [hk, show (k + 1) % 2 = 0 by omega]
  rw [hmod]
  split_ifs with h <;> simp [h]

private lemma prime_not_dvd_two_pow_mul_three_pow_w32 {q a e : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) :
    ¬(q ∣ 2 ^ a * 3 ^ e) := by
  intro hd
  rcases hq.dvd_mul.mp hd with h2 | h3
  · have := Nat.le_of_dvd (by decide) (hq.dvd_of_dvd_pow h2); omega
  · have := Nat.le_of_dvd (by decide) (hq.dvd_of_dvd_pow h3); omega

/-- Universal `3`-adic non-resonance bound on `{2, 3}`-smooth steps:
whenever `q_i = 3^{e_i}` and `3 ≤ a_i + e_i`, we have `3 * v_3(x_{next i} + 1) ≤ c.d i`! -/
private lemma smooth_three_v3_le_d_w32 {m : ℕ} (c : MCircuitW32 m) (i : Fin m)
    {ei : ℕ} (hqi : valleyQuotW32 c i = 3 ^ ei) (hn3 : 3 ≤ c.a i + ei) :
    3 * valleyV3W32 c (nextIdxW32 c.hm i) ≤ c.d i := by
  set n := c.a i + ei
  have hstep := valley_q_step_w32 c i
  rw [hqi] at hstep
  have h3n : 3 ^ (c.a i) * 3 ^ ei = 3 ^ n := by dsimp only [n]; rw [← pow_add]
  rw [h3n] at hstep
  have hodd_nx := c.hx_odd (nextIdxW32 c.hm i)
  have hx_ne : c.x (nextIdxW32 c.hm i) ≠ 0 := by have := c.hx_ge3 (nextIdxW32 c.hm i); omega
  have hd_eq : c.d i = (3 ^ n - 1).factorization 2 := by
    have hfac := congrArg (fun t => t.factorization 2) hstep
    rw [Nat.factorization_mul (by positivity) hx_ne, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by omega : ¬(2 ∣ c.x (nextIdxW32 c.hm i))),
      add_zero] at hfac
    exact hfac.symm
  have hadd := valley_q_step_add_one_w32 c i
  rw [hqi, h3n] at hadd
  have hnx1_ne : c.x (nextIdxW32 c.hm i) + 1 ≠ 0 := by omega
  have hv3_eq : valleyV3W32 c (nextIdxW32 c.hm i) =
      (3 ^ n + (2 ^ (c.d i) - 1)).factorization 3 := by
    have hfac := congrArg (fun t => t.factorization 3) hadd
    have h2v3 : (2 ^ (c.d i)).factorization 3 = 0 := by
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(3 ∣ 2)), mul_zero]
    rw [Nat.factorization_mul (by positivity) hnx1_ne, Finsupp.add_apply, h2v3, zero_add] at hfac
    exact hfac
  by_cases hdev : c.d i % 2 = 0
  · -- d_i is even ⇒ n must be even (`≥ 4`), so `d_i = 2 + v_2(n) ≥ 4` and `1 + v_3(d_i) < n`!
    have hn_even : n % 2 = 0 := by
      by_contra hno
      have h1 : (3 ^ n - 1).factorization 2 = 1 := by
        rw [two_adic_lte_three_pow_sub_one_w32 n (by omega)]
        simp [show n % 2 = 1 by omega]
      omega
    have hd_val : c.d i = 2 + n.factorization 2 := by
      rw [hd_eq, two_adic_lte_three_pow_sub_one_w32 n (by omega)]
      simp [show n % 2 ≠ 1 by omega]
    have hv2_ge1 : 1 ≤ n.factorization 2 :=
      Nat.Prime.factorization_pos_of_dvd Nat.prime_two (by omega) (by omega)
    have hd4 : 4 ≤ c.d i := by omega
    have h3v3_le : 3 * (1 + (c.d i).factorization 3) ≤ c.d i :=
      three_one_add_v3_le_d_w32 hd4 hdev
    have hd_le_np1 : c.d i ≤ n + 1 := by
      have h2k_le : 2 ^ (n.factorization 2) ≤ n :=
        Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n 2)
      have hk_lt : n.factorization 2 < 2 ^ (n.factorization 2) := Nat.lt_two_pow_self
      omega
    have hr_lt_n : 1 + (c.d i).factorization 3 < n := by omega
    set r := 1 + (c.d i).factorization 3
    have hr_eq : (2 ^ (c.d i) - 1).factorization 3 = r :=
      three_adic_lte_two_pow_sub_one_w32 (c.d i) (by omega) hdev
    have h2d_ne : 2 ^ (c.d i) - 1 ≠ 0 := by
      have : 2 ≤ 2 ^ (c.d i) := calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (c.d i) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have h3rp1_nd : ¬(3 ^ (r + 1) ∣ 2 ^ (c.d i) - 1) := by
      intro hdiv
      have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three h2d_ne).mp hdiv
      omega
    have h3rp1_dvd_3n : 3 ^ (r + 1) ∣ 3 ^ n := Nat.pow_dvd_pow 3 (by omega)
    have h3rp1_nd_sum : ¬(3 ^ (r + 1) ∣ 3 ^ n + (2 ^ (c.d i) - 1)) := fun h =>
      h3rp1_nd ((Nat.dvd_add_right h3rp1_dvd_3n).mp h)
    have hv3_le_r : valleyV3W32 c (nextIdxW32 c.hm i) ≤ r := by
      by_contra hgt
      have hge : r + 1 ≤ (3 ^ n + (2 ^ (c.d i) - 1)).factorization 3 := by omega
      exact h3rp1_nd_sum ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by positivity)).mpr hge)
    omega
  · -- d_i is odd ⇒ 3 ∤ 2^{d_i} - 1 ⇒ e_{next i} = 0!
    have hmod3 : 2 ^ (c.d i) % 3 = 2 := by
      have hnot1 : 2 ^ (c.d i) % 3 ≠ 1 := by
        rw [ne_eq, two_pow_mod3_eq_one_iff_even_w32]; exact hdev
      have hnd3 : ¬(3 ∣ 2 ^ (c.d i)) := fun h =>
        absurd (Nat.prime_three.dvd_of_dvd_pow h) (by decide)
      omega
    have h2d1 : 1 ≤ 2 ^ (c.d i) := Nat.one_le_pow _ _ (by decide)
    have h3nd : ¬(3 ∣ 3 ^ n + (2 ^ (c.d i) - 1)) := by
      have h3n_dvd : 3 ∣ 3 ^ n := dvd_pow_self 3 (by omega)
      intro hdiv
      have h3m := (Nat.dvd_add_right h3n_dvd).mp hdiv
      omega
    rw [hv3_eq, Nat.factorization_eq_zero_of_not_dvd h3nd]
    omega

-- ============================================================================
-- §2. HEADLINE THEOREM 1 — UNIVERSAL ALL-`m`, ALL-`K`, ALL-PRIME `p ≥ 5`
--     INFINITE VARYING-`D_j` `{2, 3, p·ℤ}`-SMOOTH MOD-`8` VALLEY EXCLUSION,
--     COMPLETE COMPOSITE ODD `D ≡ 5, 7 (mod 8)` (`3 ∤ D`) ODD-POWER TOWER
--     KILL (`[LN2B]` + `[LO2]`), & ZERO-MOD-`8` BOUNDED-DROP `d_j ≤ 2` KILL!
-- ============================================================================

/-- Exact `D ≡ 1, 3 (mod 8)` parity-forcing & `3 ≤ d_j` obstruction:
if `x_j + 1 = 2^{a_j} · 3^e · D` with `p ∣ D` (`p ≥ 5` prime, `3 ∤ D`) and
`x_{next j} + 1 = 2^{a'} · 3^{e'} · D'` with `D' = 1 ∨ p ∣ D'`, then
`D ≡ 1 (mod 8) → (a_j + e) even ∧ 3 ≤ d_j` and `D ≡ 3 (mod 8) → (a_j + e) odd ∧ 3 ≤ d_j`! -/
private lemma one_three_mod8_forces_d_ge3_w32 {m : ℕ} (c : MCircuitW32 m) (j : Fin m)
    {p e D e' D' : ℕ} (_hp : p.Prime) (hp5 : 5 ≤ p) (hpD : p ∣ D) (_h3nD : ¬(3 ∣ D))
    (hxj : c.x j + 1 = 2 ^ (c.a j) * 3 ^ e * D)
    (hx_nx : c.x (nextIdxW32 c.hm j) + 1 = 2 ^ (c.a (nextIdxW32 c.hm j)) * 3 ^ e' * D')
    (hD' : D' = 1 ∨ p ∣ D') :
    (D % 8 = 1 → (c.a j + e) % 2 = 0 ∧ 3 ≤ c.d j) ∧
    (D % 8 = 3 → (c.a j + e) % 2 = 1 ∧ 3 ≤ c.d j) := by
  set n := c.a j + e
  have hn1 : 1 ≤ n := by have := c.ha_pos j; omega
  have hD_pos : 5 ≤ D := le_trans hp5 (Nat.le_of_dvd (by
    by_contra h0; have : D = 0 := by omega
    rw [this, mul_zero] at hxj; omega) hpD)
  have hqj : valleyQuotW32 c j = 3 ^ e * D := by
    have hv := valley_eq_w32 c j; rw [hxj] at hv
    have hmul : 2 ^ (c.a j) * (3 ^ e * D) = 2 ^ (c.a j) * valleyQuotW32 c j := by
      rw [← mul_assoc, ← hv]
    exact (Nat.mul_left_cancel (by positivity : 0 < 2 ^ (c.a j)) hmul).symm
  have hst : 3 ^ n * D - 1 = 2 ^ (c.d j) * c.x (nextIdxW32 c.hm j) := by
    have hs := valley_q_step_w32 c j; rw [hqj] at hs
    have hmul : 3 ^ (c.a j) * (3 ^ e * D) = 3 ^ n * D := by dsimp only [n]; rw [pow_add]; ring
    rwa [hmul] at hs
  have h1 : 1 ≤ 3 ^ n * D := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
  -- Core contradiction whenever (3^n * D) % 8 = 3: forces d_j = 1, D' = 1, e' = 0, a' = 1 ⇒ x' = 1 < 3!
  have hnot_mod3 : (3 ^ n * D) % 8 ≠ 3 := by
    intro hmod3
    have hmod2 : (3 ^ n * D - 1) % 8 = 2 := by omega
    have hodd_x := c.hx_odd (nextIdxW32 c.hm j)
    have hd1 : c.d j = 1 := by
      by_contra hne1
      have hd2 : 2 ≤ c.d j := by have := c.hd_pos j; omega
      have h4d : 4 ∣ 3 ^ n * D - 1 := by
        rw [hst]; exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hd2) _
      omega
    rw [hd1, pow_one] at hst
    have h2x : 2 * (c.x (nextIdxW32 c.hm j) + 1) = 3 ^ n * D + 1 := by omega
    -- p ∣ D ⇒ ¬(p ∣ 3^n * D + 1) ⇒ ¬(p ∣ x' + 1) ⇒ D' = 1!
    have hp_nd : ¬(p ∣ 3 ^ n * D + 1) := by
      intro hdiv
      have hp1 : p ∣ 1 := (Nat.dvd_add_right (dvd_mul_of_dvd_right hpD _)).mp hdiv
      have := Nat.le_of_dvd (by decide) hp1; omega
    have hD'1 : D' = 1 := by
      rcases hD' with rfl | hpD'
      · rfl
      · exfalso; apply hp_nd; rw [← h2x, hx_nx]
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hpD' _) _
    -- 3 ∣ 3^n * D ⇒ ¬(3 ∣ 3^n * D + 1) ⇒ e' = 0!
    have h3_nd : ¬(3 ∣ 3 ^ n * D + 1) := by
      intro hdiv
      have h31 : 3 ∣ 1 := (Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _)).mp hdiv
      exact absurd h31 (by decide)
    have he'0 : e' = 0 := by
      by_contra hne0
      apply h3_nd; rw [← h2x, hx_nx]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 3 hne0) _) _) _
    rw [he'0, hD'1, pow_zero, mul_one, mul_one] at hx_nx
    rw [hx_nx] at h2x
    -- 2 * 2^{a'} = 3^n * D + 1 ≡ 4 (mod 8) ⇒ a' = 1 ⇒ x' = 1 < 3!
    have ha'1 : c.a (nextIdxW32 c.hm j) = 1 := by
      by_contra hne1
      have ha'2 : 2 ≤ c.a (nextIdxW32 c.hm j) := by have := c.ha_pos (nextIdxW32 c.hm j); omega
      have h8d : 8 ∣ 2 * 2 ^ (c.a (nextIdxW32 c.hm j)) := by
        have h4d : 4 ∣ 2 ^ (c.a (nextIdxW32 c.hm j)) := Nat.pow_dvd_pow 2 ha'2
        obtain ⟨r, hr⟩ := h4d; exact ⟨r, by omega⟩
      rw [h2x] at h8d; omega
    rw [ha'1, pow_one] at hx_nx
    have := c.hx_ge3 (nextIdxW32 c.hm j); omega
  -- Helper: (3^n * D) % 8 = 1 ⇒ 3 ≤ c.d j!
  have hd_ge3_of_mod1 : (3 ^ n * D) % 8 = 1 → 3 ≤ c.d j := by
    intro hmod1
    have h8d : 8 ∣ 2 ^ (c.d j) * c.x (nextIdxW32 c.hm j) := by rw [← hst]; omega
    have hodd_x := c.hx_odd (nextIdxW32 c.hm j)
    have hcop : Nat.Coprime 8 (c.x (nextIdxW32 c.hm j)) := by
      have h2c : Nat.Coprime 2 (c.x (nextIdxW32 c.hm j)) :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
      simpa using h2c.pow_left 3
    have h8_pow : 2 ^ 3 ∣ 2 ^ (c.d j) := hcop.dvd_of_dvd_mul_right h8d
    have hne : 2 ^ (c.d j) ≠ 0 := by positivity
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne).mp h8_pow
    rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same] at hle
    exact hle
  have h3m := three_pow_mod8_w32 n
  constructor
  · intro hD1
    have hn_ev : n % 2 = 0 := by
      by_contra hno
      have h33 : 3 ^ n % 8 = 3 := by rw [h3m]; simp [hno]
      apply hnot_mod3; rw [Nat.mul_mod, h33, hD1]
    have hmod1 : (3 ^ n * D) % 8 = 1 := by
      have h31 : 3 ^ n % 8 = 1 := by rw [h3m]; simp [hn_ev]
      rw [Nat.mul_mod, h31, hD1]
    exact ⟨hn_ev, hd_ge3_of_mod1 hmod1⟩
  · intro hD3
    have hn_odd : n % 2 = 1 := by
      by_contra hnev
      have hn0 : n % 2 = 0 := by omega
      have h31 : 3 ^ n % 8 = 1 := by rw [h3m]; simp [hn0]
      apply hnot_mod3; rw [Nat.mul_mod, h31, hD3]
    have hmod1 : (3 ^ n * D) % 8 = 1 := by
      have h33 : 3 ^ n % 8 = 3 := by rw [h3m]; simp [show n % 2 ≠ 0 by omega]
      rw [Nat.mul_mod, h33, hD3]
    exact ⟨hn_odd, hd_ge3_of_mod1 hmod1⟩

/-- Helper: exclude small `{2, 3}`-smooth exponents `a_i + e_i ∈ {2, 4, 6, 8}`
under the all-prime `p ≥ 5` infinite varying-`D_j` hypothesis. -/
private lemma kill_small_smooth_n_w32 {m : ℕ} (c : MCircuitW32 m)
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {e D : Fin m → ℕ}
    (hx_eq : ∀ j : Fin m, c.x j + 1 = 2 ^ (c.a j) * 3 ^ (e j) * D j)
    (hD : ∀ j : Fin m, D j = 1 ∨ (p ∣ D j ∧ (D j % 8 = 5 ∨ D j % 8 = 7) ∧ ¬(3 ∣ D j))) :
    (∀ i : Fin m, D i = 1 → c.a i + e i ≠ 2) ∧
    (∀ i : Fin m, D i = 1 → c.a i + e i ≠ 4) ∧
    (∀ i : Fin m, D i = 1 → c.a i + e i ≠ 6) ∧
    (∀ i : Fin m, D i = 1 → c.a i + e i ≠ 8) := by
  have hD_odd : ∀ j : Fin m, D j % 2 = 1 := fun j => by
    rcases hD j with h1 | ⟨_, h57, _⟩ <;> omega
  have hq : ∀ j : Fin m, valleyQuotW32 c j = 3 ^ (e j) * D j := by
    intro j
    have hv := valley_eq_w32 c j; rw [hx_eq j] at hv
    have hmul : 2 ^ (c.a j) * (3 ^ (e j) * D j) = 2 ^ (c.a j) * valleyQuotW32 c j := by
      rw [← mul_assoc, ← hv]
    exact (Nat.mul_left_cancel (by positivity : 0 < 2 ^ (c.a j)) hmul).symm
  -- Helper: kill c.x i = 5!
  have hkill_x5 : ∀ i : Fin m, c.x i = 5 → False := by
    intro i hx5
    have hv := hx_eq i; rw [hx5] at hv
    have hD1 : D i = 1 := by
      rcases hD i with h1 | ⟨hpD, _, _⟩
      · exact h1
      · exfalso
        have hp6 : p ∣ 6 := by
          rw [show (6 : ℕ) = 5 + 1 by decide, hv]; exact dvd_mul_of_dvd_right hpD _
        have hle := Nat.le_of_dvd (by decide) hp6
        have hne5 : p ≠ 5 := fun h => by subst h; exact absurd hp6 (by decide)
        have hne6 : p ≠ 6 := fun h => by subst h; exact absurd hp (by decide)
        omega
    rw [hD1, mul_one] at hv
    have ha1 : c.a i = 1 := by
      have h1 := c.ha_pos i; have h2d : 2 ^ (c.a i) ∣ 6 := ⟨3 ^ (e i), hv⟩
      by_contra hne1
      exact absurd (dvd_trans (Nat.pow_dvd_pow 2 (by omega : 2 ≤ c.a i)) h2d) (by decide)
    rw [ha1] at hv
    have he1 : e i = 1 := by
      have : 3 ^ (e i) = 3 := by omega
      by_contra hne1
      by_cases h0 : e i = 0
      · rw [h0] at this; omega
      · have : 9 ≤ 3 ^ (e i) := calc 9 = 3 ^ 2 := by decide
          _ ≤ 3 ^ (e i) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
    have hs := valley_q_step_w32 c i
    rw [hq i, hD1, mul_one, ha1, he1] at hs; norm_num at hs
    have hdiv : c.x (nextIdxW32 c.hm i) ∣ 8 := ⟨2 ^ (c.d i), by rw [mul_comm]; exact hs⟩
    have := Nat.le_of_dvd (by decide) hdiv
    have := c.hx_ge3 (nextIdxW32 c.hm i); have := c.hx_odd (nextIdxW32 c.hm i)
    have hne3 : c.x (nextIdxW32 c.hm i) ≠ 3 := fun h => by rw [h] at hdiv; exact absurd hdiv (by decide)
    have hne5 : c.x (nextIdxW32 c.hm i) ≠ 5 := fun h => by rw [h] at hdiv; exact absurd hdiv (by decide)
    have hne7 : c.x (nextIdxW32 c.hm i) ≠ 7 := fun h => by rw [h] at hdiv; exact absurd hdiv (by decide)
    omega
  -- Helper: kill D i = 1 with c.a i + e i = 2!
  have hkill_n2 : ∀ i : Fin m, D i = 1 → c.a i + e i = 2 → False := by
    intro i hDi1 hn2
    have hs := valley_q_step_w32 c i
    rw [hq i, hDi1, mul_one, ← pow_add, hn2] at hs; norm_num at hs
    have hdiv : c.x (nextIdxW32 c.hm i) ∣ 8 := ⟨2 ^ (c.d i), by rw [mul_comm]; exact hs⟩
    have := Nat.le_of_dvd (by decide) hdiv
    have := c.hx_ge3 (nextIdxW32 c.hm i); have := c.hx_odd (nextIdxW32 c.hm i)
    have hne3 : c.x (nextIdxW32 c.hm i) ≠ 3 := fun h => by rw [h] at hdiv; exact absurd hdiv (by decide)
    have hne5 : c.x (nextIdxW32 c.hm i) ≠ 5 := fun h => by rw [h] at hdiv; exact absurd hdiv (by decide)
    have hne7 : c.x (nextIdxW32 c.hm i) ≠ 7 := fun h => by rw [h] at hdiv; exact absurd hdiv (by decide)
    omega
  -- Helper: kill D i = 1 with c.a i + e i = 4!
  have hkill_n4 : ∀ i : Fin m, D i = 1 → c.a i + e i = 4 → False := by
    intro i hDi1 hn4
    have hs := valley_q_step_w32 c i
    rw [hq i, hDi1, mul_one, ← pow_add, hn4] at hs
    have hodd := c.hx_odd (nextIdxW32 c.hm i)
    have hx_ne : c.x (nextIdxW32 c.hm i) ≠ 0 := by have := c.hx_ge3 (nextIdxW32 c.hm i); omega
    have hfac := congrArg (fun t => t.factorization 2) hs
    rw [Nat.factorization_mul (by positivity) hx_ne, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by omega : ¬(2 ∣ c.x (nextIdxW32 c.hm i))), add_zero] at hfac
    have h80 : (3 ^ 4 - 1).factorization 2 = 4 := by
      rw [show (3 ^ 4 - 1 : ℕ) = 2 ^ 4 * 5 by decide,
        Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(2 ∣ 5)), add_zero]
    have hd4 : c.d i = 4 := by omega
    rw [hd4] at hs; norm_num at hs
    exact hkill_x5 (nextIdxW32 c.hm i) (by omega)
  -- Helper: kill D i = 1 with c.a i + e i = 6!
  have hkill_n6 : ∀ i : Fin m, D i = 1 → c.a i + e i = 6 → False := by
    intro i hDi1 hn6
    have hs := valley_q_step_w32 c i
    rw [hq i, hDi1, mul_one, ← pow_add, hn6] at hs
    have hodd := c.hx_odd (nextIdxW32 c.hm i)
    have hx_ne : c.x (nextIdxW32 c.hm i) ≠ 0 := by have := c.hx_ge3 (nextIdxW32 c.hm i); omega
    have hfac := congrArg (fun t => t.factorization 2) hs
    rw [Nat.factorization_mul (by positivity) hx_ne, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by omega : ¬(2 ∣ c.x (nextIdxW32 c.hm i))), add_zero] at hfac
    have h728 : (3 ^ 6 - 1).factorization 2 = 3 := by
      rw [show (3 ^ 6 - 1 : ℕ) = 2 ^ 3 * 91 by decide,
        Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(2 ∣ 91)), add_zero]
    have hd3 : c.d i = 3 := by omega
    rw [hd3] at hs; norm_num at hs
    set i1 := nextIdxW32 c.hm i
    have hx91 : c.x i1 = 91 := by omega
    have hv1 := hx_eq i1; rw [hx91] at hv1
    rcases hD i1 with hD1_1 | ⟨hpD1, _, _⟩
    · rw [hD1_1, mul_one] at hv1
      have h23 : 23 ∣ 2 ^ (c.a i1) * 3 ^ (e i1) := ⟨4, by omega⟩
      exact prime_not_dvd_two_pow_mul_three_pow_w32 (by norm_num : Nat.Prime 23) (by decide) h23
    · -- 2^{a1} * 3^{e1} * D1 = 92 = 4 * 23 with 2 ∤ D1, 3 ∤ D1, p ∣ D1 ⇒ a1 = 2, e1 = 0, D1 = 23, p = 23!
      have he1_0 : e i1 = 0 := by
        by_contra hne0
        have : 3 ∣ 92 := by rw [show (92 : ℕ) = 91 + 1 by decide, hv1]
                            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 3 hne0) _) _
        exact absurd this (by decide)
      rw [he1_0, pow_zero, mul_one] at hv1
      have h23_dvd_D1 : 23 ∣ D i1 := by
        have h23 : 23 ∣ 2 ^ (c.a i1) * D i1 := ⟨4, by omega⟩
        have hcop : Nat.Coprime 23 (2 ^ (c.a i1)) := (by decide : Nat.Coprime 23 2).pow_right _
        exact hcop.dvd_of_dvd_mul_left h23
      have hD1_eq23 : D i1 = 23 := by
        have h2a_ge2 : 2 ≤ 2 ^ (c.a i1) := calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ (c.a i1) := Nat.pow_le_pow_right (by decide) (c.ha_pos i1)
        obtain ⟨k, hk⟩ := h23_dvd_D1
        have hodd1 := hD_odd i1
        have : k = 1 := by
          by_contra hkne1
          have hk3 : 3 ≤ k := by omega
          nlinarith
        omega
      have hp_eq23 : p = 23 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 23)).mp (hD1_eq23 ▸ hpD1)
      have ha1_2 : c.a i1 = 2 := by
        rw [hD1_eq23] at hv1
        have h4 : 2 ^ (c.a i1) = 2 ^ 2 := by omega
        exact Nat.pow_right_injective (by decide : 2 ≤ 2) h4
      -- Step i1 → i2: 3^2 * 23 - 1 = 206 = 2 * 103 ⇒ x_{i2} = 103 ⇒ x_{i2} + 1 = 104 = 8 * 13!
      have hs1 := valley_q_step_w32 c i1
      rw [hq i1, he1_0, hD1_eq23, ha1_2] at hs1; norm_num at hs1
      have hodd2 := c.hx_odd (nextIdxW32 c.hm i1)
      have hd1_1 : c.d i1 = 1 := by
        by_contra hne1
        have h4d : 4 ∣ 206 := dvd_trans (Nat.pow_dvd_pow 2 (show 2 ≤ c.d i1 by have := c.hd_pos i1; omega))
          ⟨c.x (nextIdxW32 c.hm i1), hs1⟩
        exact absurd h4d (by decide)
      rw [hd1_1] at hs1; norm_num at hs1
      set i2 := nextIdxW32 c.hm i1
      have hx103 : c.x i2 = 103 := by omega
      have hv2 := hx_eq i2; rw [hx103] at hv2
      have hD2_1 : D i2 = 1 := by
        rcases hD i2 with h1 | ⟨hpD2, _, _⟩
        · exact h1
        · exfalso
          have h23_104 : 23 ∣ 104 := by
            rw [show (104 : ℕ) = 103 + 1 by decide, hv2, ← hp_eq23]
            exact dvd_mul_of_dvd_right hpD2 _
          exact absurd h23_104 (by decide)
      rw [hD2_1, mul_one] at hv2
      have h13 : 13 ∣ 2 ^ (c.a i2) * 3 ^ (e i2) := ⟨8, by omega⟩
      exact prime_not_dvd_two_pow_mul_three_pow_w32 (by norm_num : Nat.Prime 13) (by decide) h13
  -- Helper: kill D i = 1 with c.a i + e i = 8!
  have hkill_n8 : ∀ i : Fin m, D i = 1 → c.a i + e i = 8 → False := by
    intro i hDi1 hn8
    have hs := valley_q_step_w32 c i
    rw [hq i, hDi1, mul_one, ← pow_add, hn8] at hs
    have hodd := c.hx_odd (nextIdxW32 c.hm i)
    have hx_ne : c.x (nextIdxW32 c.hm i) ≠ 0 := by have := c.hx_ge3 (nextIdxW32 c.hm i); omega
    have hfac := congrArg (fun t => t.factorization 2) hs
    rw [Nat.factorization_mul (by positivity) hx_ne, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by omega : ¬(2 ∣ c.x (nextIdxW32 c.hm i))), add_zero] at hfac
    have h6560 : (3 ^ 8 - 1).factorization 2 = 5 := by
      rw [show (3 ^ 8 - 1 : ℕ) = 2 ^ 5 * 205 by decide,
        Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(2 ∣ 205)), add_zero]
    have hd5 : c.d i = 5 := by omega
    rw [hd5] at hs; norm_num at hs
    set i1 := nextIdxW32 c.hm i
    have hx205 : c.x i1 = 205 := by omega
    have hv1 := hx_eq i1; rw [hx205] at hv1
    rcases hD i1 with hD1_1 | ⟨hpD1, _, _⟩
    · rw [hD1_1, mul_one] at hv1
      have h103 : 103 ∣ 2 ^ (c.a i1) * 3 ^ (e i1) := ⟨2, by omega⟩
      exact prime_not_dvd_two_pow_mul_three_pow_w32 (by norm_num : Nat.Prime 103) (by decide) h103
    · have he1_0 : e i1 = 0 := by
        by_contra hne0
        have : 3 ∣ 206 := by rw [show (206 : ℕ) = 205 + 1 by decide, hv1]
                             exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 3 hne0) _) _
        exact absurd this (by decide)
      rw [he1_0, pow_zero, mul_one] at hv1
      have h103_dvd_D1 : 103 ∣ D i1 := by
        have h103 : 103 ∣ 2 ^ (c.a i1) * D i1 := ⟨2, by omega⟩
        have hcop : Nat.Coprime 103 (2 ^ (c.a i1)) := (by decide : Nat.Coprime 103 2).pow_right _
        exact hcop.dvd_of_dvd_mul_left h103
      have hD1_eq103 : D i1 = 103 := by
        have h2a_ge2 : 2 ≤ 2 ^ (c.a i1) := calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ (c.a i1) := Nat.pow_le_pow_right (by decide) (c.ha_pos i1)
        obtain ⟨k, hk⟩ := h103_dvd_D1
        have hodd1 := hD_odd i1
        have : k = 1 := by
          by_contra hkne1
          have hk3 : 3 ≤ k := by omega
          nlinarith
        omega
      have hp_eq103 : p = 103 :=
        (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 103)).mp (hD1_eq103 ▸ hpD1)
      have ha1_1 : c.a i1 = 1 := by
        rw [hD1_eq103] at hv1
        have h2 : 2 ^ (c.a i1) = 2 ^ 1 := by omega
        exact Nat.pow_right_injective (by decide : 2 ≤ 2) h2
      -- Step i1 → i2: 3 * 103 - 1 = 308 = 4 * 77 ⇒ x_{i2} = 77 ⇒ x_{i2} + 1 = 78 = 2 * 3 * 13!
      have hs1 := valley_q_step_w32 c i1
      rw [hq i1, he1_0, hD1_eq103, ha1_1] at hs1; norm_num at hs1
      have hodd2 := c.hx_odd (nextIdxW32 c.hm i1)
      have hd1_2 : c.d i1 = 2 := by
        have hne1 : c.d i1 ≠ 1 := fun h => by rw [h] at hs1; omega
        have hlt3 : ¬(3 ≤ c.d i1) := fun h => by
          have h8d : 8 ∣ 308 := dvd_trans (Nat.pow_dvd_pow 2 h) ⟨c.x (nextIdxW32 c.hm i1), hs1⟩
          exact absurd h8d (by decide)
        have := c.hd_pos i1; omega
      rw [hd1_2] at hs1; norm_num at hs1
      set i2 := nextIdxW32 c.hm i1
      have hx77 : c.x i2 = 77 := by omega
      have hv2 := hx_eq i2; rw [hx77] at hv2
      have hD2_1 : D i2 = 1 := by
        rcases hD i2 with h1 | ⟨hpD2, _, _⟩
        · exact h1
        · exfalso
          have h103_78 : 103 ∣ 78 := by
            rw [show (78 : ℕ) = 77 + 1 by decide, hv2, ← hp_eq103]
            exact dvd_mul_of_dvd_right hpD2 _
          exact absurd h103_78 (by decide)
      rw [hD2_1, mul_one] at hv2
      have h13 : 13 ∣ 2 ^ (c.a i2) * 3 ^ (e i2) := ⟨6, by omega⟩
      exact prime_not_dvd_two_pow_mul_three_pow_w32 (by norm_num : Nat.Prime 13) (by decide) h13
  exact ⟨hkill_n2, hkill_n4, hkill_n6, hkill_n8⟩

/-- Master Catalan-Free Zero-Exception All-`m`, All-`K`, All-Prime `p ≥ 5`
Infinite Varying-`D_j` `{2, 3, p·ℤ}`-Smooth Mod-`8` Valley Exclusion! -/
private lemma all_prime_infinite_composite_five_seven_mod8_kill_w32 {m : ℕ} (c : MCircuitW32 m)
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {e D : Fin m → ℕ}
    (hx_eq : ∀ j : Fin m, c.x j + 1 = 2 ^ (c.a j) * 3 ^ (e j) * D j)
    (hD : ∀ j : Fin m, D j = 1 ∨ (p ∣ D j ∧ (D j % 8 = 5 ∨ D j % 8 = 7) ∧ ¬(3 ∣ D j))) :
    False := by
  have hD_odd : ∀ j : Fin m, D j % 2 = 1 := fun j => by
    rcases hD j with h1 | ⟨_, h57, _⟩ <;> omega
  have hD_nd3 : ∀ j : Fin m, ¬(3 ∣ D j) := fun j => by
    rcases hD j with h1 | ⟨_, _, h3⟩
    · rw [h1]; decide
    · exact h3
  have hD_pos : ∀ j : Fin m, 1 ≤ D j := fun j => by have := hD_odd j; omega
  have hq : ∀ j : Fin m, valleyQuotW32 c j = 3 ^ (e j) * D j := by
    intro j
    have hv := valley_eq_w32 c j; rw [hx_eq j] at hv
    have hmul : 2 ^ (c.a j) * (3 ^ (e j) * D j) = 2 ^ (c.a j) * valleyQuotW32 c j := by
      rw [← mul_assoc, ← hv]
    exact (Nat.mul_left_cancel (by positivity : 0 < 2 ^ (c.a j)) hmul).symm
  have he_v3 : ∀ j : Fin m, e j = valleyV3W32 c j := by
    intro j
    dsimp only [valleyV3W32]
    rw [hx_eq j, Nat.factorization_mul (by positivity) (by have := hD_pos j; omega),
      Nat.factorization_mul (by positivity) (by positivity),
      Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(3 ∣ 2)), mul_zero, zero_add,
      Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (hD_nd3 j), add_zero]
  obtain ⟨hkill_n2, hkill_n4, hkill_n6, hkill_n8⟩ := kill_small_smooth_n_w32 c hp hp5 hx_eq hD
  -- Define pair-accounting partition P ⊔ Q ⊔ R and linear functionals fL, fR!
  set P := Finset.univ.filter (fun j : Fin m => D j ≠ 1)
  set Q := P.image (nextIdxW32 c.hm)
  set R := Finset.univ \ (P ∪ Q)
  set fL : Fin m → ℕ := fun i => 21 * c.d i + 12 * e (nextIdxW32 c.hm i)
  set fR : Fin m → ℕ := fun i => 12 * (c.a i + e i)
  -- For EVERY j ∈ P: D (next j) = 1 AND fL j + fL (next j) ≤ fR j + fR (next j)!
  have hP_step : ∀ j ∈ P,
      D (nextIdxW32 c.hm j) = 1 ∧
      fL j + fL (nextIdxW32 c.hm j) ≤ fR j + fR (nextIdxW32 c.hm j) := by
    intro j hjP
    have hDj_ne1 : D j ≠ 1 := (Finset.mem_filter.mp hjP).2
    have hDj_prop : p ∣ D j ∧ (D j % 8 = 5 ∨ D j % 8 = 7) ∧ ¬(3 ∣ D j) := by
      rcases hD j with h1 | hprop
      · exact absurd h1 hDj_ne1
      · exact hprop
    obtain ⟨hpDj, h57, h3nDj⟩ := hDj_prop
    have hDj5 : 5 ≤ D j := le_trans hp5 (Nat.le_of_dvd (hD_pos j) hpDj)
    set n := c.a j + e j
    have hn1 : 1 ≤ n := by have := c.ha_pos j; omega
    set j1 := nextIdxW32 c.hm j
    have hst : 3 ^ n * D j - 1 = 2 ^ (c.d j) * c.x j1 := by
      have hs := valley_q_step_w32 c j; rw [hq j] at hs
      have hmul : 3 ^ (c.a j) * (3 ^ (e j) * D j) = 3 ^ n * D j := by dsimp only [n]; rw [pow_add]; ring
      rwa [hmul] at hs
    have h1 : 1 ≤ 3 ^ n * D j := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
    have h3m := three_pow_mod8_w32 n
    have hmod_lhs : (3 ^ n * D j - 1) % 8 = 6 ∨ (3 ^ n * D j - 1) % 8 = 4 := by
      have hmul_m : (3 ^ n * D j) % 8 = ((3 ^ n % 8) * (D j % 8)) % 8 := Nat.mul_mod _ _ 8
      rw [h3m] at hmul_m
      rcases h57 with h5 | h7
      · by_cases hne : n % 2 = 0 <;> simp [hne, h5] at hmul_m <;> omega
      · by_cases hne : n % 2 = 0 <;> simp [hne, h7] at hmul_m <;> omega
    have hodd_x1 := c.hx_odd j1
    have hd12 : c.d j = 1 ∨ c.d j = 2 := by
      rcases hmod_lhs with h6 | h4
      · left
        by_contra hne1
        have h4d : 4 ∣ 3 ^ n * D j - 1 := by
          rw [hst]; exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (show 2 ≤ c.d j by have := c.hd_pos j; omega)) _
        omega
      · right
        have hne1 : c.d j ≠ 1 := fun h => by rw [h, pow_one] at hst; omega
        have hlt3 : ¬(3 ≤ c.d j) := fun h => by
          have h8d : 8 ∣ 3 ^ n * D j - 1 := by
            rw [hst]; exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 h) _
          omega
        have := c.hd_pos j; omega
    -- Non-persistence: D j1 = 1!
    have hDj1_1 : D j1 = 1 := by
      rcases hD j1 with h1' | ⟨hpDj1, _, _⟩
      · exact h1'
      · exfalso
        have hadd := valley_q_step_add_one_w32 c j
        rw [hq j, show 3 ^ (c.a j) * (3 ^ (e j) * D j) = 3 ^ n * D j by dsimp only [n]; rw [pow_add]; ring] at hadd
        have hp_lhs : p ∣ 2 ^ (c.d j) * (c.x j1 + 1) := by
          rw [hx_eq j1]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hpDj1 _) _
        rw [hadd] at hp_lhs
        have hp_2dm1 : p ∣ 2 ^ (c.d j) - 1 :=
          (Nat.dvd_add_right (dvd_mul_of_dvd_right hpDj _)).mp hp_lhs
        rcases hd12 with hd1 | hd2
        · rw [hd1] at hp_2dm1; have := Nat.le_of_dvd (by decide) hp_2dm1; omega
        · rw [hd2] at hp_2dm1; have := Nat.le_of_dvd (by decide) hp_2dm1; omega
    refine ⟨hDj1_1, ?_⟩
    have hadd := valley_q_step_add_one_w32 c j
    rw [hq j, show 3 ^ (c.a j) * (3 ^ (e j) * D j) = 3 ^ n * D j by dsimp only [n]; rw [pow_add]; ring] at hadd
    have hv1 := hx_eq j1; rw [hDj1_1, mul_one] at hv1
    have hmain : 2 ^ (c.a j1 + c.d j) * 3 ^ (e j1) = 3 ^ n * D j + (2 ^ (c.d j) - 1) := by
      have hL : 2 ^ (c.d j) * (c.x j1 + 1) = 2 ^ (c.a j1 + c.d j) * 3 ^ (e j1) := by
        rw [hv1, pow_add]; ring
      rw [← hL, hadd]
    rcases hd12 with hd1 | hd2
    · -- Case d_j = 1: e_{j1} = 0, a_{j1} ≥ 3 ODD ⇒ d_{j1} = 1, e_{j2} = 0 ⇒ 42 ≤ 48!
      rw [hd1] at hmain
      have he1_0 : e j1 = 0 := by
        by_contra hne0
        have h3L : 3 ∣ 2 ^ (c.a j1 + 1) * 3 ^ (e j1) := dvd_mul_of_dvd_right (dvd_pow_self 3 hne0) _
        rw [hmain] at h3L
        have : 3 ∣ 1 := (Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _)).mp h3L
        exact absurd this (by decide)
      rw [he1_0, pow_zero, mul_one] at hmain
      have ha1_odd : c.a j1 % 2 = 1 := by
        have hmod3 : 2 ^ (c.a j1 + 1) % 3 = 1 := by
          rw [hmain]
          have h3d : 3 ∣ 3 ^ n * D j := dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
          obtain ⟨k, hk⟩ := h3d; rw [hk]; omega
        have hev := (two_pow_mod3_eq_one_iff_even_w32 (c.a j1 + 1)).mp hmod3
        omega
      have ha1_ge3 : 3 ≤ c.a j1 := by
        have h16 : 16 ≤ 2 ^ (c.a j1 + 1) := by
          have h3n : 3 ≤ 3 ^ n := calc 3 = 3 ^ 1 := (pow_one 3).symm
            _ ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) hn1
          have : 15 ≤ 3 ^ n * D j := by nlinarith
          omega
        by_contra hlt3
        have : c.a j1 + 1 ≤ 3 := by omega
        have : 2 ^ (c.a j1 + 1) ≤ 8 := calc 2 ^ (c.a j1 + 1) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) this
          _ = 8 := by decide
        omega
      -- At j1: D j1 = 1, e j1 = 0, a j1 odd ≥ 3 ⇒ d j1 = 1 and e (next j1) = 0!
      have hd_j1 : c.d j1 = 1 := by
        have hs1 := valley_q_step_w32 c j1
        rw [hq j1, hDj1_1, he1_0, pow_zero, mul_one, mul_one] at hs1
        have hodd2 := c.hx_odd (nextIdxW32 c.hm j1)
        have hx2_ne : c.x (nextIdxW32 c.hm j1) ≠ 0 := by have := c.hx_ge3 (nextIdxW32 c.hm j1); omega
        have hfac := congrArg (fun t => t.factorization 2) hs1
        rw [Nat.factorization_mul (by positivity) hx2_ne, Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd (by omega : ¬(2 ∣ c.x (nextIdxW32 c.hm j1))),
          add_zero, two_adic_lte_three_pow_sub_one_w32 (c.a j1) (by omega)] at hfac
        simp only [ha1_odd, ↓reduceIte] at hfac
        exact hfac.symm
      have he_j2 : e (nextIdxW32 c.hm j1) = 0 := by
        have h3le := smooth_three_v3_le_d_w32 c j1 (by rw [hq j1, hDj1_1, mul_one]) (by omega)
        rw [← he_v3 (nextIdxW32 c.hm j1), hd_j1] at h3le; omega
      dsimp only [fL, fR]
      change 21 * c.d j + 12 * e j1 + (21 * c.d j1 + 12 * e (nextIdxW32 c.hm j1)) ≤
        12 * (c.a j + e j) + 12 * (c.a j1 + e j1)
      rw [hd1, he1_0, hd_j1, he_j2]; omega
    · -- Case d_j = 2: split n ≥ 2 vs n = 1!
      rw [hd2] at hmain
      by_cases hn2 : 2 ≤ n
      · -- Subcase d_j = 2, n ≥ 2: e_{j1} = 1, 2^{a1+2} = 3^{n-1}*D_j + 1 ⇒ a1 even ≥ 2!
        have h3sp : 3 ^ n * D j + (2 ^ 2 - 1) = 3 * (3 ^ (n - 1) * D j + 1) := by
          have : 3 ^ n = 3 * 3 ^ (n - 1) := by
            conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
            ring
          rw [this]; norm_num; ring
        rw [h3sp] at hmain
        have he1_1 : e j1 = 1 := by
          have h3L : 3 ∣ 2 ^ (c.a j1 + 2) * 3 ^ (e j1) := ⟨3 ^ (n - 1) * D j + 1, hmain⟩
          have he_pos : 1 ≤ e j1 := by
            by_contra h0; have : e j1 = 0 := by omega
            rw [this, pow_zero, mul_one] at h3L
            exact absurd (Nat.prime_three.dvd_of_dvd_pow h3L) (by decide)
          by_contra hne1
          have h9L : 9 ∣ 2 ^ (c.a j1 + 2) * 3 ^ (e j1) :=
            dvd_mul_of_dvd_right (Nat.pow_dvd_pow 3 (by omega : 2 ≤ e j1)) _
          rw [hmain] at h9L
          have h3R : 3 ∣ 3 ^ (n - 1) * D j + 1 := by obtain ⟨k, hk⟩ := h9L; exact ⟨k, by omega⟩
          have h3nm1 : 3 ∣ 3 ^ (n - 1) * D j := dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
          exact absurd ((Nat.dvd_add_right h3nm1).mp h3R) (by decide)
        rw [he1_1, pow_one] at hmain
        have hpow_eq : 2 ^ (c.a j1 + 2) = 3 ^ (n - 1) * D j + 1 := by omega
        have ha1_ev : c.a j1 % 2 = 0 := by
          have hmod3 : 2 ^ (c.a j1 + 2) % 3 = 1 := by
            rw [hpow_eq]
            have h3d : 3 ∣ 3 ^ (n - 1) * D j := dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
            obtain ⟨k, hk⟩ := h3d; rw [hk]; omega
          have hev := (two_pow_mod3_eq_one_iff_even_w32 (c.a j1 + 2)).mp hmod3
          omega
        have ha1_ge2 : 2 ≤ c.a j1 := by
          have h16 : 16 ≤ 2 ^ (c.a j1 + 2) := by
            have h3nm1 : 3 ≤ 3 ^ (n - 1) := calc 3 = 3 ^ 1 := (pow_one 3).symm
              _ ≤ 3 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
            have : 15 ≤ 3 ^ (n - 1) * D j := by nlinarith
            omega
          by_contra hlt2
          have : c.a j1 + 2 ≤ 3 := by omega
          have : 2 ^ (c.a j1 + 2) ≤ 8 := calc 2 ^ (c.a j1 + 2) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) this
            _ = 8 := by decide
          omega
        -- Kill a_{j1} = 2 (forces n = 2, D j = 5, p = 5, n_{j1} = 3 ⇒ x_{j2} = 13 ⇒ 14 = 2*7, dead!)
        have ha1_ne2 : c.a j1 ≠ 2 := by
          intro ha1_2
          rw [ha1_2] at hpow_eq; norm_num at hpow_eq
          have hDj_eq5 : D j = 5 := by
            have h3nm1 : 3 ≤ 3 ^ (n - 1) := calc 3 = 3 ^ 1 := (pow_one 3).symm
              _ ≤ 3 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
            nlinarith
          have hp_eq5 : p = 5 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5)).mp (hDj_eq5 ▸ hpDj)
          have hs1 := valley_q_step_w32 c j1
          rw [hq j1, hDj1_1, mul_one, ha1_2, he1_1] at hs1; norm_num at hs1
          have hodd2 := c.hx_odd (nextIdxW32 c.hm j1)
          have hd_j1 : c.d j1 = 1 := by
            by_contra hne1
            have h4d : 4 ∣ 26 := dvd_trans (Nat.pow_dvd_pow 2 (show 2 ≤ c.d j1 by have := c.hd_pos j1; omega))
              ⟨c.x (nextIdxW32 c.hm j1), hs1⟩
            exact absurd h4d (by decide)
          rw [hd_j1] at hs1; norm_num at hs1
          set j2 := nextIdxW32 c.hm j1
          have hx13 : c.x j2 = 13 := by omega
          have hv2 := hx_eq j2; rw [hx13] at hv2
          have hD2_1 : D j2 = 1 := by
            rcases hD j2 with h1' | ⟨hpD2, _, _⟩
            · exact h1'
            · exfalso
              have h5_14 : 5 ∣ 14 := by
                rw [show (14 : ℕ) = 13 + 1 by decide, hv2, ← hp_eq5]
                exact dvd_mul_of_dvd_right hpD2 _
              exact absurd h5_14 (by decide)
          rw [hD2_1, mul_one] at hv2
          have h7 : 7 ∣ 2 ^ (c.a j2) * 3 ^ (e j2) := ⟨2, by omega⟩
          exact prime_not_dvd_two_pow_mul_three_pow_w32 (by norm_num : Nat.Prime 7) (by decide) h7
        have ha1_ge4 : 4 ≤ c.a j1 := by omega
        -- At j1: n_{j1} = a1 + 1 is ODD ≥ 5 ⇒ d_{j1} = 1, e_{j2} = 0 ⇒ 75 ≤ 84!
        have hd_j1 : c.d j1 = 1 := by
          have hs1 := valley_q_step_w32 c j1
          rw [hq j1, hDj1_1, mul_one, ← pow_add] at hs1
          have hodd2 := c.hx_odd (nextIdxW32 c.hm j1)
          have hx2_ne : c.x (nextIdxW32 c.hm j1) ≠ 0 := by have := c.hx_ge3 (nextIdxW32 c.hm j1); omega
          have hfac := congrArg (fun t => t.factorization 2) hs1
          rw [Nat.factorization_mul (by positivity) hx2_ne, Finsupp.add_apply,
            Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd (by omega : ¬(2 ∣ c.x (nextIdxW32 c.hm j1))),
            add_zero, two_adic_lte_three_pow_sub_one_w32 (c.a j1 + e j1) (by omega)] at hfac
          simp only [show (c.a j1 + e j1) % 2 = 1 by omega, ↓reduceIte] at hfac
          exact hfac.symm
        have he_j2 : e (nextIdxW32 c.hm j1) = 0 := by
          have h3le := smooth_three_v3_le_d_w32 c j1 (by rw [hq j1, hDj1_1, mul_one]) (by omega)
          rw [← he_v3 (nextIdxW32 c.hm j1), hd_j1] at h3le; omega
        dsimp only [fL, fR]
        change 21 * c.d j + 12 * e j1 + (21 * c.d j1 + 12 * e (nextIdxW32 c.hm j1)) ≤
          12 * (c.a j + e j) + 12 * (c.a j1 + e j1)
        rw [hd2, he1_1, hd_j1, he_j2]; omega
      · -- Subcase d_j = 2, n = 1 (a_j = 1, e_j = 0, D_j ≡ 7 mod 8): D_j + 1 = 2^s (s ODD ≥ 11)!
        have hn_eq1 : n = 1 := by omega
        have ha_eq1 : c.a j = 1 := by have := c.ha_pos j; omega
        have he_eq0 : e j = 0 := by omega
        have hxj : c.x j = 2 * D j - 1 := by
          have hv := hx_eq j; rw [ha_eq1, he_eq0] at hv; norm_num at hv; omega
        have hDj_mod3 : D j % 3 = 1 := by
          have hnd3 := circuit_three_not_dvd_x_w32 c j
          rw [hxj] at hnd3; omega
        rw [hn_eq1, pow_one] at hmain
        have hmain3 : 2 ^ (c.a j1 + 2) * 3 ^ (e j1) = 3 * (D j + 1) := by omega
        have he1_1 : e j1 = 1 := by
          have h3L : 3 ∣ 2 ^ (c.a j1 + 2) * 3 ^ (e j1) := ⟨D j + 1, hmain3⟩
          have he_pos : 1 ≤ e j1 := by
            by_contra h0; have : e j1 = 0 := by omega
            rw [this, pow_zero, mul_one] at h3L
            exact absurd (Nat.prime_three.dvd_of_dvd_pow h3L) (by decide)
          by_contra hne1
          have h9L : 9 ∣ 2 ^ (c.a j1 + 2) * 3 ^ (e j1) :=
            dvd_mul_of_dvd_right (Nat.pow_dvd_pow 3 (by omega : 2 ≤ e j1)) _
          rw [hmain3] at h9L; obtain ⟨k, hk⟩ := h9L; omega
        rw [he1_1, pow_one] at hmain3
        set s := c.a j1 + 2
        have hDj_mers : D j + 1 = 2 ^ s := by omega
        have hs3 : 3 ≤ s := by have := c.ha_pos j1; omega
        have hs_odd : s % 2 = 1 := by
          by_contra hev
          have h2s : 2 ∣ s := by omega
          have h3d : 3 ∣ 2 ^ s - 1 := by simpa using two_pow_sub_one_dvd_of_dvd_w32 h2s
          have hDj_eq : D j = 2 ^ s - 1 := by omega
          exact h3nDj (hDj_eq ▸ h3d)
        -- Kill the ONLY FOUR small odd cases s ∈ {3, 5, 7, 9}!
        have hs11 : 11 ≤ s := by
          by_contra hlt11
          have hsc : s = 3 ∨ s = 5 ∨ s = 7 ∨ s = 9 := by omega
          have hnx_n : c.a j1 + e j1 = s - 1 := by omega
          rcases hsc with hs3' | hs5' | hs7' | hs9'
          · exact hkill_n2 j1 hDj1_1 (by omega)
          · exact hkill_n4 j1 hDj1_1 (by omega)
          · exact hkill_n6 j1 hDj1_1 (by omega)
          · exact hkill_n8 j1 hDj1_1 (by omega)
        -- For ALL odd s ≥ 11: n_{j1} = s - 1 (even ≥ 10), d_{j1} = 2 + v_2(s - 1), 3*e_{j2} ≤ d_{j1}!
        have hnx_n : c.a j1 + e j1 = s - 1 := by omega
        have hd_j1 : c.d j1 = 2 + (s - 1).factorization 2 := by
          have hs1 := valley_q_step_w32 c j1
          rw [hq j1, hDj1_1, mul_one, ← pow_add, hnx_n] at hs1
          have hodd2 := c.hx_odd (nextIdxW32 c.hm j1)
          have hx2_ne : c.x (nextIdxW32 c.hm j1) ≠ 0 := by have := c.hx_ge3 (nextIdxW32 c.hm j1); omega
          have hfac := congrArg (fun t => t.factorization 2) hs1
          rw [Nat.factorization_mul (by positivity) hx2_ne, Finsupp.add_apply,
            Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd (by omega : ¬(2 ∣ c.x (nextIdxW32 c.hm j1))),
            add_zero, two_adic_lte_three_pow_sub_one_w32 (s - 1) (by omega)] at hfac
          simp only [show (s - 1) % 2 ≠ 1 by omega, ↓reduceIte] at hfac
          exact hfac.symm
        have h3e2 : 3 * e (nextIdxW32 c.hm j1) ≤ c.d j1 := by
          rw [he_v3 (nextIdxW32 c.hm j1)]
          exact smooth_three_v3_le_d_w32 c j1 (by rw [hq j1, hDj1_1, mul_one]) (by omega)
        have hbound := pair_accounting_twelve_s_w32 hs11 hs_odd
        dsimp only [fL, fR]
        change 21 * c.d j + 12 * e j1 + (21 * c.d j1 + 12 * e (nextIdxW32 c.hm j1)) ≤
          12 * (c.a j + e j) + 12 * (c.a j1 + e j1)
        rw [hd_j1] at h3e2
        rw [hnx_n, ha_eq1, he_eq0, hd2, he1_1, hd_j1]
        omega
  -- Disjointness of P and Q!
  have hdisj_PQ : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro x hxP hxQ
    obtain ⟨j, hjP, rfl⟩ := Finset.mem_image.mp hxQ
    have hnx1 := (hP_step j hjP).1
    have hx_ne1 : D (nextIdxW32 c.hm j) ≠ 1 := (Finset.mem_filter.mp hxP).2
    exact hx_ne1 hnx1
  -- For EVERY i ∈ R: D i = 1, n_i ∉ {1, 2, 4, 6, 8} ⇒ fL i ≤ fR i!
  have hR_le : ∀ i ∈ R, fL i ≤ fR i := by
    intro i hiR
    have hi_notP : i ∉ P := fun h => (Finset.mem_sdiff.mp hiR).2 (Finset.mem_union_left Q h)
    have hDi1 : D i = 1 := by
      by_contra hne1; exact hi_notP (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne1⟩)
    have hn_ne1 : c.a i + e i ≠ 1 := by
      intro h1
      have ha1 : c.a i = 1 := by have := c.ha_pos i; omega
      have he0 : e i = 0 := by omega
      have hv := hx_eq i; rw [ha1, he0, hDi1] at hv; norm_num at hv
      have := c.hx_ge3 i; omega
    have hn_ne2 : c.a i + e i ≠ 2 := hkill_n2 i hDi1
    have hn_ne4 : c.a i + e i ≠ 4 := hkill_n4 i hDi1
    have hn_ne6 : c.a i + e i ≠ 6 := hkill_n6 i hDi1
    have hn_ne8 : c.a i + e i ≠ 8 := hkill_n8 i hDi1
    have hd_eq : c.d i = (3 ^ (c.a i + e i) - 1).factorization 2 := by
      have hs := valley_q_step_w32 c i
      rw [hq i, hDi1, mul_one, ← pow_add] at hs
      have hodd := c.hx_odd (nextIdxW32 c.hm i)
      have hx_ne : c.x (nextIdxW32 c.hm i) ≠ 0 := by have := c.hx_ge3 (nextIdxW32 c.hm i); omega
      have hfac := congrArg (fun t => t.factorization 2) hs
      rw [Nat.factorization_mul (by positivity) hx_ne, Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by omega : ¬(2 ∣ c.x (nextIdxW32 c.hm i))), add_zero] at hfac
      exact hfac.symm
    have h8d : 8 * c.d i ≤ 3 * (c.a i + e i) := by
      rw [hd_eq]
      exact eight_v2_le_three_n_w32 (by have := c.ha_pos i; omega) hn_ne1 hn_ne2 hn_ne4 hn_ne6 hn_ne8
    have h3e : 3 * e (nextIdxW32 c.hm i) ≤ c.d i := by
      rw [he_v3 (nextIdxW32 c.hm i)]
      exact smooth_three_v3_le_d_w32 c i (by rw [hq i, hDi1, mul_one]) (by have := c.ha_pos i; omega)
    dsimp only [fL, fR]; omega
  -- Sum fL ≤ fR over Finset.univ = (P ∪ Q) ⊔ R ⇒ 21*B + 12*E ≤ 12*K + 12*E ⇒ 7*B ≤ 4*K ⇒ False!
  have hPQ_sum : ∑ i ∈ P ∪ Q, fL i ≤ ∑ i ∈ P ∪ Q, fR i := by
    rw [Finset.sum_union hdisj_PQ, Finset.sum_union hdisj_PQ,
      Finset.sum_image (fun x _ y _ hxy => (nextIdx_bijective_w32 c.hm).injective hxy),
      Finset.sum_image (fun x _ y _ hxy => (nextIdx_bijective_w32 c.hm).injective hxy),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun j hj => (hP_step j hj).2)
  have hR_sum : ∑ i ∈ R, fL i ≤ ∑ i ∈ R, fR i := Finset.sum_le_sum hR_le
  have htot : ∑ i : Fin m, fL i ≤ ∑ i : Fin m, fR i := by
    have hpartL := Finset.sum_union (s₁ := P ∪ Q) (s₂ := R) disjoint_sdiff_self_right (f := fL)
    have hpartR := Finset.sum_union (s₁ := P ∪ Q) (s₂ := R) disjoint_sdiff_self_right (f := fR)
    have huniv : (P ∪ Q) ∪ R = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
    rw [huniv] at hpartL hpartR
    rw [hpartL, hpartR]
    exact Nat.add_le_add hPQ_sum hR_sum
  have hL_eval : ∑ i : Fin m, fL i = 21 * circuitSumDW32 c + 12 * (∑ i : Fin m, e i) := by
    dsimp only [fL]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hperm : ∑ i : Fin m, e (nextIdxW32 c.hm i) = ∑ i : Fin m, e i :=
      Fintype.sum_bijective (nextIdxW32 c.hm) (nextIdx_bijective_w32 c.hm) _ _ (fun _ => rfl)
    rw [hperm]; rfl
  have hR_eval : ∑ i : Fin m, fR i = 12 * circuitSumAW32 c + 12 * (∑ i : Fin m, e i) := by
    dsimp only [fR]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, mul_add]; rfl
  rw [hL_eval, hR_eval] at htot
  exact seven_B_le_four_K_contradiction_w32 c (by omega)

/-- **HEADLINE THEOREM 1 — UNIVERSAL CATALAN-FREE ALL-`m`, ALL-`K`, ALL-PRIME `p ≥ 5`
INFINITE VARYING-`D_j` `{2, 3, p·ℤ}`-SMOOTH MOD-`8` VALLEY EXCLUSION, COMPLETE COMPOSITE
ODD `D ≡ 5, 7 (mod 8)` (`3 ∤ D`) ODD-POWER TOWER KILL (`[LN2B]` + `[LO2]`), & ZERO-MOD-`8`
BOUNDED-DROP `d_j ≤ 2` KILL (100% ZERO-CENSUS!)**:
1. **Master All-Prime `p ≥ 5` Infinite Varying-`D_j` Kill** (100% of ALL primes `p ≥ 5`,
   including `p ≡ 1, 3 (mod 8)`!): NO `m`-circuit can have every valley satisfy
   `c.x j + 1 = 2^{a_j} · 3^{e_j} · D_j` with `D_j = 1 ∨ (p ∣ D_j ∧ D_j % 8 ∈ {5, 7} ∧ ¬(3 ∣ D_j))`.
2. **Complete Composite Odd `D ≡ 5, 7 (mod 8)` (`3 ∤ D`) Unbounded Odd-Power Tower Kill**
   (HALF of all `3`-coprime odd integers — prime OR composite, arbitrary `f_j ∈ {0} ∪ (2ℕ + 1)`!):
   NO `m`-circuit can have `c.x j + 1 = 2^{a_j} · 3^{e_j} · D^{f_j}` with `f_j = 0 ∨ f_j % 2 = 1`.
3. **Complete Composite Odd `D ≡ 5, 7 (mod 8)` (`3 ∤ D`) `ε_j ≤ 1` Kill** (`[LN2B]` + `[LO2]`).
4. **Zero-Mod-`8` Bounded-Drop `d_j ≤ 2` All-Prime `p ≥ 5` Kill**: if `∀ j, c.d j ≤ 2`, NO
   `m`-circuit can have every `{2, 3}`-free valley part `D_j` satisfy `D_j = 1 ∨ p ∣ D_j`
   (for ANY mod-`8` residues of `D_j`!). -/
theorem universal_zero_census_all_prime_infinite_composite_five_seven_mod8_valley_exclusion :
    -- (1) Master All-Prime p ≥ 5 Infinite Varying-D_j Kill
    (∀ {m : ℕ} (c : MCircuitW32 m) {p : ℕ}, p.Prime → 5 ≤ p →
      ¬(∀ j : Fin m, ∃ e D : ℕ, c.x j + 1 = 2 ^ (c.a j) * 3 ^ e * D ∧
        (D = 1 ∨ (p ∣ D ∧ (D % 8 = 5 ∨ D % 8 = 7) ∧ ¬(3 ∣ D))))) ∧
    -- (2) Complete Composite Odd D ≡ 5, 7 (mod 8) (3 ∤ D) Unbounded Odd-Power Tower Kill
    (∀ {m : ℕ} (c : MCircuitW32 m) {D : ℕ}, (D % 8 = 5 ∨ D % 8 = 7) → ¬(3 ∣ D) →
      ¬(∀ j : Fin m, ∃ e f : ℕ, (f = 0 ∨ f % 2 = 1) ∧ c.x j + 1 = 2 ^ (c.a j) * 3 ^ e * D ^ f)) ∧
    -- (3) Complete Composite Odd D ≡ 5, 7 (mod 8) (3 ∤ D) ε_j ≤ 1 Kill ([LN2B] + [LO2])
    (∀ {m : ℕ} (c : MCircuitW32 m) {D : ℕ}, (D % 8 = 5 ∨ D % 8 = 7) → ¬(3 ∣ D) →
      ¬(∀ j : Fin m, ∃ e ε : ℕ, ε ≤ 1 ∧ c.x j + 1 = 2 ^ (c.a j) * 3 ^ e * D ^ ε)) ∧
    -- (4) Zero-Mod-8 Bounded-Drop d_j ≤ 2 All-Prime p ≥ 5 Kill
    (∀ {m : ℕ} (c : MCircuitW32 m) {p : ℕ}, p.Prime → 5 ≤ p → (∀ j : Fin m, c.d j ≤ 2) →
      ¬(∀ j : Fin m, ∃ e D : ℕ, c.x j + 1 = 2 ^ (c.a j) * 3 ^ e * D ∧
        ¬(2 ∣ D) ∧ ¬(3 ∣ D) ∧ (D = 1 ∨ p ∣ D))) := by
  have h1 : ∀ {m : ℕ} (c : MCircuitW32 m) {p : ℕ}, p.Prime → 5 ≤ p →
      ¬(∀ j : Fin m, ∃ e D : ℕ, c.x j + 1 = 2 ^ (c.a j) * 3 ^ e * D ∧
        (D = 1 ∨ (p ∣ D ∧ (D % 8 = 5 ∨ D % 8 = 7) ∧ ¬(3 ∣ D)))) := by
    intro m c p hp hp5 hall
    choose e D hx_eq hD using hall
    exact all_prime_infinite_composite_five_seven_mod8_kill_w32 c hp hp5 hx_eq hD
  have h2 : ∀ {m : ℕ} (c : MCircuitW32 m) {D : ℕ}, (D % 8 = 5 ∨ D % 8 = 7) → ¬(3 ∣ D) →
      ¬(∀ j : Fin m, ∃ e f : ℕ, (f = 0 ∨ f % 2 = 1) ∧ c.x j + 1 = 2 ^ (c.a j) * 3 ^ e * D ^ f) := by
    intro m c D h57 h3nD hall
    have hD5 : 5 ≤ D := by omega
    set p := D.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpD : p ∣ D := Nat.minFac_dvd D
    have hp5 : 5 ≤ p := by
      have hge2 := hp.two_le
      have hne2 : p ≠ 2 := fun h => by rw [h] at hpD; omega
      have hne3 : p ≠ 3 := fun h => by rw [h] at hpD; exact h3nD hpD
      have hne4 : p ≠ 4 := fun h => by rw [h] at hp; exact absurd hp (by decide)
      omega
    have hD_odd_pow : ∀ f : ℕ, f % 2 = 1 → D ^ f % 8 = D % 8 := by
      intro f hf
      obtain ⟨k, hk⟩ : ∃ k, f = 2 * k + 1 := ⟨f / 2, by omega⟩
      rw [hk, pow_succ, pow_mul]
      have hsq : D ^ 2 % 8 = 1 := by
        rw [sq, Nat.mul_mod]
        rcases h57 with h5 | h7
        · simp [h5]
        · simp [h7]
      have hpow : ∀ t : ℕ, (D ^ 2) ^ t % 8 = 1 := by
        intro t; induction t with | zero => simp | succ r ih => rw [pow_succ, Nat.mul_mod, ih, hsq]
      rw [Nat.mul_mod, hpow k]; omega
    apply h1 c hp hp5
    intro j
    obtain ⟨e, f, hf01, hx⟩ := hall j
    refine ⟨e, D ^ f, hx, ?_⟩
    rcases hf01 with rfl | hf_odd
    · left; simp
    · right
      refine ⟨dvd_trans hpD (dvd_pow_self D (by omega)), ?_, ?_⟩
      · rw [hD_odd_pow f hf_odd]; exact h57
      · intro h3f; exact h3nD (Nat.prime_three.dvd_of_dvd_pow h3f)
  have h3 : ∀ {m : ℕ} (c : MCircuitW32 m) {D : ℕ}, (D % 8 = 5 ∨ D % 8 = 7) → ¬(3 ∣ D) →
      ¬(∀ j : Fin m, ∃ e ε : ℕ, ε ≤ 1 ∧ c.x j + 1 = 2 ^ (c.a j) * 3 ^ e * D ^ ε) := by
    intro m c D h57 h3nD hall
    exact h2 c h57 h3nD (fun j => by
      obtain ⟨e, ε, hε1, hx⟩ := hall j
      exact ⟨e, ε, by omega, hx⟩)
  have h4 : ∀ {m : ℕ} (c : MCircuitW32 m) {p : ℕ}, p.Prime → 5 ≤ p → (∀ j : Fin m, c.d j ≤ 2) →
      ¬(∀ j : Fin m, ∃ e D : ℕ, c.x j + 1 = 2 ^ (c.a j) * 3 ^ e * D ∧
        ¬(2 ∣ D) ∧ ¬(3 ∣ D) ∧ (D = 1 ∨ p ∣ D)) := by
    intro m c p hp hp5 hd2 hall
    choose e D hx_eq h2nD h3nD hDp using hall
    apply h1 c hp hp5
    intro j
    refine ⟨e j, D j, hx_eq j, ?_⟩
    rcases hDp j with hD1 | hpD
    · exact Or.inl hD1
    · right
      refine ⟨hpD, ?_, h3nD j⟩
      have hobs := one_three_mod8_forces_d_ge3_w32 c j hp hp5 hpD (h3nD j)
        (hx_eq j) (hx_eq (nextIdxW32 c.hm j)) (hDp (nextIdxW32 c.hm j))
      have hd_le2 := hd2 j
      have hne1 : D j % 8 ≠ 1 := fun h => by have := (hobs.1 h).2; omega
      have hne3 : D j % 8 ≠ 3 := fun h => by have := (hobs.2 h).2; omega
      have hodd : D j % 2 = 1 := by have := h2nD j; omega
      omega
  exact ⟨h1, h2, h3, h4⟩

-- ============================================================================
-- §3. HEADLINE THEOREM 2 — UNIVERSAL `3`-ADIC VALLEY-EXPONENT LAW, `d_j = 2`
--     RIGIDITY, RESONANCE DIVISIBILITY OBSTRUCTION, `d_j ≤ 2` GLOBAL
--     `E = B - m` IDENTITY, & `d_j = 1` MOD-`8` DENSITY DICHOTOMY
--     (ZERO SMOOTHNESS ASSUMPTIONS!)
-- ============================================================================

/-- Pure-`ℕ` non-Archimedean ultrametric equality: if `v_p(a) ≠ v_p(b)` (`a, b ≠ 0`),
then `v_p(a + b) = min(v_p(a), v_p(b))`. -/
private lemma factorization_add_eq_min_of_ne_w32 {p a b : ℕ} (hp : p.Prime)
    (ha : a ≠ 0) (hb : b ≠ 0) (hne : a.factorization p ≠ b.factorization p) :
    (a + b).factorization p = min (a.factorization p) (b.factorization p) := by
  have hlt_case : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → x.factorization p < y.factorization p →
      (x + y).factorization p = x.factorization p := by
    intro x y hx hy hlt
    set k := x.factorization p
    have hpk_x : p ^ k ∣ x := Nat.ordProj_dvd x p
    have hpk1_y : p ^ (k + 1) ∣ y :=
      (Nat.Prime.pow_dvd_iff_le_factorization hp hy).mpr (by omega)
    have hpk_y : p ^ k ∣ y := dvd_trans (Nat.pow_dvd_pow p (by omega)) hpk1_y
    have hpk_sum : p ^ k ∣ x + y := dvd_add hpk_x hpk_y
    have hge : k ≤ (x + y).factorization p :=
      (Nat.Prime.pow_dvd_iff_le_factorization hp (by omega)).mp hpk_sum
    have hpk1_nx : ¬(p ^ (k + 1) ∣ x) := fun h => by
      have := (Nat.Prime.pow_dvd_iff_le_factorization hp hx).mp h; omega
    have hpk1_nsum : ¬(p ^ (k + 1) ∣ x + y) := fun h =>
      hpk1_nx ((Nat.dvd_add_left hpk1_y).mp h)
    have hle : (x + y).factorization p ≤ k := by
      by_contra hgt
      exact hpk1_nsum ((Nat.Prime.pow_dvd_iff_le_factorization hp (by omega)).mpr (by omega))
    omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [hlt_case a b ha hb hlt, min_eq_left (le_of_lt hlt)]
  · rw [add_comm, hlt_case b a hb ha hgt, min_eq_right (le_of_lt hgt)]

/-- Exact `3`-adic valuation of `3^{a_j} · q_j` equals `a_j + valleyV3W32 c j`. -/
private lemma v3_three_pow_mul_valleyQuot_w32 {m : ℕ} (c : MCircuitW32 m) (j : Fin m) :
    (3 ^ (c.a j) * valleyQuotW32 c j).factorization 3 = c.a j + valleyV3W32 c j := by
  have hv := valley_eq_w32 c j
  have hq_pos := valleyQuot_pos_w32 c j
  have hq_v3 : (valleyQuotW32 c j).factorization 3 = valleyV3W32 c j := by
    dsimp only [valleyV3W32]
    rw [← hv, Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(3 ∣ 2)), mul_zero, zero_add]
  rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
    Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same, hq_v3]

/-- **HEADLINE THEOREM 2 — UNIVERSAL `3`-ADIC VALLEY-EXPONENT LAW, `d_j = 2` RIGIDITY,
RESONANCE DIVISIBILITY OBSTRUCTION, `d_j ≤ 2` GLOBAL `E = B - m` IDENTITY, & `d_j = 1`
MOD-`8` DENSITY DICHOTOMY (`∀ m ≥ 1`, ZERO SMOOTHNESS ASSUMPTIONS!)**:
For EVERY `m ≥ 1` and EVERY nontrivial positive integer `3x + 1` `m`-circuit `c`
(with `e j := valleyV3W32 c j = (c.x j + 1).factorization 3`):
1. **Exact Parity–Mod-`3` `IFF`**:
   `(c.d j % 2 = 0 ↔ 3 ∣ c.x (next j) + 1) ∧ (c.d j % 2 = 0 ↔ c.x (next j) % 3 = 2) ∧ (c.d j % 2 = 1 ↔ e (next j) = 0)`.
2. **Exact `d_j = 2` Rigidity Law**: `c.d j = 2 → e (next j) = 1` (`c.x (next j) % 9 ≠ 8`)!
3. **Exact Non-Resonance `v_3` Transition & Resonance Divisibility Obstruction**:
   For every even `c.d j`:
   - `c.a j + e j ≠ 1 + (c.d j).factorization 3 → e (next j) = min (c.a j + e j) (1 + (c.d j).factorization 3)`,
   - `1 + (c.d j).factorization 3 < e (next j) → 4 ≤ c.d j ∧ c.a j + e j = 1 + (c.d j).factorization 3 ∧ 2 * 3 ^ (c.a j + e j - 1) ∣ c.d j`.
4. **Exact Global `d_j ≤ 2` Identity (`E = B - m`)**:
   - `(∀ j, c.d j ≤ 2) → (∑ j, e j) = circuitSumDW32 c - m ∧ (∑ j, e j) = (Finset.univ.filter (fun j => c.d j = 2)).card`,
   - `(∀ j, c.d j = 2) → 8 * m < 3 * circuitSumAW32 c ∧ (∀ j, e j = 1)`.
5. **Exact `d_j = 1` Mod-`8` Density Dichotomy & Zero-Smoothness All-Valley Mod-`8` Kills**:
   - `(∀ j, c.d j = 1) → (∀ j, e j = 0) ∧ 4 * m < 3 * circuitSumAW32 c ∧ 4 * circuitSumAW32 c < 7 * m ∧ m < 4 * (Finset.univ.filter (fun j => c.a j = 1)).card ∧ 1 ≤ (Finset.univ.filter (fun j => 2 ≤ c.a j)).card`,
   - `¬(∀ j, (3 ^ (c.a j) * valleyQuotW32 c j) % 8 = 7)`,
   - `¬(∀ j, (3 ^ (c.a j) * valleyQuotW32 c j) % 8 = 3)`. -/
theorem universal_zero_census_three_adic_valley_law_and_small_drop_dichotomy
    {m : ℕ} (c : MCircuitW32 m) :
    -- (1) Exact Parity–Mod-3 IFF
    (∀ j : Fin m,
      (c.d j % 2 = 0 ↔ 3 ∣ c.x (nextIdxW32 c.hm j) + 1) ∧
      (c.d j % 2 = 0 ↔ c.x (nextIdxW32 c.hm j) % 3 = 2) ∧
      (c.d j % 2 = 1 ↔ valleyV3W32 c (nextIdxW32 c.hm j) = 0)) ∧
    -- (2) Exact d_j = 2 Rigidity Law
    (∀ j : Fin m, c.d j = 2 →
      valleyV3W32 c (nextIdxW32 c.hm j) = 1 ∧ c.x (nextIdxW32 c.hm j) % 9 ≠ 8) ∧
    -- (3) Exact Non-Resonance v_3 Law & Resonance Divisibility Obstruction
    (∀ j : Fin m, c.d j % 2 = 0 →
      (c.a j + valleyV3W32 c j ≠ 1 + (c.d j).factorization 3 →
        valleyV3W32 c (nextIdxW32 c.hm j) = min (c.a j + valleyV3W32 c j) (1 + (c.d j).factorization 3)) ∧
      (1 + (c.d j).factorization 3 < valleyV3W32 c (nextIdxW32 c.hm j) →
        4 ≤ c.d j ∧ c.a j + valleyV3W32 c j = 1 + (c.d j).factorization 3 ∧
        2 * 3 ^ (c.a j + valleyV3W32 c j - 1) ∣ c.d j)) ∧
    -- (4) Exact Global d_j ≤ 2 Identity (E = B - m) & d_j = 2 Everywhere
    ((∀ j : Fin m, c.d j ≤ 2) →
      (∑ j : Fin m, valleyV3W32 c j) = circuitSumDW32 c - m ∧
      (∑ j : Fin m, valleyV3W32 c j) = (Finset.univ.filter (fun j : Fin m => c.d j = 2)).card) ∧
    ((∀ j : Fin m, c.d j = 2) →
      8 * m < 3 * circuitSumAW32 c ∧ (∀ j : Fin m, valleyV3W32 c j = 1)) ∧
    -- (5) Exact d_j = 1 Density Dichotomy & Zero-Smoothness All-Valley Mod-8 Kills
    ((∀ j : Fin m, c.d j = 1) →
      (∀ j : Fin m, valleyV3W32 c j = 0) ∧
      4 * m < 3 * circuitSumAW32 c ∧
      4 * circuitSumAW32 c < 7 * m ∧
      m < 4 * (Finset.univ.filter (fun j : Fin m => c.a j = 1)).card ∧
      1 ≤ (Finset.univ.filter (fun j : Fin m => 2 ≤ c.a j)).card) ∧
    ¬(∀ j : Fin m, (3 ^ (c.a j) * valleyQuotW32 c j) % 8 = 7) ∧
    ¬(∀ j : Fin m, (3 ^ (c.a j) * valleyQuotW32 c j) % 8 = 3) := by
  -- Helper: v_3(x_{next j} + 1) = v_3(3^{a_j} q_j + (2^{d_j} - 1))
  have hv3_sum : ∀ j : Fin m, valleyV3W32 c (nextIdxW32 c.hm j) =
      (3 ^ (c.a j) * valleyQuotW32 c j + (2 ^ (c.d j) - 1)).factorization 3 := by
    intro j
    have hadd := valley_q_step_add_one_w32 c j
    have hfac := congrArg (fun t => t.factorization 3) hadd
    have h2v3 : (2 ^ (c.d j)).factorization 3 = 0 := by
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(3 ∣ 2)), mul_zero]
    rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply, h2v3, zero_add] at hfac
    exact hfac
  -- (1) Exact Parity–Mod-3 IFF
  have h1 : ∀ j : Fin m,
      (c.d j % 2 = 0 ↔ 3 ∣ c.x (nextIdxW32 c.hm j) + 1) ∧
      (c.d j % 2 = 0 ↔ c.x (nextIdxW32 c.hm j) % 3 = 2) ∧
      (c.d j % 2 = 1 ↔ valleyV3W32 c (nextIdxW32 c.hm j) = 0) := by
    intro j
    have hadd := valley_q_step_add_one_w32 c j
    have h3n_dvd : 3 ∣ 3 ^ (c.a j) * valleyQuotW32 c j :=
      dvd_mul_of_dvd_left (dvd_pow_self 3 (by have := c.ha_pos j; omega)) _
    have hcop23 : Nat.Coprime (2 ^ (c.d j)) 3 := (by decide : Nat.Coprime 2 3).pow_left _
    have hiff_div : c.d j % 2 = 0 ↔ 3 ∣ c.x (nextIdxW32 c.hm j) + 1 := by
      constructor
      · intro hdev
        have h3_2d : 3 ∣ 2 ^ (c.d j) - 1 := by
          have := two_pow_sub_one_dvd_of_dvd_w32 (show 2 ∣ c.d j by omega)
          simpa using this
        have h3L : 3 ∣ 2 ^ (c.d j) * (c.x (nextIdxW32 c.hm j) + 1) := by
          rw [hadd]; exact dvd_add h3n_dvd h3_2d
        exact hcop23.symm.dvd_of_dvd_mul_left h3L
      · intro h3x
        have h3R : 3 ∣ 3 ^ (c.a j) * valleyQuotW32 c j + (2 ^ (c.d j) - 1) := by
          rw [← hadd]; exact dvd_mul_of_dvd_right h3x _
        have h3_2d : 3 ∣ 2 ^ (c.d j) - 1 := (Nat.dvd_add_right h3n_dvd).mp h3R
        have h2d1 : 1 ≤ 2 ^ (c.d j) := Nat.one_le_pow _ _ (by decide)
        exact (two_pow_mod3_eq_one_iff_even_w32 (c.d j)).mp (by omega)
    have hnd3 := circuit_three_not_dvd_x_w32 c (nextIdxW32 c.hm j)
    have hiff_mod : c.d j % 2 = 0 ↔ c.x (nextIdxW32 c.hm j) % 3 = 2 := by
      rw [hiff_div]; constructor <;> intro h <;> omega
    have hiff_v3 : c.d j % 2 = 1 ↔ valleyV3W32 c (nextIdxW32 c.hm j) = 0 := by
      constructor
      · intro hodd
        have hnd : ¬(3 ∣ c.x (nextIdxW32 c.hm j) + 1) := fun h => by
          have := hiff_div.mpr h; omega
        exact Nat.factorization_eq_zero_of_not_dvd hnd
      · intro hv0
        by_contra hne1
        have h3x : 3 ∣ c.x (nextIdxW32 c.hm j) + 1 := hiff_div.mp (by omega)
        have hpos : 1 ≤ valleyV3W32 c (nextIdxW32 c.hm j) :=
          Nat.Prime.factorization_pos_of_dvd Nat.prime_three (by omega) h3x
        omega
    exact ⟨hiff_div, hiff_mod, hiff_v3⟩
  -- (2) Exact d_j = 2 Rigidity Law
  have h2 : ∀ j : Fin m, c.d j = 2 →
      valleyV3W32 c (nextIdxW32 c.hm j) = 1 ∧ c.x (nextIdxW32 c.hm j) % 9 ≠ 8 := by
    intro j hd2
    have h3x : 3 ∣ c.x (nextIdxW32 c.hm j) + 1 := (h1 j).1.mp (by omega)
    have hge1 : 1 ≤ valleyV3W32 c (nextIdxW32 c.hm j) :=
      Nat.Prime.factorization_pos_of_dvd Nat.prime_three (by omega) h3x
    have h9nd : ¬(9 ∣ c.x (nextIdxW32 c.hm j) + 1) := by
      intro h9x
      have hadd := valley_q_step_add_one_w32 c j
      rw [hd2] at hadd
      have h9R : 9 ∣ 3 ^ (c.a j) * valleyQuotW32 c j + (2 ^ 2 - 1) := by
        rw [← hadd]; exact dvd_mul_of_dvd_right h9x _
      by_cases ha2 : 2 ≤ c.a j
      · have h9a : 9 ∣ 3 ^ (c.a j) * valleyQuotW32 c j :=
          dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 ha2) _
        have : 9 ∣ 3 := (Nat.dvd_add_right h9a).mp h9R
        exact absurd this (by decide)
      · have ha1 : c.a j = 1 := by have := c.ha_pos j; omega
        rw [ha1, pow_one] at h9R
        have h3q1 : 3 ∣ valleyQuotW32 c j + 1 := by
          obtain ⟨k, hk⟩ := h9R; exact ⟨k, by omega⟩
        have hv := valley_eq_w32 c j; rw [ha1, pow_one] at hv
        have h3xj : 3 ∣ c.x j := by obtain ⟨k, hk⟩ := h3q1; exact ⟨2 * k - 1, by omega⟩
        exact circuit_three_not_dvd_x_w32 c j h3xj
    have hle1 : valleyV3W32 c (nextIdxW32 c.hm j) ≤ 1 := by
      by_contra hgt
      dsimp only [valleyV3W32] at hgt
      have h9 : 3 ^ 2 ∣ c.x (nextIdxW32 c.hm j) + 1 :=
        (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by omega)).mpr (by omega)
      exact h9nd h9
    exact ⟨by omega, by omega⟩
  -- (3) Exact Non-Resonance v_3 Law & Resonance Divisibility Obstruction
  have h3 : ∀ j : Fin m, c.d j % 2 = 0 →
      (c.a j + valleyV3W32 c j ≠ 1 + (c.d j).factorization 3 →
        valleyV3W32 c (nextIdxW32 c.hm j) = min (c.a j + valleyV3W32 c j) (1 + (c.d j).factorization 3)) ∧
      (1 + (c.d j).factorization 3 < valleyV3W32 c (nextIdxW32 c.hm j) →
        4 ≤ c.d j ∧ c.a j + valleyV3W32 c j = 1 + (c.d j).factorization 3 ∧
        2 * 3 ^ (c.a j + valleyV3W32 c j - 1) ∣ c.d j) := by
    intro j hdev
    have hd2 : 2 ≤ c.d j := by have := c.hd_pos j; omega
    have hnonres : c.a j + valleyV3W32 c j ≠ 1 + (c.d j).factorization 3 →
        valleyV3W32 c (nextIdxW32 c.hm j) = min (c.a j + valleyV3W32 c j) (1 + (c.d j).factorization 3) := by
      intro hne
      rw [hv3_sum j]
      have ha_ne : 3 ^ (c.a j) * valleyQuotW32 c j ≠ 0 :=
        ne_of_gt (Nat.mul_pos (by positivity) (valleyQuot_pos_w32 c j))
      have hb_ne : 2 ^ (c.d j) - 1 ≠ 0 := by
        have : 4 ≤ 2 ^ (c.d j) := calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ (c.d j) := Nat.pow_le_pow_right (by decide) hd2
        omega
      have hv_a := v3_three_pow_mul_valleyQuot_w32 c j
      have hv_b := three_adic_lte_two_pow_sub_one_w32 (c.d j) hd2 hdev
      have hne' : (3 ^ (c.a j) * valleyQuotW32 c j).factorization 3 ≠ (2 ^ (c.d j) - 1).factorization 3 := by
        rw [hv_a, hv_b]; exact hne
      rw [factorization_add_eq_min_of_ne_w32 Nat.prime_three ha_ne hb_ne hne', hv_a, hv_b]
    refine ⟨hnonres, ?_⟩
    intro hgt
    have heq : c.a j + valleyV3W32 c j = 1 + (c.d j).factorization 3 := by
      by_contra hne
      have := hnonres hne
      have : min (c.a j + valleyV3W32 c j) (1 + (c.d j).factorization 3) ≤ 1 + (c.d j).factorization 3 :=
        min_le_right _ _
      omega
    have hd4 : 4 ≤ c.d j := by
      by_contra hlt4
      have hd_eq2 : c.d j = 2 := by omega
      have he1 := (h2 j hd_eq2).1
      rw [hd_eq2] at hgt
      have h2v3 : (2 : ℕ).factorization 3 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(3 ∣ 2))
      omega
    have h3r_dvd : 3 ^ (c.a j + valleyV3W32 c j - 1) ∣ c.d j := by
      have : c.a j + valleyV3W32 c j - 1 = (c.d j).factorization 3 := by omega
      rw [this]; exact Nat.ordProj_dvd (c.d j) 3
    have hcop : Nat.Coprime 2 (3 ^ (c.a j + valleyV3W32 c j - 1)) :=
      (by decide : Nat.Coprime 2 3).pow_right _
    exact ⟨hd4, heq, hcop.mul_dvd_of_dvd_of_dvd (by omega) h3r_dvd⟩
  -- (4) Exact Global d_j ≤ 2 Identity (E = B - m) & d_j = 2 Everywhere
  have h4a : (∀ j : Fin m, c.d j ≤ 2) →
      (∑ j : Fin m, valleyV3W32 c j) = circuitSumDW32 c - m ∧
      (∑ j : Fin m, valleyV3W32 c j) = (Finset.univ.filter (fun j : Fin m => c.d j = 2)).card := by
    intro hdle2
    have hstep_eq : ∀ j : Fin m, valleyV3W32 c (nextIdxW32 c.hm j) = c.d j - 1 := by
      intro j
      have hpos := c.hd_pos j; have hle := hdle2 j
      by_cases hd1 : c.d j = 1
      · rw [hd1]; exact (h1 j).2.2.mp (by omega)
      · have hd2 : c.d j = 2 := by omega
        rw [hd2]; exact (h2 j hd2).1
    have hstep_ite : ∀ j : Fin m, valleyV3W32 c (nextIdxW32 c.hm j) = if c.d j = 2 then 1 else 0 := by
      intro j; rw [hstep_eq j]; have := c.hd_pos j; have := hdle2 j
      split_ifs <;> omega
    have hperm : ∑ j : Fin m, valleyV3W32 c (nextIdxW32 c.hm j) = ∑ j : Fin m, valleyV3W32 c j :=
      Fintype.sum_bijective (nextIdxW32 c.hm) (nextIdx_bijective_w32 c.hm) _ _ (fun _ => rfl)
    have hE_B : ∑ j : Fin m, valleyV3W32 c j + m = circuitSumDW32 c := by
      rw [← hperm]
      have hsum : ∑ j : Fin m, (valleyV3W32 c (nextIdxW32 c.hm j) + 1) = ∑ j : Fin m, c.d j :=
        Finset.sum_congr rfl (fun j _ => by rw [hstep_eq j]; have := c.hd_pos j; omega)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one] at hsum
      exact hsum
    have hE_card : ∑ j : Fin m, valleyV3W32 c j = (Finset.univ.filter (fun j : Fin m => c.d j = 2)).card := by
      rw [← hperm]
      calc ∑ j : Fin m, valleyV3W32 c (nextIdxW32 c.hm j)
          = ∑ j : Fin m, (if c.d j = 2 then (1 : ℕ) else 0) := Finset.sum_congr rfl (fun j _ => hstep_ite j)
        _ = (Finset.univ.filter (fun j : Fin m => c.d j = 2)).card := by
            rw [Finset.sum_boole, Nat.cast_id]
    exact ⟨by omega, hE_card⟩
  have h4b : (∀ j : Fin m, c.d j = 2) →
      8 * m < 3 * circuitSumAW32 c ∧ (∀ j : Fin m, valleyV3W32 c j = 1) := by
    intro hd2
    have hB : circuitSumDW32 c = 2 * m := by
      dsimp only [circuitSumDW32]
      calc ∑ j : Fin m, c.d j = ∑ _j : Fin m, (2 : ℕ) := Finset.sum_congr rfl (fun j _ => hd2 j)
        _ = 2 * m := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    have h4B := circuit_four_B_lt_three_K_w32 c
    refine ⟨by omega, ?_⟩
    intro j
    obtain ⟨i, rfl⟩ := (nextIdx_bijective_w32 c.hm).surjective j
    exact (h2 i (hd2 i)).1
  -- (5) Exact d_j = 1 Density Dichotomy & Zero-Smoothness All-Valley Mod-8 Kills
  have h5a : (∀ j : Fin m, c.d j = 1) →
      (∀ j : Fin m, valleyV3W32 c j = 0) ∧
      4 * m < 3 * circuitSumAW32 c ∧
      4 * circuitSumAW32 c < 7 * m ∧
      m < 4 * (Finset.univ.filter (fun j : Fin m => c.a j = 1)).card ∧
      1 ≤ (Finset.univ.filter (fun j : Fin m => 2 ≤ c.a j)).card := by
    intro hd1
    have hB : circuitSumDW32 c = m := by
      dsimp only [circuitSumDW32]
      calc ∑ j : Fin m, c.d j = ∑ _j : Fin m, (1 : ℕ) := Finset.sum_congr rfl (fun j _ => hd1 j)
        _ = m := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    have he0 : ∀ j : Fin m, valleyV3W32 c j = 0 := by
      intro j
      obtain ⟨i, rfl⟩ := (nextIdx_bijective_w32 c.hm).surjective j
      exact (h1 i).2.2.mp (by rw [hd1 i])
    have h4B := circuit_four_B_lt_three_K_w32 c
    have h4K_lt_7m : 4 * circuitSumAW32 c < 7 * m := by
      by_contra hge
      exact seven_B_le_four_K_contradiction_w32 c (by omega)
    set A1 := Finset.univ.filter (fun j : Fin m => c.a j = 1)
    set A2 := Finset.univ.filter (fun j : Fin m => 2 ≤ c.a j)
    have hA_lower : 2 * m ≤ circuitSumAW32 c + A1.card := by
      have hpt : ∀ j : Fin m, 2 ≤ c.a j + (if c.a j = 1 then 1 else 0) := by
        intro j; have := c.ha_pos j; split_ifs <;> omega
      have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hpt j)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm,
        Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id] at hsum
      exact hsum
    have hA2_pos : 1 ≤ A2.card := by
      by_contra h0
      have hA2_empty : A2 = ∅ := Finset.card_eq_zero.mp (by omega)
      have hall1 : ∀ j : Fin m, c.a j = 1 := by
        intro j; have := c.ha_pos j
        by_contra hne1
        have hmem : j ∈ A2 := Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩
        rw [hA2_empty] at hmem; simp at hmem
      have hK : circuitSumAW32 c = m := by
        dsimp only [circuitSumAW32]
        calc ∑ j : Fin m, c.a j = ∑ _j : Fin m, (1 : ℕ) := Finset.sum_congr rfl (fun j _ => hall1 j)
          _ = m := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      omega
    exact ⟨he0, by omega, h4K_lt_7m, by omega, hA2_pos⟩
  have h5b : ¬(∀ j : Fin m, (3 ^ (c.a j) * valleyQuotW32 c j) % 8 = 7) := by
    intro hall7
    have hd1 : ∀ j : Fin m, c.d j = 1 := by
      intro j
      have hs := valley_q_step_w32 c j
      have h1 : 1 ≤ 3 ^ (c.a j) * valleyQuotW32 c j :=
        Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (valleyQuot_pos_w32 c j))
      have hmod6 : (3 ^ (c.a j) * valleyQuotW32 c j - 1) % 8 = 6 := by have := hall7 j; omega
      by_contra hne1
      have h4d : 4 ∣ 3 ^ (c.a j) * valleyQuotW32 c j - 1 := by
        rw [hs]; exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (show 2 ≤ c.d j by have := c.hd_pos j; omega)) _
      omega
    have ha2 : ∀ j : Fin m, 2 ≤ c.a j := by
      intro j
      obtain ⟨i, rfl⟩ := (nextIdx_bijective_w32 c.hm).surjective j
      have hadd := valley_q_step_add_one_w32 c i
      rw [hd1 i, pow_one] at hadd
      have h8d : 8 ∣ 2 * (c.x (nextIdxW32 c.hm i) + 1) := by rw [hadd]; have := hall7 i; omega
      have h4d : 4 ∣ c.x (nextIdxW32 c.hm i) + 1 := by obtain ⟨k, hk⟩ := h8d; exact ⟨k, by omega⟩
      have hv := valley_eq_w32 c (nextIdxW32 c.hm i)
      have hq_odd : valleyQuotW32 c (nextIdxW32 c.hm i) % 2 = 1 := c.hx_quot_odd (nextIdxW32 c.hm i)
      by_contra hlt2
      have ha1 : c.a (nextIdxW32 c.hm i) = 1 := by have := c.ha_pos (nextIdxW32 c.hm i); omega
      rw [ha1, pow_one] at hv
      have h4_2q : 4 ∣ 2 * valleyQuotW32 c (nextIdxW32 c.hm i) := hv.symm ▸ h4d
      obtain ⟨k, hk⟩ := h4_2q
      omega
    have hK_ge2m : 2 * m ≤ circuitSumAW32 c := by
      have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => ha2 j)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm] at hsum
      exact hsum
    have h4K := (h5a hd1).2.2.1
    omega
  have h5c : ¬(∀ j : Fin m, (3 ^ (c.a j) * valleyQuotW32 c j) % 8 = 3) := by
    intro hall3
    have hd1 : ∀ j : Fin m, c.d j = 1 := by
      intro j
      have hs := valley_q_step_w32 c j
      have h1 : 1 ≤ 3 ^ (c.a j) * valleyQuotW32 c j :=
        Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (valleyQuot_pos_w32 c j))
      have hmod2 : (3 ^ (c.a j) * valleyQuotW32 c j - 1) % 8 = 2 := by have := hall3 j; omega
      by_contra hne1
      have h4d : 4 ∣ 3 ^ (c.a j) * valleyQuotW32 c j - 1 := by
        rw [hs]; exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (show 2 ≤ c.d j by have := c.hd_pos j; omega)) _
      omega
    have ha1 : ∀ j : Fin m, c.a j = 1 := by
      intro j
      obtain ⟨i, rfl⟩ := (nextIdx_bijective_w32 c.hm).surjective j
      have hadd := valley_q_step_add_one_w32 c i
      rw [hd1 i, pow_one] at hadd
      have hmod4 : (2 * (c.x (nextIdxW32 c.hm i) + 1)) % 8 = 4 := by rw [hadd]; have := hall3 i; omega
      by_contra hne1
      have ha2 : 2 ≤ c.a (nextIdxW32 c.hm i) := by have := c.ha_pos (nextIdxW32 c.hm i); omega
      have h4d : 4 ∣ c.x (nextIdxW32 c.hm i) + 1 :=
        dvd_trans (Nat.pow_dvd_pow 2 ha2) (c.hx_dvd (nextIdxW32 c.hm i))
      obtain ⟨k, hk⟩ := h4d; omega
    have hK : circuitSumAW32 c = m := by
      dsimp only [circuitSumAW32]
      calc ∑ j : Fin m, c.a j = ∑ _j : Fin m, (1 : ℕ) := Finset.sum_congr rfl (fun j _ => ha1 j)
        _ = m := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    have h4m := (h5a hd1).2.1
    omega
  exact ⟨h1, h2, h3, h4a, h4b, h5a, h5b, h5c⟩

-- ============================================================================
-- §4. HEADLINE THEOREM 3 — UNIVERSAL PRIME-PERSISTENCE ORDER LAW (`∀ p ≥ 5`
--     PRIME, ZERO SMOOTHNESS!), ALL-VALLEY PRIME LOCK, & `D ≡ 1, 3 (mod 8)`
--     PARITY-FORCING OBSTRUCTION
-- ============================================================================

/-- **HEADLINE THEOREM 3 — UNIVERSAL PRIME-PERSISTENCE ORDER LAW (`∀ p ≥ 5` PRIME,
ZERO SMOOTHNESS!), ALL-VALLEY PRIME LOCK, & `D ≡ 1, 3 (mod 8)` PARITY-FORCING OBSTRUCTION**:
For EVERY `m ≥ 1`, EVERY `c : MCircuitW32 m`, and EVERY prime `p ≥ 5`:
1. **Exact Prime-Persistence Order `IFF` (ZERO smoothness!)**:
   `p ∣ c.x j + 1 → (p ∣ c.x (next j) + 1 ↔ orderOf (2 : ZMod p) ∣ c.d j)`.
2. **Exact Non-Persistence Below `ord_p(2)`**:
   `p ∣ c.x j + 1 → c.d j < orderOf (2 : ZMod p) → ¬(p ∣ c.x (next j) + 1)`.
3. **Exact `p`-Adic Valuation Non-Resonance Persistence**:
   If `p ∣ c.x j + 1`, `orderOf (2 : ZMod p) ∣ c.d j`, and
   `(c.x j + 1).factorization p ≠ (2 ^ (c.d j) - 1).factorization p`, then
   `(c.x (next j) + 1).factorization p = min ((c.x j + 1).factorization p) ((2 ^ (c.d j) - 1).factorization p)`.
4. **Universal All-Valley Prime Lock (`∀ j, p ∣ c.x j + 1`, ZERO smoothness!)**:
   Forces `∀ j, orderOf (2 : ZMod p) ∣ c.d j`, `orderOf (2 : ZMod p) ∣ circuitGdW32 c`,
   `p ∣ 2 ^ (circuitGdW32 c) - 1`, `p ∣ 2 ^ (circuitSumDW32 c) - 1`,
   **`4 * orderOf (2 : ZMod p) * m < 3 * circuitSumAW32 c`**, and **`4 * m < circuitSumAW32 c`**!
5. **`D ≡ 1, 3 (mod 8)` Exact Parity-Forcing & `3 ≤ d_j` Obstruction**. -/
theorem universal_zero_census_prime_persistence_order_law_and_one_three_mod8_obstruction
    {m : ℕ} (c : MCircuitW32 m) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    -- (1) Exact Prime-Persistence Order IFF
    (∀ j : Fin m, p ∣ c.x j + 1 →
      (p ∣ c.x (nextIdxW32 c.hm j) + 1 ↔ orderOf (2 : ZMod p) ∣ c.d j)) ∧
    -- (2) Exact Non-Persistence Below ord_p(2)
    (∀ j : Fin m, p ∣ c.x j + 1 → c.d j < orderOf (2 : ZMod p) →
      ¬(p ∣ c.x (nextIdxW32 c.hm j) + 1)) ∧
    -- (3) Exact p-Adic Valuation Non-Resonance Persistence
    (∀ j : Fin m, p ∣ c.x j + 1 → orderOf (2 : ZMod p) ∣ c.d j →
      (c.x j + 1).factorization p ≠ (2 ^ (c.d j) - 1).factorization p →
      (c.x (nextIdxW32 c.hm j) + 1).factorization p =
        min ((c.x j + 1).factorization p) ((2 ^ (c.d j) - 1).factorization p)) ∧
    -- (4) Universal All-Valley Prime Lock
    ((∀ j : Fin m, p ∣ c.x j + 1) →
      (∀ j : Fin m, orderOf (2 : ZMod p) ∣ c.d j) ∧
      orderOf (2 : ZMod p) ∣ circuitGdW32 c ∧
      p ∣ 2 ^ (circuitGdW32 c) - 1 ∧
      p ∣ 2 ^ (circuitSumDW32 c) - 1 ∧
      3 ≤ orderOf (2 : ZMod p) ∧
      4 * orderOf (2 : ZMod p) * m < 3 * circuitSumAW32 c ∧
      4 * m < circuitSumAW32 c) ∧
    -- (5) D ≡ 1, 3 (mod 8) Exact Parity-Forcing & 3 ≤ d_j Obstruction
    (∀ (j : Fin m) {e D e' D' : ℕ}, p ∣ D → ¬(3 ∣ D) →
      c.x j + 1 = 2 ^ (c.a j) * 3 ^ e * D →
      c.x (nextIdxW32 c.hm j) + 1 = 2 ^ (c.a (nextIdxW32 c.hm j)) * 3 ^ e' * D' →
      (D' = 1 ∨ p ∣ D') →
      (D % 8 = 1 → (c.a j + e) % 2 = 0 ∧ 3 ≤ c.d j) ∧
      (D % 8 = 3 → (c.a j + e) % 2 = 1 ∧ 3 ≤ c.d j)) := by
  have : NeZero p := ⟨by omega⟩
  have hp_cop2 : Nat.Coprime p 2 :=
    (Nat.Prime.coprime_iff_not_dvd hp).mpr (fun h => by have := Nat.le_of_dvd (by decide) h; omega)
  have hp_cop3 : Nat.Coprime p 3 :=
    (Nat.Prime.coprime_iff_not_dvd hp).mpr (fun h => by have := Nat.le_of_dvd (by decide) h; omega)
  -- Helper: p ∣ 2^d - 1 ↔ orderOf (2 : ZMod p) ∣ d!
  have hord_iff : ∀ d : ℕ, p ∣ 2 ^ d - 1 ↔ orderOf (2 : ZMod p) ∣ d := by
    intro d
    rw [orderOf_dvd_iff_pow_eq_one]
    constructor
    · intro hd
      have hz : ((2 ^ d - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hd
      rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide))] at hz
      push_cast at hz; exact sub_eq_zero.mp hz
    · intro h1
      apply (ZMod.natCast_eq_zero_iff _ p).mp
      rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide))]
      push_cast; exact sub_eq_zero.mpr h1
  -- Helper: p ∣ c.x j + 1 → p ∣ valleyQuotW32 c j!
  have hp_quot : ∀ j : Fin m, p ∣ c.x j + 1 → p ∣ valleyQuotW32 c j := by
    intro j hpj
    rw [← valley_eq_w32 c j] at hpj
    exact (hp_cop2.pow_right (c.a j)).dvd_of_dvd_mul_left hpj
  -- (1) Exact Prime-Persistence Order IFF
  have h1 : ∀ j : Fin m, p ∣ c.x j + 1 →
      (p ∣ c.x (nextIdxW32 c.hm j) + 1 ↔ orderOf (2 : ZMod p) ∣ c.d j) := by
    intro j hpj
    have hadd := valley_q_step_add_one_w32 c j
    have hp_q := hp_quot j hpj
    have hp_term : p ∣ 3 ^ (c.a j) * valleyQuotW32 c j := dvd_mul_of_dvd_right hp_q _
    rw [← hord_iff (c.d j)]
    constructor
    · intro hpnx
      have hpL : p ∣ 2 ^ (c.d j) * (c.x (nextIdxW32 c.hm j) + 1) := dvd_mul_of_dvd_right hpnx _
      rw [hadd] at hpL
      exact (Nat.dvd_add_right hp_term).mp hpL
    · intro hp_2d
      have hpR : p ∣ 2 ^ (c.d j) * (c.x (nextIdxW32 c.hm j) + 1) := by
        rw [hadd]; exact dvd_add hp_term hp_2d
      exact (hp_cop2.pow_right (c.d j)).dvd_of_dvd_mul_left hpR
  -- (2) Exact Non-Persistence Below ord_p(2)
  have h2 : ∀ j : Fin m, p ∣ c.x j + 1 → c.d j < orderOf (2 : ZMod p) →
      ¬(p ∣ c.x (nextIdxW32 c.hm j) + 1) := by
    intro j hpj hlt hpnx
    have hdvd := (h1 j hpj).mp hpnx
    have hle := Nat.le_of_dvd (by have := c.hd_pos j; omega) hdvd
    omega
  -- (3) Exact p-Adic Valuation Non-Resonance Persistence
  have h3 : ∀ j : Fin m, p ∣ c.x j + 1 → orderOf (2 : ZMod p) ∣ c.d j →
      (c.x j + 1).factorization p ≠ (2 ^ (c.d j) - 1).factorization p →
      (c.x (nextIdxW32 c.hm j) + 1).factorization p =
        min ((c.x j + 1).factorization p) ((2 ^ (c.d j) - 1).factorization p) := by
    intro j hpj _ hne
    have hadd := valley_q_step_add_one_w32 c j
    have hp_nd2 : ¬(p ∣ 2) := fun h => by have := Nat.le_of_dvd (by decide) h; omega
    have hp_nd3 : ¬(p ∣ 3) := fun h => by have := Nat.le_of_dvd (by decide) h; omega
    have h2vp : ∀ t : ℕ, (2 ^ t).factorization p = 0 := fun t => by
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        Nat.factorization_eq_zero_of_not_dvd hp_nd2, mul_zero]
    have h3vp : ∀ t : ℕ, (3 ^ t).factorization p = 0 := fun t => by
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        Nat.factorization_eq_zero_of_not_dvd hp_nd3, mul_zero]
    have hv_lhs : (c.x (nextIdxW32 c.hm j) + 1).factorization p =
        (3 ^ (c.a j) * valleyQuotW32 c j + (2 ^ (c.d j) - 1)).factorization p := by
      have hfac := congrArg (fun t => t.factorization p) hadd
      rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply, h2vp, zero_add] at hfac
      exact hfac
    have hv_term : (3 ^ (c.a j) * valleyQuotW32 c j).factorization p = (c.x j + 1).factorization p := by
      have hq_pos := valleyQuot_pos_w32 c j
      have hv := valley_eq_w32 c j
      have hvq : (valleyQuotW32 c j).factorization p = (c.x j + 1).factorization p := by
        rw [← hv, Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply, h2vp, zero_add]
      rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply, h3vp, zero_add, hvq]
    have ha_ne : 3 ^ (c.a j) * valleyQuotW32 c j ≠ 0 :=
      ne_of_gt (Nat.mul_pos (by positivity) (valleyQuot_pos_w32 c j))
    have hb_ne : 2 ^ (c.d j) - 1 ≠ 0 := by
      have : 2 ≤ 2 ^ (c.d j) := calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (c.d j) := Nat.pow_le_pow_right (by decide) (c.hd_pos j)
      omega
    rw [hv_lhs, factorization_add_eq_min_of_ne_w32 hp ha_ne hb_ne (by rw [hv_term]; exact hne), hv_term]
  -- (4) Universal All-Valley Prime Lock
  have h4 : (∀ j : Fin m, p ∣ c.x j + 1) →
      (∀ j : Fin m, orderOf (2 : ZMod p) ∣ c.d j) ∧
      orderOf (2 : ZMod p) ∣ circuitGdW32 c ∧
      p ∣ 2 ^ (circuitGdW32 c) - 1 ∧
      p ∣ 2 ^ (circuitSumDW32 c) - 1 ∧
      3 ≤ orderOf (2 : ZMod p) ∧
      4 * orderOf (2 : ZMod p) * m < 3 * circuitSumAW32 c ∧
      4 * m < circuitSumAW32 c := by
    intro hall
    have hord_d : ∀ j : Fin m, orderOf (2 : ZMod p) ∣ c.d j := fun j =>
      (h1 j (hall j)).mp (hall (nextIdxW32 c.hm j))
    have hord_gd : orderOf (2 : ZMod p) ∣ circuitGdW32 c :=
      Finset.dvd_gcd (fun j _ => hord_d j)
    have hp_gd : p ∣ 2 ^ (circuitGdW32 c) - 1 := (hord_iff _).mpr hord_gd
    have hgd_B : circuitGdW32 c ∣ circuitSumDW32 c :=
      Finset.dvd_sum (fun j _ => Finset.gcd_dvd (Finset.mem_univ j))
    have hp_B : p ∣ 2 ^ (circuitSumDW32 c) - 1 :=
      dvd_trans hp_gd (two_pow_sub_one_dvd_of_dvd_w32 hgd_B)
    have hord_pos : 1 ≤ orderOf (2 : ZMod p) := by
      have h0 := hord_d ⟨0, by have := c.hm; omega⟩
      by_contra h0'; have hz : orderOf (2 : ZMod p) = 0 := by omega
      rw [hz, zero_dvd_iff] at h0
      have := c.hd_pos ⟨0, by have := c.hm; omega⟩; omega
    have hord_ge3 : 3 ≤ orderOf (2 : ZMod p) := by
      have hne1 : orderOf (2 : ZMod p) ≠ 1 := by
        intro h1'; have hp1 := (hord_iff 1).mpr (by rw [h1'])
        have := Nat.le_of_dvd (by decide) hp1; omega
      have hne2 : orderOf (2 : ZMod p) ≠ 2 := by
        intro h2'; have hp3 := (hord_iff 2).mpr (by rw [h2'])
        have := Nat.le_of_dvd (by decide) hp3; omega
      omega
    have hB_ge : orderOf (2 : ZMod p) * m ≤ circuitSumDW32 c := by
      have hpt : ∀ j : Fin m, orderOf (2 : ZMod p) ≤ c.d j := fun j =>
        Nat.le_of_dvd (by have := c.hd_pos j; omega) (hord_d j)
      have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hpt j)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm] at hsum
      exact hsum
    have h4B := circuit_four_B_lt_three_K_w32 c
    have h4ord : 4 * orderOf (2 : ZMod p) * m < 3 * circuitSumAW32 c := by nlinarith
    exact ⟨hord_d, hord_gd, hp_gd, hp_B, hord_ge3, h4ord, by nlinarith⟩
  -- (5) D ≡ 1, 3 (mod 8) Exact Parity-Forcing & 3 ≤ d_j Obstruction
  have h5 : ∀ (j : Fin m) {e D e' D' : ℕ}, p ∣ D → ¬(3 ∣ D) →
      c.x j + 1 = 2 ^ (c.a j) * 3 ^ e * D →
      c.x (nextIdxW32 c.hm j) + 1 = 2 ^ (c.a (nextIdxW32 c.hm j)) * 3 ^ e' * D' →
      (D' = 1 ∨ p ∣ D') →
      (D % 8 = 1 → (c.a j + e) % 2 = 0 ∧ 3 ≤ c.d j) ∧
      (D % 8 = 3 → (c.a j + e) % 2 = 1 ∧ 3 ≤ c.d j) :=
    fun j {_e _D _e' _D'} hpD h3nD hxj hxnx hD' =>
      one_three_mod8_forces_d_ge3_w32 c j hp hp5 hpD h3nD hxj hxnx hD'
  exact ⟨h1, h2, h3, h4, h5⟩

-- ============================================================================
-- §5. MANDATORY BRUTAL DOUBLE FALSIFICATION (`7` RAZOR-SHARP WITNESSES!) &
--     UNIFIED CAPSTONE MASTER
-- ============================================================================

/-- **HEADLINE THEOREM 4 — MANDATORY BRUTAL DOUBLE FALSIFICATION (`7` RAZOR-SHARP WITNESSES!)**:
Every Wave 32 theorem requires positive-integer `3x + 1` integrality and is strictly sharp:
1. **`ℤ_{(2)}` `1`-circuit `x = 211/13`** (`p = 7 ≡ 7 mod 8`, `a = 5, d = 3`):
   `x + 1 = 2^5 · 7 / 13`, `ord_7(2) = 3 ∣ d = 3`, `4 · 3 < 3 · 5`.
2. **`ℤ_{(2)}` `1`-circuit `x = 211/269`** (`p = 5 ≡ 5 mod 8`, `a = 5, d = 4`):
   `x + 1 = 2^5 · 3 · 5 / 269`, `ord_5(2) = 4 ∣ d = 4`.
3. **`ℤ_{(2)}` `1`-circuit `x = 2059/30581`** (COMPOSITE `D = 85 = 5 · 17 ≡ 5 mod 8`, `a = 7, d = 8`):
   `x + 1 = 2^7 · 3 · 85 / 30581`, `gcd(2^7 · 3 · 85, 30581) = 1`.
4. **`ℤ_{(2)}` `2`-circuit `{29/5, 23/5}`** (`a = (1, 2), d = (1, 1)`):
   `d_j = 1` everywhere, `E = 0 = B - m`, `4 · 2 < 3 · 3`, `4 · 3 < 7 · 2`.
5. **`ℤ_{(2)}` `2`-circuit `{85/47, 125/47}`** (`a = (2, 2), d = (1, 2)`):
   `d_j ≤ 2`, `85/47 + 1 = 4 · 3 · 11 / 47` (`v_3 = 1` after `d_1 = 2`),
   `125/47 + 1 = 4 · 43 / 47` (`v_3 = 0` after `d_0 = 1`), `E = 1 = B - m`.
6. **Sharp `3`-adic resonance witness `x = 181 → x' = 17`** (`a = 1, e = 0, d = 4`):
   `181 + 1 = 2 · 91`, `3 · 91 - 1 = 16 · 17`, `17 + 1 = 2 · 3^2` (`e' = 2 > 1 = 1 + v_3(4)`).
7. **Integral `3x - 1` `1`-circuit `{5, 7}`** (`d = 1 ≤ 2`, `5 - 1 = 2^2 · 1`) &
   **`2`-circuit `{17..91}`** (`p = 5`, `17 - 1 = 2^4 · 1`, `41 - 1 = 2^3 · 5`) &
   **sharp mixed-divisor boundary `D = 65 = 5 · 13 ≡ 1 (mod 8)`** (`3^2 · 65 - 1 = 8 · 73`). -/
theorem wave32_mandatory_double_falsification :
    -- (1) Z_(2) 1-circuit 211/13 (p = 7 ≡ 7 mod 8, ord_7(2) = 3 | d = 3)
    ((3 ^ 5 * (211 / 13 : ℚ) + (3 ^ 5 - 2 ^ 5)) / 2 ^ (5 + 3) = 211 / 13 ∧
      (211 / 13 : ℚ) + 1 = (2 ^ 5 * 7 : ℚ) / 13 ∧ Nat.gcd (2 ^ 5 * 7) 13 = 1 ∧
      orderOf (2 : ZMod 7) = 3) ∧
    -- (2) Z_(2) 1-circuit 211/269 (p = 5 ≡ 5 mod 8, ord_5(2) = 4 | d = 4)
    ((3 ^ 5 * (211 / 269 : ℚ) + (3 ^ 5 - 2 ^ 5)) / 2 ^ (5 + 4) = 211 / 269 ∧
      (211 / 269 : ℚ) + 1 = (2 ^ 5 * 3 * 5 : ℚ) / 269 ∧ Nat.gcd (2 ^ 5 * 3 * 5) 269 = 1 ∧
      orderOf (2 : ZMod 5) = 4) ∧
    -- (3) Z_(2) 1-circuit 2059/30581 (composite D = 85 = 5*17 ≡ 5 mod 8)
    ((3 ^ 7 * (2059 / 30581 : ℚ) + (3 ^ 7 - 2 ^ 7)) / 2 ^ (7 + 8) = 2059 / 30581 ∧
      (2059 / 30581 : ℚ) + 1 = (2 ^ 7 * 3 * 85 : ℚ) / 30581 ∧
      Nat.gcd (2 ^ 7 * 3 * 85) 30581 = 1 ∧ 85 % 8 = 5 ∧ 85 = 5 * 17) ∧
    -- (4) Z_(2) 2-circuit {29/5, 23/5} (d = (1, 1), a = (1, 2))
    ((3 ^ 1 * (29 / 5 : ℚ) + (3 ^ 1 - 2 ^ 1)) / 2 ^ (1 + 1) = 23 / 5 ∧
      (3 ^ 2 * (23 / 5 : ℚ) + (3 ^ 2 - 2 ^ 2)) / 2 ^ (2 + 1) = 29 / 5 ∧
      (29 / 5 : ℚ) + 1 = 34 / 5 ∧ (23 / 5 : ℚ) + 1 = 28 / 5) ∧
    -- (5) Z_(2) 2-circuit {85/47, 125/47} (d = (1, 2) ≤ 2, E = 1 = B - m)
    ((3 ^ 2 * (85 / 47 : ℚ) + (3 ^ 2 - 2 ^ 2)) / 2 ^ (2 + 1) = 125 / 47 ∧
      (3 ^ 2 * (125 / 47 : ℚ) + (3 ^ 2 - 2 ^ 2)) / 2 ^ (2 + 2) = 85 / 47 ∧
      (85 / 47 : ℚ) + 1 = (4 * 3 * 11 : ℚ) / 47 ∧ (125 / 47 : ℚ) + 1 = (4 * 43 : ℚ) / 47) ∧
    -- (6) Sharp 3-adic resonance at d = 4: x = 181 → x' = 17 (e' = 2 > 1 = 1 + v_3(4))
    (181 + 1 = 2 ^ 1 * 91 ∧ 3 ^ 1 * 91 - 1 = 2 ^ 4 * 17 ∧ 17 + 1 = 2 ^ 1 * 3 ^ 2 ∧
      (17 + 1 : ℕ).factorization 3 = 2 ∧ 1 + (4 : ℕ).factorization 3 = 1) ∧
    -- (7) Integral 3x - 1 {5, 7} & {17..91} + mixed-divisor boundary D = 65 = 5*13
    (3 ^ 2 * 5 - (3 ^ 2 - 2 ^ 2) = 2 ^ (2 + 1) * 5 ∧ 5 - 1 = 2 ^ 2 * 1 ∧
      3 ^ 4 * 17 - (3 ^ 4 - 2 ^ 4) = 2 ^ (4 + 1) * 41 ∧
      3 ^ 3 * 41 - (3 ^ 3 - 2 ^ 3) = 2 ^ (3 + 3) * 17 ∧
      17 - 1 = 2 ^ 4 * 3 ^ 0 * 5 ^ 0 ∧ 41 - 1 = 2 ^ 3 * 3 ^ 0 * 5 ^ 1 ∧
      3 ^ 2 * 65 - 1 = 2 ^ 3 * 73 ∧ 65 = 5 * 13 ∧ 65 % 8 = 1) := by
  have hord7 : orderOf (2 : ZMod 7) = 3 := by
    have hd3 : orderOf (2 : ZMod 7) ∣ 3 := orderOf_dvd_iff_pow_eq_one.mpr (by decide)
    have hle3 : orderOf (2 : ZMod 7) ≤ 3 := Nat.le_of_dvd (by decide) hd3
    have hne0 : orderOf (2 : ZMod 7) ≠ 0 := fun h => by rw [h, zero_dvd_iff] at hd3; omega
    have hne1 : orderOf (2 : ZMod 7) ≠ 1 := fun h => by
      have hpow := pow_orderOf_eq_one (2 : ZMod 7); rw [h] at hpow; exact absurd hpow (by decide)
    have hne2 : orderOf (2 : ZMod 7) ≠ 2 := fun h => by rw [h] at hd3; exact absurd hd3 (by decide)
    omega
  have hord5 : orderOf (2 : ZMod 5) = 4 := by
    have hd4 : orderOf (2 : ZMod 5) ∣ 4 := orderOf_dvd_iff_pow_eq_one.mpr (by decide)
    have hle4 : orderOf (2 : ZMod 5) ≤ 4 := Nat.le_of_dvd (by decide) hd4
    have hne0 : orderOf (2 : ZMod 5) ≠ 0 := fun h => by rw [h, zero_dvd_iff] at hd4; omega
    have hne1 : orderOf (2 : ZMod 5) ≠ 1 := fun h => by
      have hpow := pow_orderOf_eq_one (2 : ZMod 5); rw [h] at hpow; exact absurd hpow (by decide)
    have hne2 : orderOf (2 : ZMod 5) ≠ 2 := fun h => by
      have hpow := pow_orderOf_eq_one (2 : ZMod 5); rw [h] at hpow; exact absurd hpow (by decide)
    have hne3 : orderOf (2 : ZMod 5) ≠ 3 := fun h => by rw [h] at hd4; exact absurd hd4 (by decide)
    omega
  have hv3_18 : (17 + 1 : ℕ).factorization 3 = 2 := by
    rw [show (17 + 1 : ℕ) = 2 * 3 ^ 2 by decide, Nat.factorization_mul (by decide) (by decide),
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(3 ∣ 2)), zero_add,
      Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same]
  have hv3_4 : (4 : ℕ).factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(3 ∣ 4))
  refine ⟨⟨by norm_num, by norm_num, by decide, hord7⟩,
    ⟨by norm_num, by norm_num, by decide, hord5⟩,
    ⟨by norm_num, by norm_num, by decide, by decide, by decide⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by decide, by decide, by decide, hv3_18, by omega⟩,
    ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide⟩⟩

/-- **PHASE 25 PILLAR 2 WAVE 32 UNIFIED CAPSTONE MASTER**:
Combines:
1. Master Catalan-Free All-Prime `p ≥ 5` Infinite Varying-`D_j` `{2, 3, p·ℤ}`-Smooth Mod-`8`
   Valley Exclusion + Complete Composite Odd `D ≡ 5, 7 (mod 8)` (`3 ∤ D`) Unbounded Odd-Power
   Tower Kill (`[LN2B]` + `[LO2]`) + Zero-Mod-`8` Bounded-Drop `d_j ≤ 2` Kill;
2. Universal `3`-Adic Valley-Exponent Law (`d_j` even `↔ 3 ∣ x_{next j} + 1`), `d_j = 2` Rigidity
   (`v_3 = 1`), Resonance Divisibility Obstruction, `d_j ≤ 2` Global `E = B - m` Identity, &
   `d_j = 1` Mod-`8` Density Dichotomy;
3. Universal Prime-Persistence Order Law (`∀ p ≥ 5` prime), All-Valley Prime Lock
   (`4 · ord_p(2) · m < 3 K`), & `D ≡ 1, 3 (mod 8)` Parity-Forcing Obstruction;
4. Mandatory 7-Witness Brutal Double Falsification (`ℤ_{(2)}` & `3x - 1`). -/
theorem phase25_pillar2_wave32_zero_census_composite_mod8_exclusions_three_adic_law_and_prime_persistence_master :
    -- (1) Headline 1: Master All-Prime Infinite Varying-D_j, Composite Odd D ≡ 5, 7 (mod 8) Tower, & d_j ≤ 2 Kills
    ((∀ {m : ℕ} (c : MCircuitW32 m) {p : ℕ}, p.Prime → 5 ≤ p →
        ¬(∀ j : Fin m, ∃ e D : ℕ, c.x j + 1 = 2 ^ (c.a j) * 3 ^ e * D ∧
          (D = 1 ∨ (p ∣ D ∧ (D % 8 = 5 ∨ D % 8 = 7) ∧ ¬(3 ∣ D))))) ∧
      (∀ {m : ℕ} (c : MCircuitW32 m) {D : ℕ}, (D % 8 = 5 ∨ D % 8 = 7) → ¬(3 ∣ D) →
        ¬(∀ j : Fin m, ∃ e f : ℕ, (f = 0 ∨ f % 2 = 1) ∧ c.x j + 1 = 2 ^ (c.a j) * 3 ^ e * D ^ f)) ∧
      (∀ {m : ℕ} (c : MCircuitW32 m) {p : ℕ}, p.Prime → 5 ≤ p → (∀ j : Fin m, c.d j ≤ 2) →
        ¬(∀ j : Fin m, ∃ e D : ℕ, c.x j + 1 = 2 ^ (c.a j) * 3 ^ e * D ∧
          ¬(2 ∣ D) ∧ ¬(3 ∣ D) ∧ (D = 1 ∨ p ∣ D)))) ∧
    -- (2) Headline 2: Universal 3-Adic Valley Law & Small-Drop Dichotomy
    (∀ {m : ℕ} (c : MCircuitW32 m),
      (∀ j : Fin m, c.d j % 2 = 0 ↔ 3 ∣ c.x (nextIdxW32 c.hm j) + 1) ∧
      (∀ j : Fin m, c.d j = 2 → valleyV3W32 c (nextIdxW32 c.hm j) = 1) ∧
      ((∀ j : Fin m, c.d j ≤ 2) → (∑ j : Fin m, valleyV3W32 c j) = circuitSumDW32 c - m) ∧
      ((∀ j : Fin m, c.d j = 1) →
        4 * m < 3 * circuitSumAW32 c ∧ 4 * circuitSumAW32 c < 7 * m ∧
        m < 4 * (Finset.univ.filter (fun j : Fin m => c.a j = 1)).card) ∧
      ¬(∀ j : Fin m, (3 ^ (c.a j) * valleyQuotW32 c j) % 8 = 7) ∧
      ¬(∀ j : Fin m, (3 ^ (c.a j) * valleyQuotW32 c j) % 8 = 3)) ∧
    -- (3) Headline 3: Universal Prime-Persistence Order Law & All-Valley Prime Lock
    (∀ {m : ℕ} (c : MCircuitW32 m) {p : ℕ}, p.Prime → 5 ≤ p →
      (∀ j : Fin m, p ∣ c.x j + 1 →
        (p ∣ c.x (nextIdxW32 c.hm j) + 1 ↔ orderOf (2 : ZMod p) ∣ c.d j)) ∧
      ((∀ j : Fin m, p ∣ c.x j + 1) →
        (∀ j : Fin m, orderOf (2 : ZMod p) ∣ c.d j) ∧
        4 * orderOf (2 : ZMod p) * m < 3 * circuitSumAW32 c ∧ 4 * m < circuitSumAW32 c)) ∧
    -- (4) Headline 4: Mandatory 7-Witness Double Falsification
    ((3 ^ 5 * (211 / 13 : ℚ) + (3 ^ 5 - 2 ^ 5)) / 2 ^ (5 + 3) = 211 / 13 ∧
      (3 ^ 7 * (2059 / 30581 : ℚ) + (3 ^ 7 - 2 ^ 7)) / 2 ^ (7 + 8) = 2059 / 30581 ∧
      (3 ^ 2 * (85 / 47 : ℚ) + (3 ^ 2 - 2 ^ 2)) / 2 ^ (2 + 1) = 125 / 47 ∧
      3 ^ 4 * 17 - (3 ^ 4 - 2 ^ 4) = 2 ^ (4 + 1) * 41 ∧
      3 ^ 3 * 41 - (3 ^ 3 - 2 ^ 3) = 2 ^ (3 + 3) * 17) := by
  refine ⟨⟨universal_zero_census_all_prime_infinite_composite_five_seven_mod8_valley_exclusion.1,
      universal_zero_census_all_prime_infinite_composite_five_seven_mod8_valley_exclusion.2.1,
      universal_zero_census_all_prime_infinite_composite_five_seven_mod8_valley_exclusion.2.2.2⟩,
    fun {_m} c => ?_, fun {_m} c {_p} hp hp5 => ?_, ?_⟩
  · have h := universal_zero_census_three_adic_valley_law_and_small_drop_dichotomy c
    exact ⟨fun j => (h.1 j).1, fun j hd => (h.2.1 j hd).1, fun hd => (h.2.2.2.1 hd).1,
      fun hd => ⟨(h.2.2.2.2.2.1 hd).2.1, (h.2.2.2.2.2.1 hd).2.2.1, (h.2.2.2.2.2.1 hd).2.2.2.1⟩,
      h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
  · have h := universal_zero_census_prime_persistence_order_law_and_one_three_mod8_obstruction c hp hp5
    exact ⟨h.1, fun hall => ⟨(h.2.2.2.1 hall).1, (h.2.2.2.1 hall).2.2.2.2.2.1, (h.2.2.2.1 hall).2.2.2.2.2.2⟩⟩
  · have hf := wave32_mandatory_double_falsification
    exact ⟨hf.1.1, hf.2.2.1.1, hf.2.2.2.2.1.1, hf.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.1⟩

end UniversalZeroCensusCompositeOddModEightValleyExclusions

end
