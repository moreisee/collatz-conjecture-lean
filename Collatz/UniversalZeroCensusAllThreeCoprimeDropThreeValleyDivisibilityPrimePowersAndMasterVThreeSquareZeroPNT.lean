module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Phase 25 Pillar 2 Wave 34: 100% Zero-Census Pure `ℕ / ℤ / ℚ` Algebraic Number Theory — Complete `100%` All-`3`-Coprime Odd-`D` Bounded-Drop `d_j ≤ 3` Valley Kill (`[LQ2B]` + All-Prime `p ≠ 7` Varying-`D_j` & All-Exponents `D ≡ 1, 3 mod 8`), Universal Valley-Divisibility Order Lock `p ∣ x_j ∧ p ∣ x_{j+1} ↔ ord_p(3·2^{-1}) ∣ a_j` & Complete Zero-Baker All-Prime-Power `x_j = p^{k_j}` Exclusion (`100%` Distinct-Valley & `98.4375%` All-`m`), & Unified Master `v_3(x_j^2 - 1)` `3`-Adic Ultrametric Exponential-Drop Theorem (`[LQ2A]` + `[LR2(b)]`)

ZERO `ℝ`, ZERO `Real.log`, ZERO odd-integer census, ZERO Catalan lemma, ZERO Baker,
ZERO Zsigmondy, ZERO PNT, ZERO sieve! Every theorem in this module is proved in 100%
standalone pure `ℕ / ℤ / ℚ` algebraic number theory and paired with mandatory brutal
double falsification against `ℤ_{(2)}` rational circuits AND integral `3x - 1` / `5x + 1` cycles.

## Headline Public Theorems
1. **`universal_zero_census_all_three_coprime_odd_D_bounded_drop_three_exclusion`** (`§2`, `[LQ2B]` + Generalizations):
   - **Master All-Prime `p ≠ 7` (`p ≥ 5`) Zero-Mod-`8` Infinite Varying-`D_j` `d_j ≤ 3` Kill**:
     NO `m`-circuit with `∀ j, c.d j ≤ 3` can have every `{2, 3}`-free valley part satisfy
     `D_j = 1 ∨ p ∣ D_j` (regardless of `D_j mod 8`!).
   - **Complete `D ≡ 1, 3 (mod 8)` (`3 ∤ D`) ALL-EXPONENTS (`∀ f_j : ℕ`, unbounded even & odd!) `d_j ≤ 3` Kill**
     (including ALL `7 ∣ D` composites like `35, 49, 91, 161, ...`!).
   - **Complete `100%` All-`3`-Coprime Odd-`D` (`∀ D` odd, `3 ∤ D`, all four mod-`8` classes!) `d_j ≤ 3` Kill** (`[LQ2B]`).
2. **`universal_zero_census_valley_divisibility_order_lock_and_all_prime_power_exclusion`** (`§3`, ZERO Baker!):
   - **Exact Valley-Divisibility Persistence `IFF`** (`∀ p ≥ 5` prime, ZERO smoothness!):
     `p ∣ c.x j → (p ∣ c.x (next j) ↔ p ∣ (3^{a_j} - 2^{a_j})) ∧ (p ∣ c.x (next j) ↔ ord_p(3·2^{-1}) ∣ a_j)`.
   - **Exact `p`-Adic Non-Resonance Valuation Persistence** & **Universal All-Valley Divisibility Lock**
     (`∀ j, p ∣ c.x j → (∀ j, ord_p(3·2^{-1}) ∣ a_j) ∧ 4 · ord_p(3·2^{-1}) · m < 7 B`).
   - **Complete Zero-Baker All-Prime-Power `x_j = p^{k_j}` Exclusion**:
     - `100%` of ALL primes `p ≡ 1 (mod 4)` killed unconditionally for ALL `m ≥ 1`;
     - `100%` of ALL primes `p` killed for ALL distinct-valley `m ≥ 2` circuits (every `x_j = p^{k_j}` circuit
       collapses to constant `c.x j = p`, constant `c.a j = (p + 1).factorization 2`, and `p ∣ 3^r - 2^r`!);
     - `98.4375%` of ALL primes (`p % 4 = 1`, `p % 8 = 3`, `p % 16 = 7`, `p % 32 = 15`, `p % 64 = 31`,
       `p % 128 = 63`) killed unconditionally EVEN for `m = 1`!
3. **`universal_zero_census_master_v3_square_sub_one_ultrametric_and_exponential_drop_law`** (`§4`, `[LQ2A]` + `[LR2(b)]`, ZERO smoothness!):
   - Exact identity `w_j := (c.x j ^ 2 - 1).factorization 3 = max (v_3(x_j + 1)) (v_3(x_j - 1)) ≥ 1`;
   - Exact pointwise `3`-adic ultrametric divisibility `(if 2 ∣ d_j then 2 else 1) · 3^{min(a_j + e_j, w_{next j}) - 1} ∣ d_j`;
   - Unified global weight bound `∑ (if 2 ∣ d_j then 2 else 1) · 3^{min(a_j + e_j, w_{next j}) - 1} ≤ B < (3/4) K`;
   - **Universal Exponential-Drop Theorem (`∀ r ≥ 2`, ZERO smoothness!)**:
     `(∀ j, 3^r ∣ c.x j ^ 2 - 1) → ∃ j : Fin m, 3 ^ (r - 1) ∣ c.d j` (hence `∃ j, 3^(r-1) ≤ c.d j`, killing
     every circuit with `∀ j, c.d j < 3^(r-1)`, plus `∀ j, c.d j ≠ 2` when `r ≥ 2`!).
4. **`wave34_mandatory_double_falsification`** (`§5`) & Capstone
   **`phase25_pillar2_wave34_zero_census_drop_three_prime_powers_and_master_v3_square_master`**.
-/

@[expose] public section

namespace UniversalZeroCensusAllThreeCoprimeDropThreeAndPrimePowers

-- ============================================================================
-- §1. Self-Contained `MCircuitW34` Infrastructure & Pure-`ℕ` Exact Tools
-- ============================================================================

/-- Cyclic successor on `Fin m` (`m ≥ 1`). -/
def nextIdxW34 {m : ℕ} (hm : 1 ≤ m) (j : Fin m) : Fin m :=
  ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩

/-- A nontrivial positive integer `3x + 1` `m`-circuit (`m ≥ 1` valleys `x_j ≥ 3` odd). -/
structure MCircuitW34 (m : ℕ) where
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
    x (nextIdxW34 hm j) * 2 ^ (a j + d j) = 3 ^ (a j) * x j + (3 ^ (a j) - 2 ^ (a j))

/-- Total odd steps `K = ∑ a_j`. -/
def circuitSumAW34 {m : ℕ} (c : MCircuitW34 m) : ℕ := ∑ j : Fin m, c.a j

/-- Total down-run excess `B = ∑ d_j`. -/
def circuitSumDW34 {m : ℕ} (c : MCircuitW34 m) : ℕ := ∑ j : Fin m, c.d j

/-- Global up-run gcd `g_a = gcd_{j ∈ Fin m} a_j`. -/
def circuitGaW34 {m : ℕ} (c : MCircuitW34 m) : ℕ := Finset.univ.gcd c.a

/-- Odd valley quotient `q_j = (x_j + 1) / 2^{a_j}`. -/
def valleyQuotW34 {m : ℕ} (c : MCircuitW34 m) (j : Fin m) : ℕ :=
  (c.x j + 1) / 2 ^ (c.a j)

/-- Exact `3`-adic valley exponent `e_j = v_3(x_j + 1)`. -/
def valleyV3W34 {m : ℕ} (c : MCircuitW34 m) (j : Fin m) : ℕ :=
  (c.x j + 1).factorization 3

/-- Exact dual `3`-adic valley exponent `v_3(x_j - 1)`. -/
def valleyMinusV3W34 {m : ℕ} (c : MCircuitW34 m) (j : Fin m) : ℕ :=
  (c.x j - 1).factorization 3

/-- Unified master `3`-adic valley exponent `w_j = v_3(x_j^2 - 1)`. -/
def valleySqV3W34 {m : ℕ} (c : MCircuitW34 m) (j : Fin m) : ℕ :=
  (c.x j ^ 2 - 1).factorization 3

private lemma nextIdx_bijective_w34 {m : ℕ} (hm : 1 ≤ m) :
    Function.Bijective (nextIdxW34 hm) := by
  have hinj : Function.Injective (nextIdxW34 hm) := by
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

private lemma two_pow_lt_three_pow_w34 {a : ℕ} (ha : 1 ≤ a) : 2 ^ a < 3 ^ a := by
  induction a with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; decide
    · have hih := ih (by omega)
      rw [pow_succ, pow_succ]
      have hpos : 0 < 2 ^ k := by positivity
      omega

private lemma valley_eq_w34 {m : ℕ} (c : MCircuitW34 m) (j : Fin m) :
    2 ^ (c.a j) * valleyQuotW34 c j = c.x j + 1 :=
  Nat.mul_div_cancel' (c.hx_dvd j)

private lemma valleyQuot_pos_w34 {m : ℕ} (c : MCircuitW34 m) (j : Fin m) :
    0 < valleyQuotW34 c j := by
  have h := valley_eq_w34 c j
  have hge3 := c.hx_ge3 j
  by_contra h0
  have hq0 : valleyQuotW34 c j = 0 := by omega
  rw [hq0, mul_zero] at h
  omega

private lemma valley_q_step_w34 {m : ℕ} (c : MCircuitW34 m) (j : Fin m) :
    3 ^ (c.a j) * valleyQuotW34 c j - 1 = 2 ^ (c.d j) * c.x (nextIdxW34 c.hm j) := by
  have hs := c.hstep j
  have hv := valley_eq_w34 c j
  have hlt := two_pow_lt_three_pow_w34 (c.ha_pos j)
  have hmul : 2 ^ (c.a j) * (3 ^ (c.a j) * valleyQuotW34 c j - 1) =
      2 ^ (c.a j) * (2 ^ (c.d j) * c.x (nextIdxW34 c.hm j)) := by
    have hge1 : 1 ≤ 3 ^ (c.a j) * valleyQuotW34 c j :=
      Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (valleyQuot_pos_w34 c j))
    rw [Nat.mul_sub_left_distrib, mul_one]
    have hL : 2 ^ (c.a j) * (3 ^ (c.a j) * valleyQuotW34 c j) = 3 ^ (c.a j) * (c.x j + 1) := by
      calc 2 ^ (c.a j) * (3 ^ (c.a j) * valleyQuotW34 c j)
          = 3 ^ (c.a j) * (2 ^ (c.a j) * valleyQuotW34 c j) := by ring
        _ = 3 ^ (c.a j) * (c.x j + 1) := by rw [hv]
    have hR : 2 ^ (c.a j) * (2 ^ (c.d j) * c.x (nextIdxW34 c.hm j)) =
        c.x (nextIdxW34 c.hm j) * 2 ^ (c.a j + c.d j) := by
      rw [pow_add]; ring
    rw [hL, hR, hs, mul_add, mul_one]
    omega
  exact Nat.mul_left_cancel (by positivity : 0 < 2 ^ (c.a j)) hmul

private lemma valley_q_step_add_one_w34 {m : ℕ} (c : MCircuitW34 m) (j : Fin m) :
    2 ^ (c.d j) * (c.x (nextIdxW34 c.hm j) + 1) =
      3 ^ (c.a j) * valleyQuotW34 c j + (2 ^ (c.d j) - 1) := by
  have hs := valley_q_step_w34 c j
  have h1 : 1 ≤ 3 ^ (c.a j) * valleyQuotW34 c j :=
    Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (valleyQuot_pos_w34 c j))
  have h2 : 1 ≤ 2 ^ (c.d j) := Nat.one_le_pow _ _ (by decide)
  rw [mul_add, mul_one, ← hs]
  omega

private lemma valley_q_step_sub_one_w34 {m : ℕ} (c : MCircuitW34 m) (j : Fin m) :
    2 ^ (c.d j) * (c.x (nextIdxW34 c.hm j) - 1) + (2 ^ (c.d j) + 1) =
      3 ^ (c.a j) * valleyQuotW34 c j := by
  have hs := valley_q_step_w34 c j
  have hx3 := c.hx_ge3 (nextIdxW34 c.hm j)
  have h1 : 1 ≤ 3 ^ (c.a j) * valleyQuotW34 c j :=
    Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (valleyQuot_pos_w34 c j))
  have hsub : 2 ^ (c.d j) * (c.x (nextIdxW34 c.hm j) - 1) + 2 ^ (c.d j) =
      2 ^ (c.d j) * c.x (nextIdxW34 c.hm j) := by
    rw [Nat.mul_sub_left_distrib, mul_one]
    have : 2 ^ (c.d j) ≤ 2 ^ (c.d j) * c.x (nextIdxW34 c.hm j) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  omega

private lemma circuit_three_not_dvd_x_w34 {m : ℕ} (c : MCircuitW34 m) (j : Fin m) :
    ¬(3 ∣ c.x j) := by
  obtain ⟨i, rfl⟩ := (nextIdx_bijective_w34 c.hm).surjective j
  intro h3x
  have hs := valley_q_step_w34 c i
  have h3rhs : 3 ∣ 2 ^ (c.d i) * c.x (nextIdxW34 c.hm i) := dvd_mul_of_dvd_right h3x _
  rw [← hs] at h3rhs
  have h3lhs : 3 ∣ 3 ^ (c.a i) * valleyQuotW34 c i :=
    dvd_mul_of_dvd_left (dvd_pow_self 3 (by have := c.ha_pos i; omega)) _
  have hpos : 1 ≤ 3 ^ (c.a i) * valleyQuotW34 c i :=
    Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (valleyQuot_pos_w34 c i))
  obtain ⟨r, hr⟩ := h3lhs
  obtain ⟨s, hs'⟩ := h3rhs
  omega

private lemma finset_prod_pos_w34 {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → ℕ) (hf_pos : ∀ a ∈ s, 0 < f a) : 0 < ∏ a ∈ s, f a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    rw [Finset.prod_insert hx]
    exact Nat.mul_pos (hf_pos x (Finset.mem_insert_self x t))
      (ih (fun a ha => hf_pos a (Finset.mem_insert_of_mem ha)))

private lemma finset_prod_le_prod_w34 {α : Type*} [DecidableEq α] (s : Finset α)
    (f g : α → ℕ) (hle : ∀ a ∈ s, f a ≤ g a) : ∏ a ∈ s, f a ≤ ∏ a ∈ s, g a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    exact Nat.mul_le_mul (hle x (Finset.mem_insert_self x t))
      (ih (fun a ha => hle a (Finset.mem_insert_of_mem ha)))

private lemma finset_prod_lt_prod_pos_w34 {α : Type*} [DecidableEq α] (s : Finset α)
    (f g : α → ℕ) (hf_pos : ∀ a ∈ s, 0 < f a) (hle : ∀ a ∈ s, f a ≤ g a)
    (hlt : ∃ a ∈ s, f a < g a) : ∏ a ∈ s, f a < ∏ a ∈ s, g a := by
  induction s using Finset.induction_on with
  | empty => obtain ⟨_, hmem, _⟩ := hlt; simp at hmem
  | insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    have hfx : 0 < f x := hf_pos x (Finset.mem_insert_self x t)
    have hft : 0 < ∏ a ∈ t, f a :=
      finset_prod_pos_w34 t f (fun a ha => hf_pos a (Finset.mem_insert_of_mem ha))
    have hgt : ∏ a ∈ t, f a ≤ ∏ a ∈ t, g a :=
      finset_prod_le_prod_w34 t f g (fun a ha => hle a (Finset.mem_insert_of_mem ha))
    obtain ⟨a0, ha0_mem, ha0_lt⟩ := hlt
    rcases Finset.mem_insert.mp ha0_mem with rfl | ha0_t
    · exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ha0_lt hft)
        (Nat.mul_le_mul_left (g a0) hgt)
    · have ht_lt := ih (fun a ha => hf_pos a (Finset.mem_insert_of_mem ha))
        (fun a ha => hle a (Finset.mem_insert_of_mem ha)) ⟨a0, ha0_t, ha0_lt⟩
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (hle x (Finset.mem_insert_self x t)))
        (Nat.mul_lt_mul_of_pos_left ht_lt (lt_of_lt_of_le hfx (hle x (Finset.mem_insert_self x t))))

private lemma circuit_K_pos_w34 {m : ℕ} (c : MCircuitW34 m) :
    1 ≤ circuitSumAW34 c := by
  have hm := c.hm
  have hsum : ∑ _j : Fin m, (1 : ℕ) ≤ ∑ j : Fin m, c.a j :=
    Finset.sum_le_sum (fun j _ => c.ha_pos j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum
  exact le_trans hm hsum

private lemma circuit_three_pow_lt_two_pow_w34 {m : ℕ} (c : MCircuitW34 m) :
    3 ^ (circuitSumAW34 c) < 2 ^ (circuitSumAW34 c + circuitSumDW34 c) := by
  have hstep_lt : ∀ j : Fin m,
      3 ^ (c.a j) * c.x j < c.x (nextIdxW34 c.hm j) * 2 ^ (c.a j + c.d j) := by
    intro j
    have hs := c.hstep j
    have hlt := two_pow_lt_three_pow_w34 (c.ha_pos j)
    omega
  have hprod_lt : ∏ j : Fin m, (3 ^ (c.a j) * c.x j) <
      ∏ j : Fin m, (c.x (nextIdxW34 c.hm j) * 2 ^ (c.a j + c.d j)) :=
    finset_prod_lt_prod_pos_w34 Finset.univ _ _
      (fun j _ => Nat.mul_pos (by positivity) (by have := c.hx_ge3 j; omega))
      (fun j _ => le_of_lt (hstep_lt j))
      ⟨⟨0, by have := c.hm; omega⟩, Finset.mem_univ _, hstep_lt _⟩
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finset.prod_pow_eq_pow_sum] at hprod_lt
  have hx_perm : ∏ j : Fin m, c.x (nextIdxW34 c.hm j) = ∏ j : Fin m, c.x j :=
    Fintype.prod_bijective (nextIdxW34 c.hm) (nextIdx_bijective_w34 c.hm) _ _ (fun _ => rfl)
  rw [hx_perm, mul_comm (∏ j : Fin m, c.x j)] at hprod_lt
  have hsum_eq : ∑ j : Fin m, (c.a j + c.d j) = circuitSumAW34 c + circuitSumDW34 c := by
    rw [Finset.sum_add_distrib]; rfl
  rw [hsum_eq] at hprod_lt
  exact Nat.lt_of_mul_lt_mul_right hprod_lt

private lemma circuit_four_B_lt_three_K_w34 {m : ℕ} (c : MCircuitW34 m) :
    4 * circuitSumDW34 c < 3 * circuitSumAW34 c := by
  have hstep_le : ∀ (a x : ℕ), 1 ≤ a → 3 ≤ x →
      3 ^ a * (3 ^ a * x + (3 ^ a - 2 ^ a)) ≤ 10 ^ a * x := by
    intro a x ha hx
    induction a with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = 0
      · subst hk; norm_num; omega
      · have hih := ih (by omega)
        have h23 : 2 ^ k ≤ 3 ^ k := le_of_lt (two_pow_lt_three_pow_w34 (by omega))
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
      c.x (nextIdxW34 c.hm j) * (3 ^ (c.a j) * 2 ^ (c.a j + c.d j)) ≤ c.x j * 10 ^ (c.a j) := by
    intro j
    have hs := c.hstep j
    have hle := hstep_le (c.a j) (c.x j) (c.ha_pos j) (c.hx_ge3 j)
    calc c.x (nextIdxW34 c.hm j) * (3 ^ (c.a j) * 2 ^ (c.a j + c.d j))
        = 3 ^ (c.a j) * (c.x (nextIdxW34 c.hm j) * 2 ^ (c.a j + c.d j)) := by ring
      _ = 3 ^ (c.a j) * (3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j))) := by rw [hs]
      _ ≤ 10 ^ (c.a j) * c.x j := hle
      _ = c.x j * 10 ^ (c.a j) := mul_comm _ _
  have hprod : ∏ j : Fin m, (c.x (nextIdxW34 c.hm j) * (3 ^ (c.a j) * 2 ^ (c.a j + c.d j))) ≤
      ∏ j : Fin m, (c.x j * 10 ^ (c.a j)) :=
    finset_prod_le_prod_w34 Finset.univ _ _ (fun j _ => hblk j)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum] at hprod
  have hx_perm : ∏ j : Fin m, c.x (nextIdxW34 c.hm j) = ∏ j : Fin m, c.x j :=
    Fintype.prod_bijective (nextIdxW34 c.hm) (nextIdx_bijective_w34 c.hm) _ _ (fun _ => rfl)
  rw [hx_perm] at hprod
  have hsum_eq : ∑ j : Fin m, (c.a j + c.d j) = circuitSumAW34 c + circuitSumDW34 c := by
    rw [Finset.sum_add_distrib]; rfl
  rw [hsum_eq] at hprod
  have hx_pos : 0 < ∏ j : Fin m, c.x j :=
    finset_prod_pos_w34 Finset.univ c.x (fun j _ => by have := c.hx_ge3 j; omega)
  have h10 : 3 ^ (circuitSumAW34 c) * 2 ^ (circuitSumAW34 c + circuitSumDW34 c) ≤
      10 ^ (circuitSumAW34 c) := Nat.le_of_mul_le_mul_left hprod hx_pos
  have hsplit : 3 ^ (circuitSumAW34 c) * 2 ^ (circuitSumAW34 c + circuitSumDW34 c) =
      2 ^ (circuitSumAW34 c) * (3 ^ (circuitSumAW34 c) * 2 ^ (circuitSumDW34 c)) := by
    rw [pow_add]; ring
  have h10_eq : 10 ^ (circuitSumAW34 c) = 2 ^ (circuitSumAW34 c) * 5 ^ (circuitSumAW34 c) := by
    rw [show (10 : ℕ) = 2 * 5 by decide, mul_pow]
  rw [hsplit, h10_eq] at h10
  have h5K : 3 ^ (circuitSumAW34 c) * 2 ^ (circuitSumDW34 c) ≤ 5 ^ (circuitSumAW34 c) :=
    Nat.le_of_mul_le_mul_left h10 (by positivity)
  set K := circuitSumAW34 c
  set B := circuitSumDW34 c
  have hK1 : 1 ≤ K := circuit_K_pos_w34 c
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

private lemma seven_B_le_four_K_contradiction_w34 {m : ℕ} (c : MCircuitW34 m)
    (h7B : 7 * circuitSumDW34 c ≤ 4 * circuitSumAW34 c) : False := by
  set K := circuitSumAW34 c
  set B := circuitSumDW34 c
  have hK1 : 1 ≤ K := circuit_K_pos_w34 c
  have hlt : 3 ^ K < 2 ^ (K + B) := circuit_three_pow_lt_two_pow_w34 c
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

private lemma two_pow_sub_one_dvd_of_dvd_w34 {a b : ℕ} (hab : a ∣ b) :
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

private lemma three_pow_mod8_w34 (n : ℕ) :
    3 ^ n % 8 = if n % 2 = 0 then 1 else 3 := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    by_cases hk : k % 2 = 0
    · simp [hk, show (k + 1) % 2 ≠ 0 by omega]
    · simp [hk, show (k + 1) % 2 = 0 by omega]

private lemma two_pow_mod3_eq_one_iff_even_w34 (u : ℕ) :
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

private lemma two_adic_lte_three_pow_sub_one_w34 :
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

private lemma three_adic_lte_two_pow_sub_one_w34 :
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
        have := two_pow_sub_one_dvd_of_dvd_w34 hte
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

private lemma three_adic_lte_two_pow_add_one_w34 {d : ℕ} (hd1 : 1 ≤ d) (hd_odd : d % 2 = 1) :
    (2 ^ d + 1).factorization 3 = 1 + d.factorization 3 := by
  have h2d_ge2 : 2 ≤ 2 ^ d := calc 2 = 2 ^ 1 := (pow_one 2).symm
    _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd1
  have hfac : 2 ^ (2 * d) - 1 = (2 ^ d - 1) * (2 ^ d + 1) := by
    have hpow : 2 ^ (2 * d) = 2 ^ d * 2 ^ d := by rw [two_mul, pow_add]
    have hbig : 1 ≤ 2 ^ (2 * d) := Nat.one_le_pow _ _ (by decide)
    have hz : ((2 ^ (2 * d) - 1 : ℕ) : ℤ) = (((2 ^ d - 1) * (2 ^ d + 1) : ℕ) : ℤ) := by
      rw [Nat.cast_sub hbig, Nat.cast_mul, Nat.cast_sub (by omega)]
      push_cast
      have h2z : (2 : ℤ) ^ (2 * d) = (2 : ℤ) ^ d * (2 : ℤ) ^ d := by exact_mod_cast hpow
      rw [h2z]; ring
    exact Int.ofNat.inj hz
  have h3nd : ¬(3 ∣ 2 ^ d - 1) := by
    have hnot1 : 2 ^ d % 3 ≠ 1 := by rw [ne_eq, two_pow_mod3_eq_one_iff_even_w34]; omega
    omega
  have hlte := three_adic_lte_two_pow_sub_one_w34 (2 * d) (by omega) (by omega)
  rw [hfac, Nat.factorization_mul (by omega) (by positivity), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd h3nd, zero_add,
    Nat.factorization_mul (by decide) (by omega), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(3 ∣ 2)), zero_add] at hlte
  exact hlte

private lemma eight_v2_le_three_n_w34 {n : ℕ} (hn1 : 1 ≤ n)
    (hne1 : n ≠ 1) (hne2 : n ≠ 2) (hne4 : n ≠ 4) (hne6 : n ≠ 6) (hne8 : n ≠ 8) :
    8 * (3 ^ n - 1).factorization 2 ≤ 3 * n := by
  rw [two_adic_lte_three_pow_sub_one_w34 n hn1]
  by_cases hodd : n % 2 = 1
  · simp only [hodd, ↓reduceIte]; omega
  · simp only [hodd, ↓reduceIte]
    set k := n.factorization 2
    have h2k_dvd : 2 ^ k ∣ n := Nat.ordProj_dvd n 2
    have h2k_le : 2 ^ k ≤ n := Nat.le_of_dvd (by omega) h2k_dvd
    by_cases hk1 : k ≤ 1
    · omega
    · by_cases hk2 : k = 2
      · rw [hk2] at h2k_dvd ⊢; have h4d : 4 ∣ n := h2k_dvd; omega
      · by_cases hk3 : k = 3
        · rw [hk3] at h2k_dvd ⊢; have h8d : 8 ∣ n := h2k_dvd; omega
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

private lemma three_one_add_v3_le_d_w34 {d : ℕ} (hd4 : 4 ≤ d) (hdev : d % 2 = 0) :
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

private lemma pair_accounting_twelve_s_w34 {s : ℕ} (hs11 : 11 ≤ s) (hs_odd : s % 2 = 1) :
    104 + 25 * (s - 1).factorization 2 ≤ 12 * s := by
  set k := (s - 1).factorization 2
  have h2k_dvd : 2 ^ k ∣ s - 1 := Nat.ordProj_dvd (s - 1) 2
  have h2k_le : 2 ^ k ≤ s - 1 := Nat.le_of_dvd (by omega) h2k_dvd
  by_cases hk1 : k ≤ 1
  · omega
  · by_cases hk2 : k = 2
    · rw [hk2] at h2k_dvd ⊢; have h4d : 4 ∣ s - 1 := h2k_dvd; omega
    · by_cases hk3 : k = 3
      · rw [hk3] at h2k_dvd ⊢; have h8d : 8 ∣ s - 1 := h2k_dvd; omega
      · by_cases hk4 : k = 4
        · rw [hk4] at h2k_dvd ⊢; have h16d : 16 ∣ s - 1 := h2k_dvd; omega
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

private lemma prime_not_dvd_two_pow_mul_three_pow_w34 {q a e : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) :
    ¬(q ∣ 2 ^ a * 3 ^ e) := by
  intro hd
  rcases hq.dvd_mul.mp hd with h2 | h3
  · have := Nat.le_of_dvd (by decide) (hq.dvd_of_dvd_pow h2); omega
  · have := Nat.le_of_dvd (by decide) (hq.dvd_of_dvd_pow h3); omega

private lemma smooth_three_v3_le_d_w34 {m : ℕ} (c : MCircuitW34 m) (i : Fin m)
    {ei : ℕ} (hqi : valleyQuotW34 c i = 3 ^ ei) (hn3 : 3 ≤ c.a i + ei) :
    3 * valleyV3W34 c (nextIdxW34 c.hm i) ≤ c.d i := by
  set n := c.a i + ei
  have hstep := valley_q_step_w34 c i
  rw [hqi] at hstep
  have h3n : 3 ^ (c.a i) * 3 ^ ei = 3 ^ n := by dsimp only [n]; rw [← pow_add]
  rw [h3n] at hstep
  have hodd_nx := c.hx_odd (nextIdxW34 c.hm i)
  have hx_ne : c.x (nextIdxW34 c.hm i) ≠ 0 := by have := c.hx_ge3 (nextIdxW34 c.hm i); omega
  have hd_eq : c.d i = (3 ^ n - 1).factorization 2 := by
    have hfac := congrArg (fun t => t.factorization 2) hstep
    rw [Nat.factorization_mul (by positivity) hx_ne, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by omega : ¬(2 ∣ c.x (nextIdxW34 c.hm i))),
      add_zero] at hfac
    exact hfac.symm
  have hadd := valley_q_step_add_one_w34 c i
  rw [hqi, h3n] at hadd
  have hv3_eq : valleyV3W34 c (nextIdxW34 c.hm i) =
      (3 ^ n + (2 ^ (c.d i) - 1)).factorization 3 := by
    have hfac := congrArg (fun t => t.factorization 3) hadd
    have h2v3 : (2 ^ (c.d i)).factorization 3 = 0 := by
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(3 ∣ 2)), mul_zero]
    rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply, h2v3, zero_add] at hfac
    exact hfac
  by_cases hdev : c.d i % 2 = 0
  · have hn_even : n % 2 = 0 := by
      by_contra hno
      have h1 : (3 ^ n - 1).factorization 2 = 1 := by
        rw [two_adic_lte_three_pow_sub_one_w34 n (by omega)]
        simp [show n % 2 = 1 by omega]
      omega
    have hd_val : c.d i = 2 + n.factorization 2 := by
      rw [hd_eq, two_adic_lte_three_pow_sub_one_w34 n (by omega)]
      simp [show n % 2 ≠ 1 by omega]
    have hv2_ge1 : 1 ≤ n.factorization 2 :=
      Nat.Prime.factorization_pos_of_dvd Nat.prime_two (by omega) (by omega)
    have hd4 : 4 ≤ c.d i := by omega
    have h3v3_le : 3 * (1 + (c.d i).factorization 3) ≤ c.d i :=
      three_one_add_v3_le_d_w34 hd4 hdev
    have hd_le_np1 : c.d i ≤ n + 1 := by
      have h2k_le : 2 ^ (n.factorization 2) ≤ n :=
        Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n 2)
      have hk_lt : n.factorization 2 < 2 ^ (n.factorization 2) := Nat.lt_two_pow_self
      omega
    have hr_lt_n : 1 + (c.d i).factorization 3 < n := by omega
    set r := 1 + (c.d i).factorization 3
    have hr_eq : (2 ^ (c.d i) - 1).factorization 3 = r :=
      three_adic_lte_two_pow_sub_one_w34 (c.d i) (by omega) hdev
    have h2d_ne : 2 ^ (c.d i) - 1 ≠ 0 := by
      have : 2 ≤ 2 ^ (c.d i) := calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (c.d i) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have h3rp1_nd : ¬(3 ^ (r + 1) ∣ 2 ^ (c.d i) - 1) := fun hdiv => by
      have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three h2d_ne).mp hdiv
      omega
    have h3rp1_dvd_3n : 3 ^ (r + 1) ∣ 3 ^ n := Nat.pow_dvd_pow 3 (by omega)
    have h3rp1_nd_sum : ¬(3 ^ (r + 1) ∣ 3 ^ n + (2 ^ (c.d i) - 1)) := fun h =>
      h3rp1_nd ((Nat.dvd_add_right h3rp1_dvd_3n).mp h)
    have hv3_le_r : valleyV3W34 c (nextIdxW34 c.hm i) ≤ r := by
      by_contra hgt
      have hge : r + 1 ≤ (3 ^ n + (2 ^ (c.d i) - 1)).factorization 3 := by omega
      exact h3rp1_nd_sum ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by positivity)).mpr hge)
    omega
  · have hmod3 : 2 ^ (c.d i) % 3 = 2 := by
      have hnot1 : 2 ^ (c.d i) % 3 ≠ 1 := by
        rw [ne_eq, two_pow_mod3_eq_one_iff_even_w34]; exact hdev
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
-- §2. HEADLINE THEOREM 1 — COMPLETE `100%` ALL-`3`-COPRIME ODD-`D` BOUNDED-DROP
--     `d_j ≤ 3` VALLEY KILL (`[LQ2B]` + ALL-PRIME `p ≠ 7` VARYING-`D_j` &
--     UNBOUNDED ALL-EXPONENTS `D ≡ 1, 3 (mod 8)`!)
-- ============================================================================

/-- General composite-`g` (`5 ≤ g, ¬(2 ∣ g), ¬(3 ∣ g)`) `D ≡ 1, 3 (mod 8)` `3 ≤ d_j` forcing! -/
private lemma general_g_one_three_mod8_d_ge3_w34 {m : ℕ} (c : MCircuitW34 m) (j : Fin m)
    {g e D e' D' : ℕ} (hg5 : 5 ≤ g) (hg2 : ¬(2 ∣ g)) (hgD : g ∣ D)
    (hxj : c.x j + 1 = 2 ^ (c.a j) * 3 ^ e * D)
    (hx_nx : c.x (nextIdxW34 c.hm j) + 1 = 2 ^ (c.a (nextIdxW34 c.hm j)) * 3 ^ e' * D')
    (hD' : D' = 1 ∨ g ∣ D') (hD13 : D % 8 = 1 ∨ D % 8 = 3) :
    3 ≤ c.d j := by
  set n := c.a j + e
  have hn1 : 1 ≤ n := by have := c.ha_pos j; omega
  have hD_pos : 5 ≤ D := le_trans hg5 (Nat.le_of_dvd (by
    by_contra h0; have : D = 0 := by omega
    rw [this, mul_zero] at hxj; omega) hgD)
  have hqj : valleyQuotW34 c j = 3 ^ e * D := by
    have hv := valley_eq_w34 c j; rw [hxj] at hv
    have hmul : 2 ^ (c.a j) * (3 ^ e * D) = 2 ^ (c.a j) * valleyQuotW34 c j := by
      rw [← mul_assoc, ← hv]
    exact (Nat.mul_left_cancel (by positivity : 0 < 2 ^ (c.a j)) hmul).symm
  have hst : 3 ^ n * D - 1 = 2 ^ (c.d j) * c.x (nextIdxW34 c.hm j) := by
    have hs := valley_q_step_w34 c j; rw [hqj] at hs
    have hmul : 3 ^ (c.a j) * (3 ^ e * D) = 3 ^ n * D := by dsimp only [n]; rw [pow_add]; ring
    rwa [hmul] at hs
  have h1 : 1 ≤ 3 ^ n * D := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
  have hnot_mod3 : (3 ^ n * D) % 8 ≠ 3 := by
    intro hmod3
    have hd1 : c.d j = 1 := by
      by_contra hne1
      have h4d : 4 ∣ 3 ^ n * D - 1 := by
        rw [hst]; exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (show 2 ≤ c.d j by have := c.hd_pos j; omega)) _
      omega
    rw [hd1, pow_one] at hst
    have h2x : 2 * (c.x (nextIdxW34 c.hm j) + 1) = 3 ^ n * D + 1 := by omega
    have hg_nd : ¬(g ∣ 3 ^ n * D + 1) := fun hdiv => by
      have hg1 : g ∣ 1 := (Nat.dvd_add_right (dvd_mul_of_dvd_right hgD _)).mp hdiv
      have := Nat.le_of_dvd (by decide) hg1; omega
    have hD'1 : D' = 1 := by
      rcases hD' with rfl | hgD'
      · rfl
      · exfalso; apply hg_nd; rw [← h2x, hx_nx]
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hgD' _) _
    have h3_nd : ¬(3 ∣ 3 ^ n * D + 1) := fun hdiv =>
      absurd ((Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _)).mp hdiv) (by decide)
    have he'0 : e' = 0 := by
      by_contra hne0; apply h3_nd; rw [← h2x, hx_nx]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 3 hne0) _) _) _
    rw [he'0, hD'1, pow_zero, mul_one, mul_one] at hx_nx
    rw [hx_nx] at h2x
    have ha'1 : c.a (nextIdxW34 c.hm j) = 1 := by
      by_contra hne1
      have h4d : 4 ∣ 2 ^ (c.a (nextIdxW34 c.hm j)) :=
        Nat.pow_dvd_pow 2 (show 2 ≤ c.a (nextIdxW34 c.hm j) by have := c.ha_pos (nextIdxW34 c.hm j); omega)
      have h8d : 8 ∣ 2 * 2 ^ (c.a (nextIdxW34 c.hm j)) := by obtain ⟨r, hr⟩ := h4d; exact ⟨r, by omega⟩
      rw [h2x] at h8d; omega
    rw [ha'1, pow_one] at hx_nx
    have := c.hx_ge3 (nextIdxW34 c.hm j); omega
  have hmod1 : (3 ^ n * D) % 8 = 1 := by
    have h3m := three_pow_mod8_w34 n
    have hmul : (3 ^ n * D) % 8 = ((3 ^ n % 8) * (D % 8)) % 8 := Nat.mul_mod _ _ 8
    rw [h3m] at hmul
    rcases hD13 with hD1 | hD3
    · by_cases hne : n % 2 = 0 <;> simp [hne, hD1] at hmul <;> omega
    · by_cases hne : n % 2 = 0 <;> simp [hne, hD3] at hmul <;> omega
  have h8d : 8 ∣ 2 ^ (c.d j) * c.x (nextIdxW34 c.hm j) := by rw [← hst]; omega
  have hodd_x := c.hx_odd (nextIdxW34 c.hm j)
  have hcop : Nat.Coprime 8 (c.x (nextIdxW34 c.hm j)) := by
    have h2c : Nat.Coprime 2 (c.x (nextIdxW34 c.hm j)) :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
    simpa using h2c.pow_left 3
  have h8_pow : 2 ^ 3 ∣ 2 ^ (c.d j) := hcop.dvd_of_dvd_mul_right h8d
  have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by positivity)).mp h8_pow
  rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same] at hle
  exact hle

/-- Small `{2, 3}`-smooth exponent exclusions `n ∈ {2, 4, 6, 8}` under general odd `g ≥ 5, 3 ∤ g`. -/
private lemma kill_small_smooth_n_general_g_w34 {m : ℕ} (c : MCircuitW34 m)
    {g : ℕ} (hg5 : 5 ≤ g) (hg2 : ¬(2 ∣ g)) (_hg3 : ¬(3 ∣ g)) {e D : Fin m → ℕ}
    (hx_eq : ∀ j : Fin m, c.x j + 1 = 2 ^ (c.a j) * 3 ^ (e j) * D j)
    (hD_odd : ∀ j : Fin m, D j % 2 = 1)
    (hDg : ∀ j : Fin m, D j = 1 ∨ g ∣ D j) :
    (∀ i : Fin m, D i = 1 → c.a i + e i ≠ 2) ∧
    (∀ i : Fin m, D i = 1 → c.a i + e i ≠ 4) ∧
    (∀ i : Fin m, D i = 1 → c.a i + e i ≠ 6) ∧
    (∀ i : Fin m, D i = 1 → c.a i + e i ≠ 8) := by
  have hq : ∀ j : Fin m, valleyQuotW34 c j = 3 ^ (e j) * D j := by
    intro j
    have hv := valley_eq_w34 c j; rw [hx_eq j] at hv
    have hmul : 2 ^ (c.a j) * (3 ^ (e j) * D j) = 2 ^ (c.a j) * valleyQuotW34 c j := by
      rw [← mul_assoc, ← hv]
    exact (Nat.mul_left_cancel (by positivity : 0 < 2 ^ (c.a j)) hmul).symm
  have hkill_x5 : ∀ i : Fin m, c.x i = 5 → False := by
    intro i hx5
    have hv := hx_eq i; rw [hx5] at hv
    have hD1 : D i = 1 := by
      rcases hDg i with h1 | hgD
      · exact h1
      · exfalso
        have hg6 : g ∣ 6 := by rw [show (6 : ℕ) = 5 + 1 by decide, hv]; exact dvd_mul_of_dvd_right hgD _
        have hle := Nat.le_of_dvd (by decide) hg6
        have hne5 : g ≠ 5 := fun h => by subst h; exact absurd hg6 (by decide)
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
    have hs := valley_q_step_w34 c i
    rw [hq i, hD1, mul_one, ha1, he1] at hs; norm_num at hs
    have hdiv : c.x (nextIdxW34 c.hm i) ∣ 8 := ⟨2 ^ (c.d i), by rw [mul_comm]; exact hs⟩
    have := Nat.le_of_dvd (by decide) hdiv
    have := c.hx_ge3 (nextIdxW34 c.hm i); have := c.hx_odd (nextIdxW34 c.hm i)
    have hne3 : c.x (nextIdxW34 c.hm i) ≠ 3 := fun h => by rw [h] at hdiv; exact absurd hdiv (by decide)
    have hne5 : c.x (nextIdxW34 c.hm i) ≠ 5 := fun h => by rw [h] at hdiv; exact absurd hdiv (by decide)
    have hne7 : c.x (nextIdxW34 c.hm i) ≠ 7 := fun h => by rw [h] at hdiv; exact absurd hdiv (by decide)
    omega
  have hkill_n2 : ∀ i : Fin m, D i = 1 → c.a i + e i = 2 → False := by
    intro i hDi1 hn2
    have hs := valley_q_step_w34 c i
    rw [hq i, hDi1, mul_one, ← pow_add, hn2] at hs; norm_num at hs
    have hdiv : c.x (nextIdxW34 c.hm i) ∣ 8 := ⟨2 ^ (c.d i), by rw [mul_comm]; exact hs⟩
    have := Nat.le_of_dvd (by decide) hdiv
    have := c.hx_ge3 (nextIdxW34 c.hm i); have := c.hx_odd (nextIdxW34 c.hm i)
    have hne3 : c.x (nextIdxW34 c.hm i) ≠ 3 := fun h => by rw [h] at hdiv; exact absurd hdiv (by decide)
    have hne5 : c.x (nextIdxW34 c.hm i) ≠ 5 := fun h => by rw [h] at hdiv; exact absurd hdiv (by decide)
    have hne7 : c.x (nextIdxW34 c.hm i) ≠ 7 := fun h => by rw [h] at hdiv; exact absurd hdiv (by decide)
    omega
  have hkill_n4 : ∀ i : Fin m, D i = 1 → c.a i + e i = 4 → False := by
    intro i hDi1 hn4
    have hs := valley_q_step_w34 c i
    rw [hq i, hDi1, mul_one, ← pow_add, hn4] at hs
    have hodd := c.hx_odd (nextIdxW34 c.hm i)
    have hx_ne : c.x (nextIdxW34 c.hm i) ≠ 0 := by have := c.hx_ge3 (nextIdxW34 c.hm i); omega
    have hfac := congrArg (fun t => t.factorization 2) hs
    rw [Nat.factorization_mul (by positivity) hx_ne, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by omega : ¬(2 ∣ c.x (nextIdxW34 c.hm i))), add_zero] at hfac
    have h80 : (3 ^ 4 - 1).factorization 2 = 4 := by
      rw [show (3 ^ 4 - 1 : ℕ) = 2 ^ 4 * 5 by decide,
        Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(2 ∣ 5)), add_zero]
    have hd4 : c.d i = 4 := by omega
    rw [hd4] at hs; norm_num at hs
    exact hkill_x5 (nextIdxW34 c.hm i) (by omega)
  have hkill_n6 : ∀ i : Fin m, D i = 1 → c.a i + e i = 6 → False := by
    intro i hDi1 hn6
    have hs := valley_q_step_w34 c i
    rw [hq i, hDi1, mul_one, ← pow_add, hn6] at hs
    have hodd := c.hx_odd (nextIdxW34 c.hm i)
    have hx_ne : c.x (nextIdxW34 c.hm i) ≠ 0 := by have := c.hx_ge3 (nextIdxW34 c.hm i); omega
    have hfac := congrArg (fun t => t.factorization 2) hs
    rw [Nat.factorization_mul (by positivity) hx_ne, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by omega : ¬(2 ∣ c.x (nextIdxW34 c.hm i))), add_zero] at hfac
    have h728 : (3 ^ 6 - 1).factorization 2 = 3 := by
      rw [show (3 ^ 6 - 1 : ℕ) = 2 ^ 3 * 91 by decide,
        Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(2 ∣ 91)), add_zero]
    have hd3 : c.d i = 3 := by omega
    rw [hd3] at hs; norm_num at hs
    set i1 := nextIdxW34 c.hm i
    have hx91 : c.x i1 = 91 := by omega
    have hv1 := hx_eq i1; rw [hx91] at hv1
    rcases hDg i1 with hD1_1 | hgD1
    · rw [hD1_1, mul_one] at hv1
      have h23 : 23 ∣ 2 ^ (c.a i1) * 3 ^ (e i1) := ⟨4, by omega⟩
      exact prime_not_dvd_two_pow_mul_three_pow_w34 (by norm_num : Nat.Prime 23) (by decide) h23
    · have he1_0 : e i1 = 0 := by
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
      have hg_eq23 : g = 23 := by
        have hg23 : g ∣ 23 := hD1_eq23 ▸ hgD1
        rcases (by norm_num : Nat.Prime 23).eq_one_or_self_of_dvd g hg23 with h1 | h23
        · omega
        · exact h23
      have ha1_2 : c.a i1 = 2 := by
        rw [hD1_eq23] at hv1
        have h4 : 2 ^ (c.a i1) = 2 ^ 2 := by omega
        exact Nat.pow_right_injective (by decide : 2 ≤ 2) h4
      have hs1 := valley_q_step_w34 c i1
      rw [hq i1, he1_0, hD1_eq23, ha1_2] at hs1; norm_num at hs1
      have hd1_1 : c.d i1 = 1 := by
        by_contra hne1
        have h4d : 4 ∣ 206 := dvd_trans (Nat.pow_dvd_pow 2 (show 2 ≤ c.d i1 by have := c.hd_pos i1; omega))
          ⟨c.x (nextIdxW34 c.hm i1), hs1⟩
        exact absurd h4d (by decide)
      rw [hd1_1] at hs1; norm_num at hs1
      set i2 := nextIdxW34 c.hm i1
      have hx103 : c.x i2 = 103 := by omega
      have hv2 := hx_eq i2; rw [hx103] at hv2
      have hD2_1 : D i2 = 1 := by
        rcases hDg i2 with h1 | hgD2
        · exact h1
        · exfalso
          have h23_104 : 23 ∣ 104 := by
            rw [show (104 : ℕ) = 103 + 1 by decide, hv2, ← hg_eq23]
            exact dvd_mul_of_dvd_right hgD2 _
          exact absurd h23_104 (by decide)
      rw [hD2_1, mul_one] at hv2
      have h13 : 13 ∣ 2 ^ (c.a i2) * 3 ^ (e i2) := ⟨8, by omega⟩
      exact prime_not_dvd_two_pow_mul_three_pow_w34 (by norm_num : Nat.Prime 13) (by decide) h13
  have hkill_n8 : ∀ i : Fin m, D i = 1 → c.a i + e i = 8 → False := by
    intro i hDi1 hn8
    have hs := valley_q_step_w34 c i
    rw [hq i, hDi1, mul_one, ← pow_add, hn8] at hs
    have hodd := c.hx_odd (nextIdxW34 c.hm i)
    have hx_ne : c.x (nextIdxW34 c.hm i) ≠ 0 := by have := c.hx_ge3 (nextIdxW34 c.hm i); omega
    have hfac := congrArg (fun t => t.factorization 2) hs
    rw [Nat.factorization_mul (by positivity) hx_ne, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by omega : ¬(2 ∣ c.x (nextIdxW34 c.hm i))), add_zero] at hfac
    have h6560 : (3 ^ 8 - 1).factorization 2 = 5 := by
      rw [show (3 ^ 8 - 1 : ℕ) = 2 ^ 5 * 205 by decide,
        Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(2 ∣ 205)), add_zero]
    have hd5 : c.d i = 5 := by omega
    rw [hd5] at hs; norm_num at hs
    set i1 := nextIdxW34 c.hm i
    have hx205 : c.x i1 = 205 := by omega
    have hv1 := hx_eq i1; rw [hx205] at hv1
    rcases hDg i1 with hD1_1 | hgD1
    · rw [hD1_1, mul_one] at hv1
      have h103 : 103 ∣ 2 ^ (c.a i1) * 3 ^ (e i1) := ⟨2, by omega⟩
      exact prime_not_dvd_two_pow_mul_three_pow_w34 (by norm_num : Nat.Prime 103) (by decide) h103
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
      have hg_eq103 : g = 103 := by
        have hg103 : g ∣ 103 := hD1_eq103 ▸ hgD1
        rcases (by norm_num : Nat.Prime 103).eq_one_or_self_of_dvd g hg103 with h1 | h103
        · omega
        · exact h103
      have ha1_1 : c.a i1 = 1 := by
        rw [hD1_eq103] at hv1
        have h2 : 2 ^ (c.a i1) = 2 ^ 1 := by omega
        exact Nat.pow_right_injective (by decide : 2 ≤ 2) h2
      have hs1 := valley_q_step_w34 c i1
      rw [hq i1, he1_0, hD1_eq103, ha1_1] at hs1; norm_num at hs1
      have hodd2 := c.hx_odd (nextIdxW34 c.hm i1)
      have hd1_2 : c.d i1 = 2 := by
        have hne1 : c.d i1 ≠ 1 := fun h => by rw [h] at hs1; omega
        have hlt3 : ¬(3 ≤ c.d i1) := fun h => by
          have h8d : 8 ∣ 308 := dvd_trans (Nat.pow_dvd_pow 2 h) ⟨c.x (nextIdxW34 c.hm i1), hs1⟩
          exact absurd h8d (by decide)
        have := c.hd_pos i1; omega
      rw [hd1_2] at hs1; norm_num at hs1
      set i2 := nextIdxW34 c.hm i1
      have hx77 : c.x i2 = 77 := by omega
      have hv2 := hx_eq i2; rw [hx77] at hv2
      have hD2_1 : D i2 = 1 := by
        rcases hDg i2 with h1 | hgD2
        · exact h1
        · exfalso
          have h103_78 : 103 ∣ 78 := by
            rw [show (78 : ℕ) = 77 + 1 by decide, hv2, ← hg_eq103]
            exact dvd_mul_of_dvd_right hgD2 _
          exact absurd h103_78 (by decide)
      rw [hD2_1, mul_one] at hv2
      have h13 : 13 ∣ 2 ^ (c.a i2) * 3 ^ (e i2) := ⟨6, by omega⟩
      exact prime_not_dvd_two_pow_mul_three_pow_w34 (by norm_num : Nat.Prime 13) (by decide) h13
  exact ⟨hkill_n2, hkill_n4, hkill_n6, hkill_n8⟩

/-- Master composite-`g` (`5 ≤ g, ¬(2 ∣ g), ¬(3 ∣ g), g ≠ 7`) Zero-Mod-`8` `d_j ≤ 3` Kill!
Also handles `g = 7` whenever every `D_j > 1` satisfies `D_j % 8 ∈ {5, 7}`! -/
private lemma general_g_drop_le_three_kill_w34 {m : ℕ} (c : MCircuitW34 m)
    {g : ℕ} (hg5 : 5 ≤ g) (hg2 : ¬(2 ∣ g)) (hg3 : ¬(3 ∣ g)) {e D : Fin m → ℕ}
    (hx_eq : ∀ j : Fin m, c.x j + 1 = 2 ^ (c.a j) * 3 ^ (e j) * D j)
    (hD_odd : ∀ j : Fin m, D j % 2 = 1) (hD_nd3 : ∀ j : Fin m, ¬(3 ∣ D j))
    (hDg : ∀ j : Fin m, D j = 1 ∨ g ∣ D j)
    (hdrop3 : ∀ j : Fin m, D j ≠ 1 → (D j % 8 = 1 ∨ D j % 8 = 3) → c.d j ≤ 3 ∧ g ≠ 7) :
    False := by
  have hD_pos : ∀ j : Fin m, 1 ≤ D j := fun j => by have := hD_odd j; omega
  have hq : ∀ j : Fin m, valleyQuotW34 c j = 3 ^ (e j) * D j := by
    intro j
    have hv := valley_eq_w34 c j; rw [hx_eq j] at hv
    have hmul : 2 ^ (c.a j) * (3 ^ (e j) * D j) = 2 ^ (c.a j) * valleyQuotW34 c j := by
      rw [← mul_assoc, ← hv]
    exact (Nat.mul_left_cancel (by positivity : 0 < 2 ^ (c.a j)) hmul).symm
  have he_v3 : ∀ j : Fin m, e j = valleyV3W34 c j := by
    intro j
    dsimp only [valleyV3W34]
    rw [hx_eq j, Nat.factorization_mul (by positivity) (by have := hD_pos j; omega),
      Nat.factorization_mul (by positivity) (by positivity),
      Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(3 ∣ 2)), mul_zero, zero_add,
      Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (hD_nd3 j), add_zero]
  obtain ⟨hkill_n2, hkill_n4, hkill_n6, hkill_n8⟩ :=
    kill_small_smooth_n_general_g_w34 c hg5 hg2 hg3 hx_eq hD_odd hDg
  set P := Finset.univ.filter (fun j : Fin m => D j ≠ 1)
  set Q := P.image (nextIdxW34 c.hm)
  set R := Finset.univ \ (P ∪ Q)
  set fL : Fin m → ℕ := fun i => 21 * c.d i + 12 * e (nextIdxW34 c.hm i)
  set fR : Fin m → ℕ := fun i => 12 * (c.a i + e i)
  have hP_step : ∀ j ∈ P,
      D (nextIdxW34 c.hm j) = 1 ∧
      fL j + fL (nextIdxW34 c.hm j) ≤ fR j + fR (nextIdxW34 c.hm j) := by
    intro j hjP
    have hDj_ne1 : D j ≠ 1 := (Finset.mem_filter.mp hjP).2
    have hgDj : g ∣ D j := by rcases hDg j with h1 | hgD; exact absurd h1 hDj_ne1; exact hgD
    have hDj5 : 5 ≤ D j := le_trans hg5 (Nat.le_of_dvd (hD_pos j) hgDj)
    set n := c.a j + e j
    have hn1 : 1 ≤ n := by have := c.ha_pos j; omega
    set j1 := nextIdxW34 c.hm j
    have hadd := valley_q_step_add_one_w34 c j
    rw [hq j, show 3 ^ (c.a j) * (3 ^ (e j) * D j) = 3 ^ n * D j by dsimp only [n]; rw [pow_add]; ring] at hadd
    have hDj_mod : (D j % 8 = 1 ∨ D j % 8 = 3) ∨ (D j % 8 = 5 ∨ D j % 8 = 7) := by
      have := hD_odd j; omega
    rcases hDj_mod with h13 | h57
    · -- Case D j % 8 ∈ {1, 3}: c.d j = 3, g ≠ 7 ⇒ D j1 = 1, e j1 = 0, a j1 odd ≥ 7 ⇒ 84 ≤ 96!
      obtain ⟨hd_le3, hg_ne7⟩ := hdrop3 j hDj_ne1 h13
      have hd_ge3 := general_g_one_three_mod8_d_ge3_w34 c j hg5 hg2 hgDj (hx_eq j) (hx_eq j1) (hDg j1) h13
      have hd3 : c.d j = 3 := by omega
      have hDj1_1 : D j1 = 1 := by
        rcases hDg j1 with h1' | hgD1
        · exact h1'
        · exfalso
          have hg_lhs : g ∣ 2 ^ (c.d j) * (c.x j1 + 1) := by
            rw [hx_eq j1]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hgD1 _) _
          rw [hadd, hd3] at hg_lhs
          have hg7 : g ∣ 7 := (Nat.dvd_add_right (dvd_mul_of_dvd_right hgDj _)).mp hg_lhs
          have hle := Nat.le_of_dvd (by decide) hg7
          have hne5 : g ≠ 5 := fun h => by subst h; exact absurd hg7 (by decide)
          omega
      refine ⟨hDj1_1, ?_⟩
      have hv1 := hx_eq j1; rw [hDj1_1, mul_one] at hv1
      have hmain : 2 ^ (c.a j1 + 3) * 3 ^ (e j1) = 3 ^ n * D j + 7 := by
        have hL : 2 ^ 3 * (c.x j1 + 1) = 2 ^ (c.a j1 + 3) * 3 ^ (e j1) := by
          rw [hv1, pow_add]; ring
        rw [hd3] at hadd; rw [← hL, hadd]; norm_num
      have he1_0 : e j1 = 0 := by
        by_contra hne0
        have h3L : 3 ∣ 2 ^ (c.a j1 + 3) * 3 ^ (e j1) := dvd_mul_of_dvd_right (dvd_pow_self 3 hne0) _
        rw [hmain] at h3L
        exact absurd ((Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _)).mp h3L) (by decide)
      rw [he1_0, pow_zero, mul_one] at hmain
      have ha1_odd : c.a j1 % 2 = 1 := by
        have hmod3 : 2 ^ (c.a j1 + 3) % 3 = 1 := by
          rw [hmain]
          have h3d : 3 ∣ 3 ^ n * D j := dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
          obtain ⟨k, hk⟩ := h3d; rw [hk]; omega
        have hev := (two_pow_mod3_eq_one_iff_even_w34 (c.a j1 + 3)).mp hmod3
        omega
      -- Rule out a j1 ∈ {1, 3, 5}!
      have ha1_ge7 : 7 ≤ c.a j1 := by
        by_contra hlt7
        have hcases : c.a j1 = 1 ∨ c.a j1 = 3 ∨ c.a j1 = 5 := by omega
        rcases hcases with ha1 | ha3 | ha5
        · rw [ha1] at hmain; norm_num at hmain
          have h3n : 3 ≤ 3 ^ n := calc 3 = 3 ^ 1 := (pow_one 3).symm
            _ ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) hn1
          nlinarith
        · -- a j1 = 3: 3^n * D j = 57 = 3 * 19 ⇒ D j = 19, g = 19, n_{j1} = 3 ⇒ x_{j2} = 13 ⇒ 14 = 2*7, dead!
          rw [ha3] at hmain; norm_num at hmain
          have h19 : 19 ∣ D j := by
            have h19m : 19 ∣ 3 ^ n * D j := ⟨3, by omega⟩
            exact ((by decide : Nat.Coprime 19 3).pow_right n).dvd_of_dvd_mul_left h19m
          have hDj19 : D j = 19 := by
            obtain ⟨k, hk⟩ := h19
            have h3n : 3 ≤ 3 ^ n := calc 3 = 3 ^ 1 := (pow_one 3).symm
              _ ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) hn1
            have : k = 1 := by
              by_contra hkne1
              have : 2 ≤ k := by omega
              nlinarith
            omega
          have hg19 : g = 19 := by
            rcases (by norm_num : Nat.Prime 19).eq_one_or_self_of_dvd g (hDj19 ▸ hgDj) with h1 | h19'
            · omega
            · exact h19'
          have hs1 := valley_q_step_w34 c j1
          rw [hq j1, hDj1_1, he1_0, ha3] at hs1; norm_num at hs1
          have hd_j1 : c.d j1 = 1 := by
            by_contra hne1
            have h4d : 4 ∣ 26 := dvd_trans (Nat.pow_dvd_pow 2 (show 2 ≤ c.d j1 by have := c.hd_pos j1; omega))
              ⟨c.x (nextIdxW34 c.hm j1), hs1⟩
            exact absurd h4d (by decide)
          rw [hd_j1] at hs1; norm_num at hs1
          set j2 := nextIdxW34 c.hm j1
          have hx13 : c.x j2 = 13 := by omega
          have hv2 := hx_eq j2; rw [hx13] at hv2
          have hD2_1 : D j2 = 1 := by
            rcases hDg j2 with h1' | hgD2
            · exact h1'
            · exfalso
              have h19_14 : 19 ∣ 14 := by
                rw [show (14 : ℕ) = 13 + 1 by decide, hv2, ← hg19]; exact dvd_mul_of_dvd_right hgD2 _
              exact absurd h19_14 (by decide)
          rw [hD2_1, mul_one] at hv2
          have h7 : 7 ∣ 2 ^ (c.a j2) * 3 ^ (e j2) := ⟨2, by omega⟩
          exact prime_not_dvd_two_pow_mul_three_pow_w34 (by norm_num : Nat.Prime 7) (by decide) h7
        · -- a j1 = 5: 3^n * D j = 249 = 3 * 83 ⇒ D j = 83, g = 83, n_{j1} = 5 ⇒ x_{j2} = 121 ⇒ 122 = 2*61, dead!
          rw [ha5] at hmain; norm_num at hmain
          have h83 : 83 ∣ D j := by
            have h83m : 83 ∣ 3 ^ n * D j := ⟨3, by omega⟩
            exact ((by decide : Nat.Coprime 83 3).pow_right n).dvd_of_dvd_mul_left h83m
          have hDj83 : D j = 83 := by
            obtain ⟨k, hk⟩ := h83
            have h3n : 3 ≤ 3 ^ n := calc 3 = 3 ^ 1 := (pow_one 3).symm
              _ ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) hn1
            have : k = 1 := by
              by_contra hkne1
              have : 2 ≤ k := by omega
              nlinarith
            omega
          have hg83 : g = 83 := by
            rcases (by norm_num : Nat.Prime 83).eq_one_or_self_of_dvd g (hDj83 ▸ hgDj) with h1 | h83'
            · omega
            · exact h83'
          have hs1 := valley_q_step_w34 c j1
          rw [hq j1, hDj1_1, he1_0, ha5] at hs1; norm_num at hs1
          have hd_j1 : c.d j1 = 1 := by
            by_contra hne1
            have h4d : 4 ∣ 242 := dvd_trans (Nat.pow_dvd_pow 2 (show 2 ≤ c.d j1 by have := c.hd_pos j1; omega))
              ⟨c.x (nextIdxW34 c.hm j1), hs1⟩
            exact absurd h4d (by decide)
          rw [hd_j1] at hs1; norm_num at hs1
          set j2 := nextIdxW34 c.hm j1
          have hx121 : c.x j2 = 121 := by omega
          have hv2 := hx_eq j2; rw [hx121] at hv2
          have hD2_1 : D j2 = 1 := by
            rcases hDg j2 with h1' | hgD2
            · exact h1'
            · exfalso
              have h83_122 : 83 ∣ 122 := by
                rw [show (122 : ℕ) = 121 + 1 by decide, hv2, ← hg83]; exact dvd_mul_of_dvd_right hgD2 _
              exact absurd h83_122 (by decide)
          rw [hD2_1, mul_one] at hv2
          have h61 : 61 ∣ 2 ^ (c.a j2) * 3 ^ (e j2) := ⟨2, by omega⟩
          exact prime_not_dvd_two_pow_mul_three_pow_w34 (by norm_num : Nat.Prime 61) (by decide) h61
      -- At j1: a j1 odd ≥ 7, e j1 = 0, D j1 = 1 ⇒ d j1 = 1, e (next j1) = 0 ⇒ 84 ≤ 96!
      have hd_j1 : c.d j1 = 1 := by
        have hs1 := valley_q_step_w34 c j1
        rw [hq j1, hDj1_1, he1_0, pow_zero, mul_one, mul_one] at hs1
        have hodd2 := c.hx_odd (nextIdxW34 c.hm j1)
        have hx2_ne : c.x (nextIdxW34 c.hm j1) ≠ 0 := by have := c.hx_ge3 (nextIdxW34 c.hm j1); omega
        have hfac := congrArg (fun t => t.factorization 2) hs1
        rw [Nat.factorization_mul (by positivity) hx2_ne, Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd (by omega : ¬(2 ∣ c.x (nextIdxW34 c.hm j1))),
          add_zero, two_adic_lte_three_pow_sub_one_w34 (c.a j1) (by omega)] at hfac
        simp only [ha1_odd, ↓reduceIte] at hfac
        exact hfac.symm
      have he_j2 : e (nextIdxW34 c.hm j1) = 0 := by
        have h3le := smooth_three_v3_le_d_w34 c j1 (by rw [hq j1, hDj1_1, mul_one]) (by omega)
        rw [← he_v3 (nextIdxW34 c.hm j1), hd_j1] at h3le; omega
      dsimp only [fL, fR]
      change 21 * c.d j + 12 * e j1 + (21 * c.d j1 + 12 * e (nextIdxW34 c.hm j1)) ≤
        12 * (c.a j + e j) + 12 * (c.a j1 + e j1)
      rw [hd3, he1_0, hd_j1, he_j2]; omega
    · -- Case D j % 8 ∈ {5, 7}: d_j ∈ {1, 2}, D j1 = 1, pair accounting!
      have hst : 3 ^ n * D j - 1 = 2 ^ (c.d j) * c.x j1 := by
        have hs := valley_q_step_w34 c j; rw [hq j] at hs
        have hmul : 3 ^ (c.a j) * (3 ^ (e j) * D j) = 3 ^ n * D j := by dsimp only [n]; rw [pow_add]; ring
        rwa [hmul] at hs
      have h1 : 1 ≤ 3 ^ n * D j := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
      have h3m := three_pow_mod8_w34 n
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
      have hDj1_1 : D j1 = 1 := by
        rcases hDg j1 with h1' | hgD1
        · exact h1'
        · exfalso
          have hg_lhs : g ∣ 2 ^ (c.d j) * (c.x j1 + 1) := by
            rw [hx_eq j1]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hgD1 _) _
          rw [hadd] at hg_lhs
          have hg_2dm1 : g ∣ 2 ^ (c.d j) - 1 :=
            (Nat.dvd_add_right (dvd_mul_of_dvd_right hgDj _)).mp hg_lhs
          rcases hd12 with hd1 | hd2
          · rw [hd1] at hg_2dm1; have := Nat.le_of_dvd (by decide) hg_2dm1; omega
          · rw [hd2] at hg_2dm1; have := Nat.le_of_dvd (by decide) hg_2dm1; omega
      refine ⟨hDj1_1, ?_⟩
      have hv1 := hx_eq j1; rw [hDj1_1, mul_one] at hv1
      have hmain : 2 ^ (c.a j1 + c.d j) * 3 ^ (e j1) = 3 ^ n * D j + (2 ^ (c.d j) - 1) := by
        have hL : 2 ^ (c.d j) * (c.x j1 + 1) = 2 ^ (c.a j1 + c.d j) * 3 ^ (e j1) := by
          rw [hv1, pow_add]; ring
        rw [← hL, hadd]
      rcases hd12 with hd1 | hd2
      · rw [hd1] at hmain; norm_num at hmain
        have he1_0 : e j1 = 0 := by
          by_contra hne0
          have h3L : 3 ∣ 2 ^ (c.a j1 + 1) * 3 ^ (e j1) := dvd_mul_of_dvd_right (dvd_pow_self 3 hne0) _
          rw [hmain] at h3L
          exact absurd ((Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _)).mp h3L) (by decide)
        rw [he1_0, pow_zero, mul_one] at hmain
        have ha1_odd : c.a j1 % 2 = 1 := by
          have hmod3 : 2 ^ (c.a j1 + 1) % 3 = 1 := by
            rw [hmain]
            have h3d : 3 ∣ 3 ^ n * D j := dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
            obtain ⟨k, hk⟩ := h3d; rw [hk]; omega
          have hev := (two_pow_mod3_eq_one_iff_even_w34 (c.a j1 + 1)).mp hmod3; omega
        have ha1_ge3 : 3 ≤ c.a j1 := by
          have h16 : 16 ≤ 2 ^ (c.a j1 + 1) := by
            have h3n : 3 ≤ 3 ^ n := calc 3 = 3 ^ 1 := (pow_one 3).symm
              _ ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) hn1
            nlinarith
          by_contra hlt3
          have : 2 ^ (c.a j1 + 1) ≤ 8 := calc 2 ^ (c.a j1 + 1) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
            _ = 8 := by decide
          omega
        have hd_j1 : c.d j1 = 1 := by
          have hs1 := valley_q_step_w34 c j1
          rw [hq j1, hDj1_1, he1_0, pow_zero, mul_one, mul_one] at hs1
          have hodd2 := c.hx_odd (nextIdxW34 c.hm j1)
          have hx2_ne : c.x (nextIdxW34 c.hm j1) ≠ 0 := by have := c.hx_ge3 (nextIdxW34 c.hm j1); omega
          have hfac := congrArg (fun t => t.factorization 2) hs1
          rw [Nat.factorization_mul (by positivity) hx2_ne, Finsupp.add_apply,
            Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd (by omega : ¬(2 ∣ c.x (nextIdxW34 c.hm j1))),
            add_zero, two_adic_lte_three_pow_sub_one_w34 (c.a j1) (by omega)] at hfac
          simp only [ha1_odd, ↓reduceIte] at hfac; exact hfac.symm
        have he_j2 : e (nextIdxW34 c.hm j1) = 0 := by
          have h3le := smooth_three_v3_le_d_w34 c j1 (by rw [hq j1, hDj1_1, mul_one]) (by omega)
          rw [← he_v3 (nextIdxW34 c.hm j1), hd_j1] at h3le; omega
        dsimp only [fL, fR]
        change 21 * c.d j + 12 * e j1 + (21 * c.d j1 + 12 * e (nextIdxW34 c.hm j1)) ≤
          12 * (c.a j + e j) + 12 * (c.a j1 + e j1)
        rw [hd1, he1_0, hd_j1, he_j2]; omega
      · rw [hd2] at hmain
        by_cases hn2 : 2 ≤ n
        · have h3sp : 3 ^ n * D j + (2 ^ 2 - 1) = 3 * (3 ^ (n - 1) * D j + 1) := by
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
            exact absurd ((Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _)).mp h3R) (by decide)
          rw [he1_1, pow_one] at hmain
          have hpow_eq : 2 ^ (c.a j1 + 2) = 3 ^ (n - 1) * D j + 1 := by omega
          have ha1_ev : c.a j1 % 2 = 0 := by
            have hmod3 : 2 ^ (c.a j1 + 2) % 3 = 1 := by
              rw [hpow_eq]
              have h3d : 3 ∣ 3 ^ (n - 1) * D j := dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
              obtain ⟨k, hk⟩ := h3d; rw [hk]; omega
            have hev := (two_pow_mod3_eq_one_iff_even_w34 (c.a j1 + 2)).mp hmod3; omega
          have ha1_ge2 : 2 ≤ c.a j1 := by
            have h16 : 16 ≤ 2 ^ (c.a j1 + 2) := by
              have h3nm1 : 3 ≤ 3 ^ (n - 1) := calc 3 = 3 ^ 1 := (pow_one 3).symm
                _ ≤ 3 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
              nlinarith
            by_contra hlt2
            have : 2 ^ (c.a j1 + 2) ≤ 8 := calc 2 ^ (c.a j1 + 2) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
              _ = 8 := by decide
            omega
          have ha1_ne2 : c.a j1 ≠ 2 := by
            intro ha1_2
            rw [ha1_2] at hpow_eq; norm_num at hpow_eq
            have hDj_eq5 : D j = 5 := by
              have h3nm1 : 3 ≤ 3 ^ (n - 1) := calc 3 = 3 ^ 1 := (pow_one 3).symm
                _ ≤ 3 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
              nlinarith
            have hg5_eq : g = 5 := by
              rcases (by norm_num : Nat.Prime 5).eq_one_or_self_of_dvd g (hDj_eq5 ▸ hgDj) with h1' | h5'
              · omega
              · exact h5'
            have hs1 := valley_q_step_w34 c j1
            rw [hq j1, hDj1_1, mul_one, ha1_2, he1_1] at hs1; norm_num at hs1
            have hd_j1 : c.d j1 = 1 := by
              by_contra hne1
              have h4d : 4 ∣ 26 := dvd_trans (Nat.pow_dvd_pow 2 (show 2 ≤ c.d j1 by have := c.hd_pos j1; omega))
                ⟨c.x (nextIdxW34 c.hm j1), hs1⟩
              exact absurd h4d (by decide)
            rw [hd_j1] at hs1; norm_num at hs1
            set j2 := nextIdxW34 c.hm j1
            have hx13 : c.x j2 = 13 := by omega
            have hv2 := hx_eq j2; rw [hx13] at hv2
            have hD2_1 : D j2 = 1 := by
              rcases hDg j2 with h1' | hgD2
              · exact h1'
              · exfalso
                have h5_14 : 5 ∣ 14 := by
                  rw [show (14 : ℕ) = 13 + 1 by decide, hv2, ← hg5_eq]; exact dvd_mul_of_dvd_right hgD2 _
                exact absurd h5_14 (by decide)
            rw [hD2_1, mul_one] at hv2
            have h7 : 7 ∣ 2 ^ (c.a j2) * 3 ^ (e j2) := ⟨2, by omega⟩
            exact prime_not_dvd_two_pow_mul_three_pow_w34 (by norm_num : Nat.Prime 7) (by decide) h7
          have ha1_ge4 : 4 ≤ c.a j1 := by omega
          have hd_j1 : c.d j1 = 1 := by
            have hs1 := valley_q_step_w34 c j1
            rw [hq j1, hDj1_1, mul_one, ← pow_add] at hs1
            have hodd2 := c.hx_odd (nextIdxW34 c.hm j1)
            have hx2_ne : c.x (nextIdxW34 c.hm j1) ≠ 0 := by have := c.hx_ge3 (nextIdxW34 c.hm j1); omega
            have hfac := congrArg (fun t => t.factorization 2) hs1
            rw [Nat.factorization_mul (by positivity) hx2_ne, Finsupp.add_apply,
              Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
              Nat.factorization_eq_zero_of_not_dvd (by omega : ¬(2 ∣ c.x (nextIdxW34 c.hm j1))),
              add_zero, two_adic_lte_three_pow_sub_one_w34 (c.a j1 + e j1) (by omega)] at hfac
            simp only [show (c.a j1 + e j1) % 2 = 1 by omega, ↓reduceIte] at hfac; exact hfac.symm
          have he_j2 : e (nextIdxW34 c.hm j1) = 0 := by
            have h3le := smooth_three_v3_le_d_w34 c j1 (by rw [hq j1, hDj1_1, mul_one]) (by omega)
            rw [← he_v3 (nextIdxW34 c.hm j1), hd_j1] at h3le; omega
          dsimp only [fL, fR]
          change 21 * c.d j + 12 * e j1 + (21 * c.d j1 + 12 * e (nextIdxW34 c.hm j1)) ≤
            12 * (c.a j + e j) + 12 * (c.a j1 + e j1)
          rw [hd2, he1_1, hd_j1, he_j2]; omega
        · have hn_eq1 : n = 1 := by omega
          have ha_eq1 : c.a j = 1 := by have := c.ha_pos j; omega
          have he_eq0 : e j = 0 := by omega
          have hxj : c.x j = 2 * D j - 1 := by
            have hv := hx_eq j; rw [ha_eq1, he_eq0] at hv; norm_num at hv; omega
          have hDj_mod3 : D j % 3 = 1 := by
            have hnd3 := circuit_three_not_dvd_x_w34 c j; have := hD_nd3 j; rw [hxj] at hnd3; omega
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
            have h3d : 3 ∣ 2 ^ s - 1 := by simpa using two_pow_sub_one_dvd_of_dvd_w34 (show 2 ∣ s by omega)
            exact hD_nd3 j (show D j = 2 ^ s - 1 by omega ▸ h3d)
          have hs11 : 11 ≤ s := by
            by_contra hlt11
            have hsc : s = 3 ∨ s = 5 ∨ s = 7 ∨ s = 9 := by omega
            rcases hsc with hs3' | hs5' | hs7' | hs9'
            · exact hkill_n2 j1 hDj1_1 (by omega)
            · exact hkill_n4 j1 hDj1_1 (by omega)
            · exact hkill_n6 j1 hDj1_1 (by omega)
            · exact hkill_n8 j1 hDj1_1 (by omega)
          have hnx_n : c.a j1 + e j1 = s - 1 := by omega
          have hd_j1 : c.d j1 = 2 + (s - 1).factorization 2 := by
            have hs1 := valley_q_step_w34 c j1
            rw [hq j1, hDj1_1, mul_one, ← pow_add, hnx_n] at hs1
            have hodd2 := c.hx_odd (nextIdxW34 c.hm j1)
            have hx2_ne : c.x (nextIdxW34 c.hm j1) ≠ 0 := by have := c.hx_ge3 (nextIdxW34 c.hm j1); omega
            have hfac := congrArg (fun t => t.factorization 2) hs1
            rw [Nat.factorization_mul (by positivity) hx2_ne, Finsupp.add_apply,
              Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
              Nat.factorization_eq_zero_of_not_dvd (by omega : ¬(2 ∣ c.x (nextIdxW34 c.hm j1))),
              add_zero, two_adic_lte_three_pow_sub_one_w34 (s - 1) (by omega)] at hfac
            simp only [show (s - 1) % 2 ≠ 1 by omega, ↓reduceIte] at hfac; exact hfac.symm
          have h3e2 : 3 * e (nextIdxW34 c.hm j1) ≤ c.d j1 := by
            rw [he_v3 (nextIdxW34 c.hm j1)]
            exact smooth_three_v3_le_d_w34 c j1 (by rw [hq j1, hDj1_1, mul_one]) (by omega)
          have hbound := pair_accounting_twelve_s_w34 hs11 hs_odd
          dsimp only [fL, fR]
          change 21 * c.d j + 12 * e j1 + (21 * c.d j1 + 12 * e (nextIdxW34 c.hm j1)) ≤
            12 * (c.a j + e j) + 12 * (c.a j1 + e j1)
          rw [hd_j1] at h3e2
          rw [hnx_n, ha_eq1, he_eq0, hd2, he1_1, hd_j1]; omega
  have hdisj_PQ : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro x hxP hxQ
    obtain ⟨j, hjP, rfl⟩ := Finset.mem_image.mp hxQ
    exact (Finset.mem_filter.mp hxP).2 (hP_step j hjP).1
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
    have hn_ne2 := hkill_n2 i hDi1
    have hn_ne4 := hkill_n4 i hDi1
    have hn_ne6 := hkill_n6 i hDi1
    have hn_ne8 := hkill_n8 i hDi1
    have hd_eq : c.d i = (3 ^ (c.a i + e i) - 1).factorization 2 := by
      have hs := valley_q_step_w34 c i
      rw [hq i, hDi1, mul_one, ← pow_add] at hs
      have hodd := c.hx_odd (nextIdxW34 c.hm i)
      have hx_ne : c.x (nextIdxW34 c.hm i) ≠ 0 := by have := c.hx_ge3 (nextIdxW34 c.hm i); omega
      have hfac := congrArg (fun t => t.factorization 2) hs
      rw [Nat.factorization_mul (by positivity) hx_ne, Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by omega : ¬(2 ∣ c.x (nextIdxW34 c.hm i))), add_zero] at hfac
      exact hfac.symm
    have h8d : 8 * c.d i ≤ 3 * (c.a i + e i) := by
      rw [hd_eq]
      exact eight_v2_le_three_n_w34 (by have := c.ha_pos i; omega) hn_ne1 hn_ne2 hn_ne4 hn_ne6 hn_ne8
    have h3e : 3 * e (nextIdxW34 c.hm i) ≤ c.d i := by
      rw [he_v3 (nextIdxW34 c.hm i)]
      exact smooth_three_v3_le_d_w34 c i (by rw [hq i, hDi1, mul_one]) (by have := c.ha_pos i; omega)
    dsimp only [fL, fR]; omega
  have hPQ_sum : ∑ i ∈ P ∪ Q, fL i ≤ ∑ i ∈ P ∪ Q, fR i := by
    rw [Finset.sum_union hdisj_PQ, Finset.sum_union hdisj_PQ,
      Finset.sum_image (fun x _ y _ hxy => (nextIdx_bijective_w34 c.hm).injective hxy),
      Finset.sum_image (fun x _ y _ hxy => (nextIdx_bijective_w34 c.hm).injective hxy),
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
  have hL_eval : ∑ i : Fin m, fL i = 21 * circuitSumDW34 c + 12 * (∑ i : Fin m, e i) := by
    dsimp only [fL]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hperm : ∑ i : Fin m, e (nextIdxW34 c.hm i) = ∑ i : Fin m, e i :=
      Fintype.sum_bijective (nextIdxW34 c.hm) (nextIdx_bijective_w34 c.hm) _ _ (fun _ => rfl)
    rw [hperm]; rfl
  have hR_eval : ∑ i : Fin m, fR i = 12 * circuitSumAW34 c + 12 * (∑ i : Fin m, e i) := by
    dsimp only [fR]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, mul_add]; rfl
  rw [hL_eval, hR_eval] at htot
  exact seven_B_le_four_K_contradiction_w34 c (by omega)

/-- **HEADLINE THEOREM 1 — COMPLETE `100%` ALL-`3`-COPRIME ODD-`D` BOUNDED-DROP `d_j ≤ 3`
VALLEY EXCLUSION (`[LQ2B]` + ALL-PRIME `p ≠ 7` VARYING-`D_j` & UNBOUNDED ALL-EXPONENTS
`D ≡ 1, 3 (mod 8)`, ZERO CENSUS!)**:
1. **Master All-Prime `p ≠ 7` (`p ≥ 5`) Zero-Mod-`8` Infinite Varying-`D_j` `d_j ≤ 3` Kill**:
   NO `m`-circuit with `∀ j, c.d j ≤ 3` can have every valley satisfy
   `c.x j + 1 = 2^{a_j} · 3^{e_j} · D_j` with `¬(2 ∣ D_j) ∧ ¬(3 ∣ D_j) ∧ (D_j = 1 ∨ p ∣ D_j)`!
2. **Complete `D ≡ 1, 3 (mod 8)` (`3 ∤ D`) UNBOUNDED ALL-EXPONENTS (`∀ f_j : ℕ`, EVEN & ODD!) `d_j ≤ 3` Kill**
   (covering ALL `7 ∣ D` composites like `35 = 5·7, 49 = 7^2, 91 = 7·13, 161 = 7·23, ...`!).
3. **Complete `100%` All-`3`-Coprime Odd-`D` (`∀ D` odd, `3 ∤ D`, all four mod-`8` classes!) `ε_j ≤ 1` `d_j ≤ 3` Kill** (`[LQ2B]`). -/
theorem universal_zero_census_all_three_coprime_odd_D_bounded_drop_three_exclusion :
    -- (1) Master All-Prime p ≠ 7 (p ≥ 5) Zero-Mod-8 Infinite Varying-D_j d_j ≤ 3 Kill
    (∀ {m : ℕ} (c : MCircuitW34 m) {p : ℕ}, p.Prime → 5 ≤ p → p ≠ 7 → (∀ j : Fin m, c.d j ≤ 3) →
      ¬(∀ j : Fin m, ∃ e D : ℕ, c.x j + 1 = 2 ^ (c.a j) * 3 ^ e * D ∧
        ¬(2 ∣ D) ∧ ¬(3 ∣ D) ∧ (D = 1 ∨ p ∣ D))) ∧
    -- (2) Complete D ≡ 1, 3 (mod 8) (3 ∤ D) ALL-EXPONENTS (∀ f : ℕ) d_j ≤ 3 Kill
    (∀ {m : ℕ} (c : MCircuitW34 m) {D : ℕ}, (D % 8 = 1 ∨ D % 8 = 3) → ¬(3 ∣ D) →
      (∀ j : Fin m, c.d j ≤ 3) →
      ¬(∀ j : Fin m, ∃ e f : ℕ, c.x j + 1 = 2 ^ (c.a j) * 3 ^ e * D ^ f)) ∧
    -- (3) Complete 100% All-3-Coprime Odd-D (ε_j ≤ 1) d_j ≤ 3 Kill ([LQ2B])
    (∀ {m : ℕ} (c : MCircuitW34 m) {D : ℕ}, D % 2 = 1 → ¬(3 ∣ D) →
      (∀ j : Fin m, c.d j ≤ 3) →
      ¬(∀ j : Fin m, ∃ e ε : ℕ, ε ≤ 1 ∧ c.x j + 1 = 2 ^ (c.a j) * 3 ^ e * D ^ ε)) := by
  have h1 : ∀ {m : ℕ} (c : MCircuitW34 m) {p : ℕ}, p.Prime → 5 ≤ p → p ≠ 7 → (∀ j : Fin m, c.d j ≤ 3) →
      ¬(∀ j : Fin m, ∃ e D : ℕ, c.x j + 1 = 2 ^ (c.a j) * 3 ^ e * D ∧
        ¬(2 ∣ D) ∧ ¬(3 ∣ D) ∧ (D = 1 ∨ p ∣ D)) := by
    intro m c p hp hp5 hp7 hd3 hall
    choose e D hx_eq h2nD h3nD hDp using hall
    have hp2 : ¬(2 ∣ p) := fun h => by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h; omega
    have hp3 : ¬(3 ∣ p) := fun h => by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h; omega
    exact general_g_drop_le_three_kill_w34 c hp5 hp2 hp3 hx_eq (fun j => by have := h2nD j; omega)
      h3nD hDp (fun j _ _ => ⟨hd3 j, hp7⟩)
  have h2 : ∀ {m : ℕ} (c : MCircuitW34 m) {D : ℕ}, (D % 8 = 1 ∨ D % 8 = 3) → ¬(3 ∣ D) →
      (∀ j : Fin m, c.d j ≤ 3) →
      ¬(∀ j : Fin m, ∃ e f : ℕ, c.x j + 1 = 2 ^ (c.a j) * 3 ^ e * D ^ f) := by
    intro m c D hD13 h3nD hd3 hall
    choose e f hx_eq using hall
    by_cases hD1 : D = 1
    · subst hD1
      exact h1 c (by norm_num : Nat.Prime 5) (by decide) (by decide) hd3
        (fun j => ⟨e j, 1, by simpa using hx_eq j, by decide, by decide, Or.inl rfl⟩)
    · have hD5 : 5 ≤ D := by omega
      have hDne7 : D ≠ 7 := by omega
      have hD2 : ¬(2 ∣ D) := by omega
      exact general_g_drop_le_three_kill_w34 c hD5 hD2 h3nD hx_eq
        (fun j => by
          have h2nd : ¬(2 ∣ D ^ (f j)) := fun h => hD2 (Nat.prime_two.dvd_of_dvd_pow h)
          omega)
        (fun j h3f => h3nD (Nat.prime_three.dvd_of_dvd_pow h3f))
        (fun j => by
          by_cases hf0 : f j = 0
          · left; rw [hf0, pow_zero]
          · right; exact dvd_pow_self D hf0)
        (fun j _ _ => ⟨hd3 j, hDne7⟩)
  have h3 : ∀ {m : ℕ} (c : MCircuitW34 m) {D : ℕ}, D % 2 = 1 → ¬(3 ∣ D) →
      (∀ j : Fin m, c.d j ≤ 3) →
      ¬(∀ j : Fin m, ∃ e ε : ℕ, ε ≤ 1 ∧ c.x j + 1 = 2 ^ (c.a j) * 3 ^ e * D ^ ε) := by
    intro m c D hDodd h3nD hd3 hall
    have hcases : (D % 8 = 1 ∨ D % 8 = 3) ∨ (D % 8 = 5 ∨ D % 8 = 7) := by omega
    rcases hcases with h13 | h57
    · exact h2 c h13 h3nD hd3 (fun j => by obtain ⟨e, ε, _, hx⟩ := hall j; exact ⟨e, ε, hx⟩)
    · choose e ε hε1 hx_eq using hall
      have hD5 : 5 ≤ D := by omega
      have hD2 : ¬(2 ∣ D) := by omega
      exact general_g_drop_le_three_kill_w34 c hD5 hD2 h3nD hx_eq
        (fun j => by
          have : ε j = 0 ∨ ε j = 1 := by have := hε1 j; omega
          rcases this with h0 | h1'
          · rw [h0, pow_zero]; rfl
          · rw [h1', pow_one]; exact hDodd)
        (fun j h3f => h3nD (Nat.prime_three.dvd_of_dvd_pow h3f))
        (fun j => by
          have : ε j = 0 ∨ ε j = 1 := by have := hε1 j; omega
          rcases this with h0 | h1'
          · left; rw [h0, pow_zero]
          · right; rw [h1', pow_one])
        (fun j hne h13' => by
          have : ε j = 0 ∨ ε j = 1 := by have := hε1 j; omega
          rcases this with h0 | h1'
          · rw [h0, pow_zero] at hne; exact absurd rfl hne
          · rw [h1', pow_one] at h13'; omega)
  exact ⟨h1, h2, h3⟩

-- ============================================================================
-- §3. HEADLINE THEOREM 2 — UNIVERSAL VALLEY-DIVISIBILITY ORDER LOCK
--     (`p ∣ x_j ∧ p ∣ x_{j+1} ↔ ord_p(3·2^{-1}) ∣ a_j`, ZERO SMOOTHNESS!) &
--     COMPLETE ZERO-BAKER ALL-PRIME-POWER `x_j = p^{k_j}` EXCLUSION!
-- ============================================================================

private lemma factorization_add_eq_min_of_ne_w34 {p a b : ℕ} (hp : p.Prime)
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
    have hge : k ≤ (x + y).factorization p :=
      (Nat.Prime.pow_dvd_iff_le_factorization hp (by omega)).mp (dvd_add hpk_x hpk_y)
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

/-- Zero-subtraction pure-`ℕ` geometric quotient satisfying
`(p + 1) * oddPowQuotW34 p k = p ^ (2 * k + 1) + 1` and `oddPowQuotW34 p k % 2 = 1` for odd `p`. -/
private def oddPowQuotW34 (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => p ^ (2 * k + 1) * (p - 1) + oddPowQuotW34 p k

private lemma oddPowQuot_spec_w34 {p : ℕ} (hp_ge3 : 3 ≤ p) (hp_odd : p % 2 = 1) (k : ℕ) :
    (p + 1) * oddPowQuotW34 p k = p ^ (2 * k + 1) + 1 ∧ oddPowQuotW34 p k % 2 = 1 := by
  induction k with
  | zero => exact ⟨by simp [oddPowQuotW34], by simp [oddPowQuotW34]⟩
  | succ k' ih =>
    obtain ⟨hmul, hodd⟩ := ih
    have hmul' : (p + 1) * oddPowQuotW34 p (k' + 1) = p ^ (2 * (k' + 1) + 1) + 1 := by
      dsimp only [oddPowQuotW34]
      rw [mul_add, hmul]
      have hsq : (p + 1) * (p - 1) = p ^ 2 - 1 := by
        have h1 : 1 ≤ p * p := by nlinarith
        have hz : (((p + 1) * (p - 1) + 1 : ℕ) : ℤ) = ((p * p : ℕ) : ℤ) := by
          push_cast; rw [Nat.cast_sub (by omega)]; push_cast; ring
        have hn : (p + 1) * (p - 1) + 1 = p * p := Int.ofNat.inj hz
        rw [sq]; omega
      have h1 : (p + 1) * (p ^ (2 * k' + 1) * (p - 1)) = p ^ (2 * k' + 1) * (p ^ 2 - 1) := by
        calc (p + 1) * (p ^ (2 * k' + 1) * (p - 1))
            = p ^ (2 * k' + 1) * ((p + 1) * (p - 1)) := by ring
          _ = p ^ (2 * k' + 1) * (p ^ 2 - 1) := by rw [hsq]
      rw [h1, Nat.mul_sub_left_distrib, mul_one]
      have hpow : p ^ (2 * k' + 1) * p ^ 2 = p ^ (2 * (k' + 1) + 1) := by
        rw [← pow_add]; congr 1
      have hle : p ^ (2 * k' + 1) ≤ p ^ (2 * (k' + 1) + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      rw [hpow]; omega
    have hodd' : oddPowQuotW34 p (k' + 1) % 2 = 1 := by
      dsimp only [oddPowQuotW34]
      have hpe : (p - 1) % 2 = 0 := by omega
      have hmul_ev : (p ^ (2 * k' + 1) * (p - 1)) % 2 = 0 := by
        rw [Nat.mul_mod, hpe, mul_zero, Nat.zero_mod]
      omega
    exact ⟨hmul', hodd'⟩

/-- Pure-`ℕ` `2`-adic LTE for odd powers of odd `p ≥ 3`:
`v_2(p^{2k+1} + 1) = v_2(p + 1)`! -/
private lemma two_adic_odd_pow_add_one_w34 {p f : ℕ} (hp3 : 3 ≤ p) (hp_odd : p % 2 = 1)
    (hf_odd : f % 2 = 1) : (p ^ f + 1).factorization 2 = (p + 1).factorization 2 := by
  obtain ⟨k, hk⟩ : ∃ k, f = 2 * k + 1 := ⟨f / 2, by omega⟩
  rw [hk]
  obtain ⟨hmul, hq_odd⟩ := oddPowQuot_spec_w34 hp3 hp_odd k
  have hq_ne : oddPowQuotW34 p k ≠ 0 := by omega
  rw [← hmul, Nat.factorization_mul (by omega) hq_ne, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by omega : ¬(2 ∣ oddPowQuotW34 p k)), add_zero]

/-- Pure-`ℕ` size bounds for `r ≥ 2`: `(2^r - 1)^2 > 3^r - 2^r` and `2^{r+1} (2^r - 1)^2 > 2 · 3^r`! -/
private lemma two_pow_sub_one_sq_gt_three_pow_w34 : ∀ r : ℕ, 2 ≤ r →
    3 ^ r - 2 ^ r < (2 ^ r - 1) ^ 2 ∧ 2 * 3 ^ r < 2 ^ (r + 1) * (2 ^ r - 1) ^ 2 := by
  intro r hr
  have h1 : 3 ^ r ≤ (2 ^ r - 1) ^ 2 := by
    induction r with
    | zero => omega
    | succ k ih =>
      by_cases hk2 : k < 2
      · have : k = 1 := by omega
        subst this; decide
      · have hih := ih (by omega)
        have h2k : 4 ≤ 2 ^ k := calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
        have h2kp1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
        have hsq : 3 * (2 ^ k - 1) ^ 2 < (2 ^ (k + 1) - 1) ^ 2 := by
          have hz : ((3 * (2 ^ k - 1) ^ 2 : ℕ) : ℤ) < (((2 ^ (k + 1) - 1) ^ 2 : ℕ) : ℤ) := by
            push_cast
            rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ k), Nat.cast_sub h2kp1]
            push_cast
            have hpow : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by rw [pow_succ]; ring
            have h4z : (4 : ℤ) ≤ (2 : ℤ) ^ k := by exact_mod_cast h2k
            rw [hpow]; nlinarith
          exact Int.ofNat_lt.mp hz
        rw [pow_succ, mul_comm (3 ^ k) 3]
        exact le_of_lt (lt_of_le_of_lt (Nat.mul_le_mul_left 3 hih) hsq)
  have h2r : 4 ≤ 2 ^ r := calc 4 = 2 ^ 2 := by decide
    _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
  have h3r_gt : 2 ^ r < 3 ^ r := two_pow_lt_three_pow_w34 (by omega)
  have h2rp1 : 8 ≤ 2 ^ (r + 1) := by rw [pow_succ]; omega
  constructor
  · omega
  · nlinarith

/-- **HEADLINE THEOREM 2 — UNIVERSAL VALLEY-DIVISIBILITY ORDER LOCK (`∀ p ≥ 5` PRIME,
ZERO SMOOTHNESS!) & COMPLETE ZERO-BAKER ALL-PRIME-POWER `x_j = p^{k_j}` EXCLUSION**:
1. **Exact Valley-Divisibility Persistence `IFF`** (`∀ p ≥ 5` prime, ZERO smoothness!):
   `p ∣ c.x j → (p ∣ c.x (next j) ↔ p ∣ (3^{a_j} - 2^{a_j})) ∧ (p ∣ c.x (next j) ↔ ord_p(3·2^{-1}) ∣ a_j)`.
2. **Exact `p`-Adic Non-Resonance Valuation Persistence**:
   If `p ∣ c.x j`, `p ∣ 3^{a_j} - 2^{a_j}`, and `(c.x j).factorization p ≠ (3^{a_j} - 2^{a_j}).factorization p`,
   then `(c.x (next j)).factorization p = min ((c.x j).factorization p) ((3^{a_j} - 2^{a_j}).factorization p)`.
3. **Universal All-Valley Divisibility Lock (`∀ j, p ∣ c.x j`, ZERO smoothness!)**:
   Forces `∀ j, ord_p(3·2^{-1}) ∣ c.a j`, `ord_p(3·2^{-1}) ∣ circuitGaW34 c`,
   `ord_p(3·2^{-1}) ∣ circuitSumAW34 c`, `2 ≤ ord_p(3·2^{-1})`, and
   `4 * ord_p(3·2^{-1}) * m < 7 * circuitSumDW34 c`!
4. **Complete Zero-Baker All-Prime-Power `x_j = p^{k_j}` Exclusion**:
   - **`p % 4 = 1` (HALF of all odd primes!)**: `¬(∀ j, ∃ k, c.x j = p ^ k)` unconditionally (`∀ m ≥ 1`)!
   - **ALL primes `p` (100% of ALL primes!)**: `(∀ j, ∃ k, c.x j = p ^ k)` forces
     `∀ j, c.x j = p` (hence `¬(∃ i j, c.x i ≠ c.x j)` — killing ALL distinct-valley `m ≥ 2` circuits!),
     `∀ j, c.a j = (p + 1).factorization 2`, AND `p ∣ (3 ^ ((p + 1).factorization 2) - 2 ^ ((p + 1).factorization 2))`!
   - **`98.4375%` of ALL primes killed unconditionally EVEN for `m = 1`**:
     `(p % 4 = 1 ∨ p % 8 = 3 ∨ p % 16 = 7 ∨ p % 32 = 15 ∨ p % 64 = 31 ∨ p % 128 = 63) → ¬(∀ j, ∃ k, c.x j = p ^ k)`! -/
theorem universal_zero_census_valley_divisibility_order_lock_and_all_prime_power_exclusion
    {m : ℕ} (c : MCircuitW34 m) :
    -- (1) Exact Valley-Divisibility Persistence IFF (∀ p ≥ 5 prime, ZERO smoothness!)
    (∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ j : Fin m, p ∣ c.x j →
      (p ∣ c.x (nextIdxW34 c.hm j) ↔ p ∣ (3 ^ (c.a j) - 2 ^ (c.a j))) ∧
      (p ∣ c.x (nextIdxW34 c.hm j) ↔ orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹) ∣ c.a j)) ∧
    -- (2) Exact p-Adic Non-Resonance Valuation Persistence
    (∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ j : Fin m, p ∣ c.x j → p ∣ (3 ^ (c.a j) - 2 ^ (c.a j)) →
      (c.x j).factorization p ≠ (3 ^ (c.a j) - 2 ^ (c.a j)).factorization p →
      (c.x (nextIdxW34 c.hm j)).factorization p =
        min ((c.x j).factorization p) ((3 ^ (c.a j) - 2 ^ (c.a j)).factorization p)) ∧
    -- (3) Universal All-Valley Divisibility Lock (∀ j, p ∣ c.x j)
    (∀ {p : ℕ}, p.Prime → 5 ≤ p → (∀ j : Fin m, p ∣ c.x j) →
      (∀ j : Fin m, orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹) ∣ c.a j) ∧
      orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹) ∣ circuitGaW34 c ∧
      orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹) ∣ circuitSumAW34 c ∧
      2 ≤ orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹) ∧
      4 * orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹) * m < 7 * circuitSumDW34 c) ∧
    -- (4a) Complete Prime-Power Exclusion for ALL p ≡ 1 (mod 4)
    (∀ {p : ℕ}, p.Prime → p % 4 = 1 → ¬(∀ j : Fin m, ∃ k : ℕ, c.x j = p ^ k)) ∧
    -- (4b) Complete Constant-Prime Collapse & Distinct-Valley Kill for ALL Primes p
    (∀ {p : ℕ}, p.Prime → (∀ j : Fin m, ∃ k : ℕ, c.x j = p ^ k) →
      5 ≤ p ∧ p % 4 = 3 ∧ (∀ j : Fin m, c.x j = p) ∧
      (∀ j : Fin m, c.a j = (p + 1).factorization 2) ∧
      p ∣ (3 ^ ((p + 1).factorization 2) - 2 ^ ((p + 1).factorization 2))) ∧
    -- (4c) Unconditional All-m Prime-Power Exclusion on 98.4375% of ALL Primes!
    (∀ {p : ℕ}, p.Prime →
      (p % 4 = 1 ∨ p % 8 = 3 ∨ p % 16 = 7 ∨ p % 32 = 15 ∨ p % 64 = 31 ∨ p % 128 = 63) →
      ¬(∀ j : Fin m, ∃ k : ℕ, c.x j = p ^ k)) := by
  -- Helper: p ∣ (3^a - 2^a) ↔ orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹) ∣ a (for prime p ≥ 5, a ≥ 1)!
  have hord_32_iff : ∀ {p a : ℕ}, p.Prime → 5 ≤ p → 1 ≤ a →
      (p ∣ (3 ^ a - 2 ^ a) ↔ orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹) ∣ a) := by
    intro p a hp hp5 ha
    have : NeZero p := ⟨by omega⟩
    have h2_val : (2 : ZMod p).val = 2 := by
      simpa using ZMod.val_natCast_of_lt (a := 2) (n := p) (by omega)
    have hp_odd : p % 2 = 1 := by
      have := hp.eq_two_or_odd; omega
    have hgcd2 : Nat.gcd 2 p = 1 :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
    have h2inv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := by
      rw [ZMod.mul_inv_eq_gcd, h2_val, hgcd2]; simp
    have hinv2 : (2 : ZMod p)⁻¹ * (2 : ZMod p) = 1 := by rw [mul_comm]; exact h2inv
    rw [orderOf_dvd_iff_pow_eq_one]
    have hcast : ((3 ^ a - 2 ^ a : ℕ) : ZMod p) = (3 : ZMod p) ^ a - (2 : ZMod p) ^ a := by
      rw [Nat.cast_sub (le_of_lt (two_pow_lt_three_pow_w34 ha))]; push_cast; rfl
    constructor
    · intro hdiv
      have hz : ((3 ^ a - 2 ^ a : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdiv
      rw [hcast] at hz
      have h32 : (3 : ZMod p) ^ a = (2 : ZMod p) ^ a := sub_eq_zero.mp hz
      rw [mul_pow, h32, ← mul_pow, h2inv, one_pow]
    · intro hpow
      apply (ZMod.natCast_eq_zero_iff _ p).mp
      rw [hcast]
      apply sub_eq_zero.mpr
      calc (3 : ZMod p) ^ a = (3 : ZMod p) ^ a * 1 := (mul_one _).symm
        _ = (3 : ZMod p) ^ a * ((2 : ZMod p)⁻¹ * (2 : ZMod p)) ^ a := by rw [hinv2, one_pow]
        _ = ((3 : ZMod p) * (2 : ZMod p)⁻¹) ^ a * (2 : ZMod p) ^ a := by rw [mul_pow, mul_pow, mul_assoc]
        _ = 1 * (2 : ZMod p) ^ a := by rw [hpow]
        _ = (2 : ZMod p) ^ a := one_mul _
  -- (1) Exact Valley-Divisibility Persistence IFF
  have h1 : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ j : Fin m, p ∣ c.x j →
      (p ∣ c.x (nextIdxW34 c.hm j) ↔ p ∣ (3 ^ (c.a j) - 2 ^ (c.a j))) ∧
      (p ∣ c.x (nextIdxW34 c.hm j) ↔ orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹) ∣ c.a j) := by
    intro p hp hp5 j hpj
    have hp_cop2 : Nat.Coprime p 2 :=
      (Nat.Prime.coprime_iff_not_dvd hp).mpr (fun h => by have := Nat.le_of_dvd (by decide) h; omega)
    have hiff_sub : p ∣ c.x (nextIdxW34 c.hm j) ↔ p ∣ (3 ^ (c.a j) - 2 ^ (c.a j)) := by
      have hs := c.hstep j
      have hp_3x : p ∣ 3 ^ (c.a j) * c.x j := dvd_mul_of_dvd_right hpj _
      constructor
      · intro hpnx
        have hpL : p ∣ c.x (nextIdxW34 c.hm j) * 2 ^ (c.a j + c.d j) := dvd_mul_of_dvd_left hpnx _
        rw [hs] at hpL
        exact (Nat.dvd_add_right hp_3x).mp hpL
      · intro hp_sub
        have hpR : p ∣ c.x (nextIdxW34 c.hm j) * 2 ^ (c.a j + c.d j) := by
          rw [hs]; exact dvd_add hp_3x hp_sub
        exact (hp_cop2.pow_right (c.a j + c.d j)).dvd_of_dvd_mul_right hpR
    exact ⟨hiff_sub, hiff_sub.trans (hord_32_iff hp hp5 (c.ha_pos j))⟩
  -- (2) Exact p-Adic Non-Resonance Valuation Persistence
  have h2 : ∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ j : Fin m, p ∣ c.x j → p ∣ (3 ^ (c.a j) - 2 ^ (c.a j)) →
      (c.x j).factorization p ≠ (3 ^ (c.a j) - 2 ^ (c.a j)).factorization p →
      (c.x (nextIdxW34 c.hm j)).factorization p =
        min ((c.x j).factorization p) ((3 ^ (c.a j) - 2 ^ (c.a j)).factorization p) := by
    intro p hp hp5 j _ _ hne
    have hs := c.hstep j
    have hp_nd2 : ¬(p ∣ 2) := fun h => by have := Nat.le_of_dvd (by decide) h; omega
    have hp_nd3 : ¬(p ∣ 3) := fun h => by have := Nat.le_of_dvd (by decide) h; omega
    have h2vp : ∀ t : ℕ, (2 ^ t).factorization p = 0 := fun t => by
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        Nat.factorization_eq_zero_of_not_dvd hp_nd2, mul_zero]
    have h3vp : ∀ t : ℕ, (3 ^ t).factorization p = 0 := fun t => by
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        Nat.factorization_eq_zero_of_not_dvd hp_nd3, mul_zero]
    have hlt := two_pow_lt_three_pow_w34 (c.ha_pos j)
    have hfac := congrArg (fun t => t.factorization p) hs
    have hx_ne : c.x j ≠ 0 := by have := c.hx_ge3 j; omega
    have hxnx_ne : c.x (nextIdxW34 c.hm j) ≠ 0 := by have := c.hx_ge3 (nextIdxW34 c.hm j); omega
    rw [Nat.factorization_mul hxnx_ne (by positivity), Finsupp.add_apply, h2vp, add_zero] at hfac
    have h3x_vp : (3 ^ (c.a j) * c.x j).factorization p = (c.x j).factorization p := by
      rw [Nat.factorization_mul (by positivity) hx_ne, Finsupp.add_apply, h3vp, zero_add]
    rw [factorization_add_eq_min_of_ne_w34 hp (ne_of_gt (Nat.mul_pos (by positivity) (by omega)))
      (by omega) (by rw [h3x_vp]; exact hne), h3x_vp] at hfac
    exact hfac
  -- (3) Universal All-Valley Divisibility Lock
  have h3 : ∀ {p : ℕ}, p.Prime → 5 ≤ p → (∀ j : Fin m, p ∣ c.x j) →
      (∀ j : Fin m, orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹) ∣ c.a j) ∧
      orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹) ∣ circuitGaW34 c ∧
      orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹) ∣ circuitSumAW34 c ∧
      2 ≤ orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹) ∧
      4 * orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹) * m < 7 * circuitSumDW34 c := by
    intro p hp hp5 hall
    have hord_a : ∀ j : Fin m, orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹) ∣ c.a j := fun j =>
      (h1 hp hp5 j (hall j)).2.mp (hall (nextIdxW34 c.hm j))
    have hord_ga : orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹) ∣ circuitGaW34 c :=
      Finset.dvd_gcd (fun j _ => hord_a j)
    have hord_K : orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹) ∣ circuitSumAW34 c :=
      Finset.dvd_sum (fun j _ => hord_a j)
    have hord_pos : 1 ≤ orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹) := by
      have h0 := hord_a ⟨0, by have := c.hm; omega⟩
      by_contra h0'; have hz : orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹) = 0 := by omega
      rw [hz, zero_dvd_iff] at h0
      have := c.ha_pos ⟨0, by have := c.hm; omega⟩; omega
    have hord_ge2 : 2 ≤ orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹) := by
      by_contra hlt2
      have h1' : orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹) = 1 := by omega
      have hp1 : p ∣ 3 ^ 1 - 2 ^ 1 := (hord_32_iff hp hp5 (by decide)).mpr (by rw [h1'])
      have := Nat.le_of_dvd (by decide) hp1; omega
    have hK_ge : orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹) * m ≤ circuitSumAW34 c := by
      have hpt : ∀ j : Fin m, orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹) ≤ c.a j := fun j =>
        Nat.le_of_dvd (by have := c.ha_pos j; omega) (hord_a j)
      have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hpt j)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm] at hsum
      exact hsum
    have h4K_lt_7B : 4 * circuitSumAW34 c < 7 * circuitSumDW34 c := by
      by_contra hge; exact seven_B_le_four_K_contradiction_w34 c (by omega)
    exact ⟨hord_a, hord_ga, hord_K, hord_ge2, by nlinarith⟩
  -- (4b) Complete Constant-Prime Collapse for ALL Primes p!
  have h4b : ∀ {p : ℕ}, p.Prime → (∀ j : Fin m, ∃ k : ℕ, c.x j = p ^ k) →
      5 ≤ p ∧ p % 4 = 3 ∧ (∀ j : Fin m, c.x j = p) ∧
      (∀ j : Fin m, c.a j = (p + 1).factorization 2) ∧
      p ∣ (3 ^ ((p + 1).factorization 2) - 2 ^ ((p + 1).factorization 2)) := by
    intro p hp hall
    choose k hx_eq using hall
    have hk_pos : ∀ j : Fin m, 1 ≤ k j := by
      intro j; by_contra h0; have : k j = 0 := by omega
      have hx := hx_eq j; rw [this, pow_zero] at hx; have := c.hx_ge3 j; omega
    have hp_dvd : ∀ j : Fin m, p ∣ c.x j := fun j => by
      rw [hx_eq j]; exact dvd_pow_self p (by have := hk_pos j; omega)
    have hp5 : 5 ≤ p := by
      have h0 : Fin m := ⟨0, by have := c.hm; omega⟩
      have hne2 : p ≠ 2 := fun h => by
        have h2d := h ▸ hp_dvd h0; have := c.hx_odd h0; omega
      have hne3 : p ≠ 3 := fun h => circuit_three_not_dvd_x_w34 c h0 (h ▸ hp_dvd h0)
      have hne4 : p ≠ 4 := fun h => by subst h; exact absurd hp (by decide)
      have := hp.two_le; omega
    have hp_odd : p % 2 = 1 := by have := hp.eq_two_or_odd; omega
    -- Every valley has 2 ≤ c.a j (because a_j = 1 ⇒ p ∣ 3^1 - 2^1 = 1, impossible!)
    have ha_ge2 : ∀ j : Fin m, 2 ≤ c.a j := by
      intro j
      have hp_sub : p ∣ 3 ^ (c.a j) - 2 ^ (c.a j) :=
        (h1 hp hp5 j (hp_dvd j)).1.mp (hp_dvd (nextIdxW34 c.hm j))
      by_contra hlt2
      have ha1 : c.a j = 1 := by have := c.ha_pos j; omega
      rw [ha1] at hp_sub; have := Nat.le_of_dvd (by decide) hp_sub; omega
    -- Hence 4 ∣ p^{k j} + 1 for every j ⇒ p % 4 = 3 AND every k j is ODD!
    have hp_mod4 : p % 4 = 3 := by
      have h0 : Fin m := ⟨0, by have := c.hm; omega⟩
      have h4d : 4 ∣ p ^ (k h0) + 1 := by
        rw [← hx_eq h0]; exact dvd_trans (Nat.pow_dvd_pow 2 (ha_ge2 h0)) (c.hx_dvd h0)
      by_contra hne3
      have hp1 : p % 4 = 1 := by omega
      have hpow1 : ∀ t : ℕ, p ^ t % 4 = 1 := fun t => by
        induction t with
        | zero => simp
        | succ s ih => rw [pow_succ, Nat.mul_mod, ih, hp1]
      have := hpow1 (k h0); omega
    have hk_odd : ∀ j : Fin m, k j % 2 = 1 := by
      intro j
      have h4d : 4 ∣ p ^ (k j) + 1 := by
        rw [← hx_eq j]; exact dvd_trans (Nat.pow_dvd_pow 2 (ha_ge2 j)) (c.hx_dvd j)
      by_contra hne1
      obtain ⟨t, ht⟩ : ∃ t, k j = 2 * t := ⟨k j / 2, by omega⟩
      have hsq : p ^ 2 % 4 = 1 := by rw [sq, Nat.mul_mod, hp_mod4]
      have hpow1 : ∀ s : ℕ, (p ^ 2) ^ s % 4 = 1 := fun s => by
        induction s with
        | zero => simp
        | succ u ih => rw [pow_succ, Nat.mul_mod, ih, hsq]
      rw [ht, pow_mul] at h4d; have := hpow1 t; omega
    -- Constant a_j = r := (p + 1).factorization 2!
    set r := (p + 1).factorization 2
    have ha_eq_r : ∀ j : Fin m, c.a j = r := by
      intro j
      have hv := valley_eq_w34 c j
      have hq_odd : valleyQuotW34 c j % 2 = 1 := c.hx_quot_odd j
      have hq_ne : valleyQuotW34 c j ≠ 0 := ne_of_gt (valleyQuot_pos_w34 c j)
      have hfac := congrArg (fun t => t.factorization 2) hv
      rw [Nat.factorization_mul (by positivity) hq_ne, Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by omega : ¬(2 ∣ valleyQuotW34 c j)),
        add_zero, hx_eq j, two_adic_odd_pow_add_one_w34 (by omega) hp_odd (hk_odd j)] at hfac
      exact hfac
    have h0 : Fin m := ⟨0, by have := c.hm; omega⟩
    have hr_ge2 : 2 ≤ r := by rw [← ha_eq_r h0]; exact ha_ge2 h0
    have hp_div_sub : p ∣ 3 ^ r - 2 ^ r := by
      rw [← ha_eq_r h0]; exact (h1 hp hp5 h0 (hp_dvd h0)).1.mp (hp_dvd (nextIdxW34 c.hm h0))
    -- 2^r ∣ p + 1 ⇒ p ≥ 2^r - 1 ⇒ p^2 > 3^r - 2^r ⇒ v_p(3^r - 2^r) = 1!
    have h2r_le : 2 ^ r ≤ p + 1 := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd (p + 1) 2)
    obtain ⟨hsq_gt, hcube_gt⟩ := two_pow_sub_one_sq_gt_three_pow_w34 r hr_ge2
    have hp_sq_gt : 3 ^ r - 2 ^ r < p ^ 2 := by
      have : (2 ^ r - 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hv_sub_eq1 : (3 ^ r - 2 ^ r).factorization p = 1 := by
      have hlt := two_pow_lt_three_pow_w34 (by omega : 1 ≤ r)
      have hge1 : 1 ≤ (3 ^ r - 2 ^ r).factorization p :=
        Nat.Prime.factorization_pos_of_dvd hp (by omega) hp_div_sub
      have hle1 : (3 ^ r - 2 ^ r).factorization p ≤ 1 := by
        by_contra hgt
        have hp2 : p ^ 2 ∣ 3 ^ r - 2 ^ r :=
          (Nat.Prime.pow_dvd_iff_le_factorization hp (by omega)).mpr (by omega)
        have := Nat.le_of_dvd (by omega) hp2; omega
      omega
    -- Every valley with k j ≥ 2 forces k (next j) = 1 (via v_p non-resonance);
    -- Every valley with k j = 1 forces k (next j) = 1 (via size bound 2^{r+1} p^3 > 3^r p + 3^r - 2^r)!
    have hnx_k1 : ∀ j : Fin m, k (nextIdxW34 c.hm j) = 1 := by
      intro j
      by_cases hkj1 : k j = 1
      · -- k j = 1 ⇒ c.x j = p ⇒ 2^{r+1} * p^{k(next j)} ≤ 3^r * p + (3^r - 2^r) < 2^{r+1} * p^3 ⇒ k(next j) < 3!
        by_contra hne1
        have hk3 : 3 ≤ k (nextIdxW34 c.hm j) := by have := hk_odd (nextIdxW34 c.hm j); omega
        have hs := c.hstep j
        rw [ha_eq_r j, hx_eq j, hkj1, pow_one, hx_eq (nextIdxW34 c.hm j)] at hs
        have hLHS_ge : 2 ^ (r + 1) * p ^ 3 ≤ p ^ (k (nextIdxW34 c.hm j)) * 2 ^ (r + c.d j) := by
          have hp3 : p ^ 3 ≤ p ^ (k (nextIdxW34 c.hm j)) := Nat.pow_le_pow_right (by omega) hk3
          have h2d : 2 ^ (r + 1) ≤ 2 ^ (r + c.d j) := Nat.pow_le_pow_right (by decide) (by have := c.hd_pos j; omega)
          rw [mul_comm (2 ^ (r + 1))]
          exact Nat.mul_le_mul hp3 h2d
        have hbig : 3 ^ r * p + (3 ^ r - 2 ^ r) < 2 ^ (r + 1) * p ^ 3 := by
          have hp_sq_ge : (2 ^ r - 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left (by omega) 2
          have h2_3r : 2 * 3 ^ r < 2 ^ (r + 1) * p ^ 2 := by
            have := Nat.mul_le_mul_left (2 ^ (r + 1)) hp_sq_ge; omega
          have hmul_p : 2 * (3 ^ r * p) < 2 ^ (r + 1) * p ^ 3 := by
            calc 2 * (3 ^ r * p) = (2 * 3 ^ r) * p := by ring
              _ < (2 ^ (r + 1) * p ^ 2) * p := Nat.mul_lt_mul_of_pos_right h2_3r (by omega)
              _ = 2 ^ (r + 1) * p ^ 3 := by ring
          have hsub_le : 3 ^ r - 2 ^ r ≤ 3 ^ r * p :=
            le_trans (Nat.sub_le _ _) (Nat.le_mul_of_pos_right _ (by omega))
          omega
        omega
      · -- k j ≥ 2 ⇒ v_p(c.x j) = k j ≠ 1 = v_p(3^r - 2^r) ⇒ k (next j) = min (k j) 1 = 1!
        have hvj : (c.x j).factorization p = k j := by
          rw [hx_eq j, Nat.Prime.factorization_pow hp, Finsupp.single_eq_same]
        have hvnx : (c.x (nextIdxW34 c.hm j)).factorization p = k (nextIdxW34 c.hm j) := by
          rw [hx_eq (nextIdxW34 c.hm j), Nat.Prime.factorization_pow hp, Finsupp.single_eq_same]
        have hpers := h2 hp hp5 j (hp_dvd j) (by rw [ha_eq_r j]; exact hp_div_sub)
          (by rw [hvj, ha_eq_r j, hv_sub_eq1]; omega)
        rw [hvnx, hvj, ha_eq_r j, hv_sub_eq1] at hpers
        have := hk_pos j; omega
    have hall_x_p : ∀ j : Fin m, c.x j = p := by
      intro j
      obtain ⟨i, rfl⟩ := (nextIdx_bijective_w34 c.hm).surjective j
      rw [hx_eq (nextIdxW34 c.hm i), hnx_k1 i, pow_one]
    exact ⟨hp5, hp_mod4, hall_x_p, ha_eq_r, hp_div_sub⟩
  -- (4a) p % 4 = 1 kill
  have h4a : ∀ {p : ℕ}, p.Prime → p % 4 = 1 → ¬(∀ j : Fin m, ∃ k : ℕ, c.x j = p ^ k) := by
    intro p hp hp1 hall
    have := (h4b hp hall).2.1; omega
  -- (4c) Unconditional All-m Prime-Power Exclusion on 98.4375% of ALL Primes!
  have h4c : ∀ {p : ℕ}, p.Prime →
      (p % 4 = 1 ∨ p % 8 = 3 ∨ p % 16 = 7 ∨ p % 32 = 15 ∨ p % 64 = 31 ∨ p % 128 = 63) →
      ¬(∀ j : Fin m, ∃ k : ℕ, c.x j = p ^ k) := by
    intro p hp hmod hall
    obtain ⟨hp5, hp3, _, _, hp_div⟩ := h4b hp hall
    have hv2_exact : ∀ t : ℕ, 1 ≤ t → p % 2 ^ (t + 1) = 2 ^ t - 1 → (p + 1).factorization 2 = t := by
      intro t ht hmt
      have h2t : 2 ^ t ∣ p + 1 := by
        have h1 : 1 ≤ 2 ^ t := Nat.one_le_pow _ _ (by decide)
        have h2 : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ]; ring
        have hdiv := Nat.div_add_mod p (2 ^ (t + 1))
        rw [hmt] at hdiv
        refine ⟨2 * (p / 2 ^ (t + 1)) + 1, ?_⟩
        have hp1 : p + 1 = 2 ^ (t + 1) * (p / 2 ^ (t + 1)) + 2 ^ t := by omega
        rw [hp1, h2]; ring
      have h2tp1 : ¬(2 ^ (t + 1) ∣ p + 1) := by
        intro hdvd
        have h1 : 1 ≤ 2 ^ t := Nat.one_le_pow _ _ (by decide)
        have h2 : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ]; ring
        have hdiv := Nat.div_add_mod p (2 ^ (t + 1))
        rw [hmt] at hdiv
        have hmod0 : (p + 1) % 2 ^ (t + 1) = 0 := Nat.mod_eq_zero_of_dvd hdvd
        have hmod1 : (p + 1) % 2 ^ (t + 1) = 2 ^ t := by
          rw [show p + 1 = 2 ^ (t + 1) * (p / 2 ^ (t + 1)) + 2 ^ t by omega,
            Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        omega
      have hge : t ≤ (p + 1).factorization 2 :=
        (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp h2t
      have hlt : ¬(t + 1 ≤ (p + 1).factorization 2) := fun h =>
        h2tp1 ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mpr h)
      omega
    rcases hmod with hm4 | hm8 | hm16 | hm32 | hm64 | hm128
    · omega
    · have hr : (p + 1).factorization 2 = 2 := hv2_exact 2 (by decide) (by simpa using hm8)
      rw [hr] at hp_div
      rcases (by norm_num : Nat.Prime 5).eq_one_or_self_of_dvd p (by simpa using hp_div) with h1' | h5' <;> omega
    · have hr : (p + 1).factorization 2 = 3 := hv2_exact 3 (by decide) (by simpa using hm16)
      rw [hr] at hp_div
      rcases (by norm_num : Nat.Prime 19).eq_one_or_self_of_dvd p (by simpa using hp_div) with h1' | h19' <;> omega
    · have hr : (p + 1).factorization 2 = 4 := hv2_exact 4 (by decide) (by simpa using hm32)
      rw [hr] at hp_div
      have h65 : p ∣ 5 * 13 := by simpa using hp_div
      rcases hp.dvd_mul.mp h65 with h5 | h13
      · rcases (by norm_num : Nat.Prime 5).eq_one_or_self_of_dvd p h5 with h1' | h5' <;> omega
      · rcases (by norm_num : Nat.Prime 13).eq_one_or_self_of_dvd p h13 with h1' | h13' <;> omega
    · have hr : (p + 1).factorization 2 = 5 := hv2_exact 5 (by decide) (by simpa using hm64)
      rw [hr] at hp_div
      rcases (by norm_num : Nat.Prime 211).eq_one_or_self_of_dvd p (by simpa using hp_div) with h1' | h211' <;> omega
    · have hr : (p + 1).factorization 2 = 6 := hv2_exact 6 (by decide) (by simpa using hm128)
      rw [hr] at hp_div
      have h665 : p ∣ 5 * (7 * 19) := by simpa using hp_div
      rcases hp.dvd_mul.mp h665 with h5 | h719
      · rcases (by norm_num : Nat.Prime 5).eq_one_or_self_of_dvd p h5 with h1' | h5' <;> omega
      · rcases hp.dvd_mul.mp h719 with h7 | h19
        · rcases (by norm_num : Nat.Prime 7).eq_one_or_self_of_dvd p h7 with h1' | h7' <;> omega
        · rcases (by norm_num : Nat.Prime 19).eq_one_or_self_of_dvd p h19 with h1' | h19' <;> omega
  exact ⟨h1, h2, h3, h4a, h4b, h4c⟩

-- ============================================================================
-- §4. HEADLINE THEOREM 3 — UNIFIED MASTER `v_3(x_j^2 - 1)` `3`-ADIC
--     ULTRAMETRIC LAW (`[LQ2A]`) & UNIVERSAL EXPONENTIAL-DROP THEOREM
--     (`∀ r ≥ 2, (∀ j, 3^r ∣ x_j^2 - 1) → ∃ j, 3^{r-1} ∣ d_j`, `[LR2(b)]`!)
-- ============================================================================

private lemma v3_three_pow_mul_valleyQuot_w34 {m : ℕ} (c : MCircuitW34 m) (j : Fin m) :
    (3 ^ (c.a j) * valleyQuotW34 c j).factorization 3 = c.a j + valleyV3W34 c j := by
  have hv := valley_eq_w34 c j
  have hq_pos := valleyQuot_pos_w34 c j
  have hq_v3 : (valleyQuotW34 c j).factorization 3 = valleyV3W34 c j := by
    dsimp only [valleyV3W34]
    rw [← hv, Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(3 ∣ 2)), mul_zero, zero_add]
  rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
    Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same, hq_v3]

/-- **HEADLINE THEOREM 3 — UNIFIED MASTER `v_3(x_j^2 - 1)` `3`-ADIC ULTRAMETRIC LAW
(`[LQ2A]`) & UNIVERSAL EXPONENTIAL-DROP THEOREM (`∀ r ≥ 2`, `[LR2(b)]`, ZERO SMOOTHNESS!)**:
With `w_j := valleySqV3W34 c j = (c.x j ^ 2 - 1).factorization 3`:
1. **Exact Max Identity**: `w_j = max (valleyV3W34 c j) (valleyMinusV3W34 c j)` and `1 ≤ w_j`
   for EVERY `j : Fin m`!
2. **Exact Pointwise `3`-Adic Ultrametric Divisibility (`[LQ2A]`)**:
   `(if c.d j % 2 = 0 then 2 else 1) * 3 ^ (min (c.a j + valleyV3W34 c j) (w (next j)) - 1) ∣ c.d j`!
3. **Unified Global Weight Bound**:
   `∑ j, (if c.d j % 2 = 0 then 2 else 1) * 3 ^ (min (c.a j + valleyV3W34 c j) (w (next j)) - 1) ≤ B`
   and `4 * ∑ ... < 3 * K`!
4. **Universal Exponential-Drop Theorem (`∀ r ≥ 2`, ZERO smoothness!)**:
   - `(∀ j, 3 ^ r ∣ c.x j ^ 2 - 1) → (∀ j, c.d j ≠ 2) ∧ (∃ j : Fin m, 3 ^ (r - 1) ∣ c.d j) ∧ (∃ j : Fin m, 3 ^ (r - 1) ≤ c.d j)`!
   - Corollary: `¬((∀ j, 3 ^ r ∣ c.x j ^ 2 - 1) ∧ (∀ j, c.d j < 3 ^ (r - 1)))`! -/
theorem universal_zero_census_master_v3_square_sub_one_ultrametric_and_exponential_drop_law
    {m : ℕ} (c : MCircuitW34 m) :
    -- (1) Exact w_j = max(v_3(x_j + 1), v_3(x_j - 1)) ≥ 1
    (∀ j : Fin m,
      valleySqV3W34 c j = max (valleyV3W34 c j) (valleyMinusV3W34 c j) ∧ 1 ≤ valleySqV3W34 c j) ∧
    -- (2) Exact pointwise 3-adic ultrametric divisibility ([LQ2A])
    (∀ j : Fin m,
      (if c.d j % 2 = 0 then 2 else 1) *
        3 ^ (min (c.a j + valleyV3W34 c j) (valleySqV3W34 c (nextIdxW34 c.hm j)) - 1) ∣ c.d j) ∧
    -- (3) Unified global weight bound (≤ B and 4 * ∑ < 3 * K)
    ((∑ j : Fin m, (if c.d j % 2 = 0 then 2 else 1) *
        3 ^ (min (c.a j + valleyV3W34 c j) (valleySqV3W34 c (nextIdxW34 c.hm j)) - 1)) ≤ circuitSumDW34 c ∧
      4 * (∑ j : Fin m, (if c.d j % 2 = 0 then 2 else 1) *
        3 ^ (min (c.a j + valleyV3W34 c j) (valleySqV3W34 c (nextIdxW34 c.hm j)) - 1)) < 3 * circuitSumAW34 c) ∧
    -- (4) Universal Exponential-Drop Theorem (∀ r ≥ 2, ZERO smoothness!)
    (∀ r : ℕ, 2 ≤ r → (∀ j : Fin m, 3 ^ r ∣ c.x j ^ 2 - 1) →
      (∀ j : Fin m, c.d j ≠ 2) ∧
      (∃ j : Fin m, 3 ^ (r - 1) ∣ c.d j) ∧
      (∃ j : Fin m, 3 ^ (r - 1) ≤ c.d j)) := by
  -- Helper: x^2 - 1 = (x - 1) * (x + 1), and 3 divides exactly one of (x - 1), (x + 1)!
  have hsq_fac : ∀ j : Fin m, c.x j ^ 2 - 1 = (c.x j - 1) * (c.x j + 1) := by
    intro j
    have hx3 := c.hx_ge3 j
    have h1 : 1 ≤ c.x j ^ 2 := by nlinarith
    have hz : ((c.x j ^ 2 - 1 : ℕ) : ℤ) = (((c.x j - 1) * (c.x j + 1) : ℕ) : ℤ) := by
      rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
    exact Int.ofNat.inj hz
  -- (1) Exact w_j = max(e_j, e_j^-) ≥ 1
  have h1 : ∀ j : Fin m,
      valleySqV3W34 c j = max (valleyV3W34 c j) (valleyMinusV3W34 c j) ∧ 1 ≤ valleySqV3W34 c j := by
    intro j
    have hx3 := c.hx_ge3 j
    have hnd3 := circuit_three_not_dvd_x_w34 c j
    have hadd_v : valleySqV3W34 c j = valleyMinusV3W34 c j + valleyV3W34 c j := by
      dsimp only [valleySqV3W34, valleyMinusV3W34, valleyV3W34]
      rw [hsq_fac j, Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply]
    have hmod : c.x j % 3 = 1 ∨ c.x j % 3 = 2 := by omega
    rcases hmod with h1m | h2m
    · have hp0 : valleyV3W34 c j = 0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
      have hm1 : 1 ≤ valleyMinusV3W34 c j :=
        Nat.Prime.factorization_pos_of_dvd Nat.prime_three (by omega) (by omega)
      rw [hadd_v, hp0]; omega
    · have hm0 : valleyMinusV3W34 c j = 0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
      have hp1 : 1 ≤ valleyV3W34 c j :=
        Nat.Prime.factorization_pos_of_dvd Nat.prime_three (by omega) (by omega)
      rw [hadd_v, hm0]; omega
  -- Helper: parity of d_j selects which side of x_{next j}^2 - 1 carries w_{next j}!
  have hw_parity : ∀ j : Fin m,
      (c.d j % 2 = 0 → valleySqV3W34 c (nextIdxW34 c.hm j) = valleyV3W34 c (nextIdxW34 c.hm j)) ∧
      (c.d j % 2 = 1 → valleySqV3W34 c (nextIdxW34 c.hm j) = valleyMinusV3W34 c (nextIdxW34 c.hm j)) := by
    intro j
    have hx3 := c.hx_ge3 (nextIdxW34 c.hm j)
    have hadd := valley_q_step_add_one_w34 c j
    have hsub := valley_q_step_sub_one_w34 c j
    have h3n_dvd : 3 ∣ 3 ^ (c.a j) * valleyQuotW34 c j :=
      dvd_mul_of_dvd_left (dvd_pow_self 3 (by have := c.ha_pos j; omega)) _
    have hcop23 : Nat.Coprime (2 ^ (c.d j)) 3 := (by decide : Nat.Coprime 2 3).pow_left _
    have hw_max := (h1 (nextIdxW34 c.hm j)).1
    constructor
    · intro hdev
      have h3_2d : 3 ∣ 2 ^ (c.d j) - 1 := by simpa using two_pow_sub_one_dvd_of_dvd_w34 (show 2 ∣ c.d j by omega)
      have h3p : 3 ∣ c.x (nextIdxW34 c.hm j) + 1 :=
        hcop23.symm.dvd_of_dvd_mul_left (hadd.symm ▸ dvd_add h3n_dvd h3_2d)
      have hm0 : valleyMinusV3W34 c (nextIdxW34 c.hm j) = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (by omega)
      rw [hw_max, hm0, max_eq_left (Nat.zero_le _)]
    · intro hodd
      have hnot1 : 2 ^ (c.d j) % 3 ≠ 1 := by rw [ne_eq, two_pow_mod3_eq_one_iff_even_w34]; omega
      have hnd3 : ¬(3 ∣ 2 ^ (c.d j)) := fun h => absurd (Nat.prime_three.dvd_of_dvd_pow h) (by decide)
      have h3_2dp1 : 3 ∣ 2 ^ (c.d j) + 1 := by omega
      have h3m : 3 ∣ c.x (nextIdxW34 c.hm j) - 1 :=
        hcop23.symm.dvd_of_dvd_mul_left ((Nat.dvd_add_left h3_2dp1).mp (hsub.symm ▸ h3n_dvd))
      have hp0 : valleyV3W34 c (nextIdxW34 c.hm j) = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (by omega)
      rw [hw_max, hp0, max_eq_right (Nat.zero_le _)]
  -- (2) Exact pointwise 3-adic ultrametric divisibility ([LQ2A])
  have h2 : ∀ j : Fin m,
      (if c.d j % 2 = 0 then 2 else 1) *
        3 ^ (min (c.a j + valleyV3W34 c j) (valleySqV3W34 c (nextIdxW34 c.hm j)) - 1) ∣ c.d j := by
    intro j
    set k := min (c.a j + valleyV3W34 c j) (valleySqV3W34 c (nextIdxW34 c.hm j))
    have h3k_term : 3 ^ k ∣ 3 ^ (c.a j) * valleyQuotW34 c j := by
      have hv := v3_three_pow_mul_valleyQuot_w34 c j
      have hpos := Nat.mul_pos (by positivity : 0 < 3 ^ (c.a j)) (valleyQuot_pos_w34 c j)
      exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (ne_of_gt hpos)).mpr
        (by rw [hv]; exact min_le_left _ _)
    by_cases hdev : c.d j % 2 = 0
    · simp only [hdev, ↓reduceIte]
      have hd2 : 2 ≤ c.d j := by have := c.hd_pos j; omega
      have hw_eq := (hw_parity j).1 hdev
      have hadd := valley_q_step_add_one_w34 c j
      have h3k_lhs : 3 ^ k ∣ 2 ^ (c.d j) * (c.x (nextIdxW34 c.hm j) + 1) :=
        dvd_mul_of_dvd_right ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by omega)).mpr
          (by dsimp only [valleyV3W34] at hw_eq; rw [← hw_eq]; exact min_le_right _ _)) _
      have h3k_2d : 3 ^ k ∣ 2 ^ (c.d j) - 1 := (Nat.dvd_add_right h3k_term).mp (hadd ▸ h3k_lhs)
      have h2d_ne : 2 ^ (c.d j) - 1 ≠ 0 := by
        have : 4 ≤ 2 ^ (c.d j) := calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ (c.d j) := Nat.pow_le_pow_right (by decide) hd2
        omega
      have hlte := three_adic_lte_two_pow_sub_one_w34 (c.d j) hd2 hdev
      have hk_le : k ≤ 1 + (c.d j).factorization 3 := by
        rw [← hlte]; exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three h2d_ne).mp h3k_2d
      have h3km1 : 3 ^ (k - 1) ∣ c.d j :=
        (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by omega)).mpr (by omega)
      exact ((by decide : Nat.Coprime 2 3).pow_right (k - 1)).mul_dvd_of_dvd_of_dvd (by omega) h3km1
    · simp only [hdev, ↓reduceIte, one_mul]
      have hodd : c.d j % 2 = 1 := by omega
      have hw_eq := (hw_parity j).2 hodd
      have hsub := valley_q_step_sub_one_w34 c j
      have hx3 := c.hx_ge3 (nextIdxW34 c.hm j)
      have h3k_lhs : 3 ^ k ∣ 2 ^ (c.d j) * (c.x (nextIdxW34 c.hm j) - 1) :=
        dvd_mul_of_dvd_right ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by omega)).mpr
          (by dsimp only [valleyMinusV3W34] at hw_eq; rw [← hw_eq]; exact min_le_right _ _)) _
      have h3k_2dp1 : 3 ^ k ∣ 2 ^ (c.d j) + 1 := (Nat.dvd_add_right h3k_lhs).mp (hsub.symm ▸ h3k_term)
      have hlte := three_adic_lte_two_pow_add_one_w34 (c.hd_pos j) hodd
      have hk_le : k ≤ 1 + (c.d j).factorization 3 := by
        rw [← hlte]; exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by positivity)).mp h3k_2dp1
      exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by have := c.hd_pos j; omega)).mpr (by omega)
  -- (3) Unified global weight bound
  have h3_le : (∑ j : Fin m, (if c.d j % 2 = 0 then 2 else 1) *
      3 ^ (min (c.a j + valleyV3W34 c j) (valleySqV3W34 c (nextIdxW34 c.hm j)) - 1)) ≤ circuitSumDW34 c :=
    Finset.sum_le_sum (fun j _ => Nat.le_of_dvd (by have := c.hd_pos j; omega) (h2 j))
  have h4B := circuit_four_B_lt_three_K_w34 c
  -- (4) Universal Exponential-Drop Theorem (∀ r ≥ 2, ZERO smoothness!)
  have h4 : ∀ r : ℕ, 2 ≤ r → (∀ j : Fin m, 3 ^ r ∣ c.x j ^ 2 - 1) →
      (∀ j : Fin m, c.d j ≠ 2) ∧
      (∃ j : Fin m, 3 ^ (r - 1) ∣ c.d j) ∧
      (∃ j : Fin m, 3 ^ (r - 1) ≤ c.d j) := by
    intro r hr hall
    have hw_ge_r : ∀ j : Fin m, r ≤ valleySqV3W34 c j := fun j => by
      have hx3 := c.hx_ge3 j
      have h9 : 9 ≤ c.x j ^ 2 := by nlinarith
      have hne : c.x j ^ 2 - 1 ≠ 0 := by omega
      exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hne).mp (hall j)
    -- d_j = 2 is impossible because d_j = 2 ⇒ v_3(x_{next j} + 1) = 1 < 2 ≤ r!
    have hne2 : ∀ j : Fin m, c.d j ≠ 2 := by
      intro j hd2
      have hw_nx : valleySqV3W34 c (nextIdxW34 c.hm j) = valleyV3W34 c (nextIdxW34 c.hm j) :=
        (hw_parity j).1 (by omega)
      have h9x : 3 ^ 2 ∣ c.x (nextIdxW34 c.hm j) + 1 :=
        (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by omega)).mpr
          (by change 2 ≤ valleyV3W34 c (nextIdxW34 c.hm j); have := hw_ge_r (nextIdxW34 c.hm j); omega)
      have hadd := valley_q_step_add_one_w34 c j; rw [hd2] at hadd
      have h9R : 9 ∣ 3 ^ (c.a j) * valleyQuotW34 c j + (2 ^ 2 - 1) := by
        rw [← hadd]; exact dvd_mul_of_dvd_right (by simpa using h9x) _
      by_cases ha2 : 2 ≤ c.a j
      · have h9a : 9 ∣ 3 ^ (c.a j) * valleyQuotW34 c j := dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 ha2) _
        exact absurd ((Nat.dvd_add_right h9a).mp h9R) (by decide)
      · have ha1 : c.a j = 1 := by have := c.ha_pos j; omega
        rw [ha1, pow_one] at h9R
        have h3q1 : 3 ∣ valleyQuotW34 c j + 1 := by obtain ⟨k, hk⟩ := h9R; exact ⟨k, by omega⟩
        have hv := valley_eq_w34 c j; rw [ha1, pow_one] at hv
        have h3xj : 3 ∣ c.x j := by obtain ⟨k, hk⟩ := h3q1; exact ⟨2 * k - 1, by omega⟩
        exact circuit_three_not_dvd_x_w34 c j h3xj
    -- Pure-ℕ 3 * a < 4 * 3^(a - 1) for ALL a ≥ 1!
    have h3a_lt : ∀ a : ℕ, 1 ≤ a → 3 * a < 4 * 3 ^ (a - 1) := by
      intro a ha
      induction a with
      | zero => omega
      | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0; decide
        · have hih := ih (by omega)
          have hpow : 3 ^ k = 3 * 3 ^ (k - 1) := by
            conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
            ring
          have h1 : 1 ≤ 3 ^ (k - 1) := Nat.one_le_pow _ _ (by decide)
          simp only [Nat.add_sub_cancel]
          rw [hpow]; omega
    -- If ¬(∃ j, 3^(r-1) ∣ c.d j), then every j has e_j = 0, a_j < r, and 3^(a_j - 1) ∣ c.d j ⇒ 3*K < 4*B!
    have hex_div : ∃ j : Fin m, 3 ^ (r - 1) ∣ c.d j := by
      by_contra hno
      have hpt : ∀ j : Fin m, 3 * c.a j ≤ 4 * c.d j := by
        intro j
        have hnd : ¬(3 ^ (r - 1) ∣ c.d j) := fun h => hno ⟨j, h⟩
        have hdvd := h2 j
        have h3min : 3 ^ (min (c.a j + valleyV3W34 c j) (valleySqV3W34 c (nextIdxW34 c.hm j)) - 1) ∣ c.d j :=
          dvd_trans (dvd_mul_left _ _) hdvd
        have hlt_r : c.a j + valleyV3W34 c j < r := by
          by_contra hge_r
          have hmin_ge : r ≤ min (c.a j + valleyV3W34 c j) (valleySqV3W34 c (nextIdxW34 c.hm j)) :=
            le_min (by omega) (hw_ge_r (nextIdxW34 c.hm j))
          exact hnd (dvd_trans (Nat.pow_dvd_pow 3 (by omega)) h3min)
        -- e_j must be 0 (because e_j ≥ 1 ⇒ w_j = e_j ≥ r ⇒ a_j + e_j > r)!
        have hej0 : valleyV3W34 c j = 0 := by
          by_contra hne0
          have h3p : 3 ∣ c.x j + 1 :=
            (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by omega)).mpr (show 1 ≤ valleyV3W34 c j by omega)
          have hx3 := c.hx_ge3 j
          have hm0 : valleyMinusV3W34 c j = 0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
          have hw_eq : valleySqV3W34 c j = valleyV3W34 c j := by
            rw [(h1 j).1, hm0, max_eq_left (Nat.zero_le _)]
          have := hw_ge_r j; omega
        have hmin_eq : min (c.a j + valleyV3W34 c j) (valleySqV3W34 c (nextIdxW34 c.hm j)) = c.a j := by
          rw [hej0, add_zero, min_eq_left (by have := hw_ge_r (nextIdxW34 c.hm j); omega)]
        rw [hmin_eq] at h3min
        have hd_ge : 3 ^ (c.a j - 1) ≤ c.d j := Nat.le_of_dvd (by have := c.hd_pos j; omega) h3min
        have hlt := h3a_lt (c.a j) (c.ha_pos j)
        omega
      have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hpt j)
      rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum
      dsimp only [circuitSumAW34, circuitSumDW34] at h4B
      omega
    obtain ⟨j0, hj0⟩ := hex_div
    exact ⟨hne2, ⟨j0, hj0⟩, ⟨j0, Nat.le_of_dvd (by have := c.hd_pos j0; omega) hj0⟩⟩
  exact ⟨h1, h2, ⟨h3_le, by omega⟩, h4⟩

-- ============================================================================
-- §5. MANDATORY BRUTAL DOUBLE FALSIFICATION (`7` RAZOR-SHARP WITNESSES!) &
--     UNIFIED CAPSTONE MASTER
-- ============================================================================

/-- **HEADLINE THEOREM 4 — MANDATORY BRUTAL DOUBLE FALSIFICATION (`7` RAZOR-SHARP WITNESSES!)**:
1. **Razor-Sharp `[LQ2B]` Falsification on `3x - 1`**: Integral `3x - 1` `2`-circuit `{17..91}` has
   `d = (1, 3)` (`max d_j = 3`) & `D = 5` (`17 - 1 = 2^4 · 5^0`, `41 - 1 = 2^3 · 5^1`)!
2. **Razor-Sharp Prime-Power Falsification on `3x - 1` & `5x + 1`**: Integral `3x - 1` `1`-circuit
   `{5, 7}` has `x_0 = 5 = 5^1` (`p = 5 ≡ 1 mod 4`!) & `5x + 1` `{1, 3}` has `x = 3 = 3^1`!
3. **`ℤ_{(2)}` `1`-circuit `5/7`** (`a = 2, d = 2`): `5 ∣ num(5/7)`, `ord_5(3·2^{-1}) = 2 ∣ a = 2`,
   `5 ∣ 3^2 - 2^2 = 5`, AND sharp `[LQ2A]` equality `2 · 3^0 = 2 = B`!
4. **`ℤ_{(2)}` `1`-circuit `19/5`** (`a = 3, d = 2`): `19 ∣ num(19/5)`, `ord_{19}(3·2^{-1}) = 3 ∣ a = 3`,
   `19 ∣ 3^3 - 2^3 = 19`!
5. **`ℤ_{(2)}` `1`-circuit `211/13`** (`a = 5, d = 3`): `211/13 + 1 = 2^5 · 7 / 13`, showing why
   `p = 7` (`7 ∣ 2^3 - 1`) is the exact unique exception in the varying-`D_j` `d_j ≤ 3` theorem!
6. **`ℤ_{(2)}` `1`-circuit `65/47`** (`a = 4, d = 3`): `65/47 - 1 = 2 · 9 / 47`, attaining sharp
   `r = 2` equality `3^{2 - 1} = 3 = d` of our Exponential-Drop Theorem!
7. **Exact `v_2 = 3` witnesses for `D ≡ 1, 3 (mod 8)`**: `3^2 · 65 - 1 = 2^3 · 73` (`D = 65 = 5·13`)
   and `3^1 · 35 - 1 = 2^3 · 13` (`D = 35 = 5·7`). -/
theorem wave34_mandatory_double_falsification :
    -- (1) Integral 3x - 1 2-circuit {17..91} with d = (1, 3) (max d = 3) & D = 5
    (3 ^ 4 * 17 - (3 ^ 4 - 2 ^ 4) = 2 ^ (4 + 1) * 41 ∧
      3 ^ 3 * 41 - (3 ^ 3 - 2 ^ 3) = 2 ^ (3 + 3) * 17 ∧
      17 - 1 = 2 ^ 4 * 5 ^ 0 ∧ 41 - 1 = 2 ^ 3 * 5 ^ 1) ∧
    -- (2) Integral 3x - 1 1-circuit {5, 7} (x = 5 = 5^1, p = 5 ≡ 1 mod 4!) & 5x + 1 {1, 3}
    (3 ^ 2 * 5 - (3 ^ 2 - 2 ^ 2) = 2 ^ (2 + 1) * 5 ∧ 5 = 5 ^ 1 ∧ 5 % 4 = 1 ∧
      5 * 1 + 1 = 2 * 3 ∧ 5 * 3 + 1 = 16 * 1) ∧
    -- (3) Z_(2) 1-circuit 5/7 (p = 5 | num, ord_5(3·2⁻¹) = 2 | a = 2, sharp [LQ2A] 2*3^0 = 2)
    ((3 ^ 2 * (5 / 7 : ℚ) + (3 ^ 2 - 2 ^ 2)) / 2 ^ (2 + 2) = 5 / 7 ∧
      (5 / 7 : ℚ) + 1 = 12 / 7 ∧ 5 ∣ 3 ^ 2 - 2 ^ 2 ∧
      orderOf ((3 : ZMod 5) * (2 : ZMod 5)⁻¹) = 2) ∧
    -- (4) Z_(2) 1-circuit 19/5 (p = 19 | num, ord_19(3·2⁻¹) = 3 | a = 3)
    ((3 ^ 3 * (19 / 5 : ℚ) + (3 ^ 3 - 2 ^ 3)) / 2 ^ (3 + 2) = 19 / 5 ∧
      19 ∣ 3 ^ 3 - 2 ^ 3 ∧ orderOf ((3 : ZMod 19) * (2 : ZMod 19)⁻¹) = 3) ∧
    -- (5) Z_(2) 1-circuit 211/13 (d = 3, p = 7 | 2^3 - 1)
    ((3 ^ 5 * (211 / 13 : ℚ) + (3 ^ 5 - 2 ^ 5)) / 2 ^ (5 + 3) = 211 / 13 ∧
      (211 / 13 : ℚ) + 1 = (2 ^ 5 * 7 : ℚ) / 13 ∧ 7 ∣ 2 ^ 3 - 1) ∧
    -- (6) Z_(2) 1-circuit 65/47 (d = 3 = 3^{2-1} sharp exponential-drop equality!)
    ((3 ^ 4 * (65 / 47 : ℚ) + (3 ^ 4 - 2 ^ 4)) / 2 ^ (4 + 3) = 65 / 47 ∧
      (65 / 47 : ℚ) - 1 = (2 * 9 : ℚ) / 47) ∧
    -- (7) Exact v_2 = 3 witnesses for D = 65 ≡ 1 (mod 8) & D = 35 ≡ 3 (mod 8)
    (3 ^ 2 * 65 - 1 = 2 ^ 3 * 73 ∧ 65 % 8 = 1 ∧ 3 ^ 1 * 35 - 1 = 2 ^ 3 * 13 ∧ 35 % 8 = 3) := by
  have hord5 : orderOf ((3 : ZMod 5) * (2 : ZMod 5)⁻¹) = 2 := by
    have h2inv : (2 : ZMod 5)⁻¹ = 3 := by
      have hmul : (2 : ZMod 5) * 3 = 1 := by decide
      have hinv : (2 : ZMod 5)⁻¹ * (2 : ZMod 5) = 1 := by
        rw [mul_comm, ZMod.mul_inv_eq_gcd]; decide
      calc (2 : ZMod 5)⁻¹ = (2 : ZMod 5)⁻¹ * ((2 : ZMod 5) * 3) := by rw [hmul, mul_one]
        _ = ((2 : ZMod 5)⁻¹ * (2 : ZMod 5)) * 3 := by ring
        _ = 3 := by rw [hinv, one_mul]
    have hval : (3 : ZMod 5) * (2 : ZMod 5)⁻¹ = 4 := by rw [h2inv]; decide
    rw [hval]
    have hd2 : orderOf (4 : ZMod 5) ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr (by decide)
    have hle2 : orderOf (4 : ZMod 5) ≤ 2 := Nat.le_of_dvd (by decide) hd2
    have hne0 : orderOf (4 : ZMod 5) ≠ 0 := fun h => by rw [h, zero_dvd_iff] at hd2; omega
    have hne1 : orderOf (4 : ZMod 5) ≠ 1 := fun h => by
      have hpow := pow_orderOf_eq_one (4 : ZMod 5); rw [h] at hpow; exact absurd hpow (by decide)
    omega
  have hord19 : orderOf ((3 : ZMod 19) * (2 : ZMod 19)⁻¹) = 3 := by
    have h2inv : (2 : ZMod 19)⁻¹ = 10 := by
      have hmul : (2 : ZMod 19) * 10 = 1 := by decide
      have hinv : (2 : ZMod 19)⁻¹ * (2 : ZMod 19) = 1 := by
        rw [mul_comm, ZMod.mul_inv_eq_gcd]; decide
      calc (2 : ZMod 19)⁻¹ = (2 : ZMod 19)⁻¹ * ((2 : ZMod 19) * 10) := by rw [hmul, mul_one]
        _ = ((2 : ZMod 19)⁻¹ * (2 : ZMod 19)) * 10 := by ring
        _ = 10 := by rw [hinv, one_mul]
    have hval : (3 : ZMod 19) * (2 : ZMod 19)⁻¹ = 11 := by rw [h2inv]; decide
    rw [hval]
    have hd3 : orderOf (11 : ZMod 19) ∣ 3 := orderOf_dvd_iff_pow_eq_one.mpr (by decide)
    have hle3 : orderOf (11 : ZMod 19) ≤ 3 := Nat.le_of_dvd (by decide) hd3
    have hne0 : orderOf (11 : ZMod 19) ≠ 0 := fun h => by rw [h, zero_dvd_iff] at hd3; omega
    have hne1 : orderOf (11 : ZMod 19) ≠ 1 := fun h => by
      have hpow := pow_orderOf_eq_one (11 : ZMod 19); rw [h] at hpow; exact absurd hpow (by decide)
    have hne2 : orderOf (11 : ZMod 19) ≠ 2 := fun h => by rw [h] at hd3; exact absurd hd3 (by decide)
    omega
  exact ⟨⟨by decide, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide, by decide⟩,
    ⟨by norm_num, by norm_num, by decide, hord5⟩,
    ⟨by norm_num, by decide, hord19⟩,
    ⟨by norm_num, by norm_num, by decide⟩,
    ⟨by norm_num, by norm_num⟩,
    ⟨by decide, by decide, by decide, by decide⟩⟩

/-- **PHASE 25 PILLAR 2 WAVE 34 UNIFIED CAPSTONE MASTER**:
Combines:
1. Complete `100%` All-`3`-Coprime Odd-`D` Bounded-Drop `d_j ≤ 3` Valley Exclusion (`[LQ2B]` +
   All-Prime `p ≠ 7` Varying-`D_j` & Unbounded All-Exponents `D ≡ 1, 3 mod 8`);
2. Universal Valley-Divisibility Order Lock (`p ∣ x_j ∧ p ∣ x_{j+1} ↔ ord_p(3·2^{-1}) ∣ a_j`) &
   Complete Zero-Baker All-Prime-Power `x_j = p^{k_j}` Exclusion (`100%` Distinct-Valley & `98.4375%` All-`m`);
3. Unified Master `v_3(x_j^2 - 1)` `3`-Adic Ultrametric Law (`[LQ2A]`) & Universal Exponential-Drop
   Theorem (`∀ r ≥ 2, (∀ j, 3^r ∣ x_j^2 - 1) → ∃ j, 3^{r-1} ∣ d_j`, `[LR2(b)]`);
4. Mandatory 7-Witness Brutal Double Falsification (`3x - 1`, `5x + 1`, `ℤ_{(2)}`). -/
theorem phase25_pillar2_wave34_zero_census_drop_three_prime_powers_and_master_v3_square_master :
    -- (1) Headline 1: 100% All-3-Coprime Odd-D d_j ≤ 3 & All-Prime p ≠ 7 Varying-D_j Kills
    ((∀ {m : ℕ} (c : MCircuitW34 m) {p : ℕ}, p.Prime → 5 ≤ p → p ≠ 7 → (∀ j : Fin m, c.d j ≤ 3) →
        ¬(∀ j : Fin m, ∃ e D : ℕ, c.x j + 1 = 2 ^ (c.a j) * 3 ^ e * D ∧
          ¬(2 ∣ D) ∧ ¬(3 ∣ D) ∧ (D = 1 ∨ p ∣ D))) ∧
      (∀ {m : ℕ} (c : MCircuitW34 m) {D : ℕ}, (D % 8 = 1 ∨ D % 8 = 3) → ¬(3 ∣ D) →
        (∀ j : Fin m, c.d j ≤ 3) →
        ¬(∀ j : Fin m, ∃ e f : ℕ, c.x j + 1 = 2 ^ (c.a j) * 3 ^ e * D ^ f)) ∧
      (∀ {m : ℕ} (c : MCircuitW34 m) {D : ℕ}, D % 2 = 1 → ¬(3 ∣ D) →
        (∀ j : Fin m, c.d j ≤ 3) →
        ¬(∀ j : Fin m, ∃ e ε : ℕ, ε ≤ 1 ∧ c.x j + 1 = 2 ^ (c.a j) * 3 ^ e * D ^ ε))) ∧
    -- (2) Headline 2: Valley-Divisibility Order Lock & Zero-Baker Prime-Power Exclusions
    (∀ {m : ℕ} (c : MCircuitW34 m),
      (∀ {p : ℕ}, p.Prime → 5 ≤ p → ∀ j : Fin m, p ∣ c.x j →
        (p ∣ c.x (nextIdxW34 c.hm j) ↔ orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹) ∣ c.a j)) ∧
      (∀ {p : ℕ}, p.Prime → (∀ j : Fin m, ∃ k : ℕ, c.x j = p ^ k) →
        (∀ j : Fin m, c.x j = p) ∧
        p ∣ (3 ^ ((p + 1).factorization 2) - 2 ^ ((p + 1).factorization 2))) ∧
      (∀ {p : ℕ}, p.Prime →
        (p % 4 = 1 ∨ p % 8 = 3 ∨ p % 16 = 7 ∨ p % 32 = 15 ∨ p % 64 = 31 ∨ p % 128 = 63) →
        ¬(∀ j : Fin m, ∃ k : ℕ, c.x j = p ^ k))) ∧
    -- (3) Headline 3: Unified Master v_3(x_j^2 - 1) Law & Exponential-Drop Theorem
    (∀ {m : ℕ} (c : MCircuitW34 m),
      (∑ j : Fin m, (if c.d j % 2 = 0 then 2 else 1) *
        3 ^ (min (c.a j + valleyV3W34 c j) (valleySqV3W34 c (nextIdxW34 c.hm j)) - 1)) ≤ circuitSumDW34 c ∧
      (∀ r : ℕ, 2 ≤ r → (∀ j : Fin m, 3 ^ r ∣ c.x j ^ 2 - 1) →
        (∀ j : Fin m, c.d j ≠ 2) ∧ (∃ j : Fin m, 3 ^ (r - 1) ∣ c.d j))) ∧
    -- (4) Headline 4: Mandatory 7-Witness Double Falsification
    (3 ^ 4 * 17 - (3 ^ 4 - 2 ^ 4) = 2 ^ (4 + 1) * 41 ∧
      3 ^ 3 * 41 - (3 ^ 3 - 2 ^ 3) = 2 ^ (3 + 3) * 17 ∧
      (3 ^ 2 * (5 / 7 : ℚ) + (3 ^ 2 - 2 ^ 2)) / 2 ^ (2 + 2) = 5 / 7 ∧
      (3 ^ 3 * (19 / 5 : ℚ) + (3 ^ 3 - 2 ^ 3)) / 2 ^ (3 + 2) = 19 / 5 ∧
      (3 ^ 4 * (65 / 47 : ℚ) + (3 ^ 4 - 2 ^ 4)) / 2 ^ (4 + 3) = 65 / 47) := by
  refine ⟨universal_zero_census_all_three_coprime_odd_D_bounded_drop_three_exclusion,
    fun {_m} c => ?_, fun {_m} c => ?_, ?_⟩
  · have h := universal_zero_census_valley_divisibility_order_lock_and_all_prime_power_exclusion c
    exact ⟨fun {_p} hp hp5 j hpj => (h.1 hp hp5 j hpj).2,
      fun {_p} hp hall => ⟨(h.2.2.2.2.1 hp hall).2.2.1, (h.2.2.2.2.1 hp hall).2.2.2.2⟩,
      h.2.2.2.2.2⟩
  · have h := universal_zero_census_master_v3_square_sub_one_ultrametric_and_exponential_drop_law c
    exact ⟨h.2.2.1.1, fun r hr hall => ⟨(h.2.2.2 r hr hall).1, (h.2.2.2 r hr hall).2.1⟩⟩
  · have hf := wave34_mandatory_double_falsification
    exact ⟨hf.1.1, hf.1.2.1, hf.2.2.1.1, hf.2.2.2.1.1, hf.2.2.2.2.2.1.1⟩

end UniversalZeroCensusAllThreeCoprimeDropThreeAndPrimePowers

end
