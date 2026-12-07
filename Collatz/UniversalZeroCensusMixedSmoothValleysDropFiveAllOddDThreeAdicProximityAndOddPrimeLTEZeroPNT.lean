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
# Phase 25 Pillar 2 Wave 35: 100% Zero-Census Pure `ℕ / ℤ / ℚ` Algebraic Number Theory — Exact Pure-`ℕ` Exponential Diophantine Classification & Complete Mixed `{2, 3}`-Smooth `(x_j ± 1)` Valley Exclusion (`[LS2]`), Complete `100%` All-`3`-Coprime Odd-`D` Bounded-Drop `d_j ≤ 5` Valley Kill (`[LR2A]`), Universal All-`r ≥ 2` `3`-Adic Proximity Kill (`[LR2B]`), & First-Principles Odd-Prime `p`-Adic LTE Ultrametric Drop/Rise Master Laws

ZERO `ℝ`, ZERO `Real.log`, ZERO odd-integer census, ZERO Baker, ZERO Zsigmondy,
ZERO PNT, ZERO sieve! Every theorem in this module is proved in 100% standalone
pure `ℕ / ℤ / ℚ` algebraic number theory and paired with mandatory brutal double
falsification against `ℤ_{(2)}` rational circuits AND integral `3x - 1` / `5x + 1` cycles.

## Headline Public Theorems
1. **`universal_zero_census_exact_diophantine_and_mixed_two_three_smooth_valley_exclusion`** (`§2`, `[LS2]`):
   - **Exact Pure-`ℕ` Fermat-Type Exponential Diophantine Classification** (ZERO Baker!):
     `3 ^ n - 1 = 2 ^ d * (2 ^ b + 1)` (`1 ≤ n, 1 ≤ d, 1 ≤ b, ¬(3 ∣ 2 ^ b + 1)`)
     `↔ n = 4 ∧ d = 4 ∧ b = 2` (proved via an elementary perfect-square sandwich
     `(1 + 2^s t)^2 < (2^u)^2 < (2 + 2^s t)^2`!).
   - **Complete Unconditional Mixed `{2, 3}`-Smooth `(x_j + 1)` ∪ Fermat `(2^b + 1)` Exclusion**
     (`∀ m ≥ 1, ∀ K ≥ 1`, ZERO `d_j` bound!): NO nontrivial positive `3x + 1` `m`-circuit can have
     every valley satisfy `(∃ a e, x_j + 1 = 2^a 3^e) ∨ (∃ b, x_j - 1 = 2^b)` (simultaneously killing
     ALL mixed Mersenne `2^a - 1` & Fermat `2^b + 1` circuits!).
   - **Exact Universal Mixed `{2, 3}`-Smooth `(x_j ± 1)` Rigidity & Parity-Lock Theorem** (`∀ m ≥ 1`):
     Every mixed `{2, 3}`-smooth `(x_j ± 1)` circuit has ZERO odd `n_j = a_j + e_j` Type `+` valleys
     (`n_j ≥ 10` even), ZERO `b_j = 2` Type `-` valleys, MUST contain BOTH an odd-drop `+ → -` jump
     (`8 ∣ a_j + e_j, 5 ≤ d_j` odd) AND an even-drop `- → +` jump (`b_j = 1, 4 ≤ d_j` even) —
     hence **100% KILLED** whenever `(∀ j, d_j ≤ 4) ∨ (∀ j, d_j % 2 = 0) ∨ (∀ j, d_j % 2 = 1)`!
2. **`universal_zero_census_all_three_coprime_odd_D_bounded_drop_five_exclusion`** (`§3`, `[LR2A]`):
   - Pushes Wave 34's `[LQ2B]` from `d_j ≤ 3` all the way to the exact sharp **`d_j ≤ 5`**
     boundary across **100% OF ALL `3`-COPRIME ODD `D ≥ 1`** (all four `D % 8 ∈ {1, 3, 5, 7}`,
     prime OR composite, including `5 ∣ D, 7 ∣ D, 31 ∣ D`!), via a 4-way disjoint partition
     `P ⊔ Q ⊔ S ⊔ R'` and uniform all-`e' ≥ 1` size bounds (`y'' < 2D`, `2D < y'' < 4D`, `y'' < 6D`).
3. **`universal_zero_census_three_adic_proximity_and_general_odd_prime_lte_ultrametric_laws`** (`§4`, `[LR2B]` + Odd-Prime LTE!):
   - **Universal Zero-Smoothness All-`r ≥ 2` `3`-Adic Proximity Kill (`[LR2B]`)**:
     `¬((∀ j, 3 ^ r ∣ c.x j ^ 2 - 1) ∧ (∀ j, c.a j ≤ 4 * 3 ^ (r - 2)))`, and even sharper
     `¬((∀ j, 3 ^ r ∣ c.x j + 1) ∧ (∀ j, c.a j ≤ 8 * 3 ^ (r - 2)))`, with exact sharpness!
   - **First-Principles Pure-`ℕ` Odd-Prime `p`-Adic Lifting-The-Exponent (LTE) Theorem (`∀ p ≥ 3` prime)**
     (zero `Nat.choose`, via `ZMod (p^2)` nilpotent arithmetic!).
   - **Universal Odd-Prime `p`-Adic Ultrametric Drop & Rise Laws (`∀ p ≥ 5` prime, ZERO smoothness!)**:
     For every `p`-persistent `x_j + 1` valley: `ord_p(2) * p ^ (min(v_p(x_j+1), v_p(x_{next j}+1)) - w_p) ∣ c.d j`;
     for every `p`-persistent `x_j` valley: `ord_p(3·2⁻¹) * p ^ (min(v_p(x_j), v_p(x_{next j})) - u_p) ∣ c.a j`;
     plus all-valley exponential drop/rise proximity locks (`4 * o2 * p^(r - w_p) * m < 3 * K` and
     `4 * o32 * p^(r - u_p) * m < 7 * B`)!
4. **`wave35_mandatory_double_falsification`** (`§5`, `8` razor-sharp witnesses) & Capstone
   **`phase25_pillar2_wave35_zero_census_mixed_smooth_drop_five_proximity_and_odd_prime_lte_master`**.
-/

@[expose] public section

namespace UniversalZeroCensusMixedSmoothDropFiveAndOddPrimeLTE

-- ============================================================================
-- §1. SHARED PURE-ℕ `m`-CIRCUIT CORE & FUNDAMENTAL STRUCTURAL LAWS
-- ============================================================================

/-- Cyclic successor on `Fin m` (`m ≥ 1`). -/
def nextIdxW35 {m : ℕ} (hm : 1 ≤ m) (j : Fin m) : Fin m :=
  ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩

/-- Nontrivial positive odd-integer `3x + 1` `m`-circuit (`∀ j, x_j ≥ 3` odd, `a_j, d_j ≥ 1`). -/
structure MCircuitW35 (m : ℕ) where
  hm : 1 ≤ m
  x : Fin m → ℕ
  a : Fin m → ℕ
  d : Fin m → ℕ
  hx_ge3 : ∀ j : Fin m, 3 ≤ x j
  hx_odd : ∀ j : Fin m, x j % 2 = 1
  ha_pos : ∀ j : Fin m, 1 ≤ a j
  hd_pos : ∀ j : Fin m, 1 ≤ d j
  ha_exact : ∀ j : Fin m, a j = (x j + 1).factorization 2
  hstep : ∀ j : Fin m,
    x (nextIdxW35 hm j) * 2 ^ (a j + d j) = 3 ^ (a j) * x j + (3 ^ (a j) - 2 ^ (a j))

/-- Total up-step count `K = ∑ a_j`. -/
def circuitSumAW35 {m : ℕ} (c : MCircuitW35 m) : ℕ :=
  ∑ j : Fin m, c.a j

/-- Total drop-step count `B = ∑ d_j`. -/
def circuitSumDW35 {m : ℕ} (c : MCircuitW35 m) : ℕ :=
  ∑ j : Fin m, c.d j

/-- Global gcd of up-step lengths `G_a = gcd_j a_j`. -/
def circuitGaW35 {m : ℕ} (c : MCircuitW35 m) : ℕ :=
  Finset.univ.gcd c.a

/-- Odd quotient `q_j = (x_j + 1) / 2^{a_j}`. -/
def valleyQuotW35 {m : ℕ} (c : MCircuitW35 m) (j : Fin m) : ℕ :=
  (c.x j + 1) / 2 ^ (c.a j)

/-- Exact `3`-adic valuation `e_j := v_3(x_j + 1)`. -/
def valleyV3W35 {m : ℕ} (c : MCircuitW35 m) (j : Fin m) : ℕ :=
  (c.x j + 1).factorization 3

/-- Exact dual `3`-adic valuation `e_j^- := v_3(x_j - 1)`. -/
def valleyMinusV3W35 {m : ℕ} (c : MCircuitW35 m) (j : Fin m) : ℕ :=
  (c.x j - 1).factorization 3

/-- Unified `3`-adic valuation `w_j := v_3(x_j^2 - 1) = max(e_j, e_j^-) ≥ 1`. -/
def valleySqV3W35 {m : ℕ} (c : MCircuitW35 m) (j : Fin m) : ℕ :=
  (c.x j ^ 2 - 1).factorization 3

private lemma nextIdx_bijective_w35 {m : ℕ} (hm : 1 ≤ m) :
    Function.Bijective (nextIdxW35 hm) := by
  refine ⟨?_, ?_⟩
  · intro i j hij
    have hval : (i.val + 1) % m = (j.val + 1) % m := congrArg Fin.val hij
    apply Fin.ext
    by_cases hi : i.val + 1 < m <;> by_cases hj : j.val + 1 < m
    · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hval; omega
    · have hj_eq : j.val + 1 = m := by omega
      rw [Nat.mod_eq_of_lt hi, hj_eq, Nat.mod_self] at hval; omega
    · have hi_eq : i.val + 1 = m := by omega
      rw [hi_eq, Nat.mod_self, Nat.mod_eq_of_lt hj] at hval; omega
    · omega
  · intro j
    by_cases hj : j.val = 0
    · refine ⟨⟨m - 1, by omega⟩, Fin.ext ?_⟩
      dsimp [nextIdxW35]
      rw [show m - 1 + 1 = m by omega, Nat.mod_self, hj]
    · refine ⟨⟨j.val - 1, by omega⟩, Fin.ext ?_⟩
      dsimp [nextIdxW35]
      rw [show j.val - 1 + 1 = j.val by omega, Nat.mod_eq_of_lt j.isLt]

private lemma nextIdx_orbit_all_w35 {m : ℕ} (hm : 1 ≤ m) {P : Fin m → Prop}
    (j0 : Fin m) (hj0 : P j0) (hstep : ∀ j : Fin m, P j → P (nextIdxW35 hm j)) :
    ∀ j : Fin m, P j := by
  have hiter : ∀ t : ℕ, P ⟨(j0.val + t) % m, Nat.mod_lt _ (by omega)⟩ := by
    intro t
    induction t with
    | zero =>
      have : (⟨(j0.val + 0) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = j0 := by
        apply Fin.ext; simp [Nat.mod_eq_of_lt j0.isLt]
      rwa [this]
    | succ k ih =>
      have hnx := hstep _ ih
      have heq : nextIdxW35 hm ⟨(j0.val + k) % m, Nat.mod_lt _ (by omega)⟩ =
          ⟨(j0.val + (k + 1)) % m, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext
        dsimp [nextIdxW35]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
      rwa [heq] at hnx
  intro j
  set t := (j.val + m - j0.val) % m
  have hmod : (j0.val + t) % m = j.val := by
    dsimp only [t]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show j0.val + (j.val + m - j0.val) = j.val + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  have hfin : (⟨(j0.val + t) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = j := Fin.ext hmod
  rw [← hfin]
  exact hiter t

private lemma finset_prod_pos_w35 {α : Type*} (s : Finset α) (f : α → ℕ)
    (hf : ∀ x ∈ s, 0 < f x) : 0 < ∏ x ∈ s, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact Nat.mul_pos (hf a (Finset.mem_insert_self _ _))
      (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx)))

private lemma finset_prod_le_prod_w35 {α : Type*} (s : Finset α) (f g : α → ℕ)
    (h : ∀ x ∈ s, f x ≤ g x) : (∏ x ∈ s, f x) ≤ ∏ x ∈ s, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact Nat.mul_le_mul (h a (Finset.mem_insert_self _ _))
      (ih (fun x hx => h x (Finset.mem_insert_of_mem hx)))

private lemma finset_prod_lt_prod_pos_w35 {α : Type*} (s : Finset α) (f g : α → ℕ)
    (hne : s.Nonempty) (hf : ∀ x ∈ s, 0 < f x) (h : ∀ x ∈ s, f x < g x) :
    (∏ x ∈ s, f x) < ∏ x ∈ s, g x := by
  classical
  obtain ⟨a, ha⟩ := hne
  rw [← Finset.mul_prod_erase s f ha, ← Finset.mul_prod_erase s g ha]
  have hfa : f a < g a := h a ha
  have hprod_le : (∏ x ∈ s.erase a, f x) ≤ ∏ x ∈ s.erase a, g x :=
    finset_prod_le_prod_w35 _ _ _ (fun x hx => le_of_lt (h x (Finset.mem_of_mem_erase hx)))
  have hprod_pos : 0 < ∏ x ∈ s.erase a, f x :=
    finset_prod_pos_w35 _ _ (fun x hx => hf x (Finset.mem_of_mem_erase hx))
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hfa hprod_pos) (Nat.mul_le_mul_left _ hprod_le)

private lemma two_pow_lt_three_pow_w35 {a : ℕ} (ha : 1 ≤ a) : 2 ^ a < 3 ^ a := by
  induction a with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; decide
    · have hih := ih (by omega)
      calc 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
        _ < 3 ^ k * 2 := Nat.mul_lt_mul_of_pos_right hih (by decide)
        _ < 3 ^ k * 3 := Nat.mul_lt_mul_of_pos_left (by decide) (by positivity)
        _ = 3 ^ (k + 1) := (pow_succ 3 k).symm

private lemma circuit_prod_bounds_w35 {m : ℕ} (c : MCircuitW35 m) :
    3 ^ circuitSumAW35 c < 2 ^ (circuitSumAW35 c + circuitSumDW35 c) ∧
    2 ^ (circuitSumAW35 c + circuitSumDW35 c) * 3 ^ circuitSumAW35 c < 4 ^ circuitSumAW35 c * 3 ^ circuitSumAW35 c := by
  have hbij := nextIdx_bijective_w35 c.hm
  have hprod_x : (∏ j : Fin m, c.x (nextIdxW35 c.hm j)) = ∏ j : Fin m, c.x j :=
    Fintype.prod_bijective (nextIdxW35 c.hm) hbij _ _ (fun _ => rfl)
  have hprod_pos : 0 < ∏ j : Fin m, c.x j :=
    finset_prod_pos_w35 _ _ (fun j _ => by have := c.hx_ge3 j; omega)
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, c.hm⟩, Finset.mem_univ _⟩
  have hLHS : (∏ j : Fin m, (c.x (nextIdxW35 c.hm j) * 2 ^ (c.a j + c.d j))) =
      (∏ j : Fin m, c.x j) * 2 ^ (circuitSumAW35 c + circuitSumDW35 c) := by
    rw [Finset.prod_mul_distrib, hprod_x, Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib]
    rfl
  have hRHS_eq : (∏ j : Fin m, (c.x (nextIdxW35 c.hm j) * 2 ^ (c.a j + c.d j))) =
      ∏ j : Fin m, (3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j))) :=
    Finset.prod_congr rfl (fun j _ => c.hstep j)
  have hlo : (∏ j : Fin m, (3 ^ (c.a j) * c.x j)) <
      ∏ j : Fin m, (3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j))) :=
    finset_prod_lt_prod_pos_w35 _ _ _ hne
      (fun j _ => Nat.mul_pos (by positivity) (by have := c.hx_ge3 j; omega))
      (fun j _ => by have := two_pow_lt_three_pow_w35 (c.ha_pos j); omega)
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum] at hlo
  have hlo' : 3 ^ circuitSumAW35 c < 2 ^ (circuitSumAW35 c + circuitSumDW35 c) := by
    have : 3 ^ circuitSumAW35 c * (∏ j : Fin m, c.x j) <
        2 ^ (circuitSumAW35 c + circuitSumDW35 c) * (∏ j : Fin m, c.x j) := by
      rw [mul_comm (2 ^ _), ← hLHS, hRHS_eq]; exact hlo
    exact Nat.lt_of_mul_lt_mul_right this
  have hhi_pt : ∀ j : Fin m,
      3 * (3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j))) < 4 * 3 ^ (c.a j) * c.x j := by
    intro j
    have hx3 := c.hx_ge3 j
    have h2pos : 1 ≤ 2 ^ (c.a j) := Nat.one_le_pow _ _ (by decide)
    have hlt := two_pow_lt_three_pow_w35 (c.ha_pos j)
    have hz : ((3 * (3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j))) : ℕ) : ℤ) <
        ((4 * 3 ^ (c.a j) * c.x j : ℕ) : ℤ) := by
      push_cast; rw [Nat.cast_sub (le_of_lt hlt)]; push_cast
      have hx3z : (3 : ℤ) ≤ (c.x j : ℤ) := by exact_mod_cast hx3
      have h3z : (1 : ℤ) ≤ (3 : ℤ) ^ (c.a j) := by exact_mod_cast (Nat.one_le_pow (c.a j) 3 (by decide))
      have h2z : (1 : ℤ) ≤ (2 : ℤ) ^ (c.a j) := by exact_mod_cast h2pos
      nlinarith
    exact Int.ofNat_lt.mp hz
  have hhi_prod : (∏ j : Fin m, (3 * (3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j))))) <
      ∏ j : Fin m, (4 * 3 ^ (c.a j) * c.x j) :=
    finset_prod_lt_prod_pos_w35 _ _ _ hne
      (fun j _ => by have := c.hx_ge3 j; positivity)
      (fun j _ => hhi_pt j)
  -- Direct sharper bound: (3^a x + (3^a - 2^a)) < 4^a * x!
  have hhi_pt2 : ∀ j : Fin m,
      3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j)) < 4 ^ (c.a j) * c.x j := by
    intro j
    have h43 : 4 * 3 ^ (c.a j) ≤ 3 * 4 ^ (c.a j) := by
      have ha := c.ha_pos j
      have : ∀ t : ℕ, 1 ≤ t → 4 * 3 ^ t ≤ 3 * 4 ^ t := by
        intro t ht
        induction t with
        | zero => omega
        | succ k ih =>
          by_cases hk : k = 0
          · subst hk; decide
          · have hih := ih (by omega)
            calc 4 * 3 ^ (k + 1) = (4 * 3 ^ k) * 3 := by rw [pow_succ]; ring
              _ ≤ (3 * 4 ^ k) * 3 := Nat.mul_le_mul_right 3 hih
              _ ≤ (3 * 4 ^ k) * 4 := Nat.mul_le_mul_left _ (by decide)
              _ = 3 * 4 ^ (k + 1) := by rw [pow_succ]; ring
      exact this (c.a j) ha
    have hlt := hhi_pt j
    have hmul : 4 * 3 ^ (c.a j) * c.x j ≤ 3 * 4 ^ (c.a j) * c.x j :=
      Nat.mul_le_mul_right (c.x j) h43
    have : 3 * (3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j))) < 3 * (4 ^ (c.a j) * c.x j) := by
      calc 3 * (3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j)))
          < 4 * 3 ^ (c.a j) * c.x j := hlt
        _ ≤ 3 * 4 ^ (c.a j) * c.x j := hmul
        _ = 3 * (4 ^ (c.a j) * c.x j) := by ring
    exact Nat.lt_of_mul_lt_mul_left this
  have hhi_prod2 : (∏ j : Fin m, (3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j)))) <
      ∏ j : Fin m, (4 ^ (c.a j) * c.x j) :=
    finset_prod_lt_prod_pos_w35 _ _ _ hne
      (fun j _ => by have := c.hx_ge3 j; positivity)
      (fun j _ => hhi_pt2 j)
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum] at hhi_prod2
  have hhi2 : 2 ^ (circuitSumAW35 c + circuitSumDW35 c) < 4 ^ circuitSumAW35 c := by
    have : 2 ^ (circuitSumAW35 c + circuitSumDW35 c) * (∏ j : Fin m, c.x j) <
        4 ^ circuitSumAW35 c * (∏ j : Fin m, c.x j) := by
      rw [mul_comm (2 ^ _), ← hLHS, hRHS_eq]; exact hhi_prod2
    exact Nat.lt_of_mul_lt_mul_right this
  exact ⟨hlo', Nat.mul_lt_mul_of_pos_right hhi2 (by positivity)⟩

/-- Exact global ratio lower bound `4 * K < 7 * B` (`3^7 = 2187 > 2048 = 2^11`). -/
private lemma circuit_four_K_lt_seven_B_w35 {m : ℕ} (c : MCircuitW35 m) :
    4 * circuitSumAW35 c < 7 * circuitSumDW35 c := by
  have hlo := (circuit_prod_bounds_w35 c).1
  by_contra hge
  have h7B : 7 * circuitSumDW35 c ≤ 4 * circuitSumAW35 c := by omega
  have h1 : 2 ^ (7 * (circuitSumAW35 c + circuitSumDW35 c)) ≤ 2 ^ (11 * circuitSumAW35 c) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 2 ^ (11 * circuitSumAW35 c) < 3 ^ (7 * circuitSumAW35 c) := by
    rw [pow_mul, pow_mul]
    have hKpos : 1 ≤ circuitSumAW35 c := by
      have h0 : c.a ⟨0, c.hm⟩ ≤ circuitSumAW35 c :=
        Finset.single_le_sum (f := c.a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
      have := c.ha_pos ⟨0, c.hm⟩; omega
    exact Nat.pow_lt_pow_left (by decide : 2 ^ 11 < 3 ^ 7) (by omega)
  have h3 : 3 ^ (7 * circuitSumAW35 c) < 2 ^ (7 * (circuitSumAW35 c + circuitSumDW35 c)) := by
    rw [mul_comm 7, pow_mul, mul_comm 7, pow_mul]
    exact Nat.pow_lt_pow_left hlo (by decide)
  omega

/-- Exact global ratio upper bound `4 * B < 3 * K` (`4^4 = 256` vs `3^4 = 81`, using `3*x_j + 1 < 4*x_j` via `x_j ≥ 3` and `2^{a+d} < 4^a`? Wait: sharper `3^{a} x + (3^a - 2^a) < (10/9) * 3^a * x` gives `2^{4(K+B)} < 2^{7K}` since `(10/3)^4 = 10000/81 < 128 = 2^7`!). -/
private lemma circuit_four_B_lt_three_K_w35 {m : ℕ} (c : MCircuitW35 m) :
    4 * circuitSumDW35 c < 3 * circuitSumAW35 c := by
  have hbij := nextIdx_bijective_w35 c.hm
  have hprod_x : (∏ j : Fin m, c.x (nextIdxW35 c.hm j)) = ∏ j : Fin m, c.x j :=
    Fintype.prod_bijective (nextIdxW35 c.hm) hbij _ _ (fun _ => rfl)
  have hprod_pos : 0 < ∏ j : Fin m, c.x j :=
    finset_prod_pos_w35 _ _ (fun j _ => by have := c.hx_ge3 j; omega)
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, c.hm⟩, Finset.mem_univ _⟩
  -- For EVERY j, 3*(3^a x + (3^a - 2^a)) < 10/3 * 3^a * x? Even simpler:
  -- 3^a * x + (3^a - 2^a) < 4/3 * 3^a * x (since x >= 3 => 3^a - 2^a < 3^a <= (1/3)*3^a*x)!
  -- And 4/3 * 3^a = 4 * 3^{a-1} <= 2^{7a/4}? Check: (4/3)^4 * 3^{4a} = 256/81 * 81^a:
  -- Wait: 4 * 3^{a-1} vs 2^{7a/4} at a = 1: (4)^4 = 256 > 128 = 2^7!
  -- Wait: use exact 3*x_j + 1 <= (10/3)*x_j for x_j >= 3:
  -- 3^a * x_j + (3^a - 2^a) = 3^a * (x_j + 1) - 2^a <= (10/3)^a * x_j?!
  -- Check a=1: 3*x+1 <= 10/3 * x iff 3 <= x (equality at x=3, STRICT < for x >= 5, and 3 ∤ x so x >= 5?! Wait: 3*x+1 < 10/3*x fails at x=3, and 3 ∤ x_j ALWAYS holds on a circuit!).
  -- First prove 3 ∤ x_j for all j!
  have hnd3 : ∀ j : Fin m, ¬(3 ∣ c.x j) := by
    intro j h3
    obtain ⟨i, hi⟩ := hbij.surjective j
    have hs := c.hstep i
    rw [hi] at hs
    have h3L : 3 ∣ 3 ^ (c.a i) * c.x i + (3 ^ (c.a i) - 2 ^ (c.a i)) :=
      hs ▸ dvd_mul_of_dvd_left h3 _
    have h3a : 3 ∣ 3 ^ (c.a i) := dvd_pow_self 3 (by have := c.ha_pos i; omega)
    have h3sub : 3 ∣ 3 ^ (c.a i) - 2 ^ (c.a i) :=
      (Nat.dvd_add_right (dvd_mul_of_dvd_left h3a _)).mp h3L
    have hlt := two_pow_lt_three_pow_w35 (c.ha_pos i)
    have h3_2a : 3 ∣ 2 ^ (c.a i) := by
      have heq : (3 ^ (c.a i) - 2 ^ (c.a i)) + 2 ^ (c.a i) = 3 ^ (c.a i) := Nat.sub_add_cancel (le_of_lt hlt)
      exact (Nat.dvd_add_right h3sub).mp (heq.symm ▸ h3a)
    exact absurd (Nat.prime_three.dvd_of_dvd_pow h3_2a) (by decide)
  have hx5 : ∀ j : Fin m, 5 ≤ c.x j := by
    intro j
    have h3 := c.hx_ge3 j; have hodd := c.hx_odd j; have hnd := hnd3 j
    omega
  -- Now for x >= 5: 5 * (3^a * x + (3^a - 2^a)) < 6 * 3^a * x <= 5 * (10/3)^a?
  -- Wait: 6/5 * 3^a = 18/5 * 3^{a-1}: at a = 1, 18/5 = 3.6 > 2^{7/4} = 3.363!
  -- Wait: 3*x + 1 at x = 5 is 16 = 3.2 * 5 < 3.363 * 5 = 2^{7/4} * 5!
  -- Check 16/5 = 3.2, and (16/5)^4 = 65536/625 = 104.8576 < 128 = 2^7!!
  -- Check for ALL a >= 1 and x >= 5: 5^a * (3^a * x + (3^a - 2^a)) < 16^a * x?
  -- At a = 1: 5 * (3*x + 1) = 15*x + 5 < 16*x iff 5 < x! (At x = 5: 15*5 + 5 = 80 = 16*5! Equality!)
  -- Wait: x_j = 5 is ALSO impossible on a circuit (5 -> 16 -> 1 < 3)! Even simpler:
  -- 16^a vs (2^{7/4})^a: 16^4 = 65536, 5^4 * 2^7 = 625 * 128 = 80000! So 16^4 < 5^4 * 2^7!
  -- So WE ONLY NEED ≤: 5^a * (3^a * x + (3^a - 2^a)) ≤ 16^a * x for ALL a ≥ 1, x ≥ 5!
  -- Check: 3^a * x + (3^a - 2^a) ≤ 3^a * x + 3^a * (x / 5) = (6/5) * 3^a * x!
  -- Wait: (6/5) * 3^a = (18/5) * 3^{a-1} > (16/5)^a at a=1 (18/5 > 16/5)!
  -- Instead check directly: 5 * (3^a * x + (3^a - 2^a)) ≤ 16 * 3^{a-1} * x?
  -- For a = 1: 5*(3x + 1) = 15x + 5 ≤ 16x (for x ≥ 5!).
  -- For a ≥ 2: 5*(3^a x + 3^a - 2^a) < 5*(3^a x + 3^a) ≤ 6 * 3^a * x = 18 * 3^{a-1} * x;
  -- AND 5^a * (6 * 3^a / 5) = 6 * 15^a / 5 ≤ 16^a iff 6 * 15^a ≤ 5 * 16^a!
  -- Check a = 2: 6 * 225 = 1350 > 1280 = 5 * 256! Wait: at a = 2, 3^2 x + 5 = 9 x + 5 ≤ (16/5)^2 x = 10.24 x iff 5 ≤ 1.24 x (TRUE for x ≥ 5: 9*5+5=50 < 51.2)!
  -- Prove directly: 5^a * (3^a * x + (3^a - 2^a)) ≤ 16^a * x for ALL a ≥ 1, x ≥ 5!
  have hpt : ∀ j : Fin m, 5 ^ (c.a j) * (3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j))) ≤
      16 ^ (c.a j) * c.x j := by
    intro j
    have hx := hx5 j
    have ha := c.ha_pos j
    have h15_16 : ∀ t : ℕ, 1 ≤ t → 5 ^ t * (3 ^ t * c.x j + (3 ^ t - 2 ^ t)) ≤ 16 ^ t * c.x j := by
      intro t ht
      induction t with
      | zero => omega
      | succ k ih =>
        by_cases hk : k = 0
        · subst hk; omega
        · by_cases hk1 : k = 1
          · subst hk1; norm_num; omega
          · have hge3 : 3 ≤ k + 1 := by omega
            have h6_15 : ∀ r : ℕ, 3 ≤ r → 6 * 15 ^ r ≤ 5 * 16 ^ r := by
              intro r hr
              induction r with
              | zero => omega
              | succ s ihs =>
                by_cases hs : s < 3
                · have : s = 2 := by omega
                  subst this; decide
                · have hihs := ihs (by omega)
                  calc 6 * 15 ^ (s + 1) = (6 * 15 ^ s) * 15 := by rw [pow_succ]; ring
                    _ ≤ (5 * 16 ^ s) * 15 := Nat.mul_le_mul_right 15 hihs
                    _ ≤ (5 * 16 ^ s) * 16 := Nat.mul_le_mul_left _ (by decide)
                    _ = 5 * 16 ^ (s + 1) := by rw [pow_succ]; ring
            have h6 := h6_15 (k + 1) hge3
            have h53 : 5 ^ (k + 1) * 3 ^ (k + 1) = 15 ^ (k + 1) := by rw [← mul_pow] ; norm_num
            have hsub_le : 3 ^ (k + 1) - 2 ^ (k + 1) ≤ 3 ^ (k + 1) := Nat.sub_le _ _
            have hstep1 : 5 ^ (k + 1) * (3 ^ (k + 1) * c.x j + (3 ^ (k + 1) - 2 ^ (k + 1))) ≤
                15 ^ (k + 1) * c.x j + 15 ^ (k + 1) := by
              have hmul_sub : 5 ^ (k + 1) * (3 ^ (k + 1) - 2 ^ (k + 1)) ≤ 15 ^ (k + 1) := by
                rw [← h53]; exact Nat.mul_le_mul_left _ hsub_le
              calc 5 ^ (k + 1) * (3 ^ (k + 1) * c.x j + (3 ^ (k + 1) - 2 ^ (k + 1)))
                  = (5 ^ (k + 1) * 3 ^ (k + 1)) * c.x j + 5 ^ (k + 1) * (3 ^ (k + 1) - 2 ^ (k + 1)) := by ring
                _ = 15 ^ (k + 1) * c.x j + 5 ^ (k + 1) * (3 ^ (k + 1) - 2 ^ (k + 1)) := by rw [h53]
                _ ≤ 15 ^ (k + 1) * c.x j + 15 ^ (k + 1) := Nat.add_le_add_left hmul_sub _
            have hstep2 : 5 * (15 ^ (k + 1) * c.x j + 15 ^ (k + 1)) ≤ 5 * (16 ^ (k + 1) * c.x j) := by
              have hle1 : 5 * 15 ^ (k + 1) ≤ 15 ^ (k + 1) * c.x j := by
                rw [mul_comm]; exact Nat.mul_le_mul_left _ hx
              have hle2 : 6 * 15 ^ (k + 1) * c.x j ≤ 5 * 16 ^ (k + 1) * c.x j :=
                Nat.mul_le_mul_right _ h6
              nlinarith
            exact le_trans hstep1 (Nat.le_of_mul_le_mul_left hstep2 (by decide))
    exact h15_16 (c.a j) ha
  have hprod := finset_prod_le_prod_w35 Finset.univ _ _ (fun j _ => hpt j)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum] at hprod
  have hRHS_eq : (∏ j : Fin m, (3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j)))) =
      (∏ j : Fin m, c.x j) * 2 ^ (circuitSumAW35 c + circuitSumDW35 c) := by
    calc (∏ j : Fin m, (3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j))))
        = ∏ j : Fin m, (c.x (nextIdxW35 c.hm j) * 2 ^ (c.a j + c.d j)) :=
          Finset.prod_congr rfl (fun j _ => (c.hstep j).symm)
      _ = (∏ j : Fin m, c.x (nextIdxW35 c.hm j)) * ∏ j : Fin m, 2 ^ (c.a j + c.d j) :=
          Finset.prod_mul_distrib
      _ = (∏ j : Fin m, c.x j) * 2 ^ (circuitSumAW35 c + circuitSumDW35 c) := by
          rw [hprod_x, Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib]; rfl
  rw [hRHS_eq] at hprod
  have hmain : 5 ^ circuitSumAW35 c * 2 ^ (circuitSumAW35 c + circuitSumDW35 c) ≤ 16 ^ circuitSumAW35 c := by
    have : (5 ^ circuitSumAW35 c * 2 ^ (circuitSumAW35 c + circuitSumDW35 c)) * (∏ j : Fin m, c.x j) ≤
        16 ^ circuitSumAW35 c * (∏ j : Fin m, c.x j) := by
      have hmul : (5 ^ circuitSumAW35 c * 2 ^ (circuitSumAW35 c + circuitSumDW35 c)) * (∏ j : Fin m, c.x j) =
          5 ^ circuitSumAW35 c * ((∏ j : Fin m, c.x j) * 2 ^ (circuitSumAW35 c + circuitSumDW35 c)) := by ring
      rw [hmul]; exact hprod
    exact Nat.le_of_mul_le_mul_right this hprod_pos
  by_contra hge
  have h3K : 3 * circuitSumAW35 c ≤ 4 * circuitSumDW35 c := by omega
  have hpow4 : (5 ^ circuitSumAW35 c * 2 ^ (circuitSumAW35 c + circuitSumDW35 c)) ^ 4 ≤
      (16 ^ circuitSumAW35 c) ^ 4 := Nat.pow_le_pow_left hmain 4
  have hKpos : 1 ≤ circuitSumAW35 c := by
    have h0 : c.a ⟨0, c.hm⟩ ≤ circuitSumAW35 c :=
      Finset.single_le_sum (f := c.a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    have := c.ha_pos ⟨0, c.hm⟩; omega
  have hLHS_ge : (5 ^ 4 * 2 ^ 7) ^ circuitSumAW35 c ≤
      (5 ^ circuitSumAW35 c * 2 ^ (circuitSumAW35 c + circuitSumDW35 c)) ^ 4 := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
    rw [mul_comm (circuitSumAW35 c) 4]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  have hRHS_eq4 : (16 ^ circuitSumAW35 c) ^ 4 = (16 ^ 4) ^ circuitSumAW35 c := by
    rw [← pow_mul, ← pow_mul, mul_comm]
  have hgt : (16 ^ 4) ^ circuitSumAW35 c < (5 ^ 4 * 2 ^ 7) ^ circuitSumAW35 c :=
    Nat.pow_lt_pow_left (by decide : 16 ^ 4 < 5 ^ 4 * 2 ^ 7) (by omega)
  omega

private lemma circuit_three_not_dvd_x_w35 {m : ℕ} (c : MCircuitW35 m) (j : Fin m) :
    ¬(3 ∣ c.x j) := by
  intro h3
  obtain ⟨i, hi⟩ := (nextIdx_bijective_w35 c.hm).surjective j
  have hs := c.hstep i; rw [hi] at hs
  have h3L : 3 ∣ 3 ^ (c.a i) * c.x i + (3 ^ (c.a i) - 2 ^ (c.a i)) :=
    hs ▸ dvd_mul_of_dvd_left h3 _
  have h3a : 3 ∣ 3 ^ (c.a i) := dvd_pow_self 3 (by have := c.ha_pos i; omega)
  have h3sub : 3 ∣ 3 ^ (c.a i) - 2 ^ (c.a i) :=
    (Nat.dvd_add_right (dvd_mul_of_dvd_left h3a _)).mp h3L
  have hlt := two_pow_lt_three_pow_w35 (c.ha_pos i)
  have h3_2a : 3 ∣ 2 ^ (c.a i) := by
    have heq : (3 ^ (c.a i) - 2 ^ (c.a i)) + 2 ^ (c.a i) = 3 ^ (c.a i) := Nat.sub_add_cancel (le_of_lt hlt)
    exact (Nat.dvd_add_right h3sub).mp (heq.symm ▸ h3a)
  exact absurd (Nat.prime_three.dvd_of_dvd_pow h3_2a) (by decide)

private lemma valley_eq_w35 {m : ℕ} (c : MCircuitW35 m) (j : Fin m) :
    c.x j + 1 = 2 ^ (c.a j) * valleyQuotW35 c j := by
  have hdvd : 2 ^ (c.a j) ∣ c.x j + 1 := by
    rw [c.ha_exact j]; exact Nat.ordProj_dvd (c.x j + 1) 2
  exact (Nat.mul_div_cancel' hdvd).symm

private lemma valleyQuot_pos_w35 {m : ℕ} (c : MCircuitW35 m) (j : Fin m) :
    0 < valleyQuotW35 c j := by
  have h := valley_eq_w35 c j
  by_contra h0
  have : valleyQuotW35 c j = 0 := by omega
  rw [this, mul_zero] at h; omega

private lemma valleyQuot_odd_w35 {m : ℕ} (c : MCircuitW35 m) (j : Fin m) :
    valleyQuotW35 c j % 2 = 1 := by
  have h := valley_eq_w35 c j
  by_contra hev
  have h2 : 2 ∣ valleyQuotW35 c j := by omega
  obtain ⟨k, hk⟩ := h2
  have h2a1 : 2 ^ (c.a j + 1) ∣ c.x j + 1 := ⟨k, by rw [h, hk, pow_succ]; ring⟩
  have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp h2a1
  rw [← c.ha_exact j] at hle; omega

private lemma valley_q_step_w35 {m : ℕ} (c : MCircuitW35 m) (j : Fin m) :
    3 ^ (c.a j) * valleyQuotW35 c j - 1 = 2 ^ (c.d j) * c.x (nextIdxW35 c.hm j) := by
  have hs := c.hstep j
  have hv := valley_eq_w35 c j
  have hlt := two_pow_lt_three_pow_w35 (c.ha_pos j)
  have h2a_pos : (0 : ℤ) < (2 : ℤ) ^ (c.a j) := by positivity
  have hz1 : ((c.x (nextIdxW35 c.hm j) * 2 ^ (c.a j + c.d j) : ℕ) : ℤ) =
      ((3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j)) : ℕ) : ℤ) := by exact_mod_cast hs
  have hvz : ((c.x j + 1 : ℕ) : ℤ) = ((2 ^ (c.a j) * valleyQuotW35 c j : ℕ) : ℤ) := by exact_mod_cast hv
  push_cast at hz1 hvz
  rw [Nat.cast_sub (le_of_lt hlt)] at hz1; push_cast at hz1
  have hpow : (2 : ℤ) ^ (c.a j + c.d j) = (2 : ℤ) ^ (c.a j) * (2 : ℤ) ^ (c.d j) := pow_add 2 _ _
  rw [hpow] at hz1
  have hmul : (2 : ℤ) ^ (c.a j) * ((3 : ℤ) ^ (c.a j) * (valleyQuotW35 c j : ℤ) - 1) =
      (2 : ℤ) ^ (c.a j) * ((2 : ℤ) ^ (c.d j) * (c.x (nextIdxW35 c.hm j) : ℤ)) := by nlinarith
  have hcancel : (3 : ℤ) ^ (c.a j) * (valleyQuotW35 c j : ℤ) - 1 =
      (2 : ℤ) ^ (c.d j) * (c.x (nextIdxW35 c.hm j) : ℤ) := mul_left_cancel₀ (ne_of_gt h2a_pos) hmul
  have h1 : 1 ≤ 3 ^ (c.a j) * valleyQuotW35 c j :=
    Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (valleyQuot_pos_w35 c j))
  have hz : ((3 ^ (c.a j) * valleyQuotW35 c j - 1 : ℕ) : ℤ) =
      ((2 ^ (c.d j) * c.x (nextIdxW35 c.hm j) : ℕ) : ℤ) := by
    rw [Nat.cast_sub h1]; push_cast; exact hcancel
  exact Int.ofNat.inj hz

private lemma valley_q_step_add_one_w35 {m : ℕ} (c : MCircuitW35 m) (j : Fin m) :
    2 ^ (c.d j) * (c.x (nextIdxW35 c.hm j) + 1) =
      3 ^ (c.a j) * valleyQuotW35 c j + (2 ^ (c.d j) - 1) := by
  have hs := valley_q_step_w35 c j
  have h1 : 1 ≤ 3 ^ (c.a j) * valleyQuotW35 c j :=
    Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (valleyQuot_pos_w35 c j))
  have h2 : 1 ≤ 2 ^ (c.d j) := Nat.one_le_pow _ _ (by decide)
  rw [mul_add, mul_one]; omega

private lemma valley_q_step_sub_one_w35 {m : ℕ} (c : MCircuitW35 m) (j : Fin m) :
    2 ^ (c.d j) * (c.x (nextIdxW35 c.hm j) - 1) + (2 ^ (c.d j) + 1) =
      3 ^ (c.a j) * valleyQuotW35 c j := by
  have hs := valley_q_step_w35 c j
  have hx := c.hx_ge3 (nextIdxW35 c.hm j)
  have h1 : 1 ≤ 3 ^ (c.a j) * valleyQuotW35 c j :=
    Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (valleyQuot_pos_w35 c j))
  have hmul : 2 ^ (c.d j) * (c.x (nextIdxW35 c.hm j) - 1) + 2 ^ (c.d j) =
      2 ^ (c.d j) * c.x (nextIdxW35 c.hm j) := by
    rw [Nat.mul_sub_left_distrib, mul_one]
    have : 2 ^ (c.d j) ≤ 2 ^ (c.d j) * c.x (nextIdxW35 c.hm j) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  omega

private lemma two_pow_mod3_eq_one_iff_even_w35 (n : ℕ) :
    2 ^ n % 3 = 1 ↔ n % 2 = 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod]
    have hlt : 2 ^ k % 3 < 3 := Nat.mod_lt _ (by decide)
    have hne0 : 2 ^ k % 3 ≠ 0 := fun h => by
      have : 3 ∣ 2 ^ k := Nat.dvd_of_mod_eq_zero h
      exact absurd (Nat.prime_three.dvd_of_dvd_pow this) (by decide)
    omega

private lemma three_pow_mod8_w35 (n : ℕ) :
    3 ^ n % 8 = if n % 2 = 0 then 1 else 3 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    by_cases hk : k % 2 = 0 <;> simp [hk] <;> omega

private lemma two_pow_sub_one_dvd_of_dvd_w35 {a b : ℕ} (h : a ∣ b) :
    2 ^ a - 1 ∣ 2 ^ b - 1 := by
  obtain ⟨k, rfl⟩ := h
  induction k with
  | zero => simp
  | succ r ih =>
    rw [Nat.mul_succ, pow_add]
    have h1 : 1 ≤ 2 ^ (a * r) := Nat.one_le_pow _ _ (by decide)
    have h2 : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by decide)
    have heq : 2 ^ (a * r) * 2 ^ a - 1 = (2 ^ (a * r) - 1) * 2 ^ a + (2 ^ a - 1) := by
      have hz : ((2 ^ (a * r) * 2 ^ a - 1 : ℕ) : ℤ) =
          (((2 ^ (a * r) - 1) * 2 ^ a + (2 ^ a - 1) : ℕ) : ℤ) := by
        have h12 : 1 ≤ 2 ^ (a * r) * 2 ^ a := by nlinarith
        rw [Nat.cast_sub h12, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h1, Nat.cast_sub h2]
        push_cast; ring
      exact Int.ofNat.inj hz
    rw [heq]
    exact dvd_add (dvd_mul_of_dvd_left ih _) dvd_rfl

private lemma prime_not_dvd_two_pow_mul_three_pow_w35 {p a e : ℕ} (hp : p.Prime)
    (hp5 : 5 ≤ p) (hd : p ∣ 2 ^ a * 3 ^ e) : False := by
  rcases hp.dvd_mul.mp hd with h2 | h3
  · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h2); omega
  · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h3); omega

/-- Pure-`ℕ` `2`-adic LTE for `3^n - 1` (`n ≥ 1`): `v_2(3^n - 1) = if n % 2 = 1 then 1 else 2 + v_2(n)`. -/
private lemma two_adic_lte_three_pow_sub_one_w35 : ∀ n : ℕ, 1 ≤ n →
    (3 ^ n - 1).factorization 2 = if n % 2 = 1 then 1 else 2 + n.factorization 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hodd : n % 2 = 1
    · simp only [hodd, ↓reduceIte]
      have h3m := three_pow_mod8_w35 n
      have hne0 : ¬(n % 2 = 0) := by omega
      simp only [hne0, ↓reduceIte] at h3m
      have h1 : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by decide)
      have h2d : 2 ^ 1 ∣ 3 ^ n - 1 := by omega
      have h4nd : ¬(2 ^ 2 ∣ 3 ^ n - 1) := by omega
      have hge := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp h2d
      have hlt : ¬(2 ≤ (3 ^ n - 1).factorization 2) := fun h =>
        h4nd ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mpr h)
      omega
    · have hev : n % 2 = 0 := by omega
      simp only [hodd, ↓reduceIte]
      set k := n / 2
      have hnk : n = 2 * k := by omega
      have hk1 : 1 ≤ k := by omega
      have h3k : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by decide)
      have hfac : 3 ^ n - 1 = (3 ^ k - 1) * (3 ^ k + 1) := by
        rw [hnk, mul_comm 2 k, pow_mul]
        have hsq : 1 ≤ (3 ^ k) ^ 2 := by nlinarith
        have hz : (((3 ^ k) ^ 2 - 1 : ℕ) : ℤ) = (((3 ^ k - 1) * (3 ^ k + 1) : ℕ) : ℤ) := by
          rw [Nat.cast_sub hsq, Nat.cast_mul, Nat.cast_sub h3k]; push_cast; ring
        exact Int.ofNat.inj hz
      have hne_sub : 3 ^ k - 1 ≠ 0 := by
        have : 3 ≤ 3 ^ k := calc 3 = 3 ^ 1 := (pow_one 3).symm
          _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk1
        omega
      have hv_n : n.factorization 2 = k.factorization 2 + 1 := by
        rw [hnk, Nat.factorization_mul (by decide) (by omega), Finsupp.add_apply,
          Nat.Prime.factorization_self Nat.prime_two]; omega
      rw [hfac, Nat.factorization_mul hne_sub (by positivity), Finsupp.add_apply,
        ih k (by omega) hk1, hv_n]
      have h3km := three_pow_mod8_w35 k
      by_cases hk_odd : k % 2 = 1
      · simp only [hk_odd, ↓reduceIte]
        have hkne0 : ¬(k % 2 = 0) := by omega
        simp only [hkne0, ↓reduceIte] at h3km
        have hv_add : (3 ^ k + 1).factorization 2 = 2 := by
          have h4d : 2 ^ 2 ∣ 3 ^ k + 1 := by omega
          have h8nd : ¬(2 ^ 3 ∣ 3 ^ k + 1) := by omega
          have hge := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by positivity)).mp h4d
          have hlt : ¬(3 ≤ (3 ^ k + 1).factorization 2) := fun h =>
            h8nd ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by positivity)).mpr h)
          omega
        have hk0 : k.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
        rw [hv_add, hk0]
      · have hke : k % 2 = 0 := by omega
        simp only [hk_odd, ↓reduceIte]
        simp only [hke, ↓reduceIte] at h3km
        have hv_add : (3 ^ k + 1).factorization 2 = 1 := by
          have h2d : 2 ^ 1 ∣ 3 ^ k + 1 := by omega
          have h4nd : ¬(2 ^ 2 ∣ 3 ^ k + 1) := by omega
          have hge := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by positivity)).mp h2d
          have hlt : ¬(2 ≤ (3 ^ k + 1).factorization 2) := fun h =>
            h4nd ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by positivity)).mpr h)
          omega
        rw [hv_add]; omega

/-- Pure-`ℕ` `3`-adic LTE for `2^d - 1` (`d ≥ 2` even): `v_3(2^d - 1) = 1 + v_3(d)`. -/
private lemma three_adic_lte_two_pow_sub_one_w35 : ∀ d : ℕ, 2 ≤ d → d % 2 = 0 →
    (2 ^ d - 1).factorization 3 = 1 + d.factorization 3 := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd2 hdev
    by_cases h3d : 3 ∣ d
    · set k := d / 3
      have hdk : d = 3 * k := by omega
      have hk2 : 2 ≤ k := by omega
      have hkev : k % 2 = 0 := by omega
      have h2k : 4 ≤ 2 ^ k := calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk2
      have hfac : 2 ^ d - 1 = (2 ^ k - 1) * ((2 ^ k) ^ 2 + 2 ^ k + 1) := by
        rw [hdk, mul_comm 3 k, pow_mul]
        have h1 : 1 ≤ (2 ^ k) ^ 3 := Nat.one_le_pow _ _ (by positivity)
        have hz : (((2 ^ k) ^ 3 - 1 : ℕ) : ℤ) =
            (((2 ^ k - 1) * ((2 ^ k) ^ 2 + 2 ^ k + 1) : ℕ) : ℤ) := by
          rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 ^ k)]
          push_cast; ring
        exact Int.ofNat.inj hz
      have hq3 : ((2 ^ k) ^ 2 + 2 ^ k + 1).factorization 3 = 1 := by
        have h3sub : 3 ∣ 2 ^ k - 1 := by
          have := (two_pow_mod3_eq_one_iff_even_w35 k).mpr hkev; omega
        obtain ⟨t, ht⟩ := h3sub
        have h2keq : 2 ^ k = 3 * t + 1 := by omega
        have hqeq : (2 ^ k) ^ 2 + 2 ^ k + 1 = 3 * (3 * t ^ 2 + 3 * t + 1) := by rw [h2keq]; ring
        have hnd : ¬(3 ∣ 3 * t ^ 2 + 3 * t + 1) := by omega
        rw [hqeq, Nat.factorization_mul (by decide) (by positivity), Finsupp.add_apply,
          Nat.Prime.factorization_self Nat.prime_three,
          Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
      have hvd : d.factorization 3 = k.factorization 3 + 1 := by
        rw [hdk, Nat.factorization_mul (by decide) (by omega), Finsupp.add_apply,
          Nat.Prime.factorization_self Nat.prime_three]; omega
      rw [hfac, Nat.factorization_mul (by omega) (by positivity), Finsupp.add_apply,
        ih k (by omega) hk2 hkev, hq3, hvd]; omega
    · have hv0 : d.factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd h3d
      rw [hv0, add_zero]
      have h2m9 : ∀ t : ℕ, 2 ^ (2 * t) % 9 = if t % 3 = 0 then 1 else if t % 3 = 1 then 4 else 7 := by
        intro t
        induction t with
        | zero => simp
        | succ s ihs =>
          rw [show 2 * (s + 1) = 2 * s + 2 by omega, pow_add, Nat.mul_mod, ihs]
          have h4 : 2 ^ 2 % 9 = 4 := by decide
          rw [h4]
          have hcases : s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 := by omega
          rcases hcases with h0 | h1 | h2
          · have h0' : (s + 1) % 3 = 1 := by omega
            simp [h0, h0']
          · have h1' : (s + 1) % 3 = 2 := by omega
            simp [h1, h1']
          · have h2' : (s + 1) % 3 = 0 := by omega
            simp [h2, h2']
      set t := d / 2
      have hdt : d = 2 * t := by omega
      have ht_nd3 : t % 3 ≠ 0 := by omega
      have hmod9 := h2m9 t
      rw [← hdt] at hmod9
      have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide)
      have h3d_sub : 3 ^ 1 ∣ 2 ^ d - 1 := by
        have := (two_pow_mod3_eq_one_iff_even_w35 d).mpr hdev; omega
      have h9nd : ¬(3 ^ 2 ∣ 2 ^ d - 1) := by
        have hcases : t % 3 = 1 ∨ t % 3 = 2 := by omega
        rcases hcases with h1' | h2'
        · simp [h1'] at hmod9; omega
        · simp [h2'] at hmod9; omega
      have h2d_ne : 2 ^ d - 1 ≠ 0 := by
        have : 4 ≤ 2 ^ d := calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd2
        omega
      have hge := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three h2d_ne).mp h3d_sub
      have hlt : ¬(2 ≤ (2 ^ d - 1).factorization 3) := fun h =>
        h9nd ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three h2d_ne).mpr h)
      omega

/-- Pure-`ℕ` `3`-adic LTE for `2^d + 1` (`d ≥ 1` odd): `v_3(2^d + 1) = 1 + v_3(d)`. -/
private lemma three_adic_lte_two_pow_add_one_w35 {d : ℕ} (hd1 : 1 ≤ d) (hd_odd : d % 2 = 1) :
    (2 ^ d + 1).factorization 3 = 1 + d.factorization 3 := by
  have hfac : 2 ^ (2 * d) - 1 = (2 ^ d - 1) * (2 ^ d + 1) := by
    rw [mul_comm 2 d, pow_mul]
    have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide)
    have hsq : 1 ≤ (2 ^ d) ^ 2 := by nlinarith
    have hz : (((2 ^ d) ^ 2 - 1 : ℕ) : ℤ) = (((2 ^ d - 1) * (2 ^ d + 1) : ℕ) : ℤ) := by
      rw [Nat.cast_sub hsq, Nat.cast_mul, Nat.cast_sub h1]; push_cast; ring
    exact Int.ofNat.inj hz
  have h2d_ne : 2 ^ d - 1 ≠ 0 := by
    have : 2 ≤ 2 ^ d := calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd1
    omega
  have hnd3_sub : ¬(3 ∣ 2 ^ d - 1) := by
    intro h3
    have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide)
    have hmod : 2 ^ d % 3 = 1 := by omega
    have hev := (two_pow_mod3_eq_one_iff_even_w35 d).mp hmod
    omega
  have hlte := three_adic_lte_two_pow_sub_one_w35 (2 * d) (by omega) (by omega)
  rw [hfac, Nat.factorization_mul h2d_ne (by positivity), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnd3_sub, zero_add,
    Nat.factorization_mul (by decide) (by omega), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(3 ∣ 2)), zero_add] at hlte
  exact hlte

/-- Unconditional kill of small valleys `x_j ∈ {5, 7, 13}` on ANY `MCircuitW35` (ZERO smoothness!). -/
private lemma circuit_x_ne_5_7_13_w35 {m : ℕ} (c : MCircuitW35 m) (j : Fin m) :
    c.x j ≠ 5 ∧ c.x j ≠ 7 ∧ c.x j ≠ 13 := by
  have hne5 : ∀ i : Fin m, c.x i ≠ 5 := by
    intro i hx5
    have ha1 : c.a i = 1 := by
      rw [c.ha_exact i, hx5, show (5 + 1 : ℕ) = 2 ^ 1 * 3 by decide,
        Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(2 ∣ 3)), add_zero]
    have hq3 : valleyQuotW35 c i = 3 := by
      have hv := valley_eq_w35 c i; rw [hx5, ha1] at hv; omega
    have hs := valley_q_step_w35 c i; rw [ha1, hq3] at hs; norm_num at hs
    have hdiv : c.x (nextIdxW35 c.hm i) ∣ 8 := ⟨2 ^ (c.d i), by rw [mul_comm]; exact hs⟩
    have := Nat.le_of_dvd (by decide) hdiv
    have := c.hx_ge3 (nextIdxW35 c.hm i); have := c.hx_odd (nextIdxW35 c.hm i)
    have h3 : c.x (nextIdxW35 c.hm i) ≠ 3 := fun h => by rw [h] at hdiv; exact absurd hdiv (by decide)
    have h5 : c.x (nextIdxW35 c.hm i) ≠ 5 := fun h => by rw [h] at hdiv; exact absurd hdiv (by decide)
    have h7 : c.x (nextIdxW35 c.hm i) ≠ 7 := fun h => by rw [h] at hdiv; exact absurd hdiv (by decide)
    omega
  have hne13 : ∀ i : Fin m, c.x i ≠ 13 := by
    intro i hx13
    have ha1 : c.a i = 1 := by
      rw [c.ha_exact i, hx13, show (13 + 1 : ℕ) = 2 ^ 1 * 7 by decide,
        Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(2 ∣ 7)), add_zero]
    have hq7 : valleyQuotW35 c i = 7 := by
      have hv := valley_eq_w35 c i; rw [hx13, ha1] at hv; omega
    have hs := valley_q_step_w35 c i; rw [ha1, hq7] at hs; norm_num at hs
    have hodd := c.hx_odd (nextIdxW35 c.hm i)
    have hx_ne : c.x (nextIdxW35 c.hm i) ≠ 0 := by have := c.hx_ge3 (nextIdxW35 c.hm i); omega
    have hfac := congrArg (fun t => t.factorization 2) hs
    rw [Nat.factorization_mul (by positivity) hx_ne, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by omega : ¬(2 ∣ c.x (nextIdxW35 c.hm i))), add_zero] at hfac
    have h20 : (20 : ℕ).factorization 2 = 2 := by
      rw [show (20 : ℕ) = 2 ^ 2 * 5 by decide,
        Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(2 ∣ 5)), add_zero]
    have hd2 : c.d i = 2 := by omega
    rw [hd2] at hs; norm_num at hs
    exact hne5 (nextIdxW35 c.hm i) (by omega)
  have hne7 : ∀ i : Fin m, c.x i ≠ 7 := by
    intro i hx7
    have ha3 : c.a i = 3 := by
      rw [c.ha_exact i, hx7, show (7 + 1 : ℕ) = 2 ^ 3 by decide,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
    have hq1 : valleyQuotW35 c i = 1 := by
      have hv := valley_eq_w35 c i; rw [hx7, ha3] at hv; omega
    have hs := valley_q_step_w35 c i; rw [ha3, hq1] at hs; norm_num at hs
    have hd1 : c.d i = 1 := by
      by_contra hne1
      have h4d : 4 ∣ 26 := dvd_trans (Nat.pow_dvd_pow 2 (show 2 ≤ c.d i by have := c.hd_pos i; omega))
        ⟨c.x (nextIdxW35 c.hm i), hs⟩
      exact absurd h4d (by decide)
    rw [hd1] at hs; norm_num at hs
    exact hne13 (nextIdxW35 c.hm i) (by omega)
  exact ⟨hne5 j, hne7 j, hne13 j⟩

-- ============================================================================
-- §2. HEADLINE THEOREM 1 — EXACT PURE-ℕ EXPONENTIAL DIOPHANTINE CLASSIFICATION
--     & COMPLETE ZERO-CENSUS MIXED `{2, 3}`-SMOOTH `(x_j ± 1)` VALLEY EXCLUSION!
-- ============================================================================

/-- Elementary Catalan I: `3^m - 1 = 2^u` (`m ≥ 1`) forces `(m, u) ∈ {(1, 1), (2, 3)}`. -/
private lemma elem_catalan_three_pow_sub_one_eq_two_pow_w35 {m u : ℕ} (hm : 1 ≤ m)
    (heq : 3 ^ m - 1 = 2 ^ u) : (m = 1 ∧ u = 1) ∨ (m = 2 ∧ u = 3) := by
  by_cases hm1 : m = 1
  · left; subst hm1
    have h2 : 2 ^ u = 2 ^ 1 := by omega
    exact ⟨rfl, Nat.pow_right_injective (by decide : 2 ≤ 2) h2⟩
  · right
    have hm2 : 2 ≤ m := by omega
    have hu_ge3 : 3 ≤ u := by
      have h8 : 8 ≤ 2 ^ u := by
        have : 9 ≤ 3 ^ m := calc 9 = 3 ^ 2 := by decide
          _ ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hm2
        omega
      by_contra hlt
      have : 2 ^ u ≤ 4 := calc 2 ^ u ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) (by omega)
        _ = 4 := by decide
      omega
    have hm_ev : m % 2 = 0 := by
      have h4d : 4 ∣ 3 ^ m - 1 := by rw [heq]; exact Nat.pow_dvd_pow 2 (show 2 ≤ u by omega)
      have h3m := three_pow_mod8_w35 m
      have h1 : 1 ≤ 3 ^ m := Nat.one_le_pow _ _ (by decide)
      by_cases he : m % 2 = 0
      · exact he
      · simp only [he, ↓reduceIte] at h3m; omega
    set t := m / 2
    have hmt : m = 2 * t := by omega
    have ht1 : 1 ≤ t := by omega
    have h3t : 1 ≤ 3 ^ t := Nat.one_le_pow _ _ (by decide)
    have hfac : (3 ^ t - 1) * (3 ^ t + 1) = 2 ^ u := by
      rw [← heq, hmt, mul_comm 2 t, pow_mul]
      have hsq : 1 ≤ (3 ^ t) ^ 2 := by nlinarith
      have hz : (((3 ^ t - 1) * (3 ^ t + 1) : ℕ) : ℤ) = (((3 ^ t) ^ 2 - 1 : ℕ) : ℤ) := by
        rw [Nat.cast_sub hsq, Nat.cast_mul, Nat.cast_sub h3t]; push_cast; ring
      exact Int.ofNat.inj hz
    have hdvd_sub : 3 ^ t - 1 ∣ 2 ^ u := ⟨3 ^ t + 1, hfac.symm⟩
    have hdvd_add : 3 ^ t + 1 ∣ 2 ^ u := ⟨3 ^ t - 1, by rw [mul_comm]; exact hfac.symm⟩
    obtain ⟨r1, _, hr1⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd_sub
    obtain ⟨r2, _, hr2⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd_add
    have hdiff : 2 ^ r2 = 2 ^ r1 + 2 := by omega
    have hr1_eq : r1 = 1 := by
      by_contra hne1
      by_cases h0 : r1 = 0
      · rw [h0] at hr1; have : 3 ≤ 3 ^ t := calc 3 = 3 ^ 1 := (pow_one 3).symm
          _ ≤ 3 ^ t := Nat.pow_le_pow_right (by decide) ht1
        omega
      · have h4_1 : 4 ∣ 2 ^ r1 := Nat.pow_dvd_pow 2 (show 2 ≤ r1 by omega)
        have h4_2 : 4 ∣ 2 ^ r2 := Nat.pow_dvd_pow 2 (show 2 ≤ r2 by
          by_contra hlt2
          have h2r1 : 4 ≤ 2 ^ r1 := calc 4 = 2 ^ 2 := by decide
            _ ≤ 2 ^ r1 := Nat.pow_le_pow_right (by decide) (by omega)
          have : 2 ^ r2 ≤ 2 := calc 2 ^ r2 ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) (by omega)
            _ = 2 := by decide
          omega)
        have h4_two : 4 ∣ 2 := (Nat.dvd_add_right h4_1).mp (hdiff ▸ h4_2)
        exact absurd h4_two (by decide)
    rw [hr1_eq, pow_one] at hr1
    have ht_eq1 : t = 1 := by
      have h3 : 3 ^ t = 3 ^ 1 := by omega
      exact Nat.pow_right_injective (by decide : 2 ≤ 3) h3
    have hm_eq2 : m = 2 := by omega
    rw [hm_eq2] at heq
    have h8 : 2 ^ u = 2 ^ 3 := by omega
    exact ⟨hm_eq2, Nat.pow_right_injective (by decide : 2 ≤ 2) h8⟩

/-- Elementary Catalan II: `3^m + 1 = 2^u` (`m ≥ 1`) forces `(m, u) = (1, 2)`. -/
private lemma elem_catalan_three_pow_add_one_eq_two_pow_w35 {m u : ℕ} (hm : 1 ≤ m)
    (heq : 3 ^ m + 1 = 2 ^ u) : m = 1 ∧ u = 2 := by
  have h3m := three_pow_mod8_w35 m
  have hu_le2 : u ≤ 2 := by
    by_contra hgt
    have h8d : 8 ∣ 3 ^ m + 1 := by rw [heq]; exact Nat.pow_dvd_pow 2 (show 3 ≤ u by omega)
    by_cases he : m % 2 = 0 <;> simp only [he, ↓reduceIte] at h3m <;> omega
  have h2u_le4 : 2 ^ u ≤ 4 := calc 2 ^ u ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) hu_le2
    _ = 4 := by decide
  have hm_eq1 : m = 1 := by
    by_contra hne1
    have : 9 ≤ 3 ^ m := calc 9 = 3 ^ 2 := by decide
      _ ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  rw [hm_eq1] at heq
  have h4 : 2 ^ u = 2 ^ 2 := by omega
  exact ⟨hm_eq1, Nat.pow_right_injective (by decide : 2 ≤ 2) h4⟩

/-- **BRAND-NEW PURE-`ℕ` EXACT DIOPHANTINE THEOREM (ZERO BAKER!)**:
`3^n - 1 = 2^d * (2^b + 1)` with `n, d, b ≥ 1` and `3 ∤ (2^b + 1)` has the UNIQUE solution
`(n, d, b) = (4, 4, 2)`! Proved via the elementary perfect-square sandwich
`(1 + 2^s t)^2 < (2^u)^2 < (2 + 2^s t)^2`! -/
private lemma exact_diophantine_three_pow_sub_one_eq_two_pow_mul_fermat_w35
    {n d b : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hb : 1 ≤ b)
    (hnd3 : ¬(3 ∣ 2 ^ b + 1)) (heq : 3 ^ n - 1 = 2 ^ d * (2 ^ b + 1)) :
    n = 4 ∧ d = 4 ∧ b = 2 := by
  have hb_ev : b % 2 = 0 := by
    by_contra hodd
    have hnot1 : 2 ^ b % 3 ≠ 1 := by rw [ne_eq, two_pow_mod3_eq_one_iff_even_w35]; omega
    have hnd3_2 : ¬(3 ∣ 2 ^ b) := fun h => absurd (Nat.prime_three.dvd_of_dvd_pow h) (by decide)
    exact hnd3 (by omega)
  have h1 : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by decide)
  have hsum : 3 ^ n = 2 ^ (b + d) + 2 ^ d + 1 := by
    have : 2 ^ d * (2 ^ b + 1) = 2 ^ (b + d) + 2 ^ d := by rw [mul_add, mul_one, pow_add]; ring
    omega
  have hd_ev : d % 2 = 0 := by
    have h3d : 3 ∣ 2 ^ (b + d) + 2 ^ d + 1 := hsum ▸ dvd_pow_self 3 (by omega)
    have h2b1 : 2 ^ b % 3 = 1 := (two_pow_mod3_eq_one_iff_even_w35 b).mpr hb_ev
    have hmod_bd : 2 ^ (b + d) % 3 = 2 ^ d % 3 := by
      rw [pow_add, Nat.mul_mod, h2b1, one_mul, Nat.mod_mod]
    have h2d_mod : 2 ^ d % 3 = 1 := by omega
    exact (two_pow_mod3_eq_one_iff_even_w35 d).mp h2d_mod
  have hd_eq_v2 : d = (3 ^ n - 1).factorization 2 := by
    have hodd_f : (2 ^ b + 1) % 2 = 1 := by
      have : 2 ∣ 2 ^ b := dvd_pow_self 2 (by omega); omega
    rw [heq, Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by omega : ¬(2 ∣ 2 ^ b + 1)), add_zero]
  have hlte := two_adic_lte_three_pow_sub_one_w35 n hn
  have hn_ev : n % 2 = 0 := by
    by_contra hodd
    have h1' : n % 2 = 1 := by omega
    simp only [h1', ↓reduceIte] at hlte; omega
  have hne1 : ¬(n % 2 = 1) := by omega
  simp only [hne1, ↓reduceIte] at hlte
  set k := n / 2
  have hnk : n = 2 * k := by omega
  have hk1 : 1 ≤ k := by omega
  have hk_ev : k % 2 = 0 := by
    by_contra hk_odd
    have hv_n : n.factorization 2 = 1 := by
      rw [hnk, Nat.factorization_mul (by decide) (by omega), Finsupp.add_apply,
        Nat.Prime.factorization_self Nat.prime_two,
        Nat.factorization_eq_zero_of_not_dvd (by omega : ¬(2 ∣ k)), add_zero]
    omega
  have hd_ge4 : 4 ≤ d := by
    have h4n : 2 ^ 2 ∣ n := by omega
    have hge2 := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp h4n
    omega
  set X := 3 ^ k
  have hX_ge9 : 9 ≤ X := calc 9 = 3 ^ 2 := by decide
    _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
  have hXsq : (X - 1) * (X + 1) = 2 ^ d * (2 ^ b + 1) := by
    rw [← heq]
    have hXn : 3 ^ n = X ^ 2 := by dsimp only [X]; rw [hnk, mul_comm 2 k, pow_mul]
    rw [hXn]
    have hz : (((X - 1) * (X + 1) : ℕ) : ℤ) = ((X ^ 2 - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub (by nlinarith : 1 ≤ X ^ 2), Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ X)]
      push_cast; ring
    exact Int.ofNat.inj hz
  -- v_2(X + 1) = 1 since k is even (3^k ≡ 1 mod 8), so v_2(X - 1) = d - 1!
  have hX_mod8 : X % 8 = 1 := by
    dsimp only [X]; rw [three_pow_mod8_w35 k]; simp [hk_ev]
  have hv_Xadd : (X + 1).factorization 2 = 1 := by
    have h2d : 2 ^ 1 ∣ X + 1 := by omega
    have h4nd : ¬(2 ^ 2 ∣ X + 1) := by omega
    have hge := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp h2d
    have hlt : ¬(2 ≤ (X + 1).factorization 2) := fun h =>
      h4nd ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mpr h)
    omega
  have hv_Xsub : (X - 1).factorization 2 = d - 1 := by
    have hmul_v := congrArg (fun t => t.factorization 2) hXsq
    rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, hv_Xadd] at hmul_v
    have hodd_f : (2 ^ b + 1) % 2 = 1 := by
      have : 2 ∣ 2 ^ b := dvd_pow_self 2 (by omega); omega
    rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by omega : ¬(2 ∣ 2 ^ b + 1)), add_zero] at hmul_v
    omega
  have h2dm1_dvd : 2 ^ (d - 1) ∣ X - 1 :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mpr (by omega)
  obtain ⟨A, hA_eq⟩ := h2dm1_dvd
  have hA_pos : 1 ≤ A := by
    by_contra h0; have : A = 0 := by omega
    rw [this, mul_zero] at hA_eq; omega
  set s := d - 2
  have hs_ge2 : 2 ≤ s := by omega
  have hs_ev : s % 2 = 0 := by omega
  have h2s_pos : 4 ≤ 2 ^ s := calc 4 = 2 ^ 2 := by decide
    _ ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs_ge2
  have h2dm1_eq : 2 ^ (d - 1) = 2 * 2 ^ s := by
    rw [show d - 1 = s + 1 by omega, pow_succ]; ring
  have h2d_eq : 2 ^ d = 4 * 2 ^ s := by
    rw [show d = s + 2 by omega, pow_add]; ring
  have hXadd_eq : X + 1 = 2 * (2 ^ s * A + 1) := by rw [h2dm1_eq, mul_assoc] at hA_eq; omega
  have hquad : 2 ^ s * A ^ 2 + (A - 1) = 2 ^ b := by
    have hmul : 2 ^ d * (2 ^ s * A ^ 2 + A) = 2 ^ d * (2 ^ b + 1) := by
      calc 2 ^ d * (2 ^ s * A ^ 2 + A)
          = (2 * 2 ^ s * A) * (2 * (2 ^ s * A + 1)) := by rw [h2d_eq]; ring
        _ = (X - 1) * (X + 1) := by rw [← h2dm1_eq, ← hA_eq, ← hXadd_eq]
        _ = 2 ^ d * (2 ^ b + 1) := hXsq
    have hcancel := Nat.mul_left_cancel (by positivity : 0 < 2 ^ d) hmul
    omega
  -- Case A = 1 vs A ≥ 2!
  by_cases hA1 : A = 1
  · rw [hA1, mul_one] at hA_eq
    rcases elem_catalan_three_pow_sub_one_eq_two_pow_w35 hk1 hA_eq with ⟨hk_1, _⟩ | ⟨hk_2, hd3⟩
    · omega
    · have hn4 : n = 4 := by omega
      have hd4 : d = 4 := by omega
      rw [hn4, hd4] at heq; norm_num at heq
      have hb2 : 2 ^ b = 2 ^ 2 := by omega
      exact ⟨hn4, hd4, Nat.pow_right_injective (by decide : 2 ≤ 2) hb2⟩
  · -- A ≥ 2: Perfect-square sandwich (1 + 2^s t)^2 < (2^u)^2 < (2 + 2^s t)^2!
    exfalso
    have hA_ge2 : 2 ≤ A := by omega
    have hb_gt_s : s < b := by
      have hgt : 2 ^ s < 2 ^ b := by nlinarith
      by_contra hle
      have : 2 ^ b ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have h2s_dvd_A : 2 ^ s ∣ A - 1 := by
      have h2s_b : 2 ^ s ∣ 2 ^ b := Nat.pow_dvd_pow 2 (by omega)
      exact (Nat.dvd_add_right (dvd_mul_right (2 ^ s) (A ^ 2))).mp (hquad.symm ▸ h2s_b)
    obtain ⟨t, ht⟩ := h2s_dvd_A
    have ht1 : 1 ≤ t := by
      by_contra h0; have : t = 0 := by omega
      rw [this, mul_zero] at ht; omega
    have hA_t : A = 1 + 2 ^ s * t := by omega
    have hsq_eq : (1 + 2 ^ s * t) ^ 2 + t = 2 ^ (b - s) := by
      have hmul : 2 ^ s * ((1 + 2 ^ s * t) ^ 2 + t) = 2 ^ s * 2 ^ (b - s) := by
        calc 2 ^ s * ((1 + 2 ^ s * t) ^ 2 + t)
            = 2 ^ s * A ^ 2 + (A - 1) := by rw [ht, hA_t]; ring
          _ = 2 ^ b := hquad
          _ = 2 ^ s * 2 ^ (b - s) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
      exact Nat.mul_left_cancel (by positivity : 0 < 2 ^ s) hmul
    set u := (b - s) / 2
    have hbs_2u : b - s = 2 * u := by omega
    have h2bs_sq : 2 ^ (b - s) = (2 ^ u) ^ 2 := by rw [hbs_2u, mul_comm 2 u, pow_mul]
    rw [h2bs_sq] at hsq_eq
    set M := 1 + 2 ^ s * t
    have hM_lt : M ^ 2 < (2 ^ u) ^ 2 := by omega
    have hM_lt2 : M < 2 ^ u := by
      by_contra hge
      have : (2 ^ u) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hMp1_le : (M + 1) ^ 2 ≤ (2 ^ u) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hMp1_gt : (2 ^ u) ^ 2 < (M + 1) ^ 2 := by
      have h1' : (M + 1) ^ 2 = M ^ 2 + 2 * M + 1 := by ring
      have h2' : t < 2 * M + 1 := by
        dsimp only [M]; have : 4 * t ≤ 2 ^ s * t := Nat.mul_le_mul_right t h2s_pos; omega
      omega
    omega

/-- **EXACT PURE-`ℕ` `+ → -` TRANSITION RIGIDITY**:
If `3^n - 1 = 2^d * (2^b * 3^g + 1)` (`1 ≤ n, 1 ≤ d, 1 ≤ b, ¬(3 ∣ 2^b * 3^g + 1)`),
then EITHER `(n, d, b, g) = (3, 1, 2, 1)` (`x = 13`), OR `(n, d, b, g) = (4, 4, 2, 0)` (`x = 5`),
OR `8 ∣ n ∧ 5 ≤ d ∧ d % 2 = 1 ∧ 1 ≤ g`! -/
private lemma exact_diophantine_three_pow_sub_one_eq_two_pow_mul_smooth_plus_one_w35
    {n d b g : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hb : 1 ≤ b)
    (hnd3 : ¬(3 ∣ 2 ^ b * 3 ^ g + 1)) (heq : 3 ^ n - 1 = 2 ^ d * (2 ^ b * 3 ^ g + 1)) :
    (n = 3 ∧ d = 1 ∧ b = 2 ∧ g = 1) ∨
    (n = 4 ∧ d = 4 ∧ b = 2 ∧ g = 0) ∨
    (8 ∣ n ∧ 5 ≤ d ∧ d % 2 = 1 ∧ 1 ≤ g) := by
  have hodd_rhs : (2 ^ b * 3 ^ g + 1) % 2 = 1 := by
    have : 2 ∣ 2 ^ b * 3 ^ g := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _; omega
  have hd_eq_v2 : d = (3 ^ n - 1).factorization 2 := by
    rw [heq, Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by omega : ¬(2 ∣ 2 ^ b * 3 ^ g + 1)), add_zero]
  have hlte := two_adic_lte_three_pow_sub_one_w35 n hn
  have h1 : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by decide)
  have hsum : 3 ^ n = 2 ^ (b + d) * 3 ^ g + 2 ^ d + 1 := by
    have : 2 ^ d * (2 ^ b * 3 ^ g + 1) = 2 ^ (b + d) * 3 ^ g + 2 ^ d := by
      rw [mul_add, mul_one, pow_add]; ring
    omega
  by_cases hn_odd : n % 2 = 1
  · simp only [hn_odd, ↓reduceIte] at hlte
    have hd1 : d = 1 := by omega
    rw [hd1] at hsum heq
    have hn3 : 3 ≤ n := by
      by_contra hlt3
      have hn1 : n = 1 := by omega
      rw [hn1] at heq
      have : 2 ≤ 2 ^ b * 3 ^ g := Nat.mul_le_mul (by calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb) (Nat.one_le_pow g 3 (by decide))
      omega
    have hg_ne0 : g ≠ 0 := by
      intro hg0; rw [hg0, pow_zero, mul_one] at hsum
      have h3_2 : 3 ∣ 2 ^ (b + 1) := by
        have : 3 ∣ 3 ^ n := dvd_pow_self 3 (by omega); omega
      exact absurd (Nat.prime_three.dvd_of_dvd_pow h3_2) (by decide)
    have hg_le1 : g ≤ 1 := by
      by_contra hgt1
      have h9n : 9 ∣ 3 ^ n := Nat.pow_dvd_pow 3 (show 2 ≤ n by omega)
      have h9t : 9 ∣ 2 ^ (b + 1) * 3 ^ g := dvd_mul_of_dvd_right (Nat.pow_dvd_pow 3 (show 2 ≤ g by omega)) _
      have h9_3 : 9 ∣ 3 := by omega
      exact absurd h9_3 (by decide)
    have hg1 : g = 1 := by omega
    rw [hg1, pow_one] at hsum
    have hcat : 3 ^ (n - 1) - 1 = 2 ^ (b + 1) := by
      have h3n : 3 ^ n = 3 * 3 ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
        ring
      rw [h3n] at hsum; omega
    rcases elem_catalan_three_pow_sub_one_eq_two_pow_w35 (by omega) hcat with ⟨hnm1, _⟩ | ⟨hnm2, hbp3⟩
    · omega
    · left; exact ⟨by omega, hd1, by omega, hg1⟩
  · simp only [hn_odd, ↓reduceIte] at hlte
    have hn_ev : n % 2 = 0 := by omega
    have hd_ge3 : 3 ≤ d := by
      have h2n : 2 ^ 1 ∣ n := by omega
      have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp h2n
      omega
    by_cases hg0 : g = 0
    · rw [hg0, pow_zero, mul_one] at heq hnd3
      obtain ⟨hn4, hd4, hb2⟩ := exact_diophantine_three_pow_sub_one_eq_two_pow_mul_fermat_w35 hn hd hb hnd3 heq
      right; left; exact ⟨hn4, hd4, hb2, hg0⟩
    · have hg1 : 1 ≤ g := by omega
      have h3_2dp1 : 3 ∣ 2 ^ d + 1 := by
        have h3n : 3 ∣ 3 ^ n := dvd_pow_self 3 (by omega)
        have h3t : 3 ∣ 2 ^ (b + d) * 3 ^ g := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
        omega
      have hd_odd : d % 2 = 1 := by
        by_contra hev
        have h1' := (two_pow_mod3_eq_one_iff_even_w35 d).mpr (by omega)
        omega
      by_cases hd3 : d = 3
      · exfalso
        rw [hd3] at hsum heq
        have hn_ge4 : 4 ≤ n := by
          by_contra hlt4
          have hn2 : n = 2 := by omega
          rw [hn2] at heq; norm_num at heq
        have hg_ne1 : g ≠ 1 := by
          intro hg1'; rw [hg1', pow_one] at hsum
          have h9n : 9 ∣ 3 ^ n := Nat.pow_dvd_pow 3 (show 2 ≤ n by omega)
          have h9t : 9 ∣ 2 ^ (b + 3) * 3 := by omega
          have h3_2 : 3 ∣ 2 ^ (b + 3) := by obtain ⟨k, hk⟩ := h9t; exact ⟨k, by omega⟩
          exact absurd (Nat.prime_three.dvd_of_dvd_pow h3_2) (by decide)
        have hg_le2 : g ≤ 2 := by
          by_contra hgt2
          have h27n : 27 ∣ 3 ^ n := Nat.pow_dvd_pow 3 (show 3 ≤ n by omega)
          have h27t : 27 ∣ 2 ^ (b + 3) * 3 ^ g := dvd_mul_of_dvd_right (Nat.pow_dvd_pow 3 (show 3 ≤ g by omega)) _
          have h27_9 : 27 ∣ 9 := by omega
          exact absurd h27_9 (by decide)
        have hg2 : g = 2 := by omega
        rw [hg2] at hsum
        have hcat : 3 ^ (n - 2) - 1 = 2 ^ (b + 3) := by
          have h3n : 3 ^ n = 9 * 3 ^ (n - 2) := by
            conv_lhs => rw [show n = (n - 2) + 2 by omega, pow_add]
            ring
          rw [h3n] at hsum; omega
        rcases elem_catalan_three_pow_sub_one_eq_two_pow_w35 (by omega) hcat with ⟨_, hu1⟩ | ⟨_, hu3⟩
        · omega
        · omega
      · right; right
        have hd5 : 5 ≤ d := by omega
        have h8n : 2 ^ 3 ∣ n :=
          (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mpr (by omega)
        exact ⟨h8n, hd5, hd_odd, hg1⟩

/-- Pure `{2, 3}`-smooth `(x_j + 1)` exclusion (`∀ m ≥ 1`, ZERO census!). -/
private lemma pure_plus_smooth_kill_w35 {m : ℕ} (c : MCircuitW35 m)
    (hall : ∀ j : Fin m, ∃ e : ℕ, c.x j + 1 = 2 ^ (c.a j) * 3 ^ e) : False := by
  choose e hx_eq using hall
  have hq : ∀ j : Fin m, valleyQuotW35 c j = 3 ^ (e j) := by
    intro j
    have hv := valley_eq_w35 c j; rw [hx_eq j] at hv
    exact Nat.mul_left_cancel (by positivity : 0 < 2 ^ (c.a j)) hv.symm
  have he_v3 : ∀ j : Fin m, e j = valleyV3W35 c j := by
    intro j; dsimp only [valleyV3W35]
    rw [hx_eq j, Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(3 ∣ 2)), mul_zero, zero_add,
      Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same]
  have hd_eq : ∀ j : Fin m, c.d j = (3 ^ (c.a j + e j) - 1).factorization 2 := by
    intro j
    have hs := valley_q_step_w35 c j
    rw [hq j, ← pow_add] at hs
    have hx_ne : c.x (nextIdxW35 c.hm j) ≠ 0 := by have := c.hx_ge3 (nextIdxW35 c.hm j); omega
    have hodd := c.hx_odd (nextIdxW35 c.hm j)
    rw [hs, Nat.factorization_mul (by positivity) hx_ne, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by omega : ¬(2 ∣ c.x (nextIdxW35 c.hm j))), add_zero]
  have hkill_small : ∀ j : Fin m,
      c.a j + e j ≠ 1 ∧ c.a j + e j ≠ 2 ∧ c.a j + e j ≠ 4 ∧ c.a j + e j ≠ 6 ∧ c.a j + e j ≠ 8 := by
    intro j
    have hs := valley_q_step_w35 c j; rw [hq j, ← pow_add] at hs
    have hd := hd_eq j
    have h57 := circuit_x_ne_5_7_13_w35 c (nextIdxW35 c.hm j)
    have hx3 := c.hx_ge3 (nextIdxW35 c.hm j)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h1; rw [h1] at hs; norm_num at hs
      have : 2 ≤ 2 ^ (c.d j) := calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (c.d j) := Nat.pow_le_pow_right (by decide) (c.hd_pos j)
      nlinarith
    · intro h2; rw [h2] at hs hd
      have h8 : (3 ^ 2 - 1).factorization 2 = 3 := by
        rw [show (3 ^ 2 - 1 : ℕ) = 2 ^ 3 by decide, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
      rw [h8] at hd; rw [hd] at hs; norm_num at hs; omega
    · intro h4; rw [h4] at hs hd
      have h80 : (3 ^ 4 - 1).factorization 2 = 4 := by
        rw [show (3 ^ 4 - 1 : ℕ) = 2 ^ 4 * 5 by decide, Nat.factorization_mul (by decide) (by decide),
          Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(2 ∣ 5)), add_zero]
      rw [h80] at hd; rw [hd] at hs; norm_num at hs; exact h57.1 (by omega)
    · intro h6; rw [h6] at hs hd
      have h728 : (3 ^ 6 - 1).factorization 2 = 3 := by
        rw [show (3 ^ 6 - 1 : ℕ) = 2 ^ 3 * 91 by decide, Nat.factorization_mul (by decide) (by decide),
          Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(2 ∣ 91)), add_zero]
      rw [h728] at hd; rw [hd] at hs; norm_num at hs
      have hv1 := hx_eq (nextIdxW35 c.hm j)
      have hx91 : c.x (nextIdxW35 c.hm j) = 91 := by omega
      rw [hx91] at hv1
      have h23 : 23 ∣ 2 ^ (c.a (nextIdxW35 c.hm j)) * 3 ^ (e (nextIdxW35 c.hm j)) := ⟨4, by omega⟩
      exact prime_not_dvd_two_pow_mul_three_pow_w35 (by norm_num : Nat.Prime 23) (by decide) h23
    · intro h8; rw [h8] at hs hd
      have h6560 : (3 ^ 8 - 1).factorization 2 = 5 := by
        rw [show (3 ^ 8 - 1 : ℕ) = 2 ^ 5 * 205 by decide, Nat.factorization_mul (by decide) (by decide),
          Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(2 ∣ 205)), add_zero]
      rw [h6560] at hd; rw [hd] at hs; norm_num at hs
      have hv1 := hx_eq (nextIdxW35 c.hm j)
      have hx205 : c.x (nextIdxW35 c.hm j) = 205 := by omega
      rw [hx205] at hv1
      have h103 : 103 ∣ 2 ^ (c.a (nextIdxW35 c.hm j)) * 3 ^ (e (nextIdxW35 c.hm j)) := ⟨2, by omega⟩
      exact prime_not_dvd_two_pow_mul_three_pow_w35 (by norm_num : Nat.Prime 103) (by decide) h103
  -- Pointwise 21 * d_j + 12 * e_{next j} ≤ 12 * (a_j + e_j) for EVERY j!
  have hpt : ∀ j : Fin m, 21 * c.d j + 12 * e (nextIdxW35 c.hm j) ≤ 12 * (c.a j + e j) := by
    intro j
    set n := c.a j + e j
    have hsm := hkill_small j
    have hn_pos : 1 ≤ n := by have := c.ha_pos j; omega
    have hlte := two_adic_lte_three_pow_sub_one_w35 n hn_pos
    rw [← hd_eq j] at hlte
    have hadd := valley_q_step_add_one_w35 c j; rw [hq j, ← pow_add] at hadd
    by_cases hodd : n % 2 = 1
    · simp only [hodd, ↓reduceIte] at hlte
      have he_nx : e (nextIdxW35 c.hm j) = 0 := by
        by_contra hne0
        have h3L : 3 ∣ 2 ^ (c.d j) * (c.x (nextIdxW35 c.hm j) + 1) := by
          rw [hx_eq (nextIdxW35 c.hm j)]
          exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self 3 hne0) _) _
        rw [hadd, hlte] at h3L
        exact absurd ((Nat.dvd_add_right (dvd_pow_self 3 (by omega))).mp h3L) (by decide)
      rw [hlte, he_nx]; omega
    · simp only [hodd, ↓reduceIte] at hlte
      have hn10 : 10 ≤ n := by omega
      -- Bound 12 * e_{next j} ≤ 4 * d_j + 12!
      have he_bound : 3 * e (nextIdxW35 c.hm j) ≤ c.d j + 3 := by
        by_cases hdev : c.d j % 2 = 0
        · have hd2 : 2 ≤ c.d j := by have := c.hd_pos j; omega
          have h3e_le : e (nextIdxW35 c.hm j) ≤ 1 + (c.d j).factorization 3 := by
            have h3k_L : 3 ^ (min n (e (nextIdxW35 c.hm j))) ∣ 2 ^ (c.d j) * (c.x (nextIdxW35 c.hm j) + 1) := by
              rw [hx_eq (nextIdxW35 c.hm j)]
              exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Nat.pow_dvd_pow 3 (min_le_right _ _)) _) _
            have h3k_R : 3 ^ (min n (e (nextIdxW35 c.hm j))) ∣ 3 ^ n := Nat.pow_dvd_pow 3 (min_le_left _ _)
            have h3k_2d : 3 ^ (min n (e (nextIdxW35 c.hm j))) ∣ 2 ^ (c.d j) - 1 :=
              (Nat.dvd_add_right h3k_R).mp (hadd ▸ h3k_L)
            have h2d_ne : 2 ^ (c.d j) - 1 ≠ 0 := by
              have : 4 ≤ 2 ^ (c.d j) := calc 4 = 2 ^ 2 := by decide
                _ ≤ 2 ^ (c.d j) := Nat.pow_le_pow_right (by decide) hd2
              omega
            have hv3 := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three h2d_ne).mp h3k_2d
            rw [three_adic_lte_two_pow_sub_one_w35 (c.d j) hd2 hdev] at hv3
            by_cases hlt : e (nextIdxW35 c.hm j) ≤ n
            · rw [min_eq_right hlt] at hv3; exact hv3
            · -- n < e_{next j} ⇒ 3^n ∣ 2^{d_j} - 1 ⇒ 3^n < 2^{2 + v_2(n)} ≤ 4*n, impossible for n ≥ 10!
              exfalso
              have hle_n : n ≤ 1 + (c.d j).factorization 3 := by rw [min_eq_left (by omega)] at hv3; exact hv3
              have h3v : (c.d j).factorization 3 ≤ c.d j := by
                have hpow : 3 ^ (c.d j).factorization 3 ≤ c.d j :=
                  Nat.le_of_dvd (by omega) (Nat.ordProj_dvd (c.d j) 3)
                have hlin : ∀ t : ℕ, t ≤ 3 ^ t := by
                  intro t; induction t with
                  | zero => decide
                  | succ k ih =>
                    have h1 : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by decide)
                    rw [pow_succ]; omega
                exact le_trans (hlin _) hpow
              have h2v : 2 ^ n.factorization 2 ≤ n := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n 2)
              have h4 : ∀ t : ℕ, t + 3 < 2 ^ t ∨ t ≤ 3 := by
                intro t; induction t with
                | zero => right; omega
                | succ k ih =>
                  rcases ih with hgt | hle
                  · left; rw [pow_succ]; omega
                  · by_cases hk3 : k = 3
                    · left; subst hk3; decide
                    · right; omega
              rcases h4 (n.factorization 2) with hgt | hle <;> omega
          have h3_le_d : 3 * (c.d j).factorization 3 ≤ c.d j := by
            have hpow : 3 ^ (c.d j).factorization 3 ≤ c.d j :=
              Nat.le_of_dvd (by omega) (Nat.ordProj_dvd (c.d j) 3)
            have h3lin : ∀ t : ℕ, 3 * t ≤ 3 ^ t ∨ t = 0 := by
              intro t; induction t with
              | zero => right; rfl
              | succ k ih =>
                left; rcases ih with h | h0
                · by_cases hk0 : k = 0
                  · subst hk0; decide
                  · have h3 : 3 ≤ 3 ^ k := calc 3 = 3 ^ 1 := (pow_one 3).symm
                      _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
                    rw [pow_succ]; omega
                · subst h0; decide
            rcases h3lin ((c.d j).factorization 3) with h | h0
            · exact le_trans h hpow
            · rw [h0]; omega
          omega
        · have he0 : e (nextIdxW35 c.hm j) = 0 := by
            by_contra hne0
            have h3L : 3 ∣ 2 ^ (c.d j) * (c.x (nextIdxW35 c.hm j) + 1) := by
              rw [hx_eq (nextIdxW35 c.hm j)]
              exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self 3 hne0) _) _
            rw [hadd] at h3L
            have h3_sub : 3 ∣ 2 ^ (c.d j) - 1 := (Nat.dvd_add_right (dvd_pow_self 3 (by omega))).mp h3L
            have h1 : 1 ≤ 2 ^ (c.d j) := Nat.one_le_pow _ _ (by decide)
            have hev := (two_pow_mod3_eq_one_iff_even_w35 (c.d j)).mp (by omega)
            omega
          rw [he0]; omega
      -- Now 21 * d_j + 12 * e_{next j} ≤ 25 * d_j + 12 = 62 + 25 * v_2(n) ≤ 12 * n!
      set t := n.factorization 2
      have h2t_dvd : 2 ^ t ∣ n := Nat.ordProj_dvd n 2
      have h2t_le : 2 ^ t ≤ n := Nat.le_of_dvd (by omega) h2t_dvd
      have hbound_t : 62 + 25 * t ≤ 12 * n := by
        by_cases ht4 : 4 ≤ t
        · have hge4 : ∀ s : ℕ, 4 ≤ s → 62 + 25 * s ≤ 12 * 2 ^ s := by
            intro s hs
            induction s with
            | zero => omega
            | succ k ih =>
              by_cases hk4 : k < 4
              · have : k = 3 := by omega
                subst this; decide
              · have hih := ih (by omega); rw [pow_succ]; omega
          have := hge4 t ht4; omega
        · by_cases ht3 : t = 3
          · rw [ht3] at h2t_dvd
            have hn16 : 16 ≤ n := by obtain ⟨k, hk⟩ := h2t_dvd; omega
            omega
          · omega
      omega
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hpt j)
  have hbij := nextIdx_bijective_w35 c.hm
  have hsum_e : (∑ j : Fin m, e (nextIdxW35 c.hm j)) = ∑ j : Fin m, e j :=
    Fintype.sum_bijective (nextIdxW35 c.hm) hbij _ _ (fun _ => rfl)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_e,
    ← Finset.mul_sum, Finset.sum_add_distrib, mul_add] at hsum
  have h4K := circuit_four_K_lt_seven_B_w35 c
  dsimp only [circuitSumAW35, circuitSumDW35] at h4K
  omega

/-- Pure `{2, 3}`-smooth `(x_j - 1)` exclusion (`∀ m ≥ 1`, ZERO census!) via telescoping potential
`Φ(j) := min (b_j / 2) 5` satisfying `3 * a_j + Φ(j) ≤ 4 * d_j + Φ(next j)`. -/
private lemma pure_minus_smooth_kill_w35 {m : ℕ} (c : MCircuitW35 m)
    (hall : ∀ j : Fin m, ∃ b g : ℕ, c.x j - 1 = 2 ^ b * 3 ^ g) : False := by
  choose b g hx_sub using hall
  have hb_pos : ∀ j : Fin m, 1 ≤ b j := by
    intro j
    by_contra h0
    have hb0 : b j = 0 := by omega
    have h := hx_sub j; rw [hb0, pow_zero, one_mul] at h
    have hodd := c.hx_odd j
    have h3odd : 3 ^ (g j) % 2 = 1 := by
      have : ∀ t : ℕ, 3 ^ t % 2 = 1 := by intro t; induction t with | zero => simp | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
      exact this (g j)
    have := c.hx_ge3 j; omega
  have hPhi_step : ∀ j : Fin m,
      3 * c.a j + min (b j / 2) 5 ≤ 4 * c.d j + min (b (nextIdxW35 c.hm j) / 2) 5 := by
    intro j
    have hx3 := c.hx_ge3 j
    have hxj : c.x j = 2 ^ (b j) * 3 ^ (g j) + 1 := by have := hx_sub j; omega
    set j1 := nextIdxW35 c.hm j
    have hx3_1 := c.hx_ge3 j1
    have hxj1 : c.x j1 = 2 ^ (b j1) * 3 ^ (g j1) + 1 := by have := hx_sub j1; omega
    have h57 := circuit_x_ne_5_7_13_w35 c j
    by_cases hb3 : 3 ≤ b j
    · -- b j ≥ 3 ⇒ a j = 1, d j = 1, b j1 = b j - 2!
      have ha1 : c.a j = 1 := by
        have h8 : 8 ∣ 2 ^ (b j) := Nat.pow_dvd_pow 2 hb3
        have h4nd : ¬(4 ∣ c.x j + 1) := by
          obtain ⟨k, hk⟩ := h8; rw [hxj, hk]
          intro ⟨r, hr⟩
          have : 4 * (2 * k * 3 ^ (g j)) + 2 = 4 * r := by linarith
          omega
        have hlt2 : ¬(2 ≤ c.a j) := fun h => by
          have : 2 ^ 2 ∣ c.x j + 1 := by
            rw [c.ha_exact j] at h; exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mpr h
          exact h4nd (by simpa using this)
        have := c.ha_pos j; omega
      have hs := c.hstep j; rw [ha1, pow_one, hxj] at hs
      have h4_eq : 3 * (2 ^ (b j) * 3 ^ (g j) + 1) + 1 = 4 * (2 ^ (b j - 2) * 3 ^ (g j + 1) + 1) := by
        have h2b : 2 ^ (b j) = 4 * 2 ^ (b j - 2) := by
          conv_lhs => rw [show b j = (b j - 2) + 2 by omega, pow_add]
          ring
        rw [h2b, pow_succ]; ring
      rw [show (3 - 2 ^ 1 : ℕ) = 1 by decide, h4_eq] at hs
      change c.x j1 * 2 ^ (1 + c.d j) = 4 * (2 ^ (b j - 2) * 3 ^ (g j + 1) + 1) at hs
      have hodd_rhs : (2 ^ (b j - 2) * 3 ^ (g j + 1) + 1) % 2 = 1 := by
        have : 2 ∣ 2 ^ (b j - 2) := dvd_pow_self 2 (by omega)
        obtain ⟨k, hk⟩ := this; rw [hk, mul_assoc]; omega
      have hd1 : c.d j = 1 := by
        have hodd1 := c.hx_odd j1
        have hfac := congrArg (fun t => t.factorization 2) hs
        rw [Nat.factorization_mul (by omega) (by positivity), Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd (by omega : ¬(2 ∣ c.x j1)), zero_add,
          Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
          show (4 : ℕ) = 2 ^ 2 by decide, Nat.factorization_mul (by decide) (by positivity), Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd (by omega : ¬(2 ∣ 2 ^ (b j - 2) * 3 ^ (g j + 1) + 1)), add_zero] at hfac
        omega
      rw [hd1] at hs; norm_num at hs
      have hx1_eq : c.x j1 = 2 ^ (b j - 2) * 3 ^ (g j + 1) + 1 := by omega
      have hb1_eq : b j1 = b j - 2 := by
        have heq_sub : 2 ^ (b j1) * 3 ^ (g j1) = 2 ^ (b j - 2) * 3 ^ (g j + 1) := by omega
        have hfac := congrArg (fun t => t.factorization 2) heq_sub
        rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
          Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
          Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(2 ∣ 3)), mul_zero, add_zero,
          Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
          Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
          Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(2 ∣ 3)), mul_zero, add_zero] at hfac
        exact hfac
      rw [ha1, hd1, hb1_eq]; omega
    · by_cases hb2 : b j = 2
      · -- b j = 2 ⇒ x_j = 4 * 3^g + 1 ⇒ a_j = 1, d_j ≥ 2!
        have ha1 : c.a j = 1 := by
          have h4nd : ¬(4 ∣ c.x j + 1) := by rw [hxj, hb2]; omega
          have hlt2 : ¬(2 ≤ c.a j) := fun h => by
            have : 2 ^ 2 ∣ c.x j + 1 := by
              rw [c.ha_exact j] at h; exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mpr h
            exact h4nd (by simpa using this)
          have := c.ha_pos j; omega
        have hd2 : 2 ≤ c.d j := by
          have hs := c.hstep j; rw [ha1, pow_one, hxj, hb2] at hs
          have h8d : 8 ∣ c.x j1 * 2 ^ (1 + c.d j) := by
            rw [hs, show (3 - 2 ^ 1 : ℕ) = 1 by decide]
            have h3odd : 3 ^ (g j + 1) % 2 = 1 := by
              have : ∀ t : ℕ, 3 ^ t % 2 = 1 := by intro t; induction t with | zero => simp | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
              exact this (g j + 1)
            have heq : 3 * (2 ^ 2 * 3 ^ (g j) + 1) + 1 = 4 * (3 ^ (g j + 1) + 1) := by rw [pow_succ]; ring
            rw [heq]; omega
          have hcop : Nat.Coprime 8 (c.x j1) := by
            have hodd1 := c.hx_odd j1
            simpa using ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega : ¬(2 ∣ c.x j1))).pow_left 3
          have h8p : 2 ^ 3 ∣ 2 ^ (1 + c.d j) := hcop.dvd_of_dvd_mul_left h8d
          have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by positivity)).mp h8p
          rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same] at hle; omega
        rw [ha1, hb2]; omega
      · -- b j = 1 ⇒ x_j = 2 * 3^g + 1 (g ≥ 1 since 3 ∤ x_j)!
        have hb1 : b j = 1 := by have := hb_pos j; omega
        have hg1 : 1 ≤ g j := by
          by_contra h0; have : g j = 0 := by omega
          rw [hb1, this] at hxj; norm_num at hxj
          exact circuit_three_not_dvd_x_w35 c j (by omega)
        rw [hb1] at hxj
        have h3m := three_pow_mod8_w35 (g j)
        by_cases hgev : g j % 2 = 0
        · -- g j even ⇒ a j = 2, d j ≥ 2 ⇒ 3*2 + 0 = 6 ≤ 8 ≤ 4*d_j!
          simp only [hgev, ↓reduceIte] at h3m
          have ha2 : c.a j = 2 := by
            have h4d : 2 ^ 2 ∣ c.x j + 1 := by omega
            have h8nd : ¬(2 ^ 3 ∣ c.x j + 1) := by omega
            have hge := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp h4d
            have hlt : ¬(3 ≤ (c.x j + 1).factorization 2) := fun h =>
              h8nd ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mpr h)
            rw [c.ha_exact j]; omega
          have hd2 : 2 ≤ c.d j := by
            have hs := valley_q_step_w35 c j
            have hv := valley_eq_w35 c j; rw [ha2, hxj] at hv
            have hmul : 2 * (2 ^ (c.d j) * c.x j1) = 3 ^ (g j + 2) + 7 := by
              have hq2 : 2 * valleyQuotW35 c j = 3 ^ (g j) + 1 := by omega
              rw [← hs, ha2]
              have h1 : 1 ≤ 3 ^ 2 * valleyQuotW35 c j := by have := valleyQuot_pos_w35 c j; omega
              have hz : ((2 * (3 ^ 2 * valleyQuotW35 c j - 1) : ℕ) : ℤ) = ((3 ^ (g j + 2) + 7 : ℕ) : ℤ) := by
                rw [Nat.cast_mul, Nat.cast_sub h1]; push_cast
                have hq2z : (2 : ℤ) * (valleyQuotW35 c j : ℤ) = (3 : ℤ) ^ (g j) + 1 := by exact_mod_cast hq2
                have h3p : (3 : ℤ) ^ (g j + 2) = 9 * (3 : ℤ) ^ (g j) := by rw [pow_add]; ring
                linarith
              exact Int.ofNat.inj hz
            have h3m2 := three_pow_mod8_w35 (g j + 2)
            have hev2 : (g j + 2) % 2 = 0 := by omega
            simp only [hev2, ↓reduceIte] at h3m2
            have h8d : 8 ∣ 2 * (2 ^ (c.d j) * c.x j1) := by rw [hmul]; omega
            have h4d : 4 ∣ 2 ^ (c.d j) * c.x j1 := by obtain ⟨k, hk⟩ := h8d; exact ⟨k, by omega⟩
            have hodd1 := c.hx_odd j1
            have hcop : Nat.Coprime 4 (c.x j1) := by
              simpa using ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega : ¬(2 ∣ c.x j1))).pow_left 2
            have h4p : 2 ^ 2 ∣ 2 ^ (c.d j) := hcop.dvd_of_dvd_mul_right h4d
            have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by positivity)).mp h4p
            rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same] at hle; exact hle
          rw [ha2, hb1]; omega
        · -- g j odd (g j ≥ 3 since g = 1 ⇒ x = 7 dead!) ⇒ a j = 3!
          have hg_odd : g j % 2 = 1 := by omega
          have hg3 : 3 ≤ g j := by
            by_contra hlt3; have : g j = 1 := by omega
            rw [this] at hxj; exact h57.2.1 (by norm_num at hxj; exact hxj)
          simp only [hgev, ↓reduceIte] at h3m
          have ha3 : c.a j = 3 := by
            have h8d : 2 ^ 3 ∣ c.x j + 1 := by omega
            have h16nd : ¬(2 ^ 4 ∣ c.x j + 1) := by
              have h3m16 : ∀ t : ℕ, 3 ^ (2 * t + 1) % 16 = if t % 2 = 0 then 3 else 11 := by
                intro t; induction t with
                | zero => decide
                | succ k ih =>
                  rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add, Nat.mul_mod, ih]
                  by_cases hk : k % 2 = 0 <;> simp [hk] <;> omega
              obtain ⟨t, ht⟩ : ∃ t, g j = 2 * t + 1 := ⟨g j / 2, by omega⟩
              have hm16 := h3m16 t; rw [← ht] at hm16
              by_cases hte : t % 2 = 0 <;> simp only [hte, ↓reduceIte] at hm16 <;> omega
            have hge := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp h8d
            have hlt : ¬(4 ≤ (c.x j + 1).factorization 2) := fun h =>
              h16nd ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mpr h)
            rw [c.ha_exact j]; omega
          -- Check d j ≥ 3 (done: 9 ≤ 12) vs d j ∈ {1, 2} (forces b j1 ≥ 6 or 10 ⇒ Φ(j1) ≥ 3 or 5)!
          by_cases hd3 : 3 ≤ c.d j
          · rw [ha3, hb1]; omega
          · have hs := valley_q_step_w35 c j
            have hv := valley_eq_w35 c j; rw [ha3, hxj] at hv
            have hmul : 4 * (2 ^ (c.d j) * c.x j1) = 3 ^ (g j + 3) + 23 := by
              have hq4 : 4 * valleyQuotW35 c j = 3 ^ (g j) + 1 := by omega
              rw [← hs, ha3]
              have h1 : 1 ≤ 3 ^ 3 * valleyQuotW35 c j := by have := valleyQuot_pos_w35 c j; omega
              have hz : ((4 * (3 ^ 3 * valleyQuotW35 c j - 1) : ℕ) : ℤ) = ((3 ^ (g j + 3) + 23 : ℕ) : ℤ) := by
                rw [Nat.cast_mul, Nat.cast_sub h1]; push_cast
                have hq4z : (4 : ℤ) * (valleyQuotW35 c j : ℤ) = (3 : ℤ) ^ (g j) + 1 := by exact_mod_cast hq4
                have h3p : (3 : ℤ) ^ (g j + 3) = 27 * (3 : ℤ) ^ (g j) := by rw [pow_add]; ring
                linarith
              exact Int.ofNat.inj hz
            have hd12 : c.d j = 1 ∨ c.d j = 2 := by have := c.hd_pos j; omega
            rcases hd12 with hd1 | hd2
            · -- d j = 1: 8 * (2^(b j1) * 3^(g j1)) = 3^(g j + 3) + 15 ⇒ g j1 = 1, 2^(b j1 + 3) = 3^(g j + 2) + 5!
              rw [hd1, hxj1] at hmul; norm_num at hmul
              have hsub_eq : 2 ^ (b j1 + 3) * 3 ^ (g j1) = 3 ^ (g j + 3) + 15 := by
                have : 2 ^ (b j1 + 3) * 3 ^ (g j1) = 8 * (2 ^ (b j1) * 3 ^ (g j1)) := by rw [pow_add]; ring
                omega
              have hg1_eq1 : g j1 = 1 := by
                have h9a : 9 ∣ 3 ^ (g j + 3) := Nat.pow_dvd_pow 3 (show 2 ≤ g j + 3 by omega)
                have h3R : 3 ∣ 3 ^ (g j + 3) + 15 := dvd_add (dvd_pow_self 3 (by omega)) (by decide)
                have hne0 : g j1 ≠ 0 := by
                  intro h0; rw [h0, pow_zero, mul_one] at hsub_eq
                  exact absurd (Nat.prime_three.dvd_of_dvd_pow (hsub_eq ▸ h3R)) (by decide)
                have hle1 : g j1 ≤ 1 := by
                  by_contra hgt1
                  have h9L : 9 ∣ 2 ^ (b j1 + 3) * 3 ^ (g j1) :=
                    dvd_mul_of_dvd_right (Nat.pow_dvd_pow 3 (show 2 ≤ g j1 by omega)) _
                  rw [hsub_eq] at h9L
                  exact absurd ((Nat.dvd_add_right h9a).mp h9L) (by decide)
                omega
              rw [hg1_eq1, pow_one] at hsub_eq
              have h2eq : 2 ^ (b j1 + 3) = 3 ^ (g j + 2) + 5 := by
                have h3p : 3 ^ (g j + 3) = 3 * 3 ^ (g j + 2) := by rw [pow_succ]; ring
                omega
              -- Notice g j = 3 gives 3^5 + 5 = 248 (not power of 2!), so g j ≥ 5 ⇒ 3^7 + 5 = 2192 > 2^11 ⇒ b j1 ≥ 9!
              have hg5 : 5 ≤ g j := by
                by_contra hlt5; have : g j = 3 := by omega
                rw [this] at h2eq; norm_num at h2eq
                have h31 : 31 ∣ 2 ^ (b j1 + 3) := ⟨8, by omega⟩
                exact absurd (Nat.le_of_dvd (by decide) ((by norm_num : Nat.Prime 31).dvd_of_dvd_pow h31)) (by decide)
              have hb1_ge9 : 9 ≤ b j1 := by
                have hbig : 2 ^ 11 < 2 ^ (b j1 + 3) := by
                  have : 3 ^ 7 ≤ 3 ^ (g j + 2) := Nat.pow_le_pow_right (by decide) (by omega)
                  norm_num at this; omega
                by_contra hlt9
                have : 2 ^ (b j1 + 3) ≤ 2 ^ 11 := Nat.pow_le_pow_right (by decide) (by omega)
                omega
              -- Check b j1 = 9: 2^12 = 4096 => 3^(g+2) = 4091 (not power of 3)! So b j1 ≥ 10 ⇒ min(b1/2, 5) = 5!
              have hb1_ge10 : 10 ≤ b j1 := by
                by_contra hlt10; have : b j1 = 9 := by omega
                rw [this] at h2eq; norm_num at h2eq
                have h3 : 3 ∣ 4091 := by rw [show (4091 : ℕ) = 3 ^ (g j + 2) by omega]; exact dvd_pow_self 3 (by omega)
                exact absurd h3 (by decide)
              rw [ha3, hb1, hd1]; omega
            · -- d j = 2: 16 * (2^(b j1) * 3^(g j1)) = 3^(g j + 3) + 7 ⇒ g j1 = 0, 2^(b j1 + 4) = 3^(g j + 3) + 7!
              rw [hd2, hxj1] at hmul; norm_num at hmul
              have hsub_eq : 2 ^ (b j1 + 4) * 3 ^ (g j1) = 3 ^ (g j + 3) + 7 := by
                have : 2 ^ (b j1 + 4) * 3 ^ (g j1) = 16 * (2 ^ (b j1) * 3 ^ (g j1)) := by rw [pow_add]; ring
                omega
              have hg1_0 : g j1 = 0 := by
                by_contra hne0
                have h3L : 3 ∣ 2 ^ (b j1 + 4) * 3 ^ (g j1) := dvd_mul_of_dvd_right (dvd_pow_self 3 hne0) _
                rw [hsub_eq] at h3L
                exact absurd ((Nat.dvd_add_right (dvd_pow_self 3 (by omega))).mp h3L) (by decide)
              rw [hg1_0, pow_zero, mul_one] at hsub_eq
              have hb1_ge6 : 6 ≤ b j1 := by
                have hbig : 2 ^ 9 < 2 ^ (b j1 + 4) := by
                  have : 3 ^ 6 ≤ 3 ^ (g j + 3) := Nat.pow_le_pow_right (by decide) (by omega)
                  norm_num at this; omega
                by_contra hlt6
                have : 2 ^ (b j1 + 4) ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) (by omega)
                omega
              rw [ha3, hb1, hd2]; omega
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hPhi_step j)
  have hbij := nextIdx_bijective_w35 c.hm
  have hsum_Phi : (∑ j : Fin m, min (b (nextIdxW35 c.hm j) / 2) 5) = ∑ j : Fin m, min (b j / 2) 5 :=
    Fintype.sum_bijective (nextIdxW35 c.hm) hbij _ _ (fun _ => rfl)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_Phi] at hsum
  have h4B := circuit_four_B_lt_three_K_w35 c
  dsimp only [circuitSumAW35, circuitSumDW35] at h4B
  omega

/-- **HEADLINE THEOREM 1 — EXACT PURE-`ℕ` FERMAT DIOPHANTINE CLASSIFICATION,
COMPLETE UNCONDITIONAL MIXED `{2, 3}`-SMOOTH `(x_j + 1)` ∪ FERMAT `(2^b + 1)` EXCLUSION,
& UNIVERSAL MIXED `{2, 3}`-SMOOTH `(x_j ± 1)` RIGIDITY & PARITY-LOCK THEOREM (`[LS2]`, ZERO BAKER!)**:
1. **Exact Pure-`ℕ` Fermat Diophantine Classification**:
   For ALL `n, d, b ≥ 1` with `3 ∤ (2^b + 1)`:
   `3 ^ n - 1 = 2 ^ d * (2 ^ b + 1) ↔ n = 4 ∧ d = 4 ∧ b = 2`!
2. **Zero-Smoothness `{2, 3}`-Smooth `(x_j + 1)` → Fermat `(2^b + 1)` Obstruction**:
   NO valley with `x_j + 1 = 2^a * 3^e` can ever step to a Fermat valley `x_{next j} = 2^b + 1`!
3. **Complete Unconditional Mixed `{2, 3}`-Smooth `(x_j + 1)` ∪ Fermat `(2^b + 1)` Exclusion (`∀ m ≥ 1`, ZERO `d_j` bound!)**:
   `¬(∀ j, (∃ a e, c.x j + 1 = 2^a * 3^e) ∨ (∃ b, c.x j - 1 = 2^b))`
   (simultaneously killing ALL mixed Mersenne `2^a - 1` and Fermat `2^b + 1` circuits!).
4. **Universal Mixed `{2, 3}`-Smooth `(x_j ± 1)` Rigidity & Parity-Lock Theorem (`∀ m ≥ 1`)**:
   Every mixed `{2, 3}`-smooth `(x_j ± 1)` circuit satisfies:
   - Every Type `+` valley has `10 ≤ c.a j + valleyV3W35 c j` and `(c.a j + valleyV3W35 c j) % 2 = 0`;
   - Zero Type `-` valleys have `b = 2` (`c.x j - 1 = 2^2 * 3^g`);
   - MUST contain BOTH an odd-drop `+ → -` jump (`8 ∣ a_j + e_j ∧ 5 ≤ d_j ∧ d_j % 2 = 1`)
     AND an even-drop `- → +` jump (`(x_j - 1).factorization 2 = 1 ∧ 4 ≤ d_j ∧ d_j % 2 = 0`);
   - Hence **100% KILLED** whenever `(∀ j, c.d j ≤ 4) ∨ (∀ j, c.d j % 2 = 0) ∨ (∀ j, c.d j % 2 = 1)`! -/
theorem universal_zero_census_exact_diophantine_and_mixed_two_three_smooth_valley_exclusion :
    -- (1) Exact Pure-ℕ Fermat-Type Exponential Diophantine Classification
    (∀ {n d b : ℕ}, 1 ≤ n → 1 ≤ d → 1 ≤ b → ¬(3 ∣ 2 ^ b + 1) →
      (3 ^ n - 1 = 2 ^ d * (2 ^ b + 1) ↔ n = 4 ∧ d = 4 ∧ b = 2)) ∧
    -- (2) Zero-Smoothness Type+ -> Fermat Obstruction
    (∀ {m : ℕ} (c : MCircuitW35 m) (j : Fin m),
      ¬((∃ a e : ℕ, c.x j + 1 = 2 ^ a * 3 ^ e) ∧ (∃ b : ℕ, c.x (nextIdxW35 c.hm j) - 1 = 2 ^ b))) ∧
    -- (3) Complete Unconditional Mixed {2,3}-Smooth (x+1) ∪ Fermat (2^b + 1) Exclusion (ALL m ≥ 1!)
    (∀ {m : ℕ} (c : MCircuitW35 m),
      ¬(∀ j : Fin m, (∃ a e : ℕ, c.x j + 1 = 2 ^ a * 3 ^ e) ∨ (∃ b : ℕ, c.x j - 1 = 2 ^ b))) ∧
    -- (4) Exact Mixed {2,3}-Smooth (x_j ± 1) Rigidity, Parity-Lock, & Complete Bounded/Constant-Parity Kill
    (∀ {m : ℕ} (c : MCircuitW35 m),
      (∀ j : Fin m, (∃ a e : ℕ, c.x j + 1 = 2 ^ a * 3 ^ e) ∨ (∃ b g : ℕ, c.x j - 1 = 2 ^ b * 3 ^ g)) →
      (∀ j : Fin m, (∃ a e : ℕ, c.x j + 1 = 2 ^ a * 3 ^ e) →
        10 ≤ c.a j + valleyV3W35 c j ∧ (c.a j + valleyV3W35 c j) % 2 = 0) ∧
      (∀ j : Fin m, ∀ g : ℕ, c.x j - 1 ≠ 2 ^ 2 * 3 ^ g) ∧
      (∃ j : Fin m, (∃ a e : ℕ, c.x j + 1 = 2 ^ a * 3 ^ e) ∧
        (∃ b g : ℕ, c.x (nextIdxW35 c.hm j) - 1 = 2 ^ b * 3 ^ g) ∧
        8 ∣ (c.a j + valleyV3W35 c j) ∧ 5 ≤ c.d j ∧ c.d j % 2 = 1) ∧
      (∃ j : Fin m, (∃ b g : ℕ, c.x j - 1 = 2 ^ b * 3 ^ g) ∧
        (∃ a e : ℕ, c.x (nextIdxW35 c.hm j) + 1 = 2 ^ a * 3 ^ e) ∧
        (c.x j - 1).factorization 2 = 1 ∧ 4 ≤ c.d j ∧ c.d j % 2 = 0)) ∧
    (∀ {m : ℕ} (c : MCircuitW35 m),
      ((∀ j : Fin m, c.d j ≤ 4) ∨ (∀ j : Fin m, c.d j % 2 = 0) ∨ (∀ j : Fin m, c.d j % 2 = 1)) →
      ¬(∀ j : Fin m, (∃ a e : ℕ, c.x j + 1 = 2 ^ a * 3 ^ e) ∨ (∃ b g : ℕ, c.x j - 1 = 2 ^ b * 3 ^ g))) := by
  have h1 : ∀ {n d b : ℕ}, 1 ≤ n → 1 ≤ d → 1 ≤ b → ¬(3 ∣ 2 ^ b + 1) →
      (3 ^ n - 1 = 2 ^ d * (2 ^ b + 1) ↔ n = 4 ∧ d = 4 ∧ b = 2) := by
    intro n d b hn hd hb hnd3
    exact ⟨exact_diophantine_three_pow_sub_one_eq_two_pow_mul_fermat_w35 hn hd hb hnd3,
      fun ⟨hn4, hd4, hb2⟩ => by rw [hn4, hd4, hb2]; decide⟩
  have hplus_canon : ∀ {m : ℕ} (c : MCircuitW35 m) (j : Fin m) {a e : ℕ},
      c.x j + 1 = 2 ^ a * 3 ^ e → a = c.a j ∧ e = valleyV3W35 c j ∧ valleyQuotW35 c j = 3 ^ e := by
    intro m c j a e h
    have ha : a = c.a j := by
      rw [c.ha_exact j, h, Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(2 ∣ 3)), mul_zero, add_zero]
    have he : e = valleyV3W35 c j := by
      dsimp only [valleyV3W35]
      rw [h, Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(3 ∣ 2)), mul_zero, zero_add,
        Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same]
    have hq : valleyQuotW35 c j = 3 ^ e := by
      have hv := valley_eq_w35 c j; rw [h, ha] at hv
      exact Nat.mul_left_cancel (by positivity : 0 < 2 ^ (c.a j)) hv.symm
    exact ⟨ha, he, hq⟩
  have h2 : ∀ {m : ℕ} (c : MCircuitW35 m) (j : Fin m),
      ¬((∃ a e : ℕ, c.x j + 1 = 2 ^ a * 3 ^ e) ∧ (∃ b : ℕ, c.x (nextIdxW35 c.hm j) - 1 = 2 ^ b)) := by
    intro m c j ⟨⟨a, e, hp⟩, ⟨b, hf⟩⟩
    obtain ⟨ha, _, hq⟩ := hplus_canon c j hp
    have hx3 := c.hx_ge3 (nextIdxW35 c.hm j)
    have hodd := c.hx_odd (nextIdxW35 c.hm j)
    have hb1 : 1 ≤ b := by
      by_contra h0; have : b = 0 := by omega
      rw [this] at hf; omega
    have hx_eq : c.x (nextIdxW35 c.hm j) = 2 ^ b + 1 := by omega
    have hnd3 : ¬(3 ∣ 2 ^ b + 1) := hx_eq ▸ circuit_three_not_dvd_x_w35 c (nextIdxW35 c.hm j)
    have hs := valley_q_step_w35 c j; rw [hq, ← pow_add, hx_eq] at hs
    obtain ⟨_, _, hb2⟩ := exact_diophantine_three_pow_sub_one_eq_two_pow_mul_fermat_w35
      (by have := c.ha_pos j; omega) (c.hd_pos j) hb1 hnd3 hs
    rw [hb2] at hx_eq; exact (circuit_x_ne_5_7_13_w35 c (nextIdxW35 c.hm j)).1 (by omega)
  have h3 : ∀ {m : ℕ} (c : MCircuitW35 m),
      ¬(∀ j : Fin m, (∃ a e : ℕ, c.x j + 1 = 2 ^ a * 3 ^ e) ∨ (∃ b : ℕ, c.x j - 1 = 2 ^ b)) := by
    intro m c hall
    by_cases hex : ∃ j0 : Fin m, ∃ a e : ℕ, c.x j0 + 1 = 2 ^ a * 3 ^ e
    · obtain ⟨j0, hj0⟩ := hex
      have hall_plus : ∀ j : Fin m, ∃ e : ℕ, c.x j + 1 = 2 ^ (c.a j) * 3 ^ e := by
        have hP : ∀ j : Fin m, ∃ a e : ℕ, c.x j + 1 = 2 ^ a * 3 ^ e :=
          nextIdx_orbit_all_w35 c.hm j0 hj0 (fun j hj => by
            rcases hall (nextIdxW35 c.hm j) with hp | hf
            · exact hp
            · exact absurd ⟨hj, hf⟩ (h2 c j))
        intro j
        obtain ⟨a, e, hp⟩ := hP j
        obtain ⟨ha, _, _⟩ := hplus_canon c j hp
        exact ⟨e, ha ▸ hp⟩
      exact pure_plus_smooth_kill_w35 c hall_plus
    · have hall_minus : ∀ j : Fin m, ∃ b g : ℕ, c.x j - 1 = 2 ^ b * 3 ^ g := by
        intro j
        rcases hall j with hp | ⟨b, hf⟩
        · exact absurd ⟨j, hp⟩ hex
        · exact ⟨b, 0, by rw [pow_zero, mul_one]; exact hf⟩
      exact pure_minus_smooth_kill_w35 c hall_minus
  have h4 : ∀ {m : ℕ} (c : MCircuitW35 m),
      (∀ j : Fin m, (∃ a e : ℕ, c.x j + 1 = 2 ^ a * 3 ^ e) ∨ (∃ b g : ℕ, c.x j - 1 = 2 ^ b * 3 ^ g)) →
      (∀ j : Fin m, (∃ a e : ℕ, c.x j + 1 = 2 ^ a * 3 ^ e) →
        10 ≤ c.a j + valleyV3W35 c j ∧ (c.a j + valleyV3W35 c j) % 2 = 0) ∧
      (∀ j : Fin m, ∀ g : ℕ, c.x j - 1 ≠ 2 ^ 2 * 3 ^ g) ∧
      (∃ j : Fin m, (∃ a e : ℕ, c.x j + 1 = 2 ^ a * 3 ^ e) ∧
        (∃ b g : ℕ, c.x (nextIdxW35 c.hm j) - 1 = 2 ^ b * 3 ^ g) ∧
        8 ∣ (c.a j + valleyV3W35 c j) ∧ 5 ≤ c.d j ∧ c.d j % 2 = 1) ∧
      (∃ j : Fin m, (∃ b g : ℕ, c.x j - 1 = 2 ^ b * 3 ^ g) ∧
        (∃ a e : ℕ, c.x (nextIdxW35 c.hm j) + 1 = 2 ^ a * 3 ^ e) ∧
        (c.x j - 1).factorization 2 = 1 ∧ 4 ≤ c.d j ∧ c.d j % 2 = 0) := by
    intro m c hall
    -- Step A: Every Type+ valley has n = a + e ≥ 10 EVEN!
    have hplus_even_ge10 : ∀ j : Fin m, (∃ a e : ℕ, c.x j + 1 = 2 ^ a * 3 ^ e) →
        10 ≤ c.a j + valleyV3W35 c j ∧ (c.a j + valleyV3W35 c j) % 2 = 0 := by
      intro j ⟨a, e, hp⟩
      obtain ⟨ha, he, hq⟩ := hplus_canon c j hp
      set n := c.a j + valleyV3W35 c j
      have hn1 : 1 ≤ n := by have := c.ha_pos j; omega
      have hs : 3 ^ n - 1 = 2 ^ (c.d j) * c.x (nextIdxW35 c.hm j) := by
        have h := valley_q_step_w35 c j; rw [hq, he, ← pow_add] at h; exact h
      have hadd : 2 ^ (c.d j) * (c.x (nextIdxW35 c.hm j) + 1) = 3 ^ n + (2 ^ (c.d j) - 1) := by
        have h := valley_q_step_add_one_w35 c j; rw [hq, he, ← pow_add] at h; exact h
      have hodd_nx := c.hx_odd (nextIdxW35 c.hm j)
      have hx3_nx := c.hx_ge3 (nextIdxW35 c.hm j)
      have hd_v2 : c.d j = (3 ^ n - 1).factorization 2 := by
        rw [hs, Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd (by omega : ¬(2 ∣ c.x (nextIdxW35 c.hm j))), add_zero]
      have hn_ne1 : n ≠ 1 := by
        intro h1'; rw [h1'] at hs; norm_num at hs
        have : 2 ≤ 2 ^ (c.d j) := calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ (c.d j) := Nat.pow_le_pow_right (by decide) (c.hd_pos j)
        nlinarith
      have hn_even : n % 2 = 0 := by
        by_contra hodd
        have hn_odd : n % 2 = 1 := by omega
        have hlte := two_adic_lte_three_pow_sub_one_w35 n hn1
        simp only [hn_odd, ↓reduceIte] at hlte
        have hd1 : c.d j = 1 := by omega
        rcases hall (nextIdxW35 c.hm j) with ⟨a', e', hp'⟩ | ⟨b', g', hm'⟩
        · rw [hd1, hp'] at hadd
          have hL : 2 ^ (a' + 1) * 3 ^ e' = 3 ^ n + 1 := by
            have : 2 ^ 1 * (2 ^ a' * 3 ^ e') = 2 ^ (a' + 1) * 3 ^ e' := by rw [pow_succ]; ring
            norm_num at hadd; omega
          have he'0 : e' = 0 := by
            by_contra hne0
            have h3L : 3 ∣ 2 ^ (a' + 1) * 3 ^ e' := dvd_mul_of_dvd_right (dvd_pow_self 3 hne0) _
            rw [hL] at h3L
            exact absurd ((Nat.dvd_add_right (dvd_pow_self 3 (by omega))).mp h3L) (by decide)
          rw [he'0, pow_zero, mul_one] at hL
          have := elem_catalan_three_pow_add_one_eq_two_pow_w35 hn1 hL.symm
          omega
        · have hb'1 : 1 ≤ b' := by
            by_contra h0; have : b' = 0 := by omega
            rw [this, pow_zero, one_mul] at hm'
            have h3odd : ∀ t : ℕ, 3 ^ t % 2 = 1 := by intro t; induction t with | zero => simp | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
            have := h3odd g'; omega
          have hx_eq : c.x (nextIdxW35 c.hm j) = 2 ^ b' * 3 ^ g' + 1 := by omega
          have hnd3 : ¬(3 ∣ 2 ^ b' * 3 ^ g' + 1) := hx_eq ▸ circuit_three_not_dvd_x_w35 c (nextIdxW35 c.hm j)
          rw [hx_eq] at hs
          rcases exact_diophantine_three_pow_sub_one_eq_two_pow_mul_smooth_plus_one_w35 hn1 (c.hd_pos j) hb'1 hnd3 hs with
            ⟨_, _, hb2', hg1'⟩ | ⟨_, hd4', _, _⟩ | ⟨_, hd5', _, _⟩
          · rw [hb2', hg1'] at hx_eq; exact (circuit_x_ne_5_7_13_w35 c (nextIdxW35 c.hm j)).2.2 (by norm_num at hx_eq; exact hx_eq)
          · omega
          · omega
      -- Now kill n ∈ {2, 4, 6, 8}!
      have hn10 : 10 ≤ n := by
        by_contra hlt10
        have hcases : n = 2 ∨ n = 4 ∨ n = 6 ∨ n = 8 := by omega
        rcases hcases with h2' | h4' | h6' | h8'
        · rw [h2'] at hs hd_v2
          have h8 : (3 ^ 2 - 1).factorization 2 = 3 := by
            rw [show (3 ^ 2 - 1 : ℕ) = 2 ^ 3 by decide, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
          rw [h8] at hd_v2; rw [hd_v2] at hs; norm_num at hs; omega
        · rw [h4'] at hs hd_v2
          have h80 : (3 ^ 4 - 1).factorization 2 = 4 := by
            rw [show (3 ^ 4 - 1 : ℕ) = 2 ^ 4 * 5 by decide, Nat.factorization_mul (by decide) (by decide),
              Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
              Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(2 ∣ 5)), add_zero]
          rw [h80] at hd_v2; rw [hd_v2] at hs; norm_num at hs
          exact (circuit_x_ne_5_7_13_w35 c (nextIdxW35 c.hm j)).1 (by omega)
        · rw [h6'] at hs hd_v2
          have h728 : (3 ^ 6 - 1).factorization 2 = 3 := by
            rw [show (3 ^ 6 - 1 : ℕ) = 2 ^ 3 * 91 by decide, Nat.factorization_mul (by decide) (by decide),
              Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
              Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(2 ∣ 91)), add_zero]
          rw [h728] at hd_v2; rw [hd_v2] at hs; norm_num at hs
          have hx91 : c.x (nextIdxW35 c.hm j) = 91 := by omega
          rcases hall (nextIdxW35 c.hm j) with ⟨a', e', hp'⟩ | ⟨b', g', hm'⟩
          · rw [hx91] at hp'
            have h23 : 23 ∣ 2 ^ a' * 3 ^ e' := ⟨4, by omega⟩
            exact prime_not_dvd_two_pow_mul_three_pow_w35 (by norm_num : Nat.Prime 23) (by decide) h23
          · rw [hx91] at hm'
            have h5 : 5 ∣ 2 ^ b' * 3 ^ g' := ⟨18, by omega⟩
            exact prime_not_dvd_two_pow_mul_three_pow_w35 (by norm_num : Nat.Prime 5) (by decide) h5
        · rw [h8'] at hs hd_v2
          have h6560 : (3 ^ 8 - 1).factorization 2 = 5 := by
            rw [show (3 ^ 8 - 1 : ℕ) = 2 ^ 5 * 205 by decide, Nat.factorization_mul (by decide) (by decide),
              Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
              Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(2 ∣ 205)), add_zero]
          rw [h6560] at hd_v2; rw [hd_v2] at hs; norm_num at hs
          have hx205 : c.x (nextIdxW35 c.hm j) = 205 := by omega
          rcases hall (nextIdxW35 c.hm j) with ⟨a', e', hp'⟩ | ⟨b', g', hm'⟩
          · rw [hx205] at hp'
            have h103 : 103 ∣ 2 ^ a' * 3 ^ e' := ⟨2, by omega⟩
            exact prime_not_dvd_two_pow_mul_three_pow_w35 (by norm_num : Nat.Prime 103) (by decide) h103
          · rw [hx205] at hm'
            have h17 : 17 ∣ 2 ^ b' * 3 ^ g' := ⟨12, by omega⟩
            exact prime_not_dvd_two_pow_mul_three_pow_w35 (by norm_num : Nat.Prime 17) (by decide) h17
      exact ⟨hn10, hn_even⟩
    -- Step B: ZERO Type- valleys can have b = 2 (x_j - 1 = 4 * 3^g)!
    have hno_b2 : ∀ j : Fin m, ∀ g : ℕ, c.x j - 1 ≠ 2 ^ 2 * 3 ^ g := by
      intro j g hsub
      have hx3 := c.hx_ge3 j
      have hxj : c.x j = 4 * 3 ^ g + 1 := by omega
      have hg1 : 1 ≤ g := by
        by_contra h0; have : g = 0 := by omega
        rw [this] at hxj; exact (circuit_x_ne_5_7_13_w35 c j).1 (by norm_num at hxj; exact hxj)
      have ha1 : c.a j = 1 := by
        have h4nd : ¬(4 ∣ c.x j + 1) := by rw [hxj]; omega
        have hlt2 : ¬(2 ≤ c.a j) := fun h => by
          have : 2 ^ 2 ∣ c.x j + 1 := by
            rw [c.ha_exact j] at h; exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mpr h
          exact h4nd (by simpa using this)
        have := c.ha_pos j; omega
      have hs := c.hstep j; rw [ha1, pow_one, hxj, show (3 - 2 ^ 1 : ℕ) = 1 by decide] at hs
      have h4eq : 3 * (4 * 3 ^ g + 1) + 1 = 4 * (3 ^ (g + 1) + 1) := by rw [pow_succ]; ring
      rw [h4eq] at hs
      set j1 := nextIdxW35 c.hm j
      have hx3_1 := c.hx_ge3 j1
      have hodd1 := c.hx_odd j1
      have h3m := three_pow_mod8_w35 (g + 1)
      by_cases hgp1_ev : (g + 1) % 2 = 0
      · simp only [hgp1_ev, ↓reduceIte] at h3m
        have hd2 : c.d j = 2 := by
          have hfac := congrArg (fun t => t.factorization 2) hs
          rw [Nat.factorization_mul (by omega) (by positivity), Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd (by omega : ¬(2 ∣ c.x j1)), zero_add,
            Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
            show (4 : ℕ) = 2 ^ 2 by decide, Nat.factorization_mul (by decide) (by positivity), Finsupp.add_apply,
            Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same] at hfac
          have hv1 : (3 ^ (g + 1) + 1).factorization 2 = 1 := by
            have h2d : 2 ^ 1 ∣ 3 ^ (g + 1) + 1 := by omega
            have h4nd : ¬(2 ^ 2 ∣ 3 ^ (g + 1) + 1) := by omega
            have hge := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by positivity)).mp h2d
            have hlt : ¬(2 ≤ (3 ^ (g + 1) + 1).factorization 2) := fun h =>
              h4nd ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by positivity)).mpr h)
            omega
          omega
        rw [hd2] at hs; norm_num at hs
        have h2x1 : 2 * c.x j1 = 3 ^ (g + 1) + 1 := by omega
        rcases hall j1 with ⟨a', e', hp'⟩ | ⟨b', g', hm'⟩
        · have heq : 2 ^ (a' + 1) * 3 ^ e' = 3 * (3 ^ g + 1) := by
            have hL : 2 * (c.x j1 + 1) = 2 ^ (a' + 1) * 3 ^ e' := by rw [hp', pow_succ]; ring
            have h3p : 3 ^ (g + 1) = 3 * 3 ^ g := by rw [pow_succ]; ring
            omega
          have he'1 : e' = 1 := by
            have hne0 : e' ≠ 0 := by
              intro h0; rw [h0, pow_zero, mul_one] at heq
              exact absurd (Nat.prime_three.dvd_of_dvd_pow ⟨3 ^ g + 1, heq⟩) (by decide)
            have hle1 : e' ≤ 1 := by
              by_contra hgt1
              have h9L : 9 ∣ 2 ^ (a' + 1) * 3 ^ e' :=
                dvd_mul_of_dvd_right (Nat.pow_dvd_pow 3 (show 2 ≤ e' by omega)) _
              rw [heq] at h9L
              have h3_add : 3 ∣ 3 ^ g + 1 := by obtain ⟨k, hk⟩ := h9L; exact ⟨k, by omega⟩
              exact absurd ((Nat.dvd_add_right (dvd_pow_self 3 (by omega))).mp h3_add) (by decide)
            omega
          rw [he'1, pow_one] at heq
          have hcat : 3 ^ g + 1 = 2 ^ (a' + 1) := by omega
          have ⟨hg_eq1, _⟩ := elem_catalan_three_pow_add_one_eq_two_pow_w35 hg1 hcat
          rw [hg_eq1] at h2x1; exact (circuit_x_ne_5_7_13_w35 c j1).1 (by norm_num at h2x1; omega)
        · have heq : 2 ^ (b' + 1) * 3 ^ g' = 3 ^ (g + 1) - 1 := by
            have hL : 2 * (c.x j1 - 1) = 2 ^ (b' + 1) * 3 ^ g' := by rw [hm', pow_succ]; ring
            omega
          have hg'0 : g' = 0 := by
            by_contra hne0
            have h3L : 3 ∣ 2 ^ (b' + 1) * 3 ^ g' := dvd_mul_of_dvd_right (dvd_pow_self 3 hne0) _
            rw [heq] at h3L
            have h1 : 1 ≤ 3 ^ (g + 1) := Nat.one_le_pow _ _ (by decide)
            have h3_1 : 3 ∣ 1 := by
              have h3p : 3 ∣ 3 ^ (g + 1) := dvd_pow_self 3 (by omega); omega
            exact absurd h3_1 (by decide)
          rw [hg'0, pow_zero, mul_one] at heq
          rcases elem_catalan_three_pow_sub_one_eq_two_pow_w35 (by omega) heq.symm with ⟨h1', _⟩ | ⟨h2', _⟩
          · omega
          · rw [h2'] at h2x1; exact (circuit_x_ne_5_7_13_w35 c j1).1 (by norm_num at h2x1; omega)
      · simp only [hgp1_ev, ↓reduceIte] at h3m
        have hd3 : c.d j = 3 := by
          have hfac := congrArg (fun t => t.factorization 2) hs
          rw [Nat.factorization_mul (by omega) (by positivity), Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd (by omega : ¬(2 ∣ c.x j1)), zero_add,
            Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
            show (4 : ℕ) = 2 ^ 2 by decide, Nat.factorization_mul (by decide) (by positivity), Finsupp.add_apply,
            Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same] at hfac
          have hv2 : (3 ^ (g + 1) + 1).factorization 2 = 2 := by
            have h4d : 2 ^ 2 ∣ 3 ^ (g + 1) + 1 := by omega
            have h8nd : ¬(2 ^ 3 ∣ 3 ^ (g + 1) + 1) := by omega
            have hge := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by positivity)).mp h4d
            have hlt : ¬(3 ≤ (3 ^ (g + 1) + 1).factorization 2) := fun h =>
              h8nd ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by positivity)).mpr h)
            omega
          omega
        rw [hd3] at hs; norm_num at hs
        have h4x1 : 4 * c.x j1 = 3 ^ (g + 1) + 1 := by omega
        rcases hall j1 with ⟨a', e', hp'⟩ | ⟨b', g', hm'⟩
        · obtain ⟨ha', he', _⟩ := hplus_canon c j1 hp'
          have ⟨_, hev_n'⟩ := hplus_even_ge10 j1 ⟨a', e', hp'⟩
          have heq : 2 ^ (a' + 2) * 3 ^ e' = 3 ^ (g + 1) + 5 := by
            have hL : 4 * (c.x j1 + 1) = 2 ^ (a' + 2) * 3 ^ e' := by rw [hp', pow_add]; ring
            omega
          have he'0 : e' = 0 := by
            by_contra hne0
            have h3L : 3 ∣ 2 ^ (a' + 2) * 3 ^ e' := dvd_mul_of_dvd_right (dvd_pow_self 3 hne0) _
            rw [heq] at h3L
            exact absurd ((Nat.dvd_add_right (dvd_pow_self 3 (by omega))).mp h3L) (by decide)
          rw [he'0, pow_zero, mul_one] at heq
          have hmod3 : 2 ^ (a' + 2) % 3 = 2 := by
            rw [heq]; have : 3 ∣ 3 ^ (g + 1) := dvd_pow_self 3 (by omega); obtain ⟨k, hk⟩ := this; rw [hk]; omega
          have hodd_ap2 : (a' + 2) % 2 = 1 := by
            by_contra hev
            have := (two_pow_mod3_eq_one_iff_even_w35 (a' + 2)).mpr (by omega); omega
          omega
        · have heq : 2 ^ (b' + 2) * 3 ^ g' = 3 * (3 ^ g - 1) := by
            have hL : 4 * (c.x j1 - 1) = 2 ^ (b' + 2) * 3 ^ g' := by rw [hm', pow_add]; ring
            have h3p : 3 ^ (g + 1) = 3 * 3 ^ g := by rw [pow_succ]; ring
            have h1 : 1 ≤ 3 ^ g := Nat.one_le_pow _ _ (by decide)
            omega
          have hg'1 : g' = 1 := by
            have hne0 : g' ≠ 0 := by
              intro h0; rw [h0, pow_zero, mul_one] at heq
              exact absurd (Nat.prime_three.dvd_of_dvd_pow ⟨3 ^ g - 1, heq⟩) (by decide)
            have hle1 : g' ≤ 1 := by
              by_contra hgt1
              have h9L : 9 ∣ 2 ^ (b' + 2) * 3 ^ g' :=
                dvd_mul_of_dvd_right (Nat.pow_dvd_pow 3 (show 2 ≤ g' by omega)) _
              rw [heq] at h9L
              have h3_sub : 3 ∣ 3 ^ g - 1 := by obtain ⟨k, hk⟩ := h9L; exact ⟨k, by omega⟩
              have h1 : 1 ≤ 3 ^ g := Nat.one_le_pow _ _ (by decide)
              have h3p : 3 ∣ 3 ^ g := dvd_pow_self 3 (by omega)
              have h3_1 : 3 ∣ 1 := by omega
              exact absurd h3_1 (by decide)
            omega
          rw [hg'1, pow_one] at heq
          have hcat : 3 ^ g - 1 = 2 ^ (b' + 2) := by omega
          rcases elem_catalan_three_pow_sub_one_eq_two_pow_w35 hg1 hcat with ⟨_, hu1⟩ | ⟨hg2, _⟩
          · omega
          · rw [hg2] at h4x1; exact (circuit_x_ne_5_7_13_w35 c j1).2.1 (by norm_num at h4x1; omega)
    -- Step C: Both Type+ and Type- MUST occur!
    have hex_plus : ∃ j : Fin m, ∃ a e : ℕ, c.x j + 1 = 2 ^ a * 3 ^ e := by
      by_contra hno
      exact pure_minus_smooth_kill_w35 c (fun j => by
        rcases hall j with hp | hm
        · exact absurd ⟨j, hp⟩ hno
        · exact hm)
    have hex_minus : ∃ j : Fin m, ¬(∃ a e : ℕ, c.x j + 1 = 2 ^ a * 3 ^ e) := by
      by_contra hno
      exact pure_plus_smooth_kill_w35 c (fun j => by
        have hp : ∃ a e : ℕ, c.x j + 1 = 2 ^ a * 3 ^ e := by by_contra h; exact hno ⟨j, h⟩
        obtain ⟨a, e, heq⟩ := hp
        obtain ⟨ha, _, _⟩ := hplus_canon c j heq
        exact ⟨e, ha ▸ heq⟩)
    -- Step D: There exists a Type+ -> Type- jump (must have 8 ∣ a + e, 5 ≤ d, d odd)!
    have hex_pm : ∃ j : Fin m, (∃ a e : ℕ, c.x j + 1 = 2 ^ a * 3 ^ e) ∧
        (∃ b g : ℕ, c.x (nextIdxW35 c.hm j) - 1 = 2 ^ b * 3 ^ g) ∧
        8 ∣ (c.a j + valleyV3W35 c j) ∧ 5 ≤ c.d j ∧ c.d j % 2 = 1 := by
      have hex_jump : ∃ j : Fin m, (∃ a e : ℕ, c.x j + 1 = 2 ^ a * 3 ^ e) ∧
          ¬(∃ a e : ℕ, c.x (nextIdxW35 c.hm j) + 1 = 2 ^ a * 3 ^ e) := by
        by_contra hno
        obtain ⟨j0, hj0⟩ := hex_plus
        have hall_p := nextIdx_orbit_all_w35 c.hm (P := fun j => ∃ a e : ℕ, c.x j + 1 = 2 ^ a * 3 ^ e) j0 hj0 (fun j hj => by
          by_contra hnx; exact hno ⟨j, hj, hnx⟩)
        obtain ⟨j1, hj1⟩ := hex_minus
        exact hj1 (hall_p j1)
      obtain ⟨j, ⟨a, e, hp⟩, hnx_not_p⟩ := hex_jump
      have hm_nx : ∃ b g : ℕ, c.x (nextIdxW35 c.hm j) - 1 = 2 ^ b * 3 ^ g := by
        rcases hall (nextIdxW35 c.hm j) with hp' | hm'
        · exact absurd hp' hnx_not_p
        · exact hm'
      obtain ⟨b, g, hm'⟩ := hm_nx
      obtain ⟨ha, he, hq⟩ := hplus_canon c j hp
      have hx3_nx := c.hx_ge3 (nextIdxW35 c.hm j)
      have hodd_nx := c.hx_odd (nextIdxW35 c.hm j)
      have hb1 : 1 ≤ b := by
        by_contra h0; have : b = 0 := by omega
        rw [this, pow_zero, one_mul] at hm'
        have h3odd : ∀ t : ℕ, 3 ^ t % 2 = 1 := by intro t; induction t with | zero => simp | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
        have := h3odd g; omega
      have hx_nx : c.x (nextIdxW35 c.hm j) = 2 ^ b * 3 ^ g + 1 := by omega
      have hnd3 : ¬(3 ∣ 2 ^ b * 3 ^ g + 1) := hx_nx ▸ circuit_three_not_dvd_x_w35 c (nextIdxW35 c.hm j)
      have hs := valley_q_step_w35 c j; rw [hq, he, ← pow_add, hx_nx] at hs
      rcases exact_diophantine_three_pow_sub_one_eq_two_pow_mul_smooth_plus_one_w35
        (by have := c.ha_pos j; omega) (c.hd_pos j) hb1 hnd3 hs with
        ⟨_, _, hb2', hg1'⟩ | ⟨_, _, hb2', hg0'⟩ | ⟨h8, hd5, hdodd, _⟩
      · rw [hb2', hg1'] at hx_nx
        exact absurd (by norm_num at hx_nx; exact hx_nx) (circuit_x_ne_5_7_13_w35 c (nextIdxW35 c.hm j)).2.2
      · rw [hb2', hg0'] at hx_nx
        exact absurd (by norm_num at hx_nx; exact hx_nx) (circuit_x_ne_5_7_13_w35 c (nextIdxW35 c.hm j)).1
      · exact ⟨j, ⟨a, e, hp⟩, ⟨b, g, hm'⟩, h8, hd5, hdodd⟩
    -- Step E: There exists a Type- -> Type+ jump (must have b = 1 and 4 ≤ d even)!
    have hex_mp : ∃ j : Fin m, (∃ b g : ℕ, c.x j - 1 = 2 ^ b * 3 ^ g) ∧
        (∃ a e : ℕ, c.x (nextIdxW35 c.hm j) + 1 = 2 ^ a * 3 ^ e) ∧
        (c.x j - 1).factorization 2 = 1 ∧ 4 ≤ c.d j ∧ c.d j % 2 = 0 := by
      have hex_jump : ∃ j : Fin m, ¬(∃ a e : ℕ, c.x j + 1 = 2 ^ a * 3 ^ e) ∧
          (∃ a e : ℕ, c.x (nextIdxW35 c.hm j) + 1 = 2 ^ a * 3 ^ e) := by
        by_contra hno
        obtain ⟨j0, hj0⟩ := hex_minus
        have hall_not_p := nextIdx_orbit_all_w35 c.hm (P := fun j => ¬∃ a e : ℕ, c.x j + 1 = 2 ^ a * 3 ^ e) j0 hj0 (fun j hj => by
          by_contra hnx; exact hno ⟨j, hj, hnx⟩)
        obtain ⟨j1, hj1⟩ := hex_plus
        exact hall_not_p j1 hj1
      obtain ⟨j, hj_not_p, ⟨a', e', hp'⟩⟩ := hex_jump
      have hm_j : ∃ b g : ℕ, c.x j - 1 = 2 ^ b * 3 ^ g := by
        rcases hall j with hp | hm
        · exact absurd hp hj_not_p
        · exact hm
      obtain ⟨b, g, hm⟩ := hm_j
      have hx3 := c.hx_ge3 j
      have hodd := c.hx_odd j
      have hb1 : 1 ≤ b := by
        by_contra h0; have : b = 0 := by omega
        rw [this, pow_zero, one_mul] at hm
        have h3odd : ∀ t : ℕ, 3 ^ t % 2 = 1 := by intro t; induction t with | zero => simp | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
        have := h3odd g; omega
      have hb_ne2 : b ≠ 2 := fun h => hno_b2 j g (h ▸ hm)
      -- Rule out b ≥ 3: b ≥ 3 forces x_{next j} = 2^(b-2)*3^(g+1) + 1, whose +1 is NEVER {2,3}-smooth!
      have hb_lt3 : b < 3 := by
        by_contra hb3
        have hxj : c.x j = 2 ^ b * 3 ^ g + 1 := by omega
        have ha1 : c.a j = 1 := by
          have h8 : 8 ∣ 2 ^ b := Nat.pow_dvd_pow 2 (show 3 ≤ b by omega)
          have h4nd : ¬(4 ∣ c.x j + 1) := by
            obtain ⟨k, hk⟩ := h8; rw [hxj, hk]
            intro ⟨r, hr⟩; have : 4 * (2 * k * 3 ^ g) + 2 = 4 * r := by linarith
            omega
          have hlt2 : ¬(2 ≤ c.a j) := fun h => by
            have : 2 ^ 2 ∣ c.x j + 1 := by
              rw [c.ha_exact j] at h; exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mpr h
            exact h4nd (by simpa using this)
          have := c.ha_pos j; omega
        have hs := c.hstep j; rw [ha1, pow_one, hxj, show (3 - 2 ^ 1 : ℕ) = 1 by decide] at hs
        have h4eq : 3 * (2 ^ b * 3 ^ g + 1) + 1 = 4 * (2 ^ (b - 2) * 3 ^ (g + 1) + 1) := by
          have h2b : 2 ^ b = 4 * 2 ^ (b - 2) := by
            conv_lhs => rw [show b = (b - 2) + 2 by omega, pow_add]
            ring
          rw [h2b, pow_succ]; ring
        rw [h4eq] at hs
        have hodd_rhs : (2 ^ (b - 2) * 3 ^ (g + 1) + 1) % 2 = 1 := by
          have : 2 ∣ 2 ^ (b - 2) := dvd_pow_self 2 (by omega); obtain ⟨k, hk⟩ := this; rw [hk, mul_assoc]; omega
        have hd1 : c.d j = 1 := by
          have hodd1 := c.hx_odd (nextIdxW35 c.hm j)
          have hx3_1 := c.hx_ge3 (nextIdxW35 c.hm j)
          have hfac := congrArg (fun t => t.factorization 2) hs
          rw [Nat.factorization_mul (by omega) (by positivity), Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd (by omega : ¬(2 ∣ c.x (nextIdxW35 c.hm j))), zero_add,
            Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
            show (4 : ℕ) = 2 ^ 2 by decide, Nat.factorization_mul (by decide) (by positivity), Finsupp.add_apply,
            Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd (by omega : ¬(2 ∣ 2 ^ (b - 2) * 3 ^ (g + 1) + 1)), add_zero] at hfac
          omega
        rw [hd1] at hs; norm_num at hs
        have hx1_eq : c.x (nextIdxW35 c.hm j) = 2 ^ (b - 2) * 3 ^ (g + 1) + 1 := by omega
        rw [hx1_eq] at hp'
        have he'0 : e' = 0 := by
          by_contra hne0
          have h3R : 3 ∣ 2 ^ a' * 3 ^ e' := dvd_mul_of_dvd_right (dvd_pow_self 3 hne0) _
          rw [← hp'] at h3R
          have h3t : 3 ∣ 2 ^ (b - 2) * 3 ^ (g + 1) := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
          have h3_2 : 3 ∣ 2 := by omega
          exact absurd h3_2 (by decide)
        rw [he'0, pow_zero, mul_one] at hp'
        by_cases hb3_eq : b = 3
        · rw [hb3_eq] at hp'; norm_num at hp'
          have hcat : 3 ^ (g + 1) + 1 = 2 ^ (a' - 1) := by
            have ha'1 : 1 ≤ a' := by
              by_contra h0; have : a' = 0 := by omega
              rw [this] at hp'; omega
            have h2a : 2 ^ a' = 2 * 2 ^ (a' - 1) := by
              conv_lhs => rw [show a' = (a' - 1) + 1 by omega, pow_succ]
              ring
            omega
          have ⟨hgp1, _⟩ := elem_catalan_three_pow_add_one_eq_two_pow_w35 (by omega) hcat
          have hg0 : g = 0 := by omega
          rw [hb3_eq, hg0] at hxj; norm_num at hxj
          exact circuit_three_not_dvd_x_w35 c j (by omega)
        · -- b ≥ 4 ⇒ 2^(b-2)*3^(g+1) + 2 = 2 * (2^(b-3)*3^(g+1) + 1) has odd factor > 1, not a power of 2!
          have hodd_fac : (2 ^ (b - 3) * 3 ^ (g + 1) + 1) % 2 = 1 := by
            have : 2 ∣ 2 ^ (b - 3) := dvd_pow_self 2 (by omega); obtain ⟨k, hk⟩ := this; rw [hk, mul_assoc]; omega
          have hgt1 : 1 < 2 ^ (b - 3) * 3 ^ (g + 1) + 1 := by
            have : 1 ≤ 2 ^ (b - 3) * 3 ^ (g + 1) := Nat.succ_le_of_lt (by positivity)
            omega
          have hdiv : 2 ^ (b - 3) * 3 ^ (g + 1) + 1 ∣ 2 ^ a' := by
            refine ⟨2, ?_⟩
            have h2b : 2 ^ (b - 2) = 2 * 2 ^ (b - 3) := by
              conv_lhs => rw [show b - 2 = (b - 3) + 1 by omega, pow_succ]
              ring
            rw [h2b, mul_assoc] at hp'; omega
          obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdiv
          by_cases hr0 : r = 0
          · rw [hr0] at hr; omega
          · have : 2 ∣ 2 ^ r := dvd_pow_self 2 hr0; omega
      have hb_eq1 : b = 1 := by omega
      have hv2_sub : (c.x j - 1).factorization 2 = 1 := by
        rw [hm, hb_eq1, Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
          Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
          Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(2 ∣ 3)), mul_zero, add_zero]
      -- Now b = 1 ⇒ x_j = 2 * 3^g + 1 (g ≥ 1); prove d_j is EVEN and 4 ≤ d_j!
      have hxj : c.x j = 2 * 3 ^ g + 1 := by rw [hb_eq1, pow_one] at hm; omega
      have hg1 : 1 ≤ g := by
        by_contra h0; have : g = 0 := by omega
        rw [this] at hxj; exact circuit_three_not_dvd_x_w35 c j (by norm_num at hxj; omega)
      obtain ⟨ha', he', _⟩ := hplus_canon c (nextIdxW35 c.hm j) hp'
      have ⟨_, hev_n'⟩ := hplus_even_ge10 (nextIdxW35 c.hm j) ⟨a', e', hp'⟩
      have h3m := three_pow_mod8_w35 g
      have hd_even_ge4 : 4 ≤ c.d j ∧ c.d j % 2 = 0 := by
        by_cases hgev : g % 2 = 0
        · simp only [hgev, ↓reduceIte] at h3m
          have ha2 : c.a j = 2 := by
            have h4d : 2 ^ 2 ∣ c.x j + 1 := by omega
            have h8nd : ¬(2 ^ 3 ∣ c.x j + 1) := by omega
            have hge := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp h4d
            have hlt : ¬(3 ≤ (c.x j + 1).factorization 2) := fun h =>
              h8nd ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mpr h)
            rw [c.ha_exact j]; omega
          have hadd := valley_q_step_add_one_w35 c j
          have hv := valley_eq_w35 c j; rw [ha2, hxj] at hv
          have hq2 : 2 * valleyQuotW35 c j = 3 ^ g + 1 := by omega
          have hmain : 2 ^ (a' + c.d j + 1) * 3 ^ e' = 3 ^ (g + 2) + 7 + 2 ^ (c.d j + 1) := by
            have hL : 2 * (2 ^ (c.d j) * (c.x (nextIdxW35 c.hm j) + 1)) = 2 ^ (a' + c.d j + 1) * 3 ^ e' := by
              rw [hp', pow_add, pow_add]; ring
            have hR : 2 * (3 ^ 2 * valleyQuotW35 c j + (2 ^ (c.d j) - 1)) = 3 ^ (g + 2) + 7 + 2 ^ (c.d j + 1) := by
              have h1 : 1 ≤ 2 ^ (c.d j) := Nat.one_le_pow _ _ (by decide)
              have hz : ((2 * (3 ^ 2 * valleyQuotW35 c j + (2 ^ (c.d j) - 1)) : ℕ) : ℤ) =
                  ((3 ^ (g + 2) + 7 + 2 ^ (c.d j + 1) : ℕ) : ℤ) := by
                rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub h1]; push_cast
                have hq2z : (2 : ℤ) * (valleyQuotW35 c j : ℤ) = (3 : ℤ) ^ g + 1 := by exact_mod_cast hq2
                have h3p : (3 : ℤ) ^ (g + 2) = 9 * (3 : ℤ) ^ g := by rw [pow_add]; ring
                have h2p : (2 : ℤ) ^ (c.d j + 1) = 2 * (2 : ℤ) ^ (c.d j) := by rw [pow_succ]; ring
                linarith
              exact Int.ofNat.inj hz
            rw [ha2] at hadd; omega
          have hdev : c.d j % 2 = 0 := by
            by_contra hodd_d
            have h2dp1 : 2 ^ (c.d j + 1) % 3 = 1 := (two_pow_mod3_eq_one_iff_even_w35 _).mpr (by omega)
            have h3g : 3 ∣ 3 ^ (g + 2) := dvd_pow_self 3 (by omega)
            have hmod3 : (3 ^ (g + 2) + 7 + 2 ^ (c.d j + 1)) % 3 = 2 := by
              obtain ⟨k, hk⟩ := h3g; rw [hk]; omega
            have he'0 : e' = 0 := by
              by_contra hne0
              have h3L : 3 ∣ 2 ^ (a' + c.d j + 1) * 3 ^ e' := dvd_mul_of_dvd_right (dvd_pow_self 3 hne0) _
              rw [hmain] at h3L; omega
            rw [he'0, pow_zero, mul_one] at hmain
            have hodd_sum : (a' + c.d j + 1) % 2 = 1 := by
              by_contra hev_s
              have := (two_pow_mod3_eq_one_iff_even_w35 (a' + c.d j + 1)).mpr (by omega)
              rw [hmain] at this; omega
            omega
          have hd_ne2 : c.d j ≠ 2 := by
            intro hd2; rw [hd2] at hmain; norm_num at hmain
            rw [show 3 ^ (g + 2) + 7 + 8 = 3 ^ (g + 2) + 15 by omega,
              show a' + 2 + 1 = a' + 3 by omega] at hmain
            have h9g : 9 ∣ 3 ^ (g + 2) := Nat.pow_dvd_pow 3 (show 2 ≤ g + 2 by omega)
            have he'1 : e' = 1 := by
              have hne0 : e' ≠ 0 := by
                intro h0; rw [h0, pow_zero, mul_one] at hmain
                have h3R : 3 ∣ 3 ^ (g + 2) + 15 := dvd_add (dvd_pow_self 3 (by omega)) (by decide)
                exact absurd (Nat.prime_three.dvd_of_dvd_pow (hmain ▸ h3R)) (by decide)
              have hle1 : e' ≤ 1 := by
                by_contra hgt1
                have h9L : 9 ∣ 2 ^ (a' + 3) * 3 ^ e' :=
                  dvd_mul_of_dvd_right (Nat.pow_dvd_pow 3 (show 2 ≤ e' by omega)) _
                rw [hmain] at h9L
                exact absurd ((Nat.dvd_add_right h9g).mp h9L) (by decide)
              omega
            rw [he'1, pow_one] at hmain
            have h2eq : 2 ^ (a' + 3) = 3 ^ (g + 1) + 5 := by
              have h3p : 3 ^ (g + 2) = 3 * 3 ^ (g + 1) := by rw [pow_succ]; ring
              rw [h3p] at hmain; omega
            have hmod3 : 2 ^ (a' + 3) % 3 = 2 := by
              rw [h2eq]; have : 3 ∣ 3 ^ (g + 1) := dvd_pow_self 3 (by omega); obtain ⟨k, hk⟩ := this; rw [hk]; omega
            have hodd_s : (a' + 3) % 2 = 1 := by
              by_contra hev_s
              have := (two_pow_mod3_eq_one_iff_even_w35 (a' + 3)).mpr (by omega); omega
            omega
          have := c.hd_pos j; exact ⟨by omega, hdev⟩
        · simp only [hgev, ↓reduceIte] at h3m
          have ha3 : c.a j = 3 := by
            have h8d : 2 ^ 3 ∣ c.x j + 1 := by omega
            have h16nd : ¬(2 ^ 4 ∣ c.x j + 1) := by
              have h3m16 : ∀ t : ℕ, 3 ^ (2 * t + 1) % 16 = if t % 2 = 0 then 3 else 11 := by
                intro t; induction t with
                | zero => decide
                | succ k ih =>
                  rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add, Nat.mul_mod, ih]
                  by_cases hk : k % 2 = 0 <;> simp [hk] <;> omega
              obtain ⟨t, ht⟩ : ∃ t, g = 2 * t + 1 := ⟨g / 2, by omega⟩
              have hm16 := h3m16 t; rw [← ht] at hm16
              by_cases hte : t % 2 = 0 <;> simp only [hte, ↓reduceIte] at hm16 <;> omega
            have hge := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp h8d
            have hlt : ¬(4 ≤ (c.x j + 1).factorization 2) := fun h =>
              h16nd ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mpr h)
            rw [c.ha_exact j]; omega
          have hadd := valley_q_step_add_one_w35 c j
          have hv := valley_eq_w35 c j; rw [ha3, hxj] at hv
          have hq4 : 4 * valleyQuotW35 c j = 3 ^ g + 1 := by omega
          have hmain : 2 ^ (a' + c.d j + 2) * 3 ^ e' = 3 ^ (g + 3) + 23 + 4 * 2 ^ (c.d j) := by
            have hL : 4 * (2 ^ (c.d j) * (c.x (nextIdxW35 c.hm j) + 1)) = 2 ^ (a' + c.d j + 2) * 3 ^ e' := by
              rw [hp', pow_add, pow_add]; ring
            have hR : 4 * (3 ^ 3 * valleyQuotW35 c j + (2 ^ (c.d j) - 1)) = 3 ^ (g + 3) + 23 + 4 * 2 ^ (c.d j) := by
              have h1 : 1 ≤ 2 ^ (c.d j) := Nat.one_le_pow _ _ (by decide)
              have hz : ((4 * (3 ^ 3 * valleyQuotW35 c j + (2 ^ (c.d j) - 1)) : ℕ) : ℤ) =
                  ((3 ^ (g + 3) + 23 + 4 * 2 ^ (c.d j) : ℕ) : ℤ) := by
                rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub h1]; push_cast
                have hq4z : (4 : ℤ) * (valleyQuotW35 c j : ℤ) = (3 : ℤ) ^ g + 1 := by exact_mod_cast hq4
                have h3p : (3 : ℤ) ^ (g + 3) = 27 * (3 : ℤ) ^ g := by rw [pow_add]; ring
                linarith
              exact Int.ofNat.inj hz
            rw [ha3] at hadd; omega
          have hdev : c.d j % 2 = 0 := by
            by_contra hodd_d
            have h2d_m : 2 ^ (c.d j) % 3 = 2 := by
              have hne1 : 2 ^ (c.d j) % 3 ≠ 1 := by rw [ne_eq, two_pow_mod3_eq_one_iff_even_w35]; omega
              have hnd3 : ¬(3 ∣ 2 ^ (c.d j)) := fun h => absurd (Nat.prime_three.dvd_of_dvd_pow h) (by decide)
              omega
            have h3g : 3 ∣ 3 ^ (g + 3) := dvd_pow_self 3 (by omega)
            have hmod3 : (3 ^ (g + 3) + 23 + 4 * 2 ^ (c.d j)) % 3 = 1 := by
              obtain ⟨k, hk⟩ := h3g; rw [hk]; omega
            have he'0 : e' = 0 := by
              by_contra hne0
              have h3L : 3 ∣ 2 ^ (a' + c.d j + 2) * 3 ^ e' := dvd_mul_of_dvd_right (dvd_pow_self 3 hne0) _
              rw [hmain] at h3L; omega
            rw [he'0, pow_zero, mul_one] at hmain
            have hev_sum : (a' + c.d j + 2) % 2 = 0 :=
              (two_pow_mod3_eq_one_iff_even_w35 (a' + c.d j + 2)).mp (by rw [hmain]; exact hmod3)
            omega
          have hd_ne2 : c.d j ≠ 2 := by
            intro hd2; rw [hd2] at hmain; norm_num at hmain
            rw [show 3 ^ (g + 3) + 23 + 16 = 3 ^ (g + 3) + 39 by omega,
              show a' + 2 + 2 = a' + 4 by omega] at hmain
            have h9g : 9 ∣ 3 ^ (g + 3) := Nat.pow_dvd_pow 3 (show 2 ≤ g + 3 by omega)
            have he'1 : e' = 1 := by
              have hne0 : e' ≠ 0 := by
                intro h0; rw [h0, pow_zero, mul_one] at hmain
                have h3R : 3 ∣ 3 ^ (g + 3) + 39 := dvd_add (dvd_pow_self 3 (by omega)) (by decide)
                exact absurd (Nat.prime_three.dvd_of_dvd_pow (hmain ▸ h3R)) (by decide)
              have hle1 : e' ≤ 1 := by
                by_contra hgt1
                have h9L : 9 ∣ 2 ^ (a' + 4) * 3 ^ e' :=
                  dvd_mul_of_dvd_right (Nat.pow_dvd_pow 3 (show 2 ≤ e' by omega)) _
                rw [hmain] at h9L
                exact absurd ((Nat.dvd_add_right h9g).mp h9L) (by decide)
              omega
            rw [he'1, pow_one] at hmain
            have h2eq : 2 ^ (a' + 4) = 3 ^ (g + 2) + 13 := by
              have h3p : 3 ^ (g + 3) = 3 * 3 ^ (g + 2) := by rw [pow_succ]; ring
              rw [h3p] at hmain; omega
            have hmod3 : 2 ^ (a' + 4) % 3 = 1 := by
              rw [h2eq]; have : 3 ∣ 3 ^ (g + 2) := dvd_pow_self 3 (by omega); obtain ⟨k, hk⟩ := this; rw [hk]; omega
            have hev_s : (a' + 4) % 2 = 0 := (two_pow_mod3_eq_one_iff_even_w35 (a' + 4)).mp hmod3
            omega
          have := c.hd_pos j; exact ⟨by omega, hdev⟩
      exact ⟨j, ⟨b, g, hm⟩, ⟨a', e', hp'⟩, hv2_sub, hd_even_ge4.1, hd_even_ge4.2⟩
    exact ⟨hplus_even_ge10, hno_b2, hex_pm, hex_mp⟩
  have h5 : ∀ {m : ℕ} (c : MCircuitW35 m),
      ((∀ j : Fin m, c.d j ≤ 4) ∨ (∀ j : Fin m, c.d j % 2 = 0) ∨ (∀ j : Fin m, c.d j % 2 = 1)) →
      ¬(∀ j : Fin m, (∃ a e : ℕ, c.x j + 1 = 2 ^ a * 3 ^ e) ∨ (∃ b g : ℕ, c.x j - 1 = 2 ^ b * 3 ^ g)) := by
    intro m c hcond hall
    obtain ⟨_, _, ⟨j1, _, _, _, hd5, hdodd⟩, ⟨j2, _, _, _, _, hdev⟩⟩ := h4 c hall
    rcases hcond with hle4 | hall_ev | hall_odd
    · have := hle4 j1; omega
    · have := hall_ev j1; omega
    · have := hall_odd j2; omega
  exact ⟨h1, h2, h3, h4, h5⟩

-- ============================================================================
-- §3. HEADLINE THEOREM 2 — COMPLETE `100%` ALL-`3`-COPRIME ODD-`D` BOUNDED-DROP
--     `d_j ≤ 5` VALLEY EXCLUSION (`[LR2A]` — ALL FOUR `D % 8 ∈ {1, 3, 5, 7}`,
--     PRIME OR COMPOSITE, INCL. `5 ∣ D, 7 ∣ D, 31 ∣ D`!)
-- ============================================================================

/-- For `D_i = 1` and `c.d i ≤ 5`, `n_i = c.a i + e i ≥ 2` satisfies `21 * d_i + 12 * e_{next i} ≤ 105`! -/
private lemma smooth_fL_le_105_of_drop_le_five_w35 {m : ℕ} (c : MCircuitW35 m)
    {D : ℕ} {e ε : Fin m → ℕ}
    (hx_eq : ∀ j : Fin m, c.x j + 1 = 2 ^ (c.a j) * 3 ^ (e j) * D ^ (ε j))
    (_hD_nd3 : ¬(3 ∣ D)) (hd5 : ∀ j : Fin m, c.d j ≤ 5)
    {i : Fin m} (hε0 : ε i = 0) (hn2 : 2 ≤ c.a i + e i) :
    21 * c.d i + 12 * e (nextIdxW35 c.hm i) ≤ 105 := by
  have hq_i : valleyQuotW35 c i = 3 ^ (e i) := by
    have hv := valley_eq_w35 c i; rw [hx_eq i, hε0, pow_zero, mul_one] at hv
    exact Nat.mul_left_cancel (by positivity : 0 < 2 ^ (c.a i)) hv.symm
  have hadd := valley_q_step_add_one_w35 c i; rw [hq_i, ← pow_add] at hadd
  have hs := valley_q_step_w35 c i; rw [hq_i, ← pow_add] at hs
  have hodd_nx := c.hx_odd (nextIdxW35 c.hm i)
  have hx3_nx := c.hx_ge3 (nextIdxW35 c.hm i)
  have hd_v2 : c.d i = (3 ^ (c.a i + e i) - 1).factorization 2 := by
    rw [hs, Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by omega : ¬(2 ∣ c.x (nextIdxW35 c.hm i))), add_zero]
  have hd_ne2 : c.d i ≠ 2 := by
    have hlte := two_adic_lte_three_pow_sub_one_w35 (c.a i + e i) (by omega)
    by_cases hodd : (c.a i + e i) % 2 = 1
    · simp only [hodd, ↓reduceIte] at hlte; omega
    · simp only [hodd, ↓reduceIte] at hlte
      have h2n : 2 ^ 1 ∣ c.a i + e i := by omega
      have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp h2n
      omega
  have hd_cases : c.d i = 1 ∨ c.d i = 3 ∨ c.d i = 4 ∨ c.d i = 5 := by
    have := c.hd_pos i; have := hd5 i; omega
  rcases hd_cases with hd1 | hd3 | hd4 | hd5'
  · have he0 : e (nextIdxW35 c.hm i) = 0 := by
      by_contra hne0
      have h3L : 3 ∣ 2 ^ (c.d i) * (c.x (nextIdxW35 c.hm i) + 1) := by
        rw [hx_eq (nextIdxW35 c.hm i)]
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 3 hne0) _) _) _
      rw [hadd, hd1] at h3L
      exact absurd ((Nat.dvd_add_right (dvd_pow_self 3 (by omega))).mp h3L) (by decide)
    rw [hd1, he0]; decide
  · have he0 : e (nextIdxW35 c.hm i) = 0 := by
      by_contra hne0
      have h3L : 3 ∣ 2 ^ (c.d i) * (c.x (nextIdxW35 c.hm i) + 1) := by
        rw [hx_eq (nextIdxW35 c.hm i)]
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 3 hne0) _) _) _
      rw [hadd, hd3] at h3L
      exact absurd ((Nat.dvd_add_right (dvd_pow_self 3 (by omega))).mp h3L) (by decide)
    rw [hd3, he0]; decide
  · have he1 : e (nextIdxW35 c.hm i) ≤ 1 := by
      by_contra hgt1
      have h9L : 9 ∣ 2 ^ (c.d i) * (c.x (nextIdxW35 c.hm i) + 1) := by
        rw [hx_eq (nextIdxW35 c.hm i)]
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
          (Nat.pow_dvd_pow 3 (show 2 ≤ e (nextIdxW35 c.hm i) by omega)) _) _) _
      rw [hadd, hd4] at h9L
      exact absurd ((Nat.dvd_add_right (Nat.pow_dvd_pow 3 hn2)).mp h9L) (by decide)
    rw [hd4]; omega
  · have he0 : e (nextIdxW35 c.hm i) = 0 := by
      by_contra hne0
      have h3L : 3 ∣ 2 ^ (c.d i) * (c.x (nextIdxW35 c.hm i) + 1) := by
        rw [hx_eq (nextIdxW35 c.hm i)]
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 3 hne0) _) _) _
      rw [hadd, hd5'] at h3L
      exact absurd ((Nat.dvd_add_right (dvd_pow_self 3 (by omega))).mp h3L) (by decide)
    rw [hd5', he0]

/-- Kills `ε i = 0` with `c.a i + e i ∈ {1, 2, 4, 6, 8}` for any fixed odd `D ≥ 5, 3 ∤ D`. -/
private lemma kill_small_smooth_n_fixed_D_w35 {m : ℕ} (c : MCircuitW35 m)
    {D : ℕ} (hD5 : 5 ≤ D) (hD_odd : D % 2 = 1) (_hD_nd3 : ¬(3 ∣ D)) {e ε : Fin m → ℕ}
    (hε1 : ∀ j : Fin m, ε j ≤ 1)
    (hx_eq : ∀ j : Fin m, c.x j + 1 = 2 ^ (c.a j) * 3 ^ (e j) * D ^ (ε j)) :
    ∀ i : Fin m, ε i = 0 →
      c.a i + e i ≠ 1 ∧ c.a i + e i ≠ 2 ∧ c.a i + e i ≠ 4 ∧ c.a i + e i ≠ 6 ∧ c.a i + e i ≠ 8 := by
  have hq : ∀ j : Fin m, valleyQuotW35 c j = 3 ^ (e j) * D ^ (ε j) := by
    intro j
    have hv := valley_eq_w35 c j; rw [hx_eq j] at hv
    have hmul : 2 ^ (c.a j) * (3 ^ (e j) * D ^ (ε j)) = 2 ^ (c.a j) * valleyQuotW35 c j := by
      rw [← mul_assoc, ← hv]
    exact (Nat.mul_left_cancel (by positivity : 0 < 2 ^ (c.a j)) hmul).symm
  intro i hε0
  have hs := valley_q_step_w35 c i; rw [hq i, hε0, pow_zero, mul_one, ← pow_add] at hs
  set i1 := nextIdxW35 c.hm i
  have hodd1 := c.hx_odd i1; have hx3_1 := c.hx_ge3 i1
  have h57 := circuit_x_ne_5_7_13_w35 c i1
  have hd_v2 : c.d i = (3 ^ (c.a i + e i) - 1).factorization 2 := by
    rw [hs, Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by omega : ¬(2 ∣ c.x i1)), add_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h1; rw [h1] at hs; norm_num at hs
    have : 2 ≤ 2 ^ (c.d i) := calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (c.d i) := Nat.pow_le_pow_right (by decide) (c.hd_pos i)
    nlinarith
  · intro h2; rw [h2] at hs hd_v2
    have h8 : (3 ^ 2 - 1).factorization 2 = 3 := by
      rw [show (3 ^ 2 - 1 : ℕ) = 2 ^ 3 by decide, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
    rw [h8] at hd_v2; rw [hd_v2] at hs; norm_num at hs; omega
  · intro h4; rw [h4] at hs hd_v2
    have h80 : (3 ^ 4 - 1).factorization 2 = 4 := by
      rw [show (3 ^ 4 - 1 : ℕ) = 2 ^ 4 * 5 by decide, Nat.factorization_mul (by decide) (by decide),
        Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(2 ∣ 5)), add_zero]
    rw [h80] at hd_v2; rw [hd_v2] at hs; norm_num at hs; exact h57.1 (by omega)
  · intro h6; rw [h6] at hs hd_v2
    have h728 : (3 ^ 6 - 1).factorization 2 = 3 := by
      rw [show (3 ^ 6 - 1 : ℕ) = 2 ^ 3 * 91 by decide, Nat.factorization_mul (by decide) (by decide),
        Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(2 ∣ 91)), add_zero]
    rw [h728] at hd_v2; rw [hd_v2] at hs; norm_num at hs
    have hx91 : c.x i1 = 91 := by omega
    have hv1 := hx_eq i1; rw [hx91] at hv1
    have hε1_cases : ε i1 = 0 ∨ ε i1 = 1 := by have := hε1 i1; omega
    rcases hε1_cases with h0 | h1'
    · rw [h0, pow_zero, mul_one] at hv1
      have h23 : 23 ∣ 2 ^ (c.a i1) * 3 ^ (e i1) := ⟨4, by omega⟩
      exact prime_not_dvd_two_pow_mul_three_pow_w35 (by norm_num : Nat.Prime 23) (by decide) h23
    · rw [h1', pow_one] at hv1
      have he1_0 : e i1 = 0 := by
        by_contra hne0
        have : 3 ∣ 92 := by rw [show (92 : ℕ) = 91 + 1 by decide, hv1]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 3 hne0) _) _
        exact absurd this (by decide)
      rw [he1_0, pow_zero, mul_one] at hv1
      have h23 : 23 ∣ D := ((by decide : Nat.Coprime 23 2).pow_right (c.a i1)).dvd_of_dvd_mul_left ⟨4, by omega⟩
      have hD23 : D = 23 := by
        obtain ⟨k, hk⟩ := h23
        have h2a : 2 ≤ 2 ^ (c.a i1) := calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ (c.a i1) := Nat.pow_le_pow_right (by decide) (c.ha_pos i1)
        have : k = 1 := by
          by_contra hne1; have : 3 ≤ k := by omega
          nlinarith
        omega
      have ha1_2 : c.a i1 = 2 := by
        rw [hD23] at hv1
        have h4 : 2 ^ (c.a i1) = 2 ^ 2 := by omega
        exact Nat.pow_right_injective (by decide : 2 ≤ 2) h4
      have hs1 := valley_q_step_w35 c i1; rw [hq i1, h1', pow_one, he1_0, hD23, ha1_2] at hs1; norm_num at hs1
      have hd1_1 : c.d i1 = 1 := by
        by_contra hne1
        have h4d : 4 ∣ 206 := dvd_trans (Nat.pow_dvd_pow 2 (show 2 ≤ c.d i1 by have := c.hd_pos i1; omega))
          ⟨c.x (nextIdxW35 c.hm i1), hs1⟩
        exact absurd h4d (by decide)
      rw [hd1_1] at hs1; norm_num at hs1
      set i2 := nextIdxW35 c.hm i1
      have hx103 : c.x i2 = 103 := by omega
      have hv2 := hx_eq i2; rw [hx103] at hv2
      have hε2_0 : ε i2 = 0 := by
        have : ε i2 = 0 ∨ ε i2 = 1 := by have := hε1 i2; omega
        rcases this with h0' | h1''
        · exact h0'
        · exfalso; rw [h1'', pow_one, hD23] at hv2
          have hdiv : 23 ∣ 104 := ⟨2 ^ (c.a i2) * 3 ^ (e i2), by rw [mul_comm]; omega⟩
          exact absurd hdiv (by decide)
      rw [hε2_0, pow_zero, mul_one] at hv2
      have h13 : 13 ∣ 2 ^ (c.a i2) * 3 ^ (e i2) := ⟨8, by omega⟩
      exact prime_not_dvd_two_pow_mul_three_pow_w35 (by norm_num : Nat.Prime 13) (by decide) h13
  · intro h8; rw [h8] at hs hd_v2
    have h6560 : (3 ^ 8 - 1).factorization 2 = 5 := by
      rw [show (3 ^ 8 - 1 : ℕ) = 2 ^ 5 * 205 by decide, Nat.factorization_mul (by decide) (by decide),
        Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(2 ∣ 205)), add_zero]
    rw [h6560] at hd_v2; rw [hd_v2] at hs; norm_num at hs
    have hx205 : c.x i1 = 205 := by omega
    have hv1 := hx_eq i1; rw [hx205] at hv1
    have hε1_cases : ε i1 = 0 ∨ ε i1 = 1 := by have := hε1 i1; omega
    rcases hε1_cases with h0 | h1'
    · rw [h0, pow_zero, mul_one] at hv1
      have h103 : 103 ∣ 2 ^ (c.a i1) * 3 ^ (e i1) := ⟨2, by omega⟩
      exact prime_not_dvd_two_pow_mul_three_pow_w35 (by norm_num : Nat.Prime 103) (by decide) h103
    · rw [h1', pow_one] at hv1
      have he1_0 : e i1 = 0 := by
        by_contra hne0
        have : 3 ∣ 206 := by rw [show (206 : ℕ) = 205 + 1 by decide, hv1]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 3 hne0) _) _
        exact absurd this (by decide)
      rw [he1_0, pow_zero, mul_one] at hv1
      have h103 : 103 ∣ D := ((by decide : Nat.Coprime 103 2).pow_right (c.a i1)).dvd_of_dvd_mul_left ⟨2, by omega⟩
      have hD103 : D = 103 := by
        obtain ⟨k, hk⟩ := h103
        have h2a : 2 ≤ 2 ^ (c.a i1) := calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ (c.a i1) := Nat.pow_le_pow_right (by decide) (c.ha_pos i1)
        have : k = 1 := by
          by_contra hne1; have : 3 ≤ k := by omega
          nlinarith
        omega
      have ha1_1 : c.a i1 = 1 := by
        rw [hD103] at hv1
        have h2 : 2 ^ (c.a i1) = 2 ^ 1 := by omega
        exact Nat.pow_right_injective (by decide : 2 ≤ 2) h2
      have hs1 := valley_q_step_w35 c i1; rw [hq i1, h1', pow_one, he1_0, hD103, ha1_1] at hs1; norm_num at hs1
      have hodd2 := c.hx_odd (nextIdxW35 c.hm i1)
      have hd1_2 : c.d i1 = 2 := by
        have hne1 : c.d i1 ≠ 1 := fun h => by rw [h] at hs1; omega
        have hlt3 : ¬(3 ≤ c.d i1) := fun h => by
          have h8d : 8 ∣ 308 := dvd_trans (Nat.pow_dvd_pow 2 h) ⟨c.x (nextIdxW35 c.hm i1), hs1⟩
          exact absurd h8d (by decide)
        have := c.hd_pos i1; omega
      rw [hd1_2] at hs1; norm_num at hs1
      set i2 := nextIdxW35 c.hm i1
      have hx77 : c.x i2 = 77 := by omega
      have hv2 := hx_eq i2; rw [hx77] at hv2
      have hε2_0 : ε i2 = 0 := by
        have : ε i2 = 0 ∨ ε i2 = 1 := by have := hε1 i2; omega
        rcases this with h0' | h1''
        · exact h0'
        · exfalso; rw [h1'', pow_one, hD103] at hv2
          have hdiv : 103 ∣ 78 := ⟨2 ^ (c.a i2) * 3 ^ (e i2), by rw [mul_comm]; omega⟩
          exact absurd hdiv (by decide)
      rw [hε2_0, pow_zero, mul_one] at hv2
      have h13 : 13 ∣ 2 ^ (c.a i2) * 3 ^ (e i2) := ⟨6, by omega⟩
      exact prime_not_dvd_two_pow_mul_three_pow_w35 (by norm_num : Nat.Prime 13) (by decide) h13

/-- Kills `D % 8 ∈ {5, 7}` (`3 ∤ D, ε_j ≤ 1, d_j ≤ 5`) cleanly via 2-block partition `P ⊔ Q ⊔ R`. -/
private lemma drop_five_mod8_five_seven_kill_w35 {m : ℕ} (c : MCircuitW35 m)
    {D : ℕ} (h57 : D % 8 = 5 ∨ D % 8 = 7) (hD_nd3 : ¬(3 ∣ D)) (hd5 : ∀ j : Fin m, c.d j ≤ 5)
    {e ε : Fin m → ℕ} (hε1 : ∀ j : Fin m, ε j ≤ 1)
    (hx_eq : ∀ j : Fin m, c.x j + 1 = 2 ^ (c.a j) * 3 ^ (e j) * D ^ (ε j)) : False := by
  have hD5 : 5 ≤ D := by omega
  have hD_odd : D % 2 = 1 := by omega
  have hq : ∀ j : Fin m, valleyQuotW35 c j = 3 ^ (e j) * D ^ (ε j) := by
    intro j
    have hv := valley_eq_w35 c j; rw [hx_eq j] at hv
    have hmul : 2 ^ (c.a j) * (3 ^ (e j) * D ^ (ε j)) = 2 ^ (c.a j) * valleyQuotW35 c j := by
      rw [← mul_assoc, ← hv]
    exact (Nat.mul_left_cancel (by positivity : 0 < 2 ^ (c.a j)) hmul).symm
  have hsmall := kill_small_smooth_n_fixed_D_w35 c hD5 hD_odd hD_nd3 hε1 hx_eq
  classical
  let P : Finset (Fin m) := Finset.univ.filter (fun j => ε j = 1)
  let Q : Finset (Fin m) := P.image (nextIdxW35 c.hm)
  let R : Finset (Fin m) := Finset.univ \ (P ∪ Q)
  let fL : Fin m → ℕ := fun i => 21 * c.d i + 12 * e (nextIdxW35 c.hm i)
  let fR : Fin m → ℕ := fun i => 12 * (c.a i + e i)
  have hP_pair : ∀ j ∈ P, ε (nextIdxW35 c.hm j) = 0 ∧ fL j + fL (nextIdxW35 c.hm j) ≤ fR j + fR (nextIdxW35 c.hm j) := by
    intro j hjP
    have hεj : ε j = 1 := (Finset.mem_filter.mp hjP).2
    set n := c.a j + e j
    have hn1 : 1 ≤ n := by have := c.ha_pos j; omega
    set j1 := nextIdxW35 c.hm j
    have hst : 3 ^ n * D - 1 = 2 ^ (c.d j) * c.x j1 := by
      have hs := valley_q_step_w35 c j; rw [hq j, hεj, pow_one] at hs
      have hmul : 3 ^ (c.a j) * (3 ^ (e j) * D) = 3 ^ n * D := by dsimp only [n]; rw [pow_add]; ring
      rwa [hmul] at hs
    have hadd : 2 ^ (c.d j) * (c.x j1 + 1) = 3 ^ n * D + (2 ^ (c.d j) - 1) := by
      have ha := valley_q_step_add_one_w35 c j; rw [hq j, hεj, pow_one] at ha
      have hmul : 3 ^ (c.a j) * (3 ^ (e j) * D) = 3 ^ n * D := by dsimp only [n]; rw [pow_add]; ring
      rwa [hmul] at ha
    have h1 : 1 ≤ 3 ^ n * D := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
    have h3m := three_pow_mod8_w35 n
    have hmod_lhs : (3 ^ n * D - 1) % 8 = 6 ∨ (3 ^ n * D - 1) % 8 = 4 := by
      have hm : (3 ^ n * D) % 8 = ((3 ^ n % 8) * (D % 8)) % 8 := Nat.mul_mod _ _ 8
      rw [h3m] at hm
      rcases h57 with h5 | h7
      · by_cases he : n % 2 = 0 <;> simp [he, h5] at hm <;> omega
      · by_cases he : n % 2 = 0 <;> simp [he, h7] at hm <;> omega
    have hodd1 := c.hx_odd j1
    have hd12 : c.d j = 1 ∨ c.d j = 2 := by
      rcases hmod_lhs with h6 | h4
      · left; by_contra hne1
        have h4d : 4 ∣ 3 ^ n * D - 1 := by rw [hst]; exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (show 2 ≤ c.d j by have := c.hd_pos j; omega)) _
        omega
      · right
        have hne1 : c.d j ≠ 1 := fun h => by rw [h, pow_one] at hst; omega
        have hlt3 : ¬(3 ≤ c.d j) := fun h => by
          have h8d : 8 ∣ 3 ^ n * D - 1 := by rw [hst]; exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 h) _
          omega
        have := c.hd_pos j; omega
    have hε1_0 : ε j1 = 0 := by
      have : ε j1 = 0 ∨ ε j1 = 1 := by have := hε1 j1; omega
      rcases this with h0 | h1'
      · exact h0
      · exfalso
        have hD_L : D ∣ 2 ^ (c.d j) * (c.x j1 + 1) := by
          rw [hx_eq j1, h1', pow_one]; exact dvd_mul_of_dvd_right (dvd_mul_left D _) _
        rw [hadd] at hD_L
        have hD_2dm1 : D ∣ 2 ^ (c.d j) - 1 := (Nat.dvd_add_right (dvd_mul_left D _)).mp hD_L
        rcases hd12 with hd1 | hd2
        · rw [hd1] at hD_2dm1; have := Nat.le_of_dvd (by decide) hD_2dm1; omega
        · rw [hd2] at hD_2dm1; have := Nat.le_of_dvd (by decide) hD_2dm1; omega
    refine ⟨hε1_0, ?_⟩
    have hv1 := hx_eq j1; rw [hε1_0, pow_zero, mul_one] at hv1
    have hmain : 2 ^ (c.a j1 + c.d j) * 3 ^ (e j1) = 3 ^ n * D + (2 ^ (c.d j) - 1) := by
      have hL : 2 ^ (c.d j) * (c.x j1 + 1) = 2 ^ (c.a j1 + c.d j) * 3 ^ (e j1) := by rw [hv1, pow_add]; ring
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
          rw [hmain]; have : 3 ∣ 3 ^ n * D := dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
          obtain ⟨k, hk⟩ := this; rw [hk]; omega
        have hev := (two_pow_mod3_eq_one_iff_even_w35 (c.a j1 + 1)).mp hmod3; omega
      have ha1_ge3 : 3 ≤ c.a j1 := by
        have h3n : 3 ≤ 3 ^ n := calc 3 = 3 ^ 1 := (pow_one 3).symm
          _ ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) hn1
        have h16 : 16 ≤ 2 ^ (c.a j1 + 1) := by nlinarith
        by_contra hlt3
        have : 2 ^ (c.a j1 + 1) ≤ 8 := calc 2 ^ (c.a j1 + 1) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
          _ = 8 := by decide
        omega
      have hd_j1 : c.d j1 = 1 := by
        have hs1 := valley_q_step_w35 c j1; rw [hq j1, hε1_0, pow_zero, mul_one, he1_0, pow_zero, mul_one] at hs1
        have hodd2 := c.hx_odd (nextIdxW35 c.hm j1); have hx3_2 := c.hx_ge3 (nextIdxW35 c.hm j1)
        have hfac := congrArg (fun t => t.factorization 2) hs1
        rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd (by omega : ¬(2 ∣ c.x (nextIdxW35 c.hm j1))),
          add_zero, two_adic_lte_three_pow_sub_one_w35 (c.a j1) (by omega)] at hfac
        simp only [ha1_odd, ↓reduceIte] at hfac; exact hfac.symm
      have he_j2 : e (nextIdxW35 c.hm j1) = 0 := by
        have hadd1 := valley_q_step_add_one_w35 c j1; rw [hq j1, hε1_0, pow_zero, mul_one, he1_0, pow_zero, mul_one, hd_j1] at hadd1
        by_contra hne0
        have h3L : 3 ∣ 2 ^ 1 * (c.x (nextIdxW35 c.hm j1) + 1) := by
          rw [hx_eq (nextIdxW35 c.hm j1)]
          exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 3 hne0) _) _) _
        rw [hadd1] at h3L
        exact absurd ((Nat.dvd_add_right (dvd_pow_self 3 (by omega))).mp h3L) (by decide)
      dsimp only [fL, fR]
      change 21 * c.d j + 12 * e j1 + (21 * c.d j1 + 12 * e (nextIdxW35 c.hm j1)) ≤
        12 * (c.a j + e j) + 12 * (c.a j1 + e j1)
      rw [hd1, he1_0, hd_j1, he_j2]; omega
    · -- hd2: c.d j = 2! 4 * 2^(a j1) * 3^(e j1) = 3^n * D + 3 ⇒ e j1 = 1 (since n = 1, e1 >= 2 ⇒ 3 | D+1 ⇒ 3 | 2*D-1 = x_j impossible!)
      rw [hd2] at hmain; norm_num at hmain
      have he1_eq1 : e j1 = 1 := by
        have h3R : 3 ∣ 3 ^ n * D + 3 := dvd_add (dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _) dvd_rfl
        have hne0 : e j1 ≠ 0 := by
          intro h0; rw [h0, pow_zero, mul_one] at hmain
          exact absurd (Nat.prime_three.dvd_of_dvd_pow (hmain ▸ h3R)) (by decide)
        have hle1 : e j1 ≤ 1 := by
          by_contra hgt1
          have h9L : 9 ∣ 2 ^ (c.a j1 + 2) * 3 ^ (e j1) :=
            dvd_mul_of_dvd_right (Nat.pow_dvd_pow 3 (show 2 ≤ e j1 by omega)) _
          rw [hmain] at h9L
          by_cases hn2 : 2 ≤ n
          · exact absurd ((Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 hn2) _)).mp h9L) (by decide)
          · have hn1' : n = 1 := by omega
            have ha1 : c.a j = 1 := by have := c.ha_pos j; omega
            have he0 : e j = 0 := by omega
            rw [hn1', pow_one] at h9L
            have h3Dp1 : 3 ∣ D + 1 := by obtain ⟨k, hk⟩ := h9L; exact ⟨k, by omega⟩
            have hvj := hx_eq j; rw [ha1, pow_one, he0, pow_zero, mul_one, hεj, pow_one] at hvj
            have h3xj : 3 ∣ c.x j := by obtain ⟨k, hk⟩ := h3Dp1; exact ⟨2 * k - 1, by omega⟩
            exact circuit_three_not_dvd_x_w35 c j h3xj
        omega
      rw [he1_eq1, pow_one] at hmain
      have ha1_ge2 : 2 ≤ c.a j1 := by
        by_contra hlt2; have ha1 : c.a j1 = 1 := by have := c.ha_pos j1; omega
        rw [ha1] at hmain; norm_num at hmain
        have h3n : 3 ≤ 3 ^ n := calc 3 = 3 ^ 1 := (pow_one 3).symm
          _ ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) hn1
        have : 3 ^ n * D = 21 := by omega
        have h7 : 7 ∣ D := ((by decide : Nat.Coprime 7 3).pow_right n).dvd_of_dvd_mul_left ⟨3, by omega⟩
        have hD7 : D = 7 := by
          obtain ⟨k, hk⟩ := h7
          have : k = 1 := by
            by_contra hne1; have : 2 ≤ k := by omega
            nlinarith
          omega
        have hn1' : n = 1 := by
          rw [hD7] at this; have h3 : 3 ^ n = 3 ^ 1 := by omega
          exact Nat.pow_right_injective (by decide : 2 ≤ 3) h3
        have hsm := hsmall j1 hε1_0; omega
      -- Check n' = a j1 + 1:
      set n1 := c.a j1 + e j1
      have hsm1 := hsmall j1 hε1_0
      have hn1_pos : 1 ≤ n1 := by omega
      have h3le : 21 * c.d j1 + 12 * e (nextIdxW35 c.hm j1) ≤ 105 :=
        smooth_fL_le_105_of_drop_le_five_w35 c hx_eq hD_nd3 hd5 hε1_0 (by omega)
      by_cases hn1_odd : n1 % 2 = 1
      · -- n1 odd ≥ 3 ⇒ d j1 = 1, e j2 = 0 ⇒ LHS = 42 + 12 + 21 = 75, RHS = 12*n + 12*(a1+1):
        -- Need n + a1 + 1 ≥ 7 (if a1 = 2, n = 1 ⇒ 3*D + 3 = 48 ⇒ D = 15, 3 | D impossible! If a1 = 4, n = 1 ⇒ 3*D+3 = 192 ⇒ D=63, 3|D impossible!)
        have hd_j1 : c.d j1 = 1 := by
          have hs1 := valley_q_step_w35 c j1; rw [hq j1, hε1_0, pow_zero, mul_one, ← pow_add] at hs1
          have hodd2 := c.hx_odd (nextIdxW35 c.hm j1); have hx3_2 := c.hx_ge3 (nextIdxW35 c.hm j1)
          have hfac := congrArg (fun t => t.factorization 2) hs1
          rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
            Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd (by omega : ¬(2 ∣ c.x (nextIdxW35 c.hm j1))),
            add_zero, two_adic_lte_three_pow_sub_one_w35 n1 hn1_pos] at hfac
          simp only [hn1_odd, ↓reduceIte] at hfac; exact hfac.symm
        have he_j2 : e (nextIdxW35 c.hm j1) = 0 := by
          have hadd1 := valley_q_step_add_one_w35 c j1; rw [hq j1, hε1_0, pow_zero, mul_one, ← pow_add, hd_j1] at hadd1
          by_contra hne0
          have h3L : 3 ∣ 2 ^ 1 * (c.x (nextIdxW35 c.hm j1) + 1) := by
            rw [hx_eq (nextIdxW35 c.hm j1)]
            exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 3 hne0) _) _) _
          rw [hadd1] at h3L
          exact absurd ((Nat.dvd_add_right (dvd_pow_self 3 (by omega))).mp h3L) (by decide)
        -- Notice 2^(a j1 + 2) * 3 = 3^n * D + 3 ⇒ 3^(n-1) * D = 2^(a j1 + 2) - 1!
        -- Since n1 = a j1 + 1 is odd, a j1 is EVEN, so 3 ∣ 2^(a j1 + 2) - 1, forcing n ≥ 2!
        have hn_ge2 : 2 ≤ n := by
          by_contra hlt2; have hn1' : n = 1 := by omega
          rw [hn1', pow_one] at hmain
          have hD_eq : D = 2 ^ (c.a j1 + 2) - 1 := by omega
          have h3_sub : 3 ∣ 2 ^ (c.a j1 + 2) - 1 := by
            have := (two_pow_mod3_eq_one_iff_even_w35 (c.a j1 + 2)).mpr (by omega)
            have : 1 ≤ 2 ^ (c.a j1 + 2) := Nat.one_le_pow _ _ (by decide); omega
          exact hD_nd3 (hD_eq ▸ h3_sub)
        -- If a j1 = 2: 2^4 - 1 = 15 = 3*5 ⇒ n = 2, D = 5, x j1 = 11 -> x j2 = 13 (dead!)
        have ha1_ge4 : 4 ≤ c.a j1 := by
          by_contra hlt4; have ha2 : c.a j1 = 2 := by omega
          have hs1 := valley_q_step_w35 c j1; rw [hq j1, hε1_0, pow_zero, mul_one, ← pow_add, show c.a j1 + e j1 = 3 by omega, hd_j1] at hs1
          norm_num at hs1
          exact (circuit_x_ne_5_7_13_w35 c (nextIdxW35 c.hm j1)).2.2 (by omega)
        dsimp only [fL, fR]
        change 21 * c.d j + 12 * e j1 + (21 * c.d j1 + 12 * e (nextIdxW35 c.hm j1)) ≤
          12 * (c.a j + e j) + 12 * (c.a j1 + e j1)
        rw [hd2, he1_eq1, hd_j1, he_j2]; omega
      · -- n1 even ⇒ n1 ∉ {2,4,6,8} ⇒ n1 ≥ 10 ⇒ a j1 ≥ 9!
        -- Wait: fL j + fL j1 = (42 + 12) + fL j1 ≤ 54 + 105 = 159!
        -- fR j + fR j1 = 12*n + 12*n1 ≥ 12 + 12*n1! For n1 ≥ 14: 12 + 12*14 = 180 ≥ 159!
        -- Remaining n1 ∈ {10, 12}:
        --   n1 = 10: d j1 = 3, e j2 = 0 ⇒ LHS = 54 + 63 = 117 ≤ 12 + 120 = 132!
        --   n1 = 12: d j1 = 4, e j2 ≤ 1 ⇒ LHS ≤ 54 + 96 = 150 ≤ 12 + 144 = 156!
        have hn1_ge10 : 10 ≤ n1 := by omega
        by_cases hn1_10 : n1 = 10
        · have hd_j1 : c.d j1 = 3 := by
            have hs1 := valley_q_step_w35 c j1
            rw [hq j1, hε1_0, pow_zero, mul_one, ← pow_add, show c.a j1 + e j1 = 10 by omega] at hs1
            have hodd2 := c.hx_odd (nextIdxW35 c.hm j1); have hx3_2 := c.hx_ge3 (nextIdxW35 c.hm j1)
            have hfac := congrArg (fun t => t.factorization 2) hs1
            rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
              Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
              Nat.factorization_eq_zero_of_not_dvd (by omega : ¬(2 ∣ c.x (nextIdxW35 c.hm j1))),
              add_zero, two_adic_lte_three_pow_sub_one_w35 10 (by decide)] at hfac
            have h10 : (10 : ℕ).factorization 2 = 1 := by
              rw [show (10 : ℕ) = 2 ^ 1 * 5 by decide, Nat.factorization_mul (by decide) (by decide),
                Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
                Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(2 ∣ 5)), add_zero]
            simp only [show ¬(10 % 2 = 1) by decide, ↓reduceIte, h10] at hfac; omega
          have he_j2 : e (nextIdxW35 c.hm j1) = 0 := by
            have hadd1 := valley_q_step_add_one_w35 c j1
            rw [hq j1, hε1_0, pow_zero, mul_one, ← pow_add, show c.a j1 + e j1 = 10 by omega, hd_j1] at hadd1
            by_contra hne0
            have h3L : 3 ∣ 2 ^ 3 * (c.x (nextIdxW35 c.hm j1) + 1) := by
              rw [hx_eq (nextIdxW35 c.hm j1)]
              exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 3 hne0) _) _) _
            rw [hadd1] at h3L
            exact absurd ((Nat.dvd_add_right (dvd_pow_self 3 (by decide))).mp h3L) (by decide)
          dsimp only [fL, fR]
          change 21 * c.d j + 12 * e j1 + (21 * c.d j1 + 12 * e (nextIdxW35 c.hm j1)) ≤
            12 * (c.a j + e j) + 12 * (c.a j1 + e j1)
          rw [hd2, he1_eq1, hd_j1, he_j2]; omega
        · by_cases hn1_12 : n1 = 12
          · have hd_j1 : c.d j1 = 4 := by
              have hs1 := valley_q_step_w35 c j1
              rw [hq j1, hε1_0, pow_zero, mul_one, ← pow_add, show c.a j1 + e j1 = 12 by omega] at hs1
              have hodd2 := c.hx_odd (nextIdxW35 c.hm j1); have hx3_2 := c.hx_ge3 (nextIdxW35 c.hm j1)
              have hfac := congrArg (fun t => t.factorization 2) hs1
              rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
                Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
                Nat.factorization_eq_zero_of_not_dvd (by omega : ¬(2 ∣ c.x (nextIdxW35 c.hm j1))),
                add_zero, two_adic_lte_three_pow_sub_one_w35 12 (by decide)] at hfac
              have h12 : (12 : ℕ).factorization 2 = 2 := by
                rw [show (12 : ℕ) = 2 ^ 2 * 3 by decide, Nat.factorization_mul (by decide) (by decide),
                  Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
                  Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(2 ∣ 3)), add_zero]
              simp only [show ¬(12 % 2 = 1) by decide, ↓reduceIte, h12] at hfac; omega
            have he_j2 : e (nextIdxW35 c.hm j1) ≤ 1 := by
              have hadd1 := valley_q_step_add_one_w35 c j1
              rw [hq j1, hε1_0, pow_zero, mul_one, ← pow_add, show c.a j1 + e j1 = 12 by omega, hd_j1] at hadd1
              by_contra hgt1
              have h9L : 9 ∣ 2 ^ 4 * (c.x (nextIdxW35 c.hm j1) + 1) := by
                rw [hx_eq (nextIdxW35 c.hm j1)]
                exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
                  (Nat.pow_dvd_pow 3 (show 2 ≤ e (nextIdxW35 c.hm j1) by omega)) _) _) _
              rw [hadd1] at h9L
              exact absurd ((Nat.dvd_add_right (Nat.pow_dvd_pow 3 (show 2 ≤ 12 by decide))).mp h9L) (by decide)
            dsimp only [fL, fR]
            change 21 * c.d j + 12 * e j1 + (21 * c.d j1 + 12 * e (nextIdxW35 c.hm j1)) ≤
              12 * (c.a j + e j) + 12 * (c.a j1 + e j1)
            rw [hd2, he1_eq1, hd_j1]; omega
          · have hn1_ge14 : 14 ≤ n1 := by omega
            dsimp only [fL, fR]
            change 21 * c.d j + 12 * e j1 + (21 * c.d j1 + 12 * e (nextIdxW35 c.hm j1)) ≤
              12 * (c.a j + e j) + 12 * (c.a j1 + e j1)
            rw [hd2, he1_eq1]; omega
  -- Sum over P ⊔ Q ⊔ R:
  have hdisj_PQ : Disjoint P Q := Finset.disjoint_left.mpr (fun x hxP hxQ => by
    obtain ⟨j, hjP, rfl⟩ := Finset.mem_image.mp hxQ
    have h0 := (hP_pair j hjP).1
    have h1 := (Finset.mem_filter.mp hxP).2; omega)
  have hR_pt : ∀ i ∈ R, fL i ≤ fR i := by
    intro i hiR
    have hnotP : i ∉ P := fun h => (Finset.mem_sdiff.mp hiR).2 (Finset.mem_union_left Q h)
    have hε0 : ε i = 0 := by
      have : ε i = 0 ∨ ε i = 1 := by have := hε1 i; omega
      rcases this with h0 | h1; · exact h0
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩ : i ∈ P) hnotP
    have hsm := hsmall i hε0
    by_cases hodd : (c.a i + e i) % 2 = 1
    · have h3 : 3 ≤ c.a i + e i := by omega
      have hs := valley_q_step_w35 c i; rw [hq i, hε0, pow_zero, mul_one, ← pow_add] at hs
      have hodd1 := c.hx_odd (nextIdxW35 c.hm i); have hx3_1 := c.hx_ge3 (nextIdxW35 c.hm i)
      have hd1 : c.d i = 1 := by
        have hfac := congrArg (fun t => t.factorization 2) hs
        rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd (by omega : ¬(2 ∣ c.x (nextIdxW35 c.hm i))),
          add_zero, two_adic_lte_three_pow_sub_one_w35 (c.a i + e i) (by omega)] at hfac
        simp only [hodd, ↓reduceIte] at hfac; exact hfac.symm
      have he1 : e (nextIdxW35 c.hm i) = 0 := by
        have hadd := valley_q_step_add_one_w35 c i; rw [hq i, hε0, pow_zero, mul_one, ← pow_add, hd1] at hadd
        by_contra hne0
        have h3L : 3 ∣ 2 ^ 1 * (c.x (nextIdxW35 c.hm i) + 1) := by
          rw [hx_eq (nextIdxW35 c.hm i)]
          exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 3 hne0) _) _) _
        rw [hadd] at h3L
        exact absurd ((Nat.dvd_add_right (dvd_pow_self 3 (by omega))).mp h3L) (by decide)
      dsimp only [fL, fR]; rw [hd1, he1]; omega
    · have h10 : 10 ≤ c.a i + e i := by have := c.ha_pos i; omega
      have hle := smooth_fL_le_105_of_drop_le_five_w35 c hx_eq hD_nd3 hd5 hε0 (by omega)
      dsimp only [fL, fR]; omega
  have hbij := nextIdx_bijective_w35 c.hm
  have hsum_PQ : (∑ i ∈ P ∪ Q, fL i) ≤ ∑ i ∈ P ∪ Q, fR i := by
    rw [Finset.sum_union hdisj_PQ, Finset.sum_union hdisj_PQ]
    rw [Finset.sum_image (fun x _ y _ h => hbij.1 h), Finset.sum_image (fun x _ y _ h => hbij.1 h)]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun j hjP => (hP_pair j hjP).2)
  have hsum_R : (∑ i ∈ R, fL i) ≤ ∑ i ∈ R, fR i := Finset.sum_le_sum (fun i hiR => hR_pt i hiR)
  have hdisj_R : Disjoint (P ∪ Q) R := disjoint_sdiff_self_right
  have hunion : (P ∪ Q) ∪ R = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
  have htot : (∑ i : Fin m, fL i) ≤ ∑ i : Fin m, fR i := by
    rw [← hunion, Finset.sum_union hdisj_R, Finset.sum_union hdisj_R]; exact Nat.add_le_add hsum_PQ hsum_R
  have hsum_e : (∑ i : Fin m, e (nextIdxW35 c.hm i)) = ∑ i : Fin m, e i :=
    Fintype.sum_bijective (nextIdxW35 c.hm) hbij _ _ (fun _ => rfl)
  dsimp only [fL, fR] at htot
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_e,
    ← Finset.mul_sum, Finset.sum_add_distrib, mul_add] at htot
  have h4K := circuit_four_K_lt_seven_B_w35 c
  dsimp only [circuitSumAW35, circuitSumDW35] at h4K
  omega

/-- Helper: `D % 8 ∈ {1, 3}`, `3 ∤ D`, `11 ≤ D` forces `3 ≤ c.d j` AND `ε (next j) = 0` when `c.d j ≤ 5`! -/
private lemma mod8_one_three_d_in_345_and_next_smooth_w35 {m : ℕ} (c : MCircuitW35 m)
    {D : ℕ} (h13 : D % 8 = 1 ∨ D % 8 = 3) (hD_nd3 : ¬(3 ∣ D)) (hD11 : 11 ≤ D)
    (hd5 : ∀ j : Fin m, c.d j ≤ 5) {e ε : Fin m → ℕ}
    (hε1 : ∀ j : Fin m, ε j ≤ 1)
    (hx_eq : ∀ j : Fin m, c.x j + 1 = 2 ^ (c.a j) * 3 ^ (e j) * D ^ (ε j))
    {j : Fin m} (hεj : ε j = 1) :
    (c.d j = 3 ∨ c.d j = 4 ∨ c.d j = 5) ∧ ε (nextIdxW35 c.hm j) = 0 := by
  have hq : valleyQuotW35 c j = 3 ^ (e j) * D := by
    have hv := valley_eq_w35 c j; rw [hx_eq j, hεj, pow_one] at hv
    have hmul : 2 ^ (c.a j) * (3 ^ (e j) * D) = 2 ^ (c.a j) * valleyQuotW35 c j := by
      rw [← mul_assoc, ← hv]
    exact (Nat.mul_left_cancel (by positivity : 0 < 2 ^ (c.a j)) hmul).symm
  set n := c.a j + e j
  set j1 := nextIdxW35 c.hm j
  have hst : 3 ^ n * D - 1 = 2 ^ (c.d j) * c.x j1 := by
    have hs := valley_q_step_w35 c j; rw [hq] at hs
    have hmul : 3 ^ (c.a j) * (3 ^ (e j) * D) = 3 ^ n * D := by dsimp only [n]; rw [pow_add]; ring
    rwa [hmul] at hs
  have hadd : 2 ^ (c.d j) * (c.x j1 + 1) = 3 ^ n * D + (2 ^ (c.d j) - 1) := by
    have ha := valley_q_step_add_one_w35 c j; rw [hq] at ha
    have hmul : 3 ^ (c.a j) * (3 ^ (e j) * D) = 3 ^ n * D := by dsimp only [n]; rw [pow_add]; ring
    rwa [hmul] at ha
  have h3m := three_pow_mod8_w35 n
  -- Rule out c.d j = 1 (forces (3^n * D) % 8 = 3 ⇒ n odd & D≡1, or n even & D≡3 ⇒ 2*x1 + 1 ≡ 3 mod 8 ⇒ x1 ≡ 1 mod 4 ⇒ a1=1, e1=0, D1=1 ⇒ x1 = 1 < 3!)
  have hd_ge3 : 3 ≤ c.d j := by
    have hodd1 := c.hx_odd j1
    have h1 : 1 ≤ 3 ^ n * D := Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by omega))
    have hmod_prod : (3 ^ n * D) % 8 = 1 ∨ (3 ^ n * D) % 8 = 3 := by
      have hm : (3 ^ n * D) % 8 = ((3 ^ n % 8) * (D % 8)) % 8 := Nat.mul_mod _ _ 8
      rw [h3m] at hm
      rcases h13 with h1' | h3'
      · by_cases he : n % 2 = 0 <;> simp [he, h1'] at hm <;> omega
      · by_cases he : n % 2 = 0 <;> simp [he, h3'] at hm <;> omega
    rcases hmod_prod with hm1 | hm3
    · have h8d : 8 ∣ 2 ^ (c.d j) * c.x j1 := by rw [← hst]; omega
      have hcop : Nat.Coprime 8 (c.x j1) := by
        simpa using ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega : ¬(2 ∣ c.x j1))).pow_left 3
      have h8p : 2 ^ 3 ∣ 2 ^ (c.d j) := hcop.dvd_of_dvd_mul_right h8d
      have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by positivity)).mp h8p
      rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same] at hle; exact hle
    · exfalso
      have hd1 : c.d j = 1 := by
        by_contra hne1
        have h4d : 4 ∣ 3 ^ n * D - 1 := by
          rw [hst]; exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (show 2 ≤ c.d j by have := c.hd_pos j; omega)) _
        omega
      rw [hd1] at hadd; norm_num at hadd
      have hε1_0 : ε j1 = 0 := by
        have : ε j1 = 0 ∨ ε j1 = 1 := by have := hε1 j1; omega
        rcases this with h0 | h1'; · exact h0
        · exfalso
          have hD_L : D ∣ 2 * (c.x j1 + 1) := by rw [hx_eq j1, h1', pow_one]; exact dvd_mul_of_dvd_right (dvd_mul_left D _) _
          rw [hadd] at hD_L
          have hD1 : D ∣ 1 := (Nat.dvd_add_right (dvd_mul_left D _)).mp hD_L
          have := Nat.le_of_dvd (by decide) hD1; omega
      have he1_0 : e j1 = 0 := by
        by_contra hne0
        have h3L : 3 ∣ 2 * (c.x j1 + 1) := by
          rw [hx_eq j1]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 3 hne0) _) _) _
        rw [hadd] at h3L
        exact absurd ((Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_pow_self 3 (by have := c.ha_pos j; omega)) _)).mp h3L) (by decide)
      have hv1 := hx_eq j1; rw [hε1_0, pow_zero, mul_one, he1_0, pow_zero, mul_one] at hv1
      rw [hv1] at hadd
      have ha1_1 : c.a j1 = 1 := by
        by_contra hne1
        have h4 : 4 ∣ 2 ^ (c.a j1) := Nat.pow_dvd_pow 2 (show 2 ≤ c.a j1 by have := c.ha_pos j1; omega)
        have h8 : 8 ∣ 2 * 2 ^ (c.a j1) := by obtain ⟨k, hk⟩ := h4; exact ⟨k, by omega⟩
        rw [hadd] at h8; omega
      rw [ha1_1, pow_one] at hv1; have := c.hx_ge3 j1; omega
  have hd345 : c.d j = 3 ∨ c.d j = 4 ∨ c.d j = 5 := by have := hd5 j; omega
  have hε1_0 : ε j1 = 0 := by
    have : ε j1 = 0 ∨ ε j1 = 1 := by have := hε1 j1; omega
    rcases this with h0 | h1'; · exact h0
    · exfalso
      have hD_L : D ∣ 2 ^ (c.d j) * (c.x j1 + 1) := by
        rw [hx_eq j1, h1', pow_one]; exact dvd_mul_of_dvd_right (dvd_mul_left D _) _
      rw [hadd] at hD_L
      have hD_2dm1 : D ∣ 2 ^ (c.d j) - 1 := (Nat.dvd_add_right (dvd_mul_left D _)).mp hD_L
      rcases hd345 with hd3 | hd4 | hd5'
      · rw [hd3] at hD_2dm1; have := Nat.le_of_dvd (by decide) hD_2dm1; omega
      · rw [hd4] at hD_2dm1
        have hle := Nat.le_of_dvd (by decide) hD_2dm1
        have hne11 : D ≠ 11 := fun h => by subst h; exact absurd hD_2dm1 (by decide)
        omega
      · rw [hd5'] at hD_2dm1
        rcases (by norm_num : Nat.Prime 31).eq_one_or_self_of_dvd D (by simpa using hD_2dm1) with h1 | h31 <;> omega
  exact ⟨hd345, hε1_0⟩

/-- `d_j = 3` and `d_j = 5` ALWAYS satisfy 2-block `fL(j) + fL(next j) ≤ fR(j) + fR(next j)`! -/
private lemma drop_five_d3_d5_block_w35 {m : ℕ} (c : MCircuitW35 m)
    {D : ℕ} (_h13 : D % 8 = 1 ∨ D % 8 = 3) (hD_nd3 : ¬(3 ∣ D)) (hD11 : 11 ≤ D)
    {e ε : Fin m → ℕ} (hε1 : ∀ j : Fin m, ε j ≤ 1)
    (hx_eq : ∀ j : Fin m, c.x j + 1 = 2 ^ (c.a j) * 3 ^ (e j) * D ^ (ε j))
    {j : Fin m} (hεj : ε j = 1) (hε1_0 : ε (nextIdxW35 c.hm j) = 0)
    (hd35 : c.d j = 3 ∨ c.d j = 5) :
    21 * c.d j + 12 * e (nextIdxW35 c.hm j) +
      (21 * c.d (nextIdxW35 c.hm j) + 12 * e (nextIdxW35 c.hm (nextIdxW35 c.hm j))) ≤
      12 * (c.a j + e j) + 12 * (c.a (nextIdxW35 c.hm j) + e (nextIdxW35 c.hm j)) := by
  have hq : ∀ i : Fin m, valleyQuotW35 c i = 3 ^ (e i) * D ^ (ε i) := by
    intro i
    have hv := valley_eq_w35 c i; rw [hx_eq i] at hv
    have hmul : 2 ^ (c.a i) * (3 ^ (e i) * D ^ (ε i)) = 2 ^ (c.a i) * valleyQuotW35 c i := by
      rw [← mul_assoc, ← hv]
    exact (Nat.mul_left_cancel (by positivity : 0 < 2 ^ (c.a i)) hmul).symm
  set n := c.a j + e j
  have hn1 : 1 ≤ n := by have := c.ha_pos j; omega
  set j1 := nextIdxW35 c.hm j
  set j2 := nextIdxW35 c.hm j1
  have hadd : 2 ^ (c.d j) * (c.x j1 + 1) = 3 ^ n * D + (2 ^ (c.d j) - 1) := by
    have ha := valley_q_step_add_one_w35 c j; rw [hq j, hεj, pow_one] at ha
    have hmul : 3 ^ (c.a j) * (3 ^ (e j) * D) = 3 ^ n * D := by dsimp only [n]; rw [pow_add]; ring
    rwa [hmul] at ha
  have hv1 := hx_eq j1; rw [hε1_0, pow_zero, mul_one] at hv1
  have hmain : 2 ^ (c.a j1 + c.d j) * 3 ^ (e j1) = 3 ^ n * D + (2 ^ (c.d j) - 1) := by
    have hL : 2 ^ (c.d j) * (c.x j1 + 1) = 2 ^ (c.a j1 + c.d j) * 3 ^ (e j1) := by rw [hv1, pow_add]; ring
    rw [← hL, hadd]
  have he1_0 : e j1 = 0 := by
    by_contra hne0
    have h3L : 3 ∣ 2 ^ (c.a j1 + c.d j) * 3 ^ (e j1) := dvd_mul_of_dvd_right (dvd_pow_self 3 hne0) _
    rw [hmain] at h3L
    have h3s : 3 ∣ 2 ^ (c.d j) - 1 := (Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _)).mp h3L
    rcases hd35 with hd3 | hd5'
    · rw [hd3] at h3s; exact absurd h3s (by decide)
    · rw [hd5'] at h3s; exact absurd h3s (by decide)
  rw [he1_0, pow_zero, mul_one] at hmain hv1
  have ha1_odd : c.a j1 % 2 = 1 := by
    have hmod3 : 2 ^ (c.a j1 + c.d j) % 3 = 1 := by
      rw [hmain]; have h3d : 3 ∣ 3 ^ n * D := dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
      obtain ⟨k, hk⟩ := h3d; rw [hk]
      rcases hd35 with hd3 | hd5'
      · rw [hd3]; omega
      · rw [hd5']; omega
    have hev := (two_pow_mod3_eq_one_iff_even_w35 (c.a j1 + c.d j)).mp hmod3
    rcases hd35 with hd3 | hd5' <;> omega
  have ha1_ne1 : c.a j1 ≠ 1 := by
    intro h1; rw [h1, pow_one] at hv1; have := c.hx_ge3 j1; omega
  have ha1_ne3 : c.a j1 ≠ 3 := by
    intro h3; rw [h3] at hv1; norm_num at hv1
    exact (circuit_x_ne_5_7_13_w35 c j1).2.1 (by omega)
  have hd_j1 : c.d j1 = 1 := by
    have hs1 := valley_q_step_w35 c j1; rw [hq j1, hε1_0, pow_zero, mul_one, he1_0, pow_zero, mul_one] at hs1
    change 3 ^ (c.a j1) - 1 = 2 ^ (c.d j1) * c.x j2 at hs1
    have hodd2 := c.hx_odd j2; have hx3_2 := c.hx_ge3 j2
    have hfac := congrArg (fun t => t.factorization 2) hs1
    rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by omega : ¬(2 ∣ c.x j2)),
      add_zero, two_adic_lte_three_pow_sub_one_w35 (c.a j1) (c.ha_pos j1)] at hfac
    simp only [ha1_odd, ↓reduceIte] at hfac; exact hfac.symm
  have he_j2 : e j2 = 0 := by
    have hadd1 := valley_q_step_add_one_w35 c j1; rw [hq j1, hε1_0, pow_zero, mul_one, he1_0, pow_zero, mul_one, hd_j1] at hadd1
    by_contra hne0
    have h3L : 3 ∣ 2 ^ 1 * (c.x j2 + 1) := by
      rw [hx_eq j2]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 3 hne0) _) _) _
    rw [hadd1] at h3L
    exact absurd ((Nat.dvd_add_right (dvd_pow_self 3 (by have := c.ha_pos j1; omega))).mp h3L) (by decide)
  have hs1 := valley_q_step_w35 c j1; rw [hq j1, hε1_0, pow_zero, mul_one, he1_0, pow_zero, mul_one, hd_j1] at hs1
  change 3 ^ (c.a j1) - 1 = 2 ^ 1 * c.x j2 at hs1
  rcases hd35 with hd3 | hd5'
  · rw [hd3] at hmain; norm_num at hmain
    have ha1_ge7 : 7 ≤ c.a j1 := by
      by_contra hlt7; have ha5 : c.a j1 = 5 := by omega
      rw [ha5] at hmain hs1; norm_num at hmain hs1
      have h83 : 83 ∣ D := ((by decide : Nat.Coprime 83 3).pow_right n).dvd_of_dvd_mul_left ⟨3, by omega⟩
      have hD83 : D = 83 := by
        obtain ⟨k, hk⟩ := h83
        have h3n : 3 ≤ 3 ^ n := calc 3 = 3 ^ 1 := (pow_one 3).symm
          _ ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) hn1
        have : k = 1 := by
          by_contra hne1; have : 2 ≤ k := by omega
          nlinarith
        omega
      have hx121 : c.x j2 = 121 := by omega
      have hv2 := hx_eq j2; rw [hx121] at hv2
      have hε2_0 : ε j2 = 0 := by
        have : ε j2 = 0 ∨ ε j2 = 1 := by have := hε1 j2; omega
        rcases this with h0 | h1'; · exact h0
        · exfalso; rw [h1', pow_one, hD83] at hv2
          have hdiv : 83 ∣ 122 := ⟨2 ^ (c.a j2) * 3 ^ (e j2), by rw [mul_comm]; omega⟩
          exact absurd hdiv (by decide)
      rw [hε2_0, pow_zero, mul_one] at hv2
      have h61 : 61 ∣ 2 ^ (c.a j2) * 3 ^ (e j2) := ⟨2, by omega⟩
      exact prime_not_dvd_two_pow_mul_three_pow_w35 (by norm_num : Nat.Prime 61) (by decide) h61
    change 21 * c.d j + 12 * e j1 + (21 * c.d j1 + 12 * e j2) ≤ 12 * (c.a j + e j) + 12 * (c.a j1 + e j1)
    rw [hd3, he1_0, hd_j1, he_j2]; omega
  · rw [hd5'] at hmain; norm_num at hmain
    have ha1_ge11 : 11 ≤ c.a j1 := by
      by_contra hlt11
      have hcases : c.a j1 = 5 ∨ c.a j1 = 7 ∨ c.a j1 = 9 := by omega
      rcases hcases with ha5 | ha7 | ha9
      · rw [ha5] at hmain hs1; norm_num at hmain hs1
        have h331 : 331 ∣ D := ((by decide : Nat.Coprime 331 3).pow_right n).dvd_of_dvd_mul_left ⟨3, by omega⟩
        have hD331 : D = 331 := by
          obtain ⟨k, hk⟩ := h331
          have h3n : 3 ≤ 3 ^ n := calc 3 = 3 ^ 1 := (pow_one 3).symm
            _ ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) hn1
          have : k = 1 := by
            by_contra hne1; have : 2 ≤ k := by omega
            nlinarith
          omega
        have hx121 : c.x j2 = 121 := by omega
        have hv2 := hx_eq j2; rw [hx121] at hv2
        have hε2_0 : ε j2 = 0 := by
          have : ε j2 = 0 ∨ ε j2 = 1 := by have := hε1 j2; omega
          rcases this with h0 | h1'; · exact h0
          · exfalso; rw [h1', pow_one, hD331] at hv2
            have hdiv : 331 ∣ 122 := ⟨2 ^ (c.a j2) * 3 ^ (e j2), by rw [mul_comm]; omega⟩
            exact absurd hdiv (by decide)
        rw [hε2_0, pow_zero, mul_one] at hv2
        have h61 : 61 ∣ 2 ^ (c.a j2) * 3 ^ (e j2) := ⟨2, by omega⟩
        exact prime_not_dvd_two_pow_mul_three_pow_w35 (by norm_num : Nat.Prime 61) (by decide) h61
      · rw [ha7] at hmain hs1; norm_num at hmain hs1
        have h1355 : 1355 ∣ D := ((by decide : Nat.Coprime 1355 3).pow_right n).dvd_of_dvd_mul_left ⟨3, by omega⟩
        have hD1355 : D = 1355 := by
          obtain ⟨k, hk⟩ := h1355
          have h3n : 3 ≤ 3 ^ n := calc 3 = 3 ^ 1 := (pow_one 3).symm
            _ ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) hn1
          have : k = 1 := by
            by_contra hne1; have : 2 ≤ k := by omega
            nlinarith
          omega
        have hx1093 : c.x j2 = 1093 := by omega
        have hv2 := hx_eq j2; rw [hx1093] at hv2
        have hε2_0 : ε j2 = 0 := by
          have : ε j2 = 0 ∨ ε j2 = 1 := by have := hε1 j2; omega
          rcases this with h0 | h1'; · exact h0
          · exfalso; rw [h1', pow_one, hD1355] at hv2
            have hdiv : 1355 ∣ 1094 := ⟨2 ^ (c.a j2) * 3 ^ (e j2), by rw [mul_comm]; omega⟩
            exact absurd hdiv (by decide)
        rw [hε2_0, pow_zero, mul_one] at hv2
        have h547 : 547 ∣ 2 ^ (c.a j2) * 3 ^ (e j2) := ⟨2, by omega⟩
        exact prime_not_dvd_two_pow_mul_three_pow_w35 (by norm_num : Nat.Prime 547) (by decide) h547
      · rw [ha9] at hmain hs1; norm_num at hmain hs1
        have h1817 : 1817 ∣ D := ((by decide : Nat.Coprime 1817 3).pow_right n).dvd_of_dvd_mul_left ⟨9, by omega⟩
        have hD1817 : D = 1817 := by
          obtain ⟨k, hk⟩ := h1817
          have h9 : 9 ∣ 3 ^ n := by
            have : 9 ∣ 3 ^ n * D := ⟨1817, by omega⟩
            exact (Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hD_nd3)).dvd_of_dvd_mul_right this
          have h3n9 : 9 ≤ 3 ^ n := Nat.le_of_dvd (by positivity) h9
          have : k = 1 := by
            by_contra hne1; have : 2 ≤ k := by omega
            nlinarith
          omega
        have hx9841 : c.x j2 = 9841 := by omega
        have hv2 := hx_eq j2; rw [hx9841] at hv2
        have hε2_0 : ε j2 = 0 := by
          have : ε j2 = 0 ∨ ε j2 = 1 := by have := hε1 j2; omega
          rcases this with h0 | h1'; · exact h0
          · exfalso; rw [h1', pow_one, hD1817] at hv2
            have hdiv : 1817 ∣ 9842 := ⟨2 ^ (c.a j2) * 3 ^ (e j2), by rw [mul_comm]; omega⟩
            exact absurd hdiv (by decide)
        rw [hε2_0, pow_zero, mul_one] at hv2
        have h7 : 7 ∣ 2 ^ (c.a j2) * 3 ^ (e j2) := ⟨1406, by omega⟩
        exact prime_not_dvd_two_pow_mul_three_pow_w35 (by norm_num : Nat.Prime 7) (by decide) h7
    change 21 * c.d j + 12 * e j1 + (21 * c.d j1 + 12 * e j2) ≤ 12 * (c.a j + e j) + 12 * (c.a j1 + e j1)
    rw [hd5', he1_0, hd_j1, he_j2]; omega

/-- `d_j = 4, n ≥ 2` ALWAYS satisfies 2-block `fL(j) + fL(next j) ≤ fR(j) + fR(next j)`! -/
private lemma drop_five_d4_n_ge2_block_w35 {m : ℕ} (c : MCircuitW35 m)
    {D : ℕ} (hD_nd3 : ¬(3 ∣ D)) (hd5 : ∀ j : Fin m, c.d j ≤ 5)
    {e ε : Fin m → ℕ} (hε1 : ∀ j : Fin m, ε j ≤ 1)
    (hx_eq : ∀ j : Fin m, c.x j + 1 = 2 ^ (c.a j) * 3 ^ (e j) * D ^ (ε j))
    (hsmall : ∀ i : Fin m, ε i = 0 →
      c.a i + e i ≠ 1 ∧ c.a i + e i ≠ 2 ∧ c.a i + e i ≠ 4 ∧ c.a i + e i ≠ 6 ∧ c.a i + e i ≠ 8)
    {j : Fin m} (hεj : ε j = 1) (hε1_0 : ε (nextIdxW35 c.hm j) = 0)
    (hd4 : c.d j = 4) (hn2 : 2 ≤ c.a j + e j) :
    21 * c.d j + 12 * e (nextIdxW35 c.hm j) +
      (21 * c.d (nextIdxW35 c.hm j) + 12 * e (nextIdxW35 c.hm (nextIdxW35 c.hm j))) ≤
      12 * (c.a j + e j) + 12 * (c.a (nextIdxW35 c.hm j) + e (nextIdxW35 c.hm j)) := by
  have hq : ∀ i : Fin m, valleyQuotW35 c i = 3 ^ (e i) * D ^ (ε i) := by
    intro i
    have hv := valley_eq_w35 c i; rw [hx_eq i] at hv
    have hmul : 2 ^ (c.a i) * (3 ^ (e i) * D ^ (ε i)) = 2 ^ (c.a i) * valleyQuotW35 c i := by
      rw [← mul_assoc, ← hv]
    exact (Nat.mul_left_cancel (by positivity : 0 < 2 ^ (c.a i)) hmul).symm
  set n := c.a j + e j
  set j1 := nextIdxW35 c.hm j
  set j2 := nextIdxW35 c.hm j1
  have hadd : 2 ^ 4 * (c.x j1 + 1) = 3 ^ n * D + 15 := by
    have ha := valley_q_step_add_one_w35 c j; rw [hq j, hεj, pow_one, hd4] at ha
    have hmul : 3 ^ (c.a j) * (3 ^ (e j) * D) = 3 ^ n * D := by dsimp only [n]; rw [pow_add]; ring
    rw [hmul] at ha; norm_num at ha; exact ha
  have hv1 := hx_eq j1; rw [hε1_0, pow_zero, mul_one] at hv1
  have hmain : 2 ^ (c.a j1 + 4) * 3 ^ (e j1) = 3 ^ n * D + 15 := by
    have hL : 2 ^ 4 * (c.x j1 + 1) = 2 ^ (c.a j1 + 4) * 3 ^ (e j1) := by rw [hv1, pow_add]; ring
    rw [← hL, hadd]
  have he1_eq1 : e j1 = 1 := by
    have h9 : 9 ∣ 3 ^ n * D := dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 hn2) _
    have h3R : 3 ∣ 3 ^ n * D + 15 := dvd_add (dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _) (by decide)
    have hne0 : e j1 ≠ 0 := by
      intro h0; rw [h0, pow_zero, mul_one] at hmain
      exact absurd (Nat.prime_three.dvd_of_dvd_pow (hmain ▸ h3R)) (by decide)
    have hle1 : e j1 ≤ 1 := by
      by_contra hgt1
      have h9L : 9 ∣ 2 ^ (c.a j1 + 4) * 3 ^ (e j1) :=
        dvd_mul_of_dvd_right (Nat.pow_dvd_pow 3 (show 2 ≤ e j1 by omega)) _
      rw [hmain] at h9L
      exact absurd ((Nat.dvd_add_right h9).mp h9L) (by decide)
    omega
  rw [he1_eq1, pow_one] at hmain
  have hdiv3 : 2 ^ (c.a j1 + 4) = 3 ^ (n - 1) * D + 5 := by
    have h3p : 3 ^ n = 3 * 3 ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
      ring
    rw [h3p, mul_assoc] at hmain; omega
  -- Mod 3 forces a j1 ODD!
  have ha1_odd : c.a j1 % 2 = 1 := by
    have hmod3 : 2 ^ (c.a j1 + 4) % 3 = 2 := by
      rw [hdiv3]; have : 3 ∣ 3 ^ (n - 1) * D := dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
      obtain ⟨k, hk⟩ := this; rw [hk]; omega
    by_contra hev
    have := (two_pow_mod3_eq_one_iff_even_w35 (c.a j1 + 4)).mpr (by omega); omega
  -- Small smooth n1 = a j1 + 1 ∉ {2, 4, 6, 8} kills a j1 ∈ {1, 3, 5, 7}!
  have hsm1 := hsmall j1 hε1_0
  have ha1_ge9 : 9 ≤ c.a j1 := by omega
  have h3le := smooth_fL_le_105_of_drop_le_five_w35 c hx_eq hD_nd3 hd5 hε1_0 (by omega)
  -- Check a j1 = 9 (D = 2729) and a j1 = 11 (D = 10921); all odd a j1 ≥ 13 satisfy 96 + 105 = 201 ≤ 36 + 12*13?
  -- Wait: at a j1 = 13: n1 = 14 ⇒ v_2(14) = 1 ⇒ d j1 = 3, e j2 = 0 ⇒ LHS = 96 + 63 = 159 ≤ 36 + 156 = 192!
  -- For a j1 ≥ 15: 96 + 105 = 201 ≤ 36 + 12*15 = 216!
  by_cases ha1_9 : c.a j1 = 9
  · exfalso
    rw [ha1_9] at hdiv3; norm_num at hdiv3
    have h2729 : 2729 ∣ D := ((by decide : Nat.Coprime 2729 3).pow_right (n - 1)).dvd_of_dvd_mul_left ⟨3, by omega⟩
    have hD2729 : D = 2729 := by
      obtain ⟨k, hk⟩ := h2729
      have h3m : 3 ≤ 3 ^ (n - 1) := calc 3 = 3 ^ 1 := (pow_one 3).symm
        _ ≤ 3 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have : k = 1 := by
        by_contra hne1; have : 2 ≤ k := by omega
        nlinarith
      omega
    have hs1 := valley_q_step_w35 c j1; rw [hq j1, hε1_0, pow_zero, mul_one, ← pow_add, ha1_9, he1_eq1] at hs1
    change 3 ^ (9 + 1) - 1 = 2 ^ (c.d j1) * c.x j2 at hs1
    have hodd2 := c.hx_odd j2; have hx3_2 := c.hx_ge3 j2
    have hd_j1 : c.d j1 = 3 := by
      have hfac := congrArg (fun t => t.factorization 2) hs1
      rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by omega : ¬(2 ∣ c.x j2)), add_zero,
        two_adic_lte_three_pow_sub_one_w35 10 (by decide)] at hfac
      have h10 : (10 : ℕ).factorization 2 = 1 := by
        rw [show (10 : ℕ) = 2 ^ 1 * 5 by decide, Nat.factorization_mul (by decide) (by decide),
          Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(2 ∣ 5)), add_zero]
      simp only [show ¬(10 % 2 = 1) by decide, ↓reduceIte, h10] at hfac; omega
    rw [hd_j1] at hs1; norm_num at hs1
    have hx7381 : c.x j2 = 7381 := by omega
    have hv2 := hx_eq j2; rw [hx7381] at hv2
    have hε2_0 : ε j2 = 0 := by
      have : ε j2 = 0 ∨ ε j2 = 1 := by have := hε1 j2; omega
      rcases this with h0 | h1'; · exact h0
      · exfalso; rw [h1', pow_one, hD2729] at hv2
        have hdiv : 2729 ∣ 7382 := ⟨2 ^ (c.a j2) * 3 ^ (e j2), by rw [mul_comm]; omega⟩
        exact absurd hdiv (by decide)
    rw [hε2_0, pow_zero, mul_one] at hv2
    have h3691 : 3691 ∣ 2 ^ (c.a j2) * 3 ^ (e j2) := ⟨2, by omega⟩
    exact prime_not_dvd_two_pow_mul_three_pow_w35 (by norm_num : Nat.Prime 3691) (by decide) h3691
  · by_cases ha1_11 : c.a j1 = 11
    · exfalso
      rw [ha1_11] at hdiv3; norm_num at hdiv3
      have h10921 : 10921 ∣ D := ((by decide : Nat.Coprime 10921 3).pow_right (n - 1)).dvd_of_dvd_mul_left ⟨3, by omega⟩
      have hD10921 : D = 10921 := by
        obtain ⟨k, hk⟩ := h10921
        have h3m : 3 ≤ 3 ^ (n - 1) := calc 3 = 3 ^ 1 := (pow_one 3).symm
          _ ≤ 3 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        have : k = 1 := by
          by_contra hne1; have : 2 ≤ k := by omega
          nlinarith
        omega
      have hs1 := valley_q_step_w35 c j1; rw [hq j1, hε1_0, pow_zero, mul_one, ← pow_add, ha1_11, he1_eq1] at hs1
      change 3 ^ (11 + 1) - 1 = 2 ^ (c.d j1) * c.x j2 at hs1
      have hodd2 := c.hx_odd j2; have hx3_2 := c.hx_ge3 j2
      have hd_j1 : c.d j1 = 4 := by
        have hfac := congrArg (fun t => t.factorization 2) hs1
        rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd (by omega : ¬(2 ∣ c.x j2)), add_zero,
          two_adic_lte_three_pow_sub_one_w35 12 (by decide)] at hfac
        have h12 : (12 : ℕ).factorization 2 = 2 := by
          rw [show (12 : ℕ) = 2 ^ 2 * 3 by decide, Nat.factorization_mul (by decide) (by decide),
            Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(2 ∣ 3)), add_zero]
        simp only [show ¬(12 % 2 = 1) by decide, ↓reduceIte, h12] at hfac; omega
      rw [hd_j1] at hs1; norm_num at hs1
      have hx33215 : c.x j2 = 33215 := by omega
      have hv2 := hx_eq j2; rw [hx33215] at hv2
      have hε2_0 : ε j2 = 0 := by
        have : ε j2 = 0 ∨ ε j2 = 1 := by have := hε1 j2; omega
        rcases this with h0 | h1'; · exact h0
        · exfalso; rw [h1', pow_one, hD10921] at hv2
          have hdiv : 10921 ∣ 33216 := ⟨2 ^ (c.a j2) * 3 ^ (e j2), by rw [mul_comm]; omega⟩
          exact absurd hdiv (by decide)
      rw [hε2_0, pow_zero, mul_one] at hv2
      have h173 : 173 ∣ 2 ^ (c.a j2) * 3 ^ (e j2) := ⟨192, by omega⟩
      exact prime_not_dvd_two_pow_mul_three_pow_w35 (by norm_num : Nat.Prime 173) (by decide) h173
    · by_cases ha1_13 : c.a j1 = 13
      · have hs1 := valley_q_step_w35 c j1; rw [hq j1, hε1_0, pow_zero, mul_one, ← pow_add, ha1_13, he1_eq1] at hs1
        change 3 ^ (13 + 1) - 1 = 2 ^ (c.d j1) * c.x j2 at hs1
        have hodd2 := c.hx_odd j2; have hx3_2 := c.hx_ge3 j2
        have hd_j1 : c.d j1 = 3 := by
          have hfac := congrArg (fun t => t.factorization 2) hs1
          rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
            Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd (by omega : ¬(2 ∣ c.x j2)), add_zero,
            two_adic_lte_three_pow_sub_one_w35 14 (by decide)] at hfac
          have h14 : (14 : ℕ).factorization 2 = 1 := by
            rw [show (14 : ℕ) = 2 ^ 1 * 7 by decide, Nat.factorization_mul (by decide) (by decide),
              Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
              Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(2 ∣ 7)), add_zero]
          simp only [show ¬(14 % 2 = 1) by decide, ↓reduceIte, h14] at hfac; omega
        have he_j2 : e j2 = 0 := by
          have hadd1 := valley_q_step_add_one_w35 c j1; rw [hq j1, hε1_0, pow_zero, mul_one, ← pow_add, ha1_13, he1_eq1, hd_j1] at hadd1
          change 2 ^ 3 * (c.x j2 + 1) = 3 ^ (13 + 1) + (2 ^ 3 - 1) at hadd1
          by_contra hne0
          have h3L : 3 ∣ 2 ^ 3 * (c.x j2 + 1) := by
            rw [hx_eq j2]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 3 hne0) _) _) _
          rw [hadd1] at h3L
          exact absurd ((Nat.dvd_add_right (dvd_pow_self 3 (by decide))).mp h3L) (by decide)
        change 21 * c.d j + 12 * e j1 + (21 * c.d j1 + 12 * e j2) ≤ 12 * (c.a j + e j) + 12 * (c.a j1 + e j1)
        rw [hd4, he1_eq1, hd_j1, he_j2]; omega
      · have ha1_ge15 : 15 ≤ c.a j1 := by omega
        change 21 * c.d j1 + 12 * e j2 ≤ 105 at h3le
        change 21 * c.d j + 12 * e j1 + (21 * c.d j1 + 12 * e j2) ≤ 12 * (c.a j + e j) + 12 * (c.a j1 + e j1)
        rw [hd4, he1_eq1]; omega

/-- `d_j = 4, n = 1, ε (next (next j)) = 1`: uniform all-`e' ≥ 1` size bounds kill every case where
2-block fails! -/
private lemma drop_five_d4_n1_next_D_kill_w35 {m : ℕ} (c : MCircuitW35 m)
    {D : ℕ} (hD_nd3 : ¬(3 ∣ D)) (hd5 : ∀ j : Fin m, c.d j ≤ 5)
    {e ε : Fin m → ℕ}
    (hx_eq : ∀ j : Fin m, c.x j + 1 = 2 ^ (c.a j) * 3 ^ (e j) * D ^ (ε j))
    {j : Fin m} (hεj : ε j = 1) (hε1_0 : ε (nextIdxW35 c.hm j) = 0)
    (hε2_1 : ε (nextIdxW35 c.hm (nextIdxW35 c.hm j)) = 1)
    (hd4 : c.d j = 4) (hn1 : c.a j + e j = 1)
    (hfail : 12 * (c.a j + e j) + 12 * (c.a (nextIdxW35 c.hm j) + e (nextIdxW35 c.hm j)) <
      21 * c.d j + 12 * e (nextIdxW35 c.hm j) +
      (21 * c.d (nextIdxW35 c.hm j) + 12 * e (nextIdxW35 c.hm (nextIdxW35 c.hm j)))) : False := by
  have hq : ∀ i : Fin m, valleyQuotW35 c i = 3 ^ (e i) * D ^ (ε i) := by
    intro i
    have hv := valley_eq_w35 c i; rw [hx_eq i] at hv
    have hmul : 2 ^ (c.a i) * (3 ^ (e i) * D ^ (ε i)) = 2 ^ (c.a i) * valleyQuotW35 c i := by
      rw [← mul_assoc, ← hv]
    exact (Nat.mul_left_cancel (by positivity : 0 < 2 ^ (c.a i)) hmul).symm
  set j1 := nextIdxW35 c.hm j
  set j2 := nextIdxW35 c.hm j1
  have hadd : 2 ^ 4 * (c.x j1 + 1) = 3 * D + 15 := by
    have ha := valley_q_step_add_one_w35 c j; rw [hq j, hεj, pow_one, hd4] at ha
    have hmul : 3 ^ (c.a j) * (3 ^ (e j) * D) = 3 * D := by
      rw [← mul_assoc, ← pow_add, hn1, pow_one]
    rw [hmul] at ha; norm_num at ha; exact ha
  have hv1 := hx_eq j1; rw [hε1_0, pow_zero, mul_one] at hv1
  have he1_ge1 : 1 ≤ e j1 := by
    by_contra h0; have he0 : e j1 = 0 := by omega
    rw [hv1, he0, pow_zero, mul_one] at hadd
    have h3L : 3 ∣ 2 ^ 4 * 2 ^ (c.a j1) := by omega
    have h3_2 : 3 ∣ 2 ^ (c.a j1 + 4) := by rw [pow_add, mul_comm]; exact h3L
    exact absurd (Nat.prime_three.dvd_of_dvd_pow h3_2) (by decide)
  set E := 3 ^ (e j1 - 1)
  have hE1 : 1 ≤ E := Nat.one_le_pow _ _ (by decide)
  have hD_eq : D + 5 = 2 ^ (c.a j1 + 4) * E := by
    have h3e : 3 ^ (e j1) = 3 * E := by
      dsimp only [E]; conv_lhs => rw [show e j1 = (e j1 - 1) + 1 by omega, pow_succ]
      ring
    rw [hv1, h3e] at hadd
    have hL : 2 ^ 4 * (2 ^ (c.a j1) * (3 * E)) = 3 * (2 ^ (c.a j1 + 4) * E) := by rw [pow_add]; ring
    omega
  have hadd1 : 2 ^ (c.d j1) * (c.x j2 + 1) = 3 ^ (c.a j1 + 1) * E + (2 ^ (c.d j1) - 1) := by
    have ha := valley_q_step_add_one_w35 c j1; rw [hq j1, hε1_0, pow_zero, mul_one, ← pow_add] at ha
    have h3p : 3 ^ (c.a j1 + e j1) = 3 ^ (c.a j1 + 1) * E := by
      dsimp only [E]; rw [← pow_add]; congr 1; omega
    rwa [h3p] at ha
  have hv2 := hx_eq j2; rw [hε2_1, pow_one] at hv2
  -- d j1 ∈ {1, 3, 4, 5}!
  have hs1 := valley_q_step_w35 c j1; rw [hq j1, hε1_0, pow_zero, mul_one, ← pow_add] at hs1
  change 3 ^ (c.a j1 + e j1) - 1 = 2 ^ (c.d j1) * c.x j2 at hs1
  have hodd2 := c.hx_odd j2; have hx3_2 := c.hx_ge3 j2
  have hd1_v2 : c.d j1 = (3 ^ (c.a j1 + e j1) - 1).factorization 2 := by
    rw [hs1, Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by omega : ¬(2 ∣ c.x j2)), add_zero]
  have hd1_ne2 : c.d j1 ≠ 2 := by
    have hlte := two_adic_lte_three_pow_sub_one_w35 (c.a j1 + e j1) (by omega)
    by_cases hodd : (c.a j1 + e j1) % 2 = 1
    · simp only [hodd, ↓reduceIte] at hlte; omega
    · simp only [hodd, ↓reduceIte] at hlte
      have h2n : 2 ^ 1 ∣ c.a j1 + e j1 := by omega
      have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp h2n; omega
  have hd1_cases : c.d j1 = 1 ∨ c.d j1 = 3 ∨ c.d j1 = 4 ∨ c.d j1 = 5 := by
    have := c.hd_pos j1; have := hd5 j1; omega
  have h2a2_ge2 : 2 ≤ 2 ^ (c.a j2) := calc 2 = 2 ^ 1 := (pow_one 2).symm
    _ ≤ 2 ^ (c.a j2) := Nat.pow_le_pow_right (by decide) (c.ha_pos j2)
  have h2a2_3e2_ge2 : 2 ≤ 2 ^ (c.a j2) * 3 ^ (e j2) :=
    Nat.le_mul_of_pos_right _ (by positivity) |>.trans' h2a2_ge2
  rcases hd1_cases with hd1 | hd3 | hd4' | hd5'
  · -- d j1 = 1 ⇒ e j2 = 0, a j1 ≤ 7 ⇒ 4 * D > 3^(a j1 + 1) * E + 1!
    have he2_0 : e j2 = 0 := by
      by_contra hne0
      have h3L : 3 ∣ 2 ^ 1 * (c.x j2 + 1) := by
        rw [hv2]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 3 hne0) _) _) _
      rw [hd1] at hadd1; rw [hadd1] at h3L
      exact absurd ((Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _)).mp h3L) (by decide)
    rw [hd4, hn1, hd1, he2_0] at hfail
    have ha1_le7 : c.a j1 ≤ 7 := by omega
    rw [hd1, hv2] at hadd1; norm_num at hadd1
    have hLHS_ge : 4 * D ≤ 3 ^ (c.a j1 + 1) * E + 1 := by
      have h1 : 2 * D ≤ 2 ^ (c.a j2) * 3 ^ (e j2) * D := Nat.mul_le_mul_right D h2a2_3e2_ge2
      omega
    have hcoeff : 3 ^ (c.a j1 + 1) + 21 < 4 * 2 ^ (c.a j1 + 4) := by
      have h1_7 : c.a j1 = 1 ∨ c.a j1 = 2 ∨ c.a j1 = 3 ∨ c.a j1 = 4 ∨ c.a j1 = 5 ∨ c.a j1 = 6 ∨ c.a j1 = 7 := by
        have := c.ha_pos j1; omega
      rcases h1_7 with h | h | h | h | h | h | h <;> rw [h] <;> decide
    have hm := Nat.mul_lt_mul_of_pos_right hcoeff (by omega : 0 < E)
    rw [add_mul, mul_assoc] at hm; omega
  · -- d j1 = 3 ⇒ e j2 = 0, a j1 ≤ 11: a j1 ≤ 10 gives y'' < 2D; a j1 = 11 gives 2D < y'' < 4D (impossible since 2^(a j2) is a power of 2)!
    have he2_0 : e j2 = 0 := by
      by_contra hne0
      have h3L : 3 ∣ 2 ^ 3 * (c.x j2 + 1) := by
        rw [hv2]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 3 hne0) _) _) _
      rw [hd3] at hadd1; rw [hadd1] at h3L
      exact absurd ((Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _)).mp h3L) (by decide)
    rw [hd4, hn1, hd3, he2_0] at hfail
    have ha1_le11 : c.a j1 ≤ 11 := by omega
    rw [hd3, hv2, he2_0, pow_zero, mul_one] at hadd1; norm_num at hadd1
    by_cases ha11 : c.a j1 = 11
    · rw [ha11] at hadd1 hD_eq; norm_num at hadd1 hD_eq
      -- 8 * (2^(a j2) * D) = 531441 * E + 7, D + 5 = 32768 * E ⇒ 16*D < 531441*E + 7 < 32*D!
      have hgt2 : 16 * D < 531441 * E + 7 := by omega
      have hlt4 : 531441 * E + 7 < 32 * D := by omega
      have ha2_ne1 : c.a j2 ≠ 1 := fun h => by rw [h] at hadd1; omega
      have ha2_ge2 : 4 ≤ 2 ^ (c.a j2) := calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (c.a j2) := Nat.pow_le_pow_right (by decide) (by have := c.ha_pos j2; omega)
      have h4D := Nat.mul_le_mul_right D ha2_ge2
      omega
    · have ha1_le10 : c.a j1 ≤ 10 := by omega
      have hLHS_ge : 16 * D ≤ 3 ^ (c.a j1 + 1) * E + 7 := by
        have h1 := Nat.mul_le_mul_right D h2a2_ge2; omega
      have hcoeff : 3 ^ (c.a j1 + 1) + 87 < 16 * 2 ^ (c.a j1 + 4) := by
        have h1_10 : c.a j1 = 1 ∨ c.a j1 = 2 ∨ c.a j1 = 3 ∨ c.a j1 = 4 ∨ c.a j1 = 5 ∨
            c.a j1 = 6 ∨ c.a j1 = 7 ∨ c.a j1 = 8 ∨ c.a j1 = 9 ∨ c.a j1 = 10 := by
          have := c.ha_pos j1; omega
        rcases h1_10 with h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide
      have hm := Nat.mul_lt_mul_of_pos_right hcoeff (by omega : 0 < E)
      rw [add_mul, mul_assoc] at hm; omega
  · -- d j1 = 4 ⇒ e j2 = 1 (so 2^(a j2)*3^(e j2) ≥ 6!), a j1 ≤ 13 ⇒ 96 * D > 3^(a j1 + 1) * E + 15!
    have he2_eq1 : e j2 = 1 := by
      have h9 : 9 ∣ 3 ^ (c.a j1 + 1) * E :=
        dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 (show 2 ≤ c.a j1 + 1 by have := c.ha_pos j1; omega)) _
      have h3R : 3 ∣ 3 ^ (c.a j1 + 1) * E + 15 := dvd_add (dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _) (by decide)
      rw [hd4'] at hadd1; norm_num at hadd1
      have hne0 : e j2 ≠ 0 := by
        intro h0; rw [hv2, h0, pow_zero, mul_one] at hadd1
        have h3L : 3 ∣ 16 * (2 ^ (c.a j2) * D) := hadd1 ▸ h3R
        rcases Nat.prime_three.dvd_mul.mp h3L with h3_16 | h3_r
        · exact absurd h3_16 (by decide)
        · rcases Nat.prime_three.dvd_mul.mp h3_r with h3_2 | h3_D
          · exact absurd (Nat.prime_three.dvd_of_dvd_pow h3_2) (by decide)
          · exact hD_nd3 h3_D
      have hle1 : e j2 ≤ 1 := by
        by_contra hgt1
        have h9L : 9 ∣ 16 * (c.x j2 + 1) := by
          rw [hv2]
          exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
            (Nat.pow_dvd_pow 3 (show 2 ≤ e j2 by omega)) _) _) _
        rw [hadd1] at h9L
        exact absurd ((Nat.dvd_add_right h9).mp h9L) (by decide)
      omega
    rw [hd4, hn1, hd4', he2_eq1] at hfail
    have ha1_le13 : c.a j1 ≤ 13 := by omega
    rw [hd4', hv2, he2_eq1, pow_one] at hadd1; norm_num at hadd1
    have hLHS_ge : 96 * D ≤ 3 ^ (c.a j1 + 1) * E + 15 := by
      have h6 : 6 ≤ 2 ^ (c.a j2) * 3 := by omega
      have h1 := Nat.mul_le_mul_right D h6; omega
    have hcoeff : 3 ^ (c.a j1 + 1) + 495 < 96 * 2 ^ (c.a j1 + 4) := by
      have h1_13 : c.a j1 = 1 ∨ c.a j1 = 2 ∨ c.a j1 = 3 ∨ c.a j1 = 4 ∨ c.a j1 = 5 ∨
          c.a j1 = 6 ∨ c.a j1 = 7 ∨ c.a j1 = 8 ∨ c.a j1 = 9 ∨ c.a j1 = 10 ∨
          c.a j1 = 11 ∨ c.a j1 = 12 ∨ c.a j1 = 13 := by have := c.ha_pos j1; omega
      rcases h1_13 with h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide
    have hm := Nat.mul_lt_mul_of_pos_right hcoeff (by omega : 0 < E)
    rw [add_mul, mul_assoc] at hm; omega
  · -- d j1 = 5 ⇒ e j2 = 0, a j1 ≤ 14 ⇒ 64 * D > 3^(a j1 + 1) * E + 31!
    have he2_0 : e j2 = 0 := by
      by_contra hne0
      have h3L : 3 ∣ 2 ^ 5 * (c.x j2 + 1) := by
        rw [hv2]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 3 hne0) _) _) _
      rw [hd5'] at hadd1; rw [hadd1] at h3L
      exact absurd ((Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _)).mp h3L) (by decide)
    rw [hd4, hn1, hd5', he2_0] at hfail
    have ha1_le14 : c.a j1 ≤ 14 := by omega
    rw [hd5', hv2, he2_0, pow_zero, mul_one] at hadd1; norm_num at hadd1
    have hLHS_ge : 64 * D ≤ 3 ^ (c.a j1 + 1) * E + 31 := by
      have h1 := Nat.mul_le_mul_right D h2a2_ge2; omega
    have hcoeff : 3 ^ (c.a j1 + 1) + 351 < 64 * 2 ^ (c.a j1 + 4) := by
      have h1_14 : c.a j1 = 1 ∨ c.a j1 = 2 ∨ c.a j1 = 3 ∨ c.a j1 = 4 ∨ c.a j1 = 5 ∨
          c.a j1 = 6 ∨ c.a j1 = 7 ∨ c.a j1 = 8 ∨ c.a j1 = 9 ∨ c.a j1 = 10 ∨
          c.a j1 = 11 ∨ c.a j1 = 12 ∨ c.a j1 = 13 ∨ c.a j1 = 14 := by have := c.ha_pos j1; omega
      rcases h1_14 with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide
    have hm := Nat.mul_lt_mul_of_pos_right hcoeff (by omega : 0 < E)
    rw [add_mul, mul_assoc] at hm; omega

/-- `d_j = 4, n = 1, ε (next (next j)) = 0`: smooth-to-smooth (`d' ∈ {1, 3}` killed by Catalan / diff-of-squares,
`d' ∈ {4, 5}` gives `a'' ≥ 27 / 34`, passing 3-block `fL(j) + fL(j1) + fL(j2) ≤ fR(j) + fR(j1) + fR(j2)`!). -/
private lemma drop_five_d4_n1_next_smooth_3block_w35 {m : ℕ} (c : MCircuitW35 m)
    {D : ℕ} (hD_nd3 : ¬(3 ∣ D)) (hd5 : ∀ j : Fin m, c.d j ≤ 5)
    {e ε : Fin m → ℕ}
    (hx_eq : ∀ j : Fin m, c.x j + 1 = 2 ^ (c.a j) * 3 ^ (e j) * D ^ (ε j))
    (hsmall : ∀ i : Fin m, ε i = 0 →
      c.a i + e i ≠ 1 ∧ c.a i + e i ≠ 2 ∧ c.a i + e i ≠ 4 ∧ c.a i + e i ≠ 6 ∧ c.a i + e i ≠ 8)
    {j : Fin m} (_hεj : ε j = 1) (hε1_0 : ε (nextIdxW35 c.hm j) = 0)
    (hε2_0 : ε (nextIdxW35 c.hm (nextIdxW35 c.hm j)) = 0)
    (hd4 : c.d j = 4) (hn1 : c.a j + e j = 1) :
    21 * c.d j + 12 * e (nextIdxW35 c.hm j) +
      (21 * c.d (nextIdxW35 c.hm j) + 12 * e (nextIdxW35 c.hm (nextIdxW35 c.hm j))) +
      (21 * c.d (nextIdxW35 c.hm (nextIdxW35 c.hm j)) +
        12 * e (nextIdxW35 c.hm (nextIdxW35 c.hm (nextIdxW35 c.hm j)))) ≤
      12 * (c.a j + e j) + 12 * (c.a (nextIdxW35 c.hm j) + e (nextIdxW35 c.hm j)) +
      12 * (c.a (nextIdxW35 c.hm (nextIdxW35 c.hm j)) + e (nextIdxW35 c.hm (nextIdxW35 c.hm j))) := by
  have hq : ∀ i : Fin m, valleyQuotW35 c i = 3 ^ (e i) * D ^ (ε i) := by
    intro i
    have hv := valley_eq_w35 c i; rw [hx_eq i] at hv
    have hmul : 2 ^ (c.a i) * (3 ^ (e i) * D ^ (ε i)) = 2 ^ (c.a i) * valleyQuotW35 c i := by
      rw [← mul_assoc, ← hv]
    exact (Nat.mul_left_cancel (by positivity : 0 < 2 ^ (c.a i)) hmul).symm
  set j1 := nextIdxW35 c.hm j
  set j2 := nextIdxW35 c.hm j1
  set n1 := c.a j1 + e j1
  have hsm1 := hsmall j1 hε1_0
  have hn1_ge2 : 2 ≤ n1 := by have := c.ha_pos j1; omega
  have hadd1 : 2 ^ (c.d j1) * (c.x j2 + 1) = 3 ^ n1 + (2 ^ (c.d j1) - 1) := by
    have ha := valley_q_step_add_one_w35 c j1; rw [hq j1, hε1_0, pow_zero, mul_one, ← pow_add] at ha
    exact ha
  have hs1 := valley_q_step_w35 c j1; rw [hq j1, hε1_0, pow_zero, mul_one, ← pow_add] at hs1
  change 3 ^ n1 - 1 = 2 ^ (c.d j1) * c.x j2 at hs1
  have hodd2 := c.hx_odd j2; have hx3_2 := c.hx_ge3 j2
  have hd1_v2 : c.d j1 = (3 ^ n1 - 1).factorization 2 := by
    rw [hs1, Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by omega : ¬(2 ∣ c.x j2)), add_zero]
  have hlte1 := two_adic_lte_three_pow_sub_one_w35 n1 (by omega)
  have hd1_ne2 : c.d j1 ≠ 2 := by
    by_cases hodd : n1 % 2 = 1
    · simp only [hodd, ↓reduceIte] at hlte1; omega
    · simp only [hodd, ↓reduceIte] at hlte1
      have h2n : 2 ^ 1 ∣ n1 := by omega
      have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp h2n; omega
  have hd1_cases : c.d j1 = 1 ∨ c.d j1 = 3 ∨ c.d j1 = 4 ∨ c.d j1 = 5 := by
    have := c.hd_pos j1; have := hd5 j1; omega
  have hv2 := hx_eq j2; rw [hε2_0, pow_zero, mul_one] at hv2
  have hmain2 : 2 ^ (c.a j2 + c.d j1) * 3 ^ (e j2) = 3 ^ n1 + (2 ^ (c.d j1) - 1) := by
    have hL : 2 ^ (c.d j1) * (c.x j2 + 1) = 2 ^ (c.a j2 + c.d j1) * 3 ^ (e j2) := by rw [hv2, pow_add]; ring
    rw [← hL, hadd1]
  rcases hd1_cases with hd1 | hd3 | hd4' | hd5'
  · -- d j1 = 1 ⇒ 2^(a2 + 1) = 3^n1 + 1, impossible for n1 ≥ 2!
    exfalso; rw [hd1] at hmain2; norm_num at hmain2
    have he2_0 : e j2 = 0 := by
      by_contra hne0
      have h3L : 3 ∣ 2 ^ (c.a j2 + 1) * 3 ^ (e j2) := dvd_mul_of_dvd_right (dvd_pow_self 3 hne0) _
      rw [hmain2] at h3L
      exact absurd ((Nat.dvd_add_right (dvd_pow_self 3 (by omega))).mp h3L) (by decide)
    rw [he2_0, pow_zero, mul_one] at hmain2
    have := elem_catalan_three_pow_add_one_eq_two_pow_w35 (by omega) hmain2.symm; omega
  · -- d j1 = 3 ⇒ n1 = 2*r (even), e j2 = 0, (2^B - 3^r)(2^B + 3^r) = 7 ⇒ r = 1, n1 = 2 impossible!
    exfalso; rw [hd3] at hmain2; norm_num at hmain2
    have he2_0 : e j2 = 0 := by
      by_contra hne0
      have h3L : 3 ∣ 2 ^ (c.a j2 + 3) * 3 ^ (e j2) := dvd_mul_of_dvd_right (dvd_pow_self 3 hne0) _
      rw [hmain2] at h3L
      exact absurd ((Nat.dvd_add_right (dvd_pow_self 3 (by omega))).mp h3L) (by decide)
    rw [he2_0, pow_zero, mul_one] at hmain2
    have hn1_ev : n1 % 2 = 0 := by
      by_contra hodd; have h1' : n1 % 2 = 1 := by omega
      simp only [h1', ↓reduceIte] at hlte1; omega
    have hsum_ev : (c.a j2 + 3) % 2 = 0 := by
      have hmod3 : 2 ^ (c.a j2 + 3) % 3 = 1 := by
        rw [hmain2]; have : 3 ∣ 3 ^ n1 := dvd_pow_self 3 (by omega); obtain ⟨k, hk⟩ := this; rw [hk]; omega
      exact (two_pow_mod3_eq_one_iff_even_w35 _).mp hmod3
    set B := (c.a j2 + 3) / 2
    set r := n1 / 2
    have h2B : 2 ^ (c.a j2 + 3) = (2 ^ B) ^ 2 := by rw [show c.a j2 + 3 = B * 2 by omega, pow_mul]
    have h3r : 3 ^ n1 = (3 ^ r) ^ 2 := by rw [show n1 = r * 2 by omega, pow_mul]
    rw [h2B, h3r] at hmain2
    have hlt : 3 ^ r < 2 ^ B := by
      by_contra hle
      have : (2 ^ B) ^ 2 ≤ (3 ^ r) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hdiff : (2 ^ B - 3 ^ r) * (2 ^ B + 3 ^ r) = 7 := by
      have hz : (((2 ^ B - 3 ^ r) * (2 ^ B + 3 ^ r) : ℕ) : ℤ) = (7 : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_sub (le_of_lt hlt)]; push_cast
        have hm : ((2 ^ B : ℤ) ^ 2) = (3 ^ r : ℤ) ^ 2 + 7 := by exact_mod_cast hmain2
        linarith
      exact Int.ofNat.inj hz
    have hdvd : 2 ^ B + 3 ^ r ∣ 7 := ⟨2 ^ B - 3 ^ r, by rw [mul_comm]; exact hdiff.symm⟩
    have hle7 := Nat.le_of_dvd (by decide) hdvd
    have h3r_ge9 : 9 ≤ 3 ^ r := calc 9 = 3 ^ 2 := by decide
      _ ≤ 3 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · -- d j1 = 4 ⇒ n1 = 4*r (r odd), e j2 = 1, 2^(a2 + 4) = 3^(4r - 1) + 5 ⇒ r ≥ 5 ⇒ a2 ≥ 27 ⇒ 3-block passes!
    rw [hd4'] at hmain2; norm_num at hmain2
    have he2_eq1 : e j2 = 1 := by
      have h9 : 9 ∣ 3 ^ n1 := Nat.pow_dvd_pow 3 hn1_ge2
      have h3R : 3 ∣ 3 ^ n1 + 15 := dvd_add (dvd_pow_self 3 (by omega)) (by decide)
      have hne0 : e j2 ≠ 0 := by
        intro h0; rw [h0, pow_zero, mul_one] at hmain2
        exact absurd (Nat.prime_three.dvd_of_dvd_pow (hmain2 ▸ h3R)) (by decide)
      have hle1 : e j2 ≤ 1 := by
        by_contra hgt1
        have h9L : 9 ∣ 2 ^ (c.a j2 + 4) * 3 ^ (e j2) :=
          dvd_mul_of_dvd_right (Nat.pow_dvd_pow 3 (show 2 ≤ e j2 by omega)) _
        rw [hmain2] at h9L; exact absurd ((Nat.dvd_add_right h9).mp h9L) (by decide)
      omega
    rw [he2_eq1, pow_one] at hmain2
    have h2eq : 2 ^ (c.a j2 + 4) = 3 ^ (n1 - 1) + 5 := by
      have h3p : 3 ^ n1 = 3 * 3 ^ (n1 - 1) := by
        conv_lhs => rw [show n1 = (n1 - 1) + 1 by omega, pow_succ]
        ring
      rw [h3p] at hmain2; omega
    have hn1_ev : n1 % 2 = 0 := by
      by_contra hodd; have h1' : n1 % 2 = 1 := by omega
      simp only [h1', ↓reduceIte] at hlte1; omega
    have hne1_o : ¬(n1 % 2 = 1) := by omega
    simp only [hne1_o, ↓reduceIte] at hlte1
    have h4_n1 : 2 ^ 2 ∣ n1 := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mpr (by omega)
    have h8_nd : ¬(2 ^ 3 ∣ n1) := fun h => by
      have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp h; omega
    -- n1 ≡ 4 (mod 8), n1 ≠ 4, n1 ≠ 12 (3^11 + 5 = 1024 * 173) ⇒ n1 ≥ 20 ⇒ a2 ≥ 27!
    have hn1_ne12 : n1 ≠ 12 := by
      intro h12; rw [h12] at h2eq; norm_num at h2eq
      have h173 : 173 ∣ 2 ^ (c.a j2 + 4) := ⟨1024, by omega⟩
      exact absurd (Nat.le_of_dvd (by decide) ((by norm_num : Nat.Prime 173).dvd_of_dvd_pow h173)) (by decide)
    have hn1_ge20 : 20 ≤ n1 := by omega
    have ha2_ge27 : 27 ≤ c.a j2 := by
      have hbig : 2 ^ 30 < 2 ^ (c.a j2 + 4) := by
        have h19 : 3 ^ 19 ≤ 3 ^ (n1 - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        have h30 : 2 ^ 30 < 3 ^ 19 := by decide
        omega
      by_contra hlt27
      have : 2 ^ (c.a j2 + 4) ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have h3le_j2 := smooth_fL_le_105_of_drop_le_five_w35 c hx_eq hD_nd3 hd5 hε2_0 (by omega)
    change 21 * c.d j + 12 * e j1 + (21 * c.d j1 + 12 * e j2) + (21 * c.d j2 + 12 * e (nextIdxW35 c.hm j2)) ≤
      12 * (c.a j + e j) + 12 * n1 + 12 * (c.a j2 + e j2)
    rw [hd4, hn1, hd4', he2_eq1]; omega
  · -- d j1 = 5 ⇒ n1 ≡ 8 (mod 16), n1 ≠ 8 ⇒ n1 ≥ 24 ⇒ a2 ≥ 34 ⇒ 3-block passes!
    rw [hd5'] at hmain2; norm_num at hmain2
    have he2_0 : e j2 = 0 := by
      by_contra hne0
      have h3L : 3 ∣ 2 ^ (c.a j2 + 5) * 3 ^ (e j2) := dvd_mul_of_dvd_right (dvd_pow_self 3 hne0) _
      rw [hmain2] at h3L
      exact absurd ((Nat.dvd_add_right (dvd_pow_self 3 (by omega))).mp h3L) (by decide)
    rw [he2_0, pow_zero, mul_one] at hmain2
    have hn1_ev : n1 % 2 = 0 := by
      by_contra hodd; have h1' : n1 % 2 = 1 := by omega
      simp only [h1', ↓reduceIte] at hlte1; omega
    have hne1_o : ¬(n1 % 2 = 1) := by omega
    simp only [hne1_o, ↓reduceIte] at hlte1
    have h8_n1 : 2 ^ 3 ∣ n1 := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mpr (by omega)
    have h16_nd : ¬(2 ^ 4 ∣ n1) := fun h => by
      have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp h; omega
    have hn1_ge24 : 24 ≤ n1 := by omega
    have ha2_ge34 : 34 ≤ c.a j2 := by
      have hbig : 2 ^ 38 < 2 ^ (c.a j2 + 5) := by
        have h24 : 3 ^ 24 ≤ 3 ^ n1 := Nat.pow_le_pow_right (by decide) hn1_ge24
        have h38 : 2 ^ 38 < 3 ^ 24 := by decide
        omega
      by_contra hlt34
      have : 2 ^ (c.a j2 + 5) ≤ 2 ^ 38 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have h3le_j2 := smooth_fL_le_105_of_drop_le_five_w35 c hx_eq hD_nd3 hd5 hε2_0 (by omega)
    change 21 * c.d j + 12 * e j1 + (21 * c.d j1 + 12 * e j2) + (21 * c.d j2 + 12 * e (nextIdxW35 c.hm j2)) ≤
      12 * (c.a j + e j) + 12 * n1 + 12 * (c.a j2 + e j2)
    rw [hd4, hn1, hd5', he2_0]; omega

/-- Kills `D % 8 ∈ {1, 3}` (`3 ∤ D, 11 ≤ D, ε_j ≤ 1, d_j ≤ 5`) via 4-way disjoint partition `P ⊔ Q ⊔ S ⊔ R'`. -/
private lemma drop_five_mod8_one_three_kill_w35 {m : ℕ} (c : MCircuitW35 m)
    {D : ℕ} (h13 : D % 8 = 1 ∨ D % 8 = 3) (hD_nd3 : ¬(3 ∣ D)) (hD11 : 11 ≤ D)
    (hd5 : ∀ j : Fin m, c.d j ≤ 5) {e ε : Fin m → ℕ} (hε1 : ∀ j : Fin m, ε j ≤ 1)
    (hx_eq : ∀ j : Fin m, c.x j + 1 = 2 ^ (c.a j) * 3 ^ (e j) * D ^ (ε j)) : False := by
  have hD5 : 5 ≤ D := by omega
  have hD_odd : D % 2 = 1 := by omega
  have hq : ∀ i : Fin m, valleyQuotW35 c i = 3 ^ (e i) * D ^ (ε i) := by
    intro i
    have hv := valley_eq_w35 c i; rw [hx_eq i] at hv
    have hmul : 2 ^ (c.a i) * (3 ^ (e i) * D ^ (ε i)) = 2 ^ (c.a i) * valleyQuotW35 c i := by
      rw [← mul_assoc, ← hv]
    exact (Nat.mul_left_cancel (by positivity : 0 < 2 ^ (c.a i)) hmul).symm
  have hsmall := kill_small_smooth_n_fixed_D_w35 c hD5 hD_odd hD_nd3 hε1 hx_eq
  classical
  let nxt := nextIdxW35 c.hm
  let fL : Fin m → ℕ := fun i => 21 * c.d i + 12 * e (nxt i)
  let fR : Fin m → ℕ := fun i => 12 * (c.a i + e i)
  let P : Finset (Fin m) := Finset.univ.filter (fun j => ε j = 1)
  let P3 : Finset (Fin m) := P.filter (fun j => fR j + fR (nxt j) < fL j + fL (nxt j))
  let P2 : Finset (Fin m) := P \ P3
  let Q2 : Finset (Fin m) := P2.image nxt
  let Q3 : Finset (Fin m) := P3.image nxt
  let S : Finset (Fin m) := P3.image (fun j => nxt (nxt j))
  let R : Finset (Fin m) := Finset.univ \ (P ∪ (P.image nxt) ∪ S)
  have hP_next0 : ∀ j ∈ P, ε (nxt j) = 0 := fun j hj =>
    (mod8_one_three_d_in_345_and_next_smooth_w35 c h13 hD_nd3 hD11 hd5 hε1 hx_eq (Finset.mem_filter.mp hj).2).2
  have hP3_spec : ∀ j ∈ P3, ε (nxt (nxt j)) = 0 ∧
      fL j + fL (nxt j) + fL (nxt (nxt j)) ≤ fR j + fR (nxt j) + fR (nxt (nxt j)) := by
    intro j hjP3
    have hjP : j ∈ P := (Finset.mem_filter.mp hjP3).1
    have hfail : fR j + fR (nxt j) < fL j + fL (nxt j) := (Finset.mem_filter.mp hjP3).2
    have hεj : ε j = 1 := (Finset.mem_filter.mp hjP).2
    obtain ⟨hd345, hε1_0⟩ := mod8_one_three_d_in_345_and_next_smooth_w35 c h13 hD_nd3 hD11 hd5 hε1 hx_eq hεj
    have hd4 : c.d j = 4 := by
      rcases hd345 with hd3 | hd4 | hd5'
      · exfalso
        have hle := drop_five_d3_d5_block_w35 c h13 hD_nd3 hD11 hε1 hx_eq hεj hε1_0 (Or.inl hd3)
        dsimp only [fL, fR, nxt] at hfail; omega
      · exact hd4
      · exfalso
        have hle := drop_five_d3_d5_block_w35 c h13 hD_nd3 hD11 hε1 hx_eq hεj hε1_0 (Or.inr hd5')
        dsimp only [fL, fR, nxt] at hfail; omega
    have hn1 : c.a j + e j = 1 := by
      by_contra hne1
      have hn2 : 2 ≤ c.a j + e j := by have := c.ha_pos j; omega
      have hle := drop_five_d4_n_ge2_block_w35 c hD_nd3 hd5 hε1 hx_eq hsmall hεj hε1_0 hd4 hn2
      dsimp only [fL, fR, nxt] at hfail; omega
    have hε2_0 : ε (nxt (nxt j)) = 0 := by
      have : ε (nxt (nxt j)) = 0 ∨ ε (nxt (nxt j)) = 1 := by have := hε1 (nxt (nxt j)); omega
      rcases this with h0 | h1'; · exact h0
      · exact absurd (drop_five_d4_n1_next_D_kill_w35 c hD_nd3 hd5 hx_eq hεj hε1_0 h1' hd4 hn1 hfail) id
    exact ⟨hε2_0, drop_five_d4_n1_next_smooth_3block_w35 c hD_nd3 hd5 hx_eq hsmall hεj hε1_0 hε2_0 hd4 hn1⟩
  -- Pairwise disjointness of P, P.image nxt, S, R!
  have hbij := nextIdx_bijective_w35 c.hm
  have hdisj_PQ : Disjoint P (P.image nxt) := Finset.disjoint_left.mpr (fun x hxP hxQ => by
    obtain ⟨j, hjP, rfl⟩ := Finset.mem_image.mp hxQ
    have := hP_next0 j hjP; have := (Finset.mem_filter.mp hxP).2; omega)
  have hdisj_PS : Disjoint P S := Finset.disjoint_left.mpr (fun x hxP hxS => by
    obtain ⟨j, hjP3, rfl⟩ := Finset.mem_image.mp hxS
    have := (hP3_spec j hjP3).1; have := (Finset.mem_filter.mp hxP).2; omega)
  have hdisj_QS : Disjoint (P.image nxt) S := Finset.disjoint_left.mpr (fun x hxQ hxS => by
    obtain ⟨j1, hj1P, rfl⟩ := Finset.mem_image.mp hxQ
    obtain ⟨j2, hj2P3, heq⟩ := Finset.mem_image.mp hxS
    have h_eq : nxt j2 = j1 := hbij.1 heq
    have := hP_next0 j2 (Finset.mem_filter.mp hj2P3).1
    have := (Finset.mem_filter.mp hj1P).2; rw [h_eq] at *; omega)
  have hdisj_P2P3 : Disjoint P2 P3 := disjoint_sdiff_self_left
  have hP_eq : P2 ∪ P3 = P := Finset.sdiff_union_of_subset (Finset.filter_subset _ P)
  have hQ_eq : Q2 ∪ Q3 = P.image nxt := by rw [← Finset.image_union, hP_eq]
  have hdisj_Q2Q3 : Disjoint Q2 Q3 := Finset.disjoint_left.mpr (fun x hx2 hx3 => by
    obtain ⟨a, ha2, rfl⟩ := Finset.mem_image.mp hx2
    obtain ⟨b, hb3, heq⟩ := Finset.mem_image.mp hx3
    have hab : b = a := hbij.1 heq
    exact Finset.disjoint_left.mp hdisj_P2P3 ha2 (hab ▸ hb3))
  -- Sum over P ∪ Q ∪ S:
  have hsum_PQS : (∑ i ∈ P ∪ P.image nxt ∪ S, fL i) ≤ ∑ i ∈ P ∪ P.image nxt ∪ S, fR i := by
    have hdisj_PQS : Disjoint (P ∪ P.image nxt) S := Finset.disjoint_union_left.mpr ⟨hdisj_PS, hdisj_QS⟩
    rw [Finset.sum_union hdisj_PQS, Finset.sum_union hdisj_PQ,
      Finset.sum_union hdisj_PQS, Finset.sum_union hdisj_PQ]
    rw [← hQ_eq, ← hP_eq, Finset.sum_union hdisj_P2P3, Finset.sum_union hdisj_Q2Q3,
      Finset.sum_union hdisj_P2P3, Finset.sum_union hdisj_Q2Q3]
    have himg_Q2L : ∑ i ∈ Q2, fL i = ∑ j ∈ P2, fL (nxt j) := Finset.sum_image (fun x _ y _ h => hbij.1 h)
    have himg_Q2R : ∑ i ∈ Q2, fR i = ∑ j ∈ P2, fR (nxt j) := Finset.sum_image (fun x _ y _ h => hbij.1 h)
    have himg_Q3L : ∑ i ∈ Q3, fL i = ∑ j ∈ P3, fL (nxt j) := Finset.sum_image (fun x _ y _ h => hbij.1 h)
    have himg_Q3R : ∑ i ∈ Q3, fR i = ∑ j ∈ P3, fR (nxt j) := Finset.sum_image (fun x _ y _ h => hbij.1 h)
    have himg_SL : ∑ i ∈ S, fL i = ∑ j ∈ P3, fL (nxt (nxt j)) :=
      Finset.sum_image (fun x _ y _ h => hbij.1 (hbij.1 h))
    have himg_SR : ∑ i ∈ S, fR i = ∑ j ∈ P3, fR (nxt (nxt j)) :=
      Finset.sum_image (fun x _ y _ h => hbij.1 (hbij.1 h))
    rw [himg_Q2L, himg_Q2R, himg_Q3L, himg_Q3R, himg_SL, himg_SR]
    have hsum2 : (∑ j ∈ P2, fL j) + ∑ j ∈ P2, fL (nxt j) ≤ (∑ j ∈ P2, fR j) + ∑ j ∈ P2, fR (nxt j) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun j hj2 => by
        have hnot3 : j ∉ P3 := (Finset.mem_sdiff.mp hj2).2
        have hjP : j ∈ P := (Finset.mem_sdiff.mp hj2).1
        by_contra hgt; exact hnot3 (Finset.mem_filter.mpr ⟨hjP, by omega⟩))
    have hsum3 : (∑ j ∈ P3, fL j) + ∑ j ∈ P3, fL (nxt j) + ∑ j ∈ P3, fL (nxt (nxt j)) ≤
        (∑ j ∈ P3, fR j) + ∑ j ∈ P3, fR (nxt j) + ∑ j ∈ P3, fR (nxt (nxt j)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun j hj3 => (hP3_spec j hj3).2)
    omega
  -- Sum over R: every i ∈ R has ε i = 0, so fL i ≤ fR i!
  have hsum_R : (∑ i ∈ R, fL i) ≤ ∑ i ∈ R, fR i := by
    apply Finset.sum_le_sum
    intro i hiR
    have hnotP : i ∉ P := fun h => (Finset.mem_sdiff.mp hiR).2 (Finset.mem_union_left S (Finset.mem_union_left _ h))
    have hε0 : ε i = 0 := by
      have : ε i = 0 ∨ ε i = 1 := by have := hε1 i; omega
      rcases this with h0 | h1'; · exact h0
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1'⟩ : i ∈ P) hnotP
    have hsm := hsmall i hε0
    by_cases hodd : (c.a i + e i) % 2 = 1
    · have h3 : 3 ≤ c.a i + e i := by omega
      have hs := valley_q_step_w35 c i; rw [hq i, hε0, pow_zero, mul_one, ← pow_add] at hs
      change 3 ^ (c.a i + e i) - 1 = 2 ^ (c.d i) * c.x (nxt i) at hs
      have hodd1 := c.hx_odd (nxt i); have hx3_1 := c.hx_ge3 (nxt i)
      have hd1 : c.d i = 1 := by
        have hfac := congrArg (fun t => t.factorization 2) hs
        rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd (by omega : ¬(2 ∣ c.x (nxt i))),
          add_zero, two_adic_lte_three_pow_sub_one_w35 (c.a i + e i) (by omega)] at hfac
        simp only [hodd, ↓reduceIte] at hfac; exact hfac.symm
      have he1 : e (nxt i) = 0 := by
        have hadd := valley_q_step_add_one_w35 c i; rw [hq i, hε0, pow_zero, mul_one, ← pow_add, hd1] at hadd
        by_contra hne0
        have h3L : 3 ∣ 2 ^ 1 * (c.x (nxt i) + 1) := by
          rw [hx_eq (nxt i)]
          exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 3 hne0) _) _) _
        rw [hadd] at h3L
        exact absurd ((Nat.dvd_add_right (dvd_pow_self 3 (by omega))).mp h3L) (by decide)
      dsimp only [fL, fR]; rw [hd1, he1]; omega
    · have h10 : 10 ≤ c.a i + e i := by have := c.ha_pos i; omega
      have hle := smooth_fL_le_105_of_drop_le_five_w35 c hx_eq hD_nd3 hd5 hε0 (by omega)
      change 21 * c.d i + 12 * e (nxt i) ≤ 105 at hle
      dsimp only [fL, fR]; omega
  have hdisj_R : Disjoint (P ∪ P.image nxt ∪ S) R := disjoint_sdiff_self_right
  have hunion : (P ∪ P.image nxt ∪ S) ∪ R = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
  have htot : (∑ i : Fin m, fL i) ≤ ∑ i : Fin m, fR i := by
    rw [← hunion, Finset.sum_union hdisj_R, Finset.sum_union hdisj_R]; exact Nat.add_le_add hsum_PQS hsum_R
  have hsum_e : (∑ i : Fin m, e (nxt i)) = ∑ i : Fin m, e i :=
    Fintype.sum_bijective nxt hbij _ _ (fun _ => rfl)
  dsimp only [fL, fR] at htot
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_e,
    ← Finset.mul_sum, Finset.sum_add_distrib, mul_add] at htot
  have h4K := circuit_four_K_lt_seven_B_w35 c
  dsimp only [circuitSumAW35, circuitSumDW35] at h4K
  omega

/-- **HEADLINE THEOREM 2 — COMPLETE `100%` ALL-`3`-COPRIME ODD-`D` BOUNDED-DROP `d_j ≤ 5`
VALLEY EXCLUSION (`[LR2A]`, ZERO CENSUS!)**:
For EVERY `m ≥ 1`, EVERY `3`-coprime odd integer `D ≥ 1` (ALL four residue classes
`D % 8 ∈ {1, 3, 5, 7}`, prime OR composite, including `5 ∣ D`, `7 ∣ D`, `31 ∣ D`!),
NO nontrivial positive integer `3x + 1` `m`-circuit with `∀ j, c.d j ≤ 5` can have every
valley of the form `c.x j + 1 = 2 ^ (c.a j) * 3 ^ e * D ^ ε` (`ε ≤ 1`)! -/
theorem universal_zero_census_all_three_coprime_odd_D_bounded_drop_five_exclusion
    {m : ℕ} (c : MCircuitW35 m) {D : ℕ} (hD_odd : D % 2 = 1) (hD_nd3 : ¬(3 ∣ D))
    (hd5 : ∀ j : Fin m, c.d j ≤ 5) :
    ¬(∀ j : Fin m, ∃ e ε : ℕ, ε ≤ 1 ∧ c.x j + 1 = 2 ^ (c.a j) * 3 ^ e * D ^ ε) := by
  intro hall
  choose e ε hε1 hx_eq using hall
  by_cases hD1 : D = 1
  · exact pure_plus_smooth_kill_w35 c (fun j => ⟨e j, by rw [hx_eq j, hD1, one_pow, mul_one]⟩)
  · have hcases : (D % 8 = 5 ∨ D % 8 = 7) ∨ (D % 8 = 1 ∨ D % 8 = 3) := by omega
    rcases hcases with h57 | h13
    · exact drop_five_mod8_five_seven_kill_w35 c h57 hD_nd3 hd5 hε1 hx_eq
    · have hD11 : 11 ≤ D := by omega
      exact drop_five_mod8_one_three_kill_w35 c h13 hD_nd3 hD11 hd5 hε1 hx_eq

-- ============================================================================
-- §4. HEADLINE THEOREM 3 — UNIVERSAL ALL-`r ≥ 2` `3`-ADIC PROXIMITY KILL (`[LR2B]`)
--     & FIRST-PRINCIPLES PURE-`ℕ` ODD-PRIME `p`-ADIC LTE ULTRAMETRIC DROP/RISE LAWS
-- ============================================================================

private lemma v3_three_pow_mul_valleyQuot_w35 {m : ℕ} (c : MCircuitW35 m) (j : Fin m) :
    (3 ^ (c.a j) * valleyQuotW35 c j).factorization 3 = c.a j + valleyV3W35 c j := by
  have hv := valley_eq_w35 c j
  have hq_pos := valleyQuot_pos_w35 c j
  have hq_v3 : (valleyQuotW35 c j).factorization 3 = valleyV3W35 c j := by
    dsimp only [valleyV3W35]
    rw [hv, Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬(3 ∣ 2)), mul_zero, zero_add]
  rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
    Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same, hq_v3]

private lemma master_v3_sq_divisibility_w35 {m : ℕ} (c : MCircuitW35 m) (j : Fin m) :
    (if c.d j % 2 = 0 then 2 else 1) *
      3 ^ (min (c.a j + valleyV3W35 c j) (valleySqV3W35 c (nextIdxW35 c.hm j)) - 1) ∣ c.d j := by
  have hsq_fac : ∀ i : Fin m, c.x i ^ 2 - 1 = (c.x i - 1) * (c.x i + 1) := by
    intro i; have hx3 := c.hx_ge3 i; have h1 : 1 ≤ c.x i ^ 2 := by nlinarith
    have hz : ((c.x i ^ 2 - 1 : ℕ) : ℤ) = (((c.x i - 1) * (c.x i + 1) : ℕ) : ℤ) := by
      rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
    exact Int.ofNat.inj hz
  have hw_max : ∀ i : Fin m, valleySqV3W35 c i = max (valleyV3W35 c i) (valleyMinusV3W35 c i) := by
    intro i; have hx3 := c.hx_ge3 i; have hnd3 := circuit_three_not_dvd_x_w35 c i
    have hadd_v : valleySqV3W35 c i = valleyMinusV3W35 c i + valleyV3W35 c i := by
      dsimp only [valleySqV3W35, valleyMinusV3W35, valleyV3W35]
      rw [hsq_fac i, Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply]
    have hmod : c.x i % 3 = 1 ∨ c.x i % 3 = 2 := by omega
    rcases hmod with h1m | h2m
    · have hp0 : valleyV3W35 c i = 0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
      rw [hadd_v, hp0]; omega
    · have hm0 : valleyMinusV3W35 c i = 0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
      rw [hadd_v, hm0]; omega
  set k := min (c.a j + valleyV3W35 c j) (valleySqV3W35 c (nextIdxW35 c.hm j))
  have h3k_term : 3 ^ k ∣ 3 ^ (c.a j) * valleyQuotW35 c j := by
    have hv := v3_three_pow_mul_valleyQuot_w35 c j
    have hpos := Nat.mul_pos (by positivity : 0 < 3 ^ (c.a j)) (valleyQuot_pos_w35 c j)
    exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (ne_of_gt hpos)).mpr
      (by rw [hv]; exact min_le_left _ _)
  have h3n_dvd : 3 ∣ 3 ^ (c.a j) * valleyQuotW35 c j :=
    dvd_mul_of_dvd_left (dvd_pow_self 3 (by have := c.ha_pos j; omega)) _
  have hcop23 : Nat.Coprime (2 ^ (c.d j)) 3 := (by decide : Nat.Coprime 2 3).pow_left _
  have hx3 := c.hx_ge3 (nextIdxW35 c.hm j)
  by_cases hdev : c.d j % 2 = 0
  · simp only [hdev, ↓reduceIte]
    have hd2 : 2 ≤ c.d j := by have := c.hd_pos j; omega
    have hadd := valley_q_step_add_one_w35 c j
    have h3_2d : 3 ∣ 2 ^ (c.d j) - 1 := by simpa using two_pow_sub_one_dvd_of_dvd_w35 (show 2 ∣ c.d j by omega)
    have h3p : 3 ∣ c.x (nextIdxW35 c.hm j) + 1 :=
      hcop23.symm.dvd_of_dvd_mul_left (hadd.symm ▸ dvd_add h3n_dvd h3_2d)
    have hm0 : valleyMinusV3W35 c (nextIdxW35 c.hm j) = 0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
    have hw_eq : valleySqV3W35 c (nextIdxW35 c.hm j) = valleyV3W35 c (nextIdxW35 c.hm j) := by
      rw [hw_max, hm0, max_eq_left (Nat.zero_le _)]
    have h3k_lhs : 3 ^ k ∣ 2 ^ (c.d j) * (c.x (nextIdxW35 c.hm j) + 1) :=
      dvd_mul_of_dvd_right ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by omega)).mpr
        (by dsimp only [valleyV3W35] at hw_eq; rw [← hw_eq]; exact min_le_right _ _)) _
    have h3k_2d : 3 ^ k ∣ 2 ^ (c.d j) - 1 := (Nat.dvd_add_right h3k_term).mp (hadd ▸ h3k_lhs)
    have h2d_ne : 2 ^ (c.d j) - 1 ≠ 0 := by
      have : 4 ≤ 2 ^ (c.d j) := calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (c.d j) := Nat.pow_le_pow_right (by decide) hd2
      omega
    have hk_le : k ≤ 1 + (c.d j).factorization 3 := by
      rw [← three_adic_lte_two_pow_sub_one_w35 (c.d j) hd2 hdev]
      exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three h2d_ne).mp h3k_2d
    have h3km1 : 3 ^ (k - 1) ∣ c.d j :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by omega)).mpr (by omega)
    exact ((by decide : Nat.Coprime 2 3).pow_right (k - 1)).mul_dvd_of_dvd_of_dvd (by omega) h3km1
  · simp only [hdev, ↓reduceIte, one_mul]
    have hodd : c.d j % 2 = 1 := by omega
    have hsub := valley_q_step_sub_one_w35 c j
    have hnot1 : 2 ^ (c.d j) % 3 ≠ 1 := by rw [ne_eq, two_pow_mod3_eq_one_iff_even_w35]; omega
    have hnd3 : ¬(3 ∣ 2 ^ (c.d j)) := fun h => absurd (Nat.prime_three.dvd_of_dvd_pow h) (by decide)
    have h3_2dp1 : 3 ∣ 2 ^ (c.d j) + 1 := by omega
    have h3m : 3 ∣ c.x (nextIdxW35 c.hm j) - 1 :=
      hcop23.symm.dvd_of_dvd_mul_left ((Nat.dvd_add_left h3_2dp1).mp (hsub.symm ▸ h3n_dvd))
    have hp0 : valleyV3W35 c (nextIdxW35 c.hm j) = 0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
    have hw_eq : valleySqV3W35 c (nextIdxW35 c.hm j) = valleyMinusV3W35 c (nextIdxW35 c.hm j) := by
      rw [hw_max, hp0, max_eq_right (Nat.zero_le _)]
    have h3k_lhs : 3 ^ k ∣ 2 ^ (c.d j) * (c.x (nextIdxW35 c.hm j) - 1) :=
      dvd_mul_of_dvd_right ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by omega)).mpr
        (by dsimp only [valleyMinusV3W35] at hw_eq; rw [← hw_eq]; exact min_le_right _ _)) _
    have h3k_2dp1 : 3 ^ k ∣ 2 ^ (c.d j) + 1 := (Nat.dvd_add_right h3k_lhs).mp (hsub.symm ▸ h3k_term)
    have hk_le : k ≤ 1 + (c.d j).factorization 3 := by
      rw [← three_adic_lte_two_pow_add_one_w35 (c.hd_pos j) hodd]
      exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by positivity)).mp h3k_2dp1
    exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by have := c.hd_pos j; omega)).mpr (by omega)

/-- Elementary geometric sum factorization in pure `ℕ`:
`(x - y) * ∑ i ∈ range n, x^i * y^(n - 1 - i) = x^n - y^n`. -/
private lemma geom_sum_mul_sub_w35 {x y : ℕ} (hyx : y ≤ x) :
    ∀ n : ℕ, (x - y) * (∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i)) = x ^ n - y ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    have hle_k : y ^ k ≤ x ^ k := Nat.pow_le_pow_left hyx k
    have hle_kp1 : y ^ (k + 1) ≤ x ^ (k + 1) := Nat.pow_le_pow_left hyx (k + 1)
    rw [Finset.sum_range_succ]
    have hshift : ∑ i ∈ Finset.range k, x ^ i * y ^ (k - i) =
        y * ∑ i ∈ Finset.range k, x ^ i * y ^ (k - 1 - i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hik : i < k := Finset.mem_range.mp hi
      have hexp : k - i = (k - 1 - i) + 1 := by omega
      rw [hexp, pow_succ]; ring
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    rw [hshift, mul_add, ← mul_assoc, mul_comm (x - y) y, mul_assoc, ih]
    have hz : ((y * (x ^ k - y ^ k) + (x - y) * x ^ k : ℕ) : ℤ) = ((x ^ (k + 1) - y ^ (k + 1) : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hle_k, Nat.cast_sub hyx, Nat.cast_sub hle_kp1]
      push_cast; rw [pow_succ, pow_succ]; ring
    exact Int.ofNat.inj hz

private lemma sum_range_twice_w35 (n : ℕ) :
    2 * (∑ i ∈ Finset.range n, i) = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases k with
    | zero => simp
    | succ r => simp only [Nat.add_sub_cancel]; ring

/-- Pure-`ℕ` Odd-Prime LTE Coprime Step: if `p` is prime, `p ∣ x - y`, `p ∤ y`, `p ∤ k`, `1 ≤ k`,
then `(x^k - y^k).factorization p = (x - y).factorization p`. -/
private lemma odd_prime_lte_coprime_step_w35 {p x y k : ℕ} (hp : p.Prime)
    (hyx : y < x) (hdvd : p ∣ x - y) (hpy : ¬(p ∣ y)) (hpk : ¬(p ∣ k)) (hk : 1 ≤ k) :
    (x ^ k - y ^ k).factorization p = (x - y).factorization p := by
  set S := ∑ i ∈ Finset.range k, x ^ i * y ^ (k - 1 - i)
  have hfac : x ^ k - y ^ k = (x - y) * S := (geom_sum_mul_sub_w35 (le_of_lt hyx) k).symm
  have hS_ne : S ≠ 0 := by
    have hlt : y ^ k < x ^ k := Nat.pow_lt_pow_left hyx (by omega)
    intro h0; rw [h0, mul_zero] at hfac; omega
  have hxy_z : (x : ZMod p) = (y : ZMod p) := by
    have h0 : ((x - y : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
    rw [Nat.cast_sub (le_of_lt hyx)] at h0
    exact sub_eq_zero.mp h0
  have hS_z : (S : ZMod p) = (k : ZMod p) * (y : ZMod p) ^ (k - 1) := by
    dsimp only [S]; push_cast
    have hcongr : ∑ i ∈ Finset.range k, (x : ZMod p) ^ i * (y : ZMod p) ^ (k - 1 - i) =
        ∑ _i ∈ Finset.range k, (y : ZMod p) ^ (k - 1) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hik : i < k := Finset.mem_range.mp hi
      rw [hxy_z, ← pow_add, show i + (k - 1 - i) = k - 1 by omega]
    rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hp_nd_S : ¬(p ∣ S) := by
    intro hpS
    have h0 : (S : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff S p).mpr hpS
    rw [hS_z] at h0
    have hprod : p ∣ k * y ^ (k - 1) := (ZMod.natCast_eq_zero_iff _ p).mp (by push_cast; exact h0)
    rcases hp.dvd_mul.mp hprod with hk' | hy'
    · exact hpk hk'
    · exact hpy (hp.dvd_of_dvd_pow hy')
  rw [hfac, Nat.factorization_mul (by omega) hS_ne, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hp_nd_S, add_zero]

/-- Pure-`ℕ` Odd-Prime LTE Prime Step via `ZMod (p^2)` nilpotent `d^2 = 0` arithmetic (ZERO `Nat.choose`!):
if `p ≥ 3` is prime, `y < x`, `p ∣ x - y`, `p ∤ y`, then `(x^p - y^p).factorization p = (x - y).factorization p + 1`. -/
private lemma odd_prime_lte_prime_step_w35 {p x y : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hyx : y < x) (hdvd : p ∣ x - y) (hpy : ¬(p ∣ y)) :
    (x ^ p - y ^ p).factorization p = (x - y).factorization p + 1 := by
  set S := ∑ i ∈ Finset.range p, x ^ i * y ^ (p - 1 - i)
  have hfac : x ^ p - y ^ p = (x - y) * S := (geom_sum_mul_sub_w35 (le_of_lt hyx) p).symm
  have hS_ne : S ≠ 0 := by
    have hlt : y ^ p < x ^ p := Nat.pow_lt_pow_left hyx (by omega)
    intro h0; rw [h0, mul_zero] at hfac; omega
  -- Compute y * S in ZMod (p^2) using d = x - y with d^2 = 0 in ZMod (p^2)!
  set d := x - y
  have hx_eq : x = y + d := by omega
  have hd2_zero : (d : ZMod (p ^ 2)) * (d : ZMod (p ^ 2)) = 0 := by
    have hsq : p ^ 2 ∣ d * d := by
      obtain ⟨t, ht⟩ := hdvd; exact ⟨t * t, by rw [ht]; ring⟩
    exact_mod_cast (ZMod.natCast_eq_zero_iff (d * d) (p ^ 2)).mpr hsq
  have hpow_z : ∀ i : ℕ, ((y + d : ZMod (p ^ 2)) ^ i) * (y : ZMod (p ^ 2)) =
      (y : ZMod (p ^ 2)) ^ (i + 1) + (i : ZMod (p ^ 2)) * (y : ZMod (p ^ 2)) ^ i * (d : ZMod (p ^ 2)) := by
    intro i
    induction i with
    | zero => simp
    | succ k ih =>
      calc ((y + d : ZMod (p ^ 2)) ^ (k + 1)) * (y : ZMod (p ^ 2))
          = (y + d : ZMod (p ^ 2)) * (((y + d : ZMod (p ^ 2)) ^ k) * (y : ZMod (p ^ 2))) := by
            rw [pow_succ]; ring
        _ = (y + d : ZMod (p ^ 2)) * ((y : ZMod (p ^ 2)) ^ (k + 1) +
            (k : ZMod (p ^ 2)) * (y : ZMod (p ^ 2)) ^ k * (d : ZMod (p ^ 2))) := by rw [ih]
        _ = (y : ZMod (p ^ 2)) ^ (k + 2) + ((k + 1 : ℕ) : ZMod (p ^ 2)) * (y : ZMod (p ^ 2)) ^ (k + 1) * (d : ZMod (p ^ 2)) +
            (k : ZMod (p ^ 2)) * (y : ZMod (p ^ 2)) ^ k * ((d : ZMod (p ^ 2)) * (d : ZMod (p ^ 2))) := by
            push_cast; rw [pow_succ, pow_succ]; ring
        _ = (y : ZMod (p ^ 2)) ^ (k + 2) + ((k + 1 : ℕ) : ZMod (p ^ 2)) * (y : ZMod (p ^ 2)) ^ (k + 1) * (d : ZMod (p ^ 2)) := by
            rw [hd2_zero, mul_zero, add_zero]
  have hp_odd : p % 2 = 1 := by have := hp.eq_two_or_odd; omega
  have hsum_i_dvd : p ∣ ∑ i ∈ Finset.range p, i := by
    have h2s := sum_range_twice_w35 p
    refine ⟨(p - 1) / 2, ?_⟩
    have : 2 * ((p - 1) / 2) = p - 1 := by omega
    nlinarith
  have hd_sum_zero : (d : ZMod (p ^ 2)) * ((∑ i ∈ Finset.range p, i : ℕ) : ZMod (p ^ 2)) = 0 := by
    have hmul : p ^ 2 ∣ d * ∑ i ∈ Finset.range p, i := by
      obtain ⟨a, ha⟩ := hdvd; obtain ⟨b, hb⟩ := hsum_i_dvd; exact ⟨a * b, by rw [ha, hb]; ring⟩
    exact_mod_cast (ZMod.natCast_eq_zero_iff (d * ∑ i ∈ Finset.range p, i) (p ^ 2)).mpr hmul
  have hyS_z : ((y * S : ℕ) : ZMod (p ^ 2)) = ((p * y ^ p : ℕ) : ZMod (p ^ 2)) := by
    dsimp only [S]; push_cast
    rw [Finset.mul_sum]
    have hstep : ∑ i ∈ Finset.range p, (y : ZMod (p ^ 2)) * ((x : ZMod (p ^ 2)) ^ i * (y : ZMod (p ^ 2)) ^ (p - 1 - i)) =
        ∑ i ∈ Finset.range p, ((y : ZMod (p ^ 2)) ^ p + (i : ZMod (p ^ 2)) * ((y : ZMod (p ^ 2)) ^ (p - 1) * (d : ZMod (p ^ 2)))) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hip : i < p := Finset.mem_range.mp hi
      have hxz : (x : ZMod (p ^ 2)) = (y : ZMod (p ^ 2)) + (d : ZMod (p ^ 2)) := by rw [hx_eq]; push_cast; rfl
      calc (y : ZMod (p ^ 2)) * ((x : ZMod (p ^ 2)) ^ i * (y : ZMod (p ^ 2)) ^ (p - 1 - i))
          = (((y + d : ZMod (p ^ 2)) ^ i) * (y : ZMod (p ^ 2))) * (y : ZMod (p ^ 2)) ^ (p - 1 - i) := by rw [hxz]; ring
        _ = ((y : ZMod (p ^ 2)) ^ (i + 1) + (i : ZMod (p ^ 2)) * (y : ZMod (p ^ 2)) ^ i * (d : ZMod (p ^ 2))) *
            (y : ZMod (p ^ 2)) ^ (p - 1 - i) := by rw [hpow_z i]
        _ = (y : ZMod (p ^ 2)) ^ (i + 1) * (y : ZMod (p ^ 2)) ^ (p - 1 - i) +
            (i : ZMod (p ^ 2)) * ((y : ZMod (p ^ 2)) ^ i * (y : ZMod (p ^ 2)) ^ (p - 1 - i) * (d : ZMod (p ^ 2))) := by ring
        _ = (y : ZMod (p ^ 2)) ^ p + (i : ZMod (p ^ 2)) * ((y : ZMod (p ^ 2)) ^ (p - 1) * (d : ZMod (p ^ 2))) := by
            rw [← pow_add, ← pow_add, show i + 1 + (p - 1 - i) = p by omega, show i + (p - 1 - i) = p - 1 by omega]
    rw [hstep, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul]
    have hkill : (∑ i ∈ Finset.range p, (i : ZMod (p ^ 2))) * ((y : ZMod (p ^ 2)) ^ (p - 1) * (d : ZMod (p ^ 2))) = 0 := by
      have hcast : (∑ i ∈ Finset.range p, (i : ZMod (p ^ 2))) = ((∑ i ∈ Finset.range p, i : ℕ) : ZMod (p ^ 2)) := by push_cast; rfl
      rw [hcast]
      calc ((∑ i ∈ Finset.range p, i : ℕ) : ZMod (p ^ 2)) * ((y : ZMod (p ^ 2)) ^ (p - 1) * (d : ZMod (p ^ 2)))
          = (y : ZMod (p ^ 2)) ^ (p - 1) * ((d : ZMod (p ^ 2)) * ((∑ i ∈ Finset.range p, i : ℕ) : ZMod (p ^ 2))) := by ring
        _ = 0 := by rw [hd_sum_zero, mul_zero]
    rw [hkill, add_zero]
  have hp_dvd_S : p ∣ S := by
    have hmod_eq : (y * S) % p ^ 2 = (p * y ^ p) % p ^ 2 := by
      have := congrArg ZMod.val hyS_z
      rwa [ZMod.val_natCast, ZMod.val_natCast] at this
    have hp_yS : p ∣ y * S := by
      have h1 : (y * S) % p = ((y * S) % (p ^ 2)) % p := by
        rw [sq]; exact (Nat.mod_mul_right_mod _ _ _).symm
      have h2 : (p * y ^ p) % p = ((p * y ^ p) % (p ^ 2)) % p := by
        rw [sq]; exact (Nat.mod_mul_right_mod _ _ _).symm
      rw [hmod_eq, ← h2] at h1
      exact Nat.dvd_of_mod_eq_zero (by rw [h1, Nat.mul_mod_right])
    exact ((hp.coprime_iff_not_dvd).mpr hpy).dvd_of_dvd_mul_left hp_yS
  have hp2_nd_S : ¬(p ^ 2 ∣ S) := by
    intro hp2S
    have h0 : ((y * S : ℕ) : ZMod (p ^ 2)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ (p ^ 2)).mpr (dvd_mul_of_dvd_right hp2S y)
    rw [hyS_z] at h0
    have hp2_pyp : p ^ 2 ∣ p * y ^ p := (ZMod.natCast_eq_zero_iff _ (p ^ 2)).mp h0
    have hp_yp : p ∣ y ^ p := by
      obtain ⟨t, ht⟩ := hp2_pyp; rw [sq] at ht
      exact ⟨t, Nat.mul_left_cancel (by omega : 0 < p) (by rw [← mul_assoc]; exact ht)⟩
    exact hpy (hp.dvd_of_dvd_pow hp_yp)
  have hS_v : S.factorization p = 1 := by
    have hge := (Nat.Prime.pow_dvd_iff_le_factorization hp hS_ne).mp (by rw [pow_one]; exact hp_dvd_S)
    have hlt : ¬(2 ≤ S.factorization p) := fun h =>
      hp2_nd_S ((Nat.Prime.pow_dvd_iff_le_factorization hp hS_ne).mpr h)
    omega
  rw [hfac, Nat.factorization_mul (by omega) hS_ne, Finsupp.add_apply, hS_v]

/-- **FIRST-PRINCIPLES PURE-`ℕ` ODD-PRIME `p`-ADIC LIFTING-THE-EXPONENT (LTE) THEOREM (`∀ p ≥ 3` PRIME)**:
For EVERY odd prime `p ≥ 3`, ALL `y < x` with `p ∣ x - y`, `p ∤ y`, and ALL `n ≥ 1`:
`(x ^ n - y ^ n).factorization p = (x - y).factorization p + n.factorization p`! -/
private lemma odd_prime_lte_w35 {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    ∀ n : ℕ, 1 ≤ n → ∀ {x y : ℕ}, y < x → p ∣ x - y → ¬(p ∣ y) →
      (x ^ n - y ^ n).factorization p = (x - y).factorization p + n.factorization p := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn x y hyx hdvd hpy
    by_cases hpn : p ∣ n
    · obtain ⟨k, hnk⟩ := hpn
      have hk1 : 1 ≤ k := by
        by_contra h0; have : k = 0 := by omega
        rw [this, mul_zero] at hnk; omega
      have hk_lt : k < n := by
        have : p * k = n := hnk.symm; nlinarith
      have hlt_k : y ^ k < x ^ k := Nat.pow_lt_pow_left hyx (by omega)
      have hdvd_k : p ∣ x ^ k - y ^ k := by
        rw [← geom_sum_mul_sub_w35 (le_of_lt hyx) k]; exact dvd_mul_of_dvd_left hdvd _
      have hpy_k : ¬(p ∣ y ^ k) := fun h => hpy (hp.dvd_of_dvd_pow h)
      have hpow_eq : x ^ n - y ^ n = (x ^ k) ^ p - (y ^ k) ^ p := by
        rw [hnk, mul_comm p k, pow_mul, pow_mul]
      have hvn : n.factorization p = k.factorization p + 1 := by
        rw [hnk, Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
          Nat.Prime.factorization_self hp]; omega
      rw [hpow_eq, odd_prime_lte_prime_step_w35 hp hp3 hlt_k hdvd_k hpy_k,
        ih k hk_lt hk1 hyx hdvd hpy, hvn]; ring
    · rw [odd_prime_lte_coprime_step_w35 hp hyx hdvd hpy hpn hn,
        Nat.factorization_eq_zero_of_not_dvd hpn, add_zero]

/-- **HEADLINE THEOREM 3 — UNIVERSAL ZERO-SMOOTHNESS ALL-`r ≥ 2` `3`-ADIC PROXIMITY KILL
(`[LR2B]`) & FIRST-PRINCIPLES ODD-PRIME `p`-ADIC LTE ULTRAMETRIC DROP/RISE MASTER LAWS**:
1. **Universal All-`r ≥ 2` `3`-Adic Proximity Kill (`[LR2B]`, ZERO smoothness!)**:
   - `¬((∀ j, 3 ^ r ∣ c.x j ^ 2 - 1) ∧ (∀ j, c.a j ≤ 4 * 3 ^ (r - 2)))`;
   - Sharper `x_j + 1` version: `¬((∀ j, 3 ^ r ∣ c.x j + 1) ∧ (∀ j, c.a j ≤ 8 * 3 ^ (r - 2)))`;
   - Exact sharpness: `4 * 3 ^ (r - 1) < 3 * (4 * 3 ^ (r - 2) + 1)` & `8 * 3 ^ (r - 1) < 3 * (8 * 3 ^ (r - 2) + 1)`!
2. **First-Principles Pure-`ℕ` Odd-Prime `p`-Adic LTE Theorem (`∀ p ≥ 3` prime)**:
   `(x ^ n - y ^ n).factorization p = (x - y).factorization p + n.factorization p`!
3. **Universal Odd-Prime `p`-Adic `x_j + 1` Ultrametric Drop Law (`∀ p ≥ 5` prime, ZERO smoothness!)**:
   With `o2 := orderOf (2 : ZMod p)` and `w_p := (2 ^ o2 - 1).factorization p`:
   - Pointwise persistence: `p ∣ c.x j + 1 → p ∣ c.x (next j) + 1 → o2 * p ^ (min ((c.x j + 1).factorization p) ((c.x (next j) + 1).factorization p) - w_p) ∣ c.d j`;
   - All-valley `p^r ∣ c.x j + 1` lock: `(∀ j, o2 * p ^ (r - w_p) ∣ c.d j) ∧ 4 * o2 * p ^ (r - w_p) * m < 3 * circuitSumAW35 c ∧ (∃ j, 4 * o2 * p ^ (r - w_p) < 3 * c.a j)`!
4. **Universal Odd-Prime `p`-Adic `x_j` Ultrametric Rise Law (`∀ p ≥ 5` prime, ZERO smoothness!)**:
   With `o32 := orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹)` and `u_p := (3 ^ o32 - 2 ^ o32).factorization p`:
   - Pointwise persistence: `p ∣ c.x j → p ∣ c.x (next j) → o32 * p ^ (min ((c.x j).factorization p) ((c.x (next j)).factorization p) - u_p) ∣ c.a j`;
   - All-valley `p^r ∣ c.x j` lock: `(∀ j, o32 * p ^ (r - u_p) ∣ c.a j) ∧ o32 * p ^ (r - u_p) ∣ circuitGaW35 c ∧ 4 * o32 * p ^ (r - u_p) * m < 7 * circuitSumDW35 c ∧ (∃ j, 4 * o32 * p ^ (r - u_p) < 7 * c.d j)`! -/
theorem universal_zero_census_three_adic_proximity_and_general_odd_prime_lte_ultrametric_laws
    {m : ℕ} (c : MCircuitW35 m) :
    -- (1) Universal Zero-Smoothness All-r ≥ 2 3-Adic Proximity Kill ([LR2B]) & Sharpness
    (∀ r : ℕ, 2 ≤ r →
      ¬((∀ j : Fin m, 3 ^ r ∣ c.x j ^ 2 - 1) ∧ (∀ j : Fin m, c.a j ≤ 4 * 3 ^ (r - 2))) ∧
      ¬((∀ j : Fin m, 3 ^ r ∣ c.x j + 1) ∧ (∀ j : Fin m, c.a j ≤ 8 * 3 ^ (r - 2))) ∧
      4 * 3 ^ (r - 1) < 3 * (4 * 3 ^ (r - 2) + 1) ∧
      8 * 3 ^ (r - 1) < 3 * (8 * 3 ^ (r - 2) + 1)) ∧
    -- (2) First-Principles Pure-ℕ Odd-Prime p-Adic LTE Theorem
    (∀ {p n x y : ℕ}, p.Prime → 3 ≤ p → 1 ≤ n → y < x → p ∣ x - y → ¬(p ∣ y) →
      (x ^ n - y ^ n).factorization p = (x - y).factorization p + n.factorization p) ∧
    -- (3) Universal Odd-Prime p-Adic x_j + 1 Ultrametric Drop Law (∀ p ≥ 5 prime, ZERO smoothness!)
    (∀ {p : ℕ}, p.Prime → 5 ≤ p →
      (∀ j : Fin m, p ∣ c.x j + 1 → p ∣ c.x (nextIdxW35 c.hm j) + 1 →
        orderOf (2 : ZMod p) *
          p ^ (min ((c.x j + 1).factorization p) ((c.x (nextIdxW35 c.hm j) + 1).factorization p) -
            (2 ^ orderOf (2 : ZMod p) - 1).factorization p) ∣ c.d j) ∧
      (∀ r : ℕ, 1 ≤ r → (∀ j : Fin m, p ^ r ∣ c.x j + 1) →
        (∀ j : Fin m, orderOf (2 : ZMod p) * p ^ (r - (2 ^ orderOf (2 : ZMod p) - 1).factorization p) ∣ c.d j) ∧
        4 * orderOf (2 : ZMod p) * p ^ (r - (2 ^ orderOf (2 : ZMod p) - 1).factorization p) * m < 3 * circuitSumAW35 c ∧
        (∃ j : Fin m, 4 * orderOf (2 : ZMod p) * p ^ (r - (2 ^ orderOf (2 : ZMod p) - 1).factorization p) < 3 * c.a j))) ∧
    -- (4) Universal Odd-Prime p-Adic x_j Ultrametric Rise Law (∀ p ≥ 5 prime, ZERO smoothness!)
    (∀ {p : ℕ}, p.Prime → 5 ≤ p →
      (∀ j : Fin m, p ∣ c.x j → p ∣ c.x (nextIdxW35 c.hm j) →
        orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹) *
          p ^ (min ((c.x j).factorization p) ((c.x (nextIdxW35 c.hm j)).factorization p) -
            (3 ^ orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹) - 2 ^ orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹)).factorization p) ∣
          c.a j) ∧
      (∀ r : ℕ, 1 ≤ r → (∀ j : Fin m, p ^ r ∣ c.x j) →
        (∀ j : Fin m, orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹) *
          p ^ (r - (3 ^ orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹) - 2 ^ orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹)).factorization p) ∣
          c.a j) ∧
        orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹) *
          p ^ (r - (3 ^ orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹) - 2 ^ orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹)).factorization p) ∣
          circuitGaW35 c ∧
        4 * orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹) *
          p ^ (r - (3 ^ orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹) - 2 ^ orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹)).factorization p) * m <
          7 * circuitSumDW35 c ∧
        (∃ j : Fin m, 4 * orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹) *
          p ^ (r - (3 ^ orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹) - 2 ^ orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹)).factorization p) <
          7 * c.d j))) := by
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
        simp only [Nat.add_sub_cancel]; rw [hpow]; omega
  -- (1) [LR2B] All-r ≥ 2 3-Adic Proximity Kill
  have h1 : ∀ r : ℕ, 2 ≤ r →
      ¬((∀ j : Fin m, 3 ^ r ∣ c.x j ^ 2 - 1) ∧ (∀ j : Fin m, c.a j ≤ 4 * 3 ^ (r - 2))) ∧
      ¬((∀ j : Fin m, 3 ^ r ∣ c.x j + 1) ∧ (∀ j : Fin m, c.a j ≤ 8 * 3 ^ (r - 2))) ∧
      4 * 3 ^ (r - 1) < 3 * (4 * 3 ^ (r - 2) + 1) ∧
      8 * 3 ^ (r - 1) < 3 * (8 * 3 ^ (r - 2) + 1) := by
    intro r hr
    have hpow_r : 3 ^ (r - 1) = 3 * 3 ^ (r - 2) := by
      conv_lhs => rw [show r - 1 = (r - 2) + 1 by omega, pow_succ]
      ring
    have h4B := circuit_four_B_lt_three_K_w35 c
    refine ⟨?_, ?_, by rw [hpow_r]; omega, by rw [hpow_r]; omega⟩
    · intro ⟨h3r, ha_le⟩
      have hpt : ∀ j : Fin m, 3 * c.a j ≤ 4 * c.d j := by
        intro j
        have hx3 := c.hx_ge3 (nextIdxW35 c.hm j)
        have h9 : 9 ≤ c.x (nextIdxW35 c.hm j) ^ 2 := by nlinarith
        have hw_ge : r ≤ valleySqV3W35 c (nextIdxW35 c.hm j) :=
          (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by omega)).mp (h3r (nextIdxW35 c.hm j))
        have hdiv := master_v3_sq_divisibility_w35 c j
        have h3min : 3 ^ (min (c.a j) r - 1) ∣ c.d j :=
          dvd_trans (Nat.pow_dvd_pow 3 (by omega)) (dvd_trans (dvd_mul_left _ _) hdiv)
        have hd_ge : 3 ^ (min (c.a j) r - 1) ≤ c.d j := Nat.le_of_dvd (by have := c.hd_pos j; omega) h3min
        by_cases hlt : c.a j ≤ r
        · rw [min_eq_left hlt] at hd_ge
          have := h3a_lt (c.a j) (c.ha_pos j); omega
        · rw [min_eq_right (by omega)] at hd_ge
          have := ha_le j; rw [hpow_r] at hd_ge; omega
      have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hpt j)
      rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum
      dsimp only [circuitSumAW35, circuitSumDW35] at h4B; omega
    · intro ⟨h3r, ha_le⟩
      have hpt : ∀ j : Fin m, 3 * c.a j ≤ 4 * c.d j := by
        intro j
        have hx3 := c.hx_ge3 (nextIdxW35 c.hm j)
        have h9 : 9 ≤ c.x (nextIdxW35 c.hm j) ^ 2 := by nlinarith
        have hsq_div : 3 ^ r ∣ c.x (nextIdxW35 c.hm j) ^ 2 - 1 := by
          have hfac : c.x (nextIdxW35 c.hm j) ^ 2 - 1 = (c.x (nextIdxW35 c.hm j) - 1) * (c.x (nextIdxW35 c.hm j) + 1) := by
            have hz : ((c.x (nextIdxW35 c.hm j) ^ 2 - 1 : ℕ) : ℤ) =
                (((c.x (nextIdxW35 c.hm j) - 1) * (c.x (nextIdxW35 c.hm j) + 1) : ℕ) : ℤ) := by
              rw [Nat.cast_sub (by omega : 1 ≤ c.x (nextIdxW35 c.hm j) ^ 2), Nat.cast_mul, Nat.cast_sub (by omega)]
              push_cast; ring
            exact Int.ofNat.inj hz
          rw [hfac]; exact dvd_mul_of_dvd_right (h3r (nextIdxW35 c.hm j)) _
        have hw_ge : r ≤ valleySqV3W35 c (nextIdxW35 c.hm j) :=
          (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by omega)).mp hsq_div
        -- Since 3 ∣ x_{next j} + 1, c.d j MUST be EVEN!
        have hdev : c.d j % 2 = 0 := by
          have hadd := valley_q_step_add_one_w35 c j
          have h3p : 3 ∣ c.x (nextIdxW35 c.hm j) + 1 := dvd_trans (Nat.pow_dvd_pow 3 (by omega : 1 ≤ r)) (h3r (nextIdxW35 c.hm j))
          have h3L : 3 ∣ 3 ^ (c.a j) * valleyQuotW35 c j + (2 ^ (c.d j) - 1) := hadd ▸ dvd_mul_of_dvd_right h3p _
          have h3_2d : 3 ∣ 2 ^ (c.d j) - 1 :=
            (Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_pow_self 3 (by have := c.ha_pos j; omega)) _)).mp h3L
          have h1' : 1 ≤ 2 ^ (c.d j) := Nat.one_le_pow _ _ (by decide)
          exact (two_pow_mod3_eq_one_iff_even_w35 (c.d j)).mp (by omega)
        have hdiv := master_v3_sq_divisibility_w35 c j
        simp only [hdev, ↓reduceIte] at hdiv
        have h23min : 2 * 3 ^ (min (c.a j) r - 1) ∣ c.d j :=
          dvd_trans (Nat.mul_dvd_mul_left 2 (Nat.pow_dvd_pow 3 (by omega))) hdiv
        have hd_ge : 2 * 3 ^ (min (c.a j) r - 1) ≤ c.d j := Nat.le_of_dvd (by have := c.hd_pos j; omega) h23min
        by_cases hlt : c.a j ≤ r
        · rw [min_eq_left hlt] at hd_ge
          have := h3a_lt (c.a j) (c.ha_pos j); omega
        · rw [min_eq_right (by omega)] at hd_ge
          have := ha_le j; rw [hpow_r] at hd_ge; omega
      have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hpt j)
      rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum
      dsimp only [circuitSumAW35, circuitSumDW35] at h4B; omega
  -- (2) First-Principles Odd-Prime LTE
  have h2 : ∀ {p n x y : ℕ}, p.Prime → 3 ≤ p → 1 ≤ n → y < x → p ∣ x - y → ¬(p ∣ y) →
      (x ^ n - y ^ n).factorization p = (x - y).factorization p + n.factorization p :=
    fun hp hp3 hn hyx hdvd hpy => odd_prime_lte_w35 hp hp3 _ hn hyx hdvd hpy
  -- (3) Universal Odd-Prime p-Adic x_j + 1 Ultrametric Drop Law
  have h3 : ∀ {p : ℕ}, p.Prime → 5 ≤ p →
      (∀ j : Fin m, p ∣ c.x j + 1 → p ∣ c.x (nextIdxW35 c.hm j) + 1 →
        orderOf (2 : ZMod p) *
          p ^ (min ((c.x j + 1).factorization p) ((c.x (nextIdxW35 c.hm j) + 1).factorization p) -
            (2 ^ orderOf (2 : ZMod p) - 1).factorization p) ∣ c.d j) ∧
      (∀ r : ℕ, 1 ≤ r → (∀ j : Fin m, p ^ r ∣ c.x j + 1) →
        (∀ j : Fin m, orderOf (2 : ZMod p) * p ^ (r - (2 ^ orderOf (2 : ZMod p) - 1).factorization p) ∣ c.d j) ∧
        4 * orderOf (2 : ZMod p) * p ^ (r - (2 ^ orderOf (2 : ZMod p) - 1).factorization p) * m < 3 * circuitSumAW35 c ∧
        (∃ j : Fin m, 4 * orderOf (2 : ZMod p) * p ^ (r - (2 ^ orderOf (2 : ZMod p) - 1).factorization p) < 3 * c.a j)) := by
    intro p hp hp5
    have : NeZero p := ⟨by omega⟩
    set o2 := orderOf (2 : ZMod p)
    have hp_odd : p % 2 = 1 := by have := hp.eq_two_or_odd; omega
    have h2_val : (2 : ZMod p).val = 2 := by simpa using ZMod.val_natCast_of_lt (a := 2) (n := p) (by omega)
    have hgcd2 : Nat.gcd 2 p = 1 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
    have h2inv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := by rw [ZMod.mul_inv_eq_gcd, h2_val, hgcd2]; simp
    have hinv2 : (2 : ZMod p)⁻¹ * (2 : ZMod p) = 1 := by rw [mul_comm]; exact h2inv
    let u2 : (ZMod p)ˣ := ⟨2, (2 : ZMod p)⁻¹, h2inv, hinv2⟩
    have ho2_pos : 0 < o2 := by
      dsimp only [o2]; change 0 < orderOf (u2 : ZMod p); rw [orderOf_units]; exact orderOf_pos u2
    have hp_dvd_2o : p ∣ 2 ^ o2 - 1 := by
      have hpow : (2 : ZMod p) ^ o2 = 1 := pow_orderOf_eq_one (2 : ZMod p)
      have h0 : ((2 ^ o2 - 1 : ℕ) : ZMod p) = 0 := by
        rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide))]; push_cast; rw [hpow, sub_self]
      exact (ZMod.natCast_eq_zero_iff _ p).mp h0
    have hpt : ∀ j : Fin m, p ∣ c.x j + 1 → p ∣ c.x (nextIdxW35 c.hm j) + 1 →
        o2 * p ^ (min ((c.x j + 1).factorization p) ((c.x (nextIdxW35 c.hm j) + 1).factorization p) -
          (2 ^ o2 - 1).factorization p) ∣ c.d j := by
      intro j hpj hpnx
      set k := min ((c.x j + 1).factorization p) ((c.x (nextIdxW35 c.hm j) + 1).factorization p)
      have hk1 : 1 ≤ k := le_min (Nat.Prime.factorization_pos_of_dvd hp (by omega) hpj)
        (Nat.Prime.factorization_pos_of_dvd hp (by omega) hpnx)
      have hpk_q : p ^ k ∣ valleyQuotW35 c j := by
        have hpk_x : p ^ k ∣ c.x j + 1 := (Nat.Prime.pow_dvd_iff_le_factorization hp (by omega)).mpr (min_le_left _ _)
        rw [valley_eq_w35 c j] at hpk_x
        have hcop : Nat.Coprime (p ^ k) (2 ^ (c.a j)) :=
          ((hp.coprime_iff_not_dvd).mpr (fun h => by have := Nat.le_of_dvd (by decide) h; omega)).pow k (c.a j)
        exact hcop.dvd_of_dvd_mul_left hpk_x
      have hpk_nx : p ^ k ∣ c.x (nextIdxW35 c.hm j) + 1 :=
        (Nat.Prime.pow_dvd_iff_le_factorization hp (by omega)).mpr (min_le_right _ _)
      have hadd := valley_q_step_add_one_w35 c j
      have hpk_2d : p ^ k ∣ 2 ^ (c.d j) - 1 :=
        (Nat.dvd_add_right (dvd_mul_of_dvd_right hpk_q _)).mp (hadd ▸ dvd_mul_of_dvd_right hpk_nx _)
      have hp_2d : p ∣ 2 ^ (c.d j) - 1 := dvd_trans (dvd_pow_self p (by omega)) hpk_2d
      have ho2_dj : o2 ∣ c.d j := by
        rw [orderOf_dvd_iff_pow_eq_one]
        have h0 : ((2 ^ (c.d j) - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hp_2d
        rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide))] at h0; push_cast at h0
        exact sub_eq_zero.mp h0
      obtain ⟨q, hq_eq⟩ := ho2_dj
      have hq1 : 1 ≤ q := by
        by_contra h0; have : q = 0 := by omega
        rw [this, mul_zero] at hq_eq; have := c.hd_pos j; omega
      have h2o_gt1 : 1 < 2 ^ o2 := by
        have : 2 ≤ 2 ^ o2 := calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ o2 := Nat.pow_le_pow_right (by decide) ho2_pos
        omega
      have hlte := odd_prime_lte_w35 hp (by omega) q hq1 h2o_gt1 hp_dvd_2o
        (fun h => by have := Nat.le_of_dvd (by decide) h; omega)
      rw [one_pow, ← pow_mul, ← hq_eq] at hlte
      have h2d_ne : 2 ^ (c.d j) - 1 ≠ 0 := by
        have : 2 ≤ 2 ^ (c.d j) := calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ (c.d j) := Nat.pow_le_pow_right (by decide) (c.hd_pos j)
        omega
      have hk_le : k ≤ (2 ^ o2 - 1).factorization p + q.factorization p := by
        rw [← hlte]; exact (Nat.Prime.pow_dvd_iff_le_factorization hp h2d_ne).mp hpk_2d
      have hpw_q : p ^ (k - (2 ^ o2 - 1).factorization p) ∣ q :=
        (Nat.Prime.pow_dvd_iff_le_factorization hp (by omega)).mpr (by omega)
      rw [hq_eq]; exact Nat.mul_dvd_mul_left o2 hpw_q
    refine ⟨hpt, ?_⟩
    intro r hr hall
    have hd_all : ∀ j : Fin m, o2 * p ^ (r - (2 ^ o2 - 1).factorization p) ∣ c.d j := by
      intro j
      have hpj : p ∣ c.x j + 1 := dvd_trans (dvd_pow_self p (by omega)) (hall j)
      have hpnx : p ∣ c.x (nextIdxW35 c.hm j) + 1 := dvd_trans (dvd_pow_self p (by omega)) (hall (nextIdxW35 c.hm j))
      have hmin_ge : r ≤ min ((c.x j + 1).factorization p) ((c.x (nextIdxW35 c.hm j) + 1).factorization p) :=
        le_min ((Nat.Prime.pow_dvd_iff_le_factorization hp (by omega)).mp (hall j))
          ((Nat.Prime.pow_dvd_iff_le_factorization hp (by omega)).mp (hall (nextIdxW35 c.hm j)))
      exact dvd_trans (Nat.mul_dvd_mul_left o2 (Nat.pow_dvd_pow p (by omega))) (hpt j hpj hpnx)
    set L := o2 * p ^ (r - (2 ^ o2 - 1).factorization p)
    have hB_ge : L * m ≤ circuitSumDW35 c := by
      have hle : ∀ j : Fin m, L ≤ c.d j := fun j => Nat.le_of_dvd (by have := c.hd_pos j; omega) (hd_all j)
      have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hle j)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm] at hsum
      exact hsum
    have h4B := circuit_four_B_lt_three_K_w35 c
    have h4L : 4 * L * m < 3 * circuitSumAW35 c := by nlinarith
    have hex : ∃ j : Fin m, 4 * L < 3 * c.a j := by
      by_contra hno
      have hall_le : ∀ j : Fin m, 3 * c.a j ≤ 4 * L := fun j => by by_contra hgt; exact hno ⟨j, by omega⟩
      have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hall_le j)
      rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
      dsimp only [circuitSumAW35] at h4L; nlinarith
    refine ⟨hd_all, by dsimp only [L] at h4L; rw [← mul_assoc] at h4L; exact h4L, ?_⟩
    obtain ⟨j, hj⟩ := hex; exact ⟨j, by dsimp only [L] at hj; rw [← mul_assoc] at hj; exact hj⟩
  -- (4) Universal Odd-Prime p-Adic x_j Ultrametric Rise Law (DUAL!)
  have h4 : ∀ {p : ℕ}, p.Prime → 5 ≤ p →
      (∀ j : Fin m, p ∣ c.x j → p ∣ c.x (nextIdxW35 c.hm j) →
        orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹) *
          p ^ (min ((c.x j).factorization p) ((c.x (nextIdxW35 c.hm j)).factorization p) -
            (3 ^ orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹) - 2 ^ orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹)).factorization p) ∣
          c.a j) ∧
      (∀ r : ℕ, 1 ≤ r → (∀ j : Fin m, p ^ r ∣ c.x j) →
        (∀ j : Fin m, orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹) *
          p ^ (r - (3 ^ orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹) - 2 ^ orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹)).factorization p) ∣
          c.a j) ∧
        orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹) *
          p ^ (r - (3 ^ orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹) - 2 ^ orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹)).factorization p) ∣
          circuitGaW35 c ∧
        4 * orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹) *
          p ^ (r - (3 ^ orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹) - 2 ^ orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹)).factorization p) * m <
          7 * circuitSumDW35 c ∧
        (∃ j : Fin m, 4 * orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹) *
          p ^ (r - (3 ^ orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹) - 2 ^ orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹)).factorization p) <
          7 * c.d j)) := by
    intro p hp hp5
    have : NeZero p := ⟨by omega⟩
    set o32 := orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹)
    have h2_val : (2 : ZMod p).val = 2 := by simpa using ZMod.val_natCast_of_lt (a := 2) (n := p) (by omega)
    have h3_val : (3 : ZMod p).val = 3 := by simpa using ZMod.val_natCast_of_lt (a := 3) (n := p) (by omega)
    have hp_odd : p % 2 = 1 := by have := hp.eq_two_or_odd; omega
    have hgcd2 : Nat.gcd 2 p = 1 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
    have hgcd3 : Nat.gcd 3 p = 1 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (fun h => by
      rcases hp.eq_one_or_self_of_dvd 3 h with h1 | h3 <;> omega)
    have h2inv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := by rw [ZMod.mul_inv_eq_gcd, h2_val, hgcd2]; simp
    have hinv2 : (2 : ZMod p)⁻¹ * (2 : ZMod p) = 1 := by rw [mul_comm]; exact h2inv
    have h3inv : (3 : ZMod p) * (3 : ZMod p)⁻¹ = 1 := by rw [ZMod.mul_inv_eq_gcd, h3_val, hgcd3]; simp
    have hmul_32 : ((3 : ZMod p) * (2 : ZMod p)⁻¹) * ((2 : ZMod p) * (3 : ZMod p)⁻¹) = 1 := by
      calc ((3 : ZMod p) * (2 : ZMod p)⁻¹) * ((2 : ZMod p) * (3 : ZMod p)⁻¹)
          = ((3 : ZMod p) * (3 : ZMod p)⁻¹) * ((2 : ZMod p)⁻¹ * (2 : ZMod p)) := by ring
        _ = 1 := by rw [h3inv, hinv2, mul_one]
    let u32 : (ZMod p)ˣ := ⟨(3 : ZMod p) * (2 : ZMod p)⁻¹, (2 : ZMod p) * (3 : ZMod p)⁻¹, hmul_32, by rw [mul_comm]; exact hmul_32⟩
    have ho32_pos : 0 < o32 := by
      dsimp only [o32]; change 0 < orderOf (u32 : ZMod p); rw [orderOf_units]; exact orderOf_pos u32
    have hp_dvd_32o : p ∣ 3 ^ o32 - 2 ^ o32 := by
      have hpow : ((3 : ZMod p) * (2 : ZMod p)⁻¹) ^ o32 = 1 := pow_orderOf_eq_one _
      have h32 : (3 : ZMod p) ^ o32 = (2 : ZMod p) ^ o32 := by
        calc (3 : ZMod p) ^ o32 = (3 : ZMod p) ^ o32 * ((2 : ZMod p)⁻¹ * (2 : ZMod p)) ^ o32 := by rw [hinv2, one_pow, mul_one]
          _ = ((3 : ZMod p) * (2 : ZMod p)⁻¹) ^ o32 * (2 : ZMod p) ^ o32 := by rw [mul_pow, mul_pow]; ring
          _ = (2 : ZMod p) ^ o32 := by rw [hpow, one_mul]
      have h0 : ((3 ^ o32 - 2 ^ o32 : ℕ) : ZMod p) = 0 := by
        rw [Nat.cast_sub (le_of_lt (two_pow_lt_three_pow_w35 ho32_pos))]; push_cast; exact sub_eq_zero.mpr h32
      exact (ZMod.natCast_eq_zero_iff _ p).mp h0
    have hpt : ∀ j : Fin m, p ∣ c.x j → p ∣ c.x (nextIdxW35 c.hm j) →
        o32 * p ^ (min ((c.x j).factorization p) ((c.x (nextIdxW35 c.hm j)).factorization p) -
          (3 ^ o32 - 2 ^ o32).factorization p) ∣ c.a j := by
      intro j hpj hpnx
      set l := min ((c.x j).factorization p) ((c.x (nextIdxW35 c.hm j)).factorization p)
      have hx3j := c.hx_ge3 j; have hx3nx := c.hx_ge3 (nextIdxW35 c.hm j)
      have hl1 : 1 ≤ l := le_min (Nat.Prime.factorization_pos_of_dvd hp (by omega) hpj)
        (Nat.Prime.factorization_pos_of_dvd hp (by omega) hpnx)
      have hpl_j : p ^ l ∣ c.x j := (Nat.Prime.pow_dvd_iff_le_factorization hp (by omega)).mpr (min_le_left _ _)
      have hpl_nx : p ^ l ∣ c.x (nextIdxW35 c.hm j) := (Nat.Prime.pow_dvd_iff_le_factorization hp (by omega)).mpr (min_le_right _ _)
      have hs := c.hstep j
      have hpl_sub : p ^ l ∣ 3 ^ (c.a j) - 2 ^ (c.a j) :=
        (Nat.dvd_add_right (dvd_mul_of_dvd_right hpl_j _)).mp (hs ▸ dvd_mul_of_dvd_left hpl_nx _)
      have hp_sub : p ∣ 3 ^ (c.a j) - 2 ^ (c.a j) := dvd_trans (dvd_pow_self p (by omega)) hpl_sub
      have ho32_aj : o32 ∣ c.a j := by
        rw [orderOf_dvd_iff_pow_eq_one]
        have h0 : ((3 ^ (c.a j) - 2 ^ (c.a j) : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hp_sub
        rw [Nat.cast_sub (le_of_lt (two_pow_lt_three_pow_w35 (c.ha_pos j)))] at h0; push_cast at h0
        have h32 := sub_eq_zero.mp h0
        rw [mul_pow, h32, ← mul_pow, h2inv, one_pow]
      obtain ⟨q, hq_eq⟩ := ho32_aj
      have hq1 : 1 ≤ q := by
        by_contra h0; have : q = 0 := by omega
        rw [this, mul_zero] at hq_eq; have := c.ha_pos j; omega
      have hlt_o : 2 ^ o32 < 3 ^ o32 := two_pow_lt_three_pow_w35 ho32_pos
      have hp_nd_2o : ¬(p ∣ 2 ^ o32) := fun h => by have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h); omega
      have hlte := odd_prime_lte_w35 hp (by omega) q hq1 hlt_o hp_dvd_32o hp_nd_2o
      rw [← pow_mul, ← pow_mul, ← hq_eq] at hlte
      have hsub_ne : 3 ^ (c.a j) - 2 ^ (c.a j) ≠ 0 := by have := two_pow_lt_three_pow_w35 (c.ha_pos j); omega
      have hl_le : l ≤ (3 ^ o32 - 2 ^ o32).factorization p + q.factorization p := by
        rw [← hlte]; exact (Nat.Prime.pow_dvd_iff_le_factorization hp hsub_ne).mp hpl_sub
      have hpu_q : p ^ (l - (3 ^ o32 - 2 ^ o32).factorization p) ∣ q :=
        (Nat.Prime.pow_dvd_iff_le_factorization hp (by omega)).mpr (by omega)
      rw [hq_eq]; exact Nat.mul_dvd_mul_left o32 hpu_q
    refine ⟨hpt, ?_⟩
    intro r hr hall
    have ha_all : ∀ j : Fin m, o32 * p ^ (r - (3 ^ o32 - 2 ^ o32).factorization p) ∣ c.a j := by
      intro j
      have hx3j := c.hx_ge3 j; have hx3nx := c.hx_ge3 (nextIdxW35 c.hm j)
      have hpj : p ∣ c.x j := dvd_trans (dvd_pow_self p (by omega)) (hall j)
      have hpnx : p ∣ c.x (nextIdxW35 c.hm j) := dvd_trans (dvd_pow_self p (by omega)) (hall (nextIdxW35 c.hm j))
      have hmin_ge : r ≤ min ((c.x j).factorization p) ((c.x (nextIdxW35 c.hm j)).factorization p) :=
        le_min ((Nat.Prime.pow_dvd_iff_le_factorization hp (by omega)).mp (hall j))
          ((Nat.Prime.pow_dvd_iff_le_factorization hp (by omega)).mp (hall (nextIdxW35 c.hm j)))
      exact dvd_trans (Nat.mul_dvd_mul_left o32 (Nat.pow_dvd_pow p (by omega))) (hpt j hpj hpnx)
    set M := o32 * p ^ (r - (3 ^ o32 - 2 ^ o32).factorization p)
    have hM_ga : M ∣ circuitGaW35 c := Finset.dvd_gcd (fun j _ => ha_all j)
    have hK_ge : M * m ≤ circuitSumAW35 c := by
      have hle : ∀ j : Fin m, M ≤ c.a j := fun j => Nat.le_of_dvd (by have := c.ha_pos j; omega) (ha_all j)
      have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hle j)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm] at hsum
      exact hsum
    have h4K := circuit_four_K_lt_seven_B_w35 c
    have h4M : 4 * M * m < 7 * circuitSumDW35 c := by nlinarith
    have hex : ∃ j : Fin m, 4 * M < 7 * c.d j := by
      by_contra hno
      have hall_le : ∀ j : Fin m, 7 * c.d j ≤ 4 * M := fun j => by by_contra hgt; exact hno ⟨j, by omega⟩
      have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hall_le j)
      rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
      dsimp only [circuitSumDW35] at h4M; nlinarith
    refine ⟨ha_all, hM_ga, by dsimp only [M] at h4M; rw [← mul_assoc] at h4M; exact h4M, ?_⟩
    obtain ⟨j, hj⟩ := hex; exact ⟨j, by dsimp only [M] at hj; rw [← mul_assoc] at hj; exact hj⟩
  exact ⟨h1, h2, h3, h4⟩

-- ============================================================================
-- §5. MANDATORY BRUTAL DOUBLE FALSIFICATION (`8` RAZOR-SHARP WITNESSES!) &
--     UNIFIED CAPSTONE MASTER
-- ============================================================================

/-- **HEADLINE THEOREM 4 — MANDATORY BRUTAL DOUBLE FALSIFICATION (`8` RAZOR-SHARP WITNESSES!)**:
1. **Mixed `{2, 3}`-Smooth Falsification on `3x - 1` `{5, 7}`**: `5 - 1 = 2^2` (`Type -`)
   AND `7 + 1 = 2^3` (`Type +`, with `d = 1 ≤ 4`)!
2. **Mixed `{2, 3}`-Smooth Falsification on `ℤ_{(2)}` `5/7` & `65/47`**:
   `5/7 + 1 = 2^2 * 3 / 7` (`Type +`) & `65/47 - 1 = 2 * 3^2 / 47` (`Type -`)!
3. **`[LR2A]` `d_j ≤ 5` Falsification on `3x - 1` `{17..91}` (`d = (1, 3) ≤ 5, D = 5`) & `5x + 1` `{1, 3}` (`d = (1, 1) ≤ 5`)**!
4. **`[LR2A]` Exact `d_j = 6` Sharp Boundary Witness**: `7 * (6 + 3) > 4 * (1 + 13)` AND `3^15 > 2 * 2^22`!
5. **`[LR2B]` `r = 2` `ℤ_{(2)}` `2`-Circuit Falsification `(19/503, 35/503)`**:
   `a = (1, 1) ≤ 4`, `d = (3, 4)`, `9 ∣ (19 + 503)` & `9 ∣ (503 - 35)`, violating `4 B < 3 K` (`B/K = 7/2`)!
6. **`[LR2B]` `r = 3` `ℤ_{(2)}` `1`-Circuit Falsification `19/4069`**:
   `a = 3 ≤ 12`, `d = 9`, `81 ∣ (4069 - 19)`, violating `4 B < 3 K` (`B/K = 3`)!
7. **Odd-Prime `p = 5` `p`-Adic LTE Sharp Equality Witnesses**:
   - `ℤ_{(2)}` `1`-circuit **`58025/6487`** (`a = 10, d = 6`): `5^2 ∣ 58025`, attaining **LITERAL EXACT EQUALITY**
     `a = 10 = ord_5(3·2⁻¹) * 5^{2 - 1}` (`2 * 5 = 10`)!
   - `ℤ_{(2)}` `1`-circuit **`1/2097149`** (`a = 1, d = 20`): `5^2 ∣ (1 + 2097149)`, attaining **LITERAL EXACT EQUALITY**
     `d = 20 = ord_5(2) * 5^{2 - 1}` (`4 * 5 = 20`)!
8. **Exact Diophantine Witnesses**: `3^3 - 1 = 2^1 * (2^2 * 3^1 + 1)` (`x = 13`) AND `3^4 - 1 = 2^4 * (2^2 + 1)` (`x = 5`)! -/
theorem wave35_mandatory_double_falsification :
    -- (1) Mixed {2,3}-smooth 3x - 1 {5, 7}: 5 - 1 = 2^2 & 7 + 1 = 2^3
    (3 * 5 - 1 = 2 * 7 ∧ 3 * 7 - 1 = 4 * 5 ∧ 5 - 1 = 2 ^ 2 ∧ 7 + 1 = 2 ^ 3) ∧
    -- (2) Mixed {2,3}-smooth Z_(2) 5/7 & 65/47
    ((3 ^ 2 * (5 / 7 : ℚ) + (3 ^ 2 - 2 ^ 2)) / 2 ^ (2 + 2) = 5 / 7 ∧
      (5 / 7 : ℚ) + 1 = (2 ^ 2 * 3 : ℚ) / 7 ∧
      (3 ^ 4 * (65 / 47 : ℚ) + (3 ^ 4 - 2 ^ 4)) / 2 ^ (4 + 3) = 65 / 47 ∧
      (65 / 47 : ℚ) - 1 = (2 * 3 ^ 2 : ℚ) / 47) ∧
    -- (3) [LR2A] d_j ≤ 5 falsification on 3x - 1 {17..91} & 5x + 1 {1, 3}
    (3 ^ 4 * 17 - (3 ^ 4 - 2 ^ 4) = 2 ^ (4 + 1) * 41 ∧
      3 ^ 3 * 41 - (3 ^ 3 - 2 ^ 3) = 2 ^ (3 + 3) * 17 ∧
      5 * 1 + 1 = 2 * 3 ∧ 5 * 3 + 1 = 16 * 1) ∧
    -- (4) Exact d_j = 6 sharp boundary witness
    (4 * (1 + 13) < 7 * (6 + 3) ∧ 2 * 2 ^ 22 < 3 ^ 15) ∧
    -- (5) [LR2B] r = 2 Z_(2) 2-circuit (19/503, 35/503) (a=(1,1) ≤ 4, d=(3,4), 9 | x^2 - 1)
    ((3 ^ 1 * (19 / 503 : ℚ) + (3 ^ 1 - 2 ^ 1)) / 2 ^ (1 + 3) = 35 / 503 ∧
      (3 ^ 1 * (35 / 503 : ℚ) + (3 ^ 1 - 2 ^ 1)) / 2 ^ (1 + 4) = 19 / 503 ∧
      9 ∣ 19 + 503 ∧ 9 ∣ 503 - 35 ∧ 3 * (1 + 1) < 4 * (3 + 4)) ∧
    -- (6) [LR2B] r = 3 Z_(2) 1-circuit 19/4069 (a=3 ≤ 12, d=9, 81 | 4069 - 19)
    ((3 ^ 3 * (19 / 4069 : ℚ) + (3 ^ 3 - 2 ^ 3)) / 2 ^ (3 + 9) = 19 / 4069 ∧
      81 ∣ 4069 - 19 ∧ 3 * 3 < 4 * 9) ∧
    -- (7) Odd-prime p = 5 LTE sharp equality witnesses: 58025/6487 (a = 10 = 2*5) & 1/2097149 (d = 20 = 4*5)
    ((3 ^ 10 * (58025 / 6487 : ℚ) + (3 ^ 10 - 2 ^ 10)) / 2 ^ (10 + 6) = 58025 / 6487 ∧
      5 ^ 2 ∣ 58025 ∧ orderOf ((3 : ZMod 5) * (2 : ZMod 5)⁻¹) * 5 ^ (2 - 1) = 10 ∧
      (3 ^ 1 * (1 / 2097149 : ℚ) + (3 ^ 1 - 2 ^ 1)) / 2 ^ (1 + 20) = 1 / 2097149 ∧
      5 ^ 2 ∣ 1 + 2097149 ∧ orderOf (2 : ZMod 5) * 5 ^ (2 - 1) = 20) ∧
    -- (8) Exact Diophantine classification witnesses
    (3 ^ 3 - 1 = 2 ^ 1 * (2 ^ 2 * 3 ^ 1 + 1) ∧ 3 ^ 4 - 1 = 2 ^ 4 * (2 ^ 2 + 1)) := by
  have hord32 : orderOf ((3 : ZMod 5) * (2 : ZMod 5)⁻¹) = 2 := by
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
  have hord2 : orderOf (2 : ZMod 5) = 4 := by
    have hd4 : orderOf (2 : ZMod 5) ∣ 4 := orderOf_dvd_iff_pow_eq_one.mpr (by decide)
    have hle4 : orderOf (2 : ZMod 5) ≤ 4 := Nat.le_of_dvd (by decide) hd4
    have hne0 : orderOf (2 : ZMod 5) ≠ 0 := fun h => by rw [h, zero_dvd_iff] at hd4; omega
    have hne1 : orderOf (2 : ZMod 5) ≠ 1 := fun h => by
      have hpow := pow_orderOf_eq_one (2 : ZMod 5); rw [h] at hpow; exact absurd hpow (by decide)
    have hne2 : orderOf (2 : ZMod 5) ≠ 2 := fun h => by
      have hpow := pow_orderOf_eq_one (2 : ZMod 5); rw [h] at hpow; exact absurd hpow (by decide)
    have hne3 : orderOf (2 : ZMod 5) ≠ 3 := fun h => by rw [h] at hd4; exact absurd hd4 (by decide)
    omega
  exact ⟨⟨by decide, by decide, by decide, by decide⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by decide, by decide, by decide, by decide⟩,
    ⟨by decide, by decide⟩,
    ⟨by norm_num, by norm_num, by decide, by decide, by decide⟩,
    ⟨by norm_num, by decide, by decide⟩,
    ⟨by norm_num, by decide, by rw [hord32]; decide, by norm_num, by decide, by rw [hord2]; decide⟩,
    ⟨by decide, by decide⟩⟩

/-- **PHASE 25 PILLAR 2 WAVE 35 UNIFIED CAPSTONE MASTER**:
Combines:
1. Exact Pure-`ℕ` Fermat Diophantine Classification, Complete Unconditional Mixed `{2, 3}`-Smooth
   `(x_j + 1)` ∪ Fermat `(2^b + 1)` Exclusion, & Exact Mixed `{2, 3}`-Smooth `(x_j ± 1)` Rigidity
   & Parity-Lock Theorem (`[LS2]`);
2. Complete `100%` All-`3`-Coprime Odd-`D` Bounded-Drop `d_j ≤ 5` Valley Exclusion (`[LR2A]`);
3. Universal Zero-Smoothness All-`r ≥ 2` `3`-Adic Proximity Kill (`[LR2B]`) & First-Principles
   Odd-Prime `p`-Adic LTE Ultrametric Drop/Rise Master Laws;
4. 8-Witness Mandatory Brutal Double Falsification. -/
theorem phase25_pillar2_wave35_zero_census_mixed_smooth_drop_five_proximity_and_odd_prime_lte_master :
    -- (1) Exact Fermat Diophantine + Complete Mixed {2,3}-Smooth (x+1) ∪ Fermat + Mixed (x±1) Parity-Lock
    ((∀ {n d b : ℕ}, 1 ≤ n → 1 ≤ d → 1 ≤ b → ¬(3 ∣ 2 ^ b + 1) →
        (3 ^ n - 1 = 2 ^ d * (2 ^ b + 1) ↔ n = 4 ∧ d = 4 ∧ b = 2)) ∧
      (∀ {m : ℕ} (c : MCircuitW35 m),
        ¬(∀ j : Fin m, (∃ a e : ℕ, c.x j + 1 = 2 ^ a * 3 ^ e) ∨ (∃ b : ℕ, c.x j - 1 = 2 ^ b))) ∧
      (∀ {m : ℕ} (c : MCircuitW35 m),
        ((∀ j : Fin m, c.d j ≤ 4) ∨ (∀ j : Fin m, c.d j % 2 = 0) ∨ (∀ j : Fin m, c.d j % 2 = 1)) →
        ¬(∀ j : Fin m, (∃ a e : ℕ, c.x j + 1 = 2 ^ a * 3 ^ e) ∨ (∃ b g : ℕ, c.x j - 1 = 2 ^ b * 3 ^ g)))) ∧
    -- (2) Complete 100% All-3-Coprime Odd-D Bounded-Drop d_j ≤ 5 Exclusion ([LR2A])
    (∀ {m : ℕ} (c : MCircuitW35 m) {D : ℕ}, D % 2 = 1 → ¬(3 ∣ D) → (∀ j : Fin m, c.d j ≤ 5) →
      ¬(∀ j : Fin m, ∃ e ε : ℕ, ε ≤ 1 ∧ c.x j + 1 = 2 ^ (c.a j) * 3 ^ e * D ^ ε)) ∧
    -- (3) Universal All-r ≥ 2 3-Adic Proximity Kill ([LR2B]) & Odd-Prime p-Adic LTE Drop/Rise Locks
    (∀ {m : ℕ} (c : MCircuitW35 m),
      (∀ r : ℕ, 2 ≤ r →
        ¬((∀ j : Fin m, 3 ^ r ∣ c.x j ^ 2 - 1) ∧ (∀ j : Fin m, c.a j ≤ 4 * 3 ^ (r - 2))) ∧
        ¬((∀ j : Fin m, 3 ^ r ∣ c.x j + 1) ∧ (∀ j : Fin m, c.a j ≤ 8 * 3 ^ (r - 2)))) ∧
      (∀ {p r : ℕ}, p.Prime → 5 ≤ p → 1 ≤ r → (∀ j : Fin m, p ^ r ∣ c.x j + 1) →
        4 * orderOf (2 : ZMod p) * p ^ (r - (2 ^ orderOf (2 : ZMod p) - 1).factorization p) * m < 3 * circuitSumAW35 c) ∧
      (∀ {p r : ℕ}, p.Prime → 5 ≤ p → 1 ≤ r → (∀ j : Fin m, p ^ r ∣ c.x j) →
        4 * orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹) *
          p ^ (r - (3 ^ orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹) - 2 ^ orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹)).factorization p) * m <
          7 * circuitSumDW35 c)) ∧
    -- (4) 8-Witness Mandatory Brutal Double Falsification
    ((3 * 5 - 1 = 2 * 7 ∧ 3 * 7 - 1 = 4 * 5 ∧ 5 - 1 = 2 ^ 2 ∧ 7 + 1 = 2 ^ 3) ∧
      (3 ^ 10 * (58025 / 6487 : ℚ) + (3 ^ 10 - 2 ^ 10)) / 2 ^ (10 + 6) = 58025 / 6487 ∧
      (3 ^ 1 * (1 / 2097149 : ℚ) + (3 ^ 1 - 2 ^ 1)) / 2 ^ (1 + 20) = 1 / 2097149) := by
  have hm := universal_zero_census_exact_diophantine_and_mixed_two_three_smooth_valley_exclusion
  have hf := wave35_mandatory_double_falsification
  refine ⟨⟨hm.1, hm.2.2.1, hm.2.2.2.2⟩,
    fun {m} c {D} hDo h3nD hd5 => universal_zero_census_all_three_coprime_odd_D_bounded_drop_five_exclusion c hDo h3nD hd5,
    fun {m} c => ?_,
    ⟨hf.1, hf.2.2.2.2.2.2.1.1, hf.2.2.2.2.2.2.1.2.2.2.1⟩⟩
  have h3 := universal_zero_census_three_adic_proximity_and_general_odd_prime_lte_ultrametric_laws c
  exact ⟨fun r hr => ⟨(h3.1 r hr).1, (h3.1 r hr).2.1⟩,
    fun {p r} hp hp5 hr hall => ((h3.2.2.1 hp hp5).2 r hr hall).2.1,
    fun {p r} hp hp5 hr hall => ((h3.2.2.2 hp hp5).2 r hr hall).2.2.1⟩

end UniversalZeroCensusMixedSmoothDropFiveAndOddPrimeLTE
end
