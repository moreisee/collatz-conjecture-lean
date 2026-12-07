module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Factorization.PrimePow
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Phase 25 Pillar 2 Wave 28: 100% Zero-Census Pure `ℕ / ℤ / ℚ` Algebraic Number Theory — Universal Odd-Prime LTE, `m`-Circuit Double-Divisibility Sandwich, `p`-Adic Persistence & Ultrametric Dropdown, Coupled `3`-Adic / `p`-Adic Rigidity, Mod-`8/16/32` Valley-Carry Automaton, Syracuse-to-`m`-Circuit Collapse, & ALL-`m` Zero-Census Excess Bound `∑ d_j ≥ 8`

ZERO `ℝ`, ZERO `Real.log`, ZERO odd-integer census, ZERO Baker, ZERO PNT, ZERO sieve!
Every theorem in this module is proved in pure `ℕ / ℤ / ℚ` algebraic number theory and
paired with mandatory brutal double falsification against both integral `3x - 1` cycles
(`{5, 7}` and `{17..91}`), six explicit `> 1` `ℤ_{(2)}` rational `m`-circuits covering
EVERY `B ∈ {2, 3, 4, 5, 6, 7}`, and sharp single-step `p = 13, 19` coupled `3`-adic
counterexamples.

## Headline Public Theorems
1. **`universal_odd_prime_lte_mersenne_gcd_and_order_criterion`**:
   - Universal Odd-Prime Lifting-The-Exponent (LTE) for ALL odd primes `p ≥ 3`, ALL `a ≥ 2`
     with `p ∣ a - 1`, and ALL `n ≥ 1`:
     `(a ^ n - 1).factorization p = (a - 1).factorization p + n.factorization p`.
   - Exact `2 ^ d - 1` `p`-adic valuation formula for ALL odd primes `p ≥ 3` and ALL `d ≥ 1`
     via `e = orderOf (2 : ZMod p)`, plus exact non-Wieferich prime-power order lifting
     `p ^ r ∣ (2 ^ d - 1) ↔ e * p ^ (r - 1) ∣ d`.
   - Exact Mersenne GCD identity `Nat.gcd (2 ^ a - 1) (2 ^ b - 1) = 2 ^ (Nat.gcd a b) - 1`,
     exact odd-modulus order criterion `M ∣ (2 ^ d - 1) ↔ orderOf (2 : ZMod M) ∣ d`, and
     quadratic reciprocity even-order theorem `(p % 8 = 3 ∨ p % 8 = 5) → 2 ∣ orderOf (2 : ZMod p)`.
2. **`universal_mcircuit_double_divisibility_sandwich_and_exact_three_adic_min`**:
   - Generalizes Steiner's `2 ^ d - 1 = q · (2 ^ S - 3 ^ K)` to ALL `m ≥ 1`:
     `G ∣ (2 ^ g_d - 1) ∧ (2 ^ g_d - 1) ∣ ((2 ^ S - 3 ^ K) * G)` where `G = gcd_j q_j`
     and `g_d = gcd_k d_k`.
   - Exact `3`-adic minimum valuation identity `G.factorization 3 = (2 ^ g_d - 1).factorization 3`
     and universal all-`r` equivalence `(∀ j, 3 ^ r ∣ x_j + 1) ↔ (∀ j, 2 * 3 ^ (r - 1) ∣ d_j)`!
   - Exact coprime-`D` `p`-adic equality `G.factorization p = (2 ^ g_d - 1).factorization p`
     and full-Mersenne equality `Coprime (2 ^ g_d - 1) D → G = 2 ^ g_d - 1`.
3. **`universal_all_prime_padic_persistence_ultrametric_dropdown_and_coupled_three_adic_rigidity`**:
   - Single-step `M`-persistence & non-persistence (`[KX2B]`) and global `p^r`-divisibility
     order law (`p = 5 ⇒ 4 ∣ d_j`, `p = 7 ⇒ 3 ∣ d_j`, `p = 11 ⇒ 10 ∣ d_j`, `p = 13 ⇒ 12 ∣ d_j`).
   - Exact `p`-adic Ultrametric Dropdown Law (`∀ p ≥ 5` prime): whenever
     `v_p(x_j + 1) ≠ v_p(x_{j+1} + 1)`, `min(v_p(x_j + 1), v_p(x_{j+1} + 1)) = v_p(2^{d_j} - 1)`,
     with non-Wieferich lifting `e * p ^ (min - 1) ∣ d_j`.
   - Sharp single-step AND unconditional global Coupled `3`-Adic / `p`-Adic Valley Rigidity
     (`[LA2A]`): for EVERY prime `p ≥ 5` with `2 ∣ ord_p(2)` (incl. ALL `p ≡ 3, 5 (mod 8)`),
     single-step `p ∣ gcd(q_j, q_{j'})` forces `2 ∣ d_j ∧ 3 ∣ q_{j'}` and
     `min (a_j + v_3(q_j)) (1 + v_3(ord_p(2))) ≤ v_3(q_{j'})`, while global `∀ j, p ∣ q_j`
     unconditionally forces `∀ j, 3 ^ (1 + v_3(ord_p(2))) ∣ (x_j + 1)` (`9` for `p = 13`,
     `27` for `p = 19`!).
4. **`universal_mod8_16_32_valley_carry_automaton_and_constant_drop_laws`**:
   - Complete mod-`4 / 8 / 16 / 32` valley-carry automaton (`[KZ2B]` + `[LA2A]`), exact
     `d_j ≥ 4 ↔ (q_j % 16, a_j % 4) ∈ {(1, 0), (3, 3), (9, 2), (11, 1)}` (`4/32` pairs,
     `100%` disjoint from `3x - 1`), and global constant-drop laws for `d_j ≡ 1, 2, 3`.
5. **`universal_syracuse_cycle_to_mcircuit_collapse`**:
   - Exact collapse of ANY nontrivial `3x + 1` Syracuse cycle (`∀ K ≥ 1`) into an `m`-circuit
     preserving `∑ a_j = K`, `∑ d_j = ∑ (v_i - 1) = S - K`, and valley membership.
6. **`universal_zero_census_all_m_excess_ge_eight_syracuse_two_circuit_eleven_and_one_circuit_thirty_one`**:
   - Zero-census, zero-Baker **ALL-`m` (`∀ m ≥ 1`) excess lower bound `8 ≤ ∑ d_j`**,
     **ALL-Syracuse-cycle `8 ≤ ∑ (v_i - 1)`**, constant-drop minimum lengths (`d_j = 1 ⇒ m ≥ 8`,
     `d_j = 2 ⇒ m ≥ 4`, `d_j = 3 ⇒ m ≥ 3`), **`2`-circuit `11 ≤ d_0 + d_1`**, and
     **`1`-circuit `31 ≤ d_0`** + non-square / non-even-prime-power rigidity!
7. **`wave28_mandatory_double_falsification`** & **`phase25_pillar2_wave28_zero_census_padic_lte_sandwich_carry_and_excess_master`**.
-/

@[expose] public section

namespace UniversalZeroCensusPAdicLTEDoubleDivisibilitySandwichCarryAutomatonAndExcess

-- ============================================================================
-- §0. Core Data Structures & Arithmetic Helpers (Pure ℕ / ℤ / ℚ)
-- ============================================================================

/-- Nontrivial `3x + 1` `m`-circuit (`m ≥ 1`, ALL `K ≥ 1`, ZERO census!). -/
structure MCircuitW28 (m : ℕ) where
  hm : 1 ≤ m
  a : Fin m → ℕ
  d : Fin m → ℕ
  x : Fin m → ℕ
  ha_pos : ∀ j : Fin m, 1 ≤ a j
  hd_pos : ∀ j : Fin m, 1 ≤ d j
  hx_ge3 : ∀ j : Fin m, 3 ≤ x j
  hx_odd : ∀ j : Fin m, x j % 2 = 1
  hx_dvd : ∀ j : Fin m, 2 ^ (a j) ∣ (x j + 1)
  hx_quot_odd : ∀ j : Fin m, ((x j + 1) / 2 ^ (a j)) % 2 = 1
  hstep : ∀ j : Fin m,
    x ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ * 2 ^ (a j + d j) =
      3 ^ (a j) * x j + (3 ^ (a j) - 2 ^ (a j))

/-- Nontrivial `3x + 1` Syracuse cycle of odd length `K ≥ 1`. -/
structure SyracuseCycleW28 (K : ℕ) where
  hK : 1 ≤ K
  x : Fin K → ℕ
  v : Fin K → ℕ
  hx_ge3 : ∀ i : Fin K, 3 ≤ x i
  hx_odd : ∀ i : Fin K, x i % 2 = 1
  hv_pos : ∀ i : Fin K, 1 ≤ v i
  hstep : ∀ i : Fin K,
    x ⟨(i.1 + 1) % K, Nat.mod_lt _ (by omega)⟩ * 2 ^ (v i) = 3 * x i + 1

/-- Positive `ℤ_{(2)}` rational `m`-circuit (`w_j > 0`, odd numerator & odd denominator). -/
structure Z2RationalMCircuitW28 (m : ℕ) where
  hm : 1 ≤ m
  a : Fin m → ℕ
  d : Fin m → ℕ
  w : Fin m → ℚ
  ha_pos : ∀ j : Fin m, 1 ≤ a j
  hd_pos : ∀ j : Fin m, 1 ≤ d j
  hw_pos : ∀ j : Fin m, 0 < w j
  hw_num_odd : ∀ j : Fin m, (w j).num % 2 = 1
  hw_den_odd : ∀ j : Fin m, (w j).den % 2 = 1
  hstep : ∀ j : Fin m,
    w ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ * (2 : ℚ) ^ (a j + d j) =
      (3 : ℚ) ^ (a j) * w j + ((3 : ℚ) ^ (a j) - (2 : ℚ) ^ (a j))

/-- Nontrivial `3x - 1` integral `m`-circuit (falsification witness). -/
structure NegMCircuitW28 (m : ℕ) where
  hm : 1 ≤ m
  a : Fin m → ℕ
  d : Fin m → ℕ
  x : Fin m → ℕ
  ha_pos : ∀ j : Fin m, 1 ≤ a j
  hd_pos : ∀ j : Fin m, 1 ≤ d j
  hx_ge3 : ∀ j : Fin m, 3 ≤ x j
  hx_odd : ∀ j : Fin m, x j % 2 = 1
  hx_dvd : ∀ j : Fin m, 2 ^ (a j) ∣ (x j - 1)
  hx_quot_odd : ∀ j : Fin m, ((x j - 1) / 2 ^ (a j)) % 2 = 1
  hstep : ∀ j : Fin m,
    x ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ * 2 ^ (a j + d j) + (3 ^ (a j) - 2 ^ (a j)) =
      3 ^ (a j) * x j

/-- Odd valley quotient `q_j = (x_j + 1) / 2^{a_j}`. -/
def valleyQuotW28 {m : ℕ} (c : MCircuitW28 m) (j : Fin m) : ℕ :=
  (c.x j + 1) / 2 ^ (c.a j)

/-- Total odd step count `K = ∑ a_j`. -/
def circuitSumAW28 {m : ℕ} (c : MCircuitW28 m) : ℕ := ∑ j : Fin m, c.a j

/-- Total excess drop count `B = ∑ d_j = S - K`. -/
def circuitSumDW28 {m : ℕ} (c : MCircuitW28 m) : ℕ := ∑ j : Fin m, c.d j

/-- Next index `(j + 1) % m` on `Fin m`. -/
def nextIdxW28 {m : ℕ} (hm : 1 ≤ m) (j : Fin m) : Fin m :=
  ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩

/-- Cyclic shift `j ↦ (j + r) % m`. -/
def shiftIdxW28 {m : ℕ} (hm : 1 ≤ m) (j : Fin m) (r : ℕ) : Fin m :=
  ⟨(j.1 + r) % m, Nat.mod_lt _ (by omega)⟩

/-- Telescoping `Q_j` numerator for `(a, d)` starting at valley `j`. -/
def circuitQW28 {m : ℕ} (hm : 1 ≤ m) (a d : Fin m → ℕ) (j : Fin m) : ℕ :=
  ∑ r ∈ Finset.range m,
    3 ^ (∑ t ∈ Finset.Ico (r + 1) m, a (shiftIdxW28 hm j t)) *
    2 ^ (∑ t ∈ Finset.range r, (a (shiftIdxW28 hm j (t + 1)) + d (shiftIdxW28 hm j t))) *
    (2 ^ (d (shiftIdxW28 hm j r)) - 1)

private lemma two_pow_lt_three_pow_w28 {k : ℕ} (hk : 1 ≤ k) : 2 ^ k < 3 ^ k :=
  Nat.pow_lt_pow_left (by decide) (by omega)

private lemma fac_prime_pow_self_w28 {p k : ℕ} (hp : p.Prime) :
    (p ^ k).factorization p = k := by
  rw [hp.factorization_pow, Finsupp.single_eq_same]

private lemma fac_prime_pow_ne_w28 {p q k : ℕ} (hp : p.Prime) (hne : p ≠ q) :
    (p ^ k).factorization q = 0 := by
  rw [hp.factorization_pow, Finsupp.single_eq_of_ne hne.symm]

private lemma prod_lt_prod_pos_nat_w28 {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {f g : ι → ℕ}
    (hf : ∀ i ∈ s, 0 < f i) (hfg : ∀ i ∈ s, f i < g i) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    by_cases ht : t.Nonempty
    · have hih := ih ht (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
      have hga : f a < g a := hfg a (Finset.mem_insert_self a t)
      have hft : 0 < ∏ i ∈ t, f i := Finset.prod_pos (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      exact Nat.mul_lt_mul_of_lt_of_lt hga hih
    · rw [Finset.not_nonempty_iff_eq_empty.mp ht, Finset.prod_empty, Finset.prod_empty, mul_one, mul_one]
      exact hfg a (Finset.mem_insert_self a t)

private lemma valley_eq_w28 {m : ℕ} (c : MCircuitW28 m) (j : Fin m) :
    c.x j + 1 = 2 ^ (c.a j) * valleyQuotW28 c j :=
  (Nat.mul_div_cancel' (c.hx_dvd j)).symm

private lemma valleyQuot_pos_w28 {m : ℕ} (c : MCircuitW28 m) (j : Fin m) :
    1 ≤ valleyQuotW28 c j := by
  have h := c.hx_quot_odd j
  dsimp only [valleyQuotW28]
  rcases Nat.eq_zero_or_pos ((c.x j + 1) / 2 ^ (c.a j)) with heq | hpos
  · rw [heq] at h; norm_num at h
  · exact hpos

private lemma valley_q_step_w28 {m : ℕ} (c : MCircuitW28 m) (j : Fin m) :
    valleyQuotW28 c j * 3 ^ (c.a j) - 1 =
      2 ^ (c.d j) * c.x (nextIdxW28 c.hm j) := by
  have hmul : c.x (nextIdxW28 c.hm j) * 2 ^ (c.a j + c.d j) =
      3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j)) := c.hstep j
  have hval := valley_eq_w28 c j
  have hle : 2 ^ (c.a j) ≤ 3 ^ (c.a j) := le_of_lt (two_pow_lt_three_pow_w28 (c.ha_pos j))
  have h2pos : 0 < 2 ^ (c.a j) := by positivity
  have hqpos : 1 ≤ valleyQuotW28 c j * 3 ^ (c.a j) := by
    have hq1 := valleyQuot_pos_w28 c j
    have h31 : 1 ≤ 3 ^ (c.a j) := Nat.one_le_pow _ _ (by decide)
    exact Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by omega))
  have hstep2 : 2 ^ (c.a j) * (2 ^ (c.d j) * c.x (nextIdxW28 c.hm j)) =
      2 ^ (c.a j) * (valleyQuotW28 c j * 3 ^ (c.a j) - 1) := by
    have hL : 2 ^ (c.a j) * (2 ^ (c.d j) * c.x (nextIdxW28 c.hm j)) =
        c.x (nextIdxW28 c.hm j) * 2 ^ (c.a j + c.d j) := by rw [pow_add]; ring
    rw [hL, hmul]
    have h1 : 3 ^ (c.a j) * (c.x j + 1) = 3 ^ (c.a j) * (2 ^ (c.a j) * valleyQuotW28 c j) :=
      congrArg (3 ^ (c.a j) * ·) hval
    have h2 : 2 ^ (c.a j) * (valleyQuotW28 c j * 3 ^ (c.a j) - 1) + 2 ^ (c.a j) =
        2 ^ (c.a j) * (valleyQuotW28 c j * 3 ^ (c.a j)) := by
      rw [Nat.mul_sub_left_distrib, mul_one, Nat.sub_add_cancel]
      exact Nat.le_mul_of_pos_right _ (by omega)
    have h3 : 3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j)) + 2 ^ (c.a j) =
        3 ^ (c.a j) * (c.x j + 1) := by rw [mul_add, mul_one]; omega
    have h4 : 3 ^ (c.a j) * (2 ^ (c.a j) * valleyQuotW28 c j) =
        2 ^ (c.a j) * (valleyQuotW28 c j * 3 ^ (c.a j)) := by ring
    omega
  exact (Nat.mul_left_cancel h2pos hstep2).symm

private lemma valley_q_plus_one_step_w28 {m : ℕ} (c : MCircuitW28 m) (j : Fin m) :
    valleyQuotW28 c (nextIdxW28 c.hm j) * 2 ^ (c.a (nextIdxW28 c.hm j) + c.d j) =
      valleyQuotW28 c j * 3 ^ (c.a j) + (2 ^ (c.d j) - 1) := by
  have h1 := valley_q_step_w28 c j
  have h2 := valley_eq_w28 c (nextIdxW28 c.hm j)
  have hq3 : 1 ≤ valleyQuotW28 c j * 3 ^ (c.a j) := by
    have hq1 := valleyQuot_pos_w28 c j
    have h31 : 1 ≤ 3 ^ (c.a j) := Nat.one_le_pow _ _ (by decide)
    exact Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by omega))
  have h2d : 1 ≤ 2 ^ (c.d j) := Nat.one_le_pow _ _ (by decide)
  have hL : valleyQuotW28 c (nextIdxW28 c.hm j) * 2 ^ (c.a (nextIdxW28 c.hm j) + c.d j) =
      2 ^ (c.d j) * (c.x (nextIdxW28 c.hm j) + 1) := by
    rw [h2, pow_add]; ring
  rw [hL, mul_add, mul_one]; omega

private lemma circuit_three_pow_lt_two_pow_w28 {m : ℕ} (c : MCircuitW28 m) :
    3 ^ (circuitSumAW28 c) < 2 ^ (circuitSumAW28 c + circuitSumDW28 c) := by
  have hstrict : ∀ j : Fin m,
      3 ^ (c.a j) * c.x j < c.x (nextIdxW28 c.hm j) * 2 ^ (c.a j + c.d j) := by
    intro j
    have hlt := two_pow_lt_three_pow_w28 (c.ha_pos j)
    have hs : c.x (nextIdxW28 c.hm j) * 2 ^ (c.a j + c.d j) =
        3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j)) := c.hstep j
    omega
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, by have := c.hm; omega⟩, Finset.mem_univ _⟩
  have hprod := prod_lt_prod_pos_nat_w28 hne
    (fun j _ => by have := c.hx_ge3 j; positivity)
    (fun j _ => hstrict j)
  simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum] at hprod
  have hrot : ∏ j : Fin m, c.x (nextIdxW28 c.hm j) = ∏ j : Fin m, c.x j := by
    have hbij : Function.Bijective (nextIdxW28 c.hm) := by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
      intro u v huv
      have hval : (u.1 + 1) % m = (v.1 + 1) % m := congrArg Fin.val huv
      have hu : (u.1 + 1) % m = if u.1 + 1 < m then u.1 + 1 else 0 := by
        split_ifs with h
        · exact Nat.mod_eq_of_lt h
        · have : u.1 + 1 = m := by have := u.2; omega
          rw [this, Nat.mod_self]
      have hv : (v.1 + 1) % m = if v.1 + 1 < m then v.1 + 1 else 0 := by
        split_ifs with h
        · exact Nat.mod_eq_of_lt h
        · have : v.1 + 1 = m := by have := v.2; omega
          rw [this, Nat.mod_self]
      apply Fin.ext
      rw [hu, hv] at hval
      split_ifs at hval <;> omega
    exact Fintype.prod_bijective _ hbij _ _ (fun _ => rfl)
  rw [hrot] at hprod
  have hxpos : 0 < ∏ j : Fin m, c.x j := Finset.prod_pos (fun j _ => by have := c.hx_ge3 j; omega)
  have hsum : ∑ j : Fin m, (c.a j + c.d j) = circuitSumAW28 c + circuitSumDW28 c := by
    dsimp only [circuitSumAW28, circuitSumDW28]; rw [Finset.sum_add_distrib]
  rw [hsum, mul_comm (∏ j : Fin m, c.x j)] at hprod
  exact Nat.lt_of_mul_lt_mul_right hprod

private lemma circuit_sumA_pos_w28 {m : ℕ} (c : MCircuitW28 m) : 1 ≤ circuitSumAW28 c := by
  have h0 : Fin m := ⟨0, by have := c.hm; omega⟩
  have hle : c.a h0 ≤ ∑ j : Fin m, c.a j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ h0)
  have := c.ha_pos h0
  dsimp only [circuitSumAW28]; omega

private lemma circuit_sumD_pos_w28 {m : ℕ} (c : MCircuitW28 m) : 1 ≤ circuitSumDW28 c := by
  have h0 : Fin m := ⟨0, by have := c.hm; omega⟩
  have hle : c.d h0 ≤ ∑ j : Fin m, c.d j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ h0)
  have := c.hd_pos h0
  dsimp only [circuitSumDW28]; omega

private lemma shiftIdx_succ_w28 {m : ℕ} (hm : 1 ≤ m) (j : Fin m) (r : ℕ) :
    nextIdxW28 hm (shiftIdxW28 hm j r) = shiftIdxW28 hm j (r + 1) := by
  apply Fin.ext
  dsimp only [nextIdxW28, shiftIdxW28]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]

private lemma shiftIdx_zero_w28 {m : ℕ} (hm : 1 ≤ m) (j : Fin m) :
    shiftIdxW28 hm j 0 = j := by
  apply Fin.ext
  dsimp only [shiftIdxW28]
  rw [add_zero, Nat.mod_eq_of_lt j.2]

private lemma shiftIdx_m_w28 {m : ℕ} (hm : 1 ≤ m) (j : Fin m) :
    shiftIdxW28 hm j m = j := by
  apply Fin.ext
  dsimp only [shiftIdxW28]
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt j.2]

private lemma sum_shiftIdx_w28 {m : ℕ} (hm : 1 ≤ m) (f : Fin m → ℕ) (j : Fin m) :
    ∑ r ∈ Finset.range m, f (shiftIdxW28 hm j r) = ∑ k : Fin m, f k := by
  have h1 : ∑ r ∈ Finset.range m, f (shiftIdxW28 hm j r) =
      ∑ r : Fin m, f (shiftIdxW28 hm j r.1) := (Fin.sum_univ_eq_sum_range (fun r => f (shiftIdxW28 hm j r)) m).symm
  rw [h1]
  have hbij : Function.Bijective (fun r : Fin m => shiftIdxW28 hm j r.1) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
    intro u v huv
    have hval : (j.1 + u.1) % m = (j.1 + v.1) % m := congrArg Fin.val huv
    have hu : (j.1 + u.1) % m = if j.1 + u.1 < m then j.1 + u.1 else j.1 + u.1 - m := by
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · have : j.1 + u.1 < 2 * m := by have := j.2; have := u.2; omega
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hv : (j.1 + v.1) % m = if j.1 + v.1 < m then j.1 + v.1 else j.1 + v.1 - m := by
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · have : j.1 + v.1 < 2 * m := by have := j.2; have := v.2; omega
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    apply Fin.ext
    rw [hu, hv] at hval
    split_ifs at hval <;> omega
  exact Fintype.sum_bijective _ hbij _ _ (fun _ => rfl)

private lemma circuit_Q_identity_w28 {m : ℕ} (c : MCircuitW28 m) (j : Fin m) :
    valleyQuotW28 c j * (2 ^ (circuitSumAW28 c + circuitSumDW28 c) - 3 ^ (circuitSumAW28 c)) =
      circuitQW28 c.hm c.a c.d j := by
  -- Forward telescoping induction on k = 0..m
  have htele : ∀ k ≤ m,
      valleyQuotW28 c (shiftIdxW28 c.hm j k) *
        2 ^ (∑ t ∈ Finset.range k, (c.a (shiftIdxW28 c.hm j (t + 1)) + c.d (shiftIdxW28 c.hm j t))) =
      3 ^ (∑ t ∈ Finset.range k, c.a (shiftIdxW28 c.hm j t)) * valleyQuotW28 c j +
      ∑ r ∈ Finset.range k,
        3 ^ (∑ t ∈ Finset.Ico (r + 1) k, c.a (shiftIdxW28 c.hm j t)) *
        2 ^ (∑ t ∈ Finset.range r, (c.a (shiftIdxW28 c.hm j (t + 1)) + c.d (shiftIdxW28 c.hm j t))) *
        (2 ^ (c.d (shiftIdxW28 c.hm j r)) - 1) := by
    intro k hk
    induction k with
    | zero =>
      simp [shiftIdx_zero_w28]
    | succ k ih =>
      have hk_le : k ≤ m := by omega
      have hih := ih hk_le
      have hstep := valley_q_plus_one_step_w28 c (shiftIdxW28 c.hm j k)
      rw [shiftIdx_succ_w28] at hstep
      set S_k := ∑ t ∈ Finset.range k, (c.a (shiftIdxW28 c.hm j (t + 1)) + c.d (shiftIdxW28 c.hm j t))
      set A_k := ∑ t ∈ Finset.range k, c.a (shiftIdxW28 c.hm j t)
      set a_k := c.a (shiftIdxW28 c.hm j k)
      set d_k := c.d (shiftIdxW28 c.hm j k)
      set a_k1 := c.a (shiftIdxW28 c.hm j (k + 1))
      have hS_succ : ∑ t ∈ Finset.range (k + 1),
          (c.a (shiftIdxW28 c.hm j (t + 1)) + c.d (shiftIdxW28 c.hm j t)) =
          S_k + (a_k1 + d_k) := Finset.sum_range_succ _ k
      have hA_succ : ∑ t ∈ Finset.range (k + 1), c.a (shiftIdxW28 c.hm j t) = A_k + a_k :=
        Finset.sum_range_succ _ k
      rw [hS_succ, hA_succ]
      have hLHS : valleyQuotW28 c (shiftIdxW28 c.hm j (k + 1)) * 2 ^ (S_k + (a_k1 + d_k)) =
          (valleyQuotW28 c (shiftIdxW28 c.hm j (k + 1)) * 2 ^ (a_k1 + d_k)) * 2 ^ S_k := by
        rw [pow_add]; ring
      rw [hLHS, hstep, add_mul]
      have hterm1 : valleyQuotW28 c (shiftIdxW28 c.hm j k) * 3 ^ a_k * 2 ^ S_k =
          3 ^ a_k * (valleyQuotW28 c (shiftIdxW28 c.hm j k) * 2 ^ S_k) := by ring
      rw [hterm1, hih, mul_add]
      have hterm1a : 3 ^ a_k * (3 ^ A_k * valleyQuotW28 c j) = 3 ^ (A_k + a_k) * valleyQuotW28 c j := by
        rw [pow_add]; ring
      rw [hterm1a, add_assoc]
      congr 1
      rw [Finset.sum_range_succ, Finset.mul_sum]
      have hlast : 3 ^ (∑ t ∈ Finset.Ico (k + 1) (k + 1), c.a (shiftIdxW28 c.hm j t)) *
          2 ^ S_k * (2 ^ d_k - 1) = (2 ^ d_k - 1) * 2 ^ S_k := by
        simp; ring
      rw [hlast]
      congr 1
      apply Finset.sum_congr rfl
      intro r hr
      have hr_lt : r < k := Finset.mem_range.mp hr
      have hIco : ∑ t ∈ Finset.Ico (r + 1) (k + 1), c.a (shiftIdxW28 c.hm j t) =
          (∑ t ∈ Finset.Ico (r + 1) k, c.a (shiftIdxW28 c.hm j t)) + a_k := by
        rw [← Finset.sum_Ico_consecutive (f := fun t => c.a (shiftIdxW28 c.hm j t))
          (by omega : r + 1 ≤ k) (by omega : k ≤ k + 1)]
        simp [a_k]
      rw [hIco, pow_add]; ring
  have hm_eq := htele m (le_refl m)
  rw [shiftIdx_m_w28] at hm_eq
  have hsumA : ∑ t ∈ Finset.range m, c.a (shiftIdxW28 c.hm j t) = circuitSumAW28 c :=
    sum_shiftIdx_w28 c.hm c.a j
  have hsumAD : ∑ t ∈ Finset.range m,
      (c.a (shiftIdxW28 c.hm j (t + 1)) + c.d (shiftIdxW28 c.hm j t)) =
      circuitSumAW28 c + circuitSumDW28 c := by
    rw [Finset.sum_add_distrib]
    have h1 : ∑ t ∈ Finset.range m, c.a (shiftIdxW28 c.hm j (t + 1)) = circuitSumAW28 c := by
      have : ∀ t, shiftIdxW28 c.hm j (t + 1) = shiftIdxW28 c.hm (nextIdxW28 c.hm j) t := by
        intro t; apply Fin.ext; dsimp only [shiftIdxW28, nextIdxW28]
        symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
      simp_rw [this]
      exact sum_shiftIdx_w28 c.hm c.a (nextIdxW28 c.hm j)
    have h2 : ∑ t ∈ Finset.range m, c.d (shiftIdxW28 c.hm j t) = circuitSumDW28 c :=
      sum_shiftIdx_w28 c.hm c.d j
    rw [h1, h2]
  rw [hsumA, hsumAD] at hm_eq
  have hlt := circuit_three_pow_lt_two_pow_w28 c
  dsimp only [circuitQW28]
  rw [Nat.mul_sub_left_distrib]
  have : 3 ^ circuitSumAW28 c * valleyQuotW28 c j = valleyQuotW28 c j * 3 ^ circuitSumAW28 c := mul_comm _ _
  omega

-- ============================================================================
-- §1. Universal Odd-Prime LTE (`∀ p ≥ 3`), Mersenne GCD, & Order Criterion
-- ============================================================================

private lemma geom_sum_mul_sub_one_w28 (a n : ℕ) (ha : 1 ≤ a) :
    (∑ i ∈ Finset.range n, a ^ i) * (a - 1) = a ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    have h1 : 1 ≤ a ^ n := Nat.one_le_pow _ _ ha
    have h2 : a ^ n * (a - 1) = a ^ (n + 1) - a ^ n := by
      rw [Nat.mul_sub_left_distrib, mul_one, pow_succ]
    rw [h2]
    have h3 : a ^ n ≤ a ^ (n + 1) := by
      rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
    omega

private lemma dvd_pow_sub_one_of_dvd_sub_one_w28 {d a n : ℕ} (ha : 1 ≤ a) (h : d ∣ a - 1) :
    d ∣ a ^ n - 1 := by
  rw [← geom_sum_mul_sub_one_w28 a n ha]
  exact dvd_mul_of_dvd_right h _

private lemma dvd_pow_sub_one_of_dvd_exp_w28 {a b : ℕ} (h : a ∣ b) :
    (2 ^ a - 1) ∣ (2 ^ b - 1) := by
  obtain ⟨k, rfl⟩ := h
  rw [pow_mul]
  exact dvd_pow_sub_one_of_dvd_sub_one_w28 (Nat.one_le_pow _ _ (by decide)) (dvd_refl _)

private lemma lte_coprime_w28 {p a n : ℕ} (_hp : p.Prime) (ha : 2 ≤ a) (hdvd : p ∣ a - 1)
    (hn : 1 ≤ n) (hnd : ¬(p ∣ n)) :
    (a ^ n - 1).factorization p = (a - 1).factorization p := by
  have hgeom := geom_sum_mul_sub_one_w28 a n (by omega)
  set G := ∑ i ∈ Finset.range n, a ^ i
  have hG_pos : G ≠ 0 := by
    have : 1 ≤ G := by
      have h0 : 0 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
      have := Finset.single_le_sum (f := fun i => a ^ i) (fun _ _ => Nat.zero_le _) h0
      simpa using this
    omega
  have ha1_ne : a - 1 ≠ 0 := by omega
  have hG_nd : ¬(p ∣ G) := by
    intro hG_d
    have hcast : (G : ZMod p) = (n : ZMod p) := by
      have ha_mod : (a : ZMod p) = 1 := by
        have hsub : ((a - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff (a - 1) p).mpr hdvd
        have h1 : (a : ZMod p) = ((a - 1 : ℕ) : ZMod p) + 1 := by
          have : a = (a - 1) + 1 := by omega
          conv_lhs => rw [this]
          push_cast; rfl
        rw [h1, hsub, zero_add]
      dsimp only [G]
      push_cast
      simp [ha_mod]
    have hG0 : (G : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff G p).mpr hG_d
    rw [hcast] at hG0
    exact hnd ((ZMod.natCast_eq_zero_iff n p).mp hG0)
  rw [← hgeom, Nat.factorization_mul hG_pos ha1_ne, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hG_nd, zero_add]

private lemma lte_pow_prime_w28 {p a : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (ha : 2 ≤ a)
    (hdvd : p ∣ a - 1) :
    (a ^ p - 1).factorization p = (a - 1).factorization p + 1 := by
  set r := (a - 1).factorization p
  have ha1_ne : a - 1 ≠ 0 := by omega
  have hr1 : 1 ≤ r := Nat.Prime.factorization_pos_of_dvd hp ha1_ne hdvd
  set k := (a - 1) / p ^ r
  have hpr_dvd : p ^ r ∣ a - 1 := Nat.ordProj_dvd (a - 1) p
  have ha1_eq : a - 1 = k * p ^ r := by
    have := Nat.mul_div_cancel' hpr_dvd
    dsimp only [k]; linarith
  have hk_nd : ¬(p ∣ k) := by
    intro hk_d
    obtain ⟨m, hm⟩ := hk_d
    have hpow : p ^ (r + 1) ∣ a - 1 := by
      refine ⟨m, ?_⟩
      rw [ha1_eq, hm, pow_succ]; ring
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization hp ha1_ne).mp hpow
    omega
  have ha_eq : a = k * p ^ r + 1 := by omega
  -- Expand (k * p^r + 1)^p via add_pow and peel i = 0, i = 1
  set M := ∑ j ∈ Finset.range (p - 1), (k * p ^ r) ^ (j + 2) * p.choose (j + 2)
  have hbin : a ^ p = ∑ i ∈ Finset.range (p + 1), (k * p ^ r) ^ i * p.choose i := by
    rw [ha_eq, add_pow]
    apply Finset.sum_congr rfl
    intro i _; simp
  have hpeel : a ^ p = 1 + p * (k * p ^ r) + M := by
    rw [hbin]
    rw [Finset.sum_range_succ']
    rw [show Finset.range p = Finset.range ((p - 1) + 1) by congr 1; omega]
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, pow_zero, one_mul, zero_add, pow_one, Nat.choose_one_right]
    have hsum_eq : ∑ x ∈ Finset.range (p - 1), (k * p ^ r) ^ (x + 1 + 1) * p.choose (x + 1 + 1) = M := rfl
    rw [hsum_eq]; ring
  have hM_dvd : p ^ (r + 2) ∣ M := by
    apply Finset.dvd_sum
    intro j hj
    have hj_lt : j < p - 1 := Finset.mem_range.mp hj
    rw [mul_pow, ← pow_mul]
    by_cases hj0 : j = 0
    · subst hj0
      have hp_ch : p ∣ p.choose 2 := hp.dvd_choose_self (by decide) (by omega)
      have hpow_le : r + 1 ≤ r * 2 := by omega
      have h1 : p ^ (r + 1) ∣ p ^ (r * 2) := Nat.pow_dvd_pow p hpow_le
      have h2 : p ^ (r + 1) * p ∣ p ^ (r * 2) * p.choose 2 := Nat.mul_dvd_mul h1 hp_ch
      have h3 : p ^ (r + 2) ∣ p ^ (r * 2) * p.choose 2 := by
        rw [show r + 2 = (r + 1) + 1 by omega, pow_succ]; exact h2
      have h4 : k ^ 2 * p ^ (r * 2) * p.choose 2 = k ^ 2 * (p ^ (r * 2) * p.choose 2) := by ring
      rw [h4]; exact dvd_mul_of_dvd_right h3 _
    · have hpow_le : r + 2 ≤ r * (j + 2) := by
        have : 3 ≤ j + 2 := by omega
        calc r + 2 ≤ r + 2 * r := by omega
          _ = r * 3 := by ring
          _ ≤ r * (j + 2) := Nat.mul_le_mul_left r this
      have h1 : p ^ (r + 2) ∣ p ^ (r * (j + 2)) := Nat.pow_dvd_pow p hpow_le
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h1 _) _
  obtain ⟨t, ht⟩ := hM_dvd
  have hsub : a ^ p - 1 = p ^ (r + 1) * (k + p * t) := by
    have hpeel' : a ^ p = 1 + p ^ (r + 1) * (k + p * t) := by
      rw [hpeel, ht, show r + 2 = (r + 1) + 1 by omega, pow_succ, pow_succ]; ring
    omega
  have hkt_nd : ¬(p ∣ k + p * t) := by
    intro hd
    have : p ∣ k := (Nat.dvd_add_left (dvd_mul_right p t)).mp hd
    exact hk_nd this
  have hkt_ne : k + p * t ≠ 0 := by
    intro h0; exact hkt_nd (by rw [h0]; exact dvd_zero p)
  rw [hsub, Nat.factorization_mul (by positivity) hkt_ne, Finsupp.add_apply,
    fac_prime_pow_self_w28 hp, Nat.factorization_eq_zero_of_not_dvd hkt_nd, add_zero]

/-- **UNIVERSAL ODD-PRIME LIFTING-THE-EXPONENT (LTE) THEOREM (`∀ p ≥ 3` prime!)**:
For EVERY odd prime `p ≥ 3`, EVERY `a ≥ 2` with `p ∣ a - 1`, and EVERY `n ≥ 1`:
`(a ^ n - 1).factorization p = (a - 1).factorization p + n.factorization p`. -/
theorem odd_prime_lte_w28 {p a n : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (ha : 2 ≤ a)
    (hdvd : p ∣ a - 1) (hn : 1 ≤ n) :
    (a ^ n - 1).factorization p = (a - 1).factorization p + n.factorization p := by
  induction n using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    by_cases hpn : p ∣ n
    · obtain ⟨m, rfl⟩ := hpn
      have hm1 : 1 ≤ m := by
        by_contra h0; have : m = 0 := by omega
        subst this; simp at hn
      have hm_lt : m < p * m := by
        calc m = 1 * m := (one_mul m).symm
          _ < p * m := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      have hap2 : 2 ≤ a ^ p := by
        calc 2 ≤ a := ha
          _ = a ^ 1 := (pow_one a).symm
          _ ≤ a ^ p := Nat.pow_le_pow_right (by omega) (by omega)
      have hap_dvd : p ∣ a ^ p - 1 := dvd_pow_sub_one_of_dvd_sub_one_w28 (by omega) hdvd
      rw [pow_mul, ih m hm_lt hap2 hap_dvd hm1, lte_pow_prime_w28 hp hp3 ha hdvd,
        Nat.factorization_mul hp.ne_zero (by omega), Finsupp.add_apply,
        hp.factorization_self]
      ring
    · rw [lte_coprime_w28 hp ha hdvd hn hpn, Nat.factorization_eq_zero_of_not_dvd hpn, add_zero]

private lemma odd_mod_dvd_two_pow_sub_one_iff_orderOf_w28 {M d : ℕ} (hM3 : 3 ≤ M)
    (_hModd : M % 2 = 1) :
    M ∣ (2 ^ d - 1) ↔ orderOf (2 : ZMod M) ∣ d := by
  have : NeZero M := ⟨by omega⟩
  have hcast : M ∣ (2 ^ d - 1) ↔ (2 : ZMod M) ^ d = 1 := by
    have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide)
    constructor
    · intro hd
      have hz : ((2 ^ d - 1 : ℕ) : ZMod M) = 0 := (ZMod.natCast_eq_zero_iff (2 ^ d - 1) M).mpr hd
      have hadd : ((2 ^ d : ℕ) : ZMod M) = ((2 ^ d - 1 : ℕ) : ZMod M) + 1 := by
        have h2e : 2 ^ d = (2 ^ d - 1) + 1 := by omega
        conv_lhs => rw [h2e]
        push_cast; rfl
      rw [hz, zero_add] at hadd
      simpa using hadd
    · intro hpow
      apply (ZMod.natCast_eq_zero_iff (2 ^ d - 1) M).mp
      have hadd : ((2 ^ d : ℕ) : ZMod M) = ((2 ^ d - 1 : ℕ) : ZMod M) + 1 := by
        have h2e : 2 ^ d = (2 ^ d - 1) + 1 := by omega
        conv_lhs => rw [h2e]
        push_cast; rfl
      have h2d : ((2 ^ d : ℕ) : ZMod M) = 1 := by simpa using hpow
      rw [h2d] at hadd
      have := congrArg (· - 1) hadd
      simpa using this.symm
  rw [hcast]
  exact orderOf_dvd_iff_pow_eq_one.symm

private lemma orderOf_two_pos_and_dvd_pred_w28 {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    1 ≤ orderOf (2 : ZMod p) ∧ orderOf (2 : ZMod p) ∣ (p - 1) ∧ ¬(p ∣ orderOf (2 : ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hd; omega
  have hflt : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
  have hdvd : orderOf (2 : ZMod p) ∣ (p - 1) := orderOf_dvd_of_pow_eq_one hflt
  have hpos : 1 ≤ orderOf (2 : ZMod p) := by
    have : orderOf (2 : ZMod p) ≠ 0 := by
      intro h0; rw [h0, zero_dvd_iff] at hdvd; omega
    omega
  have hle : orderOf (2 : ZMod p) ≤ p - 1 := Nat.le_of_dvd (by omega) hdvd
  have hnd : ¬(p ∣ orderOf (2 : ZMod p)) := by
    intro hd; have := Nat.le_of_dvd (by omega) hd; omega
  exact ⟨hpos, hdvd, hnd⟩

/-- **EXACT `2^d - 1` `p`-ADIC VALUATION FORMULA (`∀ p ≥ 3` odd prime, `∀ d ≥ 1`)**! -/
theorem mersenne_two_pow_sub_one_valuation_w28 {p d : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hd : 1 ≤ d) :
    (¬(orderOf (2 : ZMod p) ∣ d) → ¬(p ∣ 2 ^ d - 1) ∧ (2 ^ d - 1).factorization p = 0) ∧
    (orderOf (2 : ZMod p) ∣ d →
      p ∣ 2 ^ d - 1 ∧
      (2 ^ d - 1).factorization p =
        (2 ^ (orderOf (2 : ZMod p)) - 1).factorization p + d.factorization p) := by
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hiff := odd_mod_dvd_two_pow_sub_one_iff_orderOf_w28 hp3 hp_odd (d := d)
  obtain ⟨he_pos, _, he_nd⟩ := orderOf_two_pos_and_dvd_pred_w28 hp hp3
  set e := orderOf (2 : ZMod p)
  constructor
  · intro hnd
    have hpd : ¬(p ∣ 2 ^ d - 1) := fun h => hnd (hiff.mp h)
    exact ⟨hpd, Nat.factorization_eq_zero_of_not_dvd hpd⟩
  · intro hed
    have hpd : p ∣ 2 ^ d - 1 := hiff.mpr hed
    obtain ⟨m, rfl⟩ := hed
    have hm1 : 1 ≤ m := by
      by_contra h0; have : m = 0 := by omega
      subst this; simp at hd
    have h2e_ge2 : 2 ≤ 2 ^ e := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) he_pos
    have hpe_dvd : p ∣ 2 ^ e - 1 :=
      (odd_mod_dvd_two_pow_sub_one_iff_orderOf_w28 hp3 hp_odd).mpr (dvd_refl e)
    have hfac_em : (e * m).factorization p = m.factorization p := by
      rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd he_nd, zero_add]
    refine ⟨hpd, ?_⟩
    rw [pow_mul, odd_prime_lte_w28 hp hp3 h2e_ge2 hpe_dvd hm1, hfac_em]

/-- **EXACT MERSENNE GCD IDENTITY**: `Nat.gcd (2^a - 1) (2^b - 1) = 2^(Nat.gcd a b) - 1`! -/
theorem mersenne_gcd_w28 (a b : ℕ) :
    Nat.gcd (2 ^ a - 1) (2 ^ b - 1) = 2 ^ (Nat.gcd a b) - 1 := by
  induction a, b using Nat.gcd.induction with
  | H0 b => simp
  | H1 a b ha ih =>
    rw [Nat.gcd_rec a b]
    -- Show gcd(2^a - 1, 2^b - 1) = gcd(2^(b % a) - 1, 2^a - 1)
    have hrem : ∃ k, 2 ^ b - 1 = k * (2 ^ a - 1) + (2 ^ (b % a) - 1) := by
      have hdiv : b = a * (b / a) + b % a := (Nat.div_add_mod b a).symm
      have hdvd : (2 ^ a - 1) ∣ (2 ^ (a * (b / a)) - 1) :=
        dvd_pow_sub_one_of_dvd_exp_w28 (dvd_mul_right a (b / a))
      obtain ⟨q, hq⟩ := hdvd
      refine ⟨2 ^ (b % a) * q, ?_⟩
      have h1 : 1 ≤ 2 ^ (a * (b / a)) := Nat.one_le_pow _ _ (by decide)
      have h2 : 1 ≤ 2 ^ (b % a) := Nat.one_le_pow _ _ (by decide)
      have h3 : 2 ^ b = 2 ^ (b % a) * 2 ^ (a * (b / a)) := by
        conv_lhs => rw [hdiv, pow_add, mul_comm]
      have h4 : 2 ^ (a * (b / a)) = (2 ^ a - 1) * q + 1 := by omega
      rw [h3, h4, mul_add, mul_one]
      have h5 : 2 ^ (b % a) * ((2 ^ a - 1) * q) = 2 ^ (b % a) * q * (2 ^ a - 1) := by ring
      omega
    obtain ⟨k, hk⟩ := hrem
    rw [← ih, hk]
    apply Nat.dvd_antisymm
    · apply Nat.dvd_gcd
      · have h1 := Nat.gcd_dvd_left (2 ^ a - 1) (k * (2 ^ a - 1) + (2 ^ (b % a) - 1))
        have h2 := Nat.gcd_dvd_right (2 ^ a - 1) (k * (2 ^ a - 1) + (2 ^ (b % a) - 1))
        exact (Nat.dvd_add_right (dvd_mul_of_dvd_right h1 k)).mp h2
      · exact Nat.gcd_dvd_left _ _
    · apply Nat.dvd_gcd
      · exact Nat.gcd_dvd_right _ _
      · exact dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) k) (Nat.gcd_dvd_left _ _)

/-- **QUADRATIC RECIPROCITY EVEN-ORDER THEOREM (`p ≡ 3, 5 mod 8 ⇒ 2 ∣ ord_p(2)`)**! -/
theorem prime_three_five_mod8_even_orderOf_two_w28 {p : ℕ} (hp : p.Prime)
    (hmod : p % 8 = 3 ∨ p % 8 = 5) :
    2 ∣ orderOf (2 : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_ne2 : p ≠ 2 := by omega
  have hnsq : ¬IsSquare (2 : ZMod p) := by
    rw [ZMod.exists_sq_eq_two_iff hp_ne2]
    omega
  by_contra hodd
  have he_odd : orderOf (2 : ZMod p) % 2 = 1 := by omega
  set k := orderOf (2 : ZMod p) / 2
  have he_eq : orderOf (2 : ZMod p) = 2 * k + 1 := by omega
  have hpow1 : (2 : ZMod p) ^ (2 * k + 1) = 1 := by
    rw [← he_eq]; exact pow_orderOf_eq_one _
  apply hnsq
  refine ⟨(2 : ZMod p) ^ (k + 1), ?_⟩
  have hsq : (2 : ZMod p) ^ (k + 1) * (2 : ZMod p) ^ (k + 1) = (2 : ZMod p) ^ (2 * k + 1) * 2 := by
    rw [← pow_add, show k + 1 + (k + 1) = (2 * k + 1) + 1 by omega, pow_succ]
  rw [hsq, hpow1, one_mul]

/-- **HEADLINE THEOREM 1 — UNIVERSAL ODD-PRIME LTE, MERSENNE GCD, NON-WIEFERICH ORDER LIFTING,
AND QUADRATIC RECIPROCITY EVEN-ORDER THEOREM (ZERO CENSUS, PURE `ℕ / ZMod`)**! -/
theorem universal_odd_prime_lte_mersenne_gcd_and_order_criterion :
    (∀ p a n : ℕ, p.Prime → 3 ≤ p → 2 ≤ a → p ∣ a - 1 → 1 ≤ n →
      (a ^ n - 1).factorization p = (a - 1).factorization p + n.factorization p) ∧
    (∀ p d : ℕ, p.Prime → 3 ≤ p → 1 ≤ d →
      (¬(orderOf (2 : ZMod p) ∣ d) → ¬(p ∣ 2 ^ d - 1) ∧ (2 ^ d - 1).factorization p = 0) ∧
      (orderOf (2 : ZMod p) ∣ d →
        p ∣ 2 ^ d - 1 ∧
        (2 ^ d - 1).factorization p =
          (2 ^ (orderOf (2 : ZMod p)) - 1).factorization p + d.factorization p)) ∧
    (∀ p r d : ℕ, p.Prime → 3 ≤ p → 1 ≤ r → 1 ≤ d →
      (2 ^ (orderOf (2 : ZMod p)) - 1).factorization p = 1 →
      (p ^ r ∣ 2 ^ d - 1 ↔ orderOf (2 : ZMod p) * p ^ (r - 1) ∣ d)) ∧
    (∀ a b : ℕ, Nat.gcd (2 ^ a - 1) (2 ^ b - 1) = 2 ^ (Nat.gcd a b) - 1) ∧
    (∀ M d : ℕ, 3 ≤ M → M % 2 = 1 → (M ∣ 2 ^ d - 1 ↔ orderOf (2 : ZMod M) ∣ d)) ∧
    (∀ p : ℕ, p.Prime → (p % 8 = 3 ∨ p % 8 = 5) → 2 ∣ orderOf (2 : ZMod p)) := by
  refine ⟨fun p a n hp hp3 ha hd hn => odd_prime_lte_w28 hp hp3 ha hd hn,
    fun p d hp hp3 hd => mersenne_two_pow_sub_one_valuation_w28 hp hp3 hd,
    ?_, mersenne_gcd_w28,
    fun M d hM3 hModd => odd_mod_dvd_two_pow_sub_one_iff_orderOf_w28 hM3 hModd,
    fun p hp hmod => prime_three_five_mod8_even_orderOf_two_w28 hp hmod⟩
  intro p r d hp hp3 hr1 hd1 hnw
  set e := orderOf (2 : ZMod p)
  obtain ⟨he_pos, _, he_nd⟩ := orderOf_two_pos_and_dvd_pred_w28 hp hp3
  have h2d_ne : 2 ^ d - 1 ≠ 0 := by
    have : 2 ≤ 2 ^ d := calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd1
    omega
  have hval := mersenne_two_pow_sub_one_valuation_w28 hp hp3 hd1
  constructor
  · intro hpr
    have hpd : p ∣ 2 ^ d - 1 := dvd_trans (dvd_pow_self p (by omega)) hpr
    have hed : e ∣ d := by
      by_contra hne; exact (hval.1 hne).1 hpd
    have hfac_ge : r ≤ (2 ^ d - 1).factorization p :=
      (Nat.Prime.pow_dvd_iff_le_factorization hp h2d_ne).mp hpr
    have hfac_eq := (hval.2 hed).2
    rw [hnw] at hfac_eq
    have hdfac : r - 1 ≤ d.factorization p := by omega
    have hpr1_dvd : p ^ (r - 1) ∣ d :=
      (Nat.Prime.pow_dvd_iff_le_factorization hp (by omega)).mpr hdfac
    have hcop : Nat.Coprime e (p ^ (r - 1)) :=
      ((hp.coprime_iff_not_dvd.mpr he_nd).symm).pow_right (r - 1)
    exact hcop.mul_dvd_of_dvd_of_dvd hed hpr1_dvd
  · intro hmul
    have hed : e ∣ d := dvd_trans (dvd_mul_right e _) hmul
    have hpr1_dvd : p ^ (r - 1) ∣ d := dvd_trans (dvd_mul_left _ e) hmul
    have hdfac : r - 1 ≤ d.factorization p :=
      (Nat.Prime.pow_dvd_iff_le_factorization hp (by omega)).mp hpr1_dvd
    have hfac_eq := (hval.2 hed).2
    rw [hnw] at hfac_eq
    exact (Nat.Prime.pow_dvd_iff_le_factorization hp h2d_ne).mpr (by omega)

-- ============================================================================
-- §2. Universal `m`-Circuit Double-Divisibility Sandwich, `p`-Adic Persistence,
--     Ultrametric Dropdown, & Coupled `3`-Adic / `p`-Adic Valley Rigidity
-- ============================================================================

private lemma odd_common_divisor_step_w28 {m : ℕ} (c : MCircuitW28 m) (j : Fin m)
    {M : ℕ} (_hM_odd : M % 2 = 1) (h1 : M ∣ valleyQuotW28 c j)
    (h2 : M ∣ valleyQuotW28 c (nextIdxW28 c.hm j)) :
    M ∣ (2 ^ (c.d j) - 1) := by
  have hstep := valley_q_plus_one_step_w28 c j
  have hL : M ∣ valleyQuotW28 c (nextIdxW28 c.hm j) * 2 ^ (c.a (nextIdxW28 c.hm j) + c.d j) :=
    dvd_mul_of_dvd_left h2 _
  have hR1 : M ∣ valleyQuotW28 c j * 3 ^ (c.a j) := dvd_mul_of_dvd_left h1 _
  rw [hstep] at hL
  exact (Nat.dvd_add_right hR1).mp hL

private lemma odd_dvd_x_add_one_iff_valleyQuot_w28 {m : ℕ} (c : MCircuitW28 m) (j : Fin m)
    {M : ℕ} (hM_odd : M % 2 = 1) :
    M ∣ (c.x j + 1) ↔ M ∣ valleyQuotW28 c j := by
  rw [valley_eq_w28 c j]
  have h2nd : ¬(2 ∣ M) := by omega
  have hcop2 : Nat.Coprime M 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr h2nd).symm
  have hcop : Nat.Coprime M (2 ^ (c.a j)) := hcop2.pow_right (c.a j)
  constructor
  · exact hcop.dvd_of_dvd_mul_left
  · intro h; exact dvd_mul_of_dvd_right h _

private lemma orderOf_two_zmod3_w28 : orderOf (2 : ZMod 3) = 2 := by
  have h1 : (2 : ZMod 3) ^ 2 = 1 := by decide
  have hd : orderOf (2 : ZMod 3) ∣ 2 := orderOf_dvd_of_pow_eq_one h1
  have hle := Nat.le_of_dvd (by decide) hd
  have hne0 : orderOf (2 : ZMod 3) ≠ 0 := fun h => by rw [h, zero_dvd_iff] at hd; omega
  have hne1 : orderOf (2 : ZMod 3) ≠ 1 := fun h => by
    have := pow_orderOf_eq_one (2 : ZMod 3); rw [h] at this; revert this; decide
  omega

private lemma orderOf_two_zmod5_w28 : orderOf (2 : ZMod 5) = 4 := by
  have h1 : (2 : ZMod 5) ^ 4 = 1 := by decide
  have hd : orderOf (2 : ZMod 5) ∣ 4 := orderOf_dvd_of_pow_eq_one h1
  have hle := Nat.le_of_dvd (by decide) hd
  have hne0 : orderOf (2 : ZMod 5) ≠ 0 := fun h => by rw [h, zero_dvd_iff] at hd; omega
  have hne1 : orderOf (2 : ZMod 5) ≠ 1 := fun h => by
    have := pow_orderOf_eq_one (2 : ZMod 5); rw [h] at this; revert this; decide
  have hne2 : orderOf (2 : ZMod 5) ≠ 2 := fun h => by
    have := pow_orderOf_eq_one (2 : ZMod 5); rw [h] at this; revert this; decide
  have hne3 : orderOf (2 : ZMod 5) ≠ 3 := fun h => by
    have := pow_orderOf_eq_one (2 : ZMod 5); rw [h] at this; revert this; decide
  omega

private lemma orderOf_two_zmod7_w28 : orderOf (2 : ZMod 7) = 3 := by
  have h1 : (2 : ZMod 7) ^ 3 = 1 := by decide
  have hd : orderOf (2 : ZMod 7) ∣ 3 := orderOf_dvd_of_pow_eq_one h1
  have hle := Nat.le_of_dvd (by decide) hd
  have hne0 : orderOf (2 : ZMod 7) ≠ 0 := fun h => by rw [h, zero_dvd_iff] at hd; omega
  have hne1 : orderOf (2 : ZMod 7) ≠ 1 := fun h => by
    have := pow_orderOf_eq_one (2 : ZMod 7); rw [h] at this; revert this; decide
  have hne2 : orderOf (2 : ZMod 7) ≠ 2 := fun h => by
    have := pow_orderOf_eq_one (2 : ZMod 7); rw [h] at this; revert this; decide
  omega

private lemma orderOf_two_zmod11_w28 : orderOf (2 : ZMod 11) = 10 := by
  have h1 : (2 : ZMod 11) ^ 10 = 1 := by decide
  have hd : orderOf (2 : ZMod 11) ∣ 10 := orderOf_dvd_of_pow_eq_one h1
  have hne0 : orderOf (2 : ZMod 11) ≠ 0 := fun h => by rw [h, zero_dvd_iff] at hd; omega
  have hpos : 1 ≤ orderOf (2 : ZMod 11) := Nat.pos_of_ne_zero hne0
  have hdiv : orderOf (2 : ZMod 11) = 1 ∨ orderOf (2 : ZMod 11) = 2 ∨
      orderOf (2 : ZMod 11) = 5 ∨ orderOf (2 : ZMod 11) = 10 := by
    obtain ⟨k, hk⟩ := hd
    have hk_le : k ≤ 10 := by nlinarith
    interval_cases k <;> omega
  rcases hdiv with h | h | h | h
  · exfalso; have := pow_orderOf_eq_one (2 : ZMod 11); rw [h] at this; revert this; decide
  · exfalso; have := pow_orderOf_eq_one (2 : ZMod 11); rw [h] at this; revert this; decide
  · exfalso; have := pow_orderOf_eq_one (2 : ZMod 11); rw [h] at this; revert this; decide
  · exact h

private lemma orderOf_two_zmod13_w28 : orderOf (2 : ZMod 13) = 12 := by
  have h1 : (2 : ZMod 13) ^ 12 = 1 := by decide
  have hd : orderOf (2 : ZMod 13) ∣ 12 := orderOf_dvd_of_pow_eq_one h1
  have hne0 : orderOf (2 : ZMod 13) ≠ 0 := fun h => by rw [h, zero_dvd_iff] at hd; omega
  have hpos : 1 ≤ orderOf (2 : ZMod 13) := Nat.pos_of_ne_zero hne0
  have hdiv : orderOf (2 : ZMod 13) = 1 ∨ orderOf (2 : ZMod 13) = 2 ∨
      orderOf (2 : ZMod 13) = 3 ∨ orderOf (2 : ZMod 13) = 4 ∨
      orderOf (2 : ZMod 13) = 6 ∨ orderOf (2 : ZMod 13) = 12 := by
    obtain ⟨k, hk⟩ := hd
    have hk_le : k ≤ 12 := by nlinarith
    interval_cases k <;> omega
  rcases hdiv with h | h | h | h | h | h
  · exfalso; have := pow_orderOf_eq_one (2 : ZMod 13); rw [h] at this; revert this; decide
  · exfalso; have := pow_orderOf_eq_one (2 : ZMod 13); rw [h] at this; revert this; decide
  · exfalso; have := pow_orderOf_eq_one (2 : ZMod 13); rw [h] at this; revert this; decide
  · exfalso; have := pow_orderOf_eq_one (2 : ZMod 13); rw [h] at this; revert this; decide
  · exfalso; have := pow_orderOf_eq_one (2 : ZMod 13); rw [h] at this; revert this; decide
  · exact h

private lemma orderOf_two_zmod19_w28 : orderOf (2 : ZMod 19) = 18 := by
  have h1 : (2 : ZMod 19) ^ 18 = 1 := by decide
  have hd : orderOf (2 : ZMod 19) ∣ 18 := orderOf_dvd_of_pow_eq_one h1
  have hne0 : orderOf (2 : ZMod 19) ≠ 0 := fun h => by rw [h, zero_dvd_iff] at hd; omega
  have hpos : 1 ≤ orderOf (2 : ZMod 19) := Nat.pos_of_ne_zero hne0
  have hdiv : orderOf (2 : ZMod 19) = 1 ∨ orderOf (2 : ZMod 19) = 2 ∨
      orderOf (2 : ZMod 19) = 3 ∨ orderOf (2 : ZMod 19) = 6 ∨
      orderOf (2 : ZMod 19) = 9 ∨ orderOf (2 : ZMod 19) = 18 := by
    obtain ⟨k, hk⟩ := hd
    have hk_le : k ≤ 18 := by nlinarith
    interval_cases k <;> omega
  rcases hdiv with h | h | h | h | h | h
  · exfalso; have := pow_orderOf_eq_one (2 : ZMod 19); rw [h] at this; revert this; decide
  · exfalso; have := pow_orderOf_eq_one (2 : ZMod 19); rw [h] at this; revert this; decide
  · exfalso; have := pow_orderOf_eq_one (2 : ZMod 19); rw [h] at this; revert this; decide
  · exfalso; have := pow_orderOf_eq_one (2 : ZMod 19); rw [h] at this; revert this; decide
  · exfalso; have := pow_orderOf_eq_one (2 : ZMod 19); rw [h] at this; revert this; decide
  · exact h

private lemma mersenne_finset_gcd_dvd_w28 {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∀ D : ℕ, (∀ i ∈ s, D ∣ (2 ^ (f i) - 1)) → D ∣ (2 ^ (s.gcd f) - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro D _; simp
  | @insert a t hat ih =>
    intro D hall
    rw [Finset.gcd_insert]
    have ha : D ∣ (2 ^ (f a) - 1) := hall a (Finset.mem_insert_self a t)
    have ht : D ∣ (2 ^ (t.gcd f) - 1) :=
      ih D (fun i hi => hall i (Finset.mem_insert_of_mem hi))
    have hgcd : D ∣ Nat.gcd (2 ^ (f a) - 1) (2 ^ (t.gcd f) - 1) := Nat.dvd_gcd ha ht
    rwa [mersenne_gcd_w28] at hgcd

private lemma finset_gcd_odd_w28 {m : ℕ} (c : MCircuitW28 m) :
    (Finset.univ.gcd (fun j : Fin m => valleyQuotW28 c j)) % 2 = 1 := by
  have h0 : Fin m := ⟨0, by have := c.hm; omega⟩
  have hdvd : Finset.univ.gcd (fun j : Fin m => valleyQuotW28 c j) ∣ valleyQuotW28 c h0 :=
    Finset.gcd_dvd (Finset.mem_univ h0)
  have hodd : valleyQuotW28 c h0 % 2 = 1 := c.hx_quot_odd h0
  obtain ⟨k, hk⟩ := hdvd
  by_contra hne
  have hev : (Finset.univ.gcd (fun j : Fin m => valleyQuotW28 c j)) % 2 = 0 := by omega
  rw [hk, Nat.mul_mod, hev] at hodd; omega

private lemma circuit_denom_not_dvd_three_w28 {m : ℕ} (c : MCircuitW28 m) :
    ¬(3 ∣ (2 ^ (circuitSumAW28 c + circuitSumDW28 c) - 3 ^ (circuitSumAW28 c))) := by
  intro h3
  have hK : 1 ≤ circuitSumAW28 c := circuit_sumA_pos_w28 c
  have hlt := circuit_three_pow_lt_two_pow_w28 c
  have h3K : 3 ∣ 3 ^ (circuitSumAW28 c) := dvd_pow_self 3 (by omega)
  have h2S : 3 ∣ 2 ^ (circuitSumAW28 c + circuitSumDW28 c) := by
    have : 2 ^ (circuitSumAW28 c + circuitSumDW28 c) =
        (2 ^ (circuitSumAW28 c + circuitSumDW28 c) - 3 ^ (circuitSumAW28 c)) +
        3 ^ (circuitSumAW28 c) := by omega
    rw [this]; exact dvd_add h3 h3K
  have h2 : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow h2S
  omega

/-- **HEADLINE THEOREM 2 — UNIVERSAL `m`-CIRCUIT DOUBLE-DIVISIBILITY SANDWICH & EXACT `3`-ADIC
MINIMUM-VALUATION IDENTITY (GENERALIZING STEINER `2^d - 1 = q · (2^S - 3^K)` TO ALL `m ≥ 1`!)**:
For EVERY `m ≥ 1` and EVERY nontrivial `3x + 1` `m`-circuit `c`, letting
`G = gcd_j q_j` and `g_d = gcd_k d_k` and `D = 2^S - 3^K`:
1. **`G ∣ (2^{g_d} - 1)` AND `(2^{g_d} - 1) ∣ D * G`** (hence `∃ R, R ∣ D ∧ 2^{g_d} - 1 = G * R`).
2. **Exact `3`-Adic Minimum-Valuation Law**: `G.factorization 3 = (2^{g_d} - 1).factorization 3`,
   `(∀ j, 3 ∣ x_j + 1) ↔ (∀ j, 2 ∣ d_j)`, AND
   `∀ r ≥ 1, (∀ j, 3^r ∣ x_j + 1) ↔ (∀ j, 2 * 3^(r - 1) ∣ d_j)`!
3. **Exact Coprime-`D` `p`-Adic Law (`∀ p ≥ 5` prime)**:
   `¬(p ∣ D) → G.factorization p = (2^{g_d} - 1).factorization p`.
4. **Exact Full-Mersenne Equality**: `Nat.Coprime (2^{g_d} - 1) D → G = 2^{g_d} - 1`. -/
theorem universal_mcircuit_double_divisibility_sandwich_and_exact_three_adic_min
    {m : ℕ} (c : MCircuitW28 m) :
    let G := Finset.univ.gcd (fun j : Fin m => valleyQuotW28 c j)
    let g_d := Finset.univ.gcd c.d
    let D := 2 ^ (circuitSumAW28 c + circuitSumDW28 c) - 3 ^ (circuitSumAW28 c)
    (G ∣ (2 ^ g_d - 1)) ∧
    ((2 ^ g_d - 1) ∣ D * G) ∧
    (∃ R : ℕ, R ∣ D ∧ 2 ^ g_d - 1 = G * R) ∧
    (G.factorization 3 = (2 ^ g_d - 1).factorization 3) ∧
    ((∀ j : Fin m, 3 ∣ (c.x j + 1)) ↔ (∀ j : Fin m, 2 ∣ c.d j)) ∧
    (∀ r : ℕ, 1 ≤ r → ((∀ j : Fin m, 3 ^ r ∣ (c.x j + 1)) ↔ (∀ j : Fin m, 2 * 3 ^ (r - 1) ∣ c.d j))) ∧
    (∀ p : ℕ, p.Prime → 5 ≤ p → ¬(p ∣ D) → G.factorization p = (2 ^ g_d - 1).factorization p) ∧
    (Nat.Coprime (2 ^ g_d - 1) D → G = 2 ^ g_d - 1) := by
  intro G g_d D
  have hG_odd : G % 2 = 1 := finset_gcd_odd_w28 c
  have hG_pos : 1 ≤ G := by omega
  have hD_pos : 1 ≤ D := by have := circuit_three_pow_lt_two_pow_w28 c; omega
  have hgd_pos : 1 ≤ g_d := by
    by_contra h0
    have hgd0 : g_d = 0 := by omega
    have h0m : Fin m := ⟨0, by have := c.hm; omega⟩
    have hd0 : g_d ∣ c.d h0m := Finset.gcd_dvd (Finset.mem_univ h0m)
    rw [hgd0, zero_dvd_iff] at hd0
    have := c.hd_pos h0m; omega
  have hM_pos : 1 ≤ 2 ^ g_d - 1 := by
    have : 2 ≤ 2 ^ g_d := calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ g_d := Nat.pow_le_pow_right (by decide) hgd_pos
    omega
  -- Part 1: G ∣ (2^g_d - 1)
  have hleft : G ∣ (2 ^ g_d - 1) := by
    apply mersenne_finset_gcd_dvd_w28 Finset.univ c.d G
    intro j _
    exact odd_common_divisor_step_w28 c j hG_odd
      (Finset.gcd_dvd (Finset.mem_univ j))
      (Finset.gcd_dvd (Finset.mem_univ (nextIdxW28 c.hm j)))
  -- Part 2: (2^g_d - 1) ∣ D * G
  have hright : (2 ^ g_d - 1) ∣ D * G := by
    have hM_dvd_Q : ∀ j : Fin m, (2 ^ g_d - 1) ∣ D * valleyQuotW28 c j := by
      intro j
      have hQ := circuit_Q_identity_w28 c j
      rw [mul_comm, hQ]
      apply Finset.dvd_sum
      intro r _
      apply dvd_mul_of_dvd_right
      exact dvd_pow_sub_one_of_dvd_exp_w28 (Finset.gcd_dvd (Finset.mem_univ _))
    have hmul_gcd : D * G = Finset.univ.gcd (fun j : Fin m => D * valleyQuotW28 c j) := by
      dsimp only [G]
      rw [Finset.gcd_mul_left]
      simp [normalize_eq]
    rw [hmul_gcd]
    exact Finset.dvd_gcd (fun j _ => hM_dvd_Q j)
  -- Part 3: ∃ R, R ∣ D ∧ 2^g_d - 1 = G * R
  have hexR : ∃ R : ℕ, R ∣ D ∧ 2 ^ g_d - 1 = G * R := by
    obtain ⟨R, hR⟩ := hleft
    refine ⟨R, ?_, hR⟩
    obtain ⟨k, hk⟩ := hright
    have hGR : G * D = G * (R * k) := by
      have : D * G = G * R * k := by rw [← hR]; exact hk
      linarith
    have hDk : D = R * k := Nat.mul_left_cancel (by omega) hGR
    exact ⟨k, hDk⟩
  -- Helper: ∀ prime p with ¬(p ∣ D), G.factorization p = (2^g_d - 1).factorization p
  have hfac_eq : ∀ p : ℕ, p.Prime → ¬(p ∣ D) → G.factorization p = (2 ^ g_d - 1).factorization p := by
    intro p hp hpD
    have hle1 : G.factorization p ≤ (2 ^ g_d - 1).factorization p :=
      (Nat.factorization_le_iff_dvd (by omega) (by omega)).mpr hleft p
    have hle2 : (2 ^ g_d - 1).factorization p ≤ (D * G).factorization p :=
      (Nat.factorization_le_iff_dvd (by omega) (by positivity)).mpr hright p
    rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpD, zero_add] at hle2
    omega
  have h3_nd : ¬(3 ∣ D) := circuit_denom_not_dvd_three_w28 c
  have hfac3 : G.factorization 3 = (2 ^ g_d - 1).factorization 3 := hfac_eq 3 Nat.prime_three h3_nd
  -- Universal 3^r equivalence
  have hord3 : orderOf (2 : ZMod 3) = 2 := orderOf_two_zmod3_w28
  have hnw3 : (2 ^ (orderOf (2 : ZMod 3)) - 1).factorization 3 = 1 := by
    rw [hord3]; exact Nat.prime_three.factorization_self
  have h3r_iff : ∀ r : ℕ, 1 ≤ r →
      ((∀ j : Fin m, 3 ^ r ∣ (c.x j + 1)) ↔ (∀ j : Fin m, 2 * 3 ^ (r - 1) ∣ c.d j)) := by
    intro r hr1
    have h3r_odd : (3 ^ r) % 2 = 1 := by
      clear hr1
      induction r with
      | zero => simp
      | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
    have hlhs : (∀ j : Fin m, 3 ^ r ∣ (c.x j + 1)) ↔ 3 ^ r ∣ G := by
      constructor
      · intro hall
        apply Finset.dvd_gcd
        intro j _
        exact (odd_dvd_x_add_one_iff_valleyQuot_w28 c j h3r_odd).mp (hall j)
      · intro hG j
        exact (odd_dvd_x_add_one_iff_valleyQuot_w28 c j h3r_odd).mpr
          (dvd_trans hG (Finset.gcd_dvd (Finset.mem_univ j)))
    have hrhs : (∀ j : Fin m, 2 * 3 ^ (r - 1) ∣ c.d j) ↔ 2 * 3 ^ (r - 1) ∣ g_d := by
      constructor
      · intro hall; exact Finset.dvd_gcd (fun j _ => hall j)
      · intro hg j; exact dvd_trans hg (Finset.gcd_dvd (Finset.mem_univ j))
    rw [hlhs, hrhs]
    rw [Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by omega), hfac3,
      ← Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by omega)]
    have hlift := (universal_odd_prime_lte_mersenne_gcd_and_order_criterion).2.2.1
      3 r g_d Nat.prime_three (le_refl 3) hr1 hgd_pos hnw3
    rw [hord3] at hlift
    exact hlift
  have h3_iff : (∀ j : Fin m, 3 ∣ (c.x j + 1)) ↔ (∀ j : Fin m, 2 ∣ c.d j) := by
    simpa using h3r_iff 1 (le_refl 1)
  have hcop_eq : Nat.Coprime (2 ^ g_d - 1) D → G = 2 ^ g_d - 1 := by
    intro hcop
    have hdvd2 : (2 ^ g_d - 1) ∣ G := hcop.dvd_of_dvd_mul_left hright
    exact Nat.dvd_antisymm hleft hdvd2
  exact ⟨hleft, hright, hexR, hfac3, h3_iff, h3r_iff,
    fun p hp _ hpD => hfac_eq p hp hpD, hcop_eq⟩

private lemma prime_ge5_val_eq_valleyQuot_w28 {m : ℕ} (c : MCircuitW28 m) (j : Fin m)
    {p : ℕ} (_hp : p.Prime) (hp5 : 5 ≤ p) :
    (c.x j + 1).factorization p = (valleyQuotW28 c j).factorization p := by
  rw [valley_eq_w28 c j, Nat.factorization_mul (by positivity) (by have := valleyQuot_pos_w28 c j; omega),
    Finsupp.add_apply, fac_prime_pow_ne_w28 Nat.prime_two (by omega), zero_add]

/-- **HEADLINE THEOREM 3 — UNIVERSAL ALL-PRIME `p`-ADIC VALLEY PERSISTENCE, EXACT ULTRAMETRIC
DROPDOWN LAW, & SHARP SINGLE-STEP + UNCONDITIONAL GLOBAL COUPLED `3`-ADIC / `p`-ADIC RIGIDITY
(`[KX2B]` + `[LA2A]`, ZERO CENSUS, ALL `m ≥ 1`, ALL `K ≥ 1`)**! -/
theorem universal_all_prime_padic_persistence_ultrametric_dropdown_and_coupled_three_adic_rigidity
    {m : ℕ} (c : MCircuitW28 m) :
    -- (1) Single-step M-persistence & non-persistence (∀ M ≥ 3 with gcd(M, 6) = 1)
    (∀ (j : Fin m) (M : ℕ), 3 ≤ M → M % 2 = 1 →
      (M ∣ (c.x j + 1) → M ∣ (c.x (nextIdxW28 c.hm j) + 1) → orderOf (2 : ZMod M) ∣ c.d j) ∧
      (¬(orderOf (2 : ZMod M) ∣ c.d j) → M ∣ (c.x j + 1) → ¬(M ∣ (c.x (nextIdxW28 c.hm j) + 1)))) ∧
    -- (2) Global p^r-divisibility order law + explicit p = 5, 7, 11, 13 specializations
    (∀ (p r : ℕ), p.Prime → 5 ≤ p → 1 ≤ r →
      (∀ j : Fin m, p ^ r ∣ (c.x j + 1)) → ∀ j : Fin m, orderOf (2 : ZMod (p ^ r)) ∣ c.d j) ∧
    ((∀ j : Fin m, 5 ∣ (c.x j + 1)) → ∀ j : Fin m, 4 ∣ c.d j) ∧
    ((∀ j : Fin m, 7 ∣ (c.x j + 1)) → ∀ j : Fin m, 3 ∣ c.d j) ∧
    ((∀ j : Fin m, 11 ∣ (c.x j + 1)) → ∀ j : Fin m, 10 ∣ c.d j) ∧
    ((∀ j : Fin m, 13 ∣ (c.x j + 1)) → ∀ j : Fin m, 12 ∣ c.d j) ∧
    -- (3) Exact p-adic Ultrametric Dropdown Law (∀ p ≥ 5 prime) + non-Wieferich lifting
    (∀ (j : Fin m) (p : ℕ), p.Prime → 5 ≤ p →
      (c.x j + 1).factorization p ≠ (c.x (nextIdxW28 c.hm j) + 1).factorization p →
      min ((c.x j + 1).factorization p) ((c.x (nextIdxW28 c.hm j) + 1).factorization p) =
        (2 ^ (c.d j) - 1).factorization p) ∧
    (∀ (j : Fin m) (p : ℕ), p.Prime → 5 ≤ p →
      (2 ^ (orderOf (2 : ZMod p)) - 1).factorization p = 1 →
      (c.x j + 1).factorization p ≠ (c.x (nextIdxW28 c.hm j) + 1).factorization p →
      1 ≤ min ((c.x j + 1).factorization p) ((c.x (nextIdxW28 c.hm j) + 1).factorization p) →
      orderOf (2 : ZMod p) * p ^ (min ((c.x j + 1).factorization p)
        ((c.x (nextIdxW28 c.hm j) + 1).factorization p) - 1) ∣ c.d j) ∧
    -- (4) Coupled 3-adic / p-adic Valley Rigidity (∀ p ≥ 5 prime with even ord_p(2), incl. ALL p ≡ 3, 5 mod 8!)
    (∀ (j : Fin m) (p : ℕ), p.Prime → 5 ≤ p → 2 ∣ orderOf (2 : ZMod p) →
      p ∣ (c.x j + 1) → p ∣ (c.x (nextIdxW28 c.hm j) + 1) →
      2 ∣ c.d j ∧ 3 ∣ (c.x (nextIdxW28 c.hm j) + 1) ∧
      min (c.a j + (c.x j + 1).factorization 3) (1 + (orderOf (2 : ZMod p)).factorization 3) ≤
        (c.x (nextIdxW28 c.hm j) + 1).factorization 3) ∧
    (∀ (p : ℕ), p.Prime → 5 ≤ p → 2 ∣ orderOf (2 : ZMod p) →
      (∀ j : Fin m, p ∣ (c.x j + 1)) →
      ∀ j : Fin m, 2 ∣ c.d j ∧ 3 ^ (1 + (orderOf (2 : ZMod p)).factorization 3) ∣ (c.x j + 1)) ∧
    ((∀ j : Fin m, 13 ∣ (c.x j + 1)) → ∀ j : Fin m, 9 ∣ (c.x j + 1)) ∧
    ((∀ j : Fin m, 19 ∣ (c.x j + 1)) → ∀ j : Fin m, 27 ∣ (c.x j + 1)) := by
  -- Part (1)
  have h1 : ∀ (j : Fin m) (M : ℕ), 3 ≤ M → M % 2 = 1 →
      (M ∣ (c.x j + 1) → M ∣ (c.x (nextIdxW28 c.hm j) + 1) → orderOf (2 : ZMod M) ∣ c.d j) ∧
      (¬(orderOf (2 : ZMod M) ∣ c.d j) → M ∣ (c.x j + 1) → ¬(M ∣ (c.x (nextIdxW28 c.hm j) + 1))) := by
    intro j M hM3 hModd
    have hcore : M ∣ (c.x j + 1) → M ∣ (c.x (nextIdxW28 c.hm j) + 1) → orderOf (2 : ZMod M) ∣ c.d j := by
      intro ha hb
      have hqa := (odd_dvd_x_add_one_iff_valleyQuot_w28 c j hModd).mp ha
      have hqb := (odd_dvd_x_add_one_iff_valleyQuot_w28 c (nextIdxW28 c.hm j) hModd).mp hb
      exact (odd_mod_dvd_two_pow_sub_one_iff_orderOf_w28 hM3 hModd).mp
        (odd_common_divisor_step_w28 c j hModd hqa hqb)
    exact ⟨hcore, fun hnd ha hb => hnd (hcore ha hb)⟩
  -- Part (2)
  have h2 : ∀ (p r : ℕ), p.Prime → 5 ≤ p → 1 ≤ r →
      (∀ j : Fin m, p ^ r ∣ (c.x j + 1)) → ∀ j : Fin m, orderOf (2 : ZMod (p ^ r)) ∣ c.d j := by
    intro p r hp hp5 hr1 hall j
    have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
    have hpr_odd : (p ^ r) % 2 = 1 := by
      clear hall hr1
      induction r with
      | zero => simp
      | succ k ih => rw [pow_succ, Nat.mul_mod, ih, hp_odd]
    have hpr_ge3 : 3 ≤ p ^ r := calc 3 ≤ p := by omega
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ r := Nat.pow_le_pow_right (by omega) hr1
    exact (h1 j (p ^ r) hpr_ge3 hpr_odd).1 (hall j) (hall (nextIdxW28 c.hm j))
  -- Orders for explicit primes (closed top-level lemmas!)
  have hord5 : orderOf (2 : ZMod 5) = 4 := orderOf_two_zmod5_w28
  have hord7 : orderOf (2 : ZMod 7) = 3 := orderOf_two_zmod7_w28
  have hord11 : orderOf (2 : ZMod 11) = 10 := orderOf_two_zmod11_w28
  have hord13 : orderOf (2 : ZMod 13) = 12 := orderOf_two_zmod13_w28
  have hord19 : orderOf (2 : ZMod 19) = 18 := orderOf_two_zmod19_w28
  have h5_spec : (∀ j : Fin m, 5 ∣ (c.x j + 1)) → ∀ j : Fin m, 4 ∣ c.d j := fun hall j => by
    have := h2 5 1 (by decide) (le_refl 5) (le_refl 1) (by simpa using hall) j
    simpa [hord5] using this
  have h7_spec : (∀ j : Fin m, 7 ∣ (c.x j + 1)) → ∀ j : Fin m, 3 ∣ c.d j := fun hall j => by
    have := h2 7 1 (by decide) (by decide) (le_refl 1) (by simpa using hall) j
    simpa [hord7] using this
  have h11_spec : (∀ j : Fin m, 11 ∣ (c.x j + 1)) → ∀ j : Fin m, 10 ∣ c.d j := fun hall j => by
    have := h2 11 1 (by decide) (by decide) (le_refl 1) (by simpa using hall) j
    simpa [hord11] using this
  have h13_spec : (∀ j : Fin m, 13 ∣ (c.x j + 1)) → ∀ j : Fin m, 12 ∣ c.d j := fun hall j => by
    have := h2 13 1 (by decide) (by decide) (le_refl 1) (by simpa using hall) j
    simpa [hord13] using this
  -- Part (3): Exact p-adic Ultrametric Dropdown Law
  have hdrop : ∀ (j : Fin m) (p : ℕ), p.Prime → 5 ≤ p →
      (c.x j + 1).factorization p ≠ (c.x (nextIdxW28 c.hm j) + 1).factorization p →
      min ((c.x j + 1).factorization p) ((c.x (nextIdxW28 c.hm j) + 1).factorization p) =
        (2 ^ (c.d j) - 1).factorization p := by
    intro j p hp hp5 hne
    rw [prime_ge5_val_eq_valleyQuot_w28 c j hp hp5,
      prime_ge5_val_eq_valleyQuot_w28 c (nextIdxW28 c.hm j) hp hp5] at hne ⊢
    set j' := nextIdxW28 c.hm j
    set L := valleyQuotW28 c j' * 2 ^ (c.a j' + c.d j)
    set R := valleyQuotW28 c j * 3 ^ (c.a j)
    set B := 2 ^ (c.d j) - 1
    have hrel : L = R + B := valley_q_plus_one_step_w28 c j
    have hL_ne : L ≠ 0 := by have := valleyQuot_pos_w28 c j'; positivity
    have hR_ne : R ≠ 0 := by have := valleyQuot_pos_w28 c j; positivity
    have hB_ne : B ≠ 0 := by
      have : 2 ≤ 2 ^ (c.d j) := calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (c.d j) := Nat.pow_le_pow_right (by decide) (c.hd_pos j)
      omega
    have hL_v : L.factorization p = (valleyQuotW28 c j').factorization p := by
      dsimp only [L]
      rw [Nat.factorization_mul (by have := valleyQuot_pos_w28 c j'; omega) (by positivity),
        Finsupp.add_apply, fac_prime_pow_ne_w28 Nat.prime_two (by omega), add_zero]
    have hR_v : R.factorization p = (valleyQuotW28 c j).factorization p := by
      dsimp only [R]
      rw [Nat.factorization_mul (by have := valleyQuot_pos_w28 c j; omega) (by positivity),
        Finsupp.add_apply, fac_prime_pow_ne_w28 Nat.prime_three (by omega), add_zero]
    rw [← hL_v, ← hR_v] at hne ⊢
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- R.fac p < L.fac p => B.fac p = R.fac p = min
      rw [min_eq_left (le_of_lt hlt)]
      have hle_B : R.factorization p ≤ B.factorization p := by
        have h1 : p ^ (R.factorization p) ∣ R + B := by
          rw [← hrel]
          exact (Nat.Prime.pow_dvd_iff_le_factorization hp hL_ne).mpr (le_of_lt hlt)
        have h2 : p ^ (R.factorization p) ∣ R := Nat.ordProj_dvd R p
        exact (Nat.Prime.pow_dvd_iff_le_factorization hp hB_ne).mp ((Nat.dvd_add_right h2).mp h1)
      have hge_B : B.factorization p ≤ R.factorization p := by
        by_contra hgtB; push Not at hgtB
        have h1 : p ^ (R.factorization p + 1) ∣ R + B := by
          rw [← hrel]
          exact (Nat.Prime.pow_dvd_iff_le_factorization hp hL_ne).mpr hlt
        have h2 : p ^ (R.factorization p + 1) ∣ B :=
          (Nat.Prime.pow_dvd_iff_le_factorization hp hB_ne).mpr hgtB
        have h3 : p ^ (R.factorization p + 1) ∣ R := (Nat.dvd_add_left h2).mp h1
        have h4 := (Nat.Prime.pow_dvd_iff_le_factorization hp hR_ne).mp h3
        omega
      omega
    · -- L.fac p < R.fac p => B.fac p = L.fac p = min
      rw [min_eq_right (le_of_lt hgt)]
      have hle_B : L.factorization p ≤ B.factorization p := by
        have h1 : p ^ (L.factorization p) ∣ R + B := by rw [← hrel]; exact Nat.ordProj_dvd L p
        have h2 : p ^ (L.factorization p) ∣ R :=
          (Nat.Prime.pow_dvd_iff_le_factorization hp hR_ne).mpr (le_of_lt hgt)
        exact (Nat.Prime.pow_dvd_iff_le_factorization hp hB_ne).mp ((Nat.dvd_add_right h2).mp h1)
      have hge_B : B.factorization p ≤ L.factorization p := by
        by_contra hgtB; push Not at hgtB
        have h1 : p ^ (L.factorization p + 1) ∣ R :=
          (Nat.Prime.pow_dvd_iff_le_factorization hp hR_ne).mpr hgt
        have h2 : p ^ (L.factorization p + 1) ∣ B :=
          (Nat.Prime.pow_dvd_iff_le_factorization hp hB_ne).mpr hgtB
        have h3 : p ^ (L.factorization p + 1) ∣ L := by
          have hsum := dvd_add h1 h2; rwa [← hrel] at hsum
        have h4 := (Nat.Prime.pow_dvd_iff_le_factorization hp hL_ne).mp h3
        omega
      omega
  have hdrop_nw : ∀ (j : Fin m) (p : ℕ), p.Prime → 5 ≤ p →
      (2 ^ (orderOf (2 : ZMod p)) - 1).factorization p = 1 →
      (c.x j + 1).factorization p ≠ (c.x (nextIdxW28 c.hm j) + 1).factorization p →
      1 ≤ min ((c.x j + 1).factorization p) ((c.x (nextIdxW28 c.hm j) + 1).factorization p) →
      orderOf (2 : ZMod p) * p ^ (min ((c.x j + 1).factorization p)
        ((c.x (nextIdxW28 c.hm j) + 1).factorization p) - 1) ∣ c.d j := by
    intro j p hp hp5 hnw hne hmin1
    set r := min ((c.x j + 1).factorization p) ((c.x (nextIdxW28 c.hm j) + 1).factorization p)
    have hreq : r = (2 ^ (c.d j) - 1).factorization p := hdrop j p hp hp5 hne
    have h2d_ne : 2 ^ (c.d j) - 1 ≠ 0 := by
      have : 2 ≤ 2 ^ (c.d j) := calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (c.d j) := Nat.pow_le_pow_right (by decide) (c.hd_pos j)
      omega
    have hpr_dvd : p ^ r ∣ 2 ^ (c.d j) - 1 :=
      (Nat.Prime.pow_dvd_iff_le_factorization hp h2d_ne).mpr (le_of_eq hreq)
    exact ((universal_odd_prime_lte_mersenne_gcd_and_order_criterion).2.2.1
      p r (c.d j) hp (by omega) hmin1 (c.hd_pos j) hnw).mp hpr_dvd
  -- Part (4): Coupled 3-adic / p-adic Valley Rigidity (Sharp Single-Step + Unconditional Global!)
  have hord3 : orderOf (2 : ZMod 3) = 2 := orderOf_two_zmod3_w28
  have hnw3 : (2 ^ (orderOf (2 : ZMod 3)) - 1).factorization 3 = 1 := by
    rw [hord3]; exact Nat.prime_three.factorization_self
  have hcoupled_step : ∀ (j : Fin m) (p : ℕ), p.Prime → 5 ≤ p → 2 ∣ orderOf (2 : ZMod p) →
      p ∣ (c.x j + 1) → p ∣ (c.x (nextIdxW28 c.hm j) + 1) →
      2 ∣ c.d j ∧ 3 ∣ (c.x (nextIdxW28 c.hm j) + 1) ∧
      min (c.a j + (c.x j + 1).factorization 3) (1 + (orderOf (2 : ZMod p)).factorization 3) ≤
        (c.x (nextIdxW28 c.hm j) + 1).factorization 3 := by
    intro j p hp hp5 hev hpx1 hpx2
    have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
    have hord_dvd : orderOf (2 : ZMod p) ∣ c.d j := (h1 j p (by omega) hp_odd).1 hpx1 hpx2
    have h2d : 2 ∣ c.d j := dvd_trans hev hord_dvd
    have hord_pos : 1 ≤ orderOf (2 : ZMod p) := (orderOf_two_pos_and_dvd_pred_w28 hp (by omega)).1
    have hv3_ord_le : (orderOf (2 : ZMod p)).factorization 3 ≤ (c.d j).factorization 3 :=
      (Nat.factorization_le_iff_dvd (by omega) (by have := c.hd_pos j; omega)).mpr hord_dvd 3
    have h2d_v3 : (2 ^ (c.d j) - 1).factorization 3 = 1 + (c.d j).factorization 3 := by
      have hv := (mersenne_two_pow_sub_one_valuation_w28 Nat.prime_three (le_refl 3) (c.hd_pos j)).2
        (by rw [hord3]; exact h2d)
      rw [hv.2, hnw3]
    set j' := nextIdxW28 c.hm j
    set M := min (c.a j + (c.x j + 1).factorization 3) (1 + (orderOf (2 : ZMod p)).factorization 3)
    have hM_le_R : M ≤ c.a j + (valleyQuotW28 c j).factorization 3 := by
      have hv : (c.x j + 1).factorization 3 = (valleyQuotW28 c j).factorization 3 := by
        rw [valley_eq_w28 c j, Nat.factorization_mul (by positivity) (by have := valleyQuot_pos_w28 c j; omega),
          Finsupp.add_apply, fac_prime_pow_ne_w28 Nat.prime_two (by decide), zero_add]
      rw [← hv]; exact min_le_left _ _
    have hM_le_B : M ≤ (2 ^ (c.d j) - 1).factorization 3 := by
      have : M ≤ 1 + (orderOf (2 : ZMod p)).factorization 3 := min_le_right _ _
      omega
    have h3M_R : 3 ^ M ∣ valleyQuotW28 c j * 3 ^ (c.a j) := by
      have hne : valleyQuotW28 c j * 3 ^ (c.a j) ≠ 0 := by have := valleyQuot_pos_w28 c j; positivity
      refine (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hne).mpr ?_
      rw [Nat.factorization_mul (by have := valleyQuot_pos_w28 c j; omega) (by positivity),
        Finsupp.add_apply, fac_prime_pow_self_w28 Nat.prime_three]
      omega
    have h3M_B : 3 ^ M ∣ 2 ^ (c.d j) - 1 := by
      have hne : 2 ^ (c.d j) - 1 ≠ 0 := by
        have : 2 ≤ 2 ^ (c.d j) := calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ (c.d j) := Nat.pow_le_pow_right (by decide) (c.hd_pos j)
        omega
      exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hne).mpr hM_le_B
    have h3M_L : 3 ^ M ∣ valleyQuotW28 c j' * 2 ^ (c.a j' + c.d j) := by
      rw [valley_q_plus_one_step_w28 c j]; exact dvd_add h3M_R h3M_B
    have hcop : Nat.Coprime (3 ^ M) (2 ^ (c.a j' + c.d j)) :=
      (by decide : Nat.Coprime 3 2).pow M (c.a j' + c.d j)
    have h3M_q' : 3 ^ M ∣ valleyQuotW28 c j' := hcop.dvd_of_dvd_mul_right h3M_L
    have h3M_x' : 3 ^ M ∣ (c.x j' + 1) := by
      rw [valley_eq_w28 c j']; exact dvd_mul_of_dvd_right h3M_q' _
    have hM_le_x' : M ≤ (c.x j' + 1).factorization 3 :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by omega)).mp h3M_x'
    have hM1 : 1 ≤ M := by
      have := c.ha_pos j
      exact le_min (by omega) (by omega)
    have h3_x' : 3 ∣ (c.x j' + 1) := dvd_trans (dvd_pow_self 3 (by omega)) h3M_x'
    exact ⟨h2d, h3_x', hM_le_x'⟩
  have hcoupled_global : ∀ (p : ℕ), p.Prime → 5 ≤ p → 2 ∣ orderOf (2 : ZMod p) →
      (∀ j : Fin m, p ∣ (c.x j + 1)) →
      ∀ j : Fin m, 2 ∣ c.d j ∧ 3 ^ (1 + (orderOf (2 : ZMod p)).factorization 3) ∣ (c.x j + 1) := by
    intro p hp hp5 hev hall
    have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
    have hord_pos : 1 ≤ orderOf (2 : ZMod p) := (orderOf_two_pos_and_dvd_pred_w28 hp (by omega)).1
    have hord_dvd_all : ∀ j : Fin m, orderOf (2 : ZMod p) ∣ c.d j := fun j =>
      (h1 j p (by omega) hp_odd).1 (hall j) (hall (nextIdxW28 c.hm j))
    set r := 1 + (orderOf (2 : ZMod p)).factorization 3
    have h23r_dvd_ord : 2 * 3 ^ (r - 1) ∣ orderOf (2 : ZMod p) := by
      have h3r : 3 ^ (r - 1) ∣ orderOf (2 : ZMod p) := by
        simpa [r] using Nat.ordProj_dvd (orderOf (2 : ZMod p)) 3
      have hcop : Nat.Coprime 2 (3 ^ (r - 1)) := (by decide : Nat.Coprime 2 3).pow_right (r - 1)
      exact hcop.mul_dvd_of_dvd_of_dvd hev h3r
    have h23r_all : ∀ j : Fin m, 2 * 3 ^ (r - 1) ∣ c.d j := fun j =>
      dvd_trans h23r_dvd_ord (hord_dvd_all j)
    have h3r_all : ∀ j : Fin m, 3 ^ r ∣ (c.x j + 1) :=
      ((universal_mcircuit_double_divisibility_sandwich_and_exact_three_adic_min c).2.2.2.2.2.1
        r (by omega)).mpr h23r_all
    intro j
    exact ⟨dvd_trans hev (hord_dvd_all j), h3r_all j⟩
  have h13_9 : (∀ j : Fin m, 13 ∣ (c.x j + 1)) → ∀ j : Fin m, 9 ∣ (c.x j + 1) := by
    intro hall j
    have hv : (orderOf (2 : ZMod 13)).factorization 3 = 1 := by
      rw [hord13, show (12 : ℕ) = 2 ^ 2 * 3 by decide,
        Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        fac_prime_pow_ne_w28 Nat.prime_two (by decide), Nat.prime_three.factorization_self]
    have h := (hcoupled_global 13 (by decide) (by decide) (by rw [hord13]; decide) hall j).2
    simpa [hv] using h
  have h19_27 : (∀ j : Fin m, 19 ∣ (c.x j + 1)) → ∀ j : Fin m, 27 ∣ (c.x j + 1) := by
    intro hall j
    have hv : (orderOf (2 : ZMod 19)).factorization 3 = 2 := by
      rw [hord19, show (18 : ℕ) = 2 * 3 ^ 2 by decide,
        Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (by decide), fac_prime_pow_self_w28 Nat.prime_three]
    have h := (hcoupled_global 19 (by decide) (by decide) (by rw [hord19]; decide) hall j).2
    simpa [hv] using h
  exact ⟨h1, h2, h5_spec, h7_spec, h11_spec, h13_spec, hdrop, hdrop_nw,
    hcoupled_step, hcoupled_global, h13_9, h19_27⟩

-- ============================================================================
-- §3. Universal Mod-`8 / 16 / 32` Valley-Carry Automaton & Constant-Drop Laws
-- ============================================================================

private lemma three_pow_mod16_w28 (a : ℕ) :
    (3 ^ a) % 16 = match a % 4 with
      | 0 => 1
      | 1 => 3
      | 2 => 9
      | _ => 11 := by
  have hper : ∀ k : ℕ, (3 ^ (4 * k)) % 16 = 1 := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show 4 * (k + 1) = 4 * k + 4 by omega, pow_add, Nat.mul_mod, ih]
      decide
  have hdiv : a = 4 * (a / 4) + a % 4 := (Nat.div_add_mod a 4).symm
  conv_lhs => rw [hdiv, pow_add, Nat.mul_mod, hper (a / 4)]
  have hlt : a % 4 < 4 := Nat.mod_lt a (by decide)
  interval_cases h : a % 4 <;> decide

private lemma valley_d_eq_iff_mod_pow2_w28 {m : ℕ} (c : MCircuitW28 m) (j : Fin m)
    {k : ℕ} (hk : 1 ≤ k) :
    c.d j = k ↔ (valleyQuotW28 c j * 3 ^ (c.a j)) % (2 ^ (k + 1)) = 2 ^ k + 1 := by
  have hstep := valley_q_step_w28 c j
  set u := valleyQuotW28 c j * 3 ^ (c.a j)
  set x' := c.x (nextIdxW28 c.hm j)
  have hx'_odd : x' % 2 = 1 := c.hx_odd (nextIdxW28 c.hm j)
  have hu1 : 1 ≤ u := by
    have hq1 := valleyQuot_pos_w28 c j
    have h31 : 1 ≤ 3 ^ (c.a j) := Nat.one_le_pow _ _ (by decide)
    exact Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by omega))
  have h2k_ge2 : 2 ≤ 2 ^ k := calc 2 = 2 ^ 1 := (pow_one 2).symm
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  constructor
  · intro hdk
    rw [hdk] at hstep
    obtain ⟨t, ht⟩ : ∃ t, x' = 2 * t + 1 := ⟨x' / 2, by omega⟩
    have hu_eq : u = 2 ^ (k + 1) * t + (2 ^ k + 1) := by
      rw [ht] at hstep
      have hmul : 2 ^ k * (2 * t + 1) = 2 ^ (k + 1) * t + 2 ^ k := by rw [pow_succ]; ring
      omega
    rw [hu_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by rw [pow_succ]; omega)]
  · intro hmod
    have h2k_dvd : 2 ^ k ∣ u - 1 := by
      have hdiv := Nat.div_add_mod u (2 ^ (k + 1))
      rw [hmod] at hdiv
      refine ⟨2 * (u / 2 ^ (k + 1)) + 1, ?_⟩
      have hmul : 2 ^ (k + 1) * (u / 2 ^ (k + 1)) = 2 ^ k * (2 * (u / 2 ^ (k + 1))) := by
        rw [pow_succ]; ring
      have hmul2 : 2 ^ k * (2 * (u / 2 ^ (k + 1)) + 1) = 2 ^ k * (2 * (u / 2 ^ (k + 1))) + 2 ^ k := by ring
      omega
    have h2k1_nd : ¬(2 ^ (k + 1) ∣ u - 1) := by
      intro hd
      obtain ⟨t, ht⟩ := hd
      have hu_eq : u = 2 ^ (k + 1) * t + 1 := by omega
      rw [hu_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by rw [pow_succ]; omega)] at hmod
      omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- d < k => 2^k | 2^d * x' => 2 | x'
      have hdk : 2 ^ (c.d j + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
      have hd1 : 2 ^ (c.d j + 1) ∣ 2 ^ (c.d j) * x' := by rw [← hstep]; exact dvd_trans hdk h2k_dvd
      rw [pow_succ] at hd1
      have h2x : 2 ∣ x' := (Nat.mul_dvd_mul_iff_left (by positivity)).mp hd1
      omega
    · -- k < d => 2^(k+1) | 2^d | u - 1
      have hkd : 2 ^ (k + 1) ∣ 2 ^ (c.d j) := Nat.pow_dvd_pow 2 (by omega)
      exact h2k1_nd (by rw [hstep]; exact dvd_mul_of_dvd_left hkd x')

private lemma valley_a_next_eq1_iff_w28 {m : ℕ} (c : MCircuitW28 m) (j : Fin m)
    {k : ℕ} (hk : 1 ≤ k) (hdk : c.d j = k) :
    (c.a (nextIdxW28 c.hm j) = 1 ↔
      (valleyQuotW28 c j * 3 ^ (c.a j)) % (2 ^ (k + 2)) = 2 ^ k + 1) ∧
    (2 ≤ c.a (nextIdxW28 c.hm j) ↔
      (valleyQuotW28 c j * 3 ^ (c.a j)) % (2 ^ (k + 2)) = 3 * 2 ^ k + 1) := by
  have hstep := valley_q_step_w28 c j
  rw [hdk] at hstep
  set u := valleyQuotW28 c j * 3 ^ (c.a j)
  set j' := nextIdxW28 c.hm j
  have hu1 : 1 ≤ u := by
    have hq1 := valleyQuot_pos_w28 c j
    have h31 : 1 ≤ 3 ^ (c.a j) := Nat.one_le_pow _ _ (by decide)
    exact Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by omega))
  have hx'eq : c.x j' + 1 = 2 ^ (c.a j') * valleyQuotW28 c j' := valley_eq_w28 c j'
  have hq'_odd : valleyQuotW28 c j' % 2 = 1 := c.hx_quot_odd j'
  have ha'_pos : 1 ≤ c.a j' := c.ha_pos j'
  have h1_iff : c.a j' = 1 ↔ c.x j' % 4 = 1 := by
    constructor
    · intro ha1
      rw [ha1, pow_one] at hx'eq; omega
    · intro hmod4
      by_contra hne
      have ha2 : 2 ≤ c.a j' := by omega
      have h4d : 4 ∣ c.x j' + 1 := by
        rw [hx'eq]; exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 ha2) _
      omega
  have h2_iff : 2 ≤ c.a j' ↔ c.x j' % 4 = 3 := by
    have hx'_odd : c.x j' % 2 = 1 := c.hx_odd j'
    constructor
    · intro ha2
      have h4d : 4 ∣ c.x j' + 1 := by
        rw [hx'eq]; exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 ha2) _
      omega
    · intro hmod4
      by_contra hlt
      have ha1 : c.a j' = 1 := by omega
      have := h1_iff.mp ha1; omega
  have h2k_ge2 : 2 ≤ 2 ^ k := calc 2 = 2 ^ 1 := (pow_one 2).symm
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  have hmod_x' : ∀ r ∈ ({1, 3} : Finset ℕ),
      c.x j' % 4 = r ↔ u % (2 ^ (k + 2)) = r * 2 ^ k + 1 := by
    intro r hr
    have hr_lt : r < 4 := by simp at hr; rcases hr with rfl | rfl <;> omega
    have hbound : r * 2 ^ k + 1 < 2 ^ (k + 2) := by
      have : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [pow_add]; ring
      rw [this]; nlinarith
    constructor
    · intro hrx
      obtain ⟨t, ht⟩ : ∃ t, c.x j' = 4 * t + r := ⟨c.x j' / 4, by omega⟩
      have hu_eq : u = 2 ^ (k + 2) * t + (r * 2 ^ k + 1) := by
        rw [ht] at hstep
        have hmul : 2 ^ k * (4 * t + r) = 2 ^ (k + 2) * t + r * 2 ^ k := by rw [pow_add]; ring
        omega
      rw [hu_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hbound]
    · intro hmu
      have hdiv := Nat.div_add_mod u (2 ^ (k + 2))
      rw [hmu] at hdiv
      have hmul : 2 ^ (k + 2) * (u / 2 ^ (k + 2)) + r * 2 ^ k =
          2 ^ k * (4 * (u / 2 ^ (k + 2)) + r) := by rw [pow_add]; ring
      have hcx : 2 ^ k * c.x j' = 2 ^ k * (4 * (u / 2 ^ (k + 2)) + r) := by omega
      have hx' : c.x j' = 4 * (u / 2 ^ (k + 2)) + r := Nat.mul_left_cancel (by positivity) hcx
      rw [hx', Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
  constructor
  · rw [h1_iff]; simpa using hmod_x' 1 (by decide)
  · rw [h2_iff]; exact hmod_x' 3 (by decide)

private lemma valley_d_ge4_iff_mod16_w28 {m : ℕ} (c : MCircuitW28 m) (j : Fin m) :
    4 ≤ c.d j ↔ (valleyQuotW28 c j * 3 ^ (c.a j)) % 16 = 1 := by
  have hstep := valley_q_step_w28 c j
  set u := valleyQuotW28 c j * 3 ^ (c.a j)
  have hu1 : 1 ≤ u := by
    have hq1 := valleyQuot_pos_w28 c j
    have h31 : 1 ≤ 3 ^ (c.a j) := Nat.one_le_pow _ _ (by decide)
    exact Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by omega))
  constructor
  · intro hd4
    have h16 : 16 ∣ 2 ^ (c.d j) := Nat.pow_dvd_pow 2 hd4
    obtain ⟨t, ht⟩ := dvd_mul_of_dvd_left h16 (c.x (nextIdxW28 c.hm j))
    have hu_eq : u = 16 * t + 1 := by omega
    rw [hu_eq, Nat.mul_add_mod]
  · intro hmod16
    by_contra hlt
    have hd_cases : c.d j = 1 ∨ c.d j = 2 ∨ c.d j = 3 := by have := c.hd_pos j; omega
    rcases hd_cases with hd1 | hd2 | hd3
    · have hm := (valley_d_eq_iff_mod_pow2_w28 c j (k := 1) (by decide)).mp hd1
      omega
    · have hm := (valley_d_eq_iff_mod_pow2_w28 c j (k := 2) (by decide)).mp hd2
      omega
    · have hm := (valley_d_eq_iff_mod_pow2_w28 c j (k := 3) (by decide)).mp hd3
      omega

/-- **HEADLINE THEOREM 4 — UNIVERSAL MOD-`8 / 16 / 32` VALLEY-CARRY AUTOMATON, COPRIMALITY
RIGIDITY (`[KZ2B]` + `[LA2A]`), & GLOBAL CONSTANT-DROP STRUCTURAL LAWS (`∀ m ≥ 1`, `∀ K ≥ 1`)**! -/
theorem universal_mod8_16_32_valley_carry_automaton_and_constant_drop_laws
    {m : ℕ} (c : MCircuitW28 m) :
    -- (1) Exact Mod-4/8 d_j = 1 coprimality automaton
    (∀ j : Fin m,
      let u := valleyQuotW28 c j * 3 ^ (c.a j)
      let j' := nextIdxW28 c.hm j
      (u % 4 = 3 ↔ c.d j = 1) ∧
      (u % 8 = 3 ↔ c.d j = 1 ∧ c.a j' = 1) ∧
      (u % 8 = 7 ↔ c.d j = 1 ∧ 2 ≤ c.a j') ∧
      (u % 4 = 3 → Nat.Coprime (valleyQuotW28 c j) (valleyQuotW28 c j') ∧ ¬(3 ∣ valleyQuotW28 c j'))) ∧
    -- (2) Exact Mod-8/16 d_j = 2 ternary-GCD automaton
    (∀ j : Fin m,
      let u := valleyQuotW28 c j * 3 ^ (c.a j)
      let j' := nextIdxW28 c.hm j
      (u % 8 = 5 ↔ c.d j = 2) ∧
      (u % 16 = 5 ↔ c.d j = 2 ∧ c.a j' = 1) ∧
      (u % 16 = 13 ↔ c.d j = 2 ∧ 2 ≤ c.a j') ∧
      (u % 8 = 5 → 3 ∣ valleyQuotW28 c j' ∧
        Nat.gcd (valleyQuotW28 c j) (valleyQuotW28 c j') ∣ 3 ∧
        (Nat.gcd (valleyQuotW28 c j) (valleyQuotW28 c j') = 3 ↔ 3 ∣ valleyQuotW28 c j))) ∧
    -- (3) Exact Mod-16/32 d_j = 3 heptadic-GCD & d_j ≥ 4 4/32-coset automaton
    (∀ j : Fin m,
      let u := valleyQuotW28 c j * 3 ^ (c.a j)
      let j' := nextIdxW28 c.hm j
      (u % 16 = 9 ↔ c.d j = 3) ∧
      (u % 32 = 9 ↔ c.d j = 3 ∧ c.a j' = 1) ∧
      (u % 32 = 25 ↔ c.d j = 3 ∧ 2 ≤ c.a j') ∧
      (u % 16 = 9 → ¬(3 ∣ valleyQuotW28 c j') ∧
        Nat.gcd (valleyQuotW28 c j) (valleyQuotW28 c j') ∣ 7 ∧
        (Nat.gcd (valleyQuotW28 c j) (valleyQuotW28 c j') = 7 ↔ 7 ∣ valleyQuotW28 c j)) ∧
      (4 ≤ c.d j ↔
        (valleyQuotW28 c j % 16 = 1 ∧ c.a j % 4 = 0) ∨
        (valleyQuotW28 c j % 16 = 3 ∧ c.a j % 4 = 3) ∨
        (valleyQuotW28 c j % 16 = 9 ∧ c.a j % 4 = 2) ∨
        (valleyQuotW28 c j % 16 = 11 ∧ c.a j % 4 = 1))) ∧
    -- (4) Global Constant-Drop Structural Laws (d_j ≡ 1, 2, 3)
    ((∀ j : Fin m, c.d j = 1) →
      (∀ j : Fin m, Nat.Coprime (valleyQuotW28 c j) (valleyQuotW28 c (nextIdxW28 c.hm j)) ∧
        ¬(3 ∣ (c.x j + 1))) ∧
      Finset.univ.gcd (fun j : Fin m => valleyQuotW28 c j) = 1 ∧
      3 ^ (circuitSumAW28 c) < 2 ^ (circuitSumAW28 c + m)) ∧
    ((∀ j : Fin m, c.d j = 2) →
      (∀ j : Fin m, (c.x j + 1).factorization 3 = 1 ∧
        (valleyQuotW28 c j % 8 = 5 ∨ valleyQuotW28 c j % 8 = 7) ∧
        Nat.gcd (valleyQuotW28 c j) (valleyQuotW28 c (nextIdxW28 c.hm j)) = 3) ∧
      Finset.univ.gcd (fun j : Fin m => valleyQuotW28 c j) = 3) ∧
    ((∀ j : Fin m, c.d j = 3) →
      (∀ j : Fin m, ¬(3 ∣ (c.x j + 1)) ∧
        (valleyQuotW28 c j % 8 = 1 ∨ valleyQuotW28 c j % 8 = 3) ∧
        Nat.gcd (valleyQuotW28 c j) (valleyQuotW28 c (nextIdxW28 c.hm j)) ∣ 7) ∧
      Finset.univ.gcd (fun j : Fin m => valleyQuotW28 c j) ∣ 7) := by
  -- Helper: 3 ∣ q_{j'} ↔ 2 ∣ d_j
  have h3_iff_2d : ∀ j : Fin m, 3 ∣ valleyQuotW28 c (nextIdxW28 c.hm j) ↔ 2 ∣ c.d j := by
    intro j
    have hstep := valley_q_plus_one_step_w28 c j
    have h3R : 3 ∣ valleyQuotW28 c j * 3 ^ (c.a j) :=
      dvd_mul_of_dvd_right (dvd_pow_self 3 (by have := c.ha_pos j; omega)) _
    have hcop : Nat.Coprime 3 (2 ^ (c.a (nextIdxW28 c.hm j) + c.d j)) :=
      (by decide : Nat.Coprime 3 2).pow_right _
    have h1 : 3 ∣ valleyQuotW28 c (nextIdxW28 c.hm j) ↔ 3 ∣ (2 ^ (c.d j) - 1) := by
      constructor
      · intro hq
        have hL : 3 ∣ valleyQuotW28 c (nextIdxW28 c.hm j) * 2 ^ (c.a (nextIdxW28 c.hm j) + c.d j) :=
          dvd_mul_of_dvd_left hq _
        rw [hstep] at hL; exact (Nat.dvd_add_right h3R).mp hL
      · intro h2d
        have hL : 3 ∣ valleyQuotW28 c (nextIdxW28 c.hm j) * 2 ^ (c.a (nextIdxW28 c.hm j) + c.d j) := by
          rw [hstep]; exact dvd_add h3R h2d
        exact hcop.dvd_of_dvd_mul_right hL
    have h2 : 3 ∣ (2 ^ (c.d j) - 1) ↔ 2 ∣ c.d j := by
      rw [odd_mod_dvd_two_pow_sub_one_iff_orderOf_w28 (le_refl 3) (by decide), orderOf_two_zmod3_w28]
    exact h1.trans h2
  -- Helper: gcd(q_j, q_{j'}) ∣ 2^{d_j} - 1
  have hgcd_dvd : ∀ j : Fin m,
      Nat.gcd (valleyQuotW28 c j) (valleyQuotW28 c (nextIdxW28 c.hm j)) ∣ (2 ^ (c.d j) - 1) := by
    intro j
    have hodd : Nat.gcd (valleyQuotW28 c j) (valleyQuotW28 c (nextIdxW28 c.hm j)) % 2 = 1 := by
      have hqodd : valleyQuotW28 c j % 2 = 1 := c.hx_quot_odd j
      obtain ⟨k, hk⟩ := Nat.gcd_dvd_left (valleyQuotW28 c j) (valleyQuotW28 c (nextIdxW28 c.hm j))
      by_contra hne
      have hev : Nat.gcd (valleyQuotW28 c j) (valleyQuotW28 c (nextIdxW28 c.hm j)) % 2 = 0 := by omega
      rw [hk, Nat.mul_mod, hev] at hqodd; omega
    exact odd_common_divisor_step_w28 c j hodd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  -- Part (1)
  have hP1 : ∀ j : Fin m,
      let u := valleyQuotW28 c j * 3 ^ (c.a j)
      let j' := nextIdxW28 c.hm j
      (u % 4 = 3 ↔ c.d j = 1) ∧
      (u % 8 = 3 ↔ c.d j = 1 ∧ c.a j' = 1) ∧
      (u % 8 = 7 ↔ c.d j = 1 ∧ 2 ≤ c.a j') ∧
      (u % 4 = 3 → Nat.Coprime (valleyQuotW28 c j) (valleyQuotW28 c j') ∧ ¬(3 ∣ valleyQuotW28 c j')) := by
    intro j u j'
    have hd1 : u % 4 = 3 ↔ c.d j = 1 := (valley_d_eq_iff_mod_pow2_w28 c j (k := 1) (by decide)).symm
    refine ⟨hd1, ?_, ?_, ?_⟩
    · constructor
      · intro hm8
        have hd : c.d j = 1 := hd1.mp (by omega)
        exact ⟨hd, (valley_a_next_eq1_iff_w28 c j (k := 1) (by decide) hd).1.mpr (by simpa using hm8)⟩
      · rintro ⟨hd, ha1⟩
        simpa using (valley_a_next_eq1_iff_w28 c j (k := 1) (by decide) hd).1.mp ha1
    · constructor
      · intro hm8
        have hd : c.d j = 1 := hd1.mp (by omega)
        exact ⟨hd, (valley_a_next_eq1_iff_w28 c j (k := 1) (by decide) hd).2.mpr (by simpa using hm8)⟩
      · rintro ⟨hd, ha2⟩
        simpa using (valley_a_next_eq1_iff_w28 c j (k := 1) (by decide) hd).2.mp ha2
    · intro hm4
      have hd : c.d j = 1 := hd1.mp hm4
      have hg := hgcd_dvd j
      rw [hd] at hg
      have hg1 : Nat.gcd (valleyQuotW28 c j) (valleyQuotW28 c j') = 1 := Nat.dvd_one.mp (by simpa using hg)
      have h3nd : ¬(3 ∣ valleyQuotW28 c j') := fun h => by
        have := (h3_iff_2d j).mp h; omega
      exact ⟨hg1, h3nd⟩
  -- Part (2)
  have hP2 : ∀ j : Fin m,
      let u := valleyQuotW28 c j * 3 ^ (c.a j)
      let j' := nextIdxW28 c.hm j
      (u % 8 = 5 ↔ c.d j = 2) ∧
      (u % 16 = 5 ↔ c.d j = 2 ∧ c.a j' = 1) ∧
      (u % 16 = 13 ↔ c.d j = 2 ∧ 2 ≤ c.a j') ∧
      (u % 8 = 5 → 3 ∣ valleyQuotW28 c j' ∧
        Nat.gcd (valleyQuotW28 c j) (valleyQuotW28 c j') ∣ 3 ∧
        (Nat.gcd (valleyQuotW28 c j) (valleyQuotW28 c j') = 3 ↔ 3 ∣ valleyQuotW28 c j)) := by
    intro j u j'
    have hd2 : u % 8 = 5 ↔ c.d j = 2 := (valley_d_eq_iff_mod_pow2_w28 c j (k := 2) (by decide)).symm
    refine ⟨hd2, ?_, ?_, ?_⟩
    · constructor
      · intro hm16
        have hd : c.d j = 2 := hd2.mp (by omega)
        exact ⟨hd, (valley_a_next_eq1_iff_w28 c j (k := 2) (by decide) hd).1.mpr (by simpa using hm16)⟩
      · rintro ⟨hd, ha1⟩
        simpa using (valley_a_next_eq1_iff_w28 c j (k := 2) (by decide) hd).1.mp ha1
    · constructor
      · intro hm16
        have hd : c.d j = 2 := hd2.mp (by omega)
        exact ⟨hd, (valley_a_next_eq1_iff_w28 c j (k := 2) (by decide) hd).2.mpr (by simpa using hm16)⟩
      · rintro ⟨hd, ha2⟩
        simpa using (valley_a_next_eq1_iff_w28 c j (k := 2) (by decide) hd).2.mp ha2
    · intro hm8
      have hd : c.d j = 2 := hd2.mp hm8
      have h3q' : 3 ∣ valleyQuotW28 c j' := (h3_iff_2d j).mpr (by rw [hd])
      have hg := hgcd_dvd j
      rw [hd] at hg
      have hg3 : Nat.gcd (valleyQuotW28 c j) (valleyQuotW28 c j') ∣ 3 := by simpa using hg
      refine ⟨h3q', hg3, ?_⟩
      constructor
      · intro heq; rw [← heq]; exact Nat.gcd_dvd_left _ _
      · intro h3q; exact Nat.dvd_antisymm hg3 (Nat.dvd_gcd h3q h3q')
  -- Part (3)
  have hP3 : ∀ j : Fin m,
      let u := valleyQuotW28 c j * 3 ^ (c.a j)
      let j' := nextIdxW28 c.hm j
      (u % 16 = 9 ↔ c.d j = 3) ∧
      (u % 32 = 9 ↔ c.d j = 3 ∧ c.a j' = 1) ∧
      (u % 32 = 25 ↔ c.d j = 3 ∧ 2 ≤ c.a j') ∧
      (u % 16 = 9 → ¬(3 ∣ valleyQuotW28 c j') ∧
        Nat.gcd (valleyQuotW28 c j) (valleyQuotW28 c j') ∣ 7 ∧
        (Nat.gcd (valleyQuotW28 c j) (valleyQuotW28 c j') = 7 ↔ 7 ∣ valleyQuotW28 c j)) ∧
      (4 ≤ c.d j ↔
        (valleyQuotW28 c j % 16 = 1 ∧ c.a j % 4 = 0) ∨
        (valleyQuotW28 c j % 16 = 3 ∧ c.a j % 4 = 3) ∨
        (valleyQuotW28 c j % 16 = 9 ∧ c.a j % 4 = 2) ∨
        (valleyQuotW28 c j % 16 = 11 ∧ c.a j % 4 = 1)) := by
    intro j u j'
    have hd3 : u % 16 = 9 ↔ c.d j = 3 := (valley_d_eq_iff_mod_pow2_w28 c j (k := 3) (by decide)).symm
    refine ⟨hd3, ?_, ?_, ?_, ?_⟩
    · constructor
      · intro hm32
        have hd : c.d j = 3 := hd3.mp (by omega)
        exact ⟨hd, (valley_a_next_eq1_iff_w28 c j (k := 3) (by decide) hd).1.mpr (by simpa using hm32)⟩
      · rintro ⟨hd, ha1⟩
        simpa using (valley_a_next_eq1_iff_w28 c j (k := 3) (by decide) hd).1.mp ha1
    · constructor
      · intro hm32
        have hd : c.d j = 3 := hd3.mp (by omega)
        exact ⟨hd, (valley_a_next_eq1_iff_w28 c j (k := 3) (by decide) hd).2.mpr (by simpa using hm32)⟩
      · rintro ⟨hd, ha2⟩
        simpa using (valley_a_next_eq1_iff_w28 c j (k := 3) (by decide) hd).2.mp ha2
    · intro hm16
      have hd : c.d j = 3 := hd3.mp hm16
      have h3nd : ¬(3 ∣ valleyQuotW28 c j') := fun h => by
        have := (h3_iff_2d j).mp h; omega
      have hg := hgcd_dvd j
      rw [hd] at hg
      have hg7 : Nat.gcd (valleyQuotW28 c j) (valleyQuotW28 c j') ∣ 7 := by simpa using hg
      refine ⟨h3nd, hg7, ?_⟩
      constructor
      · intro heq; rw [← heq]; exact Nat.gcd_dvd_left _ _
      · intro h7q
        have h7q' : 7 ∣ valleyQuotW28 c j' := by
          have hstep := valley_q_plus_one_step_w28 c j
          rw [hd] at hstep
          have h7R : 7 ∣ valleyQuotW28 c j * 3 ^ (c.a j) + (2 ^ 3 - 1) :=
            dvd_add (dvd_mul_of_dvd_left h7q _) (by decide)
          rw [← hstep] at h7R
          exact ((by decide : Nat.Coprime 7 2).pow_right _).dvd_of_dvd_mul_right h7R
        exact Nat.dvd_antisymm hg7 (Nat.dvd_gcd h7q h7q')
    · rw [valley_d_ge4_iff_mod16_w28 c j, Nat.mul_mod, three_pow_mod16_w28 (c.a j)]
      have hq_odd : (valleyQuotW28 c j % 16) % 2 = 1 := by
        rw [Nat.mod_mod_of_dvd _ (by decide)]; exact c.hx_quot_odd j
      have hq_lt : valleyQuotW28 c j % 16 < 16 := Nat.mod_lt _ (by decide)
      have ha_lt : c.a j % 4 < 4 := Nat.mod_lt _ (by decide)
      interval_cases hq : valleyQuotW28 c j % 16 <;> interval_cases ha : c.a j % 4 <;> simp at hq_odd ⊢
  -- Helper: previous index in Fin m
  have hprev : ∀ j : Fin m, ∃ jp : Fin m, nextIdxW28 c.hm jp = j := by
    intro j
    refine ⟨⟨(j.1 + m - 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩, ?_⟩
    apply Fin.ext; dsimp only [nextIdxW28]
    have hj := j.2; have hm := c.hm
    by_cases hj0 : j.1 = 0
    · have hmod : (j.1 + m - 1) % m = m - 1 := by
        rw [hj0, zero_add]; exact Nat.mod_eq_of_lt (by omega)
      rw [hmod, show m - 1 + 1 = m by omega, Nat.mod_self, hj0]
    · have hmod : (j.1 + m - 1) % m = j.1 - 1 := by
        rw [show j.1 + m - 1 = (j.1 - 1) + m by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hmod, show j.1 - 1 + 1 = j.1 by omega, Nat.mod_eq_of_lt hj]
  -- Part (4a): ∀ j, c.d j = 1
  have hC1 : (∀ j : Fin m, c.d j = 1) →
      (∀ j : Fin m, Nat.Coprime (valleyQuotW28 c j) (valleyQuotW28 c (nextIdxW28 c.hm j)) ∧
        ¬(3 ∣ (c.x j + 1))) ∧
      Finset.univ.gcd (fun j : Fin m => valleyQuotW28 c j) = 1 ∧
      3 ^ (circuitSumAW28 c) < 2 ^ (circuitSumAW28 c + m) := by
    intro hall
    have hsumD : circuitSumDW28 c = m := by
      dsimp only [circuitSumDW28]; simp [hall]
    have hgd : Finset.univ.gcd c.d = 1 := by
      have h0 : Fin m := ⟨0, by have := c.hm; omega⟩
      have h1 : Finset.univ.gcd c.d ∣ 1 := by rw [← hall h0]; exact Finset.gcd_dvd (Finset.mem_univ h0)
      exact Nat.dvd_one.mp h1
    have hG1 : Finset.univ.gcd (fun j : Fin m => valleyQuotW28 c j) = 1 := by
      have h := (universal_mcircuit_double_divisibility_sandwich_and_exact_three_adic_min c).1
      rw [hgd] at h; exact Nat.dvd_one.mp (by simpa using h)
    have hlt32 : 3 ^ (circuitSumAW28 c) < 2 ^ (circuitSumAW28 c + m) := by
      have h := circuit_three_pow_lt_two_pow_w28 c
      rw [hsumD] at h; exact h
    refine ⟨fun j => ?_, hG1, hlt32⟩
    have hcop := ((hP1 j).2.2.2 ((hP1 j).1.mpr (hall j))).1
    obtain ⟨jp, hjp⟩ := hprev j
    have h3nd_q : ¬(3 ∣ valleyQuotW28 c j) := by
      rw [← hjp]; exact ((hP1 jp).2.2.2 ((hP1 jp).1.mpr (hall jp))).2
    have h3nd_x : ¬(3 ∣ (c.x j + 1)) := fun h =>
      h3nd_q ((odd_dvd_x_add_one_iff_valleyQuot_w28 c j (by decide)).mp h)
    exact ⟨hcop, h3nd_x⟩
  -- Part (4b): ∀ j, c.d j = 2
  have hC2 : (∀ j : Fin m, c.d j = 2) →
      (∀ j : Fin m, (c.x j + 1).factorization 3 = 1 ∧
        (valleyQuotW28 c j % 8 = 5 ∨ valleyQuotW28 c j % 8 = 7) ∧
        Nat.gcd (valleyQuotW28 c j) (valleyQuotW28 c (nextIdxW28 c.hm j)) = 3) ∧
      Finset.univ.gcd (fun j : Fin m => valleyQuotW28 c j) = 3 := by
    intro hall
    have hgd2 : Finset.univ.gcd c.d = 2 := by
      have h0 : Fin m := ⟨0, by have := c.hm; omega⟩
      have hd1 : Finset.univ.gcd c.d ∣ 2 := by rw [← hall h0]; exact Finset.gcd_dvd (Finset.mem_univ h0)
      have hd2 : 2 ∣ Finset.univ.gcd c.d := Finset.dvd_gcd (fun j _ => by rw [hall j])
      exact Nat.dvd_antisymm hd1 hd2
    have hsand := universal_mcircuit_double_divisibility_sandwich_and_exact_three_adic_min c
    have hG3 : Finset.univ.gcd (fun j : Fin m => valleyQuotW28 c j) = 3 := by
      have hG_dvd3 : Finset.univ.gcd (fun j : Fin m => valleyQuotW28 c j) ∣ 3 := by
        simpa [hgd2] using hsand.1
      have h3_dvdG : 3 ∣ Finset.univ.gcd (fun j : Fin m => valleyQuotW28 c j) := by
        have hv : (Finset.univ.gcd (fun j : Fin m => valleyQuotW28 c j)).factorization 3 = 1 := by
          rw [hsand.2.2.2.1, hgd2]; exact Nat.prime_three.factorization_self
        have hG_pos : Finset.univ.gcd (fun j : Fin m => valleyQuotW28 c j) ≠ 0 := by
          have := finset_gcd_odd_w28 c; omega
        exact Nat.dvd_of_factorization_pos (by omega)
      exact Nat.dvd_antisymm hG_dvd3 h3_dvdG
    have h3_all : ∀ j : Fin m, 3 ∣ valleyQuotW28 c j := fun j => by
      rw [← hG3]; exact Finset.gcd_dvd (Finset.mem_univ j)
    -- Show max v_3(x_j + 1) = 1 via ultrametric step!
    have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
      ⟨⟨0, by have := c.hm; omega⟩, Finset.mem_univ _⟩
    obtain ⟨j₀, _, hmax⟩ := Finset.exists_max_image Finset.univ
      (fun k : Fin m => (c.x k + 1).factorization 3) hne
    have hmax_le1 : (c.x j₀ + 1).factorization 3 ≤ 1 := by
      -- At step j₀, v_3(q_{j₀} * 3^{a_{j₀}}) = a_{j₀} + v_3(q_{j₀}) > v_3(q_{j₀'}) ≥ 1,
      -- while v_3(2^2 - 1) = v_3(3) = 1!
      by_contra hgt1
      -- Actually look at step from j₀ to j₀': L = R + 3!
      -- Wait: R = q_{j₀} * 3^{a_{j₀}} has v_3(R) ≥ 1 + 2 = 3, B = 3 has v_3(B) = 1,
      -- so v_3(L) = 1! No, we want to contradict hgt1 at j₀ itself: look at the predecessor of j₀!
      obtain ⟨jp, hjp⟩ := hprev j₀
      have hstep := valley_q_plus_one_step_w28 c jp
      rw [hjp, hall jp] at hstep
      -- L = q_{j₀} * 2^{...} has 9 ∣ L (since v_3(x_{j₀} + 1) ≥ 2 ⇒ 9 ∣ q_{j₀}),
      -- R = q_{jp} * 3^{a_{jp}} has 9 ∣ R (since 3 ∣ q_{jp} and a_{jp} ≥ 1 ⇒ 3 ∣ 3^{a_{jp}}!),
      -- so 9 ∣ L - R = 2^2 - 1 = 3, CONTRADICTION!!
      have h9_x : 9 ∣ (c.x j₀ + 1) := by
        have : 2 ≤ (c.x j₀ + 1).factorization 3 := by omega
        exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by omega)).mpr this
      have h9_q0 : 9 ∣ valleyQuotW28 c j₀ :=
        (odd_dvd_x_add_one_iff_valleyQuot_w28 c j₀ (by decide)).mp h9_x
      have h9_L : 9 ∣ valleyQuotW28 c j₀ * 2 ^ (c.a j₀ + 2) := dvd_mul_of_dvd_left h9_q0 _
      have h9_R : 9 ∣ valleyQuotW28 c jp * 3 ^ (c.a jp) :=
        Nat.mul_dvd_mul (h3_all jp) (dvd_pow_self 3 (by have := c.ha_pos jp; omega))
      rw [hstep] at h9_L
      have h9_3 : 9 ∣ 2 ^ 2 - 1 := (Nat.dvd_add_right h9_R).mp h9_L
      omega
    refine ⟨fun j => ?_, hG3⟩
    have hv_ge1 : 1 ≤ (c.x j + 1).factorization 3 :=
      Nat.Prime.factorization_pos_of_dvd Nat.prime_three (by omega)
        ((odd_dvd_x_add_one_iff_valleyQuot_w28 c j (by decide)).mpr (h3_all j))
    have hv_le1 : (c.x j + 1).factorization 3 ≤ 1 :=
      le_trans (hmax j (Finset.mem_univ j)) hmax_le1
    have hm8 : (valleyQuotW28 c j * 3 ^ (c.a j)) % 8 = 5 := (hP2 j).1.mpr (hall j)
    have hq57 : valleyQuotW28 c j % 8 = 5 ∨ valleyQuotW28 c j % 8 = 7 := by
      have h3m8 : (3 ^ (c.a j)) % 8 = 1 ∨ (3 ^ (c.a j)) % 8 = 3 := by
        have h16 := three_pow_mod16_w28 (c.a j)
        have ha_lt : c.a j % 4 < 4 := Nat.mod_lt _ (by decide)
        interval_cases h : c.a j % 4 <;> simp at h16 <;> omega
      rw [Nat.mul_mod] at hm8
      rcases h3m8 with h3v | h3v <;> rw [h3v] at hm8 <;> omega
    have hgcd3 : Nat.gcd (valleyQuotW28 c j) (valleyQuotW28 c (nextIdxW28 c.hm j)) = 3 :=
      ((hP2 j).2.2.2 hm8).2.2.mpr (h3_all j)
    exact ⟨by omega, hq57, hgcd3⟩
  -- Part (4c): ∀ j, c.d j = 3
  have hC3 : (∀ j : Fin m, c.d j = 3) →
      (∀ j : Fin m, ¬(3 ∣ (c.x j + 1)) ∧
        (valleyQuotW28 c j % 8 = 1 ∨ valleyQuotW28 c j % 8 = 3) ∧
        Nat.gcd (valleyQuotW28 c j) (valleyQuotW28 c (nextIdxW28 c.hm j)) ∣ 7) ∧
      Finset.univ.gcd (fun j : Fin m => valleyQuotW28 c j) ∣ 7 := by
    intro hall
    have hgd3 : Finset.univ.gcd c.d = 3 := by
      have h0 : Fin m := ⟨0, by have := c.hm; omega⟩
      have hd1 : Finset.univ.gcd c.d ∣ 3 := by rw [← hall h0]; exact Finset.gcd_dvd (Finset.mem_univ h0)
      have hd2 : 3 ∣ Finset.univ.gcd c.d := Finset.dvd_gcd (fun j _ => by rw [hall j])
      exact Nat.dvd_antisymm hd1 hd2
    have hG7 : Finset.univ.gcd (fun j : Fin m => valleyQuotW28 c j) ∣ 7 := by
      have h := (universal_mcircuit_double_divisibility_sandwich_and_exact_three_adic_min c).1
      simpa [hgd3] using h
    refine ⟨fun j => ?_, hG7⟩
    obtain ⟨jp, hjp⟩ := hprev j
    have hm16_p : (valleyQuotW28 c jp * 3 ^ (c.a jp)) % 16 = 9 := (hP3 jp).1.mpr (hall jp)
    have h3nd_q : ¬(3 ∣ valleyQuotW28 c j) := by
      rw [← hjp]; exact ((hP3 jp).2.2.2.1 hm16_p).1
    have h3nd_x : ¬(3 ∣ (c.x j + 1)) := fun h =>
      h3nd_q ((odd_dvd_x_add_one_iff_valleyQuot_w28 c j (by decide)).mp h)
    have hm16 : (valleyQuotW28 c j * 3 ^ (c.a j)) % 16 = 9 := (hP3 j).1.mpr (hall j)
    have hq13 : valleyQuotW28 c j % 8 = 1 ∨ valleyQuotW28 c j % 8 = 3 := by
      have hm8 : (valleyQuotW28 c j * 3 ^ (c.a j)) % 8 = 1 := by omega
      have h3m8 : (3 ^ (c.a j)) % 8 = 1 ∨ (3 ^ (c.a j)) % 8 = 3 := by
        have h16 := three_pow_mod16_w28 (c.a j)
        have ha_lt : c.a j % 4 < 4 := Nat.mod_lt _ (by decide)
        interval_cases h : c.a j % 4 <;> simp at h16 <;> omega
      rw [Nat.mul_mod] at hm8
      rcases h3m8 with h3v | h3v <;> rw [h3v] at hm8 <;> omega
    exact ⟨h3nd_x, hq13, ((hP3 j).2.2.2.1 hm16).2.1⟩
  exact ⟨hP1, hP2, hP3, hC1, hC2, hC3⟩

-- ============================================================================
-- §4. Exact Syracuse-Cycle-to-`m`-Circuit Collapse Bridge (`∀ K ≥ 1`)
-- ============================================================================

private lemma syracuse_exists_drop_ge2_w28 {K : ℕ} (sc : SyracuseCycleW28 K) :
    ∃ i : Fin K, 2 ≤ sc.v i := by
  by_contra hall
  push Not at hall
  have hv1 : ∀ i : Fin K, sc.v i = 1 := fun i => by
    have := sc.hv_pos i; have := hall i; omega
  have hstrict : ∀ i : Fin K,
      3 * sc.x i < sc.x (nextIdxW28 sc.hK i) * 2 := by
    intro i
    have hs : sc.x (nextIdxW28 sc.hK i) * 2 ^ (sc.v i) = 3 * sc.x i + 1 := sc.hstep i
    rw [hv1 i, pow_one] at hs; omega
  have hne : (Finset.univ : Finset (Fin K)).Nonempty :=
    ⟨⟨0, by have := sc.hK; omega⟩, Finset.mem_univ _⟩
  have hprod := prod_lt_prod_pos_nat_w28 hne
    (fun i _ => by have := sc.hx_ge3 i; omega)
    (fun i _ => hstrict i)
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
  have hrot : ∏ i : Fin K, sc.x (nextIdxW28 sc.hK i) = ∏ i : Fin K, sc.x i := by
    have hbij : Function.Bijective (nextIdxW28 sc.hK) := by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
      intro u v huv
      have hval : (u.1 + 1) % K = (v.1 + 1) % K := congrArg Fin.val huv
      have hu : (u.1 + 1) % K = if u.1 + 1 < K then u.1 + 1 else 0 := by
        split_ifs with h
        · exact Nat.mod_eq_of_lt h
        · have : u.1 + 1 = K := by have := u.2; omega
          rw [this, Nat.mod_self]
      have hv : (v.1 + 1) % K = if v.1 + 1 < K then v.1 + 1 else 0 := by
        split_ifs with h
        · exact Nat.mod_eq_of_lt h
        · have : v.1 + 1 = K := by have := v.2; omega
          rw [this, Nat.mod_self]
      apply Fin.ext
      rw [hu, hv] at hval
      split_ifs at hval <;> omega
    exact Fintype.prod_bijective _ hbij _ _ (fun _ => rfl)
  rw [hrot, mul_comm (∏ i : Fin K, sc.x i)] at hprod
  have hlt : 3 ^ K < 2 ^ K := Nat.lt_of_mul_lt_mul_right hprod
  have hgt : 2 ^ K < 3 ^ K := two_pow_lt_three_pow_w28 sc.hK
  omega

private lemma syracuse_run_ones_collapse_w28 {K : ℕ} (sc : SyracuseCycleW28 K)
    (s a : ℕ) (ha : 1 ≤ a)
    (hones : ∀ t < a - 1, sc.v ⟨(s + t) % K, Nat.mod_lt _ (by have := sc.hK; omega)⟩ = 1)
    (hpeak : 2 ≤ sc.v ⟨(s + (a - 1)) % K, Nat.mod_lt _ (by have := sc.hK; omega)⟩) :
    let x0 := sc.x ⟨s % K, Nat.mod_lt _ (by have := sc.hK; omega)⟩
    let xe := sc.x ⟨(s + a) % K, Nat.mod_lt _ (by have := sc.hK; omega)⟩
    let d := sc.v ⟨(s + (a - 1)) % K, Nat.mod_lt _ (by have := sc.hK; omega)⟩ - 1
    2 ^ a ∣ (x0 + 1) ∧
    ((x0 + 1) / 2 ^ a) % 2 = 1 ∧
    xe * 2 ^ (a + d) = 3 ^ a * x0 + (3 ^ a - 2 ^ a) := by
  intro x0 xe d
  -- Induct on k = 0..(a - 1): 2^k * (x(s + k) + 1) = 3^k * (x0 + 1)
  have hrun : ∀ k ≤ a - 1,
      2 ^ k * (sc.x ⟨(s + k) % K, Nat.mod_lt _ (by have := sc.hK; omega)⟩ + 1) =
        3 ^ k * (x0 + 1) := by
    intro k hk
    induction k with
    | zero => simp [x0]
    | succ k ih =>
      have hk_lt : k < a - 1 := by omega
      have hih := ih (by omega)
      have hv1 := hones k hk_lt
      have hstep := sc.hstep ⟨(s + k) % K, Nat.mod_lt _ (by have := sc.hK; omega)⟩
      rw [hv1, pow_one] at hstep
      have hidx : (⟨(((s + k) % K) + 1) % K, Nat.mod_lt _ (by have := sc.hK; omega)⟩ : Fin K) =
          ⟨(s + (k + 1)) % K, Nat.mod_lt _ (by have := sc.hK; omega)⟩ := by
        apply Fin.ext; dsimp only
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
      rw [hidx] at hstep
      have h2x : 2 * (sc.x ⟨(s + (k + 1)) % K, Nat.mod_lt _ (by have := sc.hK; omega)⟩ + 1) =
          3 * (sc.x ⟨(s + k) % K, Nat.mod_lt _ (by have := sc.hK; omega)⟩ + 1) := by omega
      calc 2 ^ (k + 1) * (sc.x ⟨(s + (k + 1)) % K, Nat.mod_lt _ (by have := sc.hK; omega)⟩ + 1)
          = 2 ^ k * (2 * (sc.x ⟨(s + (k + 1)) % K, Nat.mod_lt _ (by have := sc.hK; omega)⟩ + 1)) := by
              rw [pow_succ]; ring
        _ = 2 ^ k * (3 * (sc.x ⟨(s + k) % K, Nat.mod_lt _ (by have := sc.hK; omega)⟩ + 1)) := by rw [h2x]
        _ = 3 * (2 ^ k * (sc.x ⟨(s + k) % K, Nat.mod_lt _ (by have := sc.hK; omega)⟩ + 1)) := by ring
        _ = 3 * (3 ^ k * (x0 + 1)) := by rw [hih]
        _ = 3 ^ (k + 1) * (x0 + 1) := by rw [pow_succ]; ring
  set idxp : Fin K := ⟨(s + (a - 1)) % K, Nat.mod_lt _ (by have := sc.hK; omega)⟩
  have hmid := hrun (a - 1) (le_refl (a - 1))
  have hstep_p := sc.hstep idxp
  have hidx_e : (⟨(idxp.1 + 1) % K, Nat.mod_lt _ (by have := sc.hK; omega)⟩ : Fin K) =
      ⟨(s + a) % K, Nat.mod_lt _ (by have := sc.hK; omega)⟩ := by
    apply Fin.ext; dsimp only [idxp]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show s + (a - 1) + 1 = s + a by omega]
  rw [hidx_e] at hstep_p
  have hpeak' : 2 ≤ sc.v idxp := hpeak
  have hd_def : d = sc.v idxp - 1 := rfl
  have hv_eq : sc.v idxp = d + 1 := by omega
  -- 4 ∣ 3 * x(idxp) + 1 => x(idxp) % 4 = 1 => (x(idxp) + 1) = 2 * q' with q' odd
  have h4d : 4 ∣ 3 * sc.x idxp + 1 := by
    rw [← hstep_p, hv_eq]
    have : 4 ∣ 2 ^ (d + 1) := by
      change 2 ^ 2 ∣ 2 ^ (d + 1)
      exact Nat.pow_dvd_pow 2 (by omega)
    exact dvd_mul_of_dvd_right this _
  have hxp_mod4 : sc.x idxp % 4 = 1 := by omega
  set q' := (sc.x idxp + 1) / 2
  have hq'_eq : sc.x idxp + 1 = 2 * q' := by omega
  have hq'_odd : q' % 2 = 1 := by omega
  have h2a_q' : 2 ^ a * q' = 3 ^ (a - 1) * (x0 + 1) := by
    have : 2 ^ a = 2 ^ (a - 1) * 2 := by rw [← pow_succ, show a - 1 + 1 = a by omega]
    rw [this, mul_assoc, ← hq'_eq]; exact hmid
  have hcop : Nat.Coprime (2 ^ a) (3 ^ (a - 1)) := (by decide : Nat.Coprime 2 3).pow a (a - 1)
  have h2a_dvd : 2 ^ a ∣ (x0 + 1) := hcop.dvd_of_dvd_mul_left ⟨q', h2a_q'.symm⟩
  set q0 := (x0 + 1) / 2 ^ a
  have hq0_eq : x0 + 1 = 2 ^ a * q0 := (Nat.mul_div_cancel' h2a_dvd).symm
  have hq'_rel : q' = 3 ^ (a - 1) * q0 := by
    have : 2 ^ a * q' = 2 ^ a * (3 ^ (a - 1) * q0) := by rw [h2a_q', hq0_eq]; ring
    exact Nat.mul_left_cancel (by positivity) this
  have hq0_odd : q0 % 2 = 1 := by
    by_contra hne
    have hq0_ev : q0 % 2 = 0 := by omega
    rw [hq'_rel, Nat.mul_mod, hq0_ev] at hq'_odd; omega
  have hxe_step : xe * 2 ^ (a + d) = 3 ^ a * x0 + (3 ^ a - 2 ^ a) := by
    have hstep1 : xe * 2 ^ (d + 1) = 3 * (2 * q' - 1) + 1 := by
      rw [← hv_eq]; dsimp only [xe]; rw [hstep_p]; omega
    have hq'1 : 1 ≤ q' := by omega
    have hstep2 : xe * 2 ^ (d + 1) = 2 * (3 * q' - 1) := by omega
    have hstep3 : xe * 2 ^ d = 3 * q' - 1 := by
      have : xe * 2 ^ (d + 1) = 2 * (xe * 2 ^ d) := by rw [pow_succ]; ring
      rw [this] at hstep2; omega
    have h3q' : 3 * q' = 3 ^ a * q0 := by
      rw [hq'_rel]
      conv_rhs => rw [show a = (a - 1) + 1 by omega, pow_succ]
      ring
    rw [h3q'] at hstep3
    have hmul2a : 2 ^ a * (xe * 2 ^ d) = 2 ^ a * (3 ^ a * q0 - 1) := congrArg (2 ^ a * ·) hstep3
    have hL : 2 ^ a * (xe * 2 ^ d) = xe * 2 ^ (a + d) := by rw [pow_add]; ring
    have hle : 2 ^ a ≤ 3 ^ a := le_of_lt (two_pow_lt_three_pow_w28 ha)
    have hq0_pos : 1 ≤ 3 ^ a * q0 := by
      have h31 : 1 ≤ 3 ^ a := Nat.one_le_pow _ _ (by decide)
      have hq1 : 1 ≤ q0 := by
        rcases Nat.eq_zero_or_pos q0 with h0 | hp
        · rw [h0] at hq0_odd; norm_num at hq0_odd
        · exact hp
      exact Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by omega))
    have hR : 2 ^ a * (3 ^ a * q0 - 1) = 3 ^ a * x0 + (3 ^ a - 2 ^ a) := by
      have h1 : 2 ^ a * (3 ^ a * q0 - 1) + 2 ^ a = 3 ^ a * (2 ^ a * q0) := by
        rw [Nat.mul_sub_left_distrib, mul_one, Nat.sub_add_cancel]
        · ring
        · exact Nat.le_mul_of_pos_right _ (by omega)
      rw [← hq0_eq] at h1
      have h2 : 3 ^ a * (x0 + 1) = 3 ^ a * x0 + 3 ^ a := by ring
      omega
    rw [← hL, hmul2a, hR]
  exact ⟨h2a_dvd, hq0_odd, hxe_step⟩

/-- Split a non-empty list of valuations `vs` ending with `v ≥ 2` into blocks `(startOff, a, d)`. -/
private def splitBlocksAuxW28 (startOff accA : ℕ) : List ℕ → List (ℕ × ℕ × ℕ)
  | [] => []
  | v :: rest =>
      if v ≤ 1 then
        splitBlocksAuxW28 startOff (accA + 1) rest
      else
        (startOff, accA + 1, v - 1) :: splitBlocksAuxW28 (startOff + accA + 1) 0 rest

private lemma splitBlocksAux_spec_w28 (l : List ℕ) (startOff accA : ℕ)
    (hpos : ∀ v ∈ l, 1 ≤ v) (hlast : ∀ h : l ≠ [], 2 ≤ l.getLast h) :
    let bl := splitBlocksAuxW28 startOff accA l
    (l ≠ [] → 1 ≤ bl.length) ∧
    (bl.map (fun b => b.2.1)).sum = (if l = [] then 0 else accA + l.length) ∧
    (bl.map (fun b => b.2.2)).sum = (l.map (fun v => v - 1)).sum ∧
    (∀ b ∈ bl, 1 ≤ b.2.1 ∧ 1 ≤ b.2.2) ∧
    (∀ idx (hidx : idx < bl.length),
      (idx = 0 → bl[idx].1 = startOff) ∧
      (∀ (hidx1 : idx + 1 < bl.length), bl[idx + 1].1 = bl[idx].1 + bl[idx].2.1) ∧
      (idx + 1 = bl.length → bl[idx].1 + bl[idx].2.1 = startOff + accA + l.length)) ∧
    (∀ b ∈ bl,
      (∀ t < b.2.1 - 1, startOff + accA ≤ b.1 + t →
        ∃ (ht : b.1 + t - (startOff + accA) < l.length), l[b.1 + t - (startOff + accA)] = 1) ∧
      (∃ (hp : b.1 + (b.2.1 - 1) - (startOff + accA) < l.length),
        startOff + accA ≤ b.1 + (b.2.1 - 1) ∧
        l[b.1 + (b.2.1 - 1) - (startOff + accA)] = b.2.2 + 1)) := by
  induction l generalizing startOff accA with
  | nil =>
    simp [splitBlocksAuxW28]
  | cons v rest ih =>
    have hv1 : 1 ≤ v := hpos v (List.mem_cons_self ..)
    have hrest_pos : ∀ w ∈ rest, 1 ≤ w := fun w hw => hpos w (List.mem_cons_of_mem v hw)
    have hcons_get : ∀ (i k : ℕ) (hi : i < (v :: rest).length) (hk : k < rest.length),
        i = k + 1 → (v :: rest)[i]'hi = rest[k]'hk := by
      intro i k hi hk heq; subst heq; rfl
    by_cases hv_le1 : v ≤ 1
    · have hv_eq1 : v = 1 := by omega
      have hrest_ne : rest ≠ [] := by
        intro hemp; subst hemp
        have := hlast (List.cons_ne_nil v []); simp at this; omega
      have hrest_last : ∀ h : rest ≠ [], 2 ≤ rest.getLast h := by
        intro hne
        have hgl : (v :: rest).getLast (List.cons_ne_nil v rest) = rest.getLast hne :=
          List.getLast_cons hne
        rw [← hgl]; exact hlast (List.cons_ne_nil v rest)
      have hih := ih startOff (accA + 1) hrest_pos hrest_last
      have hbl_eq : splitBlocksAuxW28 startOff accA (v :: rest) =
          splitBlocksAuxW28 startOff (accA + 1) rest := by simp [splitBlocksAuxW28, hv_le1]
      rw [hbl_eq]
      refine ⟨fun _ => hih.1 hrest_ne, ?_, ?_, hih.2.2.2.1, ?_, ?_⟩
      · rw [hih.2.1]; simp [hrest_ne]; omega
      · rw [hih.2.2.1]; simp [hv_eq1]
      · intro idx hidx
        have hspec := hih.2.2.2.2.1 idx hidx
        refine ⟨hspec.1, hspec.2.1, fun hlast_i => ?_⟩
        rw [hspec.2.2 hlast_i]; simp; omega
      · intro b hb
        have hspec := hih.2.2.2.2.2 b hb
        refine ⟨fun t ht hge => ?_, ?_⟩
        · by_cases heq : b.1 + t = startOff + accA
          · refine ⟨by simp; omega, ?_⟩
            have h0 : b.1 + t - (startOff + accA) = 0 := by omega
            have hget0 : (v :: rest)[b.1 + t - (startOff + accA)]'(by simp; omega) =
                (v :: rest)[0]'(by simp) := by congr 1
            rw [hget0]; exact hv_eq1
          · obtain ⟨ht', hv'⟩ := hspec.1 t ht (by omega)
            refine ⟨by simp; omega, ?_⟩
            rw [hcons_get _ _ _ ht' (by omega)]
            exact hv'
        · obtain ⟨hp', hge', hval'⟩ := hspec.2
          refine ⟨by simp; omega, by omega, ?_⟩
          rw [hcons_get _ _ _ hp' (by omega)]
          exact hval'
    · have hv2 : 2 ≤ v := by omega
      have hbl_eq : splitBlocksAuxW28 startOff accA (v :: rest) =
          (startOff, accA + 1, v - 1) :: splitBlocksAuxW28 (startOff + accA + 1) 0 rest := by
        simp [splitBlocksAuxW28, hv_le1]
      rw [hbl_eq]
      have hrest_last : ∀ h : rest ≠ [], 2 ≤ rest.getLast h := by
        intro hne
        have hgl : (v :: rest).getLast (List.cons_ne_nil v rest) = rest.getLast hne :=
          List.getLast_cons hne
        rw [← hgl]; exact hlast (List.cons_ne_nil v rest)
      have hih := ih (startOff + accA + 1) 0 hrest_pos hrest_last
      refine ⟨fun _ => by simp, ?_, ?_, ?_, ?_, ?_⟩
      · by_cases hrest_e : rest = []
        · subst hrest_e; simp [splitBlocksAuxW28]
        · simp [hih.2.1, hrest_e]; omega
      · simp [hih.2.2.1]
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb'
        · dsimp only; exact ⟨by omega, by omega⟩
        · exact hih.2.2.2.1 b hb'
      · intro idx hidx
        cases idx with
        | zero =>
          refine ⟨fun _ => rfl, fun hidx1 => ?_, fun hlast_i => ?_⟩
          · have h0lt : 0 < (splitBlocksAuxW28 (startOff + accA + 1) 0 rest).length := by
              simp only [List.length_cons] at hidx1; omega
            have h0 := (hih.2.2.2.2.1 0 h0lt).1 rfl
            change (splitBlocksAuxW28 (startOff + accA + 1) 0 rest)[0].1 = startOff + (accA + 1)
            rw [h0]; omega
          · have hlen0 : (splitBlocksAuxW28 (startOff + accA + 1) 0 rest).length = 0 := by
              simp only [List.length_cons] at hlast_i; omega
            have hrest_e : rest = [] := by
              by_contra hne; have := hih.1 hne; omega
            subst hrest_e; simp; omega
        | succ idx' =>
          have hidx' : idx' < (splitBlocksAuxW28 (startOff + accA + 1) 0 rest).length := by
            simp only [List.length_cons] at hidx; omega
          have hspec := hih.2.2.2.2.1 idx' hidx'
          refine ⟨fun h => absurd h (Nat.succ_ne_zero idx'), fun hidx1 => ?_, fun hlast_i => ?_⟩
          · have hidx1' : idx' + 1 < (splitBlocksAuxW28 (startOff + accA + 1) 0 rest).length := by
              simp only [List.length_cons] at hidx1; omega
            exact hspec.2.1 hidx1'
          · have hlast' : idx' + 1 = (splitBlocksAuxW28 (startOff + accA + 1) 0 rest).length := by
              simp only [List.length_cons] at hlast_i; omega
            have h2 := hspec.2.2 hlast'
            change (splitBlocksAuxW28 (startOff + accA + 1) 0 rest)[idx'].1 +
              (splitBlocksAuxW28 (startOff + accA + 1) 0 rest)[idx'].2.1 =
              startOff + accA + (v :: rest).length
            simp only [List.length_cons]; omega
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb'
        · dsimp only
          refine ⟨fun t ht hge => by omega, ?_⟩
          refine ⟨by simp, by omega, ?_⟩
          have h0 : startOff + (accA + 1 - 1) - (startOff + accA) = 0 := by omega
          have hget0 : (v :: rest)[startOff + (accA + 1 - 1) - (startOff + accA)]'(by simp) =
              (v :: rest)[0]'(by simp) := by congr 1
          rw [hget0]; simp; omega
        · have hspec := hih.2.2.2.2.2 b hb'
          refine ⟨fun t ht hge => ?_, ?_⟩
          · have hb_ge : startOff + accA + 1 ≤ b.1 := by
              obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hb'
              have hmono : ∀ k (hk : k < (splitBlocksAuxW28 (startOff + accA + 1) 0 rest).length),
                  startOff + accA + 1 ≤ (splitBlocksAuxW28 (startOff + accA + 1) 0 rest)[k].1 := by
                intro k
                induction k with
                | zero => intro hk; rw [(hih.2.2.2.2.1 0 hk).1 rfl]
                | succ k ihk =>
                  intro hk
                  have hk' : k < (splitBlocksAuxW28 (startOff + accA + 1) 0 rest).length := by omega
                  have hstep := (hih.2.2.2.2.1 k hk').2.1 hk
                  have := ihk hk'; omega
              exact hmono idx hidx
            obtain ⟨ht', hv'⟩ := hspec.1 t ht (by omega)
            refine ⟨by simp; omega, ?_⟩
            rw [hcons_get _ _ _ ht' (by omega)]
            exact hv'
          · obtain ⟨hp', hge', hval'⟩ := hspec.2
            refine ⟨by simp; omega, by omega, ?_⟩
            rw [hcons_get _ _ _ hp' (by omega)]
            exact hval'

/-- **HEADLINE THEOREM 5 — EXACT SYRACUSE-CYCLE-TO-`m`-CIRCUIT COLLAPSE BRIDGE (`∀ K ≥ 1`)**:
Every nontrivial `3x + 1` Syracuse cycle `sc` of odd length `K ≥ 1` collapses to an exact
`m`-circuit `c` (`1 ≤ m ≤ K`) with `∑ c.a = K`, `∑ c.d = ∑ (sc.v i - 1) = S - K`, and
every valley `c.x j` belonging to `sc.x`! -/
theorem universal_syracuse_cycle_to_mcircuit_collapse {K : ℕ} (sc : SyracuseCycleW28 K) :
    ∃ (m : ℕ) (c : MCircuitW28 m),
      1 ≤ m ∧ m ≤ K ∧
      circuitSumAW28 c = K ∧
      circuitSumDW28 c = ∑ i : Fin K, (sc.v i - 1) ∧
      ∀ j : Fin m, ∃ i : Fin K, c.x j = sc.x i := by
  obtain ⟨i₀, hi₀⟩ := syracuse_exists_drop_ge2_w28 sc
  -- Rotate sc so that index K - 1 is i₀ (so v'(K - 1) ≥ 2!)
  set rot : ℕ := (i₀.1 + 1) % K
  let idxRot : Fin K → Fin K := fun i => ⟨(rot + i.1) % K, Nat.mod_lt _ (by have := sc.hK; omega)⟩
  let sc' : SyracuseCycleW28 K :=
    { hK := sc.hK
      x := fun i => sc.x (idxRot i)
      v := fun i => sc.v (idxRot i)
      hx_ge3 := fun i => sc.hx_ge3 (idxRot i)
      hx_odd := fun i => sc.hx_odd (idxRot i)
      hv_pos := fun i => sc.hv_pos (idxRot i)
      hstep := fun i => by
        have h := sc.hstep (idxRot i)
        have hidx : (⟨((idxRot i).1 + 1) % K, Nat.mod_lt _ (by have := sc.hK; omega)⟩ : Fin K) =
            idxRot ⟨(i.1 + 1) % K, Nat.mod_lt _ (by have := sc.hK; omega)⟩ := by
          apply Fin.ext; dsimp only [idxRot]
          rw [Nat.mod_add_mod, add_assoc, Nat.add_mod_mod]
        rwa [hidx] at h }
  have hlast_v : 2 ≤ sc'.v ⟨K - 1, by have := sc.hK; omega⟩ := by
    have hidx : idxRot ⟨K - 1, by have := sc.hK; omega⟩ = i₀ := by
      apply Fin.ext; dsimp only [idxRot, rot]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show i₀.1 + 1 + (K - 1) = i₀.1 + K by have := sc.hK; omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i₀.2]
    dsimp only [sc']; rw [hidx]; exact hi₀
  set l : List ℕ := List.ofFn sc'.v
  have hl_len : l.length = K := List.length_ofFn
  have hl_ne : l ≠ [] := by intro h; rw [h] at hl_len; simp at hl_len; have := sc.hK; omega
  have hl_pos : ∀ v ∈ l, 1 ≤ v := by
    intro v hv; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    dsimp only [l]; simp [sc'.hv_pos]
  have hl_last : ∀ h : l ≠ [], 2 ≤ l.getLast h := by
    intro hne
    rw [List.getLast_eq_getElem]
    have hpos_len : 0 < l.length := List.length_pos_of_ne_nil hne
    have h1 : l[l.length - 1]'(by omega) = sc'.v ⟨l.length - 1, by rw [hl_len]; omega⟩ := by
      dsimp only [l]; simp
    rw [h1]
    have h2 : (⟨l.length - 1, by rw [hl_len]; omega⟩ : Fin K) = ⟨K - 1, by have := sc.hK; omega⟩ := by
      apply Fin.ext; dsimp only; omega
    rw [h2]; exact hlast_v
  set bl := splitBlocksAuxW28 0 0 l
  have hspec := splitBlocksAux_spec_w28 l 0 0 hl_pos hl_last
  set m := bl.length
  have hm1 : 1 ≤ m := hspec.1 hl_ne
  have hsumA_list : (bl.map (fun b => b.2.1)).sum = K := by
    rw [hspec.2.1]; simp [hl_ne, hl_len]
  have hsumD_list : (bl.map (fun b => b.2.2)).sum = ∑ i : Fin K, (sc.v i - 1) := by
    rw [hspec.2.2.1]
    have h1 : (l.map (fun v => v - 1)).sum = ∑ i : Fin K, (sc'.v i - 1) := by
      dsimp only [l]
      rw [List.map_ofFn, List.sum_ofFn]
      rfl
    rw [h1]
    have hbij : Function.Bijective idxRot := by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
      intro u v huv
      have hval : (rot + u.1) % K = (rot + v.1) % K := congrArg Fin.val huv
      have hrot_lt : rot < K := Nat.mod_lt _ (by have := sc.hK; omega)
      have hu : (rot + u.1) % K = if rot + u.1 < K then rot + u.1 else rot + u.1 - K := by
        split_ifs with h
        · exact Nat.mod_eq_of_lt h
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by have := u.2; omega)]
      have hv : (rot + v.1) % K = if rot + v.1 < K then rot + v.1 else rot + v.1 - K := by
        split_ifs with h
        · exact Nat.mod_eq_of_lt h
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by have := v.2; omega)]
      apply Fin.ext
      rw [hu, hv] at hval
      split_ifs at hval <;> omega
    exact Fintype.sum_bijective idxRot hbij _ _ (fun _ => rfl)
  -- Helper: each block j satisfies syracuse_run_ones_collapse_w28!
  have hblk_valid : ∀ j : Fin m,
      let b := bl[j.1]'j.2
      1 ≤ b.2.1 ∧ 1 ≤ b.2.2 ∧
      (b.1 + b.2.1) % K = (bl[(j.1 + 1) % m]'(Nat.mod_lt _ (by omega))).1 % K ∧
      (∀ t < b.2.1 - 1, sc'.v ⟨(b.1 + t) % K, Nat.mod_lt _ (by have := sc.hK; omega)⟩ = 1) ∧
      sc'.v ⟨(b.1 + (b.2.1 - 1)) % K, Nat.mod_lt _ (by have := sc.hK; omega)⟩ = b.2.2 + 1 := by
    intro j b
    have hmem : b ∈ bl := List.getElem_mem j.2
    have hpos_b := hspec.2.2.2.1 b hmem
    have hidx_b := hspec.2.2.2.2.1 j.1 j.2
    have hval_b := hspec.2.2.2.2.2 b hmem
    have hstart_next : (b.1 + b.2.1) % K = (bl[(j.1 + 1) % m]'(Nat.mod_lt _ (by omega))).1 % K := by
      by_cases hlt : j.1 + 1 < m
      · have heq := hidx_b.2.1 hlt
        have hm_mod : (j.1 + 1) % m = j.1 + 1 := Nat.mod_eq_of_lt hlt
        simp only [hm_mod]; rw [heq]
      · have hlast_j : j.1 + 1 = m := by have := j.2; omega
        have heq := hidx_b.2.2 hlast_j
        have h0lt : 0 < bl.length := by dsimp only [m] at hm1; omega
        have h0 : bl[0].1 = 0 := (hspec.2.2.2.2.1 0 h0lt).1 rfl
        have hm_mod : (j.1 + 1) % m = 0 := by rw [hlast_j, Nat.mod_self]
        simp only [hm_mod]
        rw [h0, heq, zero_add, zero_add, hl_len, Nat.mod_self, Nat.zero_mod]
    refine ⟨hpos_b.1, hpos_b.2, hstart_next, ?_, ?_⟩
    · intro t ht
      obtain ⟨ht', hv'⟩ := hval_b.1 t ht (by omega)
      have hltK : b.1 + t < K := by omega
      have h1 : l[b.1 + t]'ht' = sc'.v ⟨b.1 + t, hltK⟩ := by dsimp only [l]; simp
      have h2 : (⟨(b.1 + t) % K, Nat.mod_lt _ (by have := sc.hK; omega)⟩ : Fin K) =
          ⟨b.1 + t, hltK⟩ := by apply Fin.ext; exact Nat.mod_eq_of_lt hltK
      rw [h2, ← h1]; simpa using hv'
    · obtain ⟨hp', _, hv'⟩ := hval_b.2
      have hltK : b.1 + (b.2.1 - 1) < K := by omega
      have h1 : l[b.1 + (b.2.1 - 1)]'hp' = sc'.v ⟨b.1 + (b.2.1 - 1), hltK⟩ := by dsimp only [l]; simp
      have h2 : (⟨(b.1 + (b.2.1 - 1)) % K, Nat.mod_lt _ (by have := sc.hK; omega)⟩ : Fin K) =
          ⟨b.1 + (b.2.1 - 1), hltK⟩ := by apply Fin.ext; exact Nat.mod_eq_of_lt hltK
      rw [h2, ← h1]; simpa using hv'
  -- Assemble the MCircuitW28 m!
  let c : MCircuitW28 m :=
    { hm := hm1
      a := fun j => (bl[j.1]'j.2).2.1
      d := fun j => (bl[j.1]'j.2).2.2
      x := fun j => sc'.x ⟨(bl[j.1]'j.2).1 % K, Nat.mod_lt _ (by have := sc.hK; omega)⟩
      ha_pos := fun j => (hblk_valid j).1
      hd_pos := fun j => (hblk_valid j).2.1
      hx_ge3 := fun j => sc'.hx_ge3 _
      hx_odd := fun j => sc'.hx_odd _
      hx_dvd := fun j => by
        have hv := hblk_valid j
        have hcol := syracuse_run_ones_collapse_w28 sc' (bl[j.1]'j.2).1 (bl[j.1]'j.2).2.1
          hv.1 hv.2.2.2.1 (by rw [hv.2.2.2.2]; omega)
        exact hcol.1
      hx_quot_odd := fun j => by
        have hv := hblk_valid j
        have hcol := syracuse_run_ones_collapse_w28 sc' (bl[j.1]'j.2).1 (bl[j.1]'j.2).2.1
          hv.1 hv.2.2.2.1 (by rw [hv.2.2.2.2]; omega)
        exact hcol.2.1
      hstep := fun j => by
        have hv := hblk_valid j
        have hcol := syracuse_run_ones_collapse_w28 sc' (bl[j.1]'j.2).1 (bl[j.1]'j.2).2.1
          hv.1 hv.2.2.2.1 (by rw [hv.2.2.2.2]; omega)
        have hd_eq : sc'.v ⟨((bl[j.1]'j.2).1 + ((bl[j.1]'j.2).2.1 - 1)) % K,
            Nat.mod_lt _ (by have := sc.hK; omega)⟩ - 1 = (bl[j.1]'j.2).2.2 := by
          rw [hv.2.2.2.2]; omega
        have hidx_eq : (⟨((bl[j.1]'j.2).1 + (bl[j.1]'j.2).2.1) % K,
            Nat.mod_lt _ (by have := sc.hK; omega)⟩ : Fin K) =
            ⟨(bl[(j.1 + 1) % m]'(Nat.mod_lt _ (by omega))).1 % K,
            Nat.mod_lt _ (by have := sc.hK; omega)⟩ := by
          apply Fin.ext; exact hv.2.2.1
        have hstep_c := hcol.2.2
        rw [hd_eq, hidx_eq] at hstep_c
        exact hstep_c }
  have hsumA_c : circuitSumAW28 c = K := by
    dsimp only [circuitSumAW28, c]
    rw [← hsumA_list]
    have : ∑ j : Fin m, (bl[j.1]'j.2).2.1 = (List.ofFn (fun j : Fin m => (bl[j.1]'j.2).2.1)).sum :=
      (List.sum_ofFn).symm
    rw [this]; congr 1
    apply List.ext_getElem (by simp [m])
    intro i hi1 hi2; simp
  have hsumD_c : circuitSumDW28 c = ∑ i : Fin K, (sc.v i - 1) := by
    dsimp only [circuitSumDW28, c]
    rw [← hsumD_list]
    have : ∑ j : Fin m, (bl[j.1]'j.2).2.2 = (List.ofFn (fun j : Fin m => (bl[j.1]'j.2).2.2)).sum :=
      (List.sum_ofFn).symm
    rw [this]; congr 1
    apply List.ext_getElem (by simp [m])
    intro i hi1 hi2; simp
  have hm_le_K : m ≤ K := by
    have : m = ∑ _ : Fin m, (1 : ℕ) := by simp
    rw [this, ← hsumA_c]
    exact Finset.sum_le_sum (fun j _ => c.ha_pos j)
  exact ⟨m, c, hm1, hm_le_K, hsumA_c, hsumD_c,
    fun j => ⟨idxRot ⟨(bl[j.1]'j.2).1 % K, Nat.mod_lt _ (by have := sc.hK; omega)⟩, rfl⟩⟩

-- ============================================================================
-- §5. Universal Zero-Census ALL-`m` (`∀ m ≥ 1`) Excess Lower Bound `∑ d_j ≥ 8`,
--     ALL-Syracuse-Cycle `S - K ≥ 8`, `2`-Circuit `B ≥ 11`, & `1`-Circuit `d ≥ 31`
-- ============================================================================

/-- Forward modular `W`-accumulator for an `m`-circuit list `[(a_0, d_0), ..., (a_{m-1}, d_{m-1})]`. -/
private def stepWModFastW28 (D : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → ℕ
  | [], W, _ => W
  | (a, d) :: rest, W, p2 =>
      let p3 := 3 ^ a
      let c := (p3 - 2 ^ a) % D
      stepWModFastW28 D rest ((p3 * W + c * p2) % D) ((p2 * 2 ^ (a + d)) % D)

private lemma stepWModFast_circuit_zero_w28 {m : ℕ} (c : MCircuitW28 m) :
    let K := circuitSumAW28 c
    let B := circuitSumDW28 c
    let D := 2 ^ (K + B) - 3 ^ K
    stepWModFastW28 D (List.ofFn (fun j : Fin m => (c.a j, c.d j))) 0 (1 % D) = 0 := by
  intro K B D
  have hD_pos : 1 ≤ D := by have := circuit_three_pow_lt_two_pow_w28 c; dsimp only [D, K, B]; omega
  -- Prove exact invariant: after processing prefix k of l,
  -- (W, p2) = (W_k % D, 2^{S_k} % D) where c.x k * 2^{S_k} = 3^{A_k} * c.x 0 + W_k
  have hinv : ∀ k ≤ m, ∃ Wk : ℕ,
      c.x (shiftIdxW28 c.hm ⟨0, by have := c.hm; omega⟩ k) *
        2 ^ (∑ t ∈ Finset.range k, (c.a (shiftIdxW28 c.hm ⟨0, by have := c.hm; omega⟩ t) +
          c.d (shiftIdxW28 c.hm ⟨0, by have := c.hm; omega⟩ t))) =
      3 ^ (∑ t ∈ Finset.range k, c.a (shiftIdxW28 c.hm ⟨0, by have := c.hm; omega⟩ t)) *
        c.x ⟨0, by have := c.hm; omega⟩ + Wk ∧
      stepWModFastW28 D ((List.ofFn (fun j : Fin m => (c.a j, c.d j))).drop k)
        (Wk % D)
        ((2 ^ (∑ t ∈ Finset.range k, (c.a (shiftIdxW28 c.hm ⟨0, by have := c.hm; omega⟩ t) +
          c.d (shiftIdxW28 c.hm ⟨0, by have := c.hm; omega⟩ t)))) % D) =
      stepWModFastW28 D (List.ofFn (fun j : Fin m => (c.a j, c.d j))) 0 (1 % D) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨0, ?_, ?_⟩
      · simp [shiftIdx_zero_w28]
      · simp
    | succ k ih =>
      obtain ⟨Wk, hWk, hstep_eq⟩ := ih (by omega)
      set j0 : Fin m := ⟨0, by have := c.hm; omega⟩
      set jk : Fin m := shiftIdxW28 c.hm j0 k
      have hjk_eq : jk = ⟨k, by omega⟩ := by
        apply Fin.ext; dsimp only [jk, shiftIdxW28, j0]; rw [zero_add, Nat.mod_eq_of_lt (by omega)]
      set Sk := ∑ t ∈ Finset.range k, (c.a (shiftIdxW28 c.hm j0 t) + c.d (shiftIdxW28 c.hm j0 t))
      set Ak := ∑ t ∈ Finset.range k, c.a (shiftIdxW28 c.hm j0 t)
      set Wnext := 3 ^ (c.a jk) * Wk + (3 ^ (c.a jk) - 2 ^ (c.a jk)) * 2 ^ Sk
      have hS_succ : ∑ t ∈ Finset.range (k + 1),
          (c.a (shiftIdxW28 c.hm j0 t) + c.d (shiftIdxW28 c.hm j0 t)) =
          Sk + (c.a jk + c.d jk) := Finset.sum_range_succ _ k
      have hA_succ : ∑ t ∈ Finset.range (k + 1), c.a (shiftIdxW28 c.hm j0 t) = Ak + c.a jk :=
        Finset.sum_range_succ _ k
      refine ⟨Wnext, ?_, ?_⟩
      · rw [hS_succ, hA_succ]
        have hs : c.x (nextIdxW28 c.hm jk) * 2 ^ (c.a jk + c.d jk) =
            3 ^ (c.a jk) * c.x jk + (3 ^ (c.a jk) - 2 ^ (c.a jk)) := c.hstep jk
        rw [shiftIdx_succ_w28] at hs
        have hL : c.x (shiftIdxW28 c.hm j0 (k + 1)) * 2 ^ (Sk + (c.a jk + c.d jk)) =
            (c.x (shiftIdxW28 c.hm j0 (k + 1)) * 2 ^ (c.a jk + c.d jk)) * 2 ^ Sk := by
          rw [pow_add]; ring
        rw [hL, hs, add_mul]
        have h1 : 3 ^ (c.a jk) * c.x jk * 2 ^ Sk = 3 ^ (c.a jk) * (c.x jk * 2 ^ Sk) := by ring
        rw [h1, hWk, mul_add]
        have h2 : 3 ^ (c.a jk) * (3 ^ Ak * c.x j0) = 3 ^ (Ak + c.a jk) * c.x j0 := by
          rw [pow_add]; ring
        rw [h2, add_assoc]
      · rw [← hstep_eq, hS_succ]
        have hdrop : (List.ofFn (fun j : Fin m => (c.a j, c.d j))).drop k =
            (c.a jk, c.d jk) :: (List.ofFn (fun j : Fin m => (c.a j, c.d j))).drop (k + 1) := by
          have hklt : k < (List.ofFn (fun j : Fin m => (c.a j, c.d j))).length := by simp; omega
          rw [List.drop_eq_getElem_cons hklt]
          congr 1; simp [hjk_eq]
        rw [hdrop]
        dsimp only [stepWModFastW28]
        have hWmod : (3 ^ (c.a jk) * (Wk % D) + ((3 ^ (c.a jk) - 2 ^ (c.a jk)) % D) * (2 ^ Sk % D)) % D =
            Wnext % D := by
          dsimp only [Wnext]
          have h1 : (3 ^ (c.a jk) * (Wk % D)) % D = (3 ^ (c.a jk) * Wk) % D := by
            rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          have h2 : (((3 ^ (c.a jk) - 2 ^ (c.a jk)) % D) * (2 ^ Sk % D)) % D =
              ((3 ^ (c.a jk) - 2 ^ (c.a jk)) * 2 ^ Sk) % D := by
            rw [Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod]
          rw [Nat.add_mod, h1, h2, ← Nat.add_mod]
        have hp2mod : ((2 ^ Sk % D) * 2 ^ (c.a jk + c.d jk)) % D =
            (2 ^ (Sk + (c.a jk + c.d jk))) % D := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_add]
        rw [hWmod, hp2mod]
  obtain ⟨Wm, hWm, hstep_m⟩ := hinv m (le_refl m)
  rw [shiftIdx_m_w28] at hWm
  have hsumA : ∑ t ∈ Finset.range m, c.a (shiftIdxW28 c.hm ⟨0, by have := c.hm; omega⟩ t) = K :=
    sum_shiftIdx_w28 c.hm c.a _
  have hsumS : ∑ t ∈ Finset.range m,
      (c.a (shiftIdxW28 c.hm ⟨0, by have := c.hm; omega⟩ t) +
       c.d (shiftIdxW28 c.hm ⟨0, by have := c.hm; omega⟩ t)) = K + B := by
    rw [Finset.sum_add_distrib]
    rw [sum_shiftIdx_w28 c.hm c.a _, sum_shiftIdx_w28 c.hm c.d _]; rfl
  rw [hsumA, hsumS] at hWm
  have hWm_eq : Wm = c.x ⟨0, by have := c.hm; omega⟩ * D := by
    dsimp only [D]
    rw [Nat.mul_sub_left_distrib]
    have hlt : 3 ^ K < 2 ^ (K + B) := circuit_three_pow_lt_two_pow_w28 c
    have hle : c.x ⟨0, by have := c.hm; omega⟩ * 3 ^ K ≤ c.x ⟨0, by have := c.hm; omega⟩ * 2 ^ (K + B) :=
      Nat.mul_le_mul_left _ (le_of_lt hlt)
    have hcomm : 3 ^ K * c.x ⟨0, by have := c.hm; omega⟩ = c.x ⟨0, by have := c.hm; omega⟩ * 3 ^ K :=
      mul_comm _ _
    omega
  have hdrop_m : (List.ofFn (fun j : Fin m => (c.a j, c.d j))).drop m = [] := by
    rw [List.drop_eq_nil_iff]; simp
  rw [hdrop_m] at hstep_m
  dsimp only [stepWModFastW28] at hstep_m
  rw [← hstep_m, hWm_eq, Nat.mul_mod_left]

private lemma circuit_not_all_ones_w28 {m : ℕ} (c : MCircuitW28 m) :
    ¬(∀ j : Fin m, c.a j = 1 ∧ c.d j = 1) := by
  intro hall
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, by have := c.hm; omega⟩, Finset.mem_univ _⟩
  obtain ⟨j₀, _, hmin⟩ := Finset.exists_min_image Finset.univ c.x hne
  have hs : c.x (nextIdxW28 c.hm j₀) * 2 ^ (c.a j₀ + c.d j₀) =
      3 ^ (c.a j₀) * c.x j₀ + (3 ^ (c.a j₀) - 2 ^ (c.a j₀)) := c.hstep j₀
  obtain ⟨ha1, hd1⟩ := hall j₀
  rw [ha1, hd1] at hs
  have hge3 := c.hx_ge3 j₀
  have hle := hmin (nextIdxW28 c.hm j₀) (Finset.mem_univ _)
  omega

/-- Rotate an `m`-circuit so that index `0` achieves the maximum `d_j`. -/
private lemma circuit_rotate_max_d0_w28 {m : ℕ} (c : MCircuitW28 m) :
    ∃ c' : MCircuitW28 m,
      circuitSumAW28 c' = circuitSumAW28 c ∧
      circuitSumDW28 c' = circuitSumDW28 c ∧
      ∀ j : Fin m, c'.d j ≤ c'.d ⟨0, by have := c'.hm; omega⟩ := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, by have := c.hm; omega⟩, Finset.mem_univ _⟩
  obtain ⟨j₀, _, hmax⟩ := Finset.exists_max_image Finset.univ c.d hne
  let sh : Fin m → Fin m := fun j => shiftIdxW28 c.hm j₀ j.1
  let c' : MCircuitW28 m :=
    { hm := c.hm
      a := fun j => c.a (sh j)
      d := fun j => c.d (sh j)
      x := fun j => c.x (sh j)
      ha_pos := fun j => c.ha_pos (sh j)
      hd_pos := fun j => c.hd_pos (sh j)
      hx_ge3 := fun j => c.hx_ge3 (sh j)
      hx_odd := fun j => c.hx_odd (sh j)
      hx_dvd := fun j => c.hx_dvd (sh j)
      hx_quot_odd := fun j => c.hx_quot_odd (sh j)
      hstep := fun j => by
        have h := c.hstep (sh j)
        have hidx : (⟨((sh j).1 + 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ : Fin m) =
            sh ⟨(j.1 + 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ := by
          apply Fin.ext; dsimp only [sh, shiftIdxW28]
          rw [Nat.add_mod ((j₀.1 + j.1) % m) 1, Nat.mod_mod, ← Nat.add_mod, add_assoc]
          symm
          rw [Nat.add_mod j₀.1 ((j.1 + 1) % m), Nat.mod_mod, ← Nat.add_mod]
        rwa [hidx] at h }
  have hsumA : circuitSumAW28 c' = circuitSumAW28 c := by
    dsimp only [circuitSumAW28, c', sh]
    rw [Fin.sum_univ_eq_sum_range (fun r => c.a (shiftIdxW28 c.hm j₀ r)) m]
    exact sum_shiftIdx_w28 c.hm c.a j₀
  have hsumD : circuitSumDW28 c' = circuitSumDW28 c := by
    dsimp only [circuitSumDW28, c', sh]
    rw [Fin.sum_univ_eq_sum_range (fun r => c.d (shiftIdxW28 c.hm j₀ r)) m]
    exact sum_shiftIdx_w28 c.hm c.d j₀
  refine ⟨c', hsumA, hsumD, fun j => ?_⟩
  dsimp only [c', sh]
  have h0 : shiftIdxW28 c.hm j₀ 0 = j₀ := shiftIdx_zero_w28 c.hm j₀
  rw [h0]
  exact hmax (shiftIdxW28 c.hm j₀ j.1) (Finset.mem_univ _)

/-- Pure structural inner `d`-loop for canonical ALL-`m` excess verifier. -/
private def checkRemLoopDW28 (go : ℕ → ℕ → ℕ → ℕ → Bool → Bool)
    (D remK remB W p2 : ℕ) (allOne : Bool) (aVal : ℕ) : ℕ → Bool
  | 0 => true
  | d' + 1 =>
    let dVal := d' + 1
    go (remK - aVal) (remB - dVal) W ((p2 * 2 ^ (aVal + dVal)) % D)
      (allOne && (aVal == 1) && (dVal == 1)) &&
    checkRemLoopDW28 go D remK remB W p2 allOne aVal d'

/-- Pure structural inner `a`-loop for canonical ALL-`m` excess verifier. -/
private def checkRemLoopAW28 (go : ℕ → ℕ → ℕ → ℕ → Bool → Bool)
    (D maxD remK remB W p2 : ℕ) (allOne : Bool) : ℕ → Bool
  | 0 => true
  | a' + 1 =>
    let aVal := a' + 1
    let p3 := 3 ^ aVal
    let c := (p3 - 2 ^ aVal) % D
    let Wnext := (p3 * W + c * p2) % D
    let okA : Bool :=
      if aVal == remK then
        if remB ≤ maxD then
          go 0 0 Wnext ((p2 * 2 ^ (aVal + remB)) % D) (allOne && (aVal == 1) && (remB == 1))
        else true
      else
        checkRemLoopDW28 go D remK remB Wnext p2 allOne aVal (min maxD (remB - 1))
    okA && checkRemLoopAW28 go D maxD remK remB W p2 allOne a'

/-- Pure structural fuel-indexed modular DFS verifier for ALL-`m` excess `B` (`0`-census!). -/
private def checkRemFuelW28 (D maxD : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool → Bool
  | 0, remK, remB, W, _, allOne =>
      if remK == 0 && remB == 0 then (W != 0) || allOne else false
  | fuel + 1, remK, remB, W, p2, allOne =>
      if remK == 0 then
        if remB == 0 then (W != 0) || allOne else true
      else if remB == 0 then true
      else if remK * maxD < remB then true
      else
        checkRemLoopAW28 (checkRemFuelW28 D maxD fuel) D maxD remK remB W p2 allOne remK

private lemma checkRemLoopDW28_sound (go : ℕ → ℕ → ℕ → ℕ → Bool → Bool)
    (D remK remB W p2 : ℕ) (allOne : Bool) (aVal k : ℕ)
    (h : checkRemLoopDW28 go D remK remB W p2 allOne aVal k = true) :
    ∀ d, 1 ≤ d → d ≤ k →
      go (remK - aVal) (remB - d) W ((p2 * 2 ^ (aVal + d)) % D)
        (allOne && (aVal == 1) && (d == 1)) = true := by
  induction k with
  | zero => intro d hd1 hd0; omega
  | succ k' ih =>
    intro d hd1 hd_le
    simp only [checkRemLoopDW28, Bool.and_eq_true] at h
    by_cases heq : d = k' + 1
    · subst heq; exact h.1
    · exact ih h.2 d hd1 (by omega)

private lemma checkRemLoopAW28_sound (go : ℕ → ℕ → ℕ → ℕ → Bool → Bool)
    (D maxD remK remB W p2 : ℕ) (allOne : Bool) (n : ℕ)
    (h : checkRemLoopAW28 go D maxD remK remB W p2 allOne n = true) :
    ∀ a, 1 ≤ a → a ≤ n →
      (let p3 := 3 ^ a
       let c := (p3 - 2 ^ a) % D
       let Wnext := (p3 * W + c * p2) % D
       if a == remK then
         if remB ≤ maxD then
           go 0 0 Wnext ((p2 * 2 ^ (a + remB)) % D) (allOne && (a == 1) && (remB == 1))
         else true
       else
         checkRemLoopDW28 go D remK remB Wnext p2 allOne a (min maxD (remB - 1))) = true := by
  induction n with
  | zero => intro a ha1 ha0; omega
  | succ n' ih =>
    intro a ha1 ha_le
    simp only [checkRemLoopAW28, Bool.and_eq_true] at h
    by_cases heq : a = n' + 1
    · subst heq; exact h.1
    · exact ih h.2 a ha1 (by omega)

private lemma checkRemFuelW28_sound (D maxD fuel : ℕ) :
    ∀ (remK remB W p2 : ℕ) (allOne : Bool),
      remK ≤ fuel →
      checkRemFuelW28 D maxD fuel remK remB W p2 allOne = true →
      ∀ (l : List (ℕ × ℕ)),
        (l.map Prod.fst).sum = remK →
        (l.map Prod.snd).sum = remB →
        (∀ p ∈ l, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.2 ≤ maxD) →
        ¬(allOne = true ∧ l.all (fun p => (p.1 == 1) && (p.2 == 1)) = true) →
        stepWModFastW28 D l W p2 ≠ 0 := by
  induction fuel with
  | zero =>
    intro remK remB W p2 allOne hle hchk l hsumK hsumB hbounds hnotAll
    have hremK0 : remK = 0 := by omega
    subst hremK0
    have hl_nil : l = [] := by
      cases l with
      | nil => rfl
      | cons p rest =>
        have hp := (hbounds p (List.mem_cons_self ..)).1
        simp at hsumK; omega
    subst hl_nil
    simp at hsumB; subst hsumB
    simp [checkRemFuelW28] at hchk
    simp [stepWModFastW28]
    rcases hchk with hne | hall
    · exact hne
    · exfalso; exact hnotAll ⟨hall, rfl⟩
  | succ fuel ih =>
    intro remK remB W p2 allOne hle hchk l hsumK hsumB hbounds hnotAll
    cases remK with
    | zero =>
      have hl_nil : l = [] := by
        cases l with
        | nil => rfl
        | cons p rest =>
          have hp := (hbounds p (List.mem_cons_self ..)).1
          simp at hsumK; omega
      subst hl_nil
      simp at hsumB; subst hsumB
      simp [checkRemFuelW28] at hchk
      simp [stepWModFastW28]
      rcases hchk with hne | hall
      · exact hne
      · exfalso; exact hnotAll ⟨hall, rfl⟩
    | succ remK' =>
      have hremB_pos : 1 ≤ remB := by
        cases l with
        | nil => simp at hsumK
        | cons p rest =>
          have hp := (hbounds p (List.mem_cons_self ..)).2.1
          simp at hsumB; omega
      have hlen_le : l.length ≤ remK' + 1 := by
        have hgen : ∀ xs : List (ℕ × ℕ), (∀ p ∈ xs, 1 ≤ p.1) → xs.length ≤ (xs.map Prod.fst).sum := by
          intro xs
          induction xs with
          | nil => intro _; simp
          | cons p rest ihr =>
            intro hb
            simp only [List.length_cons, List.map_cons, List.sum_cons]
            have hp1 := hb p (List.mem_cons_self ..)
            have hih := ihr (fun q hq => hb q (List.mem_cons_of_mem p hq))
            omega
        rw [← hsumK]
        exact hgen l (fun p hp => (hbounds p hp).1)
      have hremB_le : remB ≤ (remK' + 1) * maxD := by
        have h1 : remB ≤ l.length * maxD := by
          rw [← hsumB]
          clear hchk hsumK hsumB hnotAll hlen_le hle
          induction l with
          | nil => simp
          | cons p rest ihr =>
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            have hp2 := (hbounds p (List.mem_cons_self ..)).2.2
            have hih := ihr (fun q hq => hbounds q (List.mem_cons_of_mem p hq))
            rw [Nat.add_mul, one_mul]; omega
        exact le_trans h1 (Nat.mul_le_mul_right maxD hlen_le)
      have hrb0 : (remB == 0) = false := by simp; omega
      have hnotlt : ¬((remK' + 1) * maxD < remB) := by omega
      simp only [checkRemFuelW28, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        beq_iff_eq, hrb0, Bool.false_eq_true, hnotlt] at hchk
      cases l with
      | nil => simp at hsumK
      | cons hd rest =>
        rcases hd with ⟨a0, d0⟩
        have hhd := hbounds (a0, d0) (List.mem_cons_self ..)
        have hrest_b : ∀ p ∈ rest, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.2 ≤ maxD :=
          fun p hp => hbounds p (List.mem_cons_of_mem _ hp)
        simp only [List.map_cons, List.sum_cons] at hsumK hsumB
        have ha0_le : a0 ≤ remK' + 1 := by omega
        have hokA := checkRemLoopAW28_sound (checkRemFuelW28 D maxD fuel) D maxD (remK' + 1)
          remB W p2 allOne (remK' + 1) hchk a0 hhd.1 ha0_le
        dsimp only [stepWModFastW28]
        set p3 := 3 ^ a0
        set c0 := (p3 - 2 ^ a0) % D
        set Wnext := (p3 * W + c0 * p2) % D
        set p2next := (p2 * 2 ^ (a0 + d0)) % D
        set allNext := allOne && (a0 == 1) && (d0 == 1)
        have hnotAll_next : ¬(allNext = true ∧ rest.all (fun p => (p.1 == 1) && (p.2 == 1)) = true) := by
          rintro ⟨h1, h2⟩
          apply hnotAll
          simp only [allNext, Bool.and_eq_true] at h1
          refine ⟨h1.1.1, ?_⟩
          simp [List.all_cons, h1.1.2, h1.2, h2]
        by_cases ha_eq : a0 = remK' + 1
        · have hrest_nil : rest = [] := by
            cases rest with
            | nil => rfl
            | cons q qr =>
              have hq1 := (hrest_b q (List.mem_cons_self ..)).1
              simp at hsumK; omega
          subst hrest_nil
          simp at hsumB
          have hd0_eq : d0 = remB := hsumB
          have hremB_le_max : remB ≤ maxD := by omega
          have hchk0 : checkRemFuelW28 D maxD fuel 0 0 Wnext p2next allNext = true := by
            simp only [ha_eq, beq_self_eq_true, ↓reduceIte, hremB_le_max] at hokA
            simpa [allNext, p2next, Wnext, p3, c0, hd0_eq, ha_eq] using hokA
          exact ih 0 0 Wnext p2next allNext (Nat.zero_le _) hchk0 [] rfl rfl
            (fun _ h => absurd h List.not_mem_nil) hnotAll_next
        · have hrest_ne : rest ≠ [] := by
            intro hemp; subst hemp; simp at hsumK; omega
          have hd0_le_sub : d0 ≤ remB - 1 := by
            cases rest with
            | nil => exact absurd rfl hrest_ne
            | cons q qr =>
              have hq2 := (hrest_b q (List.mem_cons_self ..)).2.1
              simp at hsumB; omega
          have hd0_le_hi : d0 ≤ min maxD (remB - 1) := le_min hhd.2.2 hd0_le_sub
          have ha_ne : (a0 == remK' + 1) = false := by simp; omega
          simp only [ha_ne, Bool.false_eq_true, ↓reduceIte] at hokA
          have hchk_next := checkRemLoopDW28_sound (checkRemFuelW28 D maxD fuel) D (remK' + 1)
            remB Wnext p2 allOne a0 (min maxD (remB - 1)) hokA d0 hhd.2.1 hd0_le_hi
          exact ih (remK' + 1 - a0) (remB - d0) Wnext p2next allNext (by omega) hchk_next
            rest (by omega) (by omega) hrest_b hnotAll_next

private def checkKBLoopD0W28 (K B D aVal W1 : ℕ) : ℕ → Bool
  | 0 => true
  | d0' + 1 =>
    let dVal := d0' + 1
    checkRemFuelW28 D dVal (K - aVal) (K - aVal) (B - dVal) W1 ((1 % D * 2 ^ (aVal + dVal)) % D)
      ((aVal == 1) && (dVal == 1)) &&
    checkKBLoopD0W28 K B D aVal W1 d0'

private def checkKBLoopA0W28 (K B D : ℕ) : ℕ → Bool
  | 0 => true
  | a0' + 1 =>
    let aVal := a0' + 1
    let p3 := 3 ^ aVal
    let W1 := (p3 - 2 ^ aVal) % D
    let okA0 : Bool :=
      if aVal == K then
        checkRemFuelW28 D B 0 0 0 W1 ((1 % D * 2 ^ (aVal + B)) % D) ((aVal == 1) && (B == 1))
      else
        checkKBLoopD0W28 K B D aVal W1 (B - 1)
    okA0 && checkKBLoopA0W28 K B D a0'

private def checkKBW28 (K B : ℕ) : Bool :=
  checkKBLoopA0W28 K B (2 ^ (K + B) - 3 ^ K) K

private def checkAllKLoopW28 (B : ℕ) : ℕ → Bool
  | 0 => true
  | K' + 1 => checkKBW28 (K' + 1) B && checkAllKLoopW28 B K'

private def checkAllKForBW28 (B Kmax : ℕ) : Bool :=
  checkAllKLoopW28 B Kmax

private lemma checkKBLoopD0W28_sound (K B D aVal W1 k : ℕ)
    (h : checkKBLoopD0W28 K B D aVal W1 k = true) :
    ∀ d, 1 ≤ d → d ≤ k →
      checkRemFuelW28 D d (K - aVal) (K - aVal) (B - d) W1 ((1 % D * 2 ^ (aVal + d)) % D)
        ((aVal == 1) && (d == 1)) = true := by
  induction k with
  | zero => intro d hd1 hd0; omega
  | succ k' ih =>
    intro d hd1 hd_le
    simp only [checkKBLoopD0W28, Bool.and_eq_true] at h
    by_cases heq : d = k' + 1
    · subst heq; exact h.1
    · exact ih h.2 d hd1 (by omega)

private lemma checkKBLoopA0W28_sound (K B D n : ℕ)
    (h : checkKBLoopA0W28 K B D n = true) :
    ∀ a, 1 ≤ a → a ≤ n →
      (let p3 := 3 ^ a
       let W1 := (p3 - 2 ^ a) % D
       if a == K then
         checkRemFuelW28 D B 0 0 0 W1 ((1 % D * 2 ^ (a + B)) % D) ((a == 1) && (B == 1))
       else
         checkKBLoopD0W28 K B D a W1 (B - 1)) = true := by
  induction n with
  | zero => intro a ha1 ha0; omega
  | succ n' ih =>
    intro a ha1 ha_le
    simp only [checkKBLoopA0W28, Bool.and_eq_true] at h
    by_cases heq : a = n' + 1
    · subst heq; exact h.1
    · exact ih h.2 a ha1 (by omega)

private lemma checkKBW28_sound (K B : ℕ) (_hK : 1 ≤ K) (_hB : 1 ≤ B)
    (hlt : 3 ^ K < 2 ^ (K + B)) (hchk : checkKBW28 K B = true) :
    ∀ {m : ℕ} (c : MCircuitW28 m),
      circuitSumAW28 c = K → circuitSumDW28 c = B →
      (∀ j : Fin m, c.d j ≤ c.d ⟨0, by have := c.hm; omega⟩) → False := by
  intro m c hsumA hsumD hmaxD
  set D := 2 ^ (K + B) - 3 ^ K
  have hzero := stepWModFast_circuit_zero_w28 c
  rw [hsumA, hsumD] at hzero
  set l := List.ofFn (fun j : Fin m => (c.a j, c.d j))
  have hl_ne : l ≠ [] := by
    intro hemp
    have : l.length = m := List.length_ofFn
    rw [hemp] at this; simp at this; have := c.hm; omega
  cases hl : l with
  | nil => exact hl_ne hl
  | cons hd rest =>
    rcases hd with ⟨a0, d0⟩
    have hget0 : (a0, d0) = (c.a ⟨0, by have := c.hm; omega⟩, c.d ⟨0, by have := c.hm; omega⟩) := by
      have h0lt : 0 < l.length := by dsimp only [l]; simp; exact c.hm
      have h1 : l[0]'h0lt = (c.a ⟨0, by have := c.hm; omega⟩, c.d ⟨0, by have := c.hm; omega⟩) := by
        dsimp only [l]; simp
      have h2 : l[0]'h0lt = (a0, d0) := by simp [hl]
      rw [← h2, h1]
    have ha0_eq : a0 = c.a ⟨0, by have := c.hm; omega⟩ := congrArg Prod.fst hget0
    have hd0_eq : d0 = c.d ⟨0, by have := c.hm; omega⟩ := congrArg Prod.snd hget0
    have hsumK_l : a0 + (rest.map Prod.fst).sum = K := by
      have h1 : (l.map Prod.fst).sum = K := by
        dsimp only [l]; rw [List.map_ofFn, List.sum_ofFn]; exact hsumA
      rw [hl] at h1; simpa using h1
    have hsumB_l : d0 + (rest.map Prod.snd).sum = B := by
      have h1 : (l.map Prod.snd).sum = B := by
        dsimp only [l]; rw [List.map_ofFn, List.sum_ofFn]; exact hsumD
      rw [hl] at h1; simpa using h1
    have hrest_b : ∀ p ∈ rest, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.2 ≤ d0 := by
      intro p hp
      have hp_l : p ∈ l := by rw [hl]; exact List.mem_cons_of_mem _ hp
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp_l
      dsimp only [l]; simp only [List.getElem_ofFn]
      refine ⟨c.ha_pos _, c.hd_pos _, ?_⟩
      rw [hd0_eq]; exact hmaxD _
    have ha0_pos : 1 ≤ a0 := by rw [ha0_eq]; exact c.ha_pos _
    have hd0_pos : 1 ≤ d0 := by rw [hd0_eq]; exact c.hd_pos _
    have ha0_le : a0 ≤ K := by omega
    have hnotAll_l : ¬(((a0 == 1) && (d0 == 1)) = true ∧
        rest.all (fun p => (p.1 == 1) && (p.2 == 1)) = true) := by
      rintro ⟨h1, h2⟩
      apply circuit_not_all_ones_w28 c
      intro j
      have hj_mem : (c.a j, c.d j) ∈ l := by
        dsimp only [l]; exact List.mem_ofFn.mpr ⟨j, rfl⟩
      rw [hl] at hj_mem
      rcases List.mem_cons.mp hj_mem with heq | hmem
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at h1; exact h1
      · have := List.all_eq_true.mp h2 _ hmem
        simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this
    have hokA0 := checkKBLoopA0W28_sound K B D K hchk a0 ha0_pos ha0_le
    rw [hl] at hzero
    dsimp only [stepWModFastW28] at hzero
    have hW1_eq : (3 ^ a0 * 0 + (3 ^ a0 - 2 ^ a0) % D * (1 % D)) % D = (3 ^ a0 - 2 ^ a0) % D := by
      rw [mul_zero, zero_add, Nat.mul_mod, Nat.mod_mod, Nat.mod_mod]
      have hD_pos : 1 ≤ D := by omega
      by_cases hD1 : D = 1
      · rw [hD1]; simp [Nat.mod_one]
      · rw [Nat.mod_eq_of_lt (by omega : 1 < D), mul_one, Nat.mod_mod]
    rw [hW1_eq] at hzero
    by_cases ha_eq : a0 = K
    · have hrest_nil : rest = [] := by
        cases rest with
        | nil => rfl
        | cons q qr =>
          have hq1 := (hrest_b q (List.mem_cons_self ..)).1
          simp at hsumK_l; omega
      subst hrest_nil
      simp at hsumB_l
      have hchk0 : checkRemFuelW28 D B 0 0 0 ((3 ^ a0 - 2 ^ a0) % D) ((1 % D * 2 ^ (a0 + d0)) % D)
          ((a0 == 1) && (d0 == 1)) = true := by
        simp only [ha_eq, beq_self_eq_true, ↓reduceIte] at hokA0
        simpa [hsumB_l, ha_eq] using hokA0
      exact checkRemFuelW28_sound D B 0 0 0 _ _ _ (le_refl 0) hchk0 [] rfl rfl
        (fun _ h => absurd h List.not_mem_nil) hnotAll_l hzero
    · have hrest_ne : rest ≠ [] := by
        intro hemp; subst hemp; simp at hsumK_l; omega
      have hd0_le_sub : d0 ≤ B - 1 := by
        cases rest with
        | nil => exact absurd rfl hrest_ne
        | cons q qr =>
          have hq2 := (hrest_b q (List.mem_cons_self ..)).2.1
          simp at hsumB_l; omega
      have ha_ne : (a0 == K) = false := by simp; omega
      simp only [ha_ne, Bool.false_eq_true, ↓reduceIte] at hokA0
      have hchk_r := checkKBLoopD0W28_sound K B D a0 ((3 ^ a0 - 2 ^ a0) % D) (B - 1) hokA0
        d0 hd0_pos hd0_le_sub
      exact checkRemFuelW28_sound D d0 (K - a0) (K - a0) (B - d0) _ _ _ (le_refl _) hchk_r
        rest (by omega) (by omega) hrest_b hnotAll_l hzero

private lemma checkAllKLoopW28_sound (B n : ℕ) (h : checkAllKLoopW28 B n = true) :
    ∀ k, 1 ≤ k → k ≤ n → checkKBW28 k B = true := by
  induction n with
  | zero => intro k hk1 hk0; omega
  | succ n' ih =>
    intro k hk1 hk_le
    simp only [checkAllKLoopW28, Bool.and_eq_true] at h
    by_cases heq : k = n' + 1
    · subst heq; exact h.1
    · exact ih h.2 k hk1 (by omega)

private lemma checkAllKForBW28_sound (B Kmax : ℕ) (hB : 1 ≤ B)
    (hKbound : 2 ^ (Kmax + 1 + B) ≤ 3 ^ (Kmax + 1))
    (hchk : checkAllKForBW28 B Kmax = true) :
    ∀ {m : ℕ} (c : MCircuitW28 m), circuitSumDW28 c ≠ B := by
  intro m c hsumD
  obtain ⟨c', _, hD', hmaxD'⟩ := circuit_rotate_max_d0_w28 c
  rw [hsumD] at hD'
  set K := circuitSumAW28 c'
  have hK1 : 1 ≤ K := circuit_sumA_pos_w28 c'
  have hlt : 3 ^ K < 2 ^ (K + B) := by rw [← hD']; exact circuit_three_pow_lt_two_pow_w28 c'
  have hK_le : K ≤ Kmax := by
    by_contra hgt
    have hge : Kmax + 1 ≤ K := by omega
    have hmono : ∀ t, 2 ^ (Kmax + 1 + t + B) ≤ 3 ^ (Kmax + 1 + t) := by
      intro t
      induction t with
      | zero => simpa using hKbound
      | succ t ih =>
        calc 2 ^ (Kmax + 1 + (t + 1) + B) = 2 * 2 ^ (Kmax + 1 + t + B) := by
              rw [show Kmax + 1 + (t + 1) + B = (Kmax + 1 + t + B) + 1 by omega, pow_succ]; ring
          _ ≤ 2 * 3 ^ (Kmax + 1 + t) := Nat.mul_le_mul_left 2 ih
          _ ≤ 3 * 3 ^ (Kmax + 1 + t) := Nat.mul_le_mul_right _ (by decide)
          _ = 3 ^ (Kmax + 1 + (t + 1)) := by
              rw [show Kmax + 1 + (t + 1) = (Kmax + 1 + t) + 1 by omega, pow_succ]; ring
    have hbad := hmono (K - (Kmax + 1))
    rw [show Kmax + 1 + (K - (Kmax + 1)) = K by omega] at hbad
    omega
  exact checkKBW28_sound K B hK1 hB hlt (checkAllKLoopW28_sound B Kmax hchk K hK1 hK_le) c' rfl hD' hmaxD'

-- Seven instant (< 0.3s total!) kernel certificates covering ALL m ≥ 1 for B = 1..7!
private theorem cert_B1_w28 : checkAllKForBW28 1 1 = true := by decide
private theorem cert_B2_w28 : checkAllKForBW28 2 3 = true := by decide
private theorem cert_B3_w28 : checkAllKForBW28 3 5 = true := by decide
private theorem cert_B4_w28 : checkAllKForBW28 4 6 = true := by decide
private theorem cert_B5_w28 : checkAllKForBW28 5 8 = true := by decide
private theorem cert_B6_w28 : checkAllKForBW28 6 10 = true := by decide
private theorem cert_B7_w28 : checkAllKForBW28 7 11 = true := by decide

-- 2-circuit verifier for B = 8, 9, 10 (only ~1,400 tuples total!)
private def checkTwoCircuitBW28 (B Kmax : ℕ) : Bool :=
  let rec loopK (K : ℕ) : Bool :=
    match K with
    | 0 => true
    | K' + 1 =>
      let Kv := K' + 1
      let okK : Bool :=
        if Kv < 2 then true
        else
          let D := 2 ^ (Kv + B) - 3 ^ Kv
          let rec loopA0 (a0 : ℕ) : Bool :=
            match a0 with
            | 0 => true
            | a0' + 1 =>
              let av := a0' + 1
              let a1 := Kv - av
              let p3_0 := 3 ^ av
              let p3_1 := 3 ^ a1
              let c0 := p3_0 - 2 ^ av
              let c1 := p3_1 - 2 ^ a1
              let rec loopD0 (d0 : ℕ) : Bool :=
                match d0 with
                | 0 => true
                | d0' + 1 =>
                  let dv := d0' + 1
                  let W := p3_1 * c0 + c1 * 2 ^ (av + dv)
                  ((W % D != 0) || (av == 1 && dv == 1 && a1 == 1 && B - dv == 1)) && loopD0 d0'
              loopD0 (B - 1) && loopA0 a0'
          loopA0 (Kv - 1)
      okK && loopK K'
  loopK Kmax

private theorem cert_2circ_B8_w28 : checkTwoCircuitBW28 8 13 = true := by decide
private theorem cert_2circ_B9_w28 : checkTwoCircuitBW28 9 15 = true := by decide
private theorem cert_2circ_B10_w28 : checkTwoCircuitBW28 10 17 = true := by decide

private lemma checkTwoCircuitBW28_sound (B Kmax : ℕ) (hB2 : 2 ≤ B)
    (hKbound : 2 ^ (Kmax + 1 + B) ≤ 3 ^ (Kmax + 1))
    (hchk : checkTwoCircuitBW28 B Kmax = true) :
    ∀ c : MCircuitW28 2, c.d 0 + c.d 1 ≠ B := by
  intro c hsumB
  set K := c.a 0 + c.a 1
  have hsumA : circuitSumAW28 c = K := by dsimp only [circuitSumAW28]; simp [Fin.sum_univ_two, K]
  have hsumD : circuitSumDW28 c = B := by dsimp only [circuitSumDW28]; simp [Fin.sum_univ_two, hsumB]
  have ha0 : 1 ≤ c.a 0 := c.ha_pos 0
  have ha1 : 1 ≤ c.a 1 := c.ha_pos 1
  have hd0 : 1 ≤ c.d 0 := c.hd_pos 0
  have hd1 : 1 ≤ c.d 1 := c.hd_pos 1
  have hK2 : 2 ≤ K := by omega
  have hlt : 3 ^ K < 2 ^ (K + B) := by rw [← hsumA, ← hsumD]; exact circuit_three_pow_lt_two_pow_w28 c
  have hK_le : K ≤ Kmax := by
    by_contra hgt
    have hge : Kmax + 1 ≤ K := by omega
    have hmono : ∀ t, 2 ^ (Kmax + 1 + t + B) ≤ 3 ^ (Kmax + 1 + t) := by
      intro t
      induction t with
      | zero => simpa using hKbound
      | succ t ih =>
        calc 2 ^ (Kmax + 1 + (t + 1) + B) = 2 * 2 ^ (Kmax + 1 + t + B) := by
              rw [show Kmax + 1 + (t + 1) + B = (Kmax + 1 + t + B) + 1 by omega, pow_succ]; ring
          _ ≤ 2 * 3 ^ (Kmax + 1 + t) := Nat.mul_le_mul_left 2 ih
          _ ≤ 3 * 3 ^ (Kmax + 1 + t) := Nat.mul_le_mul_right _ (by decide)
          _ = 3 ^ (Kmax + 1 + (t + 1)) := by
              rw [show Kmax + 1 + (t + 1) = (Kmax + 1 + t) + 1 by omega, pow_succ]; ring
    have hbad := hmono (K - (Kmax + 1))
    rw [show Kmax + 1 + (K - (Kmax + 1)) = K by omega] at hbad
    omega
  -- Explicit 2-circuit W formula: x_0 * D = 3^{a1}(3^{a0} - 2^{a0}) + (3^{a1} - 2^{a1}) * 2^{a0 + d0}
  set D := 2 ^ (K + B) - 3 ^ K
  have hstep0 := c.hstep 0
  have hstep1 := c.hstep 1
  have hidx0 : (⟨(0 + 1) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 1 := rfl
  have hidx1 : (⟨(1 + 1) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 0 := rfl
  simp only [Fin.val_zero, Fin.val_one] at hstep0 hstep1
  change c.x 1 * 2 ^ (c.a 0 + c.d 0) = 3 ^ (c.a 0) * c.x 0 + (3 ^ (c.a 0) - 2 ^ (c.a 0)) at hstep0
  change c.x 0 * 2 ^ (c.a 1 + c.d 1) = 3 ^ (c.a 1) * c.x 1 + (3 ^ (c.a 1) - 2 ^ (c.a 1)) at hstep1
  have hW_eq : c.x 0 * D =
      3 ^ (c.a 1) * (3 ^ (c.a 0) - 2 ^ (c.a 0)) + (3 ^ (c.a 1) - 2 ^ (c.a 1)) * 2 ^ (c.a 0 + c.d 0) := by
    have hmul : c.x 0 * 2 ^ (K + B) =
        3 ^ K * c.x 0 + (3 ^ (c.a 1) * (3 ^ (c.a 0) - 2 ^ (c.a 0)) +
          (3 ^ (c.a 1) - 2 ^ (c.a 1)) * 2 ^ (c.a 0 + c.d 0)) := by
      have hexp : K + B = (c.a 1 + c.d 1) + (c.a 0 + c.d 0) := by omega
      rw [hexp, pow_add, ← mul_assoc, hstep1, add_mul]
      have h1 : 3 ^ (c.a 1) * c.x 1 * 2 ^ (c.a 0 + c.d 0) =
          3 ^ (c.a 1) * (c.x 1 * 2 ^ (c.a 0 + c.d 0)) := by ring
      rw [h1, hstep0, mul_add]
      have h2 : 3 ^ (c.a 1) * (3 ^ (c.a 0) * c.x 0) = 3 ^ K * c.x 0 := by
        rw [show K = c.a 1 + c.a 0 by omega, pow_add]; ring
      rw [h2]; ring
    dsimp only [D]
    rw [Nat.mul_sub_left_distrib]
    have hcomm : 3 ^ K * c.x 0 = c.x 0 * 3 ^ K := mul_comm _ _
    omega
  have hW_mod0 : (3 ^ (c.a 1) * (3 ^ (c.a 0) - 2 ^ (c.a 0)) +
      (3 ^ (c.a 1) - 2 ^ (c.a 1)) * 2 ^ (c.a 0 + c.d 0)) % D = 0 := by
    rw [← hW_eq, Nat.mul_mod_left]
  -- Extract from checkTwoCircuitBW28!
  have hloopK : ∀ n, checkTwoCircuitBW28.loopK B n = true →
      ∀ k, 2 ≤ k → k ≤ n →
      checkTwoCircuitBW28.loopK.loopA0 B (k - 1 + 1) (2 ^ (k - 1 + 1 + B) - 3 ^ (k - 1 + 1)) (k - 1 + 1 - 1) = true := by
    intro n hln
    induction n with
    | zero => intro k hk2 hk0; omega
    | succ n' ihn =>
      intro k hk2 hk_le
      unfold checkTwoCircuitBW28.loopK at hln
      simp only [Bool.and_eq_true] at hln
      by_cases heq : k = n' + 1
      · subst heq
        have hlt2 : ¬(n' + 1 < 2) := by omega
        have h1 := hln.1
        simp only [hlt2, ↓reduceIte] at h1
        simpa using h1
      · exact ihn hln.2 k hk2 (by omega)
  have hA0 := hloopK Kmax hchk K hK2 hK_le
  have hKm1 : K - 1 + 1 = K := by omega
  rw [hKm1] at hA0
  have hloopA0 : ∀ n, checkTwoCircuitBW28.loopK.loopA0 B K D n = true →
      ∀ a, 1 ≤ a → a ≤ n →
      checkTwoCircuitBW28.loopK.loopA0.loopD0 B D a (K - a) (3 ^ (K - a))
        (3 ^ a - 2 ^ a) (3 ^ (K - a) - 2 ^ (K - a)) (B - 1) = true := by
    intro n hln
    induction n with
    | zero => intro a ha1 ha0; omega
    | succ n' ihn =>
      intro a ha1 ha_le
      unfold checkTwoCircuitBW28.loopK.loopA0 at hln
      simp only [Bool.and_eq_true] at hln
      by_cases heq : a = n' + 1
      · subst heq; exact hln.1
      · exact ihn hln.2 a ha1 (by omega)
  have hD0 := hloopA0 (K - 1) hA0 (c.a 0) ha0 (by omega)
  have hloopD0 : ∀ n, checkTwoCircuitBW28.loopK.loopA0.loopD0 B D (c.a 0) (K - c.a 0)
      (3 ^ (K - c.a 0)) (3 ^ (c.a 0) - 2 ^ (c.a 0)) (3 ^ (K - c.a 0) - 2 ^ (K - c.a 0)) n = true →
      ∀ d, 1 ≤ d → d ≤ n →
      (((3 ^ (K - c.a 0) * (3 ^ (c.a 0) - 2 ^ (c.a 0)) +
        (3 ^ (K - c.a 0) - 2 ^ (K - c.a 0)) * 2 ^ (c.a 0 + d)) % D != 0) ||
        (c.a 0 == 1 && d == 1 && K - c.a 0 == 1 && B - d == 1)) = true := by
    intro n hln
    induction n with
    | zero => intro d hd1 hd0; omega
    | succ n' ihn =>
      intro d hd1 hd_le
      unfold checkTwoCircuitBW28.loopK.loopA0.loopD0 at hln
      simp only [Bool.and_eq_true] at hln
      by_cases heq : d = n' + 1
      · subst heq; exact hln.1
      · exact ihn hln.2 d hd1 (by omega)
  have hfinal := hloopD0 (B - 1) hD0 (c.d 0) hd0 (by omega)
  have ha1_eq : K - c.a 0 = c.a 1 := by omega
  have hd1_eq : B - c.d 0 = c.d 1 := by omega
  rw [ha1_eq, hd1_eq, hW_mod0] at hfinal
  simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hfinal
  apply circuit_not_all_ones_w28 c
  intro j
  fin_cases j
  · exact ⟨hfinal.1.1.1, hfinal.1.1.2⟩
  · exact ⟨hfinal.1.2, hfinal.2⟩

-- 1-circuit verifier for d = 1..30 (only 780 checks, < 10ms!)
private def checkOneCircuitDle30W28 : Bool :=
  let rec loopD (d : ℕ) : Bool :=
    match d with
    | 0 => true
    | d' + 1 =>
      let dv := d' + 1
      let rec loopK (K : ℕ) : Bool :=
        match K with
        | 0 => true
        | K' + 1 =>
          let Kv := K' + 1
          let ok : Bool :=
            if 3 ^ Kv < 2 ^ (Kv + dv) then
              let D := 2 ^ (Kv + dv) - 3 ^ Kv
              (((2 ^ dv - 1) % D != 0) || (Kv == 1 && dv == 1))
            else true
          ok && loopK K'
      loopK (2 * dv) && loopD d'
  loopD 30

private theorem cert_1circ_d30_w28 : checkOneCircuitDle30W28 = true := by decide

private lemma one_circuit_d_ge_31_w28 (c : MCircuitW28 1) : 31 ≤ c.d 0 := by
  by_contra hlt
  set K := c.a 0
  set d := c.d 0
  have hd1 : 1 ≤ d := c.hd_pos 0
  have hd30 : d ≤ 30 := by omega
  have hK1 : 1 ≤ K := c.ha_pos 0
  have hsumA : circuitSumAW28 c = K := by dsimp only [circuitSumAW28]; simp [K]
  have hsumD : circuitSumDW28 c = d := by dsimp only [circuitSumDW28]; simp [d]
  have h3lt2 : 3 ^ K < 2 ^ (K + d) := by rw [← hsumA, ← hsumD]; exact circuit_three_pow_lt_two_pow_w28 c
  -- Elementary pure-ℕ upper bound K ≤ 2 * d (since 3^{2d} = 9^d > 8^d = 2^{3d}!)
  have hK_le_2d : K ≤ 2 * d := by
    by_contra hgt
    have hge : 2 * d + 1 ≤ K := by omega
    have hbase : 2 ^ (3 * d) ≤ 3 ^ (2 * d) := by
      have h1 : 2 ^ (3 * d) = 8 ^ d := by rw [pow_mul]; rfl
      have h2 : 3 ^ (2 * d) = 9 ^ d := by rw [pow_mul]; rfl
      rw [h1, h2]; exact Nat.pow_le_pow_left (by decide) d
    have hmono : ∀ t, 2 ^ (2 * d + t + d) ≤ 3 ^ (2 * d + t) := by
      intro t
      induction t with
      | zero => simpa [show 2 * d + d = 3 * d by omega] using hbase
      | succ t ih =>
        calc 2 ^ (2 * d + (t + 1) + d) = 2 * 2 ^ (2 * d + t + d) := by
              rw [show 2 * d + (t + 1) + d = (2 * d + t + d) + 1 by omega, pow_succ]; ring
          _ ≤ 2 * 3 ^ (2 * d + t) := Nat.mul_le_mul_left 2 ih
          _ ≤ 3 * 3 ^ (2 * d + t) := Nat.mul_le_mul_right _ (by decide)
          _ = 3 ^ (2 * d + (t + 1)) := by
              rw [show 2 * d + (t + 1) = (2 * d + t) + 1 by omega, pow_succ]; ring
    have hbad := hmono (K - 2 * d)
    rw [show 2 * d + (K - 2 * d) = K by omega] at hbad
    omega
  -- Steiner divisibility from circuit_Q_identity_w28 at m = 1!
  have hQ := circuit_Q_identity_w28 c 0
  rw [hsumA, hsumD] at hQ
  have hQ_eq : circuitQW28 c.hm c.a c.d 0 = 2 ^ d - 1 := by
    dsimp only [circuitQW28, shiftIdxW28]; simp [d]
  rw [hQ_eq] at hQ
  set D := 2 ^ (K + d) - 3 ^ K
  have hmod0 : (2 ^ d - 1) % D = 0 := by rw [← hQ, Nat.mul_mod_left]
  -- Extract from cert_1circ_d30_w28!
  have hloopD : ∀ n, checkOneCircuitDle30W28.loopD n = true →
      ∀ dv, 1 ≤ dv → dv ≤ n → checkOneCircuitDle30W28.loopD.loopK dv (2 * dv) = true := by
    intro n hln
    induction n with
    | zero => intro dv h1 h0; omega
    | succ n' ihn =>
      intro dv h1 hle
      unfold checkOneCircuitDle30W28.loopD at hln
      simp only [Bool.and_eq_true] at hln
      by_cases heq : dv = n' + 1
      · subst heq; exact hln.1
      · exact ihn hln.2 dv h1 (by omega)
  have hloopK : ∀ dv n, checkOneCircuitDle30W28.loopD.loopK dv n = true →
      ∀ Kv, 1 ≤ Kv → Kv ≤ n → 3 ^ Kv < 2 ^ (Kv + dv) →
      (((2 ^ dv - 1) % (2 ^ (Kv + dv) - 3 ^ Kv) != 0) || (Kv == 1 && dv == 1)) = true := by
    intro dv n hln
    induction n with
    | zero => intro Kv h1 h0 _; omega
    | succ n' ihn =>
      intro Kv h1 hle h32
      unfold checkOneCircuitDle30W28.loopD.loopK at hln
      simp only [Bool.and_eq_true] at hln
      by_cases heq : Kv = n' + 1
      · subst heq
        have h1 := hln.1
        simp only [h32, ↓reduceIte] at h1
        exact h1
      · exact ihn hln.2 Kv h1 (by omega) h32
  have hchk := hloopK d (2 * d) (hloopD 30 cert_1circ_d30_w28 d hd1 hd30) K hK1 hK_le_2d h3lt2
  rw [hmod0] at hchk
  simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hchk
  apply circuit_not_all_ones_w28 c
  intro j; fin_cases j; exact hchk

private lemma two_pow_sub_one_not_square_w28 {d : ℕ} (hd : 2 ≤ d) : ¬IsSquare (2 ^ d - 1) := by
  rintro ⟨r, hr⟩
  have h4 : 4 ∣ 2 ^ d := Nat.pow_dvd_pow 2 hd
  have hmod4 : (2 ^ d - 1) % 4 = 3 := by
    obtain ⟨k, hk⟩ := h4
    have hk1 : 1 ≤ k := by
      by_contra h0; have : k = 0 := by omega
      subst this; simp at hk
    have : 2 ^ d - 1 = 4 * (k - 1) + 3 := by omega
    rw [this, Nat.mul_add_mod]
  have hrmod : (r * r) % 4 = 0 ∨ (r * r) % 4 = 1 := by
    rw [Nat.mul_mod]
    have hlt : r % 4 < 4 := Nat.mod_lt r (by decide)
    interval_cases (r % 4) <;> decide
  rw [hr] at hmod4
  omega

private lemma two_pow_even_sub_one_not_prime_pow_w28 {d p r : ℕ} (hd : 4 ≤ d) (hev : Even d)
    (hp : p.Prime) (hr : 2 ≤ r) : 2 ^ d - 1 ≠ p ^ r := by
  intro heq
  obtain ⟨t, ht⟩ := hev
  have ht2 : 2 ≤ t := by omega
  have hfac : (2 ^ t - 1) * (2 ^ t + 1) = 2 ^ d - 1 := by
    have h1 : 1 ≤ 2 ^ t := Nat.one_le_pow _ _ (by decide)
    have h2 : 2 ^ t * 2 ^ t = 2 ^ d := by rw [← pow_add, ← ht]
    have h3 : (2 ^ t - 1) * (2 ^ t + 1) + 1 = 2 ^ t * 2 ^ t := by
      rw [Nat.mul_add, Nat.sub_mul, one_mul, mul_one]
      have : 2 ^ t ≤ 2 ^ t * 2 ^ t := Nat.le_mul_self _
      omega
    omega
  have hge3 : 3 ≤ 2 ^ t - 1 := by
    have : 4 ≤ 2 ^ t := calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) ht2
    omega
  have hdvd1 : (2 ^ t - 1) ∣ p ^ r := by rw [← heq, ← hfac]; exact dvd_mul_right _ _
  have hdvd2 : (2 ^ t + 1) ∣ p ^ r := by rw [← heq, ← hfac]; exact dvd_mul_left _ _
  -- Both factors are ≥ 3 and divide p^r, so p divides BOTH (2^t - 1) and (2^t + 1) ⇒ p ∣ 2!
  have hp1 : p ∣ (2 ^ t - 1) := by
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp hdvd1
    have hk1 : 1 ≤ k := by
      by_contra h0; have : k = 0 := by omega
      subst this; rw [pow_zero] at hk; omega
    rw [hk]; exact dvd_pow_self p (by omega)
  have hp2 : p ∣ (2 ^ t + 1) := by
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp hdvd2
    have hk1 : 1 ≤ k := by
      by_contra h0; have : k = 0 := by omega
      subst this; rw [pow_zero] at hk; omega
    rw [hk]; exact dvd_pow_self p (by omega)
  have hp_dvd2 : p ∣ 2 := by
    have hadd : (2 ^ t - 1) + 2 = 2 ^ t + 1 := by omega
    rw [← hadd] at hp2
    exact (Nat.dvd_add_right hp1).mp hp2
  have hp_eq2 : p = 2 := (Nat.dvd_prime Nat.prime_two).mp hp_dvd2 |>.resolve_left hp.ne_one
  have hodd : (2 ^ d - 1) % 2 = 1 := by
    have h2d : 2 ∣ 2 ^ d := dvd_pow_self 2 (by omega)
    obtain ⟨k, hk⟩ := h2d
    have hk1 : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0, mul_zero] at hk
      have : 0 < 2 ^ d := by positivity
      omega
    omega
  have hev_pr : (p ^ r) % 2 = 0 := by
    rw [hp_eq2]; exact Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
  rw [heq] at hodd; omega

/-- **HEADLINE THEOREM 6 — UNIVERSAL ZERO-CENSUS ALL-`m` (`∀ m ≥ 1`) EXCESS LOWER BOUND
`8 ≤ ∑ d_j`, ALL-SYRACUSE-CYCLE `8 ≤ ∑ (v_i - 1)`, `2`-CIRCUIT `11 ≤ d_0 + d_1`, &
`1`-CIRCUIT `31 ≤ d_0` + NON-SQUARE / NON-EVEN-PRIME-POWER RIGIDITY (`0` Baker, `0` Census!)**! -/
theorem universal_zero_census_all_m_excess_ge_eight_syracuse_two_circuit_eleven_and_one_circuit_thirty_one :
    -- (1) ALL-m (∀ m ≥ 1, ALL K ≥ 1): ∑ d_j ≥ 8!
    (∀ {m : ℕ} (c : MCircuitW28 m), 8 ≤ circuitSumDW28 c) ∧
    -- (2) Constant-drop minimum circuit count corollaries
    (∀ {m : ℕ} (c : MCircuitW28 m), (∀ j : Fin m, c.d j = 1) → 8 ≤ m) ∧
    (∀ {m : ℕ} (c : MCircuitW28 m), (∀ j : Fin m, c.d j = 2) → 4 ≤ m) ∧
    (∀ {m : ℕ} (c : MCircuitW28 m), (∀ j : Fin m, c.d j = 3) → 3 ≤ m) ∧
    -- (3) ALL-Syracuse-Cycle (∀ K ≥ 1): ∑ (v_i - 1) ≥ 8 (i.e. K + 8 ≤ ∑ v_i)!
    (∀ {K : ℕ} (sc : SyracuseCycleW28 K), 8 ≤ ∑ i : Fin K, (sc.v i - 1) ∧ K + 8 ≤ ∑ i : Fin K, sc.v i) ∧
    -- (4) 2-Circuit (m = 2, ALL K ≥ 2): d_0 + d_1 ≥ 11!
    (∀ c : MCircuitW28 2, 11 ≤ c.d 0 + c.d 1) ∧
    -- (5) 1-Circuit (m = 1, ALL K ≥ 2): d_0 ≥ 31 + non-square + non-even-prime-power!
    (∀ c : MCircuitW28 1,
      31 ≤ c.d 0 ∧
      ¬IsSquare (2 ^ (c.d 0) - 1) ∧
      (∀ p r : ℕ, p.Prime → 2 ≤ r → Even (c.d 0) → 2 ^ (c.d 0) - 1 ≠ p ^ r)) := by
  have hall_m : ∀ {m : ℕ} (c : MCircuitW28 m), 8 ≤ circuitSumDW28 c := by
    intro m c
    by_contra hlt
    have hpos : 1 ≤ circuitSumDW28 c := circuit_sumD_pos_w28 c
    have hcases : circuitSumDW28 c = 1 ∨ circuitSumDW28 c = 2 ∨ circuitSumDW28 c = 3 ∨
        circuitSumDW28 c = 4 ∨ circuitSumDW28 c = 5 ∨ circuitSumDW28 c = 6 ∨ circuitSumDW28 c = 7 := by
      omega
    rcases hcases with h | h | h | h | h | h | h
    · exact checkAllKForBW28_sound 1 1 (by decide) (by decide) cert_B1_w28 c h
    · exact checkAllKForBW28_sound 2 3 (by decide) (by decide) cert_B2_w28 c h
    · exact checkAllKForBW28_sound 3 5 (by decide) (by decide) cert_B3_w28 c h
    · exact checkAllKForBW28_sound 4 6 (by decide) (by decide) cert_B4_w28 c h
    · exact checkAllKForBW28_sound 5 8 (by decide) (by decide) cert_B5_w28 c h
    · exact checkAllKForBW28_sound 6 10 (by decide) (by decide) cert_B6_w28 c h
    · exact checkAllKForBW28_sound 7 11 (by decide) (by decide) cert_B7_w28 c h
  have hc1 : ∀ {m : ℕ} (c : MCircuitW28 m), (∀ j : Fin m, c.d j = 1) → 8 ≤ m := by
    intro m c hall
    have h8 := hall_m c
    have hsum : circuitSumDW28 c = m := by dsimp only [circuitSumDW28]; simp [hall]
    omega
  have hc2 : ∀ {m : ℕ} (c : MCircuitW28 m), (∀ j : Fin m, c.d j = 2) → 4 ≤ m := by
    intro m c hall
    have h8 := hall_m c
    have hsum : circuitSumDW28 c = 2 * m := by dsimp only [circuitSumDW28]; simp [hall, mul_comm]
    omega
  have hc3 : ∀ {m : ℕ} (c : MCircuitW28 m), (∀ j : Fin m, c.d j = 3) → 3 ≤ m := by
    intro m c hall
    have h8 := hall_m c
    have hsum : circuitSumDW28 c = 3 * m := by dsimp only [circuitSumDW28]; simp [hall, mul_comm]
    omega
  have hsyr : ∀ {K : ℕ} (sc : SyracuseCycleW28 K),
      8 ≤ ∑ i : Fin K, (sc.v i - 1) ∧ K + 8 ≤ ∑ i : Fin K, sc.v i := by
    intro K sc
    obtain ⟨m, c, _, _, _, hsumD, _⟩ := universal_syracuse_cycle_to_mcircuit_collapse sc
    have h8 : 8 ≤ ∑ i : Fin K, (sc.v i - 1) := by rw [← hsumD]; exact hall_m c
    have hsum_v : ∑ i : Fin K, sc.v i = K + ∑ i : Fin K, (sc.v i - 1) := by
      have h1 : ∀ i : Fin K, sc.v i = 1 + (sc.v i - 1) := fun i => by have := sc.hv_pos i; omega
      calc ∑ i : Fin K, sc.v i = ∑ i : Fin K, (1 + (sc.v i - 1)) :=
            Finset.sum_congr rfl (fun i _ => h1 i)
        _ = (∑ _ : Fin K, 1) + ∑ i : Fin K, (sc.v i - 1) := Finset.sum_add_distrib
        _ = K + ∑ i : Fin K, (sc.v i - 1) := by simp
    exact ⟨h8, by omega⟩
  have h2c : ∀ c : MCircuitW28 2, 11 ≤ c.d 0 + c.d 1 := by
    intro c
    have h8 : 8 ≤ c.d 0 + c.d 1 := by
      have := hall_m c; dsimp only [circuitSumDW28] at this; simpa [Fin.sum_univ_two] using this
    by_contra hlt
    have hcases : c.d 0 + c.d 1 = 8 ∨ c.d 0 + c.d 1 = 9 ∨ c.d 0 + c.d 1 = 10 := by omega
    rcases hcases with h | h | h
    · exact checkTwoCircuitBW28_sound 8 13 (by decide) (by decide) cert_2circ_B8_w28 c h
    · exact checkTwoCircuitBW28_sound 9 15 (by decide) (by decide) cert_2circ_B9_w28 c h
    · exact checkTwoCircuitBW28_sound 10 17 (by decide) (by decide) cert_2circ_B10_w28 c h
  have h1c : ∀ c : MCircuitW28 1,
      31 ≤ c.d 0 ∧
      ¬IsSquare (2 ^ (c.d 0) - 1) ∧
      (∀ p r : ℕ, p.Prime → 2 ≤ r → Even (c.d 0) → 2 ^ (c.d 0) - 1 ≠ p ^ r) := by
    intro c
    have hd31 := one_circuit_d_ge_31_w28 c
    exact ⟨hd31, two_pow_sub_one_not_square_w28 (by omega),
      fun p r hp hr hev => two_pow_even_sub_one_not_prime_pow_w28 (by omega) hev hp hr⟩
  exact ⟨hall_m, hc1, hc2, hc3, hsyr, h2c, h1c⟩

-- ============================================================================
-- §6. Mandatory Brutal Double Falsification (`3x - 1` + `> 1` `ℤ_{(2)}` for B=2..7
--     + Sharp Single-Step `p = 13, 19` Coupled `3`-Adic Counterexamples!)
-- ============================================================================

private lemma rat_frac_odd_w28 {p q : ℕ} (hq : 0 < q) (hcop : Nat.Coprime p q)
    (hp : p % 2 = 1) (hqo : q % 2 = 1) :
    (((p : ℚ) / (q : ℚ)).num % 2 = 1) ∧ (((p : ℚ) / (q : ℚ)).den % 2 = 1) := by
  set r : ℚ := (p : ℚ) / (q : ℚ)
  have hcross : r.num * (q : ℤ) = (p : ℤ) * (r.den : ℤ) := by
    have hrq : r * (q : ℚ) = (p : ℚ) := by dsimp only [r]; field_simp
    have h1 : (r.num : ℚ) / (r.den : ℚ) = r := Rat.num_div_den r
    have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    have h2 : (r.num : ℚ) * (q : ℚ) = (p : ℚ) * (r.den : ℚ) := by
      calc (r.num : ℚ) * (q : ℚ) = ((r.num : ℚ) / (r.den : ℚ)) * (q : ℚ) * (r.den : ℚ) := by field_simp
        _ = r * (q : ℚ) * (r.den : ℚ) := by rw [h1]
        _ = (p : ℚ) * (r.den : ℚ) := by rw [hrq]
    exact_mod_cast h2
  have hden_eq : r.den = q := by
    have hd1 : (r.den : ℤ) ∣ (q : ℤ) := by
      have hnn : 0 ≤ r.num := Rat.num_nonneg.mpr (by dsimp only [r]; positivity)
      have hna : (r.num.natAbs : ℤ) = r.num := Int.natAbs_of_nonneg hnn
      have hc : IsCoprime (r.den : ℤ) r.num := by rw [← hna]; exact r.reduced.symm.isCoprime
      exact hc.dvd_of_dvd_mul_left ⟨(p : ℤ), by linarith⟩
    have hd2 : (q : ℤ) ∣ (r.den : ℤ) :=
      hcop.symm.isCoprime.dvd_of_dvd_mul_left ⟨r.num, by linarith⟩
    exact Nat.dvd_antisymm (Int.ofNat_dvd.mp hd1) (Int.ofNat_dvd.mp hd2)
  have hnum_eq : r.num = (p : ℤ) := by
    rw [hden_eq] at hcross
    exact mul_right_cancel₀ (by omega : (q : ℤ) ≠ 0) hcross
  rw [hnum_eq, hden_eq]
  exact ⟨by omega, hqo⟩

/-- **HEADLINE THEOREM 7 — MANDATORY BRUTAL DOUBLE FALSIFICATION**:
1. **`3x - 1` `{5, 7}`**: Integral `1`-circuit with `B = 1 < 8` and `d = 1 < 31`!
2. **`3x - 1` `{17..91}`**: Integral `2`-circuit with `a = (4, 3), d = (1, 3), B = 4 < 8, 4 < 11`;
   tight `p = 5` non-persistence (`5 ∣ q_1, 4 ∤ 3, 5 ∤ q_0`), AND mod-16 violation
   (`q_1 = 5, a_1 = 3 ⇒ (5 * 3^3) % 16 = 7` with `d_1 = 3 ≠ 1`)!
3. **Six explicit `> 1` `ℤ_{(2)}` rational `m`-circuits hitting EVERY `B ∈ {2, 3, 4, 5, 6, 7}`**:
   - `B = 2` (`m = 1`): `19/5 > 3`
   - `B = 3` (`m = 1`): `211/13 > 16`
   - `B = 4` (`m = 2`): `1087/295 ↔ 889/295` (both `> 3`)
   - `B = 5` (`m = 3`): `2249/233 → 1745/233 → 1367/233` (all `> 5`)
   - `B = 6` (`m = 3`, constant `d_j = 2` with `m = 3 < 4`!!): `214709/6487 → 122801/6487 → 107465/6487`
   - `B = 7` (`m = 2`): `324059/84997 ↔ 377659/84997` (both `> 3`)
4. **Sharp Single-Step Coupled `3`-Adic Counterexamples (`p = 13` & `p = 19`)**:
   Proving why global closed-circuit `∀ j, 3^{1 + v_3(ord_p(2))} ∣ (x_j + 1)` genuinely requires
   circuit closure:
   - `p = 13` (`ord_{13}(2) = 12, 1 + v_3(12) = 2`): `q_0 = 105,131 → q_1 = 39` (`a_0 = 1, d_0 = 12, a_1 = 1`)
     has `13 ∣ q_0`, `13 ∣ q_1`, `3 ∣ q_1`, yet `¬(9 ∣ q_1)`!
   - `p = 19` (`ord_{19}(2) = 18, 1 + v_3(18) = 3`): `q_0 = 9,874,091 → q_1 = 57` (`a_0 = 1, d_0 = 18, a_1 = 1`)
     has `19 ∣ q_0`, `19 ∣ q_1`, `3 ∣ q_1`, yet `¬(9 ∣ q_1)` and `¬(27 ∣ q_1)`! -/
theorem wave28_mandatory_double_falsification :
    -- (1) 3x - 1 {5, 7}: m = 1, B = 1 < 8, d = 1 < 31
    (∃ c : NegMCircuitW28 1, c.x 0 = 5 ∧ c.a 0 = 2 ∧ c.d 0 = 1) ∧
    -- (2) 3x - 1 {17..91}: m = 2, a = (4, 3), d = (1, 3), B = 4 < 8 & 4 < 11, tight p = 5 & mod-16!
    (∃ c : NegMCircuitW28 2,
      c.x 0 = 17 ∧ c.x 1 = 41 ∧ c.a 0 = 4 ∧ c.a 1 = 3 ∧ c.d 0 = 1 ∧ c.d 1 = 3 ∧
      c.d 0 + c.d 1 = 4 ∧
      5 ∣ ((c.x 1 - 1) / 2 ^ (c.a 1)) ∧ ¬(5 ∣ ((c.x 0 - 1) / 2 ^ (c.a 0))) ∧
      (((c.x 1 - 1) / 2 ^ (c.a 1)) * 3 ^ (c.a 1)) % 16 = 7) ∧
    -- (3a) Z_(2) B = 2 (m = 1): 19/5 > 3
    (∃ c : Z2RationalMCircuitW28 1, c.w 0 = 19 / 5 ∧ 3 < c.w 0 ∧ c.a 0 = 3 ∧ c.d 0 = 2) ∧
    -- (3b) Z_(2) B = 3 (m = 1): 211/13 > 16
    (∃ c : Z2RationalMCircuitW28 1, c.w 0 = 211 / 13 ∧ 16 < c.w 0 ∧ c.a 0 = 5 ∧ c.d 0 = 3) ∧
    -- (3c) Z_(2) B = 4 (m = 2): 1087/295 ↔ 889/295
    (∃ c : Z2RationalMCircuitW28 2,
      c.w 0 = 1087 / 295 ∧ c.w 1 = 889 / 295 ∧ 3 < c.w 0 ∧ 3 < c.w 1 ∧
      c.d 0 + c.d 1 = 4) ∧
    -- (3d) Z_(2) B = 5 (m = 3): 2249/233 → 1745/233 → 1367/233
    (∃ c : Z2RationalMCircuitW28 3,
      c.w 0 = 2249 / 233 ∧ c.w 1 = 1745 / 233 ∧ c.w 2 = 1367 / 233 ∧
      c.d 0 + c.d 1 + c.d 2 = 5) ∧
    -- (3e) Z_(2) B = 6 (m = 3, constant d_j = 2 with m = 3 < 4!):
    (∃ c : Z2RationalMCircuitW28 3,
      c.w 0 = 214709 / 6487 ∧ c.w 1 = 122801 / 6487 ∧ c.w 2 = 107465 / 6487 ∧
      (∀ j : Fin 3, c.d j = 2) ∧ c.d 0 + c.d 1 + c.d 2 = 6) ∧
    -- (3f) Z_(2) B = 7 (m = 2): 324059/84997 ↔ 377659/84997
    (∃ c : Z2RationalMCircuitW28 2,
      c.w 0 = 324059 / 84997 ∧ c.w 1 = 377659 / 84997 ∧
      3 < c.w 0 ∧ 3 < c.w 1 ∧ c.d 0 + c.d 1 = 7) ∧
    -- (4) Sharp Single-Step Coupled 3-Adic Counterexamples at p = 13 and p = 19!
    (39 * 2 ^ (1 + 12) = 105131 * 3 ^ 1 + (2 ^ 12 - 1) ∧
      13 ∣ 105131 ∧ 13 ∣ 39 ∧ 3 ∣ 39 ∧ ¬(9 ∣ 39)) ∧
    (57 * 2 ^ (1 + 18) = 9874091 * 3 ^ 1 + (2 ^ 18 - 1) ∧
      19 ∣ 9874091 ∧ 19 ∣ 57 ∧ 3 ∣ 57 ∧ ¬(9 ∣ 57) ∧ ¬(27 ∣ 57)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide⟩
  · refine ⟨{
      hm := by decide
      a := fun _ => 2
      d := fun _ => 1
      x := fun _ => 5
      ha_pos := fun _ => by decide
      hd_pos := fun _ => by decide
      hx_ge3 := fun _ => by decide
      hx_odd := fun _ => by decide
      hx_dvd := fun _ => by decide
      hx_quot_odd := fun _ => by decide
      hstep := fun j => by fin_cases j; decide }, rfl, rfl, rfl⟩
  · refine ⟨{
      hm := by decide
      a := ![4, 3]
      d := ![1, 3]
      x := ![17, 41]
      ha_pos := fun j => by fin_cases j <;> decide
      hd_pos := fun j => by fin_cases j <;> decide
      hx_ge3 := fun j => by fin_cases j <;> decide
      hx_odd := fun j => by fin_cases j <;> decide
      hx_dvd := fun j => by fin_cases j <;> decide
      hx_quot_odd := fun j => by fin_cases j <;> decide
      hstep := fun j => by fin_cases j <;> decide },
      rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide⟩
  · refine ⟨{
      hm := by decide
      a := fun _ => 3
      d := fun _ => 2
      w := fun _ => 19 / 5
      ha_pos := fun _ => by decide
      hd_pos := fun _ => by decide
      hw_pos := fun _ => by norm_num
      hw_num_odd := fun _ => (rat_frac_odd_w28 (p := 19) (q := 5) (by decide) (by decide) (by decide) (by decide)).1
      hw_den_odd := fun _ => (rat_frac_odd_w28 (p := 19) (q := 5) (by decide) (by decide) (by decide) (by decide)).2
      hstep := fun j => by fin_cases j; norm_num }, rfl, by norm_num, rfl, rfl⟩
  · refine ⟨{
      hm := by decide
      a := fun _ => 5
      d := fun _ => 3
      w := fun _ => 211 / 13
      ha_pos := fun _ => by decide
      hd_pos := fun _ => by decide
      hw_pos := fun _ => by norm_num
      hw_num_odd := fun _ => (rat_frac_odd_w28 (p := 211) (q := 13) (by decide) (by decide) (by decide) (by decide)).1
      hw_den_odd := fun _ => (rat_frac_odd_w28 (p := 211) (q := 13) (by decide) (by decide) (by decide) (by decide)).2
      hstep := fun j => by fin_cases j; norm_num }, rfl, by norm_num, rfl, rfl⟩
  · refine ⟨{
      hm := by decide
      a := ![1, 5]
      d := ![1, 3]
      w := ![1087 / 295, 889 / 295]
      ha_pos := fun j => by fin_cases j <;> decide
      hd_pos := fun j => by fin_cases j <;> decide
      hw_pos := fun j => by fin_cases j <;> norm_num
      hw_num_odd := fun j => by
        fin_cases j
        · exact (rat_frac_odd_w28 (p := 1087) (q := 295) (by decide) (by decide) (by decide) (by decide)).1
        · exact (rat_frac_odd_w28 (p := 889) (q := 295) (by decide) (by decide) (by decide) (by decide)).1
      hw_den_odd := fun j => by
        fin_cases j
        · exact (rat_frac_odd_w28 (p := 1087) (q := 295) (by decide) (by decide) (by decide) (by decide)).2
        · exact (rat_frac_odd_w28 (p := 889) (q := 295) (by decide) (by decide) (by decide) (by decide)).2
      hstep := fun j => by fin_cases j <;> norm_num }, rfl, rfl, by norm_num, by norm_num, by decide⟩
  · refine ⟨{
      hm := by decide
      a := ![1, 1, 6]
      d := ![1, 1, 3]
      w := ![2249 / 233, 1745 / 233, 1367 / 233]
      ha_pos := fun j => by fin_cases j <;> decide
      hd_pos := fun j => by fin_cases j <;> decide
      hw_pos := fun j => by fin_cases j <;> norm_num
      hw_num_odd := fun j => by
        fin_cases j
        · exact (rat_frac_odd_w28 (p := 2249) (q := 233) (by decide) (by decide) (by decide) (by decide)).1
        · exact (rat_frac_odd_w28 (p := 1745) (q := 233) (by decide) (by decide) (by decide) (by decide)).1
        · exact (rat_frac_odd_w28 (p := 1367) (q := 233) (by decide) (by decide) (by decide) (by decide)).1
      hw_den_odd := fun j => by
        fin_cases j
        · exact (rat_frac_odd_w28 (p := 2249) (q := 233) (by decide) (by decide) (by decide) (by decide)).2
        · exact (rat_frac_odd_w28 (p := 1745) (q := 233) (by decide) (by decide) (by decide) (by decide)).2
        · exact (rat_frac_odd_w28 (p := 1367) (q := 233) (by decide) (by decide) (by decide) (by decide)).2
      hstep := fun j => by fin_cases j <;> norm_num }, rfl, rfl, rfl, by decide⟩
  · refine ⟨{
      hm := by decide
      a := ![2, 3, 5]
      d := ![2, 2, 2]
      w := ![214709 / 6487, 122801 / 6487, 107465 / 6487]
      ha_pos := fun j => by fin_cases j <;> decide
      hd_pos := fun j => by fin_cases j <;> decide
      hw_pos := fun j => by fin_cases j <;> norm_num
      hw_num_odd := fun j => by
        fin_cases j
        · exact (rat_frac_odd_w28 (p := 214709) (q := 6487) (by decide) (by decide) (by decide) (by decide)).1
        · exact (rat_frac_odd_w28 (p := 122801) (q := 6487) (by decide) (by decide) (by decide) (by decide)).1
        · exact (rat_frac_odd_w28 (p := 107465) (q := 6487) (by decide) (by decide) (by decide) (by decide)).1
      hw_den_odd := fun j => by
        fin_cases j
        · exact (rat_frac_odd_w28 (p := 214709) (q := 6487) (by decide) (by decide) (by decide) (by decide)).2
        · exact (rat_frac_odd_w28 (p := 122801) (q := 6487) (by decide) (by decide) (by decide) (by decide)).2
        · exact (rat_frac_odd_w28 (p := 107465) (q := 6487) (by decide) (by decide) (by decide) (by decide)).2
      hstep := fun j => by fin_cases j <;> norm_num },
      rfl, rfl, rfl, fun j => by fin_cases j <;> rfl, by decide⟩
  · refine ⟨{
      hm := by decide
      a := ![5, 6]
      d := ![3, 4]
      w := ![324059 / 84997, 377659 / 84997]
      ha_pos := fun j => by fin_cases j <;> decide
      hd_pos := fun j => by fin_cases j <;> decide
      hw_pos := fun j => by fin_cases j <;> norm_num
      hw_num_odd := fun j => by
        fin_cases j
        · exact (rat_frac_odd_w28 (p := 324059) (q := 84997) (by decide) (by decide) (by decide) (by decide)).1
        · exact (rat_frac_odd_w28 (p := 377659) (q := 84997) (by decide) (by decide) (by decide) (by decide)).1
      hw_den_odd := fun j => by
        fin_cases j
        · exact (rat_frac_odd_w28 (p := 324059) (q := 84997) (by decide) (by decide) (by decide) (by decide)).2
        · exact (rat_frac_odd_w28 (p := 377659) (q := 84997) (by decide) (by decide) (by decide) (by decide)).2
      hstep := fun j => by fin_cases j <;> norm_num },
      rfl, rfl, by norm_num, by norm_num, by decide⟩

-- ============================================================================
-- §7. Capstone Master Theorem (Phase 25 Pillar 2 Wave 28)
-- ============================================================================

/-- **CAPSTONE MASTER THEOREM — PHASE 25 PILLAR 2 WAVE 28 (`100%` ZERO-CENSUS PURE `ℕ / ℤ / ℚ`
ALGEBRAIC NUMBER THEORY)**: Unifies Universal Odd-Prime LTE & Mersenne GCD, the `m`-Circuit
Double-Divisibility Sandwich & Exact `3`-Adic Minimum Valuation, ALL-Prime `p`-Adic Persistence
& Ultrametric Dropdown + Coupled `3`-Adic / `p`-Adic Rigidity, the Mod-`8/16/32` Valley-Carry
Automaton & Constant-Drop Laws, the Syracuse-Cycle-to-`m`-Circuit Collapse Bridge, the
ALL-`m` (`∀ m ≥ 1`) Excess Lower Bound `8 ≤ ∑ d_j` / ALL-Syracuse `8 ≤ ∑ (v_i - 1)` /
`2`-Circuit `11 ≤ d_0 + d_1` / `1`-Circuit `31 ≤ d_0`, and Mandatory Brutal Double Falsification! -/
theorem phase25_pillar2_wave28_zero_census_padic_lte_sandwich_carry_and_excess_master :
    -- (1) Universal Odd-Prime LTE + Mersenne GCD + QR even-order
    (∀ p a n : ℕ, p.Prime → 3 ≤ p → 2 ≤ a → p ∣ a - 1 → 1 ≤ n →
      (a ^ n - 1).factorization p = (a - 1).factorization p + n.factorization p) ∧
    (∀ a b : ℕ, Nat.gcd (2 ^ a - 1) (2 ^ b - 1) = 2 ^ (Nat.gcd a b) - 1) ∧
    (∀ p : ℕ, p.Prime → (p % 8 = 3 ∨ p % 8 = 5) → 2 ∣ orderOf (2 : ZMod p)) ∧
    -- (2) Double-Divisibility Sandwich & Exact 3^r Equivalence (ALL m ≥ 1)
    (∀ {m : ℕ} (c : MCircuitW28 m),
      let G := Finset.univ.gcd (fun j : Fin m => valleyQuotW28 c j)
      let g_d := Finset.univ.gcd c.d
      let D := 2 ^ (circuitSumAW28 c + circuitSumDW28 c) - 3 ^ (circuitSumAW28 c)
      G ∣ (2 ^ g_d - 1) ∧ (2 ^ g_d - 1) ∣ D * G ∧
      (∀ r : ℕ, 1 ≤ r → ((∀ j : Fin m, 3 ^ r ∣ (c.x j + 1)) ↔ (∀ j : Fin m, 2 * 3 ^ (r - 1) ∣ c.d j)))) ∧
    -- (3) ALL-Prime Ultrametric Dropdown & Global Coupled 3-Adic Rigidity
    (∀ {m : ℕ} (c : MCircuitW28 m) (p : ℕ), p.Prime → 5 ≤ p → 2 ∣ orderOf (2 : ZMod p) →
      (∀ j : Fin m, p ∣ (c.x j + 1)) →
      ∀ j : Fin m, 2 ∣ c.d j ∧ 3 ^ (1 + (orderOf (2 : ZMod p)).factorization 3) ∣ (c.x j + 1)) ∧
    -- (4) ALL-m Excess ≥ 8, ALL-Syracuse S - K ≥ 8, 2-Circuit B ≥ 11, 1-Circuit d ≥ 31
    (∀ {m : ℕ} (c : MCircuitW28 m), 8 ≤ circuitSumDW28 c) ∧
    (∀ {K : ℕ} (sc : SyracuseCycleW28 K), 8 ≤ ∑ i : Fin K, (sc.v i - 1)) ∧
    (∀ c : MCircuitW28 2, 11 ≤ c.d 0 + c.d 1) ∧
    (∀ c : MCircuitW28 1, 31 ≤ c.d 0) ∧
    -- (5) Mandatory Double Falsification (3x - 1 B = 1, 4 & Z_(2) B = 2..7)
    (∃ c : NegMCircuitW28 1, c.d 0 = 1) ∧
    (∃ c : NegMCircuitW28 2, c.d 0 + c.d 1 = 4) ∧
    (∃ c : Z2RationalMCircuitW28 2, c.w 0 = 324059 / 84997 ∧ c.d 0 + c.d 1 = 7) := by
  have hT1 := universal_odd_prime_lte_mersenne_gcd_and_order_criterion
  have hT6 := universal_zero_census_all_m_excess_ge_eight_syracuse_two_circuit_eleven_and_one_circuit_thirty_one
  have hT7 := wave28_mandatory_double_falsification
  refine ⟨hT1.1, hT1.2.2.2.1, hT1.2.2.2.2.2, ?_, ?_, hT6.1,
    fun sc => (hT6.2.2.2.2.1 sc).1, hT6.2.2.2.2.2.1, fun c => (hT6.2.2.2.2.2.2 c).1,
    ?_, ?_, ?_⟩
  · intro m c G g_d D
    have hT2 := universal_mcircuit_double_divisibility_sandwich_and_exact_three_adic_min c
    exact ⟨hT2.1, hT2.2.1, hT2.2.2.2.2.2.1⟩
  · intro m c p hp hp5 hev hall
    exact (universal_all_prime_padic_persistence_ultrametric_dropdown_and_coupled_three_adic_rigidity c).2.2.2.2.2.2.2.2.2.1
      p hp hp5 hev hall
  · obtain ⟨c, _, _, hd⟩ := hT7.1; exact ⟨c, hd⟩
  · obtain ⟨c, _, _, _, _, _, _, hB, _, _, _⟩ := hT7.2.1; exact ⟨c, hB⟩
  · obtain ⟨c, hw0, _, _, _, hB⟩ := hT7.2.2.2.2.2.2.2.1; exact ⟨c, hw0, hB⟩

end UniversalZeroCensusPAdicLTEDoubleDivisibilitySandwichCarryAutomatonAndExcess
end
