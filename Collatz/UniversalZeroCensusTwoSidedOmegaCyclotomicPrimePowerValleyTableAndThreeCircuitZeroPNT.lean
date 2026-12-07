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
# Phase 25 Pillar 2 Wave 29: 100% Zero-Census Pure `ℕ / ℤ / ℚ` Algebraic Number Theory — Two-Sided Zero-Zsigmondy Elementary `ω(|2^S - 3^K|)`, Elementary Catalan-for-`{2, 3}` & Zero-Exception Prime-Power Rigidity (`[LF2]`+`[LG2B]`+`[LH2A]`), Pure-`ℕ` `1`-Circuit `Coprime(K, d)`, Complete `13`-Case ALL-`m` Prime/Prime-Power Valley-Divisor Table (`3 ≤ p ≤ 31` + `{9, 25, 27, 49}`), & `3`-Circuit `B ≥ 9`

ZERO `ℝ`, ZERO `Real.log`, ZERO odd-integer census, ZERO Baker, ZERO Zsigmondy assumption,
ZERO Catalan–Mihăilescu assumption, ZERO PNT, ZERO sieve! Every single theorem is proved in
100% standalone pure `ℕ / ℤ / ℚ` algebraic number theory and paired with mandatory brutal
double falsification against integral `3x - 1` cycles (`{5, 7}` & `{17..91}`), prime-power
`S = 2K` `ℤ_{(2)}` witnesses (`5/7`, `23/37 ↔ 49/37`), ALL `13` `> 1` `ℤ_{(2)}` `1`-circuit
divisibility witnesses, and a `> 7` `ℤ_{(2)}` `3`-circuit at `B = 8 < 9`.

## Headline Public Theorems
1. **`universal_two_sided_zero_zsigmondy_omega_and_catalan_prime_power_classification`**:
   - **Two-Sided Zero-Zsigmondy Elementary `ω(|2^S - 3^K|)` Lower Bound (`∀ S, K ≥ 1`)**:
     `(2^S - 3^K).primeFactors.card ≥ g.primeFactorsList.length + (if 1 < 2^(S/g) - 3^(K/g) then 1 else 0)`
     (and identically for `3^K - 2^S` when `2^S < 3^K`), proved purely via homogeneous
     cyclotomic quotients `Q_p(A, B)` with ZERO Zsigmondy assumption!
   - **Elementary Catalan-for-`{2, 3}` (`0` Mihăilescu!)**:
     `2^s - 3^k = 1 ↔ (s = 2 ∧ k = 1)` and `3^k - 2^s = 1 ↔ (s = 1 ∧ k = 1) ∨ (s = 3 ∧ k = 2)`.
   - **Sharp Two-Sided Prime-Power Classification (`ω(|2^S - 3^K|) = 1`)** AND
     **Zero-Exception ALL-`m` Strict Excess Bound `B < K` (`S < 2 K`) & Prime-Power Rigidity (`[LH2A]`)**:
     for EVERY nontrivial `3x + 1` `m`-circuit `c`, `B < K` and `ω(2^S - 3^K) = 1 ⇒ Coprime S K ∧ Coprime B K`!
   - **Pure-`ℕ` `1`-Circuit `Coprime(K, d)` & `Coprime(K, S)` (`[LD2]`)** +
     **`1`-Circuit `q = 3^c * p^r` (`p % 8 ∈ {5, 7}`) `⇒ 2 ∣ r` (`[LF2]`)**!
2. **`universal_zero_census_thirteen_case_prime_and_prime_power_valley_divisor_table`**:
   - Complete `13`-case ALL-`m` (`∀ m ≥ 1, ∀ K ≥ 1`) prime & prime-power valley-divisor excess
     lower-bound table covering EVERY prime `3 ≤ p ≤ 31` + `{9, 25, 27, 49}` + EVERY prime
     `p ≡ 3, 5 (mod 8)` (`3 | q ⇒ B ≥ 12`, `7 ⇒ 15`, `5 ⇒ 20`, `31 ⇒ 20`, `9 ⇒ 24`,
     `17 ⇒ 32`, `11 ⇒ 30`, `23 ⇒ 33`, `13 ⇒ 36`, `19 ⇒ 54`, `27 ⇒ 54`, `25 ⇒ 60`,
     `49 ⇒ 63`, `29 ⇒ 56`, each also forcing `B + 1 ≤ K`!).
3. **`universal_zero_census_three_circuit_excess_ge_nine`**:
   - For EVERY nontrivial `3`-circuit `c`, `9 ≤ c.d 0 + c.d 1 + c.d 2` and `10 ≤ c.a 0 + c.a 1 + c.a 2`!
4. **`wave29_mandatory_double_falsification`** &
   **`phase25_pillar2_wave29_zero_census_omega_catalan_prime_power_table_master`**.
-/

@[expose] public section

namespace UniversalZeroCensusTwoSidedOmegaCyclotomicPrimePowerValleyTableAndThreeCircuit

-- ============================================================================
-- §0. Core Structures & Pure-ℕ Circuit Helpers
-- ============================================================================

/-- Nontrivial `3x + 1` `m`-circuit (`m ≥ 1`, ALL `K ≥ 1`, ZERO census!). -/
structure MCircuitW29 (m : ℕ) where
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

/-- Positive `ℤ_{(2)}` rational `m`-circuit (`w_j > 0`, odd numerator & odd denominator). -/
structure Z2RationalMCircuitW29 (m : ℕ) where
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
structure NegMCircuitW29 (m : ℕ) where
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

def valleyQuotW29 {m : ℕ} (c : MCircuitW29 m) (j : Fin m) : ℕ :=
  (c.x j + 1) / 2 ^ (c.a j)

def circuitSumAW29 {m : ℕ} (c : MCircuitW29 m) : ℕ := ∑ j : Fin m, c.a j

def circuitSumDW29 {m : ℕ} (c : MCircuitW29 m) : ℕ := ∑ j : Fin m, c.d j

def nextIdxW29 {m : ℕ} (hm : 1 ≤ m) (j : Fin m) : Fin m :=
  ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩

def shiftIdxW29 {m : ℕ} (hm : 1 ≤ m) (j : Fin m) (r : ℕ) : Fin m :=
  ⟨(j.1 + r) % m, Nat.mod_lt _ (by omega)⟩

private lemma two_pow_lt_three_pow_w29 {k : ℕ} (hk : 1 ≤ k) : 2 ^ k < 3 ^ k :=
  Nat.pow_lt_pow_left (by decide) (by omega)

private lemma prod_lt_prod_pos_nat_w29 {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {f g : ι → ℕ}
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

private lemma nextIdx_bijective_w29 {m : ℕ} (hm : 1 ≤ m) : Function.Bijective (nextIdxW29 hm) := by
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

private lemma circuit_three_pow_lt_two_pow_w29 {m : ℕ} (c : MCircuitW29 m) :
    3 ^ (circuitSumAW29 c) < 2 ^ (circuitSumAW29 c + circuitSumDW29 c) := by
  have hstrict : ∀ j : Fin m,
      3 ^ (c.a j) * c.x j < c.x (nextIdxW29 c.hm j) * 2 ^ (c.a j + c.d j) := by
    intro j
    have hlt := two_pow_lt_three_pow_w29 (c.ha_pos j)
    have hs : c.x (nextIdxW29 c.hm j) * 2 ^ (c.a j + c.d j) =
        3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j)) := c.hstep j
    omega
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, by have := c.hm; omega⟩, Finset.mem_univ _⟩
  have hprod := prod_lt_prod_pos_nat_w29 hne
    (fun j _ => by have := c.hx_ge3 j; positivity) (fun j _ => hstrict j)
  simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum] at hprod
  have hrot : ∏ j : Fin m, c.x (nextIdxW29 c.hm j) = ∏ j : Fin m, c.x j :=
    Fintype.prod_bijective _ (nextIdx_bijective_w29 c.hm) _ _ (fun _ => rfl)
  rw [hrot] at hprod
  have hsum : ∑ j : Fin m, (c.a j + c.d j) = circuitSumAW29 c + circuitSumDW29 c := by
    dsimp only [circuitSumAW29, circuitSumDW29]; rw [Finset.sum_add_distrib]
  rw [hsum, mul_comm (∏ j : Fin m, c.x j)] at hprod
  exact Nat.lt_of_mul_lt_mul_right hprod

/-- **`6`-LINE UNIVERSAL STRICT EXCESS BOUND (`[LH2A]`)**: For EVERY `m ≥ 1` and EVERY nontrivial
`3x + 1` `m`-circuit `c`, `∑ c.d < ∑ c.a` (equivalently `S < 2 K`)! -/
theorem circuit_sumD_lt_sumA_w29 {m : ℕ} (c : MCircuitW29 m) :
    circuitSumDW29 c < circuitSumAW29 c := by
  have h3a_le : ∀ a : ℕ, 1 ≤ a → 4 * 3 ^ a ≤ 3 * 4 ^ a := by
    intro a ha
    induction a with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = 0
      · subst hk; decide
      · have hih := ih (by omega)
        calc 4 * 3 ^ (k + 1) = 3 * (4 * 3 ^ k) := by rw [pow_succ]; ring
          _ ≤ 3 * (3 * 4 ^ k) := Nat.mul_le_mul_left 3 hih
          _ ≤ 4 * (3 * 4 ^ k) := Nat.mul_le_mul_right _ (by decide)
          _ = 3 * 4 ^ (k + 1) := by rw [pow_succ]; ring
  have hstrict : ∀ j : Fin m,
      c.x (nextIdxW29 c.hm j) * 2 ^ (c.a j + c.d j) < c.x j * 2 ^ (2 * c.a j) := by
    intro j
    have hs : c.x (nextIdxW29 c.hm j) * 2 ^ (c.a j + c.d j) =
        3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j)) := c.hstep j
    have h2pos : 1 ≤ 2 ^ (c.a j) := Nat.one_le_pow _ _ (by decide)
    have hx3 : 3 ≤ c.x j := c.hx_ge3 j
    have h43 : 4 * 3 ^ (c.a j) ≤ 3 * 4 ^ (c.a j) := h3a_le (c.a j) (c.ha_pos j)
    have h24 : 2 ^ (2 * c.a j) = 4 ^ (c.a j) := by rw [pow_mul]; rfl
    have h1 : 3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j)) < 3 ^ (c.a j) * (c.x j + 1) := by
      have h23 : 2 ^ (c.a j) ≤ 3 ^ (c.a j) := Nat.pow_le_pow_left (by decide) _
      have : 3 ^ (c.a j) * (c.x j + 1) = 3 ^ (c.a j) * c.x j + 3 ^ (c.a j) := by ring
      omega
    have h2 : 3 * (3 ^ (c.a j) * (c.x j + 1)) ≤ 3 * (c.x j * 4 ^ (c.a j)) := by
      calc 3 * (3 ^ (c.a j) * (c.x j + 1)) = 3 ^ (c.a j) * (3 * c.x j + 3) := by ring
        _ ≤ 3 ^ (c.a j) * (4 * c.x j) := Nat.mul_le_mul_left _ (by omega)
        _ = (4 * 3 ^ (c.a j)) * c.x j := by ring
        _ ≤ (3 * 4 ^ (c.a j)) * c.x j := Nat.mul_le_mul_right _ h43
        _ = 3 * (c.x j * 4 ^ (c.a j)) := by ring
    rw [hs, h24]; omega
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, by have := c.hm; omega⟩, Finset.mem_univ _⟩
  have hprod := prod_lt_prod_pos_nat_w29 hne
    (fun j _ => by have := c.hx_ge3 (nextIdxW29 c.hm j); positivity)
    (fun j _ => hstrict j)
  simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum] at hprod
  have hrot : ∏ j : Fin m, c.x (nextIdxW29 c.hm j) = ∏ j : Fin m, c.x j :=
    Fintype.prod_bijective _ (nextIdx_bijective_w29 c.hm) _ _ (fun _ => rfl)
  rw [hrot] at hprod
  have hlt2 : 2 ^ (∑ j : Fin m, (c.a j + c.d j)) < 2 ^ (∑ j : Fin m, (2 * c.a j)) :=
    Nat.lt_of_mul_lt_mul_left hprod
  have hexp : ∑ j : Fin m, (c.a j + c.d j) < ∑ j : Fin m, (2 * c.a j) := by
    by_contra hge
    have : 2 ^ (∑ j : Fin m, (2 * c.a j)) ≤ 2 ^ (∑ j : Fin m, (c.a j + c.d j)) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hexp
  dsimp only [circuitSumAW29, circuitSumDW29]; omega

private lemma circuit_sumA_pos_w29 {m : ℕ} (c : MCircuitW29 m) : 1 ≤ circuitSumAW29 c := by
  have h0 : Fin m := ⟨0, by have := c.hm; omega⟩
  have hle : c.a h0 ≤ ∑ j : Fin m, c.a j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ h0)
  have := c.ha_pos h0
  dsimp only [circuitSumAW29]; omega

private lemma circuit_sumD_pos_w29 {m : ℕ} (c : MCircuitW29 m) : 1 ≤ circuitSumDW29 c := by
  have h0 : Fin m := ⟨0, by have := c.hm; omega⟩
  have hle : c.d h0 ≤ ∑ j : Fin m, c.d j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ h0)
  have := c.hd_pos h0
  dsimp only [circuitSumDW29]; omega

private lemma valley_eq_w29 {m : ℕ} (c : MCircuitW29 m) (j : Fin m) :
    c.x j + 1 = 2 ^ (c.a j) * valleyQuotW29 c j :=
  (Nat.mul_div_cancel' (c.hx_dvd j)).symm

private lemma valleyQuot_pos_w29 {m : ℕ} (c : MCircuitW29 m) (j : Fin m) :
    1 ≤ valleyQuotW29 c j := by
  have h := c.hx_quot_odd j
  dsimp only [valleyQuotW29]
  rcases Nat.eq_zero_or_pos ((c.x j + 1) / 2 ^ (c.a j)) with heq | hpos
  · rw [heq] at h; norm_num at h
  · exact hpos

private lemma valley_q_step_w29 {m : ℕ} (c : MCircuitW29 m) (j : Fin m) :
    valleyQuotW29 c j * 3 ^ (c.a j) - 1 =
      2 ^ (c.d j) * c.x (nextIdxW29 c.hm j) := by
  have hmul : c.x (nextIdxW29 c.hm j) * 2 ^ (c.a j + c.d j) =
      3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j)) := c.hstep j
  have hval := valley_eq_w29 c j
  have hle : 2 ^ (c.a j) ≤ 3 ^ (c.a j) := le_of_lt (two_pow_lt_three_pow_w29 (c.ha_pos j))
  have h2pos : 0 < 2 ^ (c.a j) := by positivity
  have hqpos : 1 ≤ valleyQuotW29 c j * 3 ^ (c.a j) := by
    have hq1 := valleyQuot_pos_w29 c j
    have h31 : 1 ≤ 3 ^ (c.a j) := Nat.one_le_pow _ _ (by decide)
    exact Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by omega))
  have hstep2 : 2 ^ (c.a j) * (2 ^ (c.d j) * c.x (nextIdxW29 c.hm j)) =
      2 ^ (c.a j) * (valleyQuotW29 c j * 3 ^ (c.a j) - 1) := by
    have hL : 2 ^ (c.a j) * (2 ^ (c.d j) * c.x (nextIdxW29 c.hm j)) =
        c.x (nextIdxW29 c.hm j) * 2 ^ (c.a j + c.d j) := by rw [pow_add]; ring
    rw [hL, hmul]
    have h1 : 3 ^ (c.a j) * (c.x j + 1) = 3 ^ (c.a j) * (2 ^ (c.a j) * valleyQuotW29 c j) :=
      congrArg (3 ^ (c.a j) * ·) hval
    have h2 : 2 ^ (c.a j) * (valleyQuotW29 c j * 3 ^ (c.a j) - 1) + 2 ^ (c.a j) =
        2 ^ (c.a j) * (valleyQuotW29 c j * 3 ^ (c.a j)) := by
      rw [Nat.mul_sub_left_distrib, mul_one, Nat.sub_add_cancel]
      exact Nat.le_mul_of_pos_right _ (by omega)
    have h3 : 3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j)) + 2 ^ (c.a j) =
        3 ^ (c.a j) * (c.x j + 1) := by rw [mul_add, mul_one]; omega
    have h4 : 3 ^ (c.a j) * (2 ^ (c.a j) * valleyQuotW29 c j) =
        2 ^ (c.a j) * (valleyQuotW29 c j * 3 ^ (c.a j)) := by ring
    omega
  exact (Nat.mul_left_cancel h2pos hstep2).symm

private lemma valley_q_plus_one_step_w29 {m : ℕ} (c : MCircuitW29 m) (j : Fin m) :
    valleyQuotW29 c (nextIdxW29 c.hm j) * 2 ^ (c.a (nextIdxW29 c.hm j) + c.d j) =
      valleyQuotW29 c j * 3 ^ (c.a j) + (2 ^ (c.d j) - 1) := by
  have h1 := valley_q_step_w29 c j
  have h2 := valley_eq_w29 c (nextIdxW29 c.hm j)
  have hq3 : 1 ≤ valleyQuotW29 c j * 3 ^ (c.a j) := by
    have hq1 := valleyQuot_pos_w29 c j
    have h31 : 1 ≤ 3 ^ (c.a j) := Nat.one_le_pow _ _ (by decide)
    exact Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by omega))
  have h2d : 1 ≤ 2 ^ (c.d j) := Nat.one_le_pow _ _ (by decide)
  have hL : valleyQuotW29 c (nextIdxW29 c.hm j) * 2 ^ (c.a (nextIdxW29 c.hm j) + c.d j) =
      2 ^ (c.d j) * (c.x (nextIdxW29 c.hm j) + 1) := by
    rw [h2, pow_add]; ring
  rw [hL, mul_add, mul_one]; omega

private lemma shiftIdx_succ_w29 {m : ℕ} (hm : 1 ≤ m) (j : Fin m) (r : ℕ) :
    nextIdxW29 hm (shiftIdxW29 hm j r) = shiftIdxW29 hm j (r + 1) := by
  apply Fin.ext
  dsimp only [nextIdxW29, shiftIdxW29]
  rw [Nat.mod_add_mod, add_assoc]

private lemma shiftIdx_zero_w29 {m : ℕ} (hm : 1 ≤ m) (j : Fin m) :
    shiftIdxW29 hm j 0 = j := by
  apply Fin.ext; dsimp only [shiftIdxW29]; rw [add_zero, Nat.mod_eq_of_lt j.2]

private lemma shiftIdx_m_w29 {m : ℕ} (hm : 1 ≤ m) (j : Fin m) :
    shiftIdxW29 hm j m = j := by
  apply Fin.ext; dsimp only [shiftIdxW29]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt j.2]

private lemma sum_shiftIdx_w29 {m : ℕ} (hm : 1 ≤ m) (f : Fin m → ℕ) (j : Fin m) :
    ∑ r ∈ Finset.range m, f (shiftIdxW29 hm j r) = ∑ k : Fin m, f k := by
  have h1 : ∑ r ∈ Finset.range m, f (shiftIdxW29 hm j r) =
      ∑ r : Fin m, f (shiftIdxW29 hm j r.1) := (Fin.sum_univ_eq_sum_range (fun r => f (shiftIdxW29 hm j r)) m).symm
  rw [h1]
  have hbij : Function.Bijective (fun r : Fin m => shiftIdxW29 hm j r.1) := by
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

-- ============================================================================
-- §1. Universal Two-Sided Zero-Zsigmondy Elementary `ω(|2^S - 3^K|)`,
--     Elementary Catalan-for-`{2, 3}`, & Zero-Exception Prime-Power Rigidity
-- ============================================================================

/-- Homogeneous cyclotomic quotient `Q_n(A, B) = ∑_{i < n} A^i B^{n - 1 - i}`. -/
def geomDiffSumW29 (A B n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, A ^ i * B ^ (n - 1 - i)

private lemma geomDiffSum_mul_w29 (A B n : ℕ) (hBA : B ≤ A) :
    (A - B) * geomDiffSumW29 A B n = A ^ n - B ^ n := by
  induction n with
  | zero => simp [geomDiffSumW29]
  | succ n ih =>
    have hstep : geomDiffSumW29 A B (n + 1) = A ^ n + B * geomDiffSumW29 A B n := by
      dsimp only [geomDiffSumW29]
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one,
        Finset.mul_sum, add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      have hilt : i < n := Finset.mem_range.mp hi
      rw [show n - i = (n - 1 - i) + 1 by omega, pow_succ]; ring
    rw [hstep, mul_add, ← mul_assoc, mul_comm (A - B) B, mul_assoc, ih]
    have hpow : B ^ n ≤ A ^ n := Nat.pow_le_pow_left hBA n
    have h1 : (A - B) * A ^ n = A ^ (n + 1) - B * A ^ n := by
      rw [Nat.sub_mul, pow_succ]; ring_nf
    have h2 : B * (A ^ n - B ^ n) = B * A ^ n - B ^ (n + 1) := by
      rw [Nat.mul_sub_left_distrib, pow_succ]; ring_nf
    have h3 : B * A ^ n ≤ A ^ (n + 1) := by
      rw [pow_succ, mul_comm (A ^ n) A]; exact Nat.mul_le_mul_right _ hBA
    have h4 : B ^ (n + 1) ≤ B * A ^ n := by
      rw [pow_succ, mul_comm (B ^ n) B]; exact Nat.mul_le_mul_left _ hpow
    rw [h1, h2]; omega

private lemma geomDiffSum_binomial_w29 {A B p : ℕ} (hBA : B < A) (hp3 : 3 ≤ p) :
    geomDiffSumW29 A B p =
      p * B ^ (p - 1) +
      ∑ j ∈ Finset.range (p - 1), p.choose (j + 2) * (A - B) ^ (j + 1) * B ^ (p - 2 - j) := by
  set d := A - B
  have hd_pos : 0 < d := by omega
  have hA : A = d + B := by omega
  have hmul : d * geomDiffSumW29 A B p = A ^ p - B ^ p := geomDiffSum_mul_w29 A B p (le_of_lt hBA)
  have hbin : A ^ p = ∑ i ∈ Finset.range (p + 1), d ^ i * B ^ (p - i) * p.choose i := by
    rw [hA, add_pow]; simp only [Nat.cast_id]
  have hpeel : A ^ p = B ^ p + d * (p * B ^ (p - 1) +
      ∑ j ∈ Finset.range (p - 1), p.choose (j + 2) * d ^ (j + 1) * B ^ (p - 2 - j)) := by
    rw [hbin, Finset.sum_range_succ']
    rw [show Finset.range p = Finset.range ((p - 1) + 1) by congr 1; omega]
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, pow_zero, one_mul, mul_one, Nat.sub_zero,
      zero_add, pow_one, Nat.choose_one_right]
    rw [mul_add, Finset.mul_sum]
    have hsum_eq : ∑ k ∈ Finset.range (p - 1),
        d ^ (k + 1 + 1) * B ^ (p - (k + 1 + 1)) * p.choose (k + 1 + 1) =
        ∑ j ∈ Finset.range (p - 1),
        d * (p.choose (j + 2) * d ^ (j + 1) * B ^ (p - 2 - j)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [show j + 1 + 1 = j + 2 by omega, show p - (j + 2) = p - 2 - j by omega,
        show d ^ (j + 2) = d * d ^ (j + 1) by rw [pow_succ]; ring]
      ring
    rw [hsum_eq]; ring
  have hsub : d * geomDiffSumW29 A B p = d * (p * B ^ (p - 1) +
      ∑ j ∈ Finset.range (p - 1), p.choose (j + 2) * d ^ (j + 1) * B ^ (p - 2 - j)) := by
    rw [hmul, hpeel, Nat.add_sub_cancel_left]
  exact Nat.mul_left_cancel hd_pos hsub

private lemma two_pow_gt_self_w29 (n : ℕ) : n < 2 ^ n := Nat.lt_two_pow_self

/-- **ELEMENTARY ZERO-ZSIGMONDY CYCLOTOMIC PRIME STEP (`∀ p` prime, `∀ A > B ≥ 2` coprime opposite-parity)**:
`A^p - B^p` has AT LEAST ONE STRICTLY NEW prime factor not dividing `A - B`! -/
private lemma cyclotomic_new_prime_step_w29 {A B p : ℕ} (hB2 : 2 ≤ B) (hBA : B < A)
    (hcop : Nat.Coprime A B) (hopp : A % 2 ≠ B % 2) (hp : p.Prime) :
    (A - B).primeFactors.card + 1 ≤ (A ^ p - B ^ p).primeFactors.card := by
  set Q := geomDiffSumW29 A B p
  have hfac : (A - B) * Q = A ^ p - B ^ p := geomDiffSum_mul_w29 A B p (le_of_lt hBA)
  have hAp_gt : B ^ p < A ^ p := Nat.pow_lt_pow_left hBA hp.ne_zero
  have hApB_ne : A ^ p - B ^ p ≠ 0 := by omega
  have hAB_ne : A - B ≠ 0 := by omega
  -- Show there exists a prime q dividing Q that does NOT divide (A - B)!
  have hex_new : ∃ q : ℕ, q.Prime ∧ q ∣ Q ∧ ¬(q ∣ A - B) := by
    by_cases hp2 : p = 2
    · subst hp2
      have hQ_eq : Q = A + B := by
        dsimp only [Q, geomDiffSumW29]
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
        simp; ring
      have hQ_ge5 : 5 ≤ Q := by omega
      have hQ_odd : Q % 2 = 1 := by omega
      refine ⟨Q.minFac, Nat.minFac_prime (by omega), Nat.minFac_dvd Q, ?_⟩
      intro hdAB
      set q := Q.minFac
      have hq_prime : q.Prime := Nat.minFac_prime (by omega)
      have hq_Q : q ∣ A + B := by rw [← hQ_eq]; exact Nat.minFac_dvd Q
      have hq_2A : q ∣ 2 * A := by
        have : 2 * A = (A + B) + (A - B) := by omega
        rw [this]; exact dvd_add hq_Q hdAB
      have hq_2B : q ∣ 2 * B := by
        have : 2 * B + (A - B) = A + B := by omega
        rw [← this] at hq_Q; exact (Nat.dvd_add_left hdAB).mp hq_Q
      have hq_2 : q ∣ 2 := by
        have hgcd : Nat.gcd (2 * A) (2 * B) = 2 := by rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
        rw [← hgcd]; exact Nat.dvd_gcd hq_2A hq_2B
      have hq_eq2 : q = 2 := (Nat.dvd_prime Nat.prime_two).mp hq_2 |>.resolve_left hq_prime.ne_one
      have h2Q : 2 ∣ Q := by rw [← hq_eq2]; exact Nat.minFac_dvd Q
      omega
    · have hp3 : 3 ≤ p := by have := hp.two_le; omega
      have hQ_bin := geomDiffSum_binomial_w29 hBA hp3
      -- First prove p < Q (since Q ≥ A^{p-1} + B^{p-1} ≥ 2^{p-1} + 2^{p-1} = 2^p > p!)
      have hp_lt_Q : p < Q := by
        have h0 : 0 ∈ Finset.range p := Finset.mem_range.mpr (by omega)
        have hlast : p - 1 ∈ Finset.range p := Finset.mem_range.mpr (by omega)
        have hne : (0 : ℕ) ≠ p - 1 := by omega
        have hsub : ({0, p - 1} : Finset ℕ) ⊆ Finset.range p := by
          intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
        have hsum_ge := Finset.sum_le_sum_of_subset (f := fun i => A ^ i * B ^ (p - 1 - i)) hsub
        rw [Finset.sum_pair hne] at hsum_ge
        simp only [pow_zero, one_mul, Nat.sub_zero, Nat.sub_self, mul_one] at hsum_ge
        have h2p1_B : 2 ^ (p - 1) ≤ B ^ (p - 1) := Nat.pow_le_pow_left hB2 (p - 1)
        have h2p1_A : 2 ^ (p - 1) ≤ A ^ (p - 1) := Nat.pow_le_pow_left (by omega) (p - 1)
        have h2p : 2 ^ p = 2 ^ (p - 1) + 2 ^ (p - 1) := by
          conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ]
          ring
        have hlt := two_pow_gt_self_w29 p
        dsimp only [Q, geomDiffSumW29]; omega
      -- Every prime q dividing BOTH Q and (A - B) MUST equal p!
      have hq_eq_p : ∀ q : ℕ, q.Prime → q ∣ Q → q ∣ A - B → q = p := by
        intro q hq hqQ hqd
        have hq_tail : q ∣ ∑ j ∈ Finset.range (p - 1),
            p.choose (j + 2) * (A - B) ^ (j + 1) * B ^ (p - 2 - j) := by
          apply Finset.dvd_sum
          intro j _
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_trans hqd (dvd_pow_self _ (by omega))) _) _
        have hq_pB : q ∣ p * B ^ (p - 1) := by
          dsimp only [Q] at hqQ
          rw [hQ_bin] at hqQ; exact (Nat.dvd_add_left hq_tail).mp hqQ
        rcases hq.dvd_mul.mp hq_pB with hqp | hqBp
        · exact (Nat.dvd_prime hp).mp hqp |>.resolve_left hq.ne_one
        · exfalso
          have hqB : q ∣ B := hq.dvd_of_dvd_pow hqBp
          have hqA : q ∣ A := by
            have : A = (A - B) + B := by omega
            rw [this]; exact dvd_add hqd hqB
          have hq1 : q ∣ 1 := by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd hqA hqB
          exact hq.not_dvd_one hq1
      -- If p ∣ A - B, then ¬(p^2 ∣ Q)!
      have hp2_nd : p ∣ A - B → ¬(p ^ 2 ∣ Q) := by
        intro hpd hp2Q
        have hp2_tail : p ^ 2 ∣ ∑ j ∈ Finset.range (p - 1),
            p.choose (j + 2) * (A - B) ^ (j + 1) * B ^ (p - 2 - j) := by
          apply Finset.dvd_sum
          intro j _
          by_cases hj0 : j = 0
          · subst hj0
            have hch : p ∣ p.choose 2 := hp.dvd_choose_self (by decide) (by omega)
            have hmul2 : p * p ∣ p.choose 2 * (A - B) := Nat.mul_dvd_mul hch hpd
            rw [sq]; exact dvd_mul_of_dvd_left (by simpa using hmul2) _
          · have h2le : 2 ≤ j + 1 := by omega
            have hd2 : p ^ 2 ∣ (A - B) ^ (j + 1) :=
              dvd_trans (pow_dvd_pow_of_dvd hpd 2) (Nat.pow_dvd_pow (A - B) h2le)
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd2 _) _
        have hp2_pB : p ^ 2 ∣ p * B ^ (p - 1) := by
          dsimp only [Q] at hp2Q
          rw [hQ_bin] at hp2Q; exact (Nat.dvd_add_left hp2_tail).mp hp2Q
        rw [sq] at hp2_pB
        have hpBp : p ∣ B ^ (p - 1) := (Nat.mul_dvd_mul_iff_left hp.pos).mp hp2_pB
        have hpB : p ∣ B := hp.dvd_of_dvd_pow hpBp
        have hpA : p ∣ A := by
          have : A = (A - B) + B := by omega
          rw [this]; exact dvd_add hpd hpB
        have hp1 : p ∣ 1 := by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd hpA hpB
        exact hp.not_dvd_one hp1
      -- Suppose for contradiction EVERY prime dividing Q also divides A - B!
      by_contra hnone
      push Not at hnone
      -- Then Q.primeFactors ⊆ {p}!
      have hsub_p : ∀ q ∈ Q.primeFactors, q = p := by
        intro q hq
        have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
        have hqQ : q ∣ Q := Nat.dvd_of_mem_primeFactors hq
        exact hq_eq_p q hqp hqQ (hnone q hqp hqQ)
      have hQ_ne0 : Q ≠ 0 := by omega
      have hQ_eq_pow : Q = p ^ Q.primeFactorsList.length := by
        have hprod := Nat.prod_primeFactorsList hQ_ne0
        have hall : ∀ q ∈ Q.primeFactorsList, q = p := by
          intro q hq
          exact hsub_p q (Nat.mem_primeFactors.mpr
            ⟨Nat.prime_of_mem_primeFactorsList hq, Nat.dvd_of_mem_primeFactorsList hq, hQ_ne0⟩)
        have hlist : Q.primeFactorsList = List.replicate Q.primeFactorsList.length p :=
          List.eq_replicate_iff.mpr ⟨rfl, hall⟩
        rw [hlist, List.prod_replicate] at hprod
        exact hprod.symm
      have hp_dvd_Q : p ∣ Q := by
        have hmf_mem : Q.minFac ∈ Q.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd Q, hQ_ne0⟩
        have hmf_eq : Q.minFac = p := hsub_p _ hmf_mem
        rw [← hmf_eq]; exact Nat.minFac_dvd Q
      have hp_dvd_AB : p ∣ A - B := hnone p hp hp_dvd_Q
      have hfac_le1 : Q.primeFactorsList.length ≤ 1 := by
        by_contra hgt1
        have h2le : 2 ≤ Q.primeFactorsList.length := by omega
        have hp2Q : p ^ 2 ∣ Q := by rw [hQ_eq_pow]; exact Nat.pow_dvd_pow p h2le
        exact hp2_nd hp_dvd_AB hp2Q
      have hQ_le_p : Q ≤ p := by
        rw [hQ_eq_pow]
        calc p ^ Q.primeFactorsList.length ≤ p ^ 1 := Nat.pow_le_pow_right hp.pos hfac_le1
          _ = p := pow_one p
      omega
  obtain ⟨q, hq_prime, hq_Q, hq_nd⟩ := hex_new
  have hsub : (A - B).primeFactors ⊆ (A ^ p - B ^ p).primeFactors := by
    intro r hr
    rw [Nat.mem_primeFactors] at hr ⊢
    exact ⟨hr.1, by rw [← hfac]; exact dvd_mul_of_dvd_left hr.2.1 Q, hApB_ne⟩
  have hq_mem : q ∈ (A ^ p - B ^ p).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq_prime, by rw [← hfac]; exact dvd_mul_of_dvd_right hq_Q _, hApB_ne⟩
  have hq_nmem : q ∉ (A - B).primeFactors := fun h => hq_nd (Nat.dvd_of_mem_primeFactors h)
  have hins : insert q (A - B).primeFactors ⊆ (A ^ p - B ^ p).primeFactors :=
    Finset.insert_subset hq_mem hsub
  have hcard := Finset.card_le_card hins
  rw [Finset.card_insert_of_notMem hq_nmem] at hcard
  exact hcard

/-- **UNIFIED ELEMENTARY ZERO-ZSIGMONDY `ω(A^g - B^g) ≥ Ω(g) + 1_{A - B > 1}`**! -/
private lemma zero_zsigmondy_omega_general_w29 {u v g : ℕ} (hv2 : 2 ≤ v) (hvu : v < u)
    (hcop : Nat.Coprime u v) (hopp : u % 2 ≠ v % 2) (hg : 1 ≤ g) :
    g.primeFactorsList.length + (if 1 < u - v then 1 else 0) ≤
      (u ^ g - v ^ g).primeFactors.card := by
  induction g using Nat.strong_induction_on with
  | ind g ih =>
    by_cases hg1 : g = 1
    · subst hg1
      simp only [Nat.primeFactorsList_one, List.length_nil, zero_add, pow_one]
      split_ifs with hgt1
      · have hne : (u - v).primeFactors.Nonempty := by
          refine ⟨(u - v).minFac, Nat.mem_primeFactors.mpr
            ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _, by omega⟩⟩
        exact Finset.Nonempty.card_pos hne
      · exact Nat.zero_le _
    · have hg2 : 2 ≤ g := by omega
      set p := g.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpg : p ∣ g := Nat.minFac_dvd g
      obtain ⟨h, hh⟩ := hpg
      have hh1 : 1 ≤ h := by
        by_contra h0; have : h = 0 := by omega
        subst this; simp at hh; omega
      have hh_lt : h < g := by
        calc h = 1 * h := (one_mul h).symm
          _ < p * h := Nat.mul_lt_mul_of_pos_right hp.one_lt (by omega)
          _ = g := hh.symm
      have hih := ih h hh_lt hh1
      have hOm : g.primeFactorsList.length = h.primeFactorsList.length + 1 := by
        rw [hh, List.Perm.length_eq (Nat.perm_primeFactorsList_mul hp.ne_zero (by omega)),
          List.length_append, Nat.primeFactorsList_prime hp, List.length_singleton]; omega
      have hv_pow2 : 2 ≤ v ^ h := calc 2 ≤ v := hv2
        _ = v ^ 1 := (pow_one v).symm
        _ ≤ v ^ h := Nat.pow_le_pow_right (by omega) hh1
      have hvu_pow : v ^ h < u ^ h := Nat.pow_lt_pow_left hvu (by omega)
      have hcop_pow : Nat.Coprime (u ^ h) (v ^ h) := hcop.pow h h
      have hopp_pow : (u ^ h) % 2 ≠ (v ^ h) % 2 := by
        have hpar : ∀ x : ℕ, (x ^ h) % 2 = x % 2 := by
          intro x
          have hcases : x % 2 = 0 ∨ x % 2 = 1 := by omega
          rcases hcases with hx0 | hx1
          · have h2x : 2 ∣ x := Nat.dvd_of_mod_eq_zero hx0
            have h2xh : 2 ∣ x ^ h := dvd_trans h2x (dvd_pow_self x (by omega))
            rw [Nat.mod_eq_zero_of_dvd h2xh, hx0]
          · clear hcop_pow hvu_pow hv_pow2 hOm hih hh_lt hh hp hg2 hg1 hg hopp hcop hvu hv2
            induction h with
            | zero => simp at hh1
            | succ k ihk =>
              by_cases hk0 : k = 0
              · subst hk0; simp [hx1]
              · rw [pow_succ, Nat.mul_mod, ihk (by omega), hx1]
        rw [hpar u, hpar v]; exact hopp
      have hstep := cyclotomic_new_prime_step_w29 hv_pow2 hvu_pow hcop_pow hopp_pow hp
      rw [hOm, hh, mul_comm p h, pow_mul, pow_mul]
      omega

/-- **ELEMENTARY CATALAN-FOR-`{2, 3}` (`0` Mihăilescu, pure `ℕ`)**:
1. `2^s - 3^k = 1 ↔ (s = 2 ∧ k = 1)` (`s, k ≥ 1`).
2. `3^k - 2^s = 1 ↔ (s = 1 ∧ k = 1) ∨ (s = 3 ∧ k = 2)` (`s, k ≥ 1`). -/
theorem elementary_catalan_two_three_w29 :
    (∀ s k : ℕ, 1 ≤ s → 1 ≤ k → (2 ^ s - 3 ^ k = 1 ↔ s = 2 ∧ k = 1)) ∧
    (∀ s k : ℕ, 1 ≤ s → 1 ≤ k → (3 ^ k - 2 ^ s = 1 ↔ (s = 1 ∧ k = 1) ∨ (s = 3 ∧ k = 2))) := by
  have h3mod8 : ∀ k : ℕ, (3 ^ k) % 8 = 1 ∨ (3 ^ k) % 8 = 3 := by
    intro k
    induction k with
    | zero => left; decide
    | succ k ih =>
      rw [pow_succ, Nat.mul_mod]
      rcases ih with h | h <;> rw [h] <;> decide
  constructor
  · intro s k hs hk
    constructor
    · intro heq
      by_cases hs3 : 3 ≤ s
      · exfalso
        have h8 : 8 ∣ 2 ^ s := Nat.pow_dvd_pow 2 hs3
        have h3k_mod : (3 ^ k) % 8 = 7 := by
          obtain ⟨t, ht⟩ := h8
          have ht1 : 1 ≤ t := by
            by_contra h0
            have ht0 : t = 0 := by omega
            rw [ht0, mul_zero] at ht
            have h2p : 0 < 2 ^ s := by positivity
            omega
          have : 3 ^ k = 8 * (t - 1) + 7 := by omega
          rw [this, Nat.mul_add_mod]
        rcases h3mod8 k with h | h <;> omega
      · have hs12 : s = 1 ∨ s = 2 := by omega
        rcases hs12 with rfl | rfl
        · have : 3 ≤ 3 ^ k := calc 3 = 3 ^ 1 := (pow_one 3).symm
            _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk
          omega
        · have hk1 : k = 1 := by
            by_contra hne
            have : 9 ≤ 3 ^ k := calc 9 = 3 ^ 2 := by decide
              _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          exact ⟨rfl, hk1⟩
    · rintro ⟨rfl, rfl⟩; decide
  · intro s k hs hk
    constructor
    · intro heq
      have h2s_lt : 2 ^ s < 3 ^ k := by omega
      have h3k_eq : 3 ^ k = 2 ^ s + 1 := by omega
      by_cases hs1 : s = 1
      · subst hs1
        have hk1 : k = 1 := by
          by_contra hne
          have : 9 ≤ 3 ^ k := calc 9 = 3 ^ 2 := by decide
            _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        exact Or.inl ⟨rfl, hk1⟩
      · by_cases hs2 : s = 2
        · subst hs2
          have h3d : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
          rw [h3k_eq] at h3d; norm_num at h3d
        · have hs3 : 3 ≤ s := by omega
          have h8 : 8 ∣ 2 ^ s := Nat.pow_dvd_pow 2 hs3
          have h3k_m8 : (3 ^ k) % 8 = 1 := by
            obtain ⟨t, ht⟩ := h8; rw [h3k_eq, ht, Nat.mul_add_mod]
          have hk_ev : 2 ∣ k := by
            by_contra hodd
            have h3odd : ∀ u : ℕ, (3 ^ (2 * u + 1)) % 8 = 3 := by
              intro u
              induction u with
              | zero => decide
              | succ u ihu =>
                rw [show 2 * (u + 1) + 1 = (2 * u + 1) + 2 by omega, pow_add, Nat.mul_mod, ihu]
                decide
            have hk_eq : k = 2 * (k / 2) + 1 := by omega
            have hbad := h3odd (k / 2)
            rw [← hk_eq] at hbad; omega
          obtain ⟨t, rfl⟩ := hk_ev
          have ht1 : 1 ≤ t := by omega
          have hfac : (3 ^ t - 1) * (3 ^ t + 1) = 2 ^ s := by
            have h1 : 1 ≤ 3 ^ t := Nat.one_le_pow _ _ (by decide)
            have h2 : 3 ^ (2 * t) = 3 ^ t * 3 ^ t := by rw [two_mul, pow_add]
            have h3 : (3 ^ t - 1) * (3 ^ t + 1) + 1 = 3 ^ t * 3 ^ t := by
              rw [Nat.mul_add, Nat.sub_mul, one_mul, mul_one]
              have : 3 ^ t ≤ 3 ^ t * 3 ^ t := Nat.le_mul_self _
              omega
            omega
          have hd1 : (3 ^ t - 1) ∣ 2 ^ s := ⟨3 ^ t + 1, hfac.symm⟩
          have hd2 : (3 ^ t + 1) ∣ 2 ^ s := ⟨3 ^ t - 1, by rw [mul_comm]; exact hfac.symm⟩
          obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd1
          obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd2
          have h3t_ge3 : 3 ≤ 3 ^ t := calc 3 = 3 ^ 1 := (pow_one 3).symm
            _ ≤ 3 ^ t := Nat.pow_le_pow_right (by decide) ht1
          have ha1 : 1 ≤ a := by
            by_contra h0; have ha0 : a = 0 := by omega
            rw [ha0, pow_zero] at ha; omega
          have hba : a < b := by
            by_contra hle
            have : 2 ^ b ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          have h2a_dvd2 : 2 ^ a ∣ 2 := by
            have hdiff : 2 ^ b - 2 ^ a = 2 := by omega
            have h1 : 2 ^ a ∣ 2 ^ b := Nat.pow_dvd_pow 2 (le_of_lt hba)
            have h2 : 2 ^ a ∣ 2 ^ b - 2 ^ a := Nat.dvd_sub h1 (dvd_refl _)
            rwa [hdiff] at h2
          have ha_eq1 : a = 1 := by
            have hle := Nat.le_of_dvd (by decide) h2a_dvd2
            have : 2 ^ a ≤ 2 := hle
            by_contra hne
            have : 4 ≤ 2 ^ a := calc 4 = 2 ^ 2 := by decide
              _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          rw [ha_eq1, pow_one] at ha
          have ht_eq1 : t = 1 := by
            by_contra hne
            have : 9 ≤ 3 ^ t := calc 9 = 3 ^ 2 := by decide
              _ ≤ 3 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          subst ht_eq1
          have hs_eq3 : s = 3 := by
            have : 2 ^ s = 8 := by norm_num at h3k_eq; omega
            have : 2 ^ s = 2 ^ 3 := this
            exact Nat.pow_right_injective (by decide) this
          exact Or.inr ⟨hs_eq3, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

/-- Pure-`ℕ` `1`-circuit `Coprime(K, d)` factoring bound (`[LD2]` 6-line proof!). -/
private lemma one_circuit_gcd_bound_w29 {g u v : ℕ} (hg : 2 ≤ g) (hu : 1 ≤ u) (_hv : 1 ≤ v)
    (hlt : 3 ^ u < 2 ^ (u + v)) :
    2 ^ (g * v) - 1 < 2 ^ (g * (u + v)) - 3 ^ (g * u) := by
  set A := 2 ^ (u + v)
  set B := 3 ^ u
  have hAg : 2 ^ (g * (u + v)) = A ^ g := by dsimp only [A]; rw [mul_comm, pow_mul]
  have hBg : 3 ^ (g * u) = B ^ g := by dsimp only [B]; rw [mul_comm, pow_mul]
  rw [hAg, hBg]
  by_cases hcase : v ≤ (g - 1) * u
  · -- Case 1: g * v ≤ (g - 1) * (u + v), so 2^{gv} ≤ A^{g-1} ≤ (A - B) * geomDiffSum A B g = A^g - B^g
    have hexp : g * v ≤ (g - 1) * (u + v) := by
      have h1 : (g - 1) * (u + v) = (g - 1) * u + (g - 1) * v := mul_add _ _ _
      have h2 : g * v = (g - 1) * v + v := by
        conv_lhs => rw [show g = (g - 1) + 1 by omega]
        rw [add_mul, one_mul]
      omega
    have hpow : 2 ^ (g * v) ≤ A ^ (g - 1) := by
      dsimp only [A]; rw [← pow_mul, mul_comm (u + v)]
      exact Nat.pow_le_pow_right (by decide) hexp
    have hterm : A ^ (g - 1) ≤ geomDiffSumW29 A B g := by
      dsimp only [geomDiffSumW29]
      have hmem : g - 1 ∈ Finset.range g := Finset.mem_range.mpr (by omega)
      have := Finset.single_le_sum (f := fun i => A ^ i * B ^ (g - 1 - i))
        (fun _ _ => Nat.zero_le _) hmem
      simpa [Nat.sub_self] using this
    have hmul := geomDiffSum_mul_w29 A B g (le_of_lt hlt)
    have hAB1 : 1 ≤ A - B := by omega
    have hle : A ^ (g - 1) ≤ A ^ g - B ^ g := by
      rw [← hmul]
      calc A ^ (g - 1) = 1 * A ^ (g - 1) := (one_mul _).symm
        _ ≤ (A - B) * geomDiffSumW29 A B g := Nat.mul_le_mul hAB1 hterm
    have h1 : 1 ≤ 2 ^ (g * v) := Nat.one_le_pow _ _ (by decide)
    omega
  · -- Case 2: (g - 1) * u < v => u + 1 ≤ v => 2 * B ≤ A => 4 * B^g ≤ A^g and 4 * 2^{gv} ≤ A^g!
    have huv : u + 1 ≤ v := by
      have : 1 ≤ g - 1 := by omega
      have : u ≤ (g - 1) * u := Nat.le_mul_of_pos_left u (by omega)
      omega
    have h2B_le_A : 2 * B ≤ A := by
      have h34 : 3 ^ u ≤ 4 ^ u := Nat.pow_le_pow_left (by decide) u
      have h4u : 4 ^ u = 2 ^ (2 * u) := by rw [pow_mul]; rfl
      have h2u1 : 2 * 2 ^ (2 * u) = 2 ^ (2 * u + 1) := by rw [pow_succ]; ring
      calc 2 * B ≤ 2 * 4 ^ u := Nat.mul_le_mul_left 2 h34
        _ = 2 ^ (2 * u + 1) := by rw [h4u, h2u1]
        _ ≤ 2 ^ (u + v) := Nat.pow_le_pow_right (by decide) (by omega)
    have h4Bg : 4 * B ^ g ≤ A ^ g := by
      have h2g : 4 ≤ 2 ^ g := calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ g := Nat.pow_le_pow_right (by decide) hg
      calc 4 * B ^ g ≤ 2 ^ g * B ^ g := Nat.mul_le_mul_right _ h2g
        _ = (2 * B) ^ g := (mul_pow 2 B g).symm
        _ ≤ A ^ g := Nat.pow_le_pow_left h2B_le_A g
    have h4_2gv : 4 * 2 ^ (g * v) ≤ A ^ g := by
      have hgu : 2 ≤ g * u := by nlinarith
      have h4le : 4 ≤ 2 ^ (g * u) := calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (g * u) := Nat.pow_le_pow_right (by decide) hgu
      calc 4 * 2 ^ (g * v) ≤ 2 ^ (g * u) * 2 ^ (g * v) := Nat.mul_le_mul_right _ h4le
        _ = 2 ^ (g * (u + v)) := by rw [← pow_add, ← mul_add]
        _ = A ^ g := hAg
    have hA_pos : 1 ≤ A ^ g := Nat.one_le_pow _ _ (by dsimp only [A]; positivity)
    have h2gv_pos : 1 ≤ 2 ^ (g * v) := Nat.one_le_pow _ _ (by decide)
    omega

/-- **HEADLINE THEOREM 1 — UNIVERSAL TWO-SIDED ZERO-ZSIGMONDY ELEMENTARY `ω(|2^S - 3^K|)`,
ELEMENTARY CATALAN-FOR-`{2, 3}`, ZERO-EXCEPTION ALL-`m` PRIME-POWER RIGIDITY (`[LH2A]`),
AND PURE-`ℕ` `1`-CIRCUIT `Coprime(K, d)` / `q = 3^c * p^r ⇒ 2 ∣ r` (`[LD2]` + `[LF2]`)**! -/
theorem universal_two_sided_zero_zsigmondy_omega_and_catalan_prime_power_classification :
    -- (1) Two-sided Zero-Zsigmondy ω(|2^S - 3^K|) ≥ Ω(gcd(S, K)) + 1_{base > 1}
    (∀ S K : ℕ, 1 ≤ S → 1 ≤ K → 3 ^ K < 2 ^ S →
      let g := Nat.gcd S K
      g.primeFactorsList.length + (if 1 < 2 ^ (S / g) - 3 ^ (K / g) then 1 else 0) ≤
        (2 ^ S - 3 ^ K).primeFactors.card) ∧
    (∀ S K : ℕ, 1 ≤ S → 1 ≤ K → 2 ^ S < 3 ^ K →
      let g := Nat.gcd S K
      g.primeFactorsList.length + (if 1 < 3 ^ (K / g) - 2 ^ (S / g) then 1 else 0) ≤
        (3 ^ K - 2 ^ S).primeFactors.card) ∧
    -- (2) Sharp Two-Sided Prime-Power Classification (ω(|2^S - 3^K|) = 1)
    (∀ S K : ℕ, 1 ≤ S → 1 ≤ K → 3 ^ K < 2 ^ S → (2 ^ S - 3 ^ K).primeFactors.card = 1 →
      Nat.Coprime S K ∨ (∃ p : ℕ, p.Prime ∧ S = 2 * p ∧ K = p ∧ 2 ^ S - 3 ^ K = 4 ^ p - 3 ^ p)) ∧
    (∀ S K : ℕ, 1 ≤ S → 1 ≤ K → 2 ^ S < 3 ^ K → (3 ^ K - 2 ^ S).primeFactors.card = 1 →
      Nat.Coprime S K ∨
        (∃ p : ℕ, p.Prime ∧ ((S = p ∧ K = p) ∨ (S = 3 * p ∧ K = 2 * p)))) ∧
    -- (3) Zero-Exception ALL-m Strict Excess Bound B < K & Prime-Power Denominator Rigidity ([LH2A]!)
    (∀ {m : ℕ} (c : MCircuitW29 m),
      circuitSumDW29 c < circuitSumAW29 c ∧
      ((2 ^ (circuitSumAW29 c + circuitSumDW29 c) - 3 ^ (circuitSumAW29 c)).primeFactors.card = 1 →
        Nat.Coprime (circuitSumAW29 c + circuitSumDW29 c) (circuitSumAW29 c) ∧
        Nat.Coprime (circuitSumDW29 c) (circuitSumAW29 c))) ∧
    -- (4) Pure-ℕ 1-Circuit Coprime(K, d) & Coprime(K, S) ([LD2]) + q = 3^c * p^r ⇒ 2 ∣ r ([LF2])!
    (∀ c : MCircuitW29 1,
      Nat.Coprime (c.a 0) (c.d 0) ∧ Nat.Coprime (c.a 0) (c.a 0 + c.d 0) ∧
      (∀ p r e : ℕ, (p % 8 = 5 ∨ p % 8 = 7) → 3 ≤ c.d 0 →
        valleyQuotW29 c 0 = 3 ^ e * p ^ r → 2 ∣ r)) := by
  -- Helper: Coprime(2^s, 3^k) and opposite parities
  have h23_prep : ∀ s k : ℕ, 1 ≤ s → 1 ≤ k →
      2 ≤ 2 ^ s ∧ 2 ≤ 3 ^ k ∧ Nat.Coprime (2 ^ s) (3 ^ k) ∧ (2 ^ s) % 2 ≠ (3 ^ k) % 2 := by
    intro s k hs hk
    have h2s : 2 ≤ 2 ^ s := calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs
    have h3k : 2 ≤ 3 ^ k := calc 2 ≤ 3 := by decide
      _ = 3 ^ 1 := (pow_one 3).symm
      _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk
    have hcop : Nat.Coprime (2 ^ s) (3 ^ k) := (by decide : Nat.Coprime 2 3).pow s k
    have h2ev : (2 ^ s) % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
    have h3odd : (3 ^ k) % 2 = 1 := by
      clear hk h3k hcop
      induction k with
      | zero => simp
      | succ t iht => rw [pow_succ, Nat.mul_mod, iht]
    exact ⟨h2s, h3k, hcop, by omega⟩
  -- Part (1a): 3^K < 2^S
  have h1a : ∀ S K : ℕ, 1 ≤ S → 1 ≤ K → 3 ^ K < 2 ^ S →
      let g := Nat.gcd S K
      g.primeFactorsList.length + (if 1 < 2 ^ (S / g) - 3 ^ (K / g) then 1 else 0) ≤
        (2 ^ S - 3 ^ K).primeFactors.card := by
    intro S K hS hK hlt g
    have hg_pos : 1 ≤ g := Nat.pos_of_ne_zero (by
      intro h0; have := (Nat.gcd_eq_zero_iff).mp h0; omega)
    set s := S / g
    set k := K / g
    have hSg : s * g = S := Nat.div_mul_cancel (Nat.gcd_dvd_left S K)
    have hKg : k * g = K := Nat.div_mul_cancel (Nat.gcd_dvd_right S K)
    have hs1 : 1 ≤ s := Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at hSg; omega)
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at hKg; omega)
    have hsk_lt : 3 ^ k < 2 ^ s := by
      by_contra hge
      have : (2 ^ s) ^ g ≤ (3 ^ k) ^ g := Nat.pow_le_pow_left (by omega) g
      rw [← pow_mul, ← pow_mul, hSg, hKg] at this; omega
    obtain ⟨_, h3k2, hcop, hopp⟩ := h23_prep s k hs1 hk1
    have hres := zero_zsigmondy_omega_general_w29 h3k2 hsk_lt hcop hopp hg_pos
    rw [← pow_mul, ← pow_mul, hSg, hKg] at hres
    exact hres
  -- Part (1b): 2^S < 3^K
  have h1b : ∀ S K : ℕ, 1 ≤ S → 1 ≤ K → 2 ^ S < 3 ^ K →
      let g := Nat.gcd S K
      g.primeFactorsList.length + (if 1 < 3 ^ (K / g) - 2 ^ (S / g) then 1 else 0) ≤
        (3 ^ K - 2 ^ S).primeFactors.card := by
    intro S K hS hK hlt g
    have hg_pos : 1 ≤ g := Nat.pos_of_ne_zero (by
      intro h0; have := (Nat.gcd_eq_zero_iff).mp h0; omega)
    set s := S / g
    set k := K / g
    have hSg : s * g = S := Nat.div_mul_cancel (Nat.gcd_dvd_left S K)
    have hKg : k * g = K := Nat.div_mul_cancel (Nat.gcd_dvd_right S K)
    have hs1 : 1 ≤ s := Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at hSg; omega)
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at hKg; omega)
    have hsk_lt : 2 ^ s < 3 ^ k := by
      by_contra hge
      have : (3 ^ k) ^ g ≤ (2 ^ s) ^ g := Nat.pow_le_pow_left (by omega) g
      rw [← pow_mul, ← pow_mul, hSg, hKg] at this; omega
    obtain ⟨h2s2, _, hcop, hopp⟩ := h23_prep s k hs1 hk1
    have hres := zero_zsigmondy_omega_general_w29 h2s2 hsk_lt hcop.symm hopp.symm hg_pos
    rw [← pow_mul, ← pow_mul, hSg, hKg] at hres
    exact hres
  -- Helper: g.primeFactorsList.length = 1 ↔ g.Prime
  have hOm1 : ∀ g : ℕ, 1 ≤ g → g.primeFactorsList.length = 1 → g.Prime := by
    intro g hg hlen
    have hprod := Nat.prod_primeFactorsList (by omega : g ≠ 0)
    cases hfl : g.primeFactorsList with
    | nil => rw [hfl] at hlen; simp at hlen
    | cons p rest =>
      rw [hfl] at hlen; simp at hlen
      subst hlen
      have hp : p.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hfl]; simp)
      rw [hfl, List.prod_singleton] at hprod
      rw [← hprod]; exact hp
  -- Part (2a): 3^K < 2^S, ω = 1
  have h2a : ∀ S K : ℕ, 1 ≤ S → 1 ≤ K → 3 ^ K < 2 ^ S → (2 ^ S - 3 ^ K).primeFactors.card = 1 →
      Nat.Coprime S K ∨ (∃ p : ℕ, p.Prime ∧ S = 2 * p ∧ K = p ∧ 2 ^ S - 3 ^ K = 4 ^ p - 3 ^ p) := by
    intro S K hS hK hlt hcard
    set g := Nat.gcd S K
    by_cases hg1 : g = 1
    · exact Or.inl hg1
    · right
      have hbd := h1a S K hS hK hlt
      rw [hcard] at hbd
      dsimp only at hbd
      change g.primeFactorsList.length + (if 1 < 2 ^ (S / g) - 3 ^ (K / g) then 1 else 0) ≤ 1 at hbd
      have hg_pos : 1 ≤ g := Nat.pos_of_ne_zero (by
        intro h0; have := (Nat.gcd_eq_zero_iff).mp h0; omega)
      have hg_ge2 : 2 ≤ g := by omega
      have hOm_ge1 : 1 ≤ g.primeFactorsList.length := by
        have hmem : g.minFac ∈ g.primeFactorsList :=
          Nat.mem_primeFactorsList (by omega) |>.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd g⟩
        exact List.length_pos_of_mem hmem
      have hOm_eq1 : g.primeFactorsList.length = 1 := by omega
      have hbase_le1 : ¬(1 < 2 ^ (S / g) - 3 ^ (K / g)) := by
        intro hgt; simp only [hgt, ↓reduceIte] at hbd; omega
      have hp : g.Prime := hOm1 g hg_pos hOm_eq1
      have hSg : (S / g) * g = S := Nat.div_mul_cancel (Nat.gcd_dvd_left S K)
      have hKg : (K / g) * g = K := Nat.div_mul_cancel (Nat.gcd_dvd_right S K)
      have hs1 : 1 ≤ S / g := Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at hSg; omega)
      have hk1 : 1 ≤ K / g := Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at hKg; omega)
      have hsk_lt : 3 ^ (K / g) < 2 ^ (S / g) := by
        by_contra hge
        have : (2 ^ (S / g)) ^ g ≤ (3 ^ (K / g)) ^ g := Nat.pow_le_pow_left (by omega) g
        rw [← pow_mul, ← pow_mul, hSg, hKg] at this; omega
      have hbase_eq1 : 2 ^ (S / g) - 3 ^ (K / g) = 1 := by omega
      obtain ⟨hs2, hk1_eq⟩ := (elementary_catalan_two_three_w29.1 (S / g) (K / g) hs1 hk1).mp hbase_eq1
      refine ⟨g, hp, by rw [← hSg, hs2], by rw [← hKg, hk1_eq, one_mul], ?_⟩
      rw [← hSg, ← hKg, hs2, hk1_eq, one_mul, pow_mul]; rfl
  -- Part (2b): 2^S < 3^K, ω = 1
  have h2b : ∀ S K : ℕ, 1 ≤ S → 1 ≤ K → 2 ^ S < 3 ^ K → (3 ^ K - 2 ^ S).primeFactors.card = 1 →
      Nat.Coprime S K ∨
        (∃ p : ℕ, p.Prime ∧ ((S = p ∧ K = p) ∨ (S = 3 * p ∧ K = 2 * p))) := by
    intro S K hS hK hlt hcard
    set g := Nat.gcd S K
    by_cases hg1 : g = 1
    · exact Or.inl hg1
    · right
      have hbd := h1b S K hS hK hlt
      rw [hcard] at hbd
      dsimp only at hbd
      change g.primeFactorsList.length + (if 1 < 3 ^ (K / g) - 2 ^ (S / g) then 1 else 0) ≤ 1 at hbd
      have hg_pos : 1 ≤ g := Nat.pos_of_ne_zero (by
        intro h0; have := (Nat.gcd_eq_zero_iff).mp h0; omega)
      have hg_ge2 : 2 ≤ g := by omega
      have hOm_ge1 : 1 ≤ g.primeFactorsList.length := by
        have hmem : g.minFac ∈ g.primeFactorsList :=
          Nat.mem_primeFactorsList (by omega) |>.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd g⟩
        exact List.length_pos_of_mem hmem
      have hOm_eq1 : g.primeFactorsList.length = 1 := by omega
      have hbase_le1 : ¬(1 < 3 ^ (K / g) - 2 ^ (S / g)) := by
        intro hgt; simp only [hgt, ↓reduceIte] at hbd; omega
      have hp : g.Prime := hOm1 g hg_pos hOm_eq1
      have hSg : (S / g) * g = S := Nat.div_mul_cancel (Nat.gcd_dvd_left S K)
      have hKg : (K / g) * g = K := Nat.div_mul_cancel (Nat.gcd_dvd_right S K)
      have hs1 : 1 ≤ S / g := Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at hSg; omega)
      have hk1 : 1 ≤ K / g := Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at hKg; omega)
      have hsk_lt : 2 ^ (S / g) < 3 ^ (K / g) := by
        by_contra hge
        have : (3 ^ (K / g)) ^ g ≤ (2 ^ (S / g)) ^ g := Nat.pow_le_pow_left (by omega) g
        rw [← pow_mul, ← pow_mul, hSg, hKg] at this; omega
      have hbase_eq1 : 3 ^ (K / g) - 2 ^ (S / g) = 1 := by omega
      rcases (elementary_catalan_two_three_w29.2 (S / g) (K / g) hs1 hk1).mp hbase_eq1 with
        ⟨hs1_eq, hk1_eq⟩ | ⟨hs3_eq, hk2_eq⟩
      · exact ⟨g, hp, Or.inl ⟨by rw [← hSg, hs1_eq, one_mul], by rw [← hKg, hk1_eq, one_mul]⟩⟩
      · exact ⟨g, hp, Or.inr ⟨by rw [← hSg, hs3_eq], by rw [← hKg, hk2_eq]⟩⟩
  -- Part (3): Zero-Exception ALL-m Prime-Power Denominator Rigidity ([LH2A]!)
  have h3 : ∀ {m : ℕ} (c : MCircuitW29 m),
      circuitSumDW29 c < circuitSumAW29 c ∧
      ((2 ^ (circuitSumAW29 c + circuitSumDW29 c) - 3 ^ (circuitSumAW29 c)).primeFactors.card = 1 →
        Nat.Coprime (circuitSumAW29 c + circuitSumDW29 c) (circuitSumAW29 c) ∧
        Nat.Coprime (circuitSumDW29 c) (circuitSumAW29 c)) := by
    intro m c
    have hltBK := circuit_sumD_lt_sumA_w29 c
    refine ⟨hltBK, fun hcard => ?_⟩
    have hK1 := circuit_sumA_pos_w29 c
    have hB1 := circuit_sumD_pos_w29 c
    have h32 := circuit_three_pow_lt_two_pow_w29 c
    rcases h2a (circuitSumAW29 c + circuitSumDW29 c) (circuitSumAW29 c) (by omega) hK1 h32 hcard with
      hcop | ⟨p, _, hS2p, hKp, _⟩
    · refine ⟨hcop, ?_⟩
      rwa [add_comm, Nat.coprime_add_self_left] at hcop
    · omega
  -- Part (4): 1-Circuit Coprime(K, d) & q = 3^e * p^r ⇒ 2 ∣ r
  have h4 : ∀ c : MCircuitW29 1,
      Nat.Coprime (c.a 0) (c.d 0) ∧ Nat.Coprime (c.a 0) (c.a 0 + c.d 0) ∧
      (∀ p r e : ℕ, (p % 8 = 5 ∨ p % 8 = 7) → 3 ≤ c.d 0 →
        valleyQuotW29 c 0 = 3 ^ e * p ^ r → 2 ∣ r) := by
    intro c
    set K := c.a 0
    set d := c.d 0
    have hK1 : 1 ≤ K := c.ha_pos 0
    have hd1 : 1 ≤ d := c.hd_pos 0
    have hsumA : circuitSumAW29 c = K := by dsimp only [circuitSumAW29]; simp [K]
    have hsumD : circuitSumDW29 c = d := by dsimp only [circuitSumDW29]; simp [d]
    have h32 : 3 ^ K < 2 ^ (K + d) := by rw [← hsumA, ← hsumD]; exact circuit_three_pow_lt_two_pow_w29 c
    -- Steiner identity for m = 1 directly from valley_q_plus_one_step_w29!
    have hst : valleyQuotW29 c 0 * (2 ^ (K + d) - 3 ^ K) = 2 ^ d - 1 := by
      have hs := valley_q_plus_one_step_w29 c 0
      have h0 : nextIdxW29 c.hm 0 = 0 := Subsingleton.elim _ _
      rw [h0] at hs
      change valleyQuotW29 c 0 * 2 ^ (K + d) = valleyQuotW29 c 0 * 3 ^ K + (2 ^ d - 1) at hs
      rw [Nat.mul_sub_left_distrib]
      omega
    have hcopKd : Nat.Coprime K d := by
      by_contra hnc
      set g := Nat.gcd K d
      have hg_pos : 1 ≤ g := Nat.pos_of_ne_zero (by
        intro h0; have := (Nat.gcd_eq_zero_iff).mp h0; omega)
      have hg2 : 2 ≤ g := by
        have hne1 : g ≠ 1 := hnc
        omega
      set u := K / g
      set v := d / g
      have hKu : g * u = K := Nat.mul_div_cancel' (Nat.gcd_dvd_left K d)
      have hdv : g * v = d := Nat.mul_div_cancel' (Nat.gcd_dvd_right K d)
      have hu1 : 1 ≤ u := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hKu; omega)
      have hv1 : 1 ≤ v := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hdv; omega)
      have huv_lt : 3 ^ u < 2 ^ (u + v) := by
        by_contra hge
        have : (2 ^ (u + v)) ^ g ≤ (3 ^ u) ^ g := Nat.pow_le_pow_left (by omega) g
        rw [← pow_mul, ← pow_mul, mul_comm (u + v) g, mul_add, hKu, hdv, mul_comm u g, hKu] at this
        omega
      have hbig := one_circuit_gcd_bound_w29 hg2 hu1 hv1 huv_lt
      rw [hdv, mul_add, hKu, hdv] at hbig
      have hq1 := valleyQuot_pos_w29 c 0
      have hle : 2 ^ (K + d) - 3 ^ K ≤ 2 ^ d - 1 := by
        calc 2 ^ (K + d) - 3 ^ K = 1 * (2 ^ (K + d) - 3 ^ K) := (one_mul _).symm
          _ ≤ valleyQuotW29 c 0 * (2 ^ (K + d) - 3 ^ K) := Nat.mul_le_mul_right _ hq1
          _ = 2 ^ d - 1 := hst
      omega
    have hcopKS : Nat.Coprime K (K + d) := by
      rwa [add_comm, Nat.coprime_add_self_right]
    refine ⟨hcopKd, hcopKS, ?_⟩
    intro p r e hp57 hd3 hq_eq
    have hstep := valley_q_step_w29 c 0
    change valleyQuotW29 c 0 * 3 ^ K - 1 = 2 ^ d * c.x (nextIdxW29 c.hm 0) at hstep
    have h8 : 8 ∣ 2 ^ d := Nat.pow_dvd_pow 2 hd3
    have hq3_m8 : (valleyQuotW29 c 0 * 3 ^ K) % 8 = 1 := by
      obtain ⟨t, ht⟩ := dvd_mul_of_dvd_left h8 (c.x (nextIdxW29 c.hm 0))
      have hqpos : 1 ≤ valleyQuotW29 c 0 * 3 ^ K := by
        have h1 := valleyQuot_pos_w29 c 0
        have h2 : 1 ≤ 3 ^ K := Nat.one_le_pow _ _ (by decide)
        exact Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by omega))
      have : valleyQuotW29 c 0 * 3 ^ K = 8 * t + 1 := by omega
      rw [this, Nat.mul_add_mod]
    have h3m8 : ∀ n : ℕ, (3 ^ n) % 8 = 1 ∨ (3 ^ n) % 8 = 3 := by
      intro n
      induction n with
      | zero => left; decide
      | succ n ihn => rw [pow_succ, Nat.mul_mod]; rcases ihn with h | h <;> rw [h] <;> decide
    have hq13 : valleyQuotW29 c 0 % 8 = 1 ∨ valleyQuotW29 c 0 % 8 = 3 := by
      rw [Nat.mul_mod] at hq3_m8
      rcases h3m8 K with h | h <;> rw [h] at hq3_m8 <;> omega
    by_contra hodd
    have hr_eq : r = 2 * (r / 2) + 1 := by omega
    have hp_sq_m8 : (p ^ 2) % 8 = 1 := by
      rw [sq, Nat.mul_mod]; rcases hp57 with h | h <;> rw [h]
    have hp_odd_m8 : (p ^ r) % 8 = 5 ∨ (p ^ r) % 8 = 7 := by
      rw [hr_eq, pow_succ, pow_mul, Nat.mul_mod]
      have hev_m8 : ∀ u : ℕ, ((p ^ 2) ^ u) % 8 = 1 := by
        intro u
        induction u with
        | zero => simp
        | succ u ihu => rw [pow_succ, Nat.mul_mod, ihu, hp_sq_m8]
      rw [hev_m8 (r / 2)]
      rcases hp57 with h | h <;> rw [h] <;> decide
    rw [hq_eq, Nat.mul_mod] at hq13
    rcases h3m8 e with h3v | h3v <;> rcases hp_odd_m8 with hpv | hpv <;>
      rw [h3v, hpv] at hq13 <;> omega
  exact ⟨h1a, h1b, h2a, h2b, h3, h4⟩

-- ============================================================================
-- §2. Universal `13`-Case ALL-`m` Prime & Prime-Power Valley-Divisor Table
--     (`3 ≤ p ≤ 31` + `{9, 25, 27, 49}` + ALL `p ≡ 3, 5 mod 8`, `0`-Census!)
-- ============================================================================

private lemma odd_mod_dvd_two_pow_sub_one_iff_orderOf_w29 {M d : ℕ} (hM3 : 3 ≤ M)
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

/-- Generic `orderOf (2 : ZMod M)` decision helper (1-liner per modulus!). -/
private def noSmallerPowTwoModW29 (M : ℕ) : ℕ → Bool
  | 0 => true
  | k' + 1 => ((2 ^ (k' + 1)) % M != 1) && noSmallerPowTwoModW29 M k'

private lemma noSmallerPowTwoModW29_sound (M n : ℕ) (h : noSmallerPowTwoModW29 M n = true) :
    ∀ k, 1 ≤ k → k ≤ n → (2 ^ k) % M ≠ 1 := by
  induction n with
  | zero => intro k h1 h0; omega
  | succ n' ih =>
    intro k h1 hle
    simp only [noSmallerPowTwoModW29, Bool.and_eq_true, bne_iff_ne] at h
    by_cases heq : k = n' + 1
    · subst heq; exact h.1
    · exact ih h.2 k h1 (by omega)

private lemma orderOf_two_eq_of_check_w29 (M e : ℕ) (hM3 : 3 ≤ M) (he : 1 ≤ e)
    (hpow : (2 ^ e) % M = 1) (hno : noSmallerPowTwoModW29 M (e - 1) = true) :
    orderOf (2 : ZMod M) = e := by
  have : NeZero M := ⟨by omega⟩
  have hmod_iff : ∀ k, (2 : ZMod M) ^ k = 1 ↔ (2 ^ k) % M = 1 := by
    intro k
    have h1 : ((2 ^ k : ℕ) : ZMod M) = ((1 : ℕ) : ZMod M) ↔ (2 ^ k) % M = 1 % M :=
      ZMod.natCast_eq_natCast_iff' (2 ^ k) 1 M
    rw [Nat.mod_eq_of_lt (by omega : 1 < M)] at h1
    simpa using h1
  have hd : orderOf (2 : ZMod M) ∣ e := orderOf_dvd_of_pow_eq_one ((hmod_iff e).mpr hpow)
  have hne0 : orderOf (2 : ZMod M) ≠ 0 := fun h => by rw [h, zero_dvd_iff] at hd; omega
  have hle : orderOf (2 : ZMod M) ≤ e := Nat.le_of_dvd (by omega) hd
  by_contra hne
  have hlt : orderOf (2 : ZMod M) ≤ e - 1 := by omega
  have h1 : (2 ^ orderOf (2 : ZMod M)) % M = 1 := (hmod_iff _).mp (pow_orderOf_eq_one _)
  exact noSmallerPowTwoModW29_sound M (e - 1) hno _ (Nat.pos_of_ne_zero hne0) hlt h1

private lemma orderOf_two_all14_w29 :
    orderOf (2 : ZMod 3) = 2 ∧ orderOf (2 : ZMod 5) = 4 ∧ orderOf (2 : ZMod 7) = 3 ∧
    orderOf (2 : ZMod 9) = 6 ∧ orderOf (2 : ZMod 11) = 10 ∧ orderOf (2 : ZMod 13) = 12 ∧
    orderOf (2 : ZMod 17) = 8 ∧ orderOf (2 : ZMod 19) = 18 ∧ orderOf (2 : ZMod 23) = 11 ∧
    orderOf (2 : ZMod 25) = 20 ∧ orderOf (2 : ZMod 27) = 18 ∧ orderOf (2 : ZMod 29) = 28 ∧
    orderOf (2 : ZMod 31) = 5 ∧ orderOf (2 : ZMod 49) = 21 := by
  refine ⟨
    orderOf_two_eq_of_check_w29 3 2 (by decide) (by decide) (by decide) (by decide),
    orderOf_two_eq_of_check_w29 5 4 (by decide) (by decide) (by decide) (by decide),
    orderOf_two_eq_of_check_w29 7 3 (by decide) (by decide) (by decide) (by decide),
    orderOf_two_eq_of_check_w29 9 6 (by decide) (by decide) (by decide) (by decide),
    orderOf_two_eq_of_check_w29 11 10 (by decide) (by decide) (by decide) (by decide),
    orderOf_two_eq_of_check_w29 13 12 (by decide) (by decide) (by decide) (by decide),
    orderOf_two_eq_of_check_w29 17 8 (by decide) (by decide) (by decide) (by decide),
    orderOf_two_eq_of_check_w29 19 18 (by decide) (by decide) (by decide) (by decide),
    orderOf_two_eq_of_check_w29 23 11 (by decide) (by decide) (by decide) (by decide),
    orderOf_two_eq_of_check_w29 25 20 (by decide) (by decide) (by decide) (by decide),
    orderOf_two_eq_of_check_w29 27 18 (by decide) (by decide) (by decide) (by decide),
    orderOf_two_eq_of_check_w29 29 28 (by decide) (by decide) (by decide) (by decide),
    orderOf_two_eq_of_check_w29 31 5 (by decide) (by decide) (by decide) (by decide),
    orderOf_two_eq_of_check_w29 49 21 (by decide) (by decide) (by decide) (by decide)⟩

private lemma common_odd_divisor_forces_orderOf_w29 {m : ℕ} (c : MCircuitW29 m)
    {M : ℕ} (hM3 : 3 ≤ M) (hModd : M % 2 = 1) (hall : ∀ j : Fin m, M ∣ (c.x j + 1)) :
    ∀ j : Fin m, orderOf (2 : ZMod M) ∣ c.d j := by
  intro j
  have h2nd : ¬(2 ∣ M) := by omega
  have hcop2 : Nat.Coprime M 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr h2nd).symm
  have hq : ∀ k : Fin m, M ∣ valleyQuotW29 c k := fun k => by
    have hk := hall k
    rw [valley_eq_w29 c k] at hk
    exact (hcop2.pow_right (c.a k)).dvd_of_dvd_mul_left hk
  have hstep := valley_q_plus_one_step_w29 c j
  have hL : M ∣ valleyQuotW29 c (nextIdxW29 c.hm j) * 2 ^ (c.a (nextIdxW29 c.hm j) + c.d j) :=
    dvd_mul_of_dvd_left (hq _) _
  have hR : M ∣ valleyQuotW29 c j * 3 ^ (c.a j) := dvd_mul_of_dvd_left (hq j) _
  rw [hstep] at hL
  exact (odd_mod_dvd_two_pow_sub_one_iff_orderOf_w29 hM3 hModd).mp ((Nat.dvd_add_right hR).mp hL)

private lemma prime_three_five_mod8_even_ord_w29 {p : ℕ} (hp : p.Prime)
    (hmod : p % 8 = 3 ∨ p % 8 = 5) : 2 ∣ orderOf (2 : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hnsq : ¬IsSquare (2 : ZMod p) := by
    rw [ZMod.exists_sq_eq_two_iff (by omega)]; omega
  by_contra hodd
  have he_eq : orderOf (2 : ZMod p) = 2 * (orderOf (2 : ZMod p) / 2) + 1 := by omega
  have hpow1 : (2 : ZMod p) ^ (2 * (orderOf (2 : ZMod p) / 2) + 1) = 1 := by
    rw [← he_eq]; exact pow_orderOf_eq_one _
  apply hnsq
  refine ⟨(2 : ZMod p) ^ (orderOf (2 : ZMod p) / 2 + 1), ?_⟩
  have hsq : (2 : ZMod p) ^ (orderOf (2 : ZMod p) / 2 + 1) *
      (2 : ZMod p) ^ (orderOf (2 : ZMod p) / 2 + 1) =
      (2 : ZMod p) ^ (2 * (orderOf (2 : ZMod p) / 2) + 1) * 2 := by
    rw [← pow_add, show orderOf (2 : ZMod p) / 2 + 1 + (orderOf (2 : ZMod p) / 2 + 1) =
      (2 * (orderOf (2 : ZMod p) / 2) + 1) + 1 by omega, pow_succ]
  rw [hsq, hpow1, one_mul]

/-- Forward modular `W`-accumulator for step-`t` list `[(a_0, e_0), ...]` (`d_j = t * e_j`). -/
private def stepWModStepW29 (t D : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → ℕ
  | [], W, _ => W
  | (a, e) :: rest, W, p2 =>
      let p3 := 3 ^ a
      let c := (p3 - 2 ^ a) % D
      stepWModStepW29 t D rest ((p3 * W + c * p2) % D) ((p2 * 2 ^ (a + t * e)) % D)

private lemma stepWModStep_circuit_zero_w29 {m : ℕ} (c : MCircuitW29 m) (t : ℕ)
    (e : Fin m → ℕ) (hde : ∀ j : Fin m, c.d j = t * e j) :
    let K := circuitSumAW29 c
    let B := circuitSumDW29 c
    let D := 2 ^ (K + B) - 3 ^ K
    stepWModStepW29 t D (List.ofFn (fun j : Fin m => (c.a j, e j))) 0 (1 % D) = 0 := by
  intro K B D
  have hD_pos : 1 ≤ D := by have := circuit_three_pow_lt_two_pow_w29 c; dsimp only [D, K, B]; omega
  have hinv : ∀ k ≤ m, ∃ Wk : ℕ,
      c.x (shiftIdxW29 c.hm ⟨0, by have := c.hm; omega⟩ k) *
        2 ^ (∑ r ∈ Finset.range k, (c.a (shiftIdxW29 c.hm ⟨0, by have := c.hm; omega⟩ r) +
          c.d (shiftIdxW29 c.hm ⟨0, by have := c.hm; omega⟩ r))) =
      3 ^ (∑ r ∈ Finset.range k, c.a (shiftIdxW29 c.hm ⟨0, by have := c.hm; omega⟩ r)) *
        c.x ⟨0, by have := c.hm; omega⟩ + Wk ∧
      stepWModStepW29 t D ((List.ofFn (fun j : Fin m => (c.a j, e j))).drop k)
        (Wk % D)
        ((2 ^ (∑ r ∈ Finset.range k, (c.a (shiftIdxW29 c.hm ⟨0, by have := c.hm; omega⟩ r) +
          c.d (shiftIdxW29 c.hm ⟨0, by have := c.hm; omega⟩ r)))) % D) =
      stepWModStepW29 t D (List.ofFn (fun j : Fin m => (c.a j, e j))) 0 (1 % D) := by
    intro k hk
    induction k with
    | zero => refine ⟨0, by simp [shiftIdx_zero_w29], by simp⟩
    | succ k ih =>
      obtain ⟨Wk, hWk, hstep_eq⟩ := ih (by omega)
      set j0 : Fin m := ⟨0, by have := c.hm; omega⟩
      set jk : Fin m := shiftIdxW29 c.hm j0 k
      have hjk_eq : jk = ⟨k, by omega⟩ := by
        apply Fin.ext; dsimp only [jk, shiftIdxW29, j0]; rw [zero_add, Nat.mod_eq_of_lt (by omega)]
      set Sk := ∑ r ∈ Finset.range k, (c.a (shiftIdxW29 c.hm j0 r) + c.d (shiftIdxW29 c.hm j0 r))
      set Ak := ∑ r ∈ Finset.range k, c.a (shiftIdxW29 c.hm j0 r)
      set Wnext := 3 ^ (c.a jk) * Wk + (3 ^ (c.a jk) - 2 ^ (c.a jk)) * 2 ^ Sk
      have hS_succ : ∑ r ∈ Finset.range (k + 1),
          (c.a (shiftIdxW29 c.hm j0 r) + c.d (shiftIdxW29 c.hm j0 r)) =
          Sk + (c.a jk + c.d jk) := Finset.sum_range_succ _ k
      have hA_succ : ∑ r ∈ Finset.range (k + 1), c.a (shiftIdxW29 c.hm j0 r) = Ak + c.a jk :=
        Finset.sum_range_succ _ k
      refine ⟨Wnext, ?_, ?_⟩
      · rw [hS_succ, hA_succ]
        have hs : c.x (nextIdxW29 c.hm jk) * 2 ^ (c.a jk + c.d jk) =
            3 ^ (c.a jk) * c.x jk + (3 ^ (c.a jk) - 2 ^ (c.a jk)) := c.hstep jk
        rw [shiftIdx_succ_w29] at hs
        have hL : c.x (shiftIdxW29 c.hm j0 (k + 1)) * 2 ^ (Sk + (c.a jk + c.d jk)) =
            (c.x (shiftIdxW29 c.hm j0 (k + 1)) * 2 ^ (c.a jk + c.d jk)) * 2 ^ Sk := by
          rw [pow_add]; ring
        rw [hL, hs, add_mul]
        have h1 : 3 ^ (c.a jk) * c.x jk * 2 ^ Sk = 3 ^ (c.a jk) * (c.x jk * 2 ^ Sk) := by ring
        rw [h1, hWk, mul_add]
        have h2 : 3 ^ (c.a jk) * (3 ^ Ak * c.x j0) = 3 ^ (Ak + c.a jk) * c.x j0 := by
          rw [pow_add]; ring
        rw [h2, add_assoc]
      · rw [← hstep_eq, hS_succ]
        have hdrop : (List.ofFn (fun j : Fin m => (c.a j, e j))).drop k =
            (c.a jk, e jk) :: (List.ofFn (fun j : Fin m => (c.a j, e j))).drop (k + 1) := by
          have hklt : k < (List.ofFn (fun j : Fin m => (c.a j, e j))).length := by simp; omega
          rw [List.drop_eq_getElem_cons hklt]
          congr 1; simp [hjk_eq]
        rw [hdrop]
        dsimp only [stepWModStepW29]
        have hWmod : (3 ^ (c.a jk) * (Wk % D) + ((3 ^ (c.a jk) - 2 ^ (c.a jk)) % D) * (2 ^ Sk % D)) % D =
            Wnext % D := by
          dsimp only [Wnext]
          have h1 : (3 ^ (c.a jk) * (Wk % D)) % D = (3 ^ (c.a jk) * Wk) % D := by
            rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          have h2 : (((3 ^ (c.a jk) - 2 ^ (c.a jk)) % D) * (2 ^ Sk % D)) % D =
              ((3 ^ (c.a jk) - 2 ^ (c.a jk)) * 2 ^ Sk) % D := by
            rw [Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod]
          rw [Nat.add_mod, h1, h2, ← Nat.add_mod]
        have hp2mod : ((2 ^ Sk % D) * 2 ^ (c.a jk + t * e jk)) % D =
            (2 ^ (Sk + (c.a jk + c.d jk))) % D := by
          rw [← hde jk, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_add]
        rw [hWmod, hp2mod]
  obtain ⟨Wm, hWm, hstep_m⟩ := hinv m (le_refl m)
  rw [shiftIdx_m_w29] at hWm
  have hsumA : ∑ r ∈ Finset.range m, c.a (shiftIdxW29 c.hm ⟨0, by have := c.hm; omega⟩ r) = K :=
    sum_shiftIdx_w29 c.hm c.a _
  have hsumS : ∑ r ∈ Finset.range m,
      (c.a (shiftIdxW29 c.hm ⟨0, by have := c.hm; omega⟩ r) +
       c.d (shiftIdxW29 c.hm ⟨0, by have := c.hm; omega⟩ r)) = K + B := by
    rw [Finset.sum_add_distrib, sum_shiftIdx_w29 c.hm c.a _, sum_shiftIdx_w29 c.hm c.d _]; rfl
  rw [hsumA, hsumS] at hWm
  have hWm_eq : Wm = c.x ⟨0, by have := c.hm; omega⟩ * D := by
    dsimp only [D]
    rw [Nat.mul_sub_left_distrib]
    have hlt : 3 ^ K < 2 ^ (K + B) := circuit_three_pow_lt_two_pow_w29 c
    have hle : c.x ⟨0, by have := c.hm; omega⟩ * 3 ^ K ≤ c.x ⟨0, by have := c.hm; omega⟩ * 2 ^ (K + B) :=
      Nat.mul_le_mul_left _ (le_of_lt hlt)
    have hcomm : 3 ^ K * c.x ⟨0, by have := c.hm; omega⟩ = c.x ⟨0, by have := c.hm; omega⟩ * 3 ^ K :=
      mul_comm _ _
    omega
  have hdrop_m : (List.ofFn (fun j : Fin m => (c.a j, e j))).drop m = [] := by
    rw [List.drop_eq_nil_iff]; simp
  rw [hdrop_m] at hstep_m
  dsimp only [stepWModStepW29] at hstep_m
  rw [← hstep_m, hWm_eq, Nat.mul_mod_left]

/-- Rotate an `m`-circuit so that index `0` is lex-max on `(d_j, a_j)`! -/
private lemma circuit_rotate_lexmax_w29 {m : ℕ} (c : MCircuitW29 m) :
    ∃ c' : MCircuitW29 m,
      circuitSumAW29 c' = circuitSumAW29 c ∧
      circuitSumDW29 c' = circuitSumDW29 c ∧
      (∀ t : ℕ, (∀ j : Fin m, t ∣ c.d j) → ∀ j : Fin m, t ∣ c'.d j) ∧
      ∀ j : Fin m,
        c'.d j < c'.d ⟨0, by have := c'.hm; omega⟩ ∨
        (c'.d j = c'.d ⟨0, by have := c'.hm; omega⟩ ∧ c'.a j ≤ c'.a ⟨0, by have := c'.hm; omega⟩) := by
  set M := circuitSumAW29 c + 1
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, by have := c.hm; omega⟩, Finset.mem_univ _⟩
  obtain ⟨j₀, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun k : Fin m => c.d k * M + c.a k) hne
  let sh : Fin m → Fin m := fun j => shiftIdxW29 c.hm j₀ j.1
  let c' : MCircuitW29 m :=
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
          apply Fin.ext; dsimp only [sh, shiftIdxW29]
          rw [Nat.mod_add_mod, add_assoc, Nat.add_mod_mod]
        rwa [hidx] at h }
  have hsumA : circuitSumAW29 c' = circuitSumAW29 c := by
    dsimp only [circuitSumAW29, c', sh]
    rw [Fin.sum_univ_eq_sum_range (fun r => c.a (shiftIdxW29 c.hm j₀ r)) m]
    exact sum_shiftIdx_w29 c.hm c.a j₀
  have hsumD : circuitSumDW29 c' = circuitSumDW29 c := by
    dsimp only [circuitSumDW29, c', sh]
    rw [Fin.sum_univ_eq_sum_range (fun r => c.d (shiftIdxW29 c.hm j₀ r)) m]
    exact sum_shiftIdx_w29 c.hm c.d j₀
  refine ⟨c', hsumA, hsumD, fun t ht j => ht (sh j), fun j => ?_⟩
  dsimp only [c', sh]
  have h0 : shiftIdxW29 c.hm j₀ 0 = j₀ := shiftIdx_zero_w29 c.hm j₀
  rw [h0]
  have hkey := hmax (shiftIdxW29 c.hm j₀ j.1) (Finset.mem_univ _)
  have ha_lt_M : ∀ k : Fin m, c.a k < M := fun k => by
    have hle : c.a k ≤ circuitSumAW29 c :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    dsimp only [M]; omega
  have h1 := ha_lt_M (shiftIdxW29 c.hm j₀ j.1)
  have h2 := ha_lt_M j₀
  by_cases hlt : c.d (shiftIdxW29 c.hm j₀ j.1) < c.d j₀
  · exact Or.inl hlt
  · right
    have hle : c.d (shiftIdxW29 c.hm j₀ j.1) ≤ c.d j₀ := by
      by_contra hgt
      have : (c.d j₀ + 1) * M ≤ c.d (shiftIdxW29 c.hm j₀ j.1) * M :=
        Nat.mul_le_mul_right M (by omega)
      nlinarith
    have heq : c.d (shiftIdxW29 c.hm j₀ j.1) = c.d j₀ := by omega
    rw [heq] at hkey
    exact ⟨heq, by omega⟩

/-- Pure structural lex-max step-`t` inner `e`-loop (`t ≥ 2` ⇒ zero trivial `(1,1)` loops!). -/
private def checkStepLoopEW29 (go : ℕ → ℕ → ℕ → ℕ → Bool)
    (t D remK remE e0 a0 W p2 aVal : ℕ) : ℕ → Bool
  | 0 => true
  | e' + 1 =>
    let eVal := e' + 1
    let okE : Bool :=
      if (eVal < e0) || (eVal == e0 && aVal ≤ a0) then
        go (remK - aVal) (remE - eVal) W ((p2 * 2 ^ (aVal + t * eVal)) % D)
      else true
    okE && checkStepLoopEW29 go t D remK remE e0 a0 W p2 aVal e'

private def checkStepLoopAW29 (go : ℕ → ℕ → ℕ → ℕ → Bool)
    (t D remK remE e0 a0 W p2 : ℕ) : ℕ → Bool
  | 0 => true
  | a' + 1 =>
    let aVal := a' + 1
    let okA : Bool :=
      if aVal == remK then
        if (remE < e0) || (remE == e0 && aVal ≤ a0) then
          let p3 := 3 ^ aVal
          let c := (p3 - 2 ^ aVal) % D
          let Wnext := (p3 * W + c * p2) % D
          go 0 0 Wnext ((p2 * 2 ^ (aVal + t * remE)) % D)
        else true
      else
        let p3 := 3 ^ aVal
        let c := (p3 - 2 ^ aVal) % D
        let Wnext := (p3 * W + c * p2) % D
        checkStepLoopEW29 go t D remK remE e0 a0 Wnext p2 aVal (min e0 (remE - 1))
    okA && checkStepLoopAW29 go t D remK remE e0 a0 W p2 a'

private def checkStepFuelW29 (t D e0 a0 : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, remK, remE, W, _ =>
      if remK == 0 && remE == 0 then W != 0 else false
  | fuel + 1, remK, remE, W, p2 =>
      if remK == 0 then
        if remE == 0 then W != 0 else true
      else if remE == 0 then true
      else if remK * e0 < remE then true
      else if remE == 1 then
        if 1 < e0 || remK ≤ a0 then
          let p3 := 3 ^ remK
          let c := (p3 - 2 ^ remK) % D
          ((p3 * W + c * p2) % D) != 0
        else true
      else
        checkStepLoopAW29 (checkStepFuelW29 t D e0 a0 fuel) t D remK remE e0 a0 W p2 remK

private def checkStepKBLoopE0W29 (t K E D a0 W1 : ℕ) : ℕ → Bool
  | 0 => true
  | e0' + 1 =>
    let eVal := e0' + 1
    checkStepFuelW29 t D eVal a0 (K - a0) (K - a0) (E - eVal) W1
      ((1 % D * 2 ^ (a0 + t * eVal)) % D) &&
    checkStepKBLoopE0W29 t K E D a0 W1 e0'

private def checkStepKBLoopA0W29 (t K E D : ℕ) : ℕ → Bool
  | 0 => true
  | a0' + 1 =>
    let aVal := a0' + 1
    let p3 := 3 ^ aVal
    let W1 := (p3 - 2 ^ aVal) % D
    let okA0 : Bool :=
      if aVal == K then
        W1 != 0
      else
        checkStepKBLoopE0W29 t K E D aVal W1 (E - 1)
    okA0 && checkStepKBLoopA0W29 t K E D a0'

private def checkStepKEW29 (t K E : ℕ) : Bool :=
  let B := t * E
  if K ≤ B then true
  else if E == 1 then
    let D := 2 ^ (K + B) - 3 ^ K
    ((3 ^ K - 2 ^ K) % D) != 0
  else checkStepKBLoopA0W29 t K E (2 ^ (K + B) - 3 ^ K) K

private def checkStepAllKW29 (t E : ℕ) : ℕ → Bool
  | 0 => true
  | K' + 1 => checkStepKEW29 t (K' + 1) E && checkStepAllKW29 t E K'

private lemma checkStepLoopEW29_sound (go : ℕ → ℕ → ℕ → ℕ → Bool)
    (t D remK remE e0 a0 W p2 aVal k : ℕ)
    (h : checkStepLoopEW29 go t D remK remE e0 a0 W p2 aVal k = true) :
    ∀ e, 1 ≤ e → e ≤ k → (e < e0 ∨ (e = e0 ∧ aVal ≤ a0)) →
      go (remK - aVal) (remE - e) W ((p2 * 2 ^ (aVal + t * e)) % D) = true := by
  induction k with
  | zero => intro e h1 h0 _; omega
  | succ k' ih =>
    intro e h1 hle hlex
    simp only [checkStepLoopEW29, Bool.and_eq_true] at h
    by_cases heq : e = k' + 1
    · subst heq
      have hcond : (decide (k' + 1 < e0) || ((k' + 1 == e0) && decide (aVal ≤ a0))) = true := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        exact hlex
      have h1 := h.1
      simp only [hcond, ↓reduceIte] at h1
      exact h1
    · exact ih h.2 e h1 (by omega) hlex

private lemma checkStepLoopAW29_sound (go : ℕ → ℕ → ℕ → ℕ → Bool)
    (t D remK remE e0 a0 W p2 n : ℕ)
    (h : checkStepLoopAW29 go t D remK remE e0 a0 W p2 n = true) :
    ∀ a, 1 ≤ a → a ≤ n →
      (if a == remK then
         if (remE < e0) || (remE == e0 && a ≤ a0) then
           let p3 := 3 ^ a
           let c := (p3 - 2 ^ a) % D
           let Wnext := (p3 * W + c * p2) % D
           go 0 0 Wnext ((p2 * 2 ^ (a + t * remE)) % D)
         else true
       else
         let p3 := 3 ^ a
         let c := (p3 - 2 ^ a) % D
         let Wnext := (p3 * W + c * p2) % D
         checkStepLoopEW29 go t D remK remE e0 a0 Wnext p2 a (min e0 (remE - 1))) = true := by
  induction n with
  | zero => intro a h1 h0; omega
  | succ n' ih =>
    intro a h1 hle
    simp only [checkStepLoopAW29, Bool.and_eq_true] at h
    by_cases heq : a = n' + 1
    · subst heq; exact h.1
    · exact ih h.2 a h1 (by omega)

private lemma checkStepFuelW29_sound (t D e0 a0 fuel : ℕ) :
    ∀ (remK remE W p2 : ℕ),
      remK ≤ fuel →
      checkStepFuelW29 t D e0 a0 fuel remK remE W p2 = true →
      ∀ (l : List (ℕ × ℕ)),
        (l.map Prod.fst).sum = remK →
        (l.map Prod.snd).sum = remE →
        (∀ p ∈ l, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ (p.2 < e0 ∨ (p.2 = e0 ∧ p.1 ≤ a0))) →
        stepWModStepW29 t D l W p2 ≠ 0 := by
  induction fuel with
  | zero =>
    intro remK remE W p2 hle hchk l hsumK hsumE hbounds
    have hK0 : remK = 0 := by omega
    subst hK0
    have hl_nil : l = [] := by
      cases l with
      | nil => rfl
      | cons p rest => have := (hbounds p (List.mem_cons_self ..)).1; simp at hsumK; omega
    subst hl_nil
    simp at hsumE; subst hsumE
    simp [checkStepFuelW29] at hchk
    simpa [stepWModStepW29] using hchk
  | succ fuel ih =>
    intro remK remE W p2 hle hchk l hsumK hsumE hbounds
    cases remK with
    | zero =>
      have hl_nil : l = [] := by
        cases l with
        | nil => rfl
        | cons p rest => have := (hbounds p (List.mem_cons_self ..)).1; simp at hsumK; omega
      subst hl_nil
      simp at hsumE; subst hsumE
      simp [checkStepFuelW29] at hchk
      simpa [stepWModStepW29] using hchk
    | succ remK' =>
      have hremE_pos : 1 ≤ remE := by
        cases l with
        | nil => simp at hsumK
        | cons p rest => have := (hbounds p (List.mem_cons_self ..)).2.1; simp at hsumE; omega
      have hlen_le : l.length ≤ remK' + 1 := by
        have hgen : ∀ xs : List (ℕ × ℕ), (∀ p ∈ xs, 1 ≤ p.1) → xs.length ≤ (xs.map Prod.fst).sum := by
          intro xs
          induction xs with
          | nil => intro _; simp
          | cons p rest ihr =>
            intro hb; simp only [List.length_cons, List.map_cons, List.sum_cons]
            have hp1 := hb p (List.mem_cons_self ..)
            have hih := ihr (fun q hq => hb q (List.mem_cons_of_mem p hq))
            omega
        rw [← hsumK]; exact hgen l (fun p hp => (hbounds p hp).1)
      have hremE_le : remE ≤ (remK' + 1) * e0 := by
        have hgen : ∀ xs : List (ℕ × ℕ), (∀ p ∈ xs, p.2 ≤ e0) → (xs.map Prod.snd).sum ≤ xs.length * e0 := by
          intro xs
          induction xs with
          | nil => intro _; simp
          | cons p rest ihr =>
            intro hb; simp only [List.map_cons, List.sum_cons, List.length_cons]
            have hp2 := hb p (List.mem_cons_self ..)
            have hih := ihr (fun q hq => hb q (List.mem_cons_of_mem p hq))
            rw [Nat.add_mul, one_mul]; omega
        have h1 : remE ≤ l.length * e0 := by
          rw [← hsumE]
          exact hgen l (fun p hp => by rcases (hbounds p hp).2.2 with h | ⟨h, _⟩ <;> omega)
        exact le_trans h1 (Nat.mul_le_mul_right e0 hlen_le)
      have hre0 : (remE == 0) = false := by simp; omega
      have hnotlt : ¬((remK' + 1) * e0 < remE) := by omega
      by_cases hre1 : remE = 1
      · subst hre1
        simp only [checkStepFuelW29, ↓reduceIte, beq_self_eq_true, hre0, Bool.false_eq_true, hnotlt] at hchk
        cases l with
        | nil => simp at hsumK
        | cons hd rest =>
          rcases hd with ⟨a1, e1⟩
          have hhd := hbounds (a1, e1) (List.mem_cons_self ..)
          simp only [List.map_cons, List.sum_cons] at hsumK hsumE
          have hrest_nil : rest = [] := by
            cases rest with
            | nil => rfl
            | cons q qr =>
              have := (hbounds q (List.mem_cons_of_mem _ (List.mem_cons_self ..))).2.1
              simp at hsumE; omega
          subst hrest_nil
          simp at hsumK hsumE
          have hcond : (decide (1 < e0) || decide (remK' + 1 ≤ a0)) = true := by
            simp only [Bool.or_eq_true, decide_eq_true_eq]
            rcases hhd.2.2 with hlt | ⟨heq, ha⟩
            · left; omega
            · right; omega
          rw [hcond] at hchk
          simp only [↓reduceIte] at hchk
          have hne : (3 ^ (remK' + 1) * W + (3 ^ (remK' + 1) - 2 ^ (remK' + 1)) % D * p2) % D ≠ 0 :=
            bne_iff_ne.mp hchk
          simpa [stepWModStepW29, hsumK] using hne
      · have hre1f : (remE == 1) = false := by simp; omega
        simp only [checkStepFuelW29, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          beq_iff_eq, hre0, hre1f, Bool.false_eq_true, hnotlt] at hchk
        cases l with
        | nil => simp at hsumK
        | cons hd rest =>
          rcases hd with ⟨a1, e1⟩
          have hhd := hbounds (a1, e1) (List.mem_cons_self ..)
          have hrest_b : ∀ p ∈ rest, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ (p.2 < e0 ∨ (p.2 = e0 ∧ p.1 ≤ a0)) :=
            fun p hp => hbounds p (List.mem_cons_of_mem _ hp)
          simp only [List.map_cons, List.sum_cons] at hsumK hsumE
          have ha1_le : a1 ≤ remK' + 1 := by omega
          have hokA := checkStepLoopAW29_sound (checkStepFuelW29 t D e0 a0 fuel) t D (remK' + 1)
            remE e0 a0 W p2 (remK' + 1) hchk a1 hhd.1 ha1_le
          dsimp only [stepWModStepW29]
          set p3 := 3 ^ a1
          set c0 := (p3 - 2 ^ a1) % D
          set Wnext := (p3 * W + c0 * p2) % D
          set p2next := (p2 * 2 ^ (a1 + t * e1)) % D
          by_cases ha_eq : a1 = remK' + 1
          · have hrest_nil : rest = [] := by
              cases rest with
              | nil => rfl
              | cons q qr => have := (hrest_b q (List.mem_cons_self ..)).1; simp at hsumK; omega
            subst hrest_nil
            simp at hsumE
            have hcond : ((remE < e0) || (remE == e0 && a1 ≤ a0)) = true := by
              rw [← hsumE]
              rcases hhd.2.2 with hlt | ⟨rfl, ha⟩
              · simp [hlt]
              · simp [ha]
            have hchk0 : checkStepFuelW29 t D e0 a0 fuel 0 0 Wnext p2next = true := by
              simp only [ha_eq, beq_self_eq_true, ↓reduceIte] at hokA
              rw [← ha_eq] at hokA
              simp only [hcond, ↓reduceIte] at hokA
              simpa [p2next, Wnext, p3, c0, hsumE] using hokA
            exact ih 0 0 Wnext p2next (Nat.zero_le _) hchk0 [] rfl rfl
              (fun _ h => absurd h List.not_mem_nil)
          · have hrest_ne : rest ≠ [] := by
              intro hemp; subst hemp; simp at hsumK; omega
            have he1_le_sub : e1 ≤ remE - 1 := by
              cases rest with
              | nil => exact absurd rfl hrest_ne
              | cons q qr => have := (hrest_b q (List.mem_cons_self ..)).2.1; simp at hsumE; omega
            have he1_le_e0 : e1 ≤ e0 := by rcases hhd.2.2 with h | ⟨h, _⟩ <;> omega
            have he1_le_hi : e1 ≤ min e0 (remE - 1) := le_min he1_le_e0 he1_le_sub
            have ha_ne : (a1 == remK' + 1) = false := by simp; omega
            simp only [ha_ne, Bool.false_eq_true, ↓reduceIte] at hokA
            have hchk_next := checkStepLoopEW29_sound (checkStepFuelW29 t D e0 a0 fuel) t D
              (remK' + 1) remE e0 a0 Wnext p2 a1 (min e0 (remE - 1)) hokA e1 hhd.2.1 he1_le_hi hhd.2.2
            exact ih (remK' + 1 - a1) (remE - e1) Wnext p2next (by omega) hchk_next
              rest (by omega) (by omega) hrest_b

private lemma checkStepKBLoopE0W29_sound (t K E D a0 W1 k : ℕ)
    (h : checkStepKBLoopE0W29 t K E D a0 W1 k = true) :
    ∀ e, 1 ≤ e → e ≤ k →
      checkStepFuelW29 t D e a0 (K - a0) (K - a0) (E - e) W1
        ((1 % D * 2 ^ (a0 + t * e)) % D) = true := by
  induction k with
  | zero => intro e h1 h0; omega
  | succ k' ih =>
    intro e h1 hle
    simp only [checkStepKBLoopE0W29, Bool.and_eq_true] at h
    by_cases heq : e = k' + 1
    · subst heq; exact h.1
    · exact ih h.2 e h1 (by omega)

private lemma checkStepKBLoopA0W29_sound (t K E D n : ℕ)
    (h : checkStepKBLoopA0W29 t K E D n = true) :
    ∀ a, 1 ≤ a → a ≤ n →
      (let p3 := 3 ^ a
       let W1 := (p3 - 2 ^ a) % D
       if a == K then W1 != 0 else checkStepKBLoopE0W29 t K E D a W1 (E - 1)) = true := by
  induction n with
  | zero => intro a h1 h0; omega
  | succ n' ih =>
    intro a h1 hle
    simp only [checkStepKBLoopA0W29, Bool.and_eq_true] at h
    by_cases heq : a = n' + 1
    · subst heq; exact h.1
    · exact ih h.2 a h1 (by omega)

private lemma checkStepAllKW29_sound_loop (t E n : ℕ) (h : checkStepAllKW29 t E n = true) :
    ∀ k, 1 ≤ k → k ≤ n → checkStepKEW29 t k E = true := by
  induction n with
  | zero => intro k h1 h0; omega
  | succ n' ih =>
    intro k h1 hle
    simp only [checkStepAllKW29, Bool.and_eq_true] at h
    by_cases heq : k = n' + 1
    · subst heq; exact h.1
    · exact ih h.2 k h1 (by omega)

private lemma checkStepAllKW29_sound (t E Kmax : ℕ) (ht : 2 ≤ t) (hE : 1 ≤ E)
    (hKbound : 2 ^ (Kmax + 1 + t * E) ≤ 3 ^ (Kmax + 1))
    (hchk : checkStepAllKW29 t E Kmax = true) :
    ∀ {m : ℕ} (c : MCircuitW29 m), (∀ j : Fin m, t ∣ c.d j) → circuitSumDW29 c ≠ t * E := by
  intro m c hdvd hsumD
  obtain ⟨c', _, hD', hdvd', hlex'⟩ := circuit_rotate_lexmax_w29 c
  have hdvd_c' : ∀ j : Fin m, t ∣ c'.d j := hdvd' t hdvd
  rw [hsumD] at hD'
  set K := circuitSumAW29 c'
  set B := t * E
  have hK1 : 1 ≤ K := circuit_sumA_pos_w29 c'
  have hBK : B < K := by rw [← hD']; exact circuit_sumD_lt_sumA_w29 c'
  have hlt : 3 ^ K < 2 ^ (K + B) := by rw [← hD']; exact circuit_three_pow_lt_two_pow_w29 c'
  have hK_le : K ≤ Kmax := by
    by_contra hgt
    have hmono : ∀ u, 2 ^ (Kmax + 1 + u + B) ≤ 3 ^ (Kmax + 1 + u) := by
      intro u
      induction u with
      | zero => simpa [B] using hKbound
      | succ u ih =>
        calc 2 ^ (Kmax + 1 + (u + 1) + B) = 2 * 2 ^ (Kmax + 1 + u + B) := by
              rw [show Kmax + 1 + (u + 1) + B = (Kmax + 1 + u + B) + 1 by omega, pow_succ]; ring
          _ ≤ 2 * 3 ^ (Kmax + 1 + u) := Nat.mul_le_mul_left 2 ih
          _ ≤ 3 * 3 ^ (Kmax + 1 + u) := Nat.mul_le_mul_right _ (by decide)
          _ = 3 ^ (Kmax + 1 + (u + 1)) := by
              rw [show Kmax + 1 + (u + 1) = (Kmax + 1 + u) + 1 by omega, pow_succ]; ring
    have hbad := hmono (K - (Kmax + 1))
    rw [show Kmax + 1 + (K - (Kmax + 1)) = K by omega] at hbad
    omega
  have hchkKE : checkStepKEW29 t K E = true := checkStepAllKW29_sound_loop t E Kmax hchk K hK1 hK_le
  have hnotle : ¬(K ≤ t * E) := by omega
  let e : Fin m → ℕ := fun j => c'.d j / t
  have hde : ∀ j : Fin m, c'.d j = t * e j := fun j => (Nat.mul_div_cancel' (hdvd_c' j)).symm
  have hsumE : ∑ j : Fin m, e j = E := by
    have hmul : t * ∑ j : Fin m, e j = t * E := by
      rw [Finset.mul_sum]
      calc ∑ j : Fin m, t * e j = ∑ j : Fin m, c'.d j := Finset.sum_congr rfl (fun j _ => (hde j).symm)
        _ = t * E := hD'
    exact Nat.mul_left_cancel (by omega) hmul
  have he_pos : ∀ j : Fin m, 1 ≤ e j := fun j => by
    have h1 := c'.hd_pos j
    have h2 := hde j
    exact Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at h2; omega)
  set D := 2 ^ (K + B) - 3 ^ K
  have hzero := stepWModStep_circuit_zero_w29 c' t e hde
  rw [hD'] at hzero
  set l := List.ofFn (fun j : Fin m => (c'.a j, e j))
  have hl_ne : l ≠ [] := by
    intro hemp; have : l.length = m := List.length_ofFn
    rw [hemp] at this; simp at this; have := c'.hm; omega
  cases hl : l with
  | nil => exact hl_ne hl
  | cons hd rest =>
    rcases hd with ⟨a0, e0⟩
    have hget0 : (a0, e0) = (c'.a ⟨0, by have := c'.hm; omega⟩, e ⟨0, by have := c'.hm; omega⟩) := by
      have h0lt : 0 < l.length := by dsimp only [l]; simp; exact c'.hm
      have h1 : l[0]'h0lt = (c'.a ⟨0, by have := c'.hm; omega⟩, e ⟨0, by have := c'.hm; omega⟩) := by
        dsimp only [l]; simp
      have h2 : l[0]'h0lt = (a0, e0) := by simp [hl]
      rw [← h2, h1]
    have ha0_eq : a0 = c'.a ⟨0, by have := c'.hm; omega⟩ := congrArg Prod.fst hget0
    have he0_eq : e0 = e ⟨0, by have := c'.hm; omega⟩ := congrArg Prod.snd hget0
    have hsumK_l : a0 + (rest.map Prod.fst).sum = K := by
      have h1 : (l.map Prod.fst).sum = K := by dsimp only [l]; rw [List.map_ofFn, List.sum_ofFn]; rfl
      rw [hl] at h1; simpa using h1
    have hsumE_l : e0 + (rest.map Prod.snd).sum = E := by
      have h1 : (l.map Prod.snd).sum = E := by dsimp only [l]; rw [List.map_ofFn, List.sum_ofFn]; exact hsumE
      rw [hl] at h1; simpa using h1
    have hrest_b : ∀ p ∈ rest, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ (p.2 < e0 ∨ (p.2 = e0 ∧ p.1 ≤ a0)) := by
      intro p hp
      have hp_l : p ∈ l := by rw [hl]; exact List.mem_cons_of_mem _ hp
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp_l
      dsimp only [l]; simp only [List.getElem_ofFn]
      refine ⟨c'.ha_pos _, he_pos _, ?_⟩
      have hlj := hlex' ⟨j, by simpa [l] using hj⟩
      have hd_j := hde ⟨j, by simpa [l] using hj⟩
      have hd_0 := hde ⟨0, by have := c'.hm; omega⟩
      rw [ha0_eq, he0_eq]
      rcases hlj with hlt_d | ⟨heq_d, hle_a⟩
      · left; rw [hd_j, hd_0] at hlt_d; exact Nat.lt_of_mul_lt_mul_left hlt_d
      · right; rw [hd_j, hd_0] at heq_d; exact ⟨Nat.mul_left_cancel (by omega) heq_d, hle_a⟩
    have ha0_pos : 1 ≤ a0 := by rw [ha0_eq]; exact c'.ha_pos _
    have he0_pos : 1 ≤ e0 := by rw [he0_eq]; exact he_pos _
    have ha0_le : a0 ≤ K := by omega
    rw [hl] at hzero
    dsimp only [stepWModStepW29] at hzero
    have hW1_eq : (3 ^ a0 * 0 + (3 ^ a0 - 2 ^ a0) % D * (1 % D)) % D = (3 ^ a0 - 2 ^ a0) % D := by
      rw [mul_zero, zero_add, Nat.mul_mod, Nat.mod_mod, Nat.mod_mod]
      have hD_pos : 1 ≤ D := by omega
      by_cases hD1 : D = 1
      · rw [hD1]; simp [Nat.mod_one]
      · rw [Nat.mod_eq_of_lt (by omega : 1 < D), mul_one, Nat.mod_mod]
    rw [hW1_eq] at hzero
    by_cases hE1_eq : E = 1
    · have hrest_nil : rest = [] := by
        cases rest with
        | nil => rfl
        | cons q qr => have := (hrest_b q (List.mem_cons_self ..)).2.1; simp at hsumE_l; omega
      subst hrest_nil
      simp only [List.map_nil, List.sum_nil, add_zero] at hsumK_l
      simp only [stepWModStepW29, hsumK_l] at hzero
      have hnotle1 : ¬(K ≤ t * 1) := by rwa [← hE1_eq]
      simp only [checkStepKEW29, hE1_eq, hnotle1, beq_self_eq_true, ↓reduceIte, bne_iff_ne] at hchkKE
      dsimp only [D, B] at hzero
      rw [hE1_eq] at hzero
      exact hchkKE hzero
    · have hE1f : (E == 1) = false := by simp; omega
      simp only [checkStepKEW29, hnotle, hE1f, Bool.false_eq_true, ↓reduceIte] at hchkKE
      have hokA0 := checkStepKBLoopA0W29_sound t K E D K hchkKE a0 ha0_pos ha0_le
      by_cases ha_eq : a0 = K
      · have hrest_nil : rest = [] := by
          cases rest with
          | nil => rfl
          | cons q qr => have := (hrest_b q (List.mem_cons_self ..)).1; simp at hsumK_l; omega
        subst hrest_nil
        simp only [ha_eq, beq_self_eq_true, ↓reduceIte, bne_iff_ne] at hokA0
        simp only [stepWModStepW29] at hzero
        rw [ha_eq] at hzero
        exact hokA0 hzero
      · have hrest_ne : rest ≠ [] := by intro hemp; subst hemp; simp at hsumK_l; omega
        have he0_le_sub : e0 ≤ E - 1 := by
          cases rest with
          | nil => exact absurd rfl hrest_ne
          | cons q qr => have := (hrest_b q (List.mem_cons_self ..)).2.1; simp at hsumE_l; omega
        have ha_ne : (a0 == K) = false := by simp; omega
        simp only [ha_ne, Bool.false_eq_true, ↓reduceIte] at hokA0
        have hchk_r := checkStepKBLoopE0W29_sound t K E D a0 ((3 ^ a0 - 2 ^ a0) % D) (E - 1) hokA0
          e0 he0_pos he0_le_sub
        exact checkStepFuelW29_sound t D e0 a0 (K - a0) (K - a0) (E - e0) _ _ (le_refl _) hchk_r
          rest (by omega) (by omega) hrest_b hzero

-- Clean chunked kernel certificates for ALL 13 divisibility / prime-power cases!
-- (t = 2: E = 1..5 => B ≥ 12)
private theorem cert_t2_E1_w29 : checkStepAllKW29 2 1 3 = true := by decide
private theorem cert_t2_E2_w29 : checkStepAllKW29 2 2 6 = true := by decide
private theorem cert_t2_E3_w29 : checkStepAllKW29 2 3 10 = true := by decide
private theorem cert_t2_E4_w29 : checkStepAllKW29 2 4 13 = true := by decide
private theorem cert_t2_E5_w29 : checkStepAllKW29 2 5 17 = true := by decide

-- (t = 3: E = 1..4 => B ≥ 15)
private theorem cert_t3_E1_w29 : checkStepAllKW29 3 1 5 = true := by decide
private theorem cert_t3_E2_w29 : checkStepAllKW29 3 2 10 = true := by decide
private theorem cert_t3_E3_w29 : checkStepAllKW29 3 3 15 = true := by decide
private theorem cert_t3_E4_w29 : checkStepAllKW29 3 4 20 = true := by decide

-- (t = 4: E = 1..4 => B ≥ 20)
private theorem cert_t4_E1_w29 : checkStepAllKW29 4 1 6 = true := by decide
private theorem cert_t4_E2_w29 : checkStepAllKW29 4 2 13 = true := by decide
private theorem cert_t4_E3_w29 : checkStepAllKW29 4 3 20 = true := by decide
private theorem cert_t4_E4_w29 : checkStepAllKW29 4 4 27 = true := by decide

-- (t = 5: E = 1..3 => B ≥ 20)
private theorem cert_t5_E1_w29 : checkStepAllKW29 5 1 8 = true := by decide
private theorem cert_t5_E2_w29 : checkStepAllKW29 5 2 17 = true := by decide
private theorem cert_t5_E3_w29 : checkStepAllKW29 5 3 25 = true := by decide

-- (t = 6: E = 1..3 => B ≥ 24)
private theorem cert_t6_E1_w29 : checkStepAllKW29 6 1 10 = true := by decide
private theorem cert_t6_E2_w29 : checkStepAllKW29 6 2 20 = true := by decide
private theorem cert_t6_E3_w29 : checkStepAllKW29 6 3 30 = true := by decide

-- (t = 8: E = 1..3 => B ≥ 32)
private theorem cert_t8_E1_w29 : checkStepAllKW29 8 1 13 = true := by decide
private theorem cert_t8_E2_w29 : checkStepAllKW29 8 2 27 = true := by decide
private theorem cert_t8_E3_w29 : checkStepAllKW29 8 3 41 = true := by decide

-- (t = 10, 11, 12, 18, 20, 21: E = 1..2; t = 28: E = 1)
private theorem cert_t10_E1_w29 : checkStepAllKW29 10 1 17 = true := by decide
private theorem cert_t10_E2_w29 : checkStepAllKW29 10 2 34 = true := by decide
private theorem cert_t11_E1_w29 : checkStepAllKW29 11 1 18 = true := by decide
private theorem cert_t11_E2_w29 : checkStepAllKW29 11 2 37 = true := by decide
private theorem cert_t12_E1_w29 : checkStepAllKW29 12 1 20 = true := by decide
private theorem cert_t12_E2_w29 : checkStepAllKW29 12 2 41 = true := by decide
private theorem cert_t18_E1_w29 : checkStepAllKW29 18 1 30 = true := by decide
private theorem cert_t18_E2_w29 : checkStepAllKW29 18 2 61 = true := by decide
private theorem cert_t20_E1_w29 : checkStepAllKW29 20 1 34 = true := by decide
private theorem cert_t20_E2_w29 : checkStepAllKW29 20 2 68 = true := by decide
private theorem cert_t21_E1_w29 : checkStepAllKW29 21 1 35 = true := by decide
private theorem cert_t21_E2_w29 : checkStepAllKW29 21 2 71 = true := by decide
private theorem cert_t28_E1_w29 : checkStepAllKW29 28 1 47 = true := by decide

private lemma step_sumD_dvd_w29 {m : ℕ} (c : MCircuitW29 m) {t : ℕ}
    (ht : ∀ j : Fin m, t ∣ c.d j) :
    ∃ E : ℕ, 1 ≤ E ∧ circuitSumDW29 c = t * E := by
  have hdvd : t ∣ circuitSumDW29 c := Finset.dvd_sum (fun j _ => ht j)
  obtain ⟨E, hE⟩ := hdvd
  have hB1 := circuit_sumD_pos_w29 c
  have hE1 : 1 ≤ E := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hE; omega)
  exact ⟨E, hE1, hE⟩

/-- **HEADLINE THEOREM 2 — COMPLETE `0`-CENSUS `13`-CASE ALL-`m` PRIME & PRIME-POWER
VALLEY-DIVISOR EXCESS LOWER-BOUND TABLE (`[LC2]` + `[LD2]` + `[LE2]`, ALL `9` Primes
`5 ≤ p ≤ 31` + `{3, 9, 27, 25, 49}` + EVERY Prime `p ≡ 3, 5 mod 8`!)**:
For EVERY `m ≥ 1` and EVERY nontrivial `3x + 1` `m`-circuit `c` (ZERO Baker, ZERO census!):
- `∀ j, 2 ∣ c.d j` (incl. `∀ j, 3 ∣ x_j + 1` AND `∀ j, p ∣ x_j + 1` for ANY prime `p ≡ 3, 5 mod 8`!) `⇒ 12 ≤ B ∧ 13 ≤ K`
- `∀ j, 3 ∣ c.d j` (incl. `∀ j, 7 ∣ x_j + 1`) `⇒ 15 ≤ B ∧ 16 ≤ K`
- `∀ j, 4 ∣ c.d j` (incl. `∀ j, 5 ∣ x_j + 1`) `⇒ 20 ≤ B ∧ 21 ≤ K`
- `∀ j, 5 ∣ c.d j` (incl. `∀ j, 31 ∣ x_j + 1`) `⇒ 20 ≤ B ∧ 21 ≤ K`
- `∀ j, 6 ∣ c.d j` (incl. `∀ j, 9 ∣ x_j + 1`) `⇒ 24 ≤ B ∧ 25 ≤ K`
- `∀ j, 8 ∣ c.d j` (incl. `∀ j, 17 ∣ x_j + 1`) `⇒ 32 ≤ B ∧ 33 ≤ K`
- `∀ j, 10 ∣ c.d j` (incl. `∀ j, 11 ∣ x_j + 1`) `⇒ 30 ≤ B ∧ 31 ≤ K`
- `∀ j, 11 ∣ c.d j` (incl. `∀ j, 23 ∣ x_j + 1`) `⇒ 33 ≤ B ∧ 34 ≤ K`
- `∀ j, 12 ∣ c.d j` (incl. `∀ j, 13 ∣ x_j + 1`) `⇒ 36 ≤ B ∧ 37 ≤ K`
- `∀ j, 18 ∣ c.d j` (incl. `∀ j, 19 ∣ x_j + 1` AND `∀ j, 27 ∣ x_j + 1`) `⇒ 54 ≤ B ∧ 55 ≤ K`
- `∀ j, 20 ∣ c.d j` (incl. `∀ j, 25 ∣ x_j + 1`) `⇒ 60 ≤ B ∧ 61 ≤ K`
- `∀ j, 21 ∣ c.d j` (incl. `∀ j, 49 ∣ x_j + 1`) `⇒ 63 ≤ B ∧ 64 ≤ K`
- `∀ j, 28 ∣ c.d j` (incl. `∀ j, 29 ∣ x_j + 1`) `⇒ 56 ≤ B ∧ 57 ≤ K`! -/
theorem universal_zero_census_thirteen_case_prime_and_prime_power_valley_divisor_table
    {m : ℕ} (c : MCircuitW29 m) :
    -- (A) All 13 step-t divisibility lower bounds on B = ∑ d_j
    ((∀ j : Fin m, 2 ∣ c.d j) → 12 ≤ circuitSumDW29 c ∧ 13 ≤ circuitSumAW29 c) ∧
    ((∀ j : Fin m, 3 ∣ c.d j) → 15 ≤ circuitSumDW29 c ∧ 16 ≤ circuitSumAW29 c) ∧
    ((∀ j : Fin m, 4 ∣ c.d j) → 20 ≤ circuitSumDW29 c ∧ 21 ≤ circuitSumAW29 c) ∧
    ((∀ j : Fin m, 5 ∣ c.d j) → 20 ≤ circuitSumDW29 c ∧ 21 ≤ circuitSumAW29 c) ∧
    ((∀ j : Fin m, 6 ∣ c.d j) → 24 ≤ circuitSumDW29 c ∧ 25 ≤ circuitSumAW29 c) ∧
    ((∀ j : Fin m, 8 ∣ c.d j) → 32 ≤ circuitSumDW29 c ∧ 33 ≤ circuitSumAW29 c) ∧
    ((∀ j : Fin m, 10 ∣ c.d j) → 30 ≤ circuitSumDW29 c ∧ 31 ≤ circuitSumAW29 c) ∧
    ((∀ j : Fin m, 11 ∣ c.d j) → 33 ≤ circuitSumDW29 c ∧ 34 ≤ circuitSumAW29 c) ∧
    ((∀ j : Fin m, 12 ∣ c.d j) → 36 ≤ circuitSumDW29 c ∧ 37 ≤ circuitSumAW29 c) ∧
    ((∀ j : Fin m, 18 ∣ c.d j) → 54 ≤ circuitSumDW29 c ∧ 55 ≤ circuitSumAW29 c) ∧
    ((∀ j : Fin m, 20 ∣ c.d j) → 60 ≤ circuitSumDW29 c ∧ 61 ≤ circuitSumAW29 c) ∧
    ((∀ j : Fin m, 21 ∣ c.d j) → 63 ≤ circuitSumDW29 c ∧ 64 ≤ circuitSumAW29 c) ∧
    ((∀ j : Fin m, 28 ∣ c.d j) → 56 ≤ circuitSumDW29 c ∧ 57 ≤ circuitSumAW29 c) ∧
    -- (B) Direct valley-divisor bounds for ALL 9 primes 5 ≤ p ≤ 31 + {3, 9, 25, 27, 49} + ALL p ≡ 3, 5 mod 8!
    ((∀ j : Fin m, 3 ∣ (c.x j + 1)) → 12 ≤ circuitSumDW29 c) ∧
    ((∀ p : ℕ, p.Prime → (p % 8 = 3 ∨ p % 8 = 5) → (∀ j : Fin m, p ∣ (c.x j + 1)) →
      12 ≤ circuitSumDW29 c ∧ 13 ≤ circuitSumAW29 c)) ∧
    ((∀ j : Fin m, 5 ∣ (c.x j + 1)) → 20 ≤ circuitSumDW29 c) ∧
    ((∀ j : Fin m, 7 ∣ (c.x j + 1)) → 15 ≤ circuitSumDW29 c) ∧
    ((∀ j : Fin m, 9 ∣ (c.x j + 1)) → 24 ≤ circuitSumDW29 c) ∧
    ((∀ j : Fin m, 11 ∣ (c.x j + 1)) → 30 ≤ circuitSumDW29 c) ∧
    ((∀ j : Fin m, 13 ∣ (c.x j + 1)) → 36 ≤ circuitSumDW29 c) ∧
    ((∀ j : Fin m, 17 ∣ (c.x j + 1)) → 32 ≤ circuitSumDW29 c) ∧
    ((∀ j : Fin m, 19 ∣ (c.x j + 1)) → 54 ≤ circuitSumDW29 c) ∧
    ((∀ j : Fin m, 23 ∣ (c.x j + 1)) → 33 ≤ circuitSumDW29 c) ∧
    ((∀ j : Fin m, 25 ∣ (c.x j + 1)) → 60 ≤ circuitSumDW29 c) ∧
    ((∀ j : Fin m, 27 ∣ (c.x j + 1)) → 54 ≤ circuitSumDW29 c) ∧
    ((∀ j : Fin m, 29 ∣ (c.x j + 1)) → 56 ≤ circuitSumDW29 c) ∧
    ((∀ j : Fin m, 31 ∣ (c.x j + 1)) → 20 ≤ circuitSumDW29 c) ∧
    ((∀ j : Fin m, 49 ∣ (c.x j + 1)) → 63 ≤ circuitSumDW29 c) := by
  have hBK := circuit_sumD_lt_sumA_w29 c
  have ht2 : (∀ j : Fin m, 2 ∣ c.d j) → 12 ≤ circuitSumDW29 c ∧ 13 ≤ circuitSumAW29 c := by
    intro hd; obtain ⟨E, hE1, hB⟩ := step_sumD_dvd_w29 c hd
    have hE6 : 6 ≤ E := by
      by_contra hlt
      have hcases : E = 1 ∨ E = 2 ∨ E = 3 ∨ E = 4 ∨ E = 5 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl
      · exact checkStepAllKW29_sound 2 1 3 (by decide) (by decide) (by decide) cert_t2_E1_w29 c hd hB
      · exact checkStepAllKW29_sound 2 2 6 (by decide) (by decide) (by decide) cert_t2_E2_w29 c hd hB
      · exact checkStepAllKW29_sound 2 3 10 (by decide) (by decide) (by decide) cert_t2_E3_w29 c hd hB
      · exact checkStepAllKW29_sound 2 4 13 (by decide) (by decide) (by decide) cert_t2_E4_w29 c hd hB
      · exact checkStepAllKW29_sound 2 5 17 (by decide) (by decide) (by decide) cert_t2_E5_w29 c hd hB
    omega
  have ht3 : (∀ j : Fin m, 3 ∣ c.d j) → 15 ≤ circuitSumDW29 c ∧ 16 ≤ circuitSumAW29 c := by
    intro hd; obtain ⟨E, hE1, hB⟩ := step_sumD_dvd_w29 c hd
    have hE5 : 5 ≤ E := by
      by_contra hlt
      have hcases : E = 1 ∨ E = 2 ∨ E = 3 ∨ E = 4 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · exact checkStepAllKW29_sound 3 1 5 (by decide) (by decide) (by decide) cert_t3_E1_w29 c hd hB
      · exact checkStepAllKW29_sound 3 2 10 (by decide) (by decide) (by decide) cert_t3_E2_w29 c hd hB
      · exact checkStepAllKW29_sound 3 3 15 (by decide) (by decide) (by decide) cert_t3_E3_w29 c hd hB
      · exact checkStepAllKW29_sound 3 4 20 (by decide) (by decide) (by decide) cert_t3_E4_w29 c hd hB
    omega
  have ht4 : (∀ j : Fin m, 4 ∣ c.d j) → 20 ≤ circuitSumDW29 c ∧ 21 ≤ circuitSumAW29 c := by
    intro hd; obtain ⟨E, hE1, hB⟩ := step_sumD_dvd_w29 c hd
    have hE5 : 5 ≤ E := by
      by_contra hlt
      have hcases : E = 1 ∨ E = 2 ∨ E = 3 ∨ E = 4 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · exact checkStepAllKW29_sound 4 1 6 (by decide) (by decide) (by decide) cert_t4_E1_w29 c hd hB
      · exact checkStepAllKW29_sound 4 2 13 (by decide) (by decide) (by decide) cert_t4_E2_w29 c hd hB
      · exact checkStepAllKW29_sound 4 3 20 (by decide) (by decide) (by decide) cert_t4_E3_w29 c hd hB
      · exact checkStepAllKW29_sound 4 4 27 (by decide) (by decide) (by decide) cert_t4_E4_w29 c hd hB
    omega
  have ht5 : (∀ j : Fin m, 5 ∣ c.d j) → 20 ≤ circuitSumDW29 c ∧ 21 ≤ circuitSumAW29 c := by
    intro hd; obtain ⟨E, hE1, hB⟩ := step_sumD_dvd_w29 c hd
    have hE4 : 4 ≤ E := by
      by_contra hlt
      have hcases : E = 1 ∨ E = 2 ∨ E = 3 := by omega
      rcases hcases with rfl | rfl | rfl
      · exact checkStepAllKW29_sound 5 1 8 (by decide) (by decide) (by decide) cert_t5_E1_w29 c hd hB
      · exact checkStepAllKW29_sound 5 2 17 (by decide) (by decide) (by decide) cert_t5_E2_w29 c hd hB
      · exact checkStepAllKW29_sound 5 3 25 (by decide) (by decide) (by decide) cert_t5_E3_w29 c hd hB
    omega
  have ht6 : (∀ j : Fin m, 6 ∣ c.d j) → 24 ≤ circuitSumDW29 c ∧ 25 ≤ circuitSumAW29 c := by
    intro hd; obtain ⟨E, hE1, hB⟩ := step_sumD_dvd_w29 c hd
    have hE4 : 4 ≤ E := by
      by_contra hlt
      have hcases : E = 1 ∨ E = 2 ∨ E = 3 := by omega
      rcases hcases with rfl | rfl | rfl
      · exact checkStepAllKW29_sound 6 1 10 (by decide) (by decide) (by decide) cert_t6_E1_w29 c hd hB
      · exact checkStepAllKW29_sound 6 2 20 (by decide) (by decide) (by decide) cert_t6_E2_w29 c hd hB
      · exact checkStepAllKW29_sound 6 3 30 (by decide) (by decide) (by decide) cert_t6_E3_w29 c hd hB
    omega
  have ht8 : (∀ j : Fin m, 8 ∣ c.d j) → 32 ≤ circuitSumDW29 c ∧ 33 ≤ circuitSumAW29 c := by
    intro hd; obtain ⟨E, hE1, hB⟩ := step_sumD_dvd_w29 c hd
    have hE4 : 4 ≤ E := by
      by_contra hlt
      have hcases : E = 1 ∨ E = 2 ∨ E = 3 := by omega
      rcases hcases with rfl | rfl | rfl
      · exact checkStepAllKW29_sound 8 1 13 (by decide) (by decide) (by decide) cert_t8_E1_w29 c hd hB
      · exact checkStepAllKW29_sound 8 2 27 (by decide) (by decide) (by decide) cert_t8_E2_w29 c hd hB
      · exact checkStepAllKW29_sound 8 3 41 (by decide) (by decide) (by decide) cert_t8_E3_w29 c hd hB
    omega
  have ht10 : (∀ j : Fin m, 10 ∣ c.d j) → 30 ≤ circuitSumDW29 c ∧ 31 ≤ circuitSumAW29 c := by
    intro hd; obtain ⟨E, hE1, hB⟩ := step_sumD_dvd_w29 c hd
    have hE3 : 3 ≤ E := by
      by_contra hlt
      have hcases : E = 1 ∨ E = 2 := by omega
      rcases hcases with rfl | rfl
      · exact checkStepAllKW29_sound 10 1 17 (by decide) (by decide) (by decide) cert_t10_E1_w29 c hd hB
      · exact checkStepAllKW29_sound 10 2 34 (by decide) (by decide) (by decide) cert_t10_E2_w29 c hd hB
    omega
  have ht11 : (∀ j : Fin m, 11 ∣ c.d j) → 33 ≤ circuitSumDW29 c ∧ 34 ≤ circuitSumAW29 c := by
    intro hd; obtain ⟨E, hE1, hB⟩ := step_sumD_dvd_w29 c hd
    have hE3 : 3 ≤ E := by
      by_contra hlt
      have hcases : E = 1 ∨ E = 2 := by omega
      rcases hcases with rfl | rfl
      · exact checkStepAllKW29_sound 11 1 18 (by decide) (by decide) (by decide) cert_t11_E1_w29 c hd hB
      · exact checkStepAllKW29_sound 11 2 37 (by decide) (by decide) (by decide) cert_t11_E2_w29 c hd hB
    omega
  have ht12 : (∀ j : Fin m, 12 ∣ c.d j) → 36 ≤ circuitSumDW29 c ∧ 37 ≤ circuitSumAW29 c := by
    intro hd; obtain ⟨E, hE1, hB⟩ := step_sumD_dvd_w29 c hd
    have hE3 : 3 ≤ E := by
      by_contra hlt
      have hcases : E = 1 ∨ E = 2 := by omega
      rcases hcases with rfl | rfl
      · exact checkStepAllKW29_sound 12 1 20 (by decide) (by decide) (by decide) cert_t12_E1_w29 c hd hB
      · exact checkStepAllKW29_sound 12 2 41 (by decide) (by decide) (by decide) cert_t12_E2_w29 c hd hB
    omega
  have ht18 : (∀ j : Fin m, 18 ∣ c.d j) → 54 ≤ circuitSumDW29 c ∧ 55 ≤ circuitSumAW29 c := by
    intro hd; obtain ⟨E, hE1, hB⟩ := step_sumD_dvd_w29 c hd
    have hE3 : 3 ≤ E := by
      by_contra hlt
      have hcases : E = 1 ∨ E = 2 := by omega
      rcases hcases with rfl | rfl
      · exact checkStepAllKW29_sound 18 1 30 (by decide) (by decide) (by decide) cert_t18_E1_w29 c hd hB
      · exact checkStepAllKW29_sound 18 2 61 (by decide) (by decide) (by decide) cert_t18_E2_w29 c hd hB
    omega
  have ht20 : (∀ j : Fin m, 20 ∣ c.d j) → 60 ≤ circuitSumDW29 c ∧ 61 ≤ circuitSumAW29 c := by
    intro hd; obtain ⟨E, hE1, hB⟩ := step_sumD_dvd_w29 c hd
    have hE3 : 3 ≤ E := by
      by_contra hlt
      have hcases : E = 1 ∨ E = 2 := by omega
      rcases hcases with rfl | rfl
      · exact checkStepAllKW29_sound 20 1 34 (by decide) (by decide) (by decide) cert_t20_E1_w29 c hd hB
      · exact checkStepAllKW29_sound 20 2 68 (by decide) (by decide) (by decide) cert_t20_E2_w29 c hd hB
    omega
  have ht21 : (∀ j : Fin m, 21 ∣ c.d j) → 63 ≤ circuitSumDW29 c ∧ 64 ≤ circuitSumAW29 c := by
    intro hd; obtain ⟨E, hE1, hB⟩ := step_sumD_dvd_w29 c hd
    have hE3 : 3 ≤ E := by
      by_contra hlt
      have hcases : E = 1 ∨ E = 2 := by omega
      rcases hcases with rfl | rfl
      · exact checkStepAllKW29_sound 21 1 35 (by decide) (by decide) (by decide) cert_t21_E1_w29 c hd hB
      · exact checkStepAllKW29_sound 21 2 71 (by decide) (by decide) (by decide) cert_t21_E2_w29 c hd hB
    omega
  have ht28 : (∀ j : Fin m, 28 ∣ c.d j) → 56 ≤ circuitSumDW29 c ∧ 57 ≤ circuitSumAW29 c := by
    intro hd; obtain ⟨E, hE1, hB⟩ := step_sumD_dvd_w29 c hd
    have hE2 : 2 ≤ E := by
      by_contra hlt
      have hEeq1 : E = 1 := by omega
      subst hEeq1
      exact checkStepAllKW29_sound 28 1 47 (by decide) (by decide) (by decide) cert_t28_E1_w29 c hd hB
    omega
  obtain ⟨ho3, ho5, ho7, ho9, ho11, ho13, ho17, ho19, ho23, ho25, ho27, ho29, ho31, ho49⟩ :=
    orderOf_two_all14_w29
  refine ⟨ht2, ht3, ht4, ht5, ht6, ht8, ht10, ht11, ht12, ht18, ht20, ht21, ht28,
    fun h => (ht2 (by simpa [ho3] using common_odd_divisor_forces_orderOf_w29 c (by decide) (by decide) h)).1,
    fun p hp hmod hall => ht2 (fun j => dvd_trans (prime_three_five_mod8_even_ord_w29 hp hmod)
      (common_odd_divisor_forces_orderOf_w29 c (by omega) (by omega) hall j)),
    fun h => (ht4 (by simpa [ho5] using common_odd_divisor_forces_orderOf_w29 c (by decide) (by decide) h)).1,
    fun h => (ht3 (by simpa [ho7] using common_odd_divisor_forces_orderOf_w29 c (by decide) (by decide) h)).1,
    fun h => (ht6 (by simpa [ho9] using common_odd_divisor_forces_orderOf_w29 c (by decide) (by decide) h)).1,
    fun h => (ht10 (by simpa [ho11] using common_odd_divisor_forces_orderOf_w29 c (by decide) (by decide) h)).1,
    fun h => (ht12 (by simpa [ho13] using common_odd_divisor_forces_orderOf_w29 c (by decide) (by decide) h)).1,
    fun h => (ht8 (by simpa [ho17] using common_odd_divisor_forces_orderOf_w29 c (by decide) (by decide) h)).1,
    fun h => (ht18 (by simpa [ho19] using common_odd_divisor_forces_orderOf_w29 c (by decide) (by decide) h)).1,
    fun h => (ht11 (by simpa [ho23] using common_odd_divisor_forces_orderOf_w29 c (by decide) (by decide) h)).1,
    fun h => (ht20 (by simpa [ho25] using common_odd_divisor_forces_orderOf_w29 c (by decide) (by decide) h)).1,
    fun h => (ht18 (by simpa [ho27] using common_odd_divisor_forces_orderOf_w29 c (by decide) (by decide) h)).1,
    fun h => (ht28 (by simpa [ho29] using common_odd_divisor_forces_orderOf_w29 c (by decide) (by decide) h)).1,
    fun h => (ht5 (by simpa [ho31] using common_odd_divisor_forces_orderOf_w29 c (by decide) (by decide) h)).1,
    fun h => (ht21 (by simpa [ho49] using common_odd_divisor_forces_orderOf_w29 c (by decide) (by decide) h)).1⟩

-- ============================================================================
-- §3. Universal Zero-Census `3`-Circuit Excess Lower Bound `9 ≤ d_0 + d_1 + d_2`
-- ============================================================================

private def checkThreeCircuitLoopA1W29 (D d0 d1 d2 a0 K p3_0 c0 : ℕ) : ℕ → Bool
  | 0 => true
  | a1' + 1 =>
    let a1 := a1' + 1
    let a2 := K - a0 - a1
    let ok : Bool :=
      if (d1 < d0 || a1 ≤ a0) && (d2 < d0 || a2 ≤ a0) then
        let p3_1 := 3 ^ a1
        let p3_2 := 3 ^ a2
        let c1 := p3_1 - 2 ^ a1
        let c2 := p3_2 - 2 ^ a2
        let W := c0 * p3_1 * p3_2 + c1 * p3_2 * 2 ^ (a0 + d0) + c2 * 2 ^ (a0 + d0 + a1 + d1)
        W % D != 0
      else true
    ok && checkThreeCircuitLoopA1W29 D d0 d1 d2 a0 K p3_0 c0 a1'

private def checkThreeCircuitLoopA0W29 (D d0 d1 d2 K : ℕ) : ℕ → Bool
  | 0 => true
  | a0' + 1 =>
    let a0 := a0' + 1
    let p3_0 := 3 ^ a0
    let c0 := p3_0 - 2 ^ a0
    checkThreeCircuitLoopA1W29 D d0 d1 d2 a0 K p3_0 c0 (K - a0 - 1) &&
    checkThreeCircuitLoopA0W29 D d0 d1 d2 K a0'

private def checkThreeCircuitLoopD1W29 (D B d0 K : ℕ) : ℕ → Bool
  | 0 => true
  | d1' + 1 =>
    let d1 := d1' + 1
    let d2 := B - d0 - d1
    let ok : Bool :=
      if 1 ≤ d2 && d2 ≤ d0 then checkThreeCircuitLoopA0W29 D d0 d1 d2 K (K - 2) else true
    ok && checkThreeCircuitLoopD1W29 D B d0 K d1'

private def checkThreeCircuitLoopD0W29 (D B K : ℕ) : ℕ → Bool
  | 0 => true
  | d0' + 1 =>
    let d0 := d0' + 1
    checkThreeCircuitLoopD1W29 D B d0 K (min d0 (B - d0 - 1)) &&
    checkThreeCircuitLoopD0W29 D B K d0'

private def checkThreeCircuitBW29 (B : ℕ) : ℕ → Bool
  | 0 => true
  | K' + 1 =>
    let K := K' + 1
    let okK : Bool :=
      if K ≤ B then true
      else checkThreeCircuitLoopD0W29 (2 ^ (K + B) - 3 ^ K) B K (B - 2)
    okK && checkThreeCircuitBW29 B K'

private theorem cert_3circ_B3_w29 : checkThreeCircuitBW29 3 5 = true := by decide
private theorem cert_3circ_B4_w29 : checkThreeCircuitBW29 4 6 = true := by decide
private theorem cert_3circ_B5_w29 : checkThreeCircuitBW29 5 8 = true := by decide
private theorem cert_3circ_B6_w29 : checkThreeCircuitBW29 6 10 = true := by decide
private theorem cert_3circ_B7_w29 : checkThreeCircuitBW29 7 11 = true := by decide
private theorem cert_3circ_B8_w29 : checkThreeCircuitBW29 8 13 = true := by decide

private lemma checkThreeCircuitBW29_sound (B Kmax : ℕ) (hB3 : 3 ≤ B)
    (hKbound : 2 ^ (Kmax + 1 + B) ≤ 3 ^ (Kmax + 1))
    (hchk : checkThreeCircuitBW29 B Kmax = true) :
    ∀ c : MCircuitW29 3, c.d 0 + c.d 1 + c.d 2 ≠ B := by
  intro c hsumB
  obtain ⟨c', _, hD', _, hlex'⟩ := circuit_rotate_lexmax_w29 c
  have hsumD_c : circuitSumDW29 c = B := by
    dsimp only [circuitSumDW29]; rw [Fin.sum_univ_three]; exact hsumB
  rw [hsumD_c] at hD'
  have hsumD' : c'.d 0 + c'.d 1 + c'.d 2 = B := by
    dsimp only [circuitSumDW29] at hD'; rw [Fin.sum_univ_three] at hD'; exact hD'
  set K := c'.a 0 + c'.a 1 + c'.a 2
  have hsumA' : circuitSumAW29 c' = K := by
    dsimp only [circuitSumAW29]; rw [Fin.sum_univ_three]
  have hBK : B < K := by rw [← hD', ← hsumA']; exact circuit_sumD_lt_sumA_w29 c'
  have hlt : 3 ^ K < 2 ^ (K + B) := by rw [← hD', ← hsumA']; exact circuit_three_pow_lt_two_pow_w29 c'
  have hK_le : K ≤ Kmax := by
    by_contra hgt
    have hmono : ∀ u, 2 ^ (Kmax + 1 + u + B) ≤ 3 ^ (Kmax + 1 + u) := by
      intro u
      induction u with
      | zero => simpa using hKbound
      | succ u ih =>
        calc 2 ^ (Kmax + 1 + (u + 1) + B) = 2 * 2 ^ (Kmax + 1 + u + B) := by
              rw [show Kmax + 1 + (u + 1) + B = (Kmax + 1 + u + B) + 1 by omega, pow_succ]; ring
          _ ≤ 2 * 3 ^ (Kmax + 1 + u) := Nat.mul_le_mul_left 2 ih
          _ ≤ 3 * 3 ^ (Kmax + 1 + u) := Nat.mul_le_mul_right _ (by decide)
          _ = 3 ^ (Kmax + 1 + (u + 1)) := by
              rw [show Kmax + 1 + (u + 1) = (Kmax + 1 + u) + 1 by omega, pow_succ]; ring
    have hbad := hmono (K - (Kmax + 1))
    rw [show Kmax + 1 + (K - (Kmax + 1)) = K by omega] at hbad
    omega
  -- Explicit 3-circuit W identity
  set D := 2 ^ (K + B) - 3 ^ K
  have hs0 : c'.x 1 * 2 ^ (c'.a 0 + c'.d 0) = 3 ^ (c'.a 0) * c'.x 0 + (3 ^ (c'.a 0) - 2 ^ (c'.a 0)) := c'.hstep 0
  have hs1 : c'.x 2 * 2 ^ (c'.a 1 + c'.d 1) = 3 ^ (c'.a 1) * c'.x 1 + (3 ^ (c'.a 1) - 2 ^ (c'.a 1)) := c'.hstep 1
  have hs2 : c'.x 0 * 2 ^ (c'.a 2 + c'.d 2) = 3 ^ (c'.a 2) * c'.x 2 + (3 ^ (c'.a 2) - 2 ^ (c'.a 2)) := c'.hstep 2
  have hW_eq : c'.x 0 * D =
      (3 ^ (c'.a 0) - 2 ^ (c'.a 0)) * 3 ^ (c'.a 1) * 3 ^ (c'.a 2) +
      (3 ^ (c'.a 1) - 2 ^ (c'.a 1)) * 3 ^ (c'.a 2) * 2 ^ (c'.a 0 + c'.d 0) +
      (3 ^ (c'.a 2) - 2 ^ (c'.a 2)) * 2 ^ (c'.a 0 + c'.d 0 + c'.a 1 + c'.d 1) := by
    have hmul : c'.x 0 * 2 ^ (K + B) = 3 ^ K * c'.x 0 +
        ((3 ^ (c'.a 0) - 2 ^ (c'.a 0)) * 3 ^ (c'.a 1) * 3 ^ (c'.a 2) +
         (3 ^ (c'.a 1) - 2 ^ (c'.a 1)) * 3 ^ (c'.a 2) * 2 ^ (c'.a 0 + c'.d 0) +
         (3 ^ (c'.a 2) - 2 ^ (c'.a 2)) * 2 ^ (c'.a 0 + c'.d 0 + c'.a 1 + c'.d 1)) := by
      have hexp : K + B = (c'.a 2 + c'.d 2) + (c'.a 1 + c'.d 1) + (c'.a 0 + c'.d 0) := by omega
      rw [hexp, pow_add, pow_add, ← mul_assoc, ← mul_assoc, hs2, add_mul, add_mul]
      have h1 : 3 ^ (c'.a 2) * c'.x 2 * 2 ^ (c'.a 1 + c'.d 1) * 2 ^ (c'.a 0 + c'.d 0) =
          3 ^ (c'.a 2) * (c'.x 2 * 2 ^ (c'.a 1 + c'.d 1)) * 2 ^ (c'.a 0 + c'.d 0) := by ring
      rw [h1, hs1, mul_add, add_mul]
      have h2 : 3 ^ (c'.a 2) * (3 ^ (c'.a 1) * c'.x 1) * 2 ^ (c'.a 0 + c'.d 0) =
          3 ^ (c'.a 2) * 3 ^ (c'.a 1) * (c'.x 1 * 2 ^ (c'.a 0 + c'.d 0)) := by ring
      rw [h2, hs0, mul_add]
      have h3 : 3 ^ (c'.a 2) * 3 ^ (c'.a 1) * (3 ^ (c'.a 0) * c'.x 0) = 3 ^ K * c'.x 0 := by
        rw [show K = c'.a 2 + c'.a 1 + c'.a 0 by omega, pow_add, pow_add]; ring
      have h4 : (3 ^ (c'.a 2) - 2 ^ (c'.a 2)) * 2 ^ (c'.a 1 + c'.d 1) * 2 ^ (c'.a 0 + c'.d 0) =
          (3 ^ (c'.a 2) - 2 ^ (c'.a 2)) * 2 ^ (c'.a 0 + c'.d 0 + c'.a 1 + c'.d 1) := by
        rw [show c'.a 0 + c'.d 0 + c'.a 1 + c'.d 1 = (c'.a 1 + c'.d 1) + (c'.a 0 + c'.d 0) by omega,
          pow_add]; ring
      rw [h3, h4]; ring
    dsimp only [D]
    rw [Nat.mul_sub_left_distrib]
    have hle : c'.x 0 * 3 ^ K ≤ c'.x 0 * 2 ^ (K + B) := Nat.mul_le_mul_left _ (le_of_lt hlt)
    have hcomm : 3 ^ K * c'.x 0 = c'.x 0 * 3 ^ K := mul_comm _ _
    omega
  have hmod0 : ((3 ^ (c'.a 0) - 2 ^ (c'.a 0)) * 3 ^ (c'.a 1) * 3 ^ (c'.a 2) +
      (3 ^ (c'.a 1) - 2 ^ (c'.a 1)) * 3 ^ (c'.a 2) * 2 ^ (c'.a 0 + c'.d 0) +
      (3 ^ (c'.a 2) - 2 ^ (c'.a 2)) * 2 ^ (c'.a 0 + c'.d 0 + c'.a 1 + c'.d 1)) % D = 0 := by
    rw [← hW_eq, Nat.mul_mod_left]
  -- Extract from checkThreeCircuitBW29!
  have hKstep : ∀ n, checkThreeCircuitBW29 B n = true → ∀ k, B < k → k ≤ n →
      checkThreeCircuitLoopD0W29 (2 ^ (k + B) - 3 ^ k) B k (B - 2) = true := by
    intro n hn
    induction n with
    | zero => intro k h1 h0; omega
    | succ n' ih =>
      intro k h1 hle
      simp only [checkThreeCircuitBW29, Bool.and_eq_true] at hn
      by_cases heq : k = n' + 1
      · subst heq
        have hnotle : ¬(n' + 1 ≤ B) := by omega
        have h := hn.1; simp only [hnotle, ↓reduceIte] at h; exact h
      · exact ih hn.2 k h1 (by omega)
  have hD0step : ∀ n, checkThreeCircuitLoopD0W29 D B K n = true → ∀ d0, 1 ≤ d0 → d0 ≤ n →
      checkThreeCircuitLoopD1W29 D B d0 K (min d0 (B - d0 - 1)) = true := by
    intro n hn
    induction n with
    | zero => intro d0 h1 h0; omega
    | succ n' ih =>
      intro d0 h1 hle
      simp only [checkThreeCircuitLoopD0W29, Bool.and_eq_true] at hn
      by_cases heq : d0 = n' + 1
      · subst heq; exact hn.1
      · exact ih hn.2 d0 h1 (by omega)
  have hD1step : ∀ d0 n, checkThreeCircuitLoopD1W29 D B d0 K n = true → ∀ d1, 1 ≤ d1 → d1 ≤ n →
      1 ≤ B - d0 - d1 → B - d0 - d1 ≤ d0 →
      checkThreeCircuitLoopA0W29 D d0 d1 (B - d0 - d1) K (K - 2) = true := by
    intro d0 n hn
    induction n with
    | zero => intro d1 h1 h0 _ _; omega
    | succ n' ih =>
      intro d1 h1 hle h21 h20
      simp only [checkThreeCircuitLoopD1W29, Bool.and_eq_true] at hn
      by_cases heq : d1 = n' + 1
      · subst heq
        have hcond : (decide (1 ≤ B - d0 - (n' + 1)) = true ∧ decide (B - d0 - (n' + 1) ≤ d0) = true) := by
          simp only [decide_eq_true_eq]
          exact ⟨h21, h20⟩
        have h := hn.1
        simp only [hcond] at h
        exact h
      · exact ih hn.2 d1 h1 (by omega) h21 h20
  have hA0step : ∀ d0 d1 d2 n, checkThreeCircuitLoopA0W29 D d0 d1 d2 K n = true →
      ∀ a0, 1 ≤ a0 → a0 ≤ n →
      checkThreeCircuitLoopA1W29 D d0 d1 d2 a0 K (3 ^ a0) (3 ^ a0 - 2 ^ a0) (K - a0 - 1) = true := by
    intro d0 d1 d2 n hn
    induction n with
    | zero => intro a0 h1 h0; omega
    | succ n' ih =>
      intro a0 h1 hle
      simp only [checkThreeCircuitLoopA0W29, Bool.and_eq_true] at hn
      by_cases heq : a0 = n' + 1
      · subst heq; exact hn.1
      · exact ih hn.2 a0 h1 (by omega)
  have hA1step : ∀ d0 d1 d2 a0 n,
      checkThreeCircuitLoopA1W29 D d0 d1 d2 a0 K (3 ^ a0) (3 ^ a0 - 2 ^ a0) n = true →
      ∀ a1, 1 ≤ a1 → a1 ≤ n →
      (d1 < d0 ∨ a1 ≤ a0) → (d2 < d0 ∨ K - a0 - a1 ≤ a0) →
      ((3 ^ a0 - 2 ^ a0) * 3 ^ a1 * 3 ^ (K - a0 - a1) +
       (3 ^ a1 - 2 ^ a1) * 3 ^ (K - a0 - a1) * 2 ^ (a0 + d0) +
       (3 ^ (K - a0 - a1) - 2 ^ (K - a0 - a1)) * 2 ^ (a0 + d0 + a1 + d1)) % D ≠ 0 := by
    intro d0 d1 d2 a0 n hn
    induction n with
    | zero => intro a1 h1 h0 _ _; omega
    | succ n' ih =>
      intro a1 h1 hle h1c h2c
      simp only [checkThreeCircuitLoopA1W29, Bool.and_eq_true] at hn
      by_cases heq : a1 = n' + 1
      · subst heq
        have hcond : (decide (d1 < d0) || decide (n' + 1 ≤ a0)) = true ∧
            (decide (d2 < d0) || decide (K - a0 - (n' + 1) ≤ a0)) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]
          exact ⟨h1c, h2c⟩
        have h := hn.1
        simp only [hcond] at h
        exact bne_iff_ne.mp h
      · exact ih hn.2 a1 h1 (by omega) h1c h2c
  have ha0 := c'.ha_pos 0; have ha1 := c'.ha_pos 1; have ha2 := c'.ha_pos 2
  have hd0 := c'.hd_pos 0; have hd1 := c'.hd_pos 1; have hd2 := c'.hd_pos 2
  have hl1 := hlex' 1; have hl2 := hlex' 2
  have h0eq : (⟨0, by have := c'.hm; omega⟩ : Fin 3) = 0 := rfl
  simp only [h0eq] at hl1 hl2
  have hd1_le : c'.d 1 ≤ c'.d 0 := by rcases hl1 with h | ⟨h, _⟩ <;> omega
  have hd2_le : c'.d 2 ≤ c'.d 0 := by rcases hl2 with h | ⟨h, _⟩ <;> omega
  have h1c : c'.d 1 < c'.d 0 ∨ c'.a 1 ≤ c'.a 0 := by rcases hl1 with h | ⟨_, h⟩; exact Or.inl h; exact Or.inr h
  have h2c : c'.d 2 < c'.d 0 ∨ K - c'.a 0 - c'.a 1 ≤ c'.a 0 := by
    rw [show K - c'.a 0 - c'.a 1 = c'.a 2 by omega]
    rcases hl2 with h | ⟨_, h⟩; exact Or.inl h; exact Or.inr h
  have hc1 := hKstep Kmax hchk K hBK hK_le
  have hc2 := hD0step (B - 2) hc1 (c'.d 0) hd0 (by omega)
  have hc3 := hD1step (c'.d 0) (min (c'.d 0) (B - c'.d 0 - 1)) hc2 (c'.d 1) hd1
    (le_min hd1_le (by omega)) (by omega) (by omega)
  have hd2_eq : B - c'.d 0 - c'.d 1 = c'.d 2 := by omega
  rw [hd2_eq] at hc3
  have hc4 := hA0step (c'.d 0) (c'.d 1) (c'.d 2) (K - 2) hc3 (c'.a 0) ha0 (by omega)
  have hne := hA1step (c'.d 0) (c'.d 1) (c'.d 2) (c'.a 0) (K - c'.a 0 - 1) hc4 (c'.a 1) ha1
    (by omega) h1c h2c
  rw [show K - c'.a 0 - c'.a 1 = c'.a 2 by omega] at hne
  exact hne hmod0

/-- **HEADLINE THEOREM 3 — UNIVERSAL ZERO-CENSUS `3`-CIRCUIT EXCESS LOWER BOUND (`[LE2]`)**:
Every nontrivial `3x + 1` `3`-circuit `c` (ALL `K ≥ 3`, ZERO Baker, ZERO census!) satisfies
`9 ≤ c.d 0 + c.d 1 + c.d 2` AND `10 ≤ c.a 0 + c.a 1 + c.a 2`! -/
theorem universal_zero_census_three_circuit_excess_ge_nine (c : MCircuitW29 3) :
    9 ≤ c.d 0 + c.d 1 + c.d 2 ∧ 10 ≤ c.a 0 + c.a 1 + c.a 2 := by
  have h9 : 9 ≤ c.d 0 + c.d 1 + c.d 2 := by
    by_contra hlt
    have hd0 := c.hd_pos 0; have hd1 := c.hd_pos 1; have hd2 := c.hd_pos 2
    have hcases : c.d 0 + c.d 1 + c.d 2 = 3 ∨ c.d 0 + c.d 1 + c.d 2 = 4 ∨
        c.d 0 + c.d 1 + c.d 2 = 5 ∨ c.d 0 + c.d 1 + c.d 2 = 6 ∨
        c.d 0 + c.d 1 + c.d 2 = 7 ∨ c.d 0 + c.d 1 + c.d 2 = 8 := by omega
    rcases hcases with h | h | h | h | h | h
    · exact checkThreeCircuitBW29_sound 3 5 (by decide) (by decide) cert_3circ_B3_w29 c h
    · exact checkThreeCircuitBW29_sound 4 6 (by decide) (by decide) cert_3circ_B4_w29 c h
    · exact checkThreeCircuitBW29_sound 5 8 (by decide) (by decide) cert_3circ_B5_w29 c h
    · exact checkThreeCircuitBW29_sound 6 10 (by decide) (by decide) cert_3circ_B6_w29 c h
    · exact checkThreeCircuitBW29_sound 7 11 (by decide) (by decide) cert_3circ_B7_w29 c h
    · exact checkThreeCircuitBW29_sound 8 13 (by decide) (by decide) cert_3circ_B8_w29 c h
  have hBK := circuit_sumD_lt_sumA_w29 c
  dsimp only [circuitSumDW29, circuitSumAW29] at hBK
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at hBK
  exact ⟨h9, by omega⟩

-- ============================================================================
-- §4. Mandatory Brutal Double Falsification (`3x - 1` + Prime-Power `S = 2K`
--     + ALL `13` `> 1` `ℤ_{(2)}` Step-`t` Witnesses + `3`-Circuit `B = 8`!)
-- ============================================================================

private lemma rat_div_odd_of_odd_w29 {N D : ℕ} (hN_odd : N % 2 = 1) (hD_odd : D % 2 = 1) :
    (((N : ℚ) / (D : ℚ)).num % 2 = 1) ∧ (((N : ℚ) / (D : ℚ)).den % 2 = 1) := by
  set r : ℚ := (N : ℚ) / (D : ℚ)
  have hD_pos : 0 < D := by omega
  have hcross : r.num * (D : ℤ) = (N : ℤ) * (r.den : ℤ) := by
    have hrq : r * (D : ℚ) = (N : ℚ) := by dsimp only [r]; field_simp
    have h1 : (r.num : ℚ) / (r.den : ℚ) = r := Rat.num_div_den r
    have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    have h2 : (r.num : ℚ) * (D : ℚ) = (N : ℚ) * (r.den : ℚ) := by
      calc (r.num : ℚ) * (D : ℚ) = ((r.num : ℚ) / (r.den : ℚ)) * (D : ℚ) * (r.den : ℚ) := by field_simp
        _ = r * (D : ℚ) * (r.den : ℚ) := by rw [h1]
        _ = (N : ℚ) * (r.den : ℚ) := by rw [hrq]
    exact_mod_cast h2
  have hnn : 0 ≤ r.num := Rat.num_nonneg.mpr (by dsimp only [r]; positivity)
  have hden_dvd : r.den ∣ D := by
    have hna : (r.num.natAbs : ℤ) = r.num := Int.natAbs_of_nonneg hnn
    have hc : IsCoprime (r.den : ℤ) r.num := by rw [← hna]; exact r.reduced.symm.isCoprime
    exact Int.ofNat_dvd.mp (hc.dvd_of_dvd_mul_left ⟨(N : ℤ), by linarith⟩)
  have hden_odd : r.den % 2 = 1 := by
    obtain ⟨k, hk⟩ := hden_dvd
    by_contra hev
    have h0 : r.den % 2 = 0 := by omega
    rw [hk, Nat.mul_mod, h0] at hD_odd; omega
  have hnum_odd : r.num % 2 = 1 := by
    have hD_z : (D : ℤ) % 2 = 1 := by omega
    have hN_z : (N : ℤ) % 2 = 1 := by omega
    have hden_z : (r.den : ℤ) % 2 = 1 := by omega
    have hL := Int.mul_emod r.num (D : ℤ) 2
    have hR := Int.mul_emod (N : ℤ) (r.den : ℤ) 2
    rw [hcross] at hL; rw [hD_z] at hL; rw [hN_z, hden_z] at hR; omega
  exact ⟨hnum_odd, hden_odd⟩

/-- Universal `ℤ_{(2)}` `1`-circuit constructor for ANY `(K, d)` with `3^K < 2^{K+d}`! -/
private lemma z2_one_circuit_of_lt_w29 {K d : ℕ} (hK : 1 ≤ K) (hd : 1 ≤ d)
    (hlt : 3 ^ K < 2 ^ (K + d)) (hgt1 : 2 ^ (K + d) + 2 ^ K < 2 * 3 ^ K) :
    ∃ c : Z2RationalMCircuitW29 1,
      c.a 0 = K ∧ c.d 0 = d ∧ 1 < c.w 0 := by
  set N := 3 ^ K - 2 ^ K
  set D := 2 ^ (K + d) - 3 ^ K
  have h2K_lt : 2 ^ K < 3 ^ K := two_pow_lt_three_pow_w29 hK
  have hN_pos : 0 < N := by omega
  have hD_pos : 0 < D := by omega
  have h3odd : ∀ n : ℕ, (3 ^ n) % 2 = 1 := fun n => by
    induction n with
    | zero => simp
    | succ t iht => rw [pow_succ, Nat.mul_mod, iht]
  have h2ev : ∀ n : ℕ, 1 ≤ n → (2 ^ n) % 2 = 0 := fun n hn =>
    Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
  have hN_odd : N % 2 = 1 := by
    have h3 := h3odd K; have h2 := h2ev K hK; omega
  have hD_odd : D % 2 = 1 := by
    have h3 := h3odd K; have h2 := h2ev (K + d) (by omega); omega
  have hodd := rat_div_odd_of_odd_w29 hN_odd hD_odd
  set w0 : ℚ := (N : ℚ) / (D : ℚ)
  have hw_gt1 : 1 < w0 := by
    dsimp only [w0]
    rw [one_lt_div (by positivity : (0 : ℚ) < (D : ℚ))]
    exact_mod_cast (by omega : D < N)
  refine ⟨{
    hm := by decide
    a := fun _ => K
    d := fun _ => d
    w := fun _ => w0
    ha_pos := fun _ => hK
    hd_pos := fun _ => hd
    hw_pos := fun _ => lt_trans zero_lt_one hw_gt1
    hw_num_odd := fun _ => hodd.1
    hw_den_odd := fun _ => hodd.2
    hstep := fun _ => by
      dsimp only [w0, N, D]
      have hD_ne : ((2 ^ (K + d) - 3 ^ K : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : D ≠ 0)
      have hN_cast : ((3 ^ K - 2 ^ K : ℕ) : ℚ) = (3 : ℚ) ^ K - (2 : ℚ) ^ K := by
        rw [Nat.cast_sub (le_of_lt h2K_lt)]; push_cast; rfl
      have hD_cast : ((2 ^ (K + d) - 3 ^ K : ℕ) : ℚ) = (2 : ℚ) ^ (K + d) - (3 : ℚ) ^ K := by
        rw [Nat.cast_sub (le_of_lt hlt)]; push_cast; rfl
      rw [hD_cast] at hD_ne
      rw [hN_cast, hD_cast]
      field_simp [hD_ne]
      ring }, rfl, rfl, hw_gt1⟩

/-- **HEADLINE THEOREM 4 — MANDATORY BRUTAL DOUBLE FALSIFICATION**:
1. Integral `3x - 1` cycles `{5, 7}` (`B = 1`) & `{17..91}` (`B = 4`, prime `D = 3^7 - 2^{11} = 139`).
2. Prime-power `S = 2 K` (`gcd(S, K) = p > 1`, `x_0 < 1`!) `ℤ_{(2)}` witnesses breaking `[LH2A]`
   when `x_j ≥ 3` is dropped: **`5/7`** (`p = 2, D = 4^2 - 3^2 = 7` prime) &
   **`23/37 ↔ 49/37`** (`p = 3, D = 4^3 - 3^3 = 37` prime)!
3. **ALL `13` `> 1` `ℤ_{(2)}` `1`-circuit divisibility witnesses** breaking EVERY SINGLE ONE
   of our `13` integer excess thresholds (`t = 2, 3, 4, 5, 6, 8, 10, 11, 12, 18, 20, 21, 28`)
   at `B = t` with `M ∣ (2^t - 1)`!
4. Explicit **`> 7`** `ℤ_{(2)}` `3`-circuit witness at `B = 8 < 9`
   (`4018787/502829 → 5596963/502829 → 3797171/502829`)! -/
theorem wave29_mandatory_double_falsification :
    -- (1) 3x - 1 integral cycles
    (∃ c : NegMCircuitW29 1, c.x 0 = 5 ∧ c.a 0 = 2 ∧ c.d 0 = 1) ∧
    (∃ c : NegMCircuitW29 2, c.x 0 = 17 ∧ c.x 1 = 41 ∧ c.d 0 + c.d 1 = 4 ∧
      Nat.Prime (3 ^ 7 - 2 ^ 11)) ∧
    -- (2) Prime-power S = 2K (gcd(S,K) = p > 1, w < 1!) Z_(2) falsification of [LH2A]
    (∃ c : Z2RationalMCircuitW29 1, c.w 0 = 5 / 7 ∧ c.w 0 < 1 ∧
      c.a 0 = 2 ∧ c.d 0 = 2 ∧ Nat.Prime (2 ^ 4 - 3 ^ 2)) ∧
    (∃ c : Z2RationalMCircuitW29 2, c.w 0 = 23 / 37 ∧ c.w 1 = 49 / 37 ∧
      c.a 0 + c.a 1 = 3 ∧ c.d 0 + c.d 1 = 3 ∧ Nat.Prime (2 ^ 6 - 3 ^ 3)) ∧
    -- (3) ALL 13 > 1 Z_(2) 1-circuit witnesses hitting B = t < threshold with M ∣ 2^t - 1!
    (∃ c : Z2RationalMCircuitW29 1, c.d 0 = 2 ∧ 1 < c.w 0 ∧ 3 ∣ (2 ^ 2 - 1)) ∧
    (∃ c : Z2RationalMCircuitW29 1, c.d 0 = 3 ∧ 1 < c.w 0 ∧ 7 ∣ (2 ^ 3 - 1)) ∧
    (∃ c : Z2RationalMCircuitW29 1, c.d 0 = 4 ∧ 1 < c.w 0 ∧ 5 ∣ (2 ^ 4 - 1)) ∧
    (∃ c : Z2RationalMCircuitW29 1, c.d 0 = 5 ∧ 1 < c.w 0 ∧ 31 ∣ (2 ^ 5 - 1)) ∧
    (∃ c : Z2RationalMCircuitW29 1, c.d 0 = 6 ∧ 1 < c.w 0 ∧ 9 ∣ (2 ^ 6 - 1)) ∧
    (∃ c : Z2RationalMCircuitW29 1, c.d 0 = 8 ∧ 1 < c.w 0 ∧ 17 ∣ (2 ^ 8 - 1)) ∧
    (∃ c : Z2RationalMCircuitW29 1, c.d 0 = 10 ∧ 1 < c.w 0 ∧ 11 ∣ (2 ^ 10 - 1)) ∧
    (∃ c : Z2RationalMCircuitW29 1, c.d 0 = 11 ∧ 1 < c.w 0 ∧ 23 ∣ (2 ^ 11 - 1)) ∧
    (∃ c : Z2RationalMCircuitW29 1, c.d 0 = 12 ∧ 1 < c.w 0 ∧ 13 ∣ (2 ^ 12 - 1)) ∧
    (∃ c : Z2RationalMCircuitW29 1, c.d 0 = 18 ∧ 1 < c.w 0 ∧ 19 ∣ (2 ^ 18 - 1) ∧ 27 ∣ (2 ^ 18 - 1)) ∧
    (∃ c : Z2RationalMCircuitW29 1, c.d 0 = 20 ∧ 1 < c.w 0 ∧ 25 ∣ (2 ^ 20 - 1)) ∧
    (∃ c : Z2RationalMCircuitW29 1, c.d 0 = 21 ∧ 1 < c.w 0 ∧ 49 ∣ (2 ^ 21 - 1)) ∧
    (∃ c : Z2RationalMCircuitW29 1, c.d 0 = 28 ∧ 1 < c.w 0 ∧ 29 ∣ (2 ^ 28 - 1)) ∧
    -- (4) Explicit > 7 Z_(2) 3-circuit witness at B = 8 < 9!
    (∃ c : Z2RationalMCircuitW29 3,
      c.w 0 = 4018787 / 502829 ∧ c.w 1 = 5596963 / 502829 ∧ c.w 2 = 3797171 / 502829 ∧
      7 < c.w 0 ∧ 7 < c.w 1 ∧ 7 < c.w 2 ∧ c.d 0 + c.d 1 + c.d 2 = 8) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨{
      hm := by decide
      a := fun _ => 2, d := fun _ => 1, x := fun _ => 5
      ha_pos := fun _ => by decide, hd_pos := fun _ => by decide
      hx_ge3 := fun _ => by decide, hx_odd := fun _ => by decide
      hx_dvd := fun _ => by decide, hx_quot_odd := fun _ => by decide
      hstep := fun j => by fin_cases j; decide }, rfl, rfl, rfl⟩
  · refine ⟨{
      hm := by decide
      a := ![4, 3], d := ![1, 3], x := ![17, 41]
      ha_pos := fun j => by fin_cases j <;> decide
      hd_pos := fun j => by fin_cases j <;> decide
      hx_ge3 := fun j => by fin_cases j <;> decide
      hx_odd := fun j => by fin_cases j <;> decide
      hx_dvd := fun j => by fin_cases j <;> decide
      hx_quot_odd := fun j => by fin_cases j <;> decide
      hstep := fun j => by fin_cases j <;> decide },
      rfl, rfl, by decide, by decide⟩
  · refine ⟨{
      hm := by decide
      a := fun _ => 2, d := fun _ => 2, w := fun _ => 5 / 7
      ha_pos := fun _ => by decide, hd_pos := fun _ => by decide
      hw_pos := fun _ => by norm_num
      hw_num_odd := fun _ => (rat_div_odd_of_odd_w29 (N := 5) (D := 7) (by decide) (by decide)).1
      hw_den_odd := fun _ => (rat_div_odd_of_odd_w29 (N := 5) (D := 7) (by decide) (by decide)).2
      hstep := fun j => by fin_cases j; norm_num }, rfl, by norm_num, rfl, rfl, by decide⟩
  · refine ⟨{
      hm := by decide
      a := ![2, 1], d := ![1, 2], w := ![23 / 37, 49 / 37]
      ha_pos := fun j => by fin_cases j <;> decide
      hd_pos := fun j => by fin_cases j <;> decide
      hw_pos := fun j => by fin_cases j <;> norm_num
      hw_num_odd := fun j => by
        fin_cases j
        · exact (rat_div_odd_of_odd_w29 (N := 23) (D := 37) (by decide) (by decide)).1
        · exact (rat_div_odd_of_odd_w29 (N := 49) (D := 37) (by decide) (by decide)).1
      hw_den_odd := fun j => by
        fin_cases j
        · exact (rat_div_odd_of_odd_w29 (N := 23) (D := 37) (by decide) (by decide)).2
        · exact (rat_div_odd_of_odd_w29 (N := 49) (D := 37) (by decide) (by decide)).2
      hstep := fun j => by fin_cases j <;> norm_num }, rfl, rfl, by decide, by decide, by decide⟩
  · obtain ⟨c, _, hd, hw⟩ := z2_one_circuit_of_lt_w29 (K := 3) (d := 2) (by decide) (by decide) (by decide) (by decide)
    exact ⟨c, hd, hw, by decide⟩
  · obtain ⟨c, _, hd, hw⟩ := z2_one_circuit_of_lt_w29 (K := 5) (d := 3) (by decide) (by decide) (by decide) (by decide)
    exact ⟨c, hd, hw, by decide⟩
  · obtain ⟨c, _, hd, hw⟩ := z2_one_circuit_of_lt_w29 (K := 6) (d := 4) (by decide) (by decide) (by decide) (by decide)
    exact ⟨c, hd, hw, by decide⟩
  · obtain ⟨c, _, hd, hw⟩ := z2_one_circuit_of_lt_w29 (K := 8) (d := 5) (by decide) (by decide) (by decide) (by decide)
    exact ⟨c, hd, hw, by decide⟩
  · obtain ⟨c, _, hd, hw⟩ := z2_one_circuit_of_lt_w29 (K := 10) (d := 6) (by decide) (by decide) (by decide) (by decide)
    exact ⟨c, hd, hw, by decide⟩
  · obtain ⟨c, _, hd, hw⟩ := z2_one_circuit_of_lt_w29 (K := 13) (d := 8) (by decide) (by decide) (by decide) (by decide)
    exact ⟨c, hd, hw, by decide⟩
  · obtain ⟨c, _, hd, hw⟩ := z2_one_circuit_of_lt_w29 (K := 17) (d := 10) (by decide) (by decide) (by decide) (by decide)
    exact ⟨c, hd, hw, by decide⟩
  · obtain ⟨c, _, hd, hw⟩ := z2_one_circuit_of_lt_w29 (K := 18) (d := 11) (by decide) (by decide) (by decide) (by decide)
    exact ⟨c, hd, hw, by decide⟩
  · obtain ⟨c, _, hd, hw⟩ := z2_one_circuit_of_lt_w29 (K := 20) (d := 12) (by decide) (by decide) (by decide) (by decide)
    exact ⟨c, hd, hw, by decide⟩
  · obtain ⟨c, _, hd, hw⟩ := z2_one_circuit_of_lt_w29 (K := 30) (d := 18) (by decide) (by decide) (by decide) (by decide)
    exact ⟨c, hd, hw, by decide, by decide⟩
  · obtain ⟨c, _, hd, hw⟩ := z2_one_circuit_of_lt_w29 (K := 34) (d := 20) (by decide) (by decide) (by decide) (by decide)
    exact ⟨c, hd, hw, by decide⟩
  · obtain ⟨c, _, hd, hw⟩ := z2_one_circuit_of_lt_w29 (K := 35) (d := 21) (by decide) (by decide) (by decide) (by decide)
    exact ⟨c, hd, hw, by decide⟩
  · obtain ⟨c, _, hd, hw⟩ := z2_one_circuit_of_lt_w29 (K := 47) (d := 28) (by decide) (by decide) (by decide) (by decide)
    exact ⟨c, hd, hw, by decide⟩
  · refine ⟨{
      hm := by decide
      a := ![4, 4, 5], d := ![2, 3, 3]
      w := ![4018787 / 502829, 5596963 / 502829, 3797171 / 502829]
      ha_pos := fun j => by fin_cases j <;> decide
      hd_pos := fun j => by fin_cases j <;> decide
      hw_pos := fun j => by fin_cases j <;> norm_num
      hw_num_odd := fun j => by
        fin_cases j
        · exact (rat_div_odd_of_odd_w29 (N := 4018787) (D := 502829) (by decide) (by decide)).1
        · exact (rat_div_odd_of_odd_w29 (N := 5596963) (D := 502829) (by decide) (by decide)).1
        · exact (rat_div_odd_of_odd_w29 (N := 3797171) (D := 502829) (by decide) (by decide)).1
      hw_den_odd := fun j => by
        fin_cases j
        · exact (rat_div_odd_of_odd_w29 (N := 4018787) (D := 502829) (by decide) (by decide)).2
        · exact (rat_div_odd_of_odd_w29 (N := 5596963) (D := 502829) (by decide) (by decide)).2
        · exact (rat_div_odd_of_odd_w29 (N := 3797171) (D := 502829) (by decide) (by decide)).2
      hstep := fun j => by fin_cases j <;> norm_num },
      rfl, rfl, rfl, by norm_num, by norm_num, by norm_num, by decide⟩

-- ============================================================================
-- §5. Capstone Master Theorem (Phase 25 Pillar 2 Wave 29)
-- ============================================================================

/-- **CAPSTONE MASTER THEOREM — PHASE 25 PILLAR 2 WAVE 29 (`100%` ZERO-CENSUS PURE `ℕ / ℤ / ℚ`
ALGEBRAIC NUMBER THEORY)**: Unifies Two-Sided Zero-Zsigmondy Elementary `ω(|2^S - 3^K|)`,
Elementary Catalan-for-`{2, 3}`, Zero-Exception ALL-`m` Strict Excess `B < K` & Prime-Power
Denominator Rigidity (`[LH2A]`), Pure-`ℕ` `1`-Circuit `Coprime(K, d)` & `q = 3^e p^r ⇒ 2 ∣ r`,
Complete `13`-Case ALL-`m` Prime & Prime-Power Valley-Divisor Table (`3 ≤ p ≤ 31` + `{9, 25, 27, 49}`),
`3`-Circuit `9 ≤ d_0 + d_1 + d_2`, and Mandatory Brutal Double Falsification! -/
theorem phase25_pillar2_wave29_zero_census_omega_catalan_prime_power_table_master :
    -- (1) Two-sided Zero-Zsigmondy ω(|2^S - 3^K|)
    (∀ S K : ℕ, 1 ≤ S → 1 ≤ K → 3 ^ K < 2 ^ S →
      let g := Nat.gcd S K
      g.primeFactorsList.length + (if 1 < 2 ^ (S / g) - 3 ^ (K / g) then 1 else 0) ≤
        (2 ^ S - 3 ^ K).primeFactors.card) ∧
    (∀ S K : ℕ, 1 ≤ S → 1 ≤ K → 2 ^ S < 3 ^ K →
      let g := Nat.gcd S K
      g.primeFactorsList.length + (if 1 < 3 ^ (K / g) - 2 ^ (S / g) then 1 else 0) ≤
        (3 ^ K - 2 ^ S).primeFactors.card) ∧
    -- (2) Zero-Exception ALL-m B < K & Prime-Power Rigidity ([LH2A])
    (∀ {m : ℕ} (c : MCircuitW29 m),
      circuitSumDW29 c < circuitSumAW29 c ∧
      ((2 ^ (circuitSumAW29 c + circuitSumDW29 c) - 3 ^ (circuitSumAW29 c)).primeFactors.card = 1 →
        Nat.Coprime (circuitSumAW29 c + circuitSumDW29 c) (circuitSumAW29 c))) ∧
    -- (3) 1-Circuit Coprime(K, d) & 3-Circuit B ≥ 9
    (∀ c : MCircuitW29 1, Nat.Coprime (c.a 0) (c.d 0)) ∧
    (∀ c : MCircuitW29 3, 9 ≤ c.d 0 + c.d 1 + c.d 2) ∧
    -- (4) Headline Prime & Prime-Power Valley-Divisor Bounds (ALL m ≥ 1!)
    (∀ {m : ℕ} (c : MCircuitW29 m),
      ((∀ j : Fin m, 3 ∣ (c.x j + 1)) → 12 ≤ circuitSumDW29 c) ∧
      ((∀ j : Fin m, 5 ∣ (c.x j + 1)) → 20 ≤ circuitSumDW29 c) ∧
      ((∀ j : Fin m, 7 ∣ (c.x j + 1)) → 15 ≤ circuitSumDW29 c) ∧
      ((∀ j : Fin m, 19 ∣ (c.x j + 1)) → 54 ≤ circuitSumDW29 c) ∧
      ((∀ j : Fin m, 25 ∣ (c.x j + 1)) → 60 ≤ circuitSumDW29 c) ∧
      ((∀ j : Fin m, 49 ∣ (c.x j + 1)) → 63 ≤ circuitSumDW29 c)) ∧
    -- (5) Mandatory Double Falsification (3x - 1, S = 2K prime-power 5/7, 3-circuit B = 8)
    (∃ c : NegMCircuitW29 2, c.d 0 + c.d 1 = 4) ∧
    (∃ c : Z2RationalMCircuitW29 1, c.w 0 = 5 / 7 ∧ c.a 0 = 2 ∧ c.d 0 = 2) ∧
    (∃ c : Z2RationalMCircuitW29 3, c.d 0 + c.d 1 + c.d 2 = 8 ∧ 7 < c.w 0) := by
  have hT1 := universal_two_sided_zero_zsigmondy_omega_and_catalan_prime_power_classification
  have hT4 := wave29_mandatory_double_falsification
  refine ⟨hT1.1, hT1.2.1, fun c => ⟨(hT1.2.2.2.2.1 c).1, fun h => ((hT1.2.2.2.2.1 c).2 h).1⟩,
    fun c => (hT1.2.2.2.2.2 c).1, fun c => (universal_zero_census_three_circuit_excess_ge_nine c).1,
    ?_, ?_, ?_, ?_⟩
  · intro m c
    rcases universal_zero_census_thirteen_case_prime_and_prime_power_valley_divisor_table c with
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h3, _, h5, h7, _, _, _, _, h19, _, h25, _, _, _, h49⟩
    exact ⟨h3, h5, h7, h19, h25, h49⟩
  · obtain ⟨c, _, _, hB, _⟩ := hT4.2.1; exact ⟨c, hB⟩
  · obtain ⟨c, hw, _, ha, hd, _⟩ := hT4.2.2.1; exact ⟨c, hw, ha, hd⟩
  · rcases hT4 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨c, _, _, _, h7, _, _, hB⟩⟩
    exact ⟨c, hB, h7⟩

end UniversalZeroCensusTwoSidedOmegaCyclotomicPrimePowerValleyTableAndThreeCircuit
end
