module

public import Collatz.FiveAndSevenXOneTwoAndThreeCycles
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify

/-!
# Phase 25 Pillar 2 Wave 5: ALL-`m` General `m`-Circuit `(m - 1)`-Fold Cascade Collapse, General `2`-Circuit `2`-Adic Tower (`d_1 = 1, 2, 3`, Thabit Primes `3 * 2^k - 1`, `w_0 = 3^c` `71.875%` Kill), & Exponential-Order ALL-`e` Perfect-Power Exclusion `2^S - 3^K ≠ n^e`

Pure-theory ALL-`m` / ALL-`K` global no-cycle mechanisms for `3x + 1` depending **ONLY on committed
`HEAD == 92723d5`**, with **ZERO** `K_max` / `m_max` sieves, **ZERO** Baker/Rhin/PNT hypotheses,
and **ZERO** compiler overrides. Every theorem is paired with explicit brutal falsification
witnesses in `3x - 1` and positive `ℤ_{(2)}` rational cycles:

1. **§1. ALL-`m` (`m ≥ 2`) General `m`-Circuit `(m - 1)`-Fold Cascade Collapse Engine (ZERO Constant-Prefix Assumption!)**:
   - **`all_m_circuit_cascade_collapse_engine`**: For EVERY `m ≥ 2` and EVERY general `m`-circuit
     `c` with `(c.w 0 * 3 ^ c.a 0) % 2 ^ (2 * m - 1) = 3` (`q := (w_0 * 3^{a_0}) / 2^{2m-1}`):
     * Automatically forces the ENTIRE `(m - 1)`-fold cascade `d_0 = ... = d_{m-2} = 1`,
       `a_1 = ... = a_{m-1} = 1`, and exact closed-form prefixes
       `w_j = 3^(j - 1) * 2^(2*(m - 1 - j) + 1) * q + 1` (`1 ≤ j < m`);
     * Exact final-step `2`-adic law `2 * (3^(m - 1) * q + 1) = 2^{d_{m-1}} * (w_0 * 2^{a_0} - 1)`;
     * Exact ALL-`m` collapsed master equation
       `w_0 * (2^{a_0 + d_{m-1} + 2m - 2} - 3^{a_0 + m - 1}) = 2^{d_{m-1} + 2m - 2} + 2^{2m - 1} - 3^m`!
   - **`all_m_circuit_cascade_mersenne_exponential_gap_and_trivialization`**: For EVERY `m ≥ 2`,
     if `c.w 0 = 1` and `(3 ^ c.a 0) % 2 ^ (2 * m - 1) = 3`, then EITHER `c = {1}` OR ALL THREE
     exponential lower bounds hold simultaneously:
     `2^(2m - 3) + 1 ≤ c.a 0`, `2 ≤ c.d (m - 1)`, AND `2^(2m - 1) + 7 < 7 * c.d (m - 1) + 3 * m`!
   - **`all_m_circuit_cascade_mod_two_pow_2m_mersenne_trivial`** &
     **`all_m_circuit_cascade_prime_four_pow_sub_three_pow_classification`**:
     At `(w_0 * 3^{a_0}) % 2^(2m) = 3`, BOTH `w_0 = 1` (for EVERY `m ≥ 2`!) AND `Nat.Prime (4^m - 3^m)`
     (e.g., `m ∈ {2 (7), 3 (37), 7 (14197), 17, ...}`, ZERO restriction on `w_0`!) force `c = {1}`!
     (Falsified over `ℤ_{(2)}` at `m = 3`, `4^3 - 3^3 = 37` prime, by `{101/47, 143/47, 119/47}`!)
   - **`all_m_circuit_cascade_mod_two_pow_2m_plus_one_trivial`**: `(w_0 * 3^{a_0}) % 2^(2m + 1) = 3`
     forces `c = {1}` unconditionally for EVERY `m ≥ 2`!

2. **§2. General `2`-Circuit `k`-Collapse `2`-Adic Tower (`d_1 = 1, 2, 3`), Thabit Primes `3 * 2^k - 1`, & `w_0 = 3^c` `71.875%` Kill**:
   - **`two_circuit_k_collapse_two_adic_tower`**: For EVERY `k ≥ 1`, writing `w_0 * 3^{a_0} = 2^{k+2} * q + 2^k + 1`:
     * Exact `w_1 = 2 * q + 1` and `2 * (3 * q + 1) = 2^{d_1} * (w_0 * 2^{a_0} - 1)`;
     * `q % 2 = 0` (`25%` of ALL `2`-circuits): forces `d_1 = 1`, `¬(3 ∣ w_0)`, master equation
       `w_0 * (2^{a_0 + k + 2} - 3^{a_0 + 1}) = 5 * 2^k - 3`, and pinching `(2^{a_0 + 2} - 5) * 2^k ≤ 3^{a_0 + 1} - 3`;
     * `q % 4 = 3` (`12.5%`): forces `d_1 = 2`, exact `3 ∣ w_0 ∧ ¬(9 ∣ w_0)` (`77.8%` `w_0` kill!),
       and `w_0 * (2^{a_0 + k + 3} - 3^{a_0 + 1}) = 3 * (3 * 2^k - 1)`;
     * `q % 8 = 1` (`6.25%`): forces `d_1 = 3`, `¬(3 ∣ w_0)`, and `w_0 * (2^{a_0 + k + 4} - 3^{a_0 + 1}) = 17 * 2^k - 3`.
   - **`two_circuit_d1_two_thabit_prime_empty`**: For EVERY `k ≥ 1` with **`Nat.Prime (3 * 2^k - 1)`**
     (ALL Thabit primes `5, 11, 23, 47, 191, 383, ...`!), ZERO `2`-circuits exist with
     `(w_0 * 3^{a_0}) % 2^{k+4} = 13 * 2^k + 1` (forces `w_0 = 3`, `3^{a_0+1} - 1 = 2^k (2^{a_0+3} - 3)`,
     LTE `2^{k-2} ≤ a_0 + 1 < 2(k + 2) ⇒ k ≤ 5`, zero solutions! Falsified over `ℤ_{(2)}` at `k = 1, 3`!).
   - **`two_circuit_w0_three_pow_even_exponent_kills`**: Proves exact mod-`8` lifting formula
     `((3^(2^e * u) - 1) / 2^(e + 2)) % 8 = if e = 1 then u % 8 else (5 * u) % 8` (`∀ e ≥ 1, u` odd),
     killing `w_0 = 3^{c_0}` (`c_0 ≥ 1`) in the even `c_0 + a_0 = 2^e * u` regime (`+12.5%` + `+3.125%`
     + `+6.25%` for `c_0 ≥ 2` → combined **`71.875%`** density kill for `w_0 = 3^{c_0}`!).

3. **§3. Exponential-Order Coupling ALL-`e` Perfect-Power Exclusion `2^S - 3^K ≠ n^e` (`∀ e ≥ 1`, ZERO Baker!)**:
   - **`denom_ne_pow_all_e_mod80_sixty_pct_zero_baker`**: For EVERY `K ≥ 2, S ≥ 4, e ≥ 1` (`3^K < 2^S`)
     and EVERY odd base `n` with `n % 8 ∈ {1, 3} ∨ n % 80 ∈ {53, 71, 77, 79}` (**`60%` of ALL odd bases**,
     incl. ALL primes `p ≡ 53, 71, 79 (mod 80)` surviving mod-`24`!): `2^S - 3^K ≠ n^e`!
   - **`denom_ne_sixty_one_pow_all_e_zero_baker`**: Proves `2^S - 3^K ≠ 61^e` for EVERY `K ≥ 2, S ≥ 1, e ≥ 1`
     via dual `(3^3, 73)` exponential-order coupling (`61` survives BOTH mod-`24` AND mod-`80`!).

4. **§4. Double Brutal Falsification Contrast (`3x - 1` & Positive `ℤ_{(2)}` Rational Cycles) & Master Capstone**:
   - **`wave5_double_falsification_witnesses`**: Explicit positive `ℤ_{(2)}` `m = 3` cascade witness
     `{101/47, 143/47, 119/47}` (`4^3 - 3^3 = 37` prime!), two `ℤ_{(2)}` Thabit-prime `d_1 = 2` witnesses
     (`{7/23, 11/23}` at `k = 1`, `{19/119, 11/119}` at `k = 3`), `3x - 1` denominator power witnesses
     (`1 = 1^1`, `49 = 7^2`, `77 = 77^1`, `79 = 79^1`, `D_- = 139 ≡ 3 mod 8`), and `3x - 1` `{17..91}`!
-/

@[expose] public section

namespace AllMCircuitCascadeTwoAdicTowerThabitAndPowerExclusionAllKZeroPNT

open FiveAndSevenXOneTwoAndThreeCycles

/-! ## §0. General `m`-Circuit Structures, `p = 2, 3` LTE, & Universal `4 ∑ a_i < 7 ∑ d_i` Ceiling -/

section Wave5Foundations

/-- A positive `m`-circuit of `3x + 1` in odd-valley coordinates `y_i = 2^{a_i} w_i - 1`
(`w_i ≥ 1` completely arbitrary odd integers — ZERO constant-prefix assumption!). -/
structure CascadeMCircuitPos (m : ℕ) where
  hm : 0 < m
  a : Fin m → ℕ
  d : Fin m → ℕ
  w : Fin m → ℕ
  ha_pos : ∀ i, 1 ≤ a i
  hd_pos : ∀ i, 1 ≤ d i
  hw_odd : ∀ i, w i % 2 = 1
  hstep : ∀ i : Fin m,
    w i * 3 ^ a i - 1 = 2 ^ d i * (w (nextIdx hm i) * 2 ^ a (nextIdx hm i) - 1)

/-- Dual positive `m`-circuit of `3x - 1` (`y_i = 2^{a_i} w_i + 1`) for brutal falsification. -/
structure CascadeMCircuitNeg (m : ℕ) where
  hm : 0 < m
  a : Fin m → ℕ
  d : Fin m → ℕ
  w : Fin m → ℕ
  ha_pos : ∀ i, 1 ≤ a i
  hd_pos : ∀ i, 1 ≤ d i
  hw_odd : ∀ i, w i % 2 = 1
  hstep : ∀ i : Fin m,
    w i * 3 ^ a i + 1 = 2 ^ d i * (w (nextIdx hm i) * 2 ^ a (nextIdx hm i) + 1)

private def prevIdx5 {m : ℕ} (hm : 0 < m) (i : Fin m) : Fin m :=
  ⟨(i.1 + m - 1) % m, Nat.mod_lt _ hm⟩

private lemma nextIdx_prevIdx5 {m : ℕ} (hm : 0 < m) (i : Fin m) :
    nextIdx hm (prevIdx5 hm i) = i := by
  ext
  simp only [nextIdx, prevIdx5]
  have h1 : (i.1 + m - 1) % m + 1 ≡ (i.1 + m - 1) + 1 [MOD m] :=
    Nat.ModEq.add_right 1 (Nat.mod_modEq _ m)
  have h2 : (i.1 + m - 1) + 1 = i.1 + m := by omega
  rw [Nat.ModEq] at h1
  rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]

private lemma nextIdx_bijective_w5 {m : ℕ} (hm : 0 < m) : Function.Bijective (nextIdx hm) := by
  refine ⟨?_, ?_⟩
  · intro i j hij
    have hval : (i.1 + 1) % m = (j.1 + 1) % m := congrArg Fin.val hij
    ext
    by_cases hi : i.1 + 1 < m <;> by_cases hj : j.1 + 1 < m
    · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hval; omega
    · have : j.1 + 1 = m := by omega
      rw [Nat.mod_eq_of_lt hi, this, Nat.mod_self] at hval; omega
    · have : i.1 + 1 = m := by omega
      rw [this, Nat.mod_self, Nat.mod_eq_of_lt hj] at hval; omega
    · omega
  · intro i
    exact ⟨prevIdx5 hm i, nextIdx_prevIdx5 hm i⟩

private lemma three_pow_mod_eight_w5 (n : ℕ) : 3 ^ n % 8 = if n % 2 = 0 then 1 else 3 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Nat.mul_mod, ih]; split_ifs <;> omega

private lemma two_pow_mod_three_w5 (n : ℕ) : 2 ^ n % 3 = if n % 2 = 0 then 1 else 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Nat.mul_mod, ih]; split_ifs <;> omega

private lemma two_pow_mul_odd_eq_w5 {e1 e2 u1 u2 : ℕ}
    (hu1 : u1 % 2 = 1) (hu2 : u2 % 2 = 1) (heq : 2 ^ e1 * u1 = 2 ^ e2 * u2) :
    e1 = e2 ∧ u1 = u2 := by
  have he : e1 = e2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsub : 2 ^ e2 = 2 ^ e1 * 2 ^ (e2 - e1) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
      rw [hsub, mul_assoc] at heq
      have hu : u1 = 2 ^ (e2 - e1) * u2 := Nat.eq_of_mul_eq_mul_left (Nat.one_le_pow _ _ (by decide)) heq
      have h2d : 2 ∣ 2 ^ (e2 - e1) := by
        calc 2 = 2 ^ 1 := by decide
          _ ∣ 2 ^ (e2 - e1) := Nat.pow_dvd_pow 2 (by omega)
      have : u1 % 2 = 0 := by rw [hu]; exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h2d u2)
      omega
    · have hsub : 2 ^ e1 = 2 ^ e2 * 2 ^ (e1 - e2) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]
      rw [hsub, mul_assoc] at heq
      have hu : 2 ^ (e1 - e2) * u1 = u2 := Nat.eq_of_mul_eq_mul_left (Nat.one_le_pow _ _ (by decide)) heq
      have h2d : 2 ∣ 2 ^ (e1 - e2) := by
        calc 2 = 2 ^ 1 := by decide
          _ ∣ 2 ^ (e1 - e2) := Nat.pow_dvd_pow 2 (by omega)
      have : u2 % 2 = 0 := by rw [← hu]; exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h2d u1)
      omega
  subst he
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (Nat.one_le_pow _ _ (by decide)) heq⟩

private lemma cascadeMCircuitPos_three_pow_lt_two_pow {m : ℕ} (c : CascadeMCircuitPos m) :
    3 ^ (∑ i : Fin m, c.a i) < 2 ^ ((∑ i : Fin m, c.a i) + ∑ i : Fin m, c.d i) := by
  have hstep_lt : ∀ i : Fin m,
      c.w i * 3 ^ c.a i < 2 ^ c.d i * (c.w (nextIdx c.hm i) * 2 ^ c.a (nextIdx c.hm i)) := by
    intro i
    have hs := c.hstep i
    have h1 : 1 ≤ c.w i * 3 ^ c.a i :=
      Nat.mul_pos (by have := c.hw_odd i; omega) (Nat.one_le_pow _ _ (by decide))
    have h2 : 1 ≤ c.w (nextIdx c.hm i) * 2 ^ c.a (nextIdx c.hm i) :=
      Nat.mul_pos (by have := c.hw_odd (nextIdx c.hm i); omega) (Nat.one_le_pow _ _ (by decide))
    have h2d : 2 ≤ 2 ^ c.d i := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ c.d i := Nat.pow_le_pow_right (by decide) (c.hd_pos i)
    have hexp : 2 ^ c.d i * (c.w (nextIdx c.hm i) * 2 ^ c.a (nextIdx c.hm i) - 1) + 2 ^ c.d i =
        2 ^ c.d i * (c.w (nextIdx c.hm i) * 2 ^ c.a (nextIdx c.hm i)) := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel h2]
    omega
  have hprod_lt :
      ∏ i : Fin m, (c.w i * 3 ^ c.a i) <
      ∏ i : Fin m, (2 ^ c.d i * (c.w (nextIdx c.hm i) * 2 ^ c.a (nextIdx c.hm i))) := by
    let i0 : Fin m := ⟨0, c.hm⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
    have hle : ∏ i ∈ Finset.univ.erase i0, (c.w i * 3 ^ c.a i) ≤
        ∏ i ∈ Finset.univ.erase i0, (2 ^ c.d i * (c.w (nextIdx c.hm i) * 2 ^ c.a (nextIdx c.hm i))) :=
      Finset.prod_le_prod (fun i _ => le_of_lt (hstep_lt i))
    have hpos : 0 < ∏ i ∈ Finset.univ.erase i0, (2 ^ c.d i * (c.w (nextIdx c.hm i) * 2 ^ c.a (nextIdx c.hm i))) :=
      Finset.prod_pos (fun i _ => Nat.mul_pos (Nat.one_le_pow _ _ (by decide))
        (Nat.mul_pos (by have := c.hw_odd (nextIdx c.hm i); omega) (Nat.one_le_pow _ _ (by decide))))
    calc (c.w i0 * 3 ^ c.a i0) * ∏ i ∈ Finset.univ.erase i0, (c.w i * 3 ^ c.a i)
        ≤ (c.w i0 * 3 ^ c.a i0) * ∏ i ∈ Finset.univ.erase i0,
            (2 ^ c.d i * (c.w (nextIdx c.hm i) * 2 ^ c.a (nextIdx c.hm i))) :=
          Nat.mul_le_mul_left _ hle
      _ < (2 ^ c.d i0 * (c.w (nextIdx c.hm i0) * 2 ^ c.a (nextIdx c.hm i0))) *
            ∏ i ∈ Finset.univ.erase i0,
              (2 ^ c.d i * (c.w (nextIdx c.hm i) * 2 ^ c.a (nextIdx c.hm i))) :=
          Nat.mul_lt_mul_of_pos_right (hstep_lt i0) hpos
  have hlhs : ∏ i : Fin m, (c.w i * 3 ^ c.a i) =
      (∏ i : Fin m, c.w i) * 3 ^ (∑ i : Fin m, c.a i) := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hrhs : ∏ i : Fin m, (2 ^ c.d i * (c.w (nextIdx c.hm i) * 2 ^ c.a (nextIdx c.hm i))) =
      (∏ i : Fin m, c.w i) * 2 ^ ((∑ i : Fin m, c.a i) + ∑ i : Fin m, c.d i) := by
    have h1 : ∏ i : Fin m, (2 ^ c.d i * (c.w (nextIdx c.hm i) * 2 ^ c.a (nextIdx c.hm i))) =
        (∏ i : Fin m, 2 ^ c.d i) * ∏ i : Fin m, (c.w (nextIdx c.hm i) * 2 ^ c.a (nextIdx c.hm i)) :=
      Finset.prod_mul_distrib
    have h2 : ∏ i : Fin m, (c.w (nextIdx c.hm i) * 2 ^ c.a (nextIdx c.hm i)) =
        (∏ i : Fin m, c.w (nextIdx c.hm i)) * ∏ i : Fin m, 2 ^ c.a (nextIdx c.hm i) :=
      Finset.prod_mul_distrib
    have hpw : ∏ i : Fin m, c.w (nextIdx c.hm i) = ∏ i : Fin m, c.w i :=
      Fintype.prod_bijective (nextIdx c.hm) (nextIdx_bijective_w5 c.hm) _ _ (fun _ => rfl)
    have hpa : ∏ i : Fin m, 2 ^ c.a (nextIdx c.hm i) = ∏ i : Fin m, 2 ^ c.a i :=
      Fintype.prod_bijective (nextIdx c.hm) (nextIdx_bijective_w5 c.hm) _ _ (fun _ => rfl)
    rw [h1, h2, hpw, hpa, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, pow_add]
    ring
  rw [hlhs, hrhs] at hprod_lt
  exact Nat.lt_of_mul_lt_mul_left hprod_lt

private lemma cascadeMCircuitPos_four_sum_a_lt_seven_sum_d {m : ℕ} (c : CascadeMCircuitPos m) :
    4 * (∑ i : Fin m, c.a i) < 7 * (∑ i : Fin m, c.d i) := by
  set K := ∑ i : Fin m, c.a i
  set D := ∑ i : Fin m, c.d i
  have hK_pos : 1 ≤ K := by
    have hle : c.a ⟨0, c.hm⟩ ≤ K := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    have := c.ha_pos ⟨0, c.hm⟩; omega
  have hlt : 3 ^ K < 2 ^ (K + D) := cascadeMCircuitPos_three_pow_lt_two_pow c
  have hpow7 : (3 ^ K) ^ 7 < (2 ^ (K + D)) ^ 7 := Nat.pow_lt_pow_left hlt (by decide)
  have h2187 : 2187 ^ K < 2 ^ (7 * (K + D)) := by
    have hl : (3 ^ K) ^ 7 = 2187 ^ K := by rw [← pow_mul, mul_comm K 7, pow_mul]; norm_num
    have hr : (2 ^ (K + D)) ^ 7 = 2 ^ (7 * (K + D)) := by rw [← pow_mul, mul_comm]
    rwa [hl, hr] at hpow7
  have h2048 : 2 ^ (11 * K) < 2187 ^ K := by
    have hl : 2 ^ (11 * K) = 2048 ^ K := by rw [pow_mul]; norm_num
    rw [hl]
    exact Nat.pow_lt_pow_left (by decide : 2048 < 2187) (by omega)
  have hexp : 11 * K < 7 * (K + D) :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_trans h2048 h2187)
  omega

-- Standalone Pure-ℕ `p = 2` and `p = 3` LTE Order Theorems.

private lemma three_pow_two_pow_exact_w5 (k : ℕ) :
    ∃ u : ℕ, u % 2 = 1 ∧ 3 ^ (2 ^ (k + 1)) = 1 + 2 ^ (k + 3) * u := by
  induction k with
  | zero => exact ⟨1, by decide, by decide⟩
  | succ k ih =>
    rcases ih with ⟨u, hu, heq⟩
    refine ⟨u + 2 ^ (k + 2) * u ^ 2, ?_, ?_⟩
    · have h2d : 2 ∣ 2 ^ (k + 2) := by
        calc 2 = 2 ^ 1 := by decide
          _ ∣ 2 ^ (k + 2) := Nat.pow_dvd_pow 2 (by omega)
      have h0 : (2 ^ (k + 2) * u ^ 2) % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h2d _)
      omega
    · have hpow : 3 ^ (2 ^ (k + 2)) = (3 ^ (2 ^ (k + 1))) ^ 2 := by rw [← pow_mul, pow_succ]
      rw [hpow, heq]
      have hsq : 2 ^ (k + 4) * 2 ^ (k + 2) = (2 ^ (k + 3)) ^ 2 := by
        rw [← pow_add, sq, ← pow_add]; congr 1; omega
      calc (1 + 2 ^ (k + 3) * u) ^ 2
          = 1 + 2 * (2 ^ (k + 3) * u) + (2 ^ (k + 3)) ^ 2 * u ^ 2 := by ring
        _ = 1 + 2 ^ (k + 4) * u + (2 ^ (k + 4) * 2 ^ (k + 2)) * u ^ 2 := by
            rw [← hsq, pow_succ']; ring
        _ = 1 + 2 ^ (k + 4) * (u + 2 ^ (k + 2) * u ^ 2) := by ring

private lemma one_add_two_pow_mul_pow_mod_w5 (a u q : ℕ) (ha : 2 ≤ a) :
    (1 + 2 ^ a * u) ^ q % 2 ^ (a + 1) = (1 + q * 2 ^ a * u) % 2 ^ (a + 1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hmul_mod : ((1 + 2 ^ a * u) ^ q * (1 + 2 ^ a * u)) % 2 ^ (a + 1) =
        ((1 + q * 2 ^ a * u) * (1 + 2 ^ a * u)) % 2 ^ (a + 1) := by
      rw [Nat.mul_mod, ih, ← Nat.mul_mod]
    rw [pow_succ, hmul_mod]
    have hsq_dvd : 2 ^ (a + 1) ∣ 2 ^ a * 2 ^ a := by rw [← pow_add]; exact Nat.pow_dvd_pow 2 (by omega)
    rcases hsq_dvd with ⟨t, ht⟩
    have hexp : (1 + q * 2 ^ a * u) * (1 + 2 ^ a * u) =
        (1 + (q + 1) * 2 ^ a * u) + 2 ^ (a + 1) * (t * q * u ^ 2) := by
      calc (1 + q * 2 ^ a * u) * (1 + 2 ^ a * u)
          = 1 + (q + 1) * 2 ^ a * u + (2 ^ a * 2 ^ a) * (q * u ^ 2) := by ring
        _ = (1 + (q + 1) * 2 ^ a * u) + 2 ^ (a + 1) * (t * q * u ^ 2) := by rw [ht]; ring
    rw [hexp, Nat.add_mul_mod_self_left]

private lemma two_pow_dvd_three_pow_sub_one_ord_w5 {B t : ℕ} (hB : 3 ≤ B)
    (hdvd : 2 ^ B ∣ 3 ^ t - 1) : 2 ^ (B - 2) ∣ t := by
  obtain ⟨k, rfl⟩ : ∃ k, B = k + 3 := ⟨B - 3, by omega⟩
  clear hB
  rw [show k + 3 - 2 = k + 1 by omega]
  revert hdvd
  induction k with
  | zero =>
    intro hdvd
    have h8 : 8 ∣ 3 ^ t - 1 := by simpa using hdvd
    have hge1 : 1 ≤ 3 ^ t := Nat.one_le_pow _ _ (by decide)
    have hm8 : 3 ^ t % 8 = 1 := by omega
    have h3m8 := three_pow_mod_eight_w5 t
    rw [hm8] at h3m8
    exact Nat.dvd_of_mod_eq_zero (by split_ifs at h3m8 <;> omega)
  | succ k ih =>
    intro hdvd
    have hprev : 2 ^ (k + 3) ∣ 3 ^ t - 1 :=
      dvd_trans (Nat.pow_dvd_pow 2 (by omega : k + 3 ≤ k + 4)) hdvd
    obtain ⟨q, hq⟩ := ih hprev
    obtain ⟨u, hu_odd, heq⟩ := three_pow_two_pow_exact_w5 k
    have hge1 : 1 ≤ 3 ^ t := Nat.one_le_pow _ _ (by decide)
    have hmod_next : 3 ^ t % 2 ^ (k + 4) = 1 := by
      have h1lt : 1 < 2 ^ (k + 4) := by
        calc 1 < 2 ^ 1 := by decide
          _ ≤ 2 ^ (k + 4) := Nat.pow_le_pow_right (by decide) (by omega)
      have hm0 : (3 ^ t - 1) % 2 ^ (k + 4) = 0 := Nat.mod_eq_zero_of_dvd hdvd
      have hadd : (3 ^ t - 1) + 1 = 3 ^ t := Nat.sub_add_cancel hge1
      rw [← hadd, Nat.add_mod, hm0, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt h1lt]
    have hpow_q : 3 ^ t = (1 + 2 ^ (k + 3) * u) ^ q := by rw [hq, pow_mul, heq]
    rw [hpow_q, one_add_two_pow_mul_pow_mod_w5 (k + 3) u q (by omega)] at hmod_next
    have hq_even : 2 ∣ q := by
      have hdiv : 2 ^ (k + 4) ∣ q * 2 ^ (k + 3) * u := by
        have hme : (q * 2 ^ (k + 3) * u) + 1 ≡ 0 + 1 [MOD 2 ^ (k + 4)] := by
          rw [zero_add, Nat.ModEq, add_comm, hmod_next]
          exact (Nat.mod_eq_of_lt (by
            calc 1 < 2 ^ 1 := by decide
              _ ≤ 2 ^ (k + 4) := Nat.pow_le_pow_right (by decide) (by omega))).symm
        exact Nat.dvd_of_mod_eq_zero (Nat.ModEq.add_right_cancel' 1 hme)
      have h2eq : 2 ^ (k + 4) = 2 ^ (k + 3) * 2 := by rw [pow_succ]
      rw [h2eq, show q * 2 ^ (k + 3) * u = 2 ^ (k + 3) * (q * u) by ring] at hdiv
      have h2qu : 2 ∣ q * u := (mul_dvd_mul_iff_left (by positivity)).mp hdiv
      have : (q * u) % 2 = 0 := Nat.mod_eq_zero_of_dvd h2qu
      rw [Nat.mul_mod, hu_odd] at this
      exact Nat.dvd_of_mod_eq_zero (by omega)
    rcases hq_even with ⟨r, hr⟩
    refine ⟨r, ?_⟩
    rw [hq, hr, pow_succ]; ring

private lemma two_pow_two_mul_three_pow_exact_w5 (k : ℕ) :
    ∃ u : ℕ, u % 3 ≠ 0 ∧ 2 ^ (2 * 3 ^ k) = 1 + 3 ^ (k + 1) * u := by
  induction k with
  | zero => exact ⟨1, by decide, by decide⟩
  | succ k ih =>
    rcases ih with ⟨u, hu, heq⟩
    refine ⟨u + 3 ^ (k + 1) * u ^ 2 + 3 ^ (2 * k + 1) * u ^ 3, ?_, ?_⟩
    · have h3_1 : 3 ∣ 3 ^ (k + 1) := by
        calc 3 = 3 ^ 1 := by decide
          _ ∣ 3 ^ (k + 1) := Nat.pow_dvd_pow 3 (by omega)
      have h3_2 : 3 ∣ 3 ^ (2 * k + 1) := by
        calc 3 = 3 ^ 1 := by decide
          _ ∣ 3 ^ (2 * k + 1) := Nat.pow_dvd_pow 3 (by omega)
      have hm1 : (3 ^ (k + 1) * u ^ 2) % 3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h3_1 _)
      have hm2 : (3 ^ (2 * k + 1) * u ^ 3) % 3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h3_2 _)
      omega
    · have hpow : 2 ^ (2 * 3 ^ (k + 1)) = (2 ^ (2 * 3 ^ k)) ^ 3 := by rw [← pow_mul, pow_succ]; ring_nf
      rw [hpow, heq]
      have h1 : 3 ^ (k + 2) * 3 ^ (k + 1) = 3 * (3 ^ (k + 1)) ^ 2 := by rw [pow_succ', sq]; ring
      have h2 : 3 ^ (k + 2) * 3 ^ (2 * k + 1) = (3 ^ (k + 1)) ^ 3 := by
        rw [← pow_add, show k + 2 + (2 * k + 1) = (k + 1) * 3 by omega, pow_mul]
      calc (1 + 3 ^ (k + 1) * u) ^ 3
          = 1 + 3 * (3 ^ (k + 1) * u) + 3 * (3 ^ (k + 1)) ^ 2 * u ^ 2 + (3 ^ (k + 1)) ^ 3 * u ^ 3 := by ring
        _ = 1 + 3 ^ (k + 2) * u + 3 ^ (k + 2) * 3 ^ (k + 1) * u ^ 2 + 3 ^ (k + 2) * 3 ^ (2 * k + 1) * u ^ 3 := by
            rw [← h1, ← h2, pow_succ']; ring
        _ = 1 + 3 ^ (k + 2) * (u + 3 ^ (k + 1) * u ^ 2 + 3 ^ (2 * k + 1) * u ^ 3) := by ring

private lemma one_add_three_pow_mul_pow_mod_w5 (a u q : ℕ) (ha : 1 ≤ a) :
    (1 + 3 ^ a * u) ^ q % 3 ^ (a + 1) = (1 + q * 3 ^ a * u) % 3 ^ (a + 1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hmul_mod : ((1 + 3 ^ a * u) ^ q * (1 + 3 ^ a * u)) % 3 ^ (a + 1) =
        ((1 + q * 3 ^ a * u) * (1 + 3 ^ a * u)) % 3 ^ (a + 1) := by
      rw [Nat.mul_mod, ih, ← Nat.mul_mod]
    rw [pow_succ, hmul_mod]
    have hsq_dvd : 3 ^ (a + 1) ∣ 3 ^ a * 3 ^ a := by rw [← pow_add]; exact Nat.pow_dvd_pow 3 (by omega)
    rcases hsq_dvd with ⟨t, ht⟩
    have hexp : (1 + q * 3 ^ a * u) * (1 + 3 ^ a * u) =
        (1 + (q + 1) * 3 ^ a * u) + 3 ^ (a + 1) * (t * q * u ^ 2) := by
      calc (1 + q * 3 ^ a * u) * (1 + 3 ^ a * u)
          = 1 + (q + 1) * 3 ^ a * u + (3 ^ a * 3 ^ a) * (q * u ^ 2) := by ring
        _ = (1 + (q + 1) * 3 ^ a * u) + 3 ^ (a + 1) * (t * q * u ^ 2) := by rw [ht]; ring
    rw [hexp, Nat.add_mul_mod_self_left]

private lemma three_pow_dvd_two_pow_sub_one_ord_w5 {A d : ℕ} (hA : 1 ≤ A)
    (hdvd : 3 ^ A ∣ 2 ^ d - 1) : 2 * 3 ^ (A - 1) ∣ d := by
  induction A with
  | zero => omega
  | succ a ih =>
    cases a with
    | zero =>
      simp only [Nat.add_sub_cancel, pow_zero, mul_one]
      have h3dvd : 3 ∣ 2 ^ d - 1 := by simpa using hdvd
      have h2ge1 : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide)
      have hmod3 : 2 ^ d % 3 = 1 := by omega
      have h2m3 := two_pow_mod_three_w5 d
      rw [hmod3] at h2m3
      exact Nat.dvd_of_mod_eq_zero (by split_ifs at h2m3 <;> omega)
    | succ a' =>
      have ha1 : 1 ≤ a' + 1 := by omega
      have hdvd_prev : 3 ^ (a' + 1) ∣ 2 ^ d - 1 :=
        dvd_trans (Nat.pow_dvd_pow 3 (by omega : a' + 1 ≤ a' + 2)) hdvd
      obtain ⟨q, hq⟩ := ih ha1 hdvd_prev
      simp only [Nat.add_sub_cancel] at hq ⊢
      obtain ⟨u, hu_ndvd, heq⟩ := two_pow_two_mul_three_pow_exact_w5 a'
      have hge1 : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide)
      have hmod_next : 2 ^ d % 3 ^ (a' + 2) = 1 := by
        have h1lt : 1 < 3 ^ (a' + 2) := by
          calc 1 < 3 ^ 1 := by decide
            _ ≤ 3 ^ (a' + 2) := Nat.pow_le_pow_right (by decide) (by omega)
        have hm0 : (2 ^ d - 1) % 3 ^ (a' + 2) = 0 := Nat.mod_eq_zero_of_dvd hdvd
        have hadd : (2 ^ d - 1) + 1 = 2 ^ d := Nat.sub_add_cancel hge1
        rw [← hadd, Nat.add_mod, hm0, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt h1lt]
      have hpow_q : 2 ^ d = (1 + 3 ^ (a' + 1) * u) ^ q := by rw [hq, pow_mul, heq]
      rw [hpow_q, one_add_three_pow_mul_pow_mod_w5 (a' + 1) u q (by omega)] at hmod_next
      have hq3 : 3 ∣ q := by
        have hdiv : 3 ^ (a' + 2) ∣ q * 3 ^ (a' + 1) * u := by
          have hme : (q * 3 ^ (a' + 1) * u) + 1 ≡ 0 + 1 [MOD 3 ^ (a' + 2)] := by
            rw [zero_add, Nat.ModEq, add_comm, hmod_next]
            exact (Nat.mod_eq_of_lt (by
              calc 1 < 3 ^ 1 := by decide
                _ ≤ 3 ^ (a' + 2) := Nat.pow_le_pow_right (by decide) (by omega))).symm
          exact Nat.dvd_of_mod_eq_zero (Nat.ModEq.add_right_cancel' 1 hme)
        have h3eq : 3 ^ (a' + 2) = 3 ^ (a' + 1) * 3 := by rw [pow_succ]
        rw [h3eq, show q * 3 ^ (a' + 1) * u = 3 ^ (a' + 1) * (q * u) by ring] at hdiv
        have h3qu : 3 ∣ q * u := (mul_dvd_mul_iff_left (by positivity)).mp hdiv
        have : (q * u) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3qu
        rw [Nat.mul_mod] at this
        exact Nat.dvd_of_mod_eq_zero (by
          have : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
          rcases this with h | h | h
          · exact h
          · rw [h] at this; omega
          · rw [h] at this; omega)
      rcases hq3 with ⟨r, hr⟩
      refine ⟨r, ?_⟩
      rw [hq, hr, pow_succ]; ring

end Wave5Foundations

/-! ## §1. ALL-`m` (`m ≥ 2`) General `m`-Circuit `(m - 1)`-Fold Cascade Collapse Engine -/

section AllMCircuitCascadeEngine

/-- **THEOREM 1 (ALL-`m` GENERAL `m`-CIRCUIT `(m - 1)`-FOLD CASCADE COLLAPSE ENGINE)**:
For **EVERY `m ≥ 2`** and **EVERY general `m`-circuit `c : CascadeMCircuitPos m`** (ZERO
constant-prefix assumption!) satisfying `(c.w 0 * 3 ^ c.a 0) % 2 ^ (2 * m - 1) = 3`
(letting `q := (c.w 0 * 3 ^ c.a 0) / 2 ^ (2 * m - 1)`):
1. **Complete `(m - 1)`-Fold Cascade**:
   - `∀ j, (hj : j < m - 1) → c.d ⟨j, by omega⟩ = 1`;
   - `∀ j, (hj1 : 1 ≤ j) → (hjm : j < m) → c.a ⟨j, hjm⟩ = 1 ∧ c.w ⟨j, hjm⟩ = 3 ^ (j - 1) * 2 ^ (2 * (m - 1 - j) + 1) * q + 1`;
2. **Exact Final-Step `2`-Adic Law**:
   `2 * (3 ^ (m - 1) * q + 1) = 2 ^ c.d ⟨m - 1, _⟩ * (c.w 0 * 2 ^ c.a 0 - 1)`;
3. **Exact ALL-`m` Collapsed Master Equation**:
   `3 ^ (c.a 0 + m - 1) < 2 ^ (c.a 0 + c.d ⟨m - 1, _⟩ + 2 * m - 2)` AND
   `c.w 0 * (2 ^ (c.a 0 + c.d ⟨m - 1, _⟩ + 2 * m - 2) - 3 ^ (c.a 0 + m - 1)) = 2 ^ (c.d ⟨m - 1, _⟩ + 2 * m - 2) + 2 ^ (2 * m - 1) - 3 ^ m`! -/
theorem all_m_circuit_cascade_collapse_engine {m : ℕ} (hm2 : 2 ≤ m)
    (c : CascadeMCircuitPos m)
    (hcoll : (c.w ⟨0, c.hm⟩ * 3 ^ c.a ⟨0, c.hm⟩) % 2 ^ (2 * m - 1) = 3) :
    let q := (c.w ⟨0, c.hm⟩ * 3 ^ c.a ⟨0, c.hm⟩) / 2 ^ (2 * m - 1)
    let a₀ := c.a ⟨0, c.hm⟩
    let dlast := c.d ⟨m - 1, by omega⟩
    let w₀ := c.w ⟨0, c.hm⟩
    (∀ j : ℕ, (hj : j < m - 1) → c.d ⟨j, by omega⟩ = 1) ∧
    (∀ j : ℕ, 1 ≤ j → (hjm : j < m) →
      c.a ⟨j, hjm⟩ = 1 ∧ c.w ⟨j, hjm⟩ = 3 ^ (j - 1) * 2 ^ (2 * (m - 1 - j) + 1) * q + 1) ∧
    (2 * (3 ^ (m - 1) * q + 1) = 2 ^ dlast * (w₀ * 2 ^ a₀ - 1)) ∧
    (3 ^ (a₀ + m - 1) < 2 ^ (a₀ + dlast + 2 * m - 2)) ∧
    (w₀ * (2 ^ (a₀ + dlast + 2 * m - 2) - 3 ^ (a₀ + m - 1)) =
      2 ^ (dlast + 2 * m - 2) + 2 ^ (2 * m - 1) - 3 ^ m) := by
  intro q a₀ dlast w₀
  have hdiv : w₀ * 3 ^ a₀ = 2 ^ (2 * m - 1) * q + 3 := by
    have hdm := Nat.div_add_mod (w₀ * 3 ^ a₀) (2 ^ (2 * m - 1))
    rw [hcoll] at hdm; exact hdm.symm
  -- Core inductive cascade across `j = 1 .. m - 1`:
  have hcas : ∀ j : ℕ, 1 ≤ j → (hjm : j < m) →
      c.d ⟨j - 1, by omega⟩ = 1 ∧ c.a ⟨j, hjm⟩ = 1 ∧
      c.w ⟨j, hjm⟩ = 3 ^ (j - 1) * 2 ^ (2 * (m - 1 - j) + 1) * q + 1 := by
    intro j
    induction j with
    | zero => intro h1; omega
    | succ j ih =>
      intro _ hjm
      cases j with
      | zero =>
        -- Base `j = 1`: from `c.hstep 0` and `w₀ * 3^a₀ = 2^(2m-1)*q + 3`
        have hs0 := c.hstep ⟨0, c.hm⟩
        have hnxt0 : nextIdx c.hm ⟨0, c.hm⟩ = ⟨1, hjm⟩ := by
          ext; simp [nextIdx, Nat.mod_eq_of_lt hjm]
        rw [hnxt0] at hs0
        have hlhs0 : w₀ * 3 ^ a₀ - 1 = 2 ^ 1 * (2 ^ (2 * m - 2) * q + 1) := by
          have hexp : 2 ^ (2 * m - 1) = 2 * 2 ^ (2 * m - 2) := by
            conv_lhs => rw [show 2 * m - 1 = (2 * m - 2) + 1 by omega]
            rw [pow_succ']
          rw [hdiv, hexp, Nat.add_sub_assoc (by decide : 1 ≤ 3)]; ring
        have hodd_q0 : (2 ^ (2 * m - 2) * q + 1) % 2 = 1 := by
          have h2d : 2 ∣ 2 ^ (2 * m - 2) := by
            calc 2 = 2 ^ 1 := by decide
              _ ∣ 2 ^ (2 * m - 2) := Nat.pow_dvd_pow 2 (by omega)
          have h0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h2d q)
          omega
        have hodd_r0 : (c.w ⟨1, hjm⟩ * 2 ^ c.a ⟨1, hjm⟩ - 1) % 2 = 1 := by
          have h2d : 2 ∣ 2 ^ c.a ⟨1, hjm⟩ := by
            calc 2 = 2 ^ 1 := by decide
              _ ∣ 2 ^ c.a ⟨1, hjm⟩ := Nat.pow_dvd_pow 2 (c.ha_pos _)
          have h0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h2d (c.w ⟨1, hjm⟩))
          have hw1 : 1 ≤ c.w ⟨1, hjm⟩ := by have := c.hw_odd ⟨1, hjm⟩; omega
          have hge2 : 2 ≤ c.w ⟨1, hjm⟩ * 2 ^ c.a ⟨1, hjm⟩ := by
            have := Nat.le_of_dvd (Nat.one_le_pow _ _ (by decide)) h2d; nlinarith
          omega
        have heq0 : 2 ^ 1 * (2 ^ (2 * m - 2) * q + 1) =
            2 ^ c.d ⟨0, c.hm⟩ * (c.w ⟨1, hjm⟩ * 2 ^ c.a ⟨1, hjm⟩ - 1) := by
          rw [← hlhs0]; exact hs0
        obtain ⟨hd0_eq, hq0_eq⟩ := two_pow_mul_odd_eq_w5 hodd_q0 hodd_r0 heq0
        have hw1_mul : 2 ^ 1 * (2 ^ (2 * m - 3) * q + 1) = 2 ^ c.a ⟨1, hjm⟩ * c.w ⟨1, hjm⟩ := by
          have hge1 : 1 ≤ c.w ⟨1, hjm⟩ * 2 ^ c.a ⟨1, hjm⟩ :=
            Nat.mul_pos (by have := c.hw_odd ⟨1, hjm⟩; omega) (Nat.one_le_pow _ _ (by decide))
          have hexp : 2 ^ (2 * m - 2) = 2 * 2 ^ (2 * m - 3) := by
            rw [show 2 * m - 2 = (2 * m - 3) + 1 by omega, pow_succ']
          rw [hexp] at hq0_eq
          have : c.w ⟨1, hjm⟩ * 2 ^ c.a ⟨1, hjm⟩ = 2 * 2 ^ (2 * m - 3) * q + 2 := by omega
          rw [mul_comm (2 ^ c.a ⟨1, hjm⟩), this, pow_one]; ring
        have hodd_w1 : (2 ^ (2 * m - 3) * q + 1) % 2 = 1 := by
          have h2d : 2 ∣ 2 ^ (2 * m - 3) := by
            calc 2 = 2 ^ 1 := by decide
              _ ∣ 2 ^ (2 * m - 3) := Nat.pow_dvd_pow 2 (by omega)
          have h0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h2d q)
          omega
        obtain ⟨ha1_eq, hw1_eq⟩ := two_pow_mul_odd_eq_w5 hodd_w1 (c.hw_odd ⟨1, hjm⟩) hw1_mul
        refine ⟨hd0_eq.symm, ha1_eq.symm, ?_⟩
        rw [← hw1_eq]
        have hexp : 2 * (m - 1 - 1) + 1 = 2 * m - 3 := by omega
        rw [Nat.sub_self, pow_zero, one_mul, hexp]
      | succ j' =>
        -- Inductive step `j' + 1 → j' + 2`:
        have hj1_lt : j' + 1 < m := by omega
        obtain ⟨_, haj, hwj⟩ := ih (by omega) hj1_lt
        have hsj := c.hstep ⟨j' + 1, hj1_lt⟩
        have hnxtj : nextIdx c.hm ⟨j' + 1, hj1_lt⟩ = ⟨j' + 2, hjm⟩ := by
          ext; simp [nextIdx, Nat.mod_eq_of_lt hjm]
        rw [hnxtj, haj, pow_one, hwj] at hsj
        set r := 2 * (m - 1 - (j' + 2)) + 1
        have hexp_r : 2 * (m - 1 - (j' + 1)) + 1 = r + 2 := by omega
        have hlhsj : (3 ^ (j' + 1 - 1) * 2 ^ (2 * (m - 1 - (j' + 1)) + 1) * q + 1) * 3 - 1 =
            2 ^ 1 * (3 ^ (j' + 1) * 2 ^ (r + 1) * q + 1) := by
          rw [Nat.add_sub_cancel, hexp_r]
          have hp2 : 2 ^ (r + 2) = 2 * 2 ^ (r + 1) := by rw [pow_succ']
          have hp3 : 3 ^ (j' + 1) = 3 ^ j' * 3 := by rw [pow_succ]
          rw [hp2, hp3, add_mul, one_mul, Nat.add_sub_assoc (by decide : 1 ≤ 3)]; ring
        have hodd_qj : (3 ^ (j' + 1) * 2 ^ (r + 1) * q + 1) % 2 = 1 := by
          have h2d : 2 ∣ 2 ^ (r + 1) := by
            calc 2 = 2 ^ 1 := by decide
              _ ∣ 2 ^ (r + 1) := Nat.pow_dvd_pow 2 (by omega)
          have h0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h2d (3 ^ (j' + 1))) q)
          omega
        have hodd_rj : (c.w ⟨j' + 2, hjm⟩ * 2 ^ c.a ⟨j' + 2, hjm⟩ - 1) % 2 = 1 := by
          have h2d : 2 ∣ 2 ^ c.a ⟨j' + 2, hjm⟩ := by
            calc 2 = 2 ^ 1 := by decide
              _ ∣ 2 ^ c.a ⟨j' + 2, hjm⟩ := Nat.pow_dvd_pow 2 (c.ha_pos _)
          have h0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h2d (c.w ⟨j' + 2, hjm⟩))
          have hw1 : 1 ≤ c.w ⟨j' + 2, hjm⟩ := by have := c.hw_odd ⟨j' + 2, hjm⟩; omega
          have hge2 : 2 ≤ c.w ⟨j' + 2, hjm⟩ * 2 ^ c.a ⟨j' + 2, hjm⟩ := by
            have := Nat.le_of_dvd (Nat.one_le_pow _ _ (by decide)) h2d; nlinarith
          omega
        have heqj : 2 ^ 1 * (3 ^ (j' + 1) * 2 ^ (r + 1) * q + 1) =
            2 ^ c.d ⟨j' + 1, hj1_lt⟩ * (c.w ⟨j' + 2, hjm⟩ * 2 ^ c.a ⟨j' + 2, hjm⟩ - 1) := by
          rw [← hlhsj]; exact hsj
        obtain ⟨hdj_eq, hqj_eq⟩ := two_pow_mul_odd_eq_w5 hodd_qj hodd_rj heqj
        have hw_next_mul : 2 ^ 1 * (3 ^ (j' + 1) * 2 ^ r * q + 1) =
            2 ^ c.a ⟨j' + 2, hjm⟩ * c.w ⟨j' + 2, hjm⟩ := by
          have hge1 : 1 ≤ c.w ⟨j' + 2, hjm⟩ * 2 ^ c.a ⟨j' + 2, hjm⟩ :=
            Nat.mul_pos (by have := c.hw_odd ⟨j' + 2, hjm⟩; omega) (Nat.one_le_pow _ _ (by decide))
          have hp2 : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ']
          rw [hp2] at hqj_eq
          have : c.w ⟨j' + 2, hjm⟩ * 2 ^ c.a ⟨j' + 2, hjm⟩ = 3 ^ (j' + 1) * (2 * 2 ^ r) * q + 2 := by omega
          rw [mul_comm (2 ^ c.a ⟨j' + 2, hjm⟩), this, pow_one]; ring
        have hodd_wn : (3 ^ (j' + 1) * 2 ^ r * q + 1) % 2 = 1 := by
          have h2d : 2 ∣ 2 ^ r := by
            calc 2 = 2 ^ 1 := by decide
              _ ∣ 2 ^ r := Nat.pow_dvd_pow 2 (by omega)
          have h0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h2d (3 ^ (j' + 1))) q)
          omega
        obtain ⟨han_eq, hwn_eq⟩ := two_pow_mul_odd_eq_w5 hodd_wn (c.hw_odd ⟨j' + 2, hjm⟩) hw_next_mul
        refine ⟨hdj_eq.symm, han_eq.symm, ?_⟩
        rw [← hwn_eq, Nat.add_sub_cancel]
  -- Extract Parts (1) and (2):
  have hd_all : ∀ j : ℕ, (hj : j < m - 1) → c.d ⟨j, by omega⟩ = 1 := by
    intro j hj
    have := (hcas (j + 1) (by omega) (by omega)).1
    simpa [Nat.add_sub_cancel] using this
  have haw_all : ∀ j : ℕ, 1 ≤ j → (hjm : j < m) →
      c.a ⟨j, hjm⟩ = 1 ∧ c.w ⟨j, hjm⟩ = 3 ^ (j - 1) * 2 ^ (2 * (m - 1 - j) + 1) * q + 1 :=
    fun j hj1 hjm => (hcas j hj1 hjm).2
  -- Final step `m - 1`:
  have hfinal : 2 * (3 ^ (m - 1) * q + 1) = 2 ^ dlast * (w₀ * 2 ^ a₀ - 1) := by
    obtain ⟨halast, hwlast⟩ := haw_all (m - 1) (by omega) (by omega)
    have hslast := c.hstep ⟨m - 1, by omega⟩
    have hnxt_last : nextIdx c.hm ⟨m - 1, by omega⟩ = ⟨0, c.hm⟩ := by
      ext; simp [nextIdx, show m - 1 + 1 = m by omega]
    rw [hnxt_last, halast, pow_one, hwlast, Nat.sub_self, mul_zero, zero_add, pow_one] at hslast
    have hlhs : (3 ^ (m - 1 - 1) * 2 * q + 1) * 3 - 1 = 2 * (3 ^ (m - 1) * q + 1) := by
      have hp3 : 3 ^ (m - 1) = 3 ^ (m - 1 - 1) * 3 := by
        conv_lhs => rw [show m - 1 = (m - 1 - 1) + 1 by omega]
        rw [pow_succ]
      rw [hp3, add_mul, one_mul, Nat.add_sub_assoc (by decide : 1 ≤ 3)]; ring
    rw [← hlhs]; exact hslast
  -- Exact sum formulas `∑ c.a = a₀ + (m - 1)` and `∑ c.d = dlast + (m - 1)`:
  have hsum_a : ∑ i : Fin m, c.a i = a₀ + (m - 1) := by
    rw [← Finset.add_sum_erase Finset.univ c.a (Finset.mem_univ ⟨0, c.hm⟩)]
    have h1 : ∑ i ∈ Finset.univ.erase (⟨0, c.hm⟩ : Fin m), c.a i =
        ∑ _i ∈ Finset.univ.erase (⟨0, c.hm⟩ : Fin m), (1 : ℕ) := by
      apply Finset.sum_congr rfl; intro i hi
      have hne : i ≠ ⟨0, c.hm⟩ := (Finset.mem_erase.mp hi).1
      have hpos : 1 ≤ i.1 := by
        by_contra h0; exact hne (Fin.ext (by show i.1 = 0; omega))
      exact (haw_all i.1 hpos i.2).1
    rw [h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one]
  have hsum_d : ∑ i : Fin m, c.d i = dlast + (m - 1) := by
    rw [← Finset.add_sum_erase Finset.univ c.d (Finset.mem_univ ⟨m - 1, by omega⟩)]
    have h1 : ∑ i ∈ Finset.univ.erase (⟨m - 1, by omega⟩ : Fin m), c.d i =
        ∑ _i ∈ Finset.univ.erase (⟨m - 1, by omega⟩ : Fin m), (1 : ℕ) := by
      apply Finset.sum_congr rfl; intro i hi
      have hne : i ≠ ⟨m - 1, by omega⟩ := (Finset.mem_erase.mp hi).1
      have hlt : i.1 < m - 1 := by
        have := i.2
        by_contra hge; exact hne (Fin.ext (by show i.1 = m - 1; omega))
      exact hd_all i.1 hlt
    rw [h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one]
  have h3lt : 3 ^ (a₀ + m - 1) < 2 ^ (a₀ + dlast + 2 * m - 2) := by
    have h := cascadeMCircuitPos_three_pow_lt_two_pow c
    rw [hsum_a, hsum_d] at h
    have he1 : a₀ + (m - 1) = a₀ + m - 1 := by omega
    have he2 : a₀ + m - 1 + (dlast + (m - 1)) = a₀ + dlast + 2 * m - 2 := by omega
    rwa [he1, he2] at h
  -- Master equation via ONE `linear_combination` eliminating `q` from `hdiv` and `hfinal`!
  have hmaster : w₀ * (2 ^ (a₀ + dlast + 2 * m - 2) - 3 ^ (a₀ + m - 1)) =
      2 ^ (dlast + 2 * m - 2) + 2 ^ (2 * m - 1) - 3 ^ m := by
    have hle1 : 1 ≤ w₀ * 2 ^ a₀ :=
      Nat.mul_pos (by have := c.hw_odd ⟨0, c.hm⟩; omega) (Nat.one_le_pow _ _ (by decide))
    have hleD : 3 ^ (a₀ + m - 1) ≤ 2 ^ (a₀ + dlast + 2 * m - 2) := le_of_lt h3lt
    have hleM : 3 ^ m ≤ 2 ^ (dlast + 2 * m - 2) + 2 ^ (2 * m - 1) := by
      have h3le4 : 3 ^ m ≤ 4 ^ m := Nat.pow_le_pow_left (by decide) m
      have h4eq : 4 ^ m = 2 ^ (2 * m - 1) + 2 ^ (2 * m - 1) := by
        calc 4 ^ m = (2 ^ 2) ^ m := by norm_num
          _ = 2 ^ (2 * m) := by rw [← pow_mul]
          _ = 2 ^ (2 * m - 1 + 1) := by congr 1; omega
          _ = 2 ^ (2 * m - 1) * 2 := by rw [pow_succ]
          _ = 2 ^ (2 * m - 1) + 2 ^ (2 * m - 1) := by ring
      have hdge : 2 ^ (2 * m - 1) ≤ 2 ^ (dlast + 2 * m - 2) :=
        Nat.pow_le_pow_right (by decide) (by have := c.hd_pos ⟨m - 1, by omega⟩; omega)
      omega
    zify [hle1, hleD, hleM] at hdiv hfinal ⊢
    have hp1 : (3 : ℤ) ^ (a₀ + m - 1) = (3 : ℤ) ^ (m - 1) * (3 : ℤ) ^ a₀ := by
      rw [← pow_add]; congr 1; omega
    have hp2 : (3 : ℤ) ^ m = (3 : ℤ) ^ (m - 1) * 3 := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega]
      rw [pow_succ]
    have hp3 : (2 : ℤ) ^ (2 * m - 1) = 2 * (2 : ℤ) ^ (2 * m - 2) := by
      conv_lhs => rw [show 2 * m - 1 = (2 * m - 2) + 1 by omega]
      rw [pow_succ']
    have hp4 : (2 : ℤ) ^ (dlast + 2 * m - 2) = (2 : ℤ) ^ (2 * m - 2) * (2 : ℤ) ^ dlast := by
      rw [← pow_add]; congr 1; omega
    have hp5 : (2 : ℤ) ^ (a₀ + dlast + 2 * m - 2) = (2 : ℤ) ^ (2 * m - 2) * (2 : ℤ) ^ dlast * (2 : ℤ) ^ a₀ := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [hp3] at hdiv
    rw [hp1, hp2, hp3, hp4, hp5]
    linear_combination -(3 : ℤ) ^ (m - 1) * hdiv - (2 : ℤ) ^ (2 * m - 2) * hfinal
  exact ⟨hd_all, haw_all, hfinal, h3lt, hmaster⟩

/-- **THEOREM 2 (ALL-`m` MERSENNE-START CASCADE EXPONENTIAL GAP & TRIVIALIZATION)**:
For **EVERY `m ≥ 2`** and **EVERY general `m`-circuit `c : CascadeMCircuitPos m`** with
`c.w 0 = 1` (`x_0 = 2^{a_0} - 1`) and `(3 ^ c.a 0) % 2 ^ (2 * m - 1) = 3`:
**EITHER** `c = {1}` (`∀ i : Fin m, c.a i = 1 ∧ c.d i = 1 ∧ c.w i = 1`),
**OR** ALL THREE exponential lower bounds hold simultaneously:
1. `2 ^ (2 * m - 3) + 1 ≤ c.a 0`;
2. `2 ≤ c.d ⟨m - 1, _⟩`;
3. `2 ^ (2 * m - 1) + 7 < 7 * c.d ⟨m - 1, _⟩ + 3 * m`! -/
theorem all_m_circuit_cascade_mersenne_exponential_gap_and_trivialization {m : ℕ} (hm2 : 2 ≤ m)
    (c : CascadeMCircuitPos m) (hw0 : c.w ⟨0, c.hm⟩ = 1)
    (hcoll : (3 ^ c.a ⟨0, c.hm⟩) % 2 ^ (2 * m - 1) = 3) :
    (∀ i : Fin m, c.a i = 1 ∧ c.d i = 1 ∧ c.w i = 1) ∨
    (2 ^ (2 * m - 3) + 1 ≤ c.a ⟨0, c.hm⟩ ∧
     2 ≤ c.d ⟨m - 1, by omega⟩ ∧
     2 ^ (2 * m - 1) + 7 < 7 * c.d ⟨m - 1, by omega⟩ + 3 * m) := by
  have hcoll' : (c.w ⟨0, c.hm⟩ * 3 ^ c.a ⟨0, c.hm⟩) % 2 ^ (2 * m - 1) = 3 := by
    rw [hw0, one_mul]; exact hcoll
  obtain ⟨hd_all, haw_all, hfinal, h3lt, hmaster⟩ :=
    all_m_circuit_cascade_collapse_engine hm2 c hcoll'
  set a₀ := c.a ⟨0, c.hm⟩
  set dlast := c.d ⟨m - 1, by omega⟩
  set q := (c.w ⟨0, c.hm⟩ * 3 ^ a₀) / 2 ^ (2 * m - 1)
  have ha0_pos : 1 ≤ a₀ := c.ha_pos ⟨0, c.hm⟩
  by_cases ha0_1 : a₀ = 1
  · left
    have hq0 : q = 0 := by
      have hdiv : 1 * 3 ^ 1 = 2 ^ (2 * m - 1) * q + 3 := by
        have hdm := Nat.div_add_mod (c.w ⟨0, c.hm⟩ * 3 ^ a₀) (2 ^ (2 * m - 1))
        change 2 ^ (2 * m - 1) * q + (c.w ⟨0, c.hm⟩ * 3 ^ a₀) % 2 ^ (2 * m - 1) = c.w ⟨0, c.hm⟩ * 3 ^ a₀ at hdm
        rw [hcoll', hw0, ha0_1] at hdm; exact hdm.symm
      have h8 : 8 ≤ 2 ^ (2 * m - 1) := by
        calc 8 = 2 ^ 3 := by decide
          _ ≤ 2 ^ (2 * m - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      nlinarith
    have hdlast_1 : dlast = 1 := by
      rw [hq0, mul_zero, zero_add, hw0, ha0_1] at hfinal
      have h1 : 2 ^ 1 * 1 = 2 ^ dlast * 1 := by simpa using hfinal
      exact (two_pow_mul_odd_eq_w5 (by decide) (by decide) h1).1.symm
    intro i
    by_cases hi0 : i.1 = 0
    · have hi_eq : i = ⟨0, c.hm⟩ := Fin.ext hi0
      rw [hi_eq]; exact ⟨ha0_1, hd_all 0 (by omega), hw0⟩
    · obtain ⟨hai, hwi⟩ := haw_all i.1 (by omega) i.2
      rw [hq0, mul_zero, zero_add] at hwi
      have hdi : c.d i = 1 := by
        by_cases hilast : i.1 = m - 1
        · exact (Fin.ext hilast : i = ⟨m - 1, by omega⟩) ▸ hdlast_1
        · exact hd_all i.1 (by omega)
      exact ⟨hai, hdi, hwi⟩
  · right
    have ha0_ge2 : 2 ≤ a₀ := by omega
    -- `2^(2m - 1) ∣ 3^a₀ - 3 = 3 * (3^(a₀ - 1) - 1)` ⇒ `2^(2m - 1) ∣ 3^(a₀ - 1) - 1` ⇒ LTE `2^(2m - 3) ∣ (a₀ - 1)`!
    have h2dvd_sub : 2 ^ (2 * m - 1) ∣ 3 ^ (a₀ - 1) - 1 := by
      have h3ge3 : 3 ≤ 3 ^ a₀ := by
        calc 3 = 3 ^ 1 := by decide
          _ ≤ 3 ^ a₀ := Nat.pow_le_pow_right (by decide) ha0_pos
      have hsub_dvd : 2 ^ (2 * m - 1) ∣ 3 ^ a₀ - 3 := by
        have hdm := Nat.div_add_mod (3 ^ a₀) (2 ^ (2 * m - 1))
        rw [hcoll] at hdm
        exact ⟨3 ^ a₀ / 2 ^ (2 * m - 1), by omega⟩
      have hfac : 3 ^ a₀ - 3 = 3 * (3 ^ (a₀ - 1) - 1) := by
        have hpow : 3 ^ a₀ = 3 * 3 ^ (a₀ - 1) := by
          conv_lhs => rw [show a₀ = (a₀ - 1) + 1 by omega]
          rw [pow_succ']
        rw [hpow, Nat.mul_sub_left_distrib, mul_one]
      rw [hfac] at hsub_dvd
      have hcop : Nat.Coprime (2 ^ (2 * m - 1)) 3 := (by decide : Nat.Coprime 2 3).pow_left _
      exact hcop.dvd_of_dvd_mul_left hsub_dvd
    have hlte : 2 ^ (2 * m - 3) ≤ a₀ - 1 := by
      have hord := two_pow_dvd_three_pow_sub_one_ord_w5 (by omega) h2dvd_sub
      rw [show 2 * m - 1 - 2 = 2 * m - 3 by omega] at hord
      exact Nat.le_of_dvd (by omega) hord
    have ha0_exp : 2 ^ (2 * m - 3) + 1 ≤ a₀ := by omega
    -- `4 * ∑ a_i < 7 * ∑ d_i` with `∑ a_i = a₀ + m - 1`, `∑ d_i = dlast + m - 1`:
    have hsum_a : ∑ i : Fin m, c.a i = a₀ + (m - 1) := by
      rw [← Finset.add_sum_erase Finset.univ c.a (Finset.mem_univ ⟨0, c.hm⟩)]
      have h1 : ∑ i ∈ Finset.univ.erase (⟨0, c.hm⟩ : Fin m), c.a i =
          ∑ _i ∈ Finset.univ.erase (⟨0, c.hm⟩ : Fin m), (1 : ℕ) := by
        apply Finset.sum_congr rfl; intro i hi
        have hne : i ≠ ⟨0, c.hm⟩ := (Finset.mem_erase.mp hi).1
        exact (haw_all i.1 (by by_contra h0; exact hne (Fin.ext (by show i.1 = 0; omega))) i.2).1
      rw [h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, mul_one]
    have hsum_d : ∑ i : Fin m, c.d i = dlast + (m - 1) := by
      rw [← Finset.add_sum_erase Finset.univ c.d (Finset.mem_univ ⟨m - 1, by omega⟩)]
      have h1 : ∑ i ∈ Finset.univ.erase (⟨m - 1, by omega⟩ : Fin m), c.d i =
          ∑ _i ∈ Finset.univ.erase (⟨m - 1, by omega⟩ : Fin m), (1 : ℕ) := by
        apply Finset.sum_congr rfl; intro i hi
        have hne : i ≠ ⟨m - 1, by omega⟩ := (Finset.mem_erase.mp hi).1
        exact hd_all i.1 (by have := i.2; by_contra hge; exact hne (Fin.ext (by show i.1 = m - 1; omega)))
      rw [h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, mul_one]
    have h47 := cascadeMCircuitPos_four_sum_a_lt_seven_sum_d c
    rw [hsum_a, hsum_d] at h47
    have h2pow_eq : 4 * 2 ^ (2 * m - 3) = 2 ^ (2 * m - 1) := by
      calc 4 * 2 ^ (2 * m - 3) = 2 ^ 2 * 2 ^ (2 * m - 3) := by norm_num
        _ = 2 ^ (2 + (2 * m - 3)) := (pow_add 2 2 _).symm
        _ = 2 ^ (2 * m - 1) := by congr 1; omega
    have hdlast_exp : 2 ^ (2 * m - 1) + 7 < 7 * dlast + 3 * m := by omega
    have hdlast_ge2 : 2 ≤ dlast := by
      by_contra hlt2
      have hd1 : dlast = 1 := by have := c.hd_pos ⟨m - 1, by omega⟩; omega
      rw [hd1] at hdlast_exp
      -- Need `2^(2m - 1) ≥ 3*m` for `m ≥ 2` (checked: `m = 2: 8 ≥ 6`, `m = 3: 32 ≥ 9`, induction!):
      have hge3m : ∀ k : ℕ, 2 ≤ k → 3 * k ≤ 2 ^ (2 * k - 1) := by
        intro k hk
        induction k with
        | zero => omega
        | succ k ih =>
          by_cases hk2 : k < 2
          · have hk1 : k = 1 := by omega
            subst hk1; decide
          · have h1 := ih (by omega)
            have hexp : 2 ^ (2 * (k + 1) - 1) = 4 * 2 ^ (2 * k - 1) := by
              rw [show 2 * (k + 1) - 1 = (2 * k - 1) + 2 by omega, pow_add]; ring
            rw [hexp]; omega
      have := hge3m m hm2; omega
    exact ⟨ha0_exp, hdlast_ge2, hdlast_exp⟩

/-- **COROLLARY 2B (ALL-`m` `mod 2^(2m)` MERSENNE-START CASCADE TRIVIALIZATION)**:
For **EVERY `m ≥ 2`**, if `c.w 0 = 1` AND `(3 ^ c.a 0) % 2 ^ (2 * m) = 3`, then `c = {1}` ONLY! -/
theorem all_m_circuit_cascade_mod_two_pow_2m_mersenne_trivial {m : ℕ} (hm2 : 2 ≤ m)
    (c : CascadeMCircuitPos m) (hw0 : c.w ⟨0, c.hm⟩ = 1)
    (hcoll2m : (3 ^ c.a ⟨0, c.hm⟩) % 2 ^ (2 * m) = 3) :
    ∀ i : Fin m, c.a i = 1 ∧ c.d i = 1 ∧ c.w i = 1 := by
  have hcoll : (3 ^ c.a ⟨0, c.hm⟩) % 2 ^ (2 * m - 1) = 3 := by
    have hdvd : 2 ^ (2 * m - 1) ∣ 2 ^ (2 * m) := Nat.pow_dvd_pow 2 (by omega)
    have hlt : 3 < 2 ^ (2 * m - 1) := by
      calc 3 < 2 ^ 3 := by decide
        _ ≤ 2 ^ (2 * m - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [← Nat.mod_mod_of_dvd _ hdvd, hcoll2m, Nat.mod_eq_of_lt hlt]
  have hcoll' : (c.w ⟨0, c.hm⟩ * 3 ^ c.a ⟨0, c.hm⟩) % 2 ^ (2 * m - 1) = 3 := by
    rw [hw0, one_mul]; exact hcoll
  obtain ⟨_, _, hfinal, _, _⟩ := all_m_circuit_cascade_collapse_engine hm2 c hcoll'
  -- Since `3^a₀ % 2^(2m) = 3`, `q = (3^a₀) / 2^(2m - 1)` is EVEN ⇒ `3^(m-1)*q + 1` is ODD ⇒ `dlast = 1`!
  set q := (c.w ⟨0, c.hm⟩ * 3 ^ c.a ⟨0, c.hm⟩) / 2 ^ (2 * m - 1)
  have hq_even : q % 2 = 0 := by
    have hdiv1 : 3 ^ c.a ⟨0, c.hm⟩ = 2 ^ (2 * m - 1) * q + 3 := by
      have hdm := Nat.div_add_mod (c.w ⟨0, c.hm⟩ * 3 ^ c.a ⟨0, c.hm⟩) (2 ^ (2 * m - 1))
      change 2 ^ (2 * m - 1) * q + (c.w ⟨0, c.hm⟩ * 3 ^ c.a ⟨0, c.hm⟩) % 2 ^ (2 * m - 1) =
        c.w ⟨0, c.hm⟩ * 3 ^ c.a ⟨0, c.hm⟩ at hdm
      rw [hcoll', hw0, one_mul] at hdm; exact hdm.symm
    set Q := 3 ^ c.a ⟨0, c.hm⟩ / 2 ^ (2 * m)
    have hdiv2 : 3 ^ c.a ⟨0, c.hm⟩ = 2 ^ (2 * m) * Q + 3 := by
      have hdm := Nat.div_add_mod (3 ^ c.a ⟨0, c.hm⟩) (2 ^ (2 * m))
      rw [hcoll2m] at hdm; exact hdm.symm
    have hexp : 2 ^ (2 * m) = 2 ^ (2 * m - 1) * 2 := by
      conv_lhs => rw [show 2 * m = (2 * m - 1) + 1 by omega]
      rw [pow_succ]
    rw [hexp, mul_assoc] at hdiv2
    have hpos : 0 < 2 ^ (2 * m - 1) := Nat.one_le_pow _ _ (by decide)
    have hq_eq : q = 2 * Q := by
      have : 2 ^ (2 * m - 1) * q = 2 ^ (2 * m - 1) * (2 * Q) := by linarith
      exact Nat.eq_of_mul_eq_mul_left hpos this
    omega
  have hodd_lhs : (3 ^ (m - 1) * q + 1) % 2 = 1 := by
    have : (3 ^ (m - 1) * q) % 2 = 0 := by rw [Nat.mul_mod, hq_even]; norm_num
    omega
  have hodd_rhs : (c.w ⟨0, c.hm⟩ * 2 ^ c.a ⟨0, c.hm⟩ - 1) % 2 = 1 := by
    have h2d : 2 ∣ 2 ^ c.a ⟨0, c.hm⟩ := by
      calc 2 = 2 ^ 1 := by decide
        _ ∣ 2 ^ c.a ⟨0, c.hm⟩ := Nat.pow_dvd_pow 2 (c.ha_pos _)
    have h0 := Nat.mod_eq_zero_of_dvd h2d
    have hge2 : 2 ≤ 2 ^ c.a ⟨0, c.hm⟩ := Nat.le_of_dvd (Nat.one_le_pow _ _ (by decide)) h2d
    rw [hw0, one_mul]; omega
  have hdlast_1 : c.d ⟨m - 1, by omega⟩ = 1 :=
    (two_pow_mul_odd_eq_w5 hodd_lhs hodd_rhs (by simpa [pow_one] using hfinal)).1.symm
  rcases all_m_circuit_cascade_mersenne_exponential_gap_and_trivialization hm2 c hw0 hcoll with htriv | hgap
  · exact htriv
  · omega

/-- **COROLLARY 2C (ALL-`m` PRIME-`(4^m - 3^m)` GENERAL `m`-CIRCUIT CLASSIFICATION!)**:
For **EVERY `m ≥ 2`** such that **`Nat.Prime (4 ^ m - 3 ^ m)`** (e.g., `m = 2 (7), 3 (37), 7 (14197), 17, ...`)
and **EVERY general `m`-circuit `c : CascadeMCircuitPos m`** (ZERO restriction on `w_0`!) with
`(c.w 0 * 3 ^ c.a 0) % 2 ^ (2 * m) = 3`:
**`∀ i : Fin m, c.a i = 1 ∧ c.d i = 1 ∧ c.w i = 1`** (`{1}` ONLY)!
Falsified over `ℤ_{(2)}` at `m = 3` (`4^3 - 3^3 = 37` prime!) by `{101/47, 143/47, 119/47}`! -/
theorem all_m_circuit_cascade_prime_four_pow_sub_three_pow_classification {m : ℕ} (hm2 : 2 ≤ m)
    (hprime : Nat.Prime (4 ^ m - 3 ^ m)) (c : CascadeMCircuitPos m)
    (hcoll2m : (c.w ⟨0, c.hm⟩ * 3 ^ c.a ⟨0, c.hm⟩) % 2 ^ (2 * m) = 3) :
    ∀ i : Fin m, c.a i = 1 ∧ c.d i = 1 ∧ c.w i = 1 := by
  have hcoll : (c.w ⟨0, c.hm⟩ * 3 ^ c.a ⟨0, c.hm⟩) % 2 ^ (2 * m - 1) = 3 := by
    have hdvd : 2 ^ (2 * m - 1) ∣ 2 ^ (2 * m) := Nat.pow_dvd_pow 2 (by omega)
    have hlt : 3 < 2 ^ (2 * m - 1) := by
      calc 3 < 2 ^ 3 := by decide
        _ ≤ 2 ^ (2 * m - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [← Nat.mod_mod_of_dvd _ hdvd, hcoll2m, Nat.mod_eq_of_lt hlt]
  obtain ⟨_, _, hfinal, h3lt, hmaster⟩ := all_m_circuit_cascade_collapse_engine hm2 c hcoll
  set q := (c.w ⟨0, c.hm⟩ * 3 ^ c.a ⟨0, c.hm⟩) / 2 ^ (2 * m - 1)
  have hq_even : q % 2 = 0 := by
    have hdiv1 : c.w ⟨0, c.hm⟩ * 3 ^ c.a ⟨0, c.hm⟩ = 2 ^ (2 * m - 1) * q + 3 := by
      have hdm := Nat.div_add_mod (c.w ⟨0, c.hm⟩ * 3 ^ c.a ⟨0, c.hm⟩) (2 ^ (2 * m - 1))
      rw [hcoll] at hdm; exact hdm.symm
    set Q := (c.w ⟨0, c.hm⟩ * 3 ^ c.a ⟨0, c.hm⟩) / 2 ^ (2 * m)
    have hdiv2 : c.w ⟨0, c.hm⟩ * 3 ^ c.a ⟨0, c.hm⟩ = 2 ^ (2 * m) * Q + 3 := by
      have hdm := Nat.div_add_mod (c.w ⟨0, c.hm⟩ * 3 ^ c.a ⟨0, c.hm⟩) (2 ^ (2 * m))
      rw [hcoll2m] at hdm; exact hdm.symm
    have hexp : 2 ^ (2 * m) = 2 ^ (2 * m - 1) * 2 := by
      conv_lhs => rw [show 2 * m = (2 * m - 1) + 1 by omega]
      rw [pow_succ]
    rw [hexp, mul_assoc] at hdiv2
    have hq_eq : q = 2 * Q := by
      have : 2 ^ (2 * m - 1) * q = 2 ^ (2 * m - 1) * (2 * Q) := by linarith
      exact Nat.eq_of_mul_eq_mul_left (Nat.one_le_pow _ _ (by decide)) this
    omega
  have hodd_lhs : (3 ^ (m - 1) * q + 1) % 2 = 1 := by
    have : (3 ^ (m - 1) * q) % 2 = 0 := by rw [Nat.mul_mod, hq_even]; norm_num
    omega
  have hodd_rhs : (c.w ⟨0, c.hm⟩ * 2 ^ c.a ⟨0, c.hm⟩ - 1) % 2 = 1 := by
    have h2d : 2 ∣ 2 ^ c.a ⟨0, c.hm⟩ := by
      calc 2 = 2 ^ 1 := by decide
        _ ∣ 2 ^ c.a ⟨0, c.hm⟩ := Nat.pow_dvd_pow 2 (c.ha_pos _)
    have h0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h2d (c.w ⟨0, c.hm⟩))
    have hw1 : 1 ≤ c.w ⟨0, c.hm⟩ := by have := c.hw_odd ⟨0, c.hm⟩; omega
    have hge2 : 2 ≤ c.w ⟨0, c.hm⟩ * 2 ^ c.a ⟨0, c.hm⟩ := by
      have := Nat.le_of_dvd (Nat.one_le_pow _ _ (by decide)) h2d; nlinarith
    omega
  have hdlast_1 : c.d ⟨m - 1, by omega⟩ = 1 :=
    (two_pow_mul_odd_eq_w5 hodd_lhs hodd_rhs (by simpa [pow_one] using hfinal)).1.symm
  rw [hdlast_1] at hmaster h3lt
  set D := 2 ^ (c.a ⟨0, c.hm⟩ + 1 + 2 * m - 2) - 3 ^ (c.a ⟨0, c.hm⟩ + m - 1)
  have hM_eq : 2 ^ (1 + 2 * m - 2) + 2 ^ (2 * m - 1) - 3 ^ m = 4 ^ m - 3 ^ m := by
    have h4 : 2 ^ (1 + 2 * m - 2) + 2 ^ (2 * m - 1) = 4 ^ m := by
      have he : 1 + 2 * m - 2 = 2 * m - 1 := by omega
      rw [he]
      calc 2 ^ (2 * m - 1) + 2 ^ (2 * m - 1) = 2 ^ (2 * m - 1) * 2 := by ring
        _ = 2 ^ (2 * m - 1 + 1) := (pow_succ 2 _).symm
        _ = 2 ^ (2 * m) := by congr 1; omega
        _ = (2 ^ 2) ^ m := pow_mul 2 2 m
        _ = 4 ^ m := by norm_num
    rw [h4]
  rw [hM_eq] at hmaster
  have hD_ne1 : D ≠ 1 := by
    have h8d : 8 ∣ 2 ^ (c.a ⟨0, c.hm⟩ + 1 + 2 * m - 2) := by
      calc 8 = 2 ^ 3 := by decide
        _ ∣ 2 ^ (c.a ⟨0, c.hm⟩ + 1 + 2 * m - 2) := Nat.pow_dvd_pow 2 (by have := c.ha_pos ⟨0, c.hm⟩; omega)
    have h80 := Nat.mod_eq_zero_of_dvd h8d
    have hsub : D + 3 ^ (c.a ⟨0, c.hm⟩ + m - 1) = 2 ^ (c.a ⟨0, c.hm⟩ + 1 + 2 * m - 2) :=
      Nat.sub_add_cancel (le_of_lt h3lt)
    have hm8 := congrArg (· % 8) hsub
    rw [h80, Nat.add_mod, three_pow_mod_eight_w5] at hm8
    split_ifs at hm8 <;> omega
  have hDdvd : D ∣ 4 ^ m - 3 ^ m := ⟨c.w ⟨0, c.hm⟩, by rw [mul_comm, hmaster]⟩
  have hDM : D = 4 ^ m - 3 ^ m := (hprime.eq_one_or_self_of_dvd D hDdvd).resolve_left hD_ne1
  have hw0_1 : c.w ⟨0, c.hm⟩ = 1 := by
    rw [hDM] at hmaster
    exact Nat.eq_of_mul_eq_mul_right hprime.pos (by simpa using hmaster)
  rw [hw0_1, one_mul] at hcoll2m
  exact all_m_circuit_cascade_mod_two_pow_2m_mersenne_trivial hm2 c hw0_1 hcoll2m

/-- **COROLLARY 2D (ALL-`m` `mod 2^(2m + 1)` UNCONDITIONAL TRIVIALIZATION)**:
For **EVERY `m ≥ 2`** and **EVERY general `m`-circuit `c : CascadeMCircuitPos m`**,
`(c.w 0 * 3 ^ c.a 0) % 2 ^ (2 * m + 1) = 3` forces **`c = {1}`** (`∀ i, c.a i = 1 ∧ c.d i = 1 ∧ c.w i = 1`)! -/
theorem all_m_circuit_cascade_mod_two_pow_2m_plus_one_trivial {m : ℕ} (hm2 : 2 ≤ m)
    (c : CascadeMCircuitPos m)
    (hcoll2m1 : (c.w ⟨0, c.hm⟩ * 3 ^ c.a ⟨0, c.hm⟩) % 2 ^ (2 * m + 1) = 3) :
    ∀ i : Fin m, c.a i = 1 ∧ c.d i = 1 ∧ c.w i = 1 := by
  have hcoll : (c.w ⟨0, c.hm⟩ * 3 ^ c.a ⟨0, c.hm⟩) % 2 ^ (2 * m - 1) = 3 := by
    have hdvd : 2 ^ (2 * m - 1) ∣ 2 ^ (2 * m + 1) := Nat.pow_dvd_pow 2 (by omega)
    have hlt : 3 < 2 ^ (2 * m - 1) := by
      calc 3 < 2 ^ 3 := by decide
        _ ≤ 2 ^ (2 * m - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [← Nat.mod_mod_of_dvd _ hdvd, hcoll2m1, Nat.mod_eq_of_lt hlt]
  obtain ⟨_, _, hfinal, _, hmaster⟩ := all_m_circuit_cascade_collapse_engine hm2 c hcoll
  set q := (c.w ⟨0, c.hm⟩ * 3 ^ c.a ⟨0, c.hm⟩) / 2 ^ (2 * m - 1)
  have h4q : 4 ∣ q := by
    have hdiv1 : c.w ⟨0, c.hm⟩ * 3 ^ c.a ⟨0, c.hm⟩ = 2 ^ (2 * m - 1) * q + 3 := by
      have hdm := Nat.div_add_mod (c.w ⟨0, c.hm⟩ * 3 ^ c.a ⟨0, c.hm⟩) (2 ^ (2 * m - 1))
      rw [hcoll] at hdm; exact hdm.symm
    set Q := (c.w ⟨0, c.hm⟩ * 3 ^ c.a ⟨0, c.hm⟩) / 2 ^ (2 * m + 1)
    have hdiv2 : c.w ⟨0, c.hm⟩ * 3 ^ c.a ⟨0, c.hm⟩ = 2 ^ (2 * m + 1) * Q + 3 := by
      have hdm := Nat.div_add_mod (c.w ⟨0, c.hm⟩ * 3 ^ c.a ⟨0, c.hm⟩) (2 ^ (2 * m + 1))
      rw [hcoll2m1] at hdm; exact hdm.symm
    have hexp : 2 ^ (2 * m + 1) = 2 ^ (2 * m - 1) * 4 := by
      rw [show 2 * m + 1 = (2 * m - 1) + 2 by omega, pow_add]; norm_num
    rw [hexp, mul_assoc] at hdiv2
    refine ⟨Q, ?_⟩
    have : 2 ^ (2 * m - 1) * q = 2 ^ (2 * m - 1) * (4 * Q) := by linarith
    exact Nat.eq_of_mul_eq_mul_left (Nat.one_le_pow _ _ (by decide)) this
  rcases h4q with ⟨s, hs⟩
  have hodd_lhs : (3 ^ (m - 1) * q + 1) % 2 = 1 := by
    have : (3 ^ (m - 1) * q) % 2 = 0 := by
      rw [hs, show 3 ^ (m - 1) * (4 * s) = 2 * (3 ^ (m - 1) * (2 * s)) by ring, Nat.mul_mod_right]
    omega
  have hodd_rhs : (c.w ⟨0, c.hm⟩ * 2 ^ c.a ⟨0, c.hm⟩ - 1) % 2 = 1 := by
    have h2d : 2 ∣ 2 ^ c.a ⟨0, c.hm⟩ := by
      calc 2 = 2 ^ 1 := by decide
        _ ∣ 2 ^ c.a ⟨0, c.hm⟩ := Nat.pow_dvd_pow 2 (c.ha_pos _)
    have h0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h2d (c.w ⟨0, c.hm⟩))
    have hw1 : 1 ≤ c.w ⟨0, c.hm⟩ := by have := c.hw_odd ⟨0, c.hm⟩; omega
    have hge2 : 2 ≤ c.w ⟨0, c.hm⟩ * 2 ^ c.a ⟨0, c.hm⟩ := by
      have := Nat.le_of_dvd (Nat.one_le_pow _ _ (by decide)) h2d; nlinarith
    omega
  obtain ⟨hdlast_1, hq_eq⟩ := two_pow_mul_odd_eq_w5 (e1 := 1) (e2 := c.d ⟨m - 1, by omega⟩)
    hodd_lhs hodd_rhs (by rw [pow_one]; exact hfinal)
  have hdlast_eq : c.d ⟨m - 1, by omega⟩ = 1 := hdlast_1.symm
  -- From `w₀ * 2^a₀ = 2 * (2 * 3^(m - 1) * s + 1)`, `2 * 3^(m - 1) * s + 1` is ODD ⇒ `a₀ = 1`!
  have hw0_2a : 2 ^ 1 * (2 * 3 ^ (m - 1) * s + 1) = 2 ^ c.a ⟨0, c.hm⟩ * c.w ⟨0, c.hm⟩ := by
    have hge1 : 1 ≤ c.w ⟨0, c.hm⟩ * 2 ^ c.a ⟨0, c.hm⟩ :=
      Nat.mul_pos (by have := c.hw_odd ⟨0, c.hm⟩; omega) (Nat.one_le_pow _ _ (by decide))
    rw [hs] at hq_eq
    have : c.w ⟨0, c.hm⟩ * 2 ^ c.a ⟨0, c.hm⟩ = 3 ^ (m - 1) * (4 * s) + 2 := by omega
    rw [mul_comm (2 ^ c.a ⟨0, c.hm⟩), this, pow_one]; ring
  have hodd_s : (2 * 3 ^ (m - 1) * s + 1) % 2 = 1 := by
    rw [show 2 * 3 ^ (m - 1) * s = 2 * (3 ^ (m - 1) * s) by ring]; omega
  have ha0_1 : c.a ⟨0, c.hm⟩ = 1 :=
    (two_pow_mul_odd_eq_w5 hodd_s (c.hw_odd ⟨0, c.hm⟩) hw0_2a).1.symm
  -- Plug `a₀ = 1` and `dlast = 1` into `hmaster`: `w₀ * (4^m - 3^m) = 4^m - 3^m ⇒ w₀ = 1`!
  rw [ha0_1, hdlast_eq] at hmaster
  have hD_eq : 2 ^ (1 + 1 + 2 * m - 2) - 3 ^ (1 + m - 1) = 4 ^ m - 3 ^ m := by
    have h1 : 1 + 1 + 2 * m - 2 = 2 * m := by omega
    have h2 : 1 + m - 1 = m := by omega
    rw [h1, h2, pow_mul]; norm_num
  have hM_eq : 2 ^ (1 + 2 * m - 2) + 2 ^ (2 * m - 1) - 3 ^ m = 4 ^ m - 3 ^ m := by
    have h4 : 2 ^ (1 + 2 * m - 2) + 2 ^ (2 * m - 1) = 4 ^ m := by
      have he : 1 + 2 * m - 2 = 2 * m - 1 := by omega
      rw [he]
      calc 2 ^ (2 * m - 1) + 2 ^ (2 * m - 1) = 2 ^ (2 * m - 1) * 2 := by ring
        _ = 2 ^ (2 * m - 1 + 1) := (pow_succ 2 _).symm
        _ = 2 ^ (2 * m) := by congr 1; omega
        _ = (2 ^ 2) ^ m := pow_mul 2 2 m
        _ = 4 ^ m := by norm_num
    rw [h4]
  rw [hD_eq, hM_eq] at hmaster
  have hpos : 0 < 4 ^ m - 3 ^ m := by
    have : 3 ^ m < 4 ^ m := Nat.pow_lt_pow_left (by decide) (by omega)
    omega
  have hw0_1 : c.w ⟨0, c.hm⟩ = 1 :=
    Nat.eq_of_mul_eq_mul_right hpos (by simpa using hmaster)
  have hcoll2m : (3 ^ c.a ⟨0, c.hm⟩) % 2 ^ (2 * m) = 3 := by
    have hdvd : 2 ^ (2 * m) ∣ 2 ^ (2 * m + 1) := Nat.pow_dvd_pow 2 (by omega)
    have hlt : 3 < 2 ^ (2 * m) := by
      calc 3 < 2 ^ 4 := by decide
        _ ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [hw0_1, one_mul] at hcoll2m1
    rw [← Nat.mod_mod_of_dvd _ hdvd, hcoll2m1, Nat.mod_eq_of_lt hlt]
  exact all_m_circuit_cascade_mod_two_pow_2m_mersenne_trivial hm2 c hw0_1 hcoll2m

end AllMCircuitCascadeEngine

/-! ## §2. General `2`-Circuit `k`-Collapse `2`-Adic Tower (`d_1 = 1, 2, 3`), Thabit Primes `3 * 2^k - 1`, & `w_0 = 3^c` `71.875%` Kill -/

section TwoCircuitTwoAdicTowerAndThabit

/-- **THEOREM 3 (GENERAL `2`-CIRCUIT `k`-COLLAPSE `2`-ADIC TOWER — `d_1 = 1, 2, 3` EXACT STRUCTURE)**:
For **EVERY `k ≥ 1`** and **EVERY general `2`-circuit `c : CascadeMCircuitPos 2`** satisfying
`(c.w 0 * 3 ^ c.a 0) % 2 ^ (k + 2) = 2 ^ k + 1` (let `q := (w_0 * 3^{a_0}) / 2^{k+2}`):
1. Exact `c.d 0 = k`, `c.a 1 = 1`, `c.w 1 = 2 * q + 1`, and `2 * (3 * q + 1) = 2 ^ d_1 * (w_0 * 2^{a_0} - 1)`;
2. **`q % 2 = 0` (`25%` of ALL `2`-circuits)**: forces `d_1 = 1`, `¬(3 ∣ w_0)`,
   `w_0 * (2^{a_0 + k + 2} - 3^{a_0 + 1}) = 5 * 2^k - 3`, and pinching `(2^{a_0 + 2} - 5) * 2^k ≤ 3^{a_0 + 1} - 3`;
3. **`q % 4 = 3` (`12.5%` of ALL `2`-circuits)**: forces `d_1 = 2`, `3 ∣ w_0 ∧ ¬(9 ∣ w_0)`, and
   `w_0 * (2^{a_0 + k + 3} - 3^{a_0 + 1}) = 3 * (3 * 2^k - 1)`;
4. **`q % 8 = 1` (`6.25%` of ALL `2`-circuits)**: forces `d_1 = 3`, `¬(3 ∣ w_0)`, and
   `w_0 * (2^{a_0 + k + 4} - 3^{a_0 + 1}) = 17 * 2^k - 3`! -/
theorem two_circuit_k_collapse_two_adic_tower (c : CascadeMCircuitPos 2) {k : ℕ} (hk : 1 ≤ k)
    (hcoll : (c.w ⟨0, by decide⟩ * 3 ^ c.a ⟨0, by decide⟩) % 2 ^ (k + 2) = 2 ^ k + 1) :
    let q := (c.w ⟨0, by decide⟩ * 3 ^ c.a ⟨0, by decide⟩) / 2 ^ (k + 2)
    let a₀ := c.a ⟨0, by decide⟩
    let d₁ := c.d ⟨1, by decide⟩
    let w₀ := c.w ⟨0, by decide⟩
    (c.d ⟨0, by decide⟩ = k ∧ c.a ⟨1, by decide⟩ = 1 ∧ c.w ⟨1, by decide⟩ = 2 * q + 1 ∧
      2 * (3 * q + 1) = 2 ^ d₁ * (w₀ * 2 ^ a₀ - 1)) ∧
    (q % 2 = 0 →
      d₁ = 1 ∧ ¬(3 ∣ w₀) ∧
      3 ^ (a₀ + 1) < 2 ^ (a₀ + k + 2) ∧
      w₀ * (2 ^ (a₀ + k + 2) - 3 ^ (a₀ + 1)) = 5 * 2 ^ k - 3 ∧
      (2 ^ (a₀ + 2) - 5) * 2 ^ k ≤ 3 ^ (a₀ + 1) - 3) ∧
    (q % 4 = 3 →
      d₁ = 2 ∧ 3 ∣ w₀ ∧ ¬(9 ∣ w₀) ∧
      3 ^ (a₀ + 1) < 2 ^ (a₀ + k + 3) ∧
      w₀ * (2 ^ (a₀ + k + 3) - 3 ^ (a₀ + 1)) = 3 * (3 * 2 ^ k - 1)) ∧
    (q % 8 = 1 →
      d₁ = 3 ∧ ¬(3 ∣ w₀) ∧
      3 ^ (a₀ + 1) < 2 ^ (a₀ + k + 4) ∧
      w₀ * (2 ^ (a₀ + k + 4) - 3 ^ (a₀ + 1)) = 17 * 2 ^ k - 3) := by
  intro q a₀ d₁ w₀
  set a₁ := c.a ⟨1, by decide⟩
  set d₀ := c.d ⟨0, by decide⟩
  set w₁ := c.w ⟨1, by decide⟩
  have ha0_pos : 1 ≤ a₀ := c.ha_pos ⟨0, by decide⟩
  have ha1_pos : 1 ≤ a₁ := c.ha_pos ⟨1, by decide⟩
  have hd1_pos : 1 ≤ d₁ := c.hd_pos ⟨1, by decide⟩
  have hw0_odd : w₀ % 2 = 1 := c.hw_odd ⟨0, by decide⟩
  have hw1_odd : w₁ % 2 = 1 := c.hw_odd ⟨1, by decide⟩
  have hstep0 : w₀ * 3 ^ a₀ - 1 = 2 ^ d₀ * (w₁ * 2 ^ a₁ - 1) := by
    have h := c.hstep ⟨0, by decide⟩
    have hnxt : nextIdx c.hm ⟨0, by decide⟩ = ⟨1, by decide⟩ := by ext; simp [nextIdx]
    rw [hnxt] at h; exact h
  have hstep1 : w₁ * 3 ^ a₁ - 1 = 2 ^ d₁ * (w₀ * 2 ^ a₀ - 1) := by
    have h := c.hstep ⟨1, by decide⟩
    have hnxt : nextIdx c.hm ⟨1, by decide⟩ = ⟨0, by decide⟩ := by ext; simp [nextIdx]
    rw [hnxt] at h; exact h
  have hdiv : w₀ * 3 ^ a₀ = 2 ^ (k + 2) * q + (2 ^ k + 1) := by
    have hdm := Nat.div_add_mod (w₀ * 3 ^ a₀) (2 ^ (k + 2))
    rw [hcoll] at hdm; exact hdm.symm
  have hfac_lhs : w₀ * 3 ^ a₀ - 1 = 2 ^ k * (4 * q + 1) := by
    have h4 : 2 ^ (k + 2) = 2 ^ k * 4 := by rw [pow_add]; norm_num
    rw [hdiv, h4, Nat.add_sub_assoc (by omega : 1 ≤ 2 ^ k + 1), Nat.add_sub_cancel]; ring
  have hodd_rhs0 : (w₁ * 2 ^ a₁ - 1) % 2 = 1 := by
    have h2d : 2 ∣ 2 ^ a₁ := by
      calc 2 = 2 ^ 1 := by decide
        _ ∣ 2 ^ a₁ := Nat.pow_dvd_pow 2 ha1_pos
    have h0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h2d w₁)
    have hw1_ge1 : 1 ≤ w₁ := by omega
    have hge2 : 2 ≤ w₁ * 2 ^ a₁ := by
      have := Nat.le_of_dvd (Nat.one_le_pow _ _ (by decide)) h2d; nlinarith
    omega
  obtain ⟨hd0_eq, hq0_eq⟩ := two_pow_mul_odd_eq_w5 (by omega : (4 * q + 1) % 2 = 1) hodd_rhs0
    (by rw [← hfac_lhs]; exact hstep0)
  have hd0_k : d₀ = k := hd0_eq.symm
  have hw1_mul : 2 ^ 1 * (2 * q + 1) = 2 ^ a₁ * w₁ := by
    have hge1 : 1 ≤ w₁ * 2 ^ a₁ := Nat.mul_pos (by omega) (Nat.one_le_pow _ _ (by decide))
    have : w₁ * 2 ^ a₁ = 4 * q + 2 := by omega
    rw [mul_comm (2 ^ a₁), this, pow_one]; ring
  obtain ⟨ha1_eq, hw1_eq⟩ := two_pow_mul_odd_eq_w5 (by omega : (2 * q + 1) % 2 = 1) hw1_odd hw1_mul
  have ha1_1 : a₁ = 1 := ha1_eq.symm
  have hw1_val : w₁ = 2 * q + 1 := hw1_eq.symm
  have hstep1_q : 2 * (3 * q + 1) = 2 ^ d₁ * (w₀ * 2 ^ a₀ - 1) := by
    rw [ha1_1, pow_one, hw1_val] at hstep1
    have : (2 * q + 1) * 3 - 1 = 2 * (3 * q + 1) := by omega
    rw [← this]; exact hstep1
  have hodd_x0 : (w₀ * 2 ^ a₀ - 1) % 2 = 1 := by
    have h2d : 2 ∣ 2 ^ a₀ := by
      calc 2 = 2 ^ 1 := by decide
        _ ∣ 2 ^ a₀ := Nat.pow_dvd_pow 2 ha0_pos
    have h0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h2d w₀)
    have hw0_ge1 : 1 ≤ w₀ := by omega
    have hge2 : 2 ≤ w₀ * 2 ^ a₀ := by
      have := Nat.le_of_dvd (Nat.one_le_pow _ _ (by decide)) h2d; nlinarith
    omega
  have h3lt_gen : 3 ^ (a₀ + 1) < 2 ^ (a₀ + d₁ + k + 1) := by
    have h := cascadeMCircuitPos_three_pow_lt_two_pow c
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at h
    change 3 ^ (a₀ + a₁) < 2 ^ (a₀ + a₁ + (d₀ + d₁)) at h
    rw [ha1_1, hd0_k] at h
    rwa [show a₀ + 1 + (k + d₁) = a₀ + d₁ + k + 1 by omega] at h
  have hmaster_gen : w₀ * (2 ^ (a₀ + d₁ + k + 1) - 3 ^ (a₀ + 1)) = 2 ^ (d₁ + k + 1) + 2 ^ k - 3 := by
    rw [hd0_k, ha1_1, pow_one] at hstep0
    rw [ha1_1, pow_one] at hstep1
    have hle1 : 1 ≤ w₀ * 3 ^ a₀ := Nat.mul_pos (by omega) (Nat.one_le_pow _ _ (by decide))
    have hle2 : 1 ≤ w₁ * 2 := by omega
    have hle3 : 1 ≤ w₁ * 3 := by omega
    have hle4 : 1 ≤ w₀ * 2 ^ a₀ := Nat.mul_pos (by omega) (Nat.one_le_pow _ _ (by decide))
    have hleD : 3 ^ (a₀ + 1) ≤ 2 ^ (a₀ + d₁ + k + 1) := le_of_lt h3lt_gen
    have hleM : 3 ≤ 2 ^ (d₁ + k + 1) + 2 ^ k := by
      have : 8 ≤ 2 ^ (d₁ + k + 1) := by
        calc 8 = 2 ^ 3 := by decide
          _ ≤ 2 ^ (d₁ + k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    zify [hle1, hle2, hle3, hle4, hleD, hleM] at hstep0 hstep1 ⊢
    have hp1 : (3 : ℤ) ^ (a₀ + 1) = (3 : ℤ) ^ a₀ * 3 := by rw [pow_succ]
    have hp2 : (2 : ℤ) ^ (a₀ + d₁ + k + 1) = (2 : ℤ) ^ k * 2 * (2 : ℤ) ^ d₁ * (2 : ℤ) ^ a₀ := by
      rw [show a₀ + d₁ + k + 1 = k + 1 + d₁ + a₀ by omega, pow_add, pow_add, pow_add, pow_one]
    have hp3 : (2 : ℤ) ^ (d₁ + k + 1) = (2 : ℤ) ^ k * 2 * (2 : ℤ) ^ d₁ := by
      rw [show d₁ + k + 1 = k + 1 + d₁ by omega, pow_add, pow_add, pow_one]
    rw [hp1, hp2, hp3]
    linear_combination -3 * hstep0 - 2 * (2 : ℤ) ^ k * hstep1
  refine ⟨⟨hd0_k, ha1_1, hw1_val, hstep1_q⟩, ?_, ?_, ?_⟩
  · -- Branch `q % 2 = 0` ⇒ `d₁ = 1`:
    intro hq_ev
    have hd1_1 : d₁ = 1 :=
      (two_pow_mul_odd_eq_w5 (e1 := 1) (e2 := d₁) (u1 := 3 * q + 1)
        (by omega) hodd_x0 (by rw [pow_one]; exact hstep1_q)).1.symm
    have h3lt1 : 3 ^ (a₀ + 1) < 2 ^ (a₀ + k + 2) := by
      rw [hd1_1] at h3lt_gen; rwa [show a₀ + 1 + k + 1 = a₀ + k + 2 by omega] at h3lt_gen
    have hmaster1 : w₀ * (2 ^ (a₀ + k + 2) - 3 ^ (a₀ + 1)) = 5 * 2 ^ k - 3 := by
      rw [hd1_1] at hmaster_gen
      have he1 : a₀ + 1 + k + 1 = a₀ + k + 2 := by omega
      have he2 : 2 ^ (1 + k + 1) + 2 ^ k = 5 * 2 ^ k := by
        rw [show 1 + k + 1 = k + 2 by omega, pow_add]; ring
      rw [he1, he2] at hmaster_gen; exact hmaster_gen
    have h3ndvd : ¬(3 ∣ w₀) := by
      intro h3w
      have h3M : 3 ∣ 5 * 2 ^ k - 3 := hmaster1 ▸ dvd_mul_of_dvd_left h3w _
      have hge3 : 3 ≤ 5 * 2 ^ k := by
        have : 2 ≤ 2 ^ k := by
          calc 2 = 2 ^ 1 := by decide
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
        omega
      have hm0 : (5 * 2 ^ k) % 3 = 0 := by have := Nat.mod_eq_zero_of_dvd h3M; omega
      rw [Nat.mul_mod, two_pow_mod_three_w5] at hm0
      split_ifs at hm0
    have hpinch : (2 ^ (a₀ + 2) - 5) * 2 ^ k ≤ 3 ^ (a₀ + 1) - 3 := by
      have hw0_ge1 : 1 ≤ w₀ := by omega
      have hD_le : 2 ^ (a₀ + k + 2) - 3 ^ (a₀ + 1) ≤ 5 * 2 ^ k - 3 := by
        calc 2 ^ (a₀ + k + 2) - 3 ^ (a₀ + 1) = 1 * (2 ^ (a₀ + k + 2) - 3 ^ (a₀ + 1)) := (one_mul _).symm
          _ ≤ w₀ * (2 ^ (a₀ + k + 2) - 3 ^ (a₀ + 1)) := Nat.mul_le_mul_right _ hw0_ge1
          _ = 5 * 2 ^ k - 3 := hmaster1
      have hpow : 2 ^ (a₀ + k + 2) = 2 ^ (a₀ + 2) * 2 ^ k := by
        rw [show a₀ + k + 2 = (a₀ + 2) + k by omega, pow_add]
      have h5le : 5 ≤ 2 ^ (a₀ + 2) := by
        calc 5 ≤ 2 ^ 3 := by decide
          _ ≤ 2 ^ (a₀ + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      have h3le : 3 ≤ 3 ^ (a₀ + 1) := by
        calc 3 = 3 ^ 1 := by decide
          _ ≤ 3 ^ (a₀ + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have h3le5k : 3 ≤ 5 * 2 ^ k := by
        have : 2 ≤ 2 ^ k := by
          calc 2 = 2 ^ 1 := by decide
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
        omega
      rw [hpow] at hD_le h3lt1
      zify [h5le, h3le, h3le5k, le_of_lt h3lt1] at hD_le ⊢
      linarith
    exact ⟨hd1_1, h3ndvd, h3lt1, hmaster1, hpinch⟩
  · -- Branch `q % 4 = 3` ⇒ `d₁ = 2`:
    intro hq3
    set r := (3 * q + 1) / 2
    have hr_odd : r % 2 = 1 := by omega
    have hfac2 : 2 ^ 2 * r = 2 ^ d₁ * (w₀ * 2 ^ a₀ - 1) := by
      have : 2 ^ 2 * r = 2 * (3 * q + 1) := by omega
      rw [this]; exact hstep1_q
    have hd1_2 : d₁ = 2 := (two_pow_mul_odd_eq_w5 hr_odd hodd_x0 hfac2).1.symm
    have h3lt2 : 3 ^ (a₀ + 1) < 2 ^ (a₀ + k + 3) := by
      rw [hd1_2] at h3lt_gen; rwa [show a₀ + 2 + k + 1 = a₀ + k + 3 by omega] at h3lt_gen
    have hmaster2 : w₀ * (2 ^ (a₀ + k + 3) - 3 ^ (a₀ + 1)) = 3 * (3 * 2 ^ k - 1) := by
      rw [hd1_2] at hmaster_gen
      have he1 : a₀ + 2 + k + 1 = a₀ + k + 3 := by omega
      have he2 : 2 ^ (2 + k + 1) + 2 ^ k - 3 = 3 * (3 * 2 ^ k - 1) := by
        have h9 : 2 ^ (2 + k + 1) + 2 ^ k = 9 * 2 ^ k := by
          rw [show 2 + k + 1 = k + 3 by omega, pow_add]; ring
        have hge1 : 1 ≤ 3 * 2 ^ k := by have := Nat.one_le_pow k 2 (by decide); omega
        rw [h9, Nat.mul_sub_left_distrib, mul_one]; ring_nf
      rw [he1, he2] at hmaster_gen; exact hmaster_gen
    have h3ndvdD : ¬(3 ∣ 2 ^ (a₀ + k + 3) - 3 ^ (a₀ + 1)) := by
      intro h3D
      have hsub : (2 ^ (a₀ + k + 3) - 3 ^ (a₀ + 1)) + 3 ^ (a₀ + 1) = 2 ^ (a₀ + k + 3) :=
        Nat.sub_add_cancel (le_of_lt h3lt2)
      have h3p : 3 ∣ 3 ^ (a₀ + 1) := by
        calc 3 = 3 ^ 1 := by decide
          _ ∣ 3 ^ (a₀ + 1) := Nat.pow_dvd_pow 3 (by omega)
      have hm := Nat.mod_eq_zero_of_dvd (hsub ▸ dvd_add h3D h3p)
      rw [two_pow_mod_three_w5] at hm
      split_ifs at hm
    have h3w0 : 3 ∣ w₀ := by
      have h3M : 3 ∣ w₀ * (2 ^ (a₀ + k + 3) - 3 ^ (a₀ + 1)) := by rw [hmaster2]; exact dvd_mul_right 3 _
      exact (Nat.prime_three.dvd_mul.mp h3M).resolve_right h3ndvdD
    have h9ndvd : ¬(9 ∣ w₀) := by
      intro h9w
      have h9M : 9 ∣ 3 * (3 * 2 ^ k - 1) := hmaster2 ▸ dvd_mul_of_dvd_left h9w _
      have h3sub : 3 ∣ 3 * 2 ^ k - 1 := by
        rcases h9M with ⟨t, ht⟩
        exact ⟨t, by omega⟩
      have hge3 : 3 ≤ 3 * 2 ^ k := by have := Nat.one_le_pow k 2 (by decide); omega
      have := Nat.mod_eq_zero_of_dvd h3sub; omega
    exact ⟨hd1_2, h3w0, h9ndvd, h3lt2, hmaster2⟩
  · -- Branch `q % 8 = 1` ⇒ `d₁ = 3`:
    intro hq1
    set r := (3 * q + 1) / 4
    have hr_odd : r % 2 = 1 := by omega
    have hfac3 : 2 ^ 3 * r = 2 ^ d₁ * (w₀ * 2 ^ a₀ - 1) := by
      have : 2 ^ 3 * r = 2 * (3 * q + 1) := by omega
      rw [this]; exact hstep1_q
    have hd1_3 : d₁ = 3 := (two_pow_mul_odd_eq_w5 hr_odd hodd_x0 hfac3).1.symm
    have h3lt3 : 3 ^ (a₀ + 1) < 2 ^ (a₀ + k + 4) := by
      rw [hd1_3] at h3lt_gen; rwa [show a₀ + 3 + k + 1 = a₀ + k + 4 by omega] at h3lt_gen
    have hmaster3 : w₀ * (2 ^ (a₀ + k + 4) - 3 ^ (a₀ + 1)) = 17 * 2 ^ k - 3 := by
      rw [hd1_3] at hmaster_gen
      have he1 : a₀ + 3 + k + 1 = a₀ + k + 4 := by omega
      have he2 : 2 ^ (3 + k + 1) + 2 ^ k = 17 * 2 ^ k := by
        rw [show 3 + k + 1 = k + 4 by omega, pow_add]; ring
      rw [he1, he2] at hmaster_gen; exact hmaster_gen
    have h3ndvd : ¬(3 ∣ w₀) := by
      intro h3w
      have h3M : 3 ∣ 17 * 2 ^ k - 3 := hmaster3 ▸ dvd_mul_of_dvd_left h3w _
      have hge3 : 3 ≤ 17 * 2 ^ k := by have := Nat.one_le_pow k 2 (by decide); omega
      have hm0 : (17 * 2 ^ k) % 3 = 0 := by have := Nat.mod_eq_zero_of_dvd h3M; omega
      rw [Nat.mul_mod, two_pow_mod_three_w5] at hm0
      split_ifs at hm0
    exact ⟨hd1_3, h3ndvd, h3lt3, hmaster3⟩

/-- **THEOREM 4 (ALL-`k` THABIT-PRIME `3 * 2^k - 1` GENERAL `2`-CIRCUIT EXCLUSION — BRAND-NEW!)**:
For **EVERY `k ≥ 1`** such that **`Nat.Prime (3 * 2 ^ k - 1)`** (`k ∈ {1 (5), 2 (11), 3 (23), 4 (47), 6 (191), 7 (383), ...}`!)
and **EVERY general `2`-circuit `c : CascadeMCircuitPos 2`** satisfying `(w_0 * 3^{a_0}) % 2^{k+4} = 13 * 2^k + 1`
(which is the `q % 4 = 3` branch forcing `d_1 = 2`!):
**`False`**! (ALL `a_0, w_0, w_1, K` unbounded, ZERO Baker; falsified over `ℤ_{(2)}` at `k = 1, 3`!) -/
theorem two_circuit_d1_two_thabit_prime_empty (c : CascadeMCircuitPos 2) {k : ℕ} (hk : 1 ≤ k)
    (hprime : Nat.Prime (3 * 2 ^ k - 1))
    (hcoll4 : (c.w ⟨0, by decide⟩ * 3 ^ c.a ⟨0, by decide⟩) % 2 ^ (k + 4) = 13 * 2 ^ k + 1) :
    False := by
  set a₀ := c.a ⟨0, by decide⟩
  set w₀ := c.w ⟨0, by decide⟩
  have hcoll : (w₀ * 3 ^ a₀) % 2 ^ (k + 2) = 2 ^ k + 1 := by
    have hdvd : 2 ^ (k + 2) ∣ 2 ^ (k + 4) := Nat.pow_dvd_pow 2 (by omega)
    rw [← Nat.mod_mod_of_dvd _ hdvd, hcoll4]
    have hsplit : 13 * 2 ^ k + 1 = 2 ^ (k + 2) * 3 + (2 ^ k + 1) := by rw [pow_add]; ring
    have hlt : 2 ^ k + 1 < 2 ^ (k + 2) := by
      have : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
      rw [pow_add]; norm_num; omega
    rw [hsplit, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt]
  set q := (w₀ * 3 ^ a₀) / 2 ^ (k + 2)
  have hq3 : q % 4 = 3 := by
    have hdiv1 : w₀ * 3 ^ a₀ = 2 ^ (k + 2) * q + (2 ^ k + 1) := by
      have hdm := Nat.div_add_mod (w₀ * 3 ^ a₀) (2 ^ (k + 2))
      rw [hcoll] at hdm; exact hdm.symm
    set Q := (w₀ * 3 ^ a₀) / 2 ^ (k + 4)
    have hdiv2 : w₀ * 3 ^ a₀ = 2 ^ (k + 4) * Q + (13 * 2 ^ k + 1) := by
      have hdm := Nat.div_add_mod (w₀ * 3 ^ a₀) (2 ^ (k + 4))
      rw [hcoll4] at hdm; exact hdm.symm
    have hexp : 2 ^ (k + 4) = 2 ^ (k + 2) * 4 := by
      rw [show k + 4 = (k + 2) + 2 by omega, pow_add]; norm_num
    have h13 : 13 * 2 ^ k + 1 = 2 ^ (k + 2) * 3 + (2 ^ k + 1) := by rw [pow_add]; ring
    rw [hexp, h13] at hdiv2
    have hq_eq : q = 4 * Q + 3 := by
      have hrew : 2 ^ (k + 2) * 4 * Q + (2 ^ (k + 2) * 3 + (2 ^ k + 1)) =
          2 ^ (k + 2) * (4 * Q + 3) + (2 ^ k + 1) := by ring
      rw [hrew] at hdiv2
      have : 2 ^ (k + 2) * q = 2 ^ (k + 2) * (4 * Q + 3) := by linarith
      exact Nat.eq_of_mul_eq_mul_left (Nat.one_le_pow _ _ (by decide)) this
    omega
  obtain ⟨_, _, hbranch2, _⟩ := two_circuit_k_collapse_two_adic_tower c hk hcoll
  obtain ⟨_, h3w0, _, h3lt, hmaster⟩ := hbranch2 hq3
  rcases h3w0 with ⟨u, hu⟩
  set D := 2 ^ (a₀ + k + 3) - 3 ^ (a₀ + 1)
  have huD : u * D = 3 * 2 ^ k - 1 := by
    rw [hu, mul_assoc] at hmaster
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) hmaster
  have hD_ne1 : D ≠ 1 := by
    have h8d : 8 ∣ 2 ^ (a₀ + k + 3) := by
      calc 8 = 2 ^ 3 := by decide
        _ ∣ 2 ^ (a₀ + k + 3) := Nat.pow_dvd_pow 2 (by omega)
    have h80 := Nat.mod_eq_zero_of_dvd h8d
    have hsub : D + 3 ^ (a₀ + 1) = 2 ^ (a₀ + k + 3) := Nat.sub_add_cancel (le_of_lt h3lt)
    have hm8 := congrArg (· % 8) hsub
    rw [h80, Nat.add_mod, three_pow_mod_eight_w5] at hm8
    split_ifs at hm8 <;> omega
  have hDdvd : D ∣ 3 * 2 ^ k - 1 := ⟨u, by rw [mul_comm D u, huD]⟩
  have hDM : D = 3 * 2 ^ k - 1 := (hprime.eq_one_or_self_of_dvd D hDdvd).resolve_left hD_ne1
  -- Rearrange `2^(a₀ + k + 3) - 3^(a₀ + 1) = 3 * 2^k - 1` into `3^(a₀ + 1) - 1 = 2^k * (2^(a₀ + 3) - 3)`!
  have hmain : 3 ^ (a₀ + 1) - 1 = 2 ^ k * (2 ^ (a₀ + 3) - 3) := by
    have h1 : 1 ≤ 3 ^ (a₀ + 1) := Nat.one_le_pow _ _ (by decide)
    have h2 : 3 ≤ 2 ^ (a₀ + 3) := by
      calc 3 ≤ 2 ^ 3 := by decide
        _ ≤ 2 ^ (a₀ + 3) := Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : 1 ≤ 3 * 2 ^ k := by have := Nat.one_le_pow k 2 (by decide); omega
    have hpow : 2 ^ (a₀ + k + 3) = 2 ^ k * 2 ^ (a₀ + 3) := by
      rw [show a₀ + k + 3 = k + (a₀ + 3) by omega, pow_add]
    have hDM' : 2 ^ k * 2 ^ (a₀ + 3) - 3 ^ (a₀ + 1) = 3 * 2 ^ k - 1 := by
      simpa only [D, hpow] using hDM
    have hle' : 3 ^ (a₀ + 1) ≤ 2 ^ k * 2 ^ (a₀ + 3) := by rw [← hpow]; exact le_of_lt h3lt
    zify [h1, h2, h3, hle'] at hDM' ⊢
    linarith
  -- Pure-`ℕ` `p = 2` LTE `2^(k - 2) ≤ a₀ + 1` (for `k ≥ 3`) vs `3^(a₀ + 1) < 2^(a₀ + k + 3) ⇒ a₀ + 1 < 2 * (k + 2)`!
  have ha0_pos : 1 ≤ a₀ := c.ha_pos ⟨0, by decide⟩
  have ha0_lt : a₀ + 1 < 2 * (k + 2) := by
    have h9 : 9 ^ (a₀ + 1) < 4 ^ (a₀ + 1) * 4 ^ (k + 2) := by
      have hexp : a₀ + k + 3 = (a₀ + 1) + (k + 2) := by omega
      calc 9 ^ (a₀ + 1) = (3 ^ (a₀ + 1)) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        _ < (2 ^ (a₀ + k + 3)) ^ 2 := Nat.pow_lt_pow_left h3lt (by decide)
        _ = 4 ^ (a₀ + k + 3) := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        _ = 4 ^ (a₀ + 1) * 4 ^ (k + 2) := by rw [hexp, pow_add]
    have h8 : 4 ^ (a₀ + 1) * 2 ^ (a₀ + 1) < 9 ^ (a₀ + 1) := by
      calc 4 ^ (a₀ + 1) * 2 ^ (a₀ + 1) = (4 * 2) ^ (a₀ + 1) := (mul_pow 4 2 _).symm
        _ = 8 ^ (a₀ + 1) := by norm_num
        _ < 9 ^ (a₀ + 1) := Nat.pow_lt_pow_left (by decide) (by omega)
    have h2 : 2 ^ (a₀ + 1) < 2 ^ (2 * (k + 2)) := by
      have h4k : 4 ^ (k + 2) = 2 ^ (2 * (k + 2)) := by rw [pow_mul]; norm_num
      rw [← h4k]; exact Nat.lt_of_mul_lt_mul_left (lt_trans h8 h9)
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2
  have hk_le5 : k ≤ 5 := by
    by_contra hgt
    have hdvd : 2 ^ k ∣ 3 ^ (a₀ + 1) - 1 := ⟨_, hmain⟩
    have hord := two_pow_dvd_three_pow_sub_one_ord_w5 (by omega) hdvd
    have hle : 2 ^ (k - 2) ≤ a₀ + 1 := Nat.le_of_dvd (by omega) hord
    have h6 : ∀ n : ℕ, 6 ≤ n → 2 * (n + 2) ≤ 2 ^ (n - 2) := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
        by_cases h6' : n < 6
        · have hn5 : n = 5 := by omega
          subst hn5; decide
        · have := ih (by omega)
          have hexp : 2 ^ (n + 1 - 2) = 2 * 2 ^ (n - 2) := by
            rw [show n + 1 - 2 = (n - 2) + 1 by omega, pow_succ']
          rw [hexp]; omega
    have := h6 k (by omega); omega
  have ha0_le12 : a₀ ≤ 12 := by omega
  interval_cases k <;> interval_cases a₀ <;> norm_num at hmain

/-- Exact mod-`8` lifting of `(3 ^ (2 ^ e) - 1) / 2 ^ (e + 2)`: equals `1` at `e = 1` and `5 (mod 8)` for ALL `e ≥ 2`! -/
private lemma three_pow_two_pow_mod8_lift (e : ℕ) (he : 1 ≤ e) :
    ∃ s : ℕ, s % 8 = (if e = 1 then 1 else 5) ∧ 3 ^ (2 ^ e) = 1 + 2 ^ (e + 2) * s := by
  induction e with
  | zero => omega
  | succ e ih =>
    cases e with
    | zero => exact ⟨1, by decide, by decide⟩
    | succ e' =>
      cases e' with
      | zero => exact ⟨5, by decide, by decide⟩
      | succ e'' =>
        obtain ⟨s, hs, heq⟩ := ih (by omega)
        have hs5 : s % 8 = 5 := by simp at hs; exact hs
        refine ⟨s + 2 ^ (e'' + 3) * s ^ 2, ?_, ?_⟩
        · have h8d : 8 ∣ 2 ^ (e'' + 3) := by
            calc 8 = 2 ^ 3 := by decide
              _ ∣ 2 ^ (e'' + 3) := Nat.pow_dvd_pow 2 (by omega)
          have h0 : (2 ^ (e'' + 3) * s ^ 2) % 8 = 0 :=
            Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h8d _)
          simp; omega
        · have hpow : 3 ^ (2 ^ (e'' + 3)) = (3 ^ (2 ^ (e'' + 2))) ^ 2 := by
            rw [← pow_mul, pow_succ]
          rw [hpow, heq]
          have hsq : 2 ^ (e'' + 5) * 2 ^ (e'' + 3) = (2 ^ (e'' + 4)) ^ 2 := by
            rw [← pow_add, sq, ← pow_add]; congr 1; omega
          calc (1 + 2 ^ (e'' + 4) * s) ^ 2
              = 1 + 2 * (2 ^ (e'' + 4) * s) + (2 ^ (e'' + 4)) ^ 2 * s ^ 2 := by ring
            _ = 1 + 2 ^ (e'' + 5) * s + (2 ^ (e'' + 5) * 2 ^ (e'' + 3)) * s ^ 2 := by
                rw [← hsq, pow_succ']; ring
            _ = 1 + 2 ^ (e'' + 5) * (s + 2 ^ (e'' + 3) * s ^ 2) := by ring

private lemma one_add_two_pow_mul_pow_mod_plus3 (a s u : ℕ) (ha : 3 ≤ a) :
    (1 + 2 ^ a * s) ^ u % 2 ^ (a + 3) = (1 + u * 2 ^ a * s) % 2 ^ (a + 3) := by
  induction u with
  | zero => simp
  | succ u ih =>
    have hmul_mod : ((1 + 2 ^ a * s) ^ u * (1 + 2 ^ a * s)) % 2 ^ (a + 3) =
        ((1 + u * 2 ^ a * s) * (1 + 2 ^ a * s)) % 2 ^ (a + 3) := by
      rw [Nat.mul_mod, ih, ← Nat.mul_mod]
    rw [pow_succ, hmul_mod]
    have hsq_dvd : 2 ^ (a + 3) ∣ 2 ^ a * 2 ^ a := by
      rw [← pow_add]; exact Nat.pow_dvd_pow 2 (by omega)
    rcases hsq_dvd with ⟨t, ht⟩
    have hexp : (1 + u * 2 ^ a * s) * (1 + 2 ^ a * s) =
        (1 + (u + 1) * 2 ^ a * s) + 2 ^ (a + 3) * (t * u * s ^ 2) := by
      calc (1 + u * 2 ^ a * s) * (1 + 2 ^ a * s)
          = 1 + (u + 1) * 2 ^ a * s + (2 ^ a * 2 ^ a) * (u * s ^ 2) := by ring
        _ = (1 + (u + 1) * 2 ^ a * s) + 2 ^ (a + 3) * (t * u * s ^ 2) := by rw [ht]; ring
    rw [hexp, Nat.add_mul_mod_self_left]

/-- **Exact Mod-`8` Higher-Order `p = 2` LTE Lifting Formula**:
For EVERY `e ≥ 1` and EVERY odd `u`,
`((3 ^ (2 ^ e * u) - 1) / 2 ^ (e + 2)) % 8 = if e = 1 then u % 8 else (5 * u) % 8`! -/
theorem three_pow_two_pow_mul_odd_quot_mod8 {e u : ℕ} (he : 1 ≤ e) :
    ((3 ^ (2 ^ e * u) - 1) / 2 ^ (e + 2)) % 8 = if e = 1 then u % 8 else (5 * u) % 8 := by
  obtain ⟨s, hs, heq⟩ := three_pow_two_pow_mod8_lift e he
  have hpow : 3 ^ (2 ^ e * u) = (1 + 2 ^ (e + 2) * s) ^ u := by rw [pow_mul, heq]
  have hmod : 3 ^ (2 ^ e * u) % 2 ^ (e + 5) = (1 + u * 2 ^ (e + 2) * s) % 2 ^ (e + 5) := by
    rw [hpow]; exact one_add_two_pow_mul_pow_mod_plus3 (e + 2) s u (by omega)
  have h1le : 1 ≤ 3 ^ (2 ^ e * u) := Nat.one_le_pow _ _ (by decide)
  have hsub_mod : (3 ^ (2 ^ e * u) - 1) % 2 ^ (e + 5) = (2 ^ (e + 2) * (u * s)) % 2 ^ (e + 5) := by
    have hlt1 : 1 < 2 ^ (e + 5) := by
      calc 1 < 2 ^ 1 := by decide
        _ ≤ 2 ^ (e + 5) := Nat.pow_le_pow_right (by decide) (by omega)
    have hme : (3 ^ (2 ^ e * u) - 1) + 1 ≡ 2 ^ (e + 2) * (u * s) + 1 [MOD 2 ^ (e + 5)] := by
      rw [Nat.sub_add_cancel h1le, Nat.ModEq, hmod]
      congr 1; ring
    exact Nat.ModEq.add_right_cancel' 1 hme
  have hdiv_mod : ((3 ^ (2 ^ e * u) - 1) / 2 ^ (e + 2)) % 8 = (u * s) % 8 := by
    have h2e : 2 ^ (e + 5) = 2 ^ (e + 2) * 8 := by rw [show e + 5 = (e + 2) + 3 by omega, pow_add]; norm_num
    have hpos : 0 < 2 ^ (e + 2) := Nat.one_le_pow _ _ (by decide)
    have hl : ((3 ^ (2 ^ e * u) - 1) % 2 ^ (e + 5)) / 2 ^ (e + 2) =
        ((3 ^ (2 ^ e * u) - 1) / 2 ^ (e + 2)) % 8 := by
      rw [h2e, Nat.mod_mul_right_div_self]
    have hr : ((2 ^ (e + 2) * (u * s)) % 2 ^ (e + 5)) / 2 ^ (e + 2) = (u * s) % 8 := by
      rw [h2e, Nat.mul_mod_mul_left, Nat.mul_div_cancel_left _ hpos]
    rw [← hl, hsub_mod, hr]
  rw [hdiv_mod, Nat.mul_mod, hs]
  split_ifs <;> simp [Nat.mul_mod, mul_comm]

/-- **THEOREM 5 (`w_0 = 3^{c_0}` GENERAL `2`-CIRCUIT EVEN-EXPONENT KILLS — PUSHING TO `71.875%` DENSITY!)**:
For **EVERY `c_0 ≥ 1`** and **EVERY general `2`-circuit `c : CascadeMCircuitPos 2`** with
`c.w 0 = 3 ^ c_0` and `c_0 + c.a 0 = 2 ^ e * u` (`e ≥ 1`, `u % 4 = 1`, which automatically triggers
the `k = e + 2` collapse!):
1. If **`(e = 1 ∧ u % 8 = 1) ∨ (2 ≤ e ∧ u % 8 = 5)`** (`+12.5%` density): **`False`** (`d_1 = 1` forced ⇒ `¬(3 ∣ 3^{c_0})`)!
2. If **`q % 8 = 1`** (`+3.125%` density): **`False`** (`d_1 = 3` forced ⇒ `¬(3 ∣ 3^{c_0})`)!
3. If **`2 ≤ c_0` AND `q % 4 = 3`** (`+6.25%` density): **`False`** (`d_1 = 2` forced ⇒ `¬(9 ∣ 3^{c_0})`)! -/
theorem two_circuit_w0_three_pow_even_exponent_kills {c₀ e u : ℕ} (hc0 : 1 ≤ c₀) (he : 1 ≤ e)
    (hu4 : u % 4 = 1) (c : CascadeMCircuitPos 2) (hw0 : c.w ⟨0, by decide⟩ = 3 ^ c₀)
    (hexp : c₀ + c.a ⟨0, by decide⟩ = 2 ^ e * u) :
    let q := (c.w ⟨0, by decide⟩ * 3 ^ c.a ⟨0, by decide⟩) / 2 ^ (e + 4)
    ((e = 1 ∧ u % 8 = 1) ∨ (2 ≤ e ∧ u % 8 = 5) → False) ∧
    (q % 8 = 1 → False) ∧
    (2 ≤ c₀ → q % 4 = 3 → False) := by
  intro q
  have hprod : c.w ⟨0, by decide⟩ * 3 ^ c.a ⟨0, by decide⟩ = 3 ^ (2 ^ e * u) := by
    rw [hw0, ← pow_add, hexp]
  -- Prove `2^(e+2) ∣ 3^(2^e * u) - 1` and `((3^(2^e * u) - 1) / 2^(e+2)) % 4 = 1` ⇒ `k = e + 2` collapse!
  have hquot8 := three_pow_two_pow_mul_odd_quot_mod8 (e := e) (u := u) he
  have h2e_dvd : 2 ^ (e + 2) ∣ 3 ^ (2 ^ e * u) - 1 := by
    obtain ⟨s, _, hs_eq⟩ := three_pow_two_pow_mod8_lift e he
    have hpow : 3 ^ (2 ^ e * u) = (1 + 2 ^ (e + 2) * s) ^ u := by rw [pow_mul, hs_eq]
    have hmod1 : 3 ^ (2 ^ e * u) % 2 ^ (e + 2) = 1 := by
      have hdvd_p : 2 ^ (e + 2) ∣ 2 ^ (e + 5) := Nat.pow_dvd_pow 2 (by omega)
      have h1 : (1 + 2 ^ (e + 2) * s) ^ u % 2 ^ (e + 5) = (1 + u * 2 ^ (e + 2) * s) % 2 ^ (e + 5) :=
        one_add_two_pow_mul_pow_mod_plus3 (e + 2) s u (by omega)
      rw [hpow, ← Nat.mod_mod_of_dvd _ hdvd_p, h1, Nat.mod_mod_of_dvd _ hdvd_p]
      rw [show 1 + u * 2 ^ (e + 2) * s = 2 ^ (e + 2) * (u * s) + 1 by ring, Nat.mul_add_mod_self_left]
      exact Nat.mod_eq_of_lt (by
        calc 1 < 2 ^ 1 := by decide
          _ ≤ 2 ^ (e + 2) := Nat.pow_le_pow_right (by decide) (by omega))
    have h1le : 1 ≤ 3 ^ (2 ^ e * u) := Nat.one_le_pow _ _ (by decide)
    exact Nat.dvd_of_mod_eq_zero (by
      have hlt : 1 < 2 ^ (e + 2) := by
        calc 1 < 2 ^ 1 := by decide
          _ ≤ 2 ^ (e + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      have hme : (3 ^ (2 ^ e * u) - 1) + 1 ≡ 0 + 1 [MOD 2 ^ (e + 2)] := by
        rw [Nat.sub_add_cancel h1le, zero_add, Nat.ModEq, hmod1, Nat.mod_eq_of_lt hlt]
      exact Nat.ModEq.add_right_cancel' 1 hme)
  set t := (3 ^ (2 ^ e * u) - 1) / 2 ^ (e + 2)
  have ht_eq : 3 ^ (2 ^ e * u) = 2 ^ (e + 2) * t + 1 := by
    have h1le : 1 ≤ 3 ^ (2 ^ e * u) := Nat.one_le_pow _ _ (by decide)
    have hm : 2 ^ (e + 2) * t = 3 ^ (2 ^ e * u) - 1 := Nat.mul_div_cancel' h2e_dvd
    omega
  have ht4 : t % 4 = 1 := by
    have h8 : t % 8 = if e = 1 then u % 8 else (5 * u) % 8 := hquot8
    split_ifs at h8 <;> omega
  have hcoll : (c.w ⟨0, by decide⟩ * 3 ^ c.a ⟨0, by decide⟩) % 2 ^ (e + 2 + 2) = 2 ^ (e + 2) + 1 := by
    rw [hprod, ht_eq]
    have ht_div : t = 4 * (t / 4) + 1 := by omega
    have h4 : 2 ^ (e + 2 + 2) = 2 ^ (e + 2) * 4 := by rw [pow_add]; norm_num
    have hlt : 2 ^ (e + 2) + 1 < 2 ^ (e + 2 + 2) := by
      have : 2 ≤ 2 ^ (e + 2) := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ (e + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [h4]; omega
    conv_lhs => rw [ht_div]
    rw [show 2 ^ (e + 2) * (4 * (t / 4) + 1) + 1 = 2 ^ (e + 2 + 2) * (t / 4) + (2 ^ (e + 2) + 1) by rw [h4]; ring]
    rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt]
  have hq_eq_t : q = t / 4 := by
    have hdiv1 : c.w ⟨0, by decide⟩ * 3 ^ c.a ⟨0, by decide⟩ = 2 ^ (e + 4) * q + (2 ^ (e + 2) + 1) := by
      have hdm := Nat.div_add_mod (c.w ⟨0, by decide⟩ * 3 ^ c.a ⟨0, by decide⟩) (2 ^ (e + 4))
      have hcoll' : (c.w ⟨0, by decide⟩ * 3 ^ c.a ⟨0, by decide⟩) % 2 ^ (e + 4) = 2 ^ (e + 2) + 1 := hcoll
      rw [hcoll'] at hdm; exact hdm.symm
    have h4 : 2 ^ (e + 4) = 2 ^ (e + 2) * 4 := by rw [show e + 4 = (e + 2) + 2 by omega, pow_add]; norm_num
    rw [hprod, ht_eq] at hdiv1
    have ht_div : t = 4 * (t / 4) + 1 := by omega
    have hrew : 2 ^ (e + 2) * t + 1 = 2 ^ (e + 4) * (t / 4) + (2 ^ (e + 2) + 1) := by
      conv_lhs => rw [ht_div]
      rw [h4]; ring
    rw [hrew] at hdiv1
    have : 2 ^ (e + 4) * q = 2 ^ (e + 4) * (t / 4) := by linarith
    exact Nat.eq_of_mul_eq_mul_left (Nat.one_le_pow _ _ (by decide)) this
  obtain ⟨_, hbr1, hbr2, hbr3⟩ := two_circuit_k_collapse_two_adic_tower c (k := e + 2) (by omega) hcoll
  have h3w0 : 3 ∣ c.w ⟨0, by decide⟩ := by
    rw [hw0]
    calc 3 = 3 ^ 1 := by decide
      _ ∣ 3 ^ c₀ := Nat.pow_dvd_pow 3 hc0
  refine ⟨?_, ?_, ?_⟩
  · intro hcase
    have ht8 : t % 8 = 1 := by
      rcases hcase with ⟨he1, hu1⟩ | ⟨he2, hu5⟩
      · rw [hquot8]; simp [he1, hu1]
      · rw [hquot8]; have hne : e ≠ 1 := by omega
        simp [hne]; omega
    have hq_ev : q % 2 = 0 := by omega
    exact (hbr1 hq_ev).2.1 h3w0
  · intro hq1
    exact (hbr3 hq1).2.1 h3w0
  · intro hc02 hq3
    have h9w0 : 9 ∣ c.w ⟨0, by decide⟩ := by
      rw [hw0]
      calc 9 = 3 ^ 2 := by decide
        _ ∣ 3 ^ c₀ := Nat.pow_dvd_pow 3 hc02
    exact (hbr2 hq3).2.2.1 h9w0

end TwoCircuitTwoAdicTowerAndThabit

/-! ## §3. Exponential-Order Coupling ALL-`e` Perfect-Power Exclusion `2^S - 3^K ≠ n^e` (`∀ e ≥ 1`, ZERO Baker!) -/

section ExponentialCouplingPowerExclusion

private lemma pow_mod_period_w5 {a ord m : ℕ} (hm : 1 < m) (hper : a ^ ord % m = 1) (n : ℕ) :
    a ^ n % m = a ^ (n % ord) % m := by
  have hdiv := (Nat.div_add_mod n ord).symm
  conv_lhs => rw [hdiv, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (a ^ ord), hper, one_pow,
    Nat.mod_eq_of_lt hm, one_mul, Nat.mod_mod]

/-- `(B = 4, p = 5)` exponential-order coupling mod `80`: `(2^S - 3^K) % 80 ∉ {53, 71, 77, 79}` ∀ `S ≥ 4`. -/
private lemma denom_mod80_coupling_w5 {K S : ℕ} (hS : 4 ≤ S) (hlt : 3 ^ K < 2 ^ S) :
    (2 ^ S - 3 ^ K) % 80 ≠ 53 ∧ (2 ^ S - 3 ^ K) % 80 ≠ 71 ∧
    (2 ^ S - 3 ^ K) % 80 ≠ 77 ∧ (2 ^ S - 3 ^ K) % 80 ≠ 79 := by
  have hkill : ∀ r k₀ : ℕ, (r + 3 ^ k₀) % 16 = 0 → (r + 3 ^ k₀) % 5 = 0 →
      (2 ^ S - 3 ^ K) % 80 ≠ r := by
    intro r k₀ hr16 hr5 hmod80
    have h16d : 16 ∣ 2 ^ S := by
      calc 16 = 2 ^ 4 := by decide
        _ ∣ 2 ^ S := Nat.pow_dvd_pow 2 hS
    have h2S_eq : (2 ^ S - 3 ^ K) + 3 ^ K = 2 ^ S := Nat.sub_add_cancel (le_of_lt hlt)
    have h3K_16 : 3 ^ K % 16 = 3 ^ k₀ % 16 := by
      have hm16 : (2 ^ S - 3 ^ K) % 16 = r % 16 := by omega
      have h0 : 2 ^ S % 16 = 0 := Nat.mod_eq_zero_of_dvd h16d
      have h1 : ((2 ^ S - 3 ^ K) + 3 ^ K) % 16 = 0 := by rw [h2S_eq, h0]
      rw [Nat.add_mod, hm16] at h1
      omega
    -- `3^K ≡ 3^k₀ (mod 16) ⇒ 4 ∣ |K - k₀| ⇒ 3^K ≡ 3^k₀ (mod 5)`!
    have h3K_5 : 3 ^ K % 5 = 3 ^ k₀ % 5 := by
      have hK_mod4 : K % 4 = k₀ % 4 := by
        have h1 := pow_mod_period_w5 (a := 3) (ord := 4) (m := 16) (by decide) (by decide) K
        have h2 := pow_mod_period_w5 (a := 3) (ord := 4) (m := 16) (by decide) (by decide) k₀
        rw [h1, h2] at h3K_16
        have hk1 : K % 4 < 4 := Nat.mod_lt K (by decide)
        have hk2 : k₀ % 4 < 4 := Nat.mod_lt k₀ (by decide)
        set r1 := K % 4; set r2 := k₀ % 4
        interval_cases r1 <;> interval_cases r2 <;> first | rfl | norm_num at h3K_16
      rw [pow_mod_period_w5 (a := 3) (ord := 4) (m := 5) (by decide) (by decide) K,
          pow_mod_period_w5 (a := 3) (ord := 4) (m := 5) (by decide) (by decide) k₀, hK_mod4]
    have h2S_5 : 2 ^ S % 5 = 0 := by
      have hm5 : (2 ^ S - 3 ^ K) % 5 = r % 5 := by omega
      rw [← h2S_eq, Nat.add_mod, hm5, h3K_5, ← Nat.add_mod]; exact hr5
    have h2per := pow_mod_period_w5 (a := 2) (ord := 4) (m := 5) (by decide) (by decide) S
    rw [h2S_5] at h2per
    have hs4 : S % 4 < 4 := Nat.mod_lt S (by decide)
    set rs := S % 4
    interval_cases rs <;> norm_num at h2per
  exact ⟨hkill 53 3 (by decide) (by decide), hkill 71 2 (by decide) (by decide),
         hkill 77 1 (by decide) (by decide), hkill 79 0 (by decide) (by decide)⟩

/-- **THEOREM 6 (`60%` ODD-BASE ALL-`e` PERFECT-POWER EXCLUSION `2^S - 3^K ≠ n^e`, ZERO BAKER!)**:
For **EVERY `K ≥ 2`, `S ≥ 4`, `e ≥ 1`** (`3^K < 2^S`) and **EVERY odd base `n`** with
`n % 8 = 1 ∨ n % 8 = 3 ∨ n % 80 = 53 ∨ n % 80 = 71 ∨ n % 80 = 77 ∨ n % 80 = 79`
(**`24/40 = 60%` of ALL odd integers**, including ALL primes `p ≡ 53, 71, 79 (mod 80)` surviving mod-`24`!):
**`2 ^ S - 3 ^ K ≠ n ^ e`**! -/
theorem denom_ne_pow_all_e_mod80_sixty_pct_zero_baker {K S n e : ℕ} (hS : 4 ≤ S)
    (hlt : 3 ^ K < 2 ^ S) (_he : 1 ≤ e)
    (hn : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 80 = 53 ∨ n % 80 = 71 ∨ n % 80 = 77 ∨ n % 80 = 79) :
    2 ^ S - 3 ^ K ≠ n ^ e := by
  intro heq
  have h8d : 8 ∣ 2 ^ S := by
    calc 8 = 2 ^ 3 := by decide
      _ ∣ 2 ^ S := Nat.pow_dvd_pow 2 (by omega)
  have h80 := Nat.mod_eq_zero_of_dvd h8d
  have hsub : (2 ^ S - 3 ^ K) + 3 ^ K = 2 ^ S := Nat.sub_add_cancel (le_of_lt hlt)
  have hD8 : (2 ^ S - 3 ^ K) % 8 = 5 ∨ (2 ^ S - 3 ^ K) % 8 = 7 := by
    have hm := congrArg (· % 8) hsub
    rw [h80, Nat.add_mod, three_pow_mod_eight_w5] at hm
    split_ifs at hm <;> omega
  have hn_odd : n % 2 = 1 := by omega
  -- Even `e` ALWAYS gives `n^e % 8 = 1`, contradicting `D % 8 ∈ {5, 7}`!
  have he_odd : e % 2 = 1 := by
    by_contra h
    have h2 : e = 2 * (e / 2) := by omega
    have hsq : n ^ e = (n ^ (e / 2)) ^ 2 := by
      conv_lhs => rw [h2]
      rw [mul_comm, pow_mul]
    have hodd_q : n ^ (e / 2) % 2 = 1 := by rw [Nat.pow_mod, hn_odd, one_pow]; decide
    have hne8 : n ^ e % 8 = 1 := by
      rw [hsq, sq, Nat.mul_mod]
      have hcases : n ^ (e / 2) % 8 = 1 ∨ n ^ (e / 2) % 8 = 3 ∨
          n ^ (e / 2) % 8 = 5 ∨ n ^ (e / 2) % 8 = 7 := by omega
      rcases hcases with h1 | h3 | h5 | h7
      · rw [h1]
      · rw [h3]
      · rw [h5]
      · rw [h7]
    rw [heq] at hD8; omega
  rcases hn with h1 | h3 | h53 | h71 | h77 | h79
  · have : n ^ e % 8 = 1 := by rw [Nat.pow_mod, h1, one_pow]; decide
    rw [heq] at hD8; omega
  · have : n ^ e % 8 = 3 := by
      rw [Nat.pow_mod, h3, three_pow_mod_eight_w5]; simp [he_odd]
    rw [heq] at hD8; omega
  · -- `n % 80 = 53`: `53^4 % 80 = 1`, odd `e` ⇒ `n^e % 80 ∈ {53, 77}`!
    have hne80 : n ^ e % 80 = 53 ∨ n ^ e % 80 = 77 := by
      rw [Nat.pow_mod, h53, pow_mod_period_w5 (a := 53) (ord := 4) (m := 80) (by decide) (by decide)]
      have he4 : e % 4 = 1 ∨ e % 4 = 3 := by omega
      rcases he4 with h | h <;> rw [h] <;> decide
    have hkill := denom_mod80_coupling_w5 hS hlt
    rw [heq] at hkill; omega
  · -- `n % 80 = 71`: `71^2 % 80 = 1`, odd `e` ⇒ `n^e % 80 = 71`!
    have hne80 : n ^ e % 80 = 71 := by
      rw [Nat.pow_mod, h71, pow_mod_period_w5 (a := 71) (ord := 2) (m := 80) (by decide) (by decide), he_odd]
      decide
    have hkill := denom_mod80_coupling_w5 hS hlt
    rw [heq] at hkill; omega
  · -- `n % 80 = 77`: `77^4 % 80 = 1`, odd `e` ⇒ `n^e % 80 ∈ {77, 53}`!
    have hne80 : n ^ e % 80 = 77 ∨ n ^ e % 80 = 53 := by
      rw [Nat.pow_mod, h77, pow_mod_period_w5 (a := 77) (ord := 4) (m := 80) (by decide) (by decide)]
      have he4 : e % 4 = 1 ∨ e % 4 = 3 := by omega
      rcases he4 with h | h <;> rw [h] <;> decide
    have hkill := denom_mod80_coupling_w5 hS hlt
    rw [heq] at hkill; omega
  · -- `n % 80 = 79`: `79^2 % 80 = 1`, odd `e` ⇒ `n^e % 80 = 79`!
    have hne80 : n ^ e % 80 = 79 := by
      rw [Nat.pow_mod, h79, pow_mod_period_w5 (a := 79) (ord := 2) (m := 80) (by decide) (by decide), he_odd]
      decide
    have hkill := denom_mod80_coupling_w5 hS hlt
    rw [heq] at hkill; omega

/-- Helper loop for `(3^3, 73)` exponential-order coupling on odd powers of `61` mod `1971 = 27 * 73`. -/
private def checkSixtyOneLoop : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, cur =>
    let ok := (List.range 18).any (fun s0 =>
      ((cur % 27 == (2 ^ s0) % 27) &&
        !((List.range 12).any (fun k => (3 ^ k % 73) == (73 + (2 ^ s0 % 73) - cur % 73) % 73))))
    ok && checkSixtyOneLoop n ((cur * 3721) % 1971)

private lemma checkSixtyOneLoop_ok : checkSixtyOneLoop 18 61 = true := by decide

/-- **THEOREM 7 (DUAL `(3^3, 73)` COUPLING ALL-`e` EXCLUSION `2^S - 3^K ≠ 61^e` — SURVIVES BOTH MOD-`24` & MOD-`80`!)**:
For **EVERY `K ≥ 2`, `S ≥ 1`, `e ≥ 1`** with `3^K < 2^S`: **`2 ^ S - 3 ^ K ≠ 61 ^ e`**!
(Note `61 % 24 = 13` and `61 % 80 = 61`, surviving BOTH mod-`24` and mod-`80`, yet ALL `18` odd
powers of `61` mod `27 * 73 = 1971` are killed unconditionally by `(3^3, 73)` exponential-order coupling!) -/
theorem denom_ne_sixty_one_pow_all_e_zero_baker {K S e : ℕ} (hK : 2 ≤ K) (hS : 1 ≤ S)
    (hlt : 3 ^ K < 2 ^ S) (_he : 1 ≤ e) :
    2 ^ S - 3 ^ K ≠ 61 ^ e := by
  intro heq
  have hsub : 61 ^ e + 3 ^ K = 2 ^ S := by rw [← heq]; exact Nat.sub_add_cancel (le_of_lt hlt)
  -- Rule out `K = 2` in 1 line mod `5` (`61^e + 9 ≡ 1 + 4 = 0 mod 5`, impossible since `5 ∤ 2^S`!):
  by_cases hK2 : K = 2
  · subst hK2
    have h61_5 : 61 ^ e % 5 = 1 := by rw [Nat.pow_mod]; norm_num
    have h2S_5 : 2 ^ S % 5 = 0 := by
      have hm := congrArg (· % 5) hsub
      rw [Nat.add_mod, h61_5] at hm; norm_num at hm; exact hm.symm
    have h2per := pow_mod_period_w5 (a := 2) (ord := 4) (m := 5) (by decide) (by decide) S
    rw [h2S_5] at h2per
    have hs4 : S % 4 < 4 := Nat.mod_lt S (by decide)
    set rs := S % 4
    interval_cases rs <;> norm_num at h2per
  · have hK3 : 3 ≤ K := by omega
    have hS4 : 4 ≤ S := by
      by_contra hlt4
      have h1 : 2 ^ S ≤ 8 := by
        calc 2 ^ S ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
          _ = 8 := by decide
      have h2 : 27 ≤ 3 ^ K := by
        calc 27 = 3 ^ 3 := by decide
          _ ≤ 3 ^ K := Nat.pow_le_pow_right (by decide) hK3
      omega
    -- Even `e` dies mod `8` (`61^e % 8 = 1` vs `D % 8 ∈ {5, 7}`):
    have he_odd : e % 2 = 1 := by
      by_contra h
      have h8d : 8 ∣ 2 ^ S := by
        calc 8 = 2 ^ 3 := by decide
          _ ∣ 2 ^ S := Nat.pow_dvd_pow 2 (by omega)
      have h80 := Nat.mod_eq_zero_of_dvd h8d
      have h2 : e = 2 * (e / 2) := by omega
      have h61sq : 61 ^ e % 8 = 1 := by
        conv_lhs => rw [h2, pow_mul]
        rw [Nat.pow_mod]; norm_num
      have hm8 := congrArg (· % 8) hsub
      rw [h80, Nat.add_mod, h61sq, three_pow_mod_eight_w5] at hm8
      split_ifs at hm8
    -- Write `e = 2 * j + 1`, reduce `j % 18` since `61^36 % 1971 = 1` (`3721^18 % 1971 = 1`!):
    have hper18 : 61 ^ e % 1971 = (61 * 3721 ^ ((e / 2) % 18)) % 1971 := by
      have he_eq : e = 1 + 2 * (e / 2) := by omega
      have h3721_18 : 3721 ^ 18 % 1971 = 1 := by decide
      have hpow : 61 ^ e = 61 * 3721 ^ (e / 2) := by
        conv_lhs => rw [he_eq, pow_add, pow_one, pow_mul]
        norm_num
      rw [hpow, Nat.mul_mod, pow_mod_period_w5 (a := 3721) (ord := 18) (m := 1971) (by decide) h3721_18,
          ← Nat.mul_mod]
    -- Extract the certified `(s₀, ¬isPow3_73)` witness from `checkSixtyOneLoop_ok`!
    set idx := (e / 2) % 18
    have hidx_lt : idx < 18 := Nat.mod_lt _ (by decide)
    have hloop_sound : ∀ n cur j, j < n →
        checkSixtyOneLoop n cur = true →
        ∃ s₀ < 18, ((cur * 3721 ^ j) % 1971) % 27 = 2 ^ s₀ % 27 ∧
          ∀ k < 12, 3 ^ k % 73 ≠ (73 + 2 ^ s₀ % 73 - ((cur * 3721 ^ j) % 1971) % 73) % 73 := by
      intro n
      induction n with
      | zero => intro _ _ hj; omega
      | succ n ih =>
        intro cur j hj hok
        unfold checkSixtyOneLoop at hok
        simp only [Bool.and_eq_true] at hok
        cases j with
        | zero =>
          simp only [pow_zero, mul_one]
          have h1 := List.any_eq_true.mp hok.1
          rcases h1 with ⟨s₀, hs₀_mem, hs₀_cond⟩
          have hs₀_lt : s₀ < 18 := List.mem_range.mp hs₀_mem
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hs₀_cond
          refine ⟨s₀, hs₀_lt, ?_, ?_⟩
          · have h27 : 27 ∣ 1971 := by decide
            rw [Nat.mod_mod_of_dvd cur h27]; exact hs₀_cond.1
          · intro k hk12 hk_eq
            have h73 : 73 ∣ 1971 := by decide
            rw [Nat.mod_mod_of_dvd cur h73] at hk_eq
            have htrue : (List.range 12).any (fun k => 3 ^ k % 73 == (73 + 2 ^ s₀ % 73 - cur % 73) % 73) = true := by
              rw [List.any_eq_true]
              exact ⟨k, List.mem_range.mpr hk12, beq_iff_eq.mpr hk_eq⟩
            rw [hs₀_cond.2] at htrue; cases htrue
        | succ j =>
          have hrec := ih ((cur * 3721) % 1971) j (by omega) hok.2
          have hmod_eq : ((cur * 3721) % 1971 * 3721 ^ j) % 1971 = (cur * 3721 ^ (j + 1)) % 1971 := by
            rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, mul_assoc, ← pow_succ']
          rwa [hmod_eq] at hrec
    obtain ⟨s₀, hs₀_lt, h27_eq, h73_ne⟩ :=
      hloop_sound 18 61 idx hidx_lt checkSixtyOneLoop_ok
    rw [← hper18] at h27_eq h73_ne
    have h27d : 27 ∣ 1971 := by decide
    have h73d : 73 ∣ 1971 := by decide
    rw [Nat.mod_mod_of_dvd _ h27d] at h27_eq
    rw [Nat.mod_mod_of_dvd _ h73d] at h73_ne
    -- Now apply `(3^3, 73)` exponential-order coupling: `2^S ≡ 61^e ≡ 2^s₀ (mod 27) ⇒ 18 ∣ |S - s₀| ⇒ 2^S ≡ 2^s₀ (mod 73)`!
    have h3K_27 : 3 ^ K % 27 = 0 := by
      exact Nat.mod_eq_zero_of_dvd (by
        calc 27 = 3 ^ 3 := by decide
          _ ∣ 3 ^ K := Nat.pow_dvd_pow 3 hK3)
    have h2S_27 : 2 ^ S % 27 = 2 ^ s₀ % 27 := by
      have hm := congrArg (· % 27) hsub
      rw [Nat.add_mod, h3K_27, add_zero, Nat.mod_mod, h27_eq] at hm
      exact hm.symm
    have h2S_73 : 2 ^ S % 73 = 2 ^ s₀ % 73 := by
      have hS_mod18 : S % 18 = s₀ % 18 := by
        by_cases hle : s₀ ≤ S
        · have hsub2 : 27 ∣ 2 ^ S - 2 ^ s₀ := by
            have hle2 : 2 ^ s₀ ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) hle
            have hme : (2 ^ S - 2 ^ s₀) + 2 ^ s₀ ≡ 0 + 2 ^ s₀ [MOD 27] := by
              rw [Nat.sub_add_cancel hle2, zero_add]; exact h2S_27
            exact Nat.dvd_of_mod_eq_zero (Nat.ModEq.add_right_cancel' (2 ^ s₀) hme)
          have hfac : 2 ^ S - 2 ^ s₀ = 2 ^ s₀ * (2 ^ (S - s₀) - 1) := by
            have h1 : 1 ≤ 2 ^ (S - s₀) := Nat.one_le_pow _ _ (by decide)
            have h2 : 2 ^ s₀ ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) hle
            have h3 : (2 : ℤ) ^ S = (2 : ℤ) ^ s₀ * (2 : ℤ) ^ (S - s₀) := by rw [← pow_add, Nat.add_sub_of_le hle]
            zify [h1, h2]; rw [h3]; ring
          rw [hfac] at hsub2
          have hcop : Nat.Coprime 27 (2 ^ s₀) := (by decide : Nat.Coprime 27 2).pow_right s₀
          have hdvd1 : 3 ^ 3 ∣ 2 ^ (S - s₀) - 1 := hcop.dvd_of_dvd_mul_left hsub2
          obtain ⟨r, hr⟩ := three_pow_dvd_two_pow_sub_one_ord_w5 (A := 3) (by decide) hdvd1
          have hSeq : S = s₀ + 18 * r := by omega
          rw [hSeq, Nat.add_mul_mod_self_left]
        · have hle' : S ≤ s₀ := by omega
          have hsub2 : 27 ∣ 2 ^ s₀ - 2 ^ S := by
            have hle2 : 2 ^ S ≤ 2 ^ s₀ := Nat.pow_le_pow_right (by decide) hle'
            have hme : (2 ^ s₀ - 2 ^ S) + 2 ^ S ≡ 0 + 2 ^ S [MOD 27] := by
              rw [Nat.sub_add_cancel hle2, zero_add]; exact h2S_27.symm
            exact Nat.dvd_of_mod_eq_zero (Nat.ModEq.add_right_cancel' (2 ^ S) hme)
          have hfac : 2 ^ s₀ - 2 ^ S = 2 ^ S * (2 ^ (s₀ - S) - 1) := by
            have h1 : 1 ≤ 2 ^ (s₀ - S) := Nat.one_le_pow _ _ (by decide)
            have h2 : 2 ^ S ≤ 2 ^ s₀ := Nat.pow_le_pow_right (by decide) hle'
            have h3 : (2 : ℤ) ^ s₀ = (2 : ℤ) ^ S * (2 : ℤ) ^ (s₀ - S) := by rw [← pow_add, Nat.add_sub_of_le hle']
            zify [h1, h2]; rw [h3]; ring
          rw [hfac] at hsub2
          have hcop : Nat.Coprime 27 (2 ^ S) := (by decide : Nat.Coprime 27 2).pow_right S
          have hdvd1 : 3 ^ 3 ∣ 2 ^ (s₀ - S) - 1 := hcop.dvd_of_dvd_mul_left hsub2
          obtain ⟨r, hr⟩ := three_pow_dvd_two_pow_sub_one_ord_w5 (A := 3) (by decide) hdvd1
          have hs0eq : s₀ = S + 18 * r := by omega
          rw [hs0eq, Nat.add_mul_mod_self_left]
      rw [pow_mod_period_w5 (a := 2) (ord := 18) (m := 73) (by decide) (by decide) S,
          pow_mod_period_w5 (a := 2) (ord := 18) (m := 73) (by decide) (by decide) s₀, hS_mod18]
    -- Now `3^K % 73 = (73 + 2^s₀ % 73 - 61^e % 73) % 73`, contradicting `h73_ne (K % 12)`!
    have h3K_73 : 3 ^ (K % 12) % 73 = (73 + 2 ^ s₀ % 73 - 61 ^ e % 73) % 73 := by
      have hper3 := pow_mod_period_w5 (a := 3) (ord := 12) (m := 73) (by decide) (by decide) K
      rw [← hper3]
      have hm73 := congrArg (· % 73) hsub
      rw [h2S_73, Nat.add_mod] at hm73
      have h1 : 61 ^ e % 73 < 73 := Nat.mod_lt _ (by decide)
      have h2 : 3 ^ K % 73 < 73 := Nat.mod_lt _ (by decide)
      have h3 : 2 ^ s₀ % 73 < 73 := Nat.mod_lt _ (by decide)
      omega
    exact h73_ne (K % 12) (Nat.mod_lt K (by decide)) h3K_73

end ExponentialCouplingPowerExclusion

/-! ## §4. Double Brutal Falsification Contrast (`3x - 1` & Positive `ℤ_{(2)}` Rational Cycles) & Wave 5 Master -/

section Wave5DoubleFalsificationAndMaster

/-- Explicit positive `ℤ_{(2)}` rational `m = 3` cascade (`a_1 = a_2 = 1, d_0 = d_1 = d_2 = 1`)
falsifying Corollary 2C (`4^m - 3^m` prime at `m = 3`) over `ℤ_{(2)}`. -/
structure RatThreeCascade (a₀ : ℕ) where
  w₀ : ℚ
  w₁ : ℚ
  w₂ : ℚ
  x₀ : ℚ
  x₁ : ℚ
  x₂ : ℚ
  hx0_pos : 0 < x₀
  hx1_pos : 0 < x₁
  hx2_pos : 0 < x₂
  hden0_odd : x₀.den % 2 = 1
  hden1_odd : x₁.den % 2 = 1
  hden2_odd : x₂.den % 2 = 1
  hx0_def : x₀ = w₀ * (2 : ℚ) ^ a₀ - 1
  hx1_def : x₁ = w₁ * 2 - 1
  hx2_def : x₂ = w₂ * 2 - 1
  hstep0 : w₀ * (3 : ℚ) ^ a₀ - 1 = 2 * x₁
  hstep1 : w₁ * 3 - 1 = 2 * x₂
  hstep2 : w₂ * 3 - 1 = 2 * x₀

/-- Explicit positive `ℤ_{(2)}` rational collapsed `2`-circuit (`a_1 = 1, d_0 = k, d_1 = 2`)
falsifying Theorem 4 (Thabit primes `3 * 2^k - 1`) over `ℤ_{(2)}`. -/
structure RatThabitTwoCircuit (k a₀ : ℕ) where
  w₀ : ℚ
  w₁ : ℚ
  x₀ : ℚ
  x₁ : ℚ
  hx0_pos : 0 < x₀
  hx1_pos : 0 < x₁
  hden0_odd : x₀.den % 2 = 1
  hden1_odd : x₁.den % 2 = 1
  hx0_def : x₀ = w₀ * (2 : ℚ) ^ a₀ - 1
  hx1_def : x₁ = w₁ * 2 - 1
  hstep0 : w₀ * (3 : ℚ) ^ a₀ - 1 = (2 : ℚ) ^ k * x₁
  hstep1 : w₁ * 3 - 1 = 4 * x₀

/-- **THEOREM 8 (DOUBLE BRUTAL FALSIFICATION CONTRAST — `3x - 1` & POSITIVE `ℤ_{(2)}` RATIONAL CYCLES)**:
Certifies that EVERY Wave 5 obstruction genuinely requires BOTH `3x + 1` sign structure AND `ℤ`-integrality:
1. **Positive `ℤ_{(2)}` `m = 3` Cascade Witness (`4^3 - 3^3 = 37` PRIME!)**: `{101/47, 143/47, 119/47}`
   (`w_0 = 37/47`, `w_0 * 3^2 - 3 = 64 * (3/47)` with `2^6 = 2^{2*3}`), falsifying Corollary 2C over `ℤ_{(2)}`!
2. **Positive `ℤ_{(2)}` Thabit-Prime `d_1 = 2` Witnesses (`k = 1: 5` prime; `k = 3: 23` prime)**:
   `{7/23, 11/23}` and `{19/119, 11/119}`, falsifying Theorem 4 over `ℤ_{(2)}`!
3. **`3x - 1` Denominator Power Contrast**: `3^2 - 2^3 = 1 = 1^1`, `3^4 - 2^5 = 49 = 7^2`,
   `3^4 - 2^2 = 77 = 77^1` (`77 % 80 = 77`), `3^4 - 2^1 = 79 = 79^1` (`79 % 80 = 79`), AND
   `3^7 - 2^11 = 139` (`D_- = 139` of `{17..91}` with `139 % 8 = 3`), falsifying Theorem 6 under `3x - 1`!
4. **`3x - 1` `{17..91}` `2`-Circuit Cascade Contrast**: `w_0 = 1, a_0 = 4, d_0 = 1, a_1 = 3 ≠ 1`,
   violating the `3x + 1` `d_0 = 1 ⇒ a_1 = 1` cascade lock! -/
theorem wave5_double_falsification_witnesses :
    (∃ r : RatThreeCascade 2,
      r.x₀ = 101 / 47 ∧ r.x₁ = 143 / 47 ∧ r.x₂ = 119 / 47 ∧
      r.w₀ * 9 - 3 = 64 * (3 / 47 : ℚ) ∧ Nat.Prime (4 ^ 3 - 3 ^ 3)) ∧
    (∃ r : RatThabitTwoCircuit 1 1,
      r.x₀ = 7 / 23 ∧ r.x₁ = 11 / 23 ∧ Nat.Prime (3 * 2 ^ 1 - 1)) ∧
    (∃ r : RatThabitTwoCircuit 3 1,
      r.x₀ = 19 / 119 ∧ r.x₁ = 11 / 119 ∧ Nat.Prime (3 * 2 ^ 3 - 1)) ∧
    (3 ^ 2 - 2 ^ 3 = 1 ^ 1 ∧ 3 ^ 4 - 2 ^ 5 = 7 ^ 2 ∧
     3 ^ 4 - 2 ^ 2 = 77 ^ 1 ∧ 77 % 80 = 77 ∧
     3 ^ 4 - 2 ^ 1 = 79 ^ 1 ∧ 79 % 80 = 79 ∧
     3 ^ 7 - 2 ^ 11 = 139 ∧ 139 % 8 = 3) ∧
    (∃ c : CascadeMCircuitNeg 2,
      c.w ⟨0, by decide⟩ = 1 ∧ c.a ⟨0, by decide⟩ = 4 ∧
      c.d ⟨0, by decide⟩ = 1 ∧ c.a ⟨1, by decide⟩ = 3) := by
  refine ⟨?_, ?_, ?_, by decide, ?_⟩
  · refine ⟨⟨37 / 47, 95 / 47, 83 / 47, 101 / 47, 143 / 47, 119 / 47,
      by norm_num, by norm_num, by norm_num,
      by rw [show (101 / 47 : ℚ) = mkRat 101 47 by norm_num]; decide,
      by rw [show (143 / 47 : ℚ) = mkRat 143 47 by norm_num]; decide,
      by rw [show (119 / 47 : ℚ) = mkRat 119 47 by norm_num]; decide,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
      rfl, rfl, rfl, by norm_num, by decide⟩
  · refine ⟨⟨15 / 23, 17 / 23, 7 / 23, 11 / 23,
      by norm_num, by norm_num,
      by rw [show (7 / 23 : ℚ) = mkRat 7 23 by norm_num]; decide,
      by rw [show (11 / 23 : ℚ) = mkRat 11 23 by norm_num]; decide,
      by norm_num, by norm_num, by norm_num, by norm_num⟩, rfl, rfl, by decide⟩
  · refine ⟨⟨69 / 119, 65 / 119, 19 / 119, 11 / 119,
      by norm_num, by norm_num,
      by rw [show (19 / 119 : ℚ) = mkRat 19 119 by norm_num]; decide,
      by rw [show (11 / 119 : ℚ) = mkRat 11 119 by norm_num]; decide,
      by norm_num, by norm_num, by norm_num, by norm_num⟩, rfl, rfl, by decide⟩
  · let c2 : CascadeMCircuitNeg 2 :=
      { hm := by decide
        a := fun i => if i.1 = 0 then 4 else 3
        d := fun i => if i.1 = 0 then 1 else 3
        w := fun i => if i.1 = 0 then 1 else 5
        ha_pos := fun i => by fin_cases i <;> decide
        hd_pos := fun i => by fin_cases i <;> decide
        hw_odd := fun i => by fin_cases i <;> decide
        hstep := fun i => by fin_cases i <;> decide }
    exact ⟨c2, by decide, by decide, by decide, by decide⟩

/-- **PHASE 25 PILLAR 2 WAVE 5 MASTER CAPSTONE**:
Unifies ALL pure-theory ALL-`m` / ALL-`K` results of Wave 5 (ZERO Baker, ZERO sieves, ZERO `K_max`):
1. ALL-`m` (`m ≥ 2`) general `m`-circuit `(m - 1)`-fold cascade Mersenne exponential gap & `mod 2^(2m)` trivialization;
2. ALL-`m` Prime-`(4^m - 3^m)` general `m`-circuit classification (`{1}` ONLY) & `mod 2^(2m + 1)` unconditional trivialization;
3. ALL-`k` Thabit-prime `3 * 2^k - 1` general `2`-circuit exclusion (`d_1 = 2`);
4. `w_0 = 3^{c_0}` even-exponent `2`-circuit kills (exact mod-`8` lifting + `71.875%` combined density);
5. `60%` odd-base ALL-`e` perfect-power exclusion `2^S - 3^K ≠ n^e` & dual `(3^3, 73)` `2^S - 3^K ≠ 61^e` ALL-`e`;
6. Complete double brutal falsification contrast (`3x - 1` & positive `ℤ_{(2)}` rational cycles). -/
theorem phase25_pillar2_wave5_all_m_cascade_two_adic_tower_and_power_exclusion_master :
    (∀ {m : ℕ} (hm2 : 2 ≤ m) (c : CascadeMCircuitPos m),
      c.w ⟨0, c.hm⟩ = 1 → (3 ^ c.a ⟨0, c.hm⟩) % 2 ^ (2 * m - 1) = 3 →
      (∀ i : Fin m, c.a i = 1 ∧ c.d i = 1 ∧ c.w i = 1) ∨
      (2 ^ (2 * m - 3) + 1 ≤ c.a ⟨0, c.hm⟩ ∧ 2 ≤ c.d ⟨m - 1, by omega⟩ ∧
        2 ^ (2 * m - 1) + 7 < 7 * c.d ⟨m - 1, by omega⟩ + 3 * m)) ∧
    (∀ {m : ℕ}, 2 ≤ m → Nat.Prime (4 ^ m - 3 ^ m) →
      ∀ (c : CascadeMCircuitPos m), (c.w ⟨0, c.hm⟩ * 3 ^ c.a ⟨0, c.hm⟩) % 2 ^ (2 * m) = 3 →
      ∀ i : Fin m, c.a i = 1 ∧ c.d i = 1 ∧ c.w i = 1) ∧
    (∀ {m : ℕ}, 2 ≤ m →
      ∀ (c : CascadeMCircuitPos m), (c.w ⟨0, c.hm⟩ * 3 ^ c.a ⟨0, c.hm⟩) % 2 ^ (2 * m + 1) = 3 →
      ∀ i : Fin m, c.a i = 1 ∧ c.d i = 1 ∧ c.w i = 1) ∧
    (∀ (c : CascadeMCircuitPos 2) {k : ℕ}, 1 ≤ k → Nat.Prime (3 * 2 ^ k - 1) →
      (c.w ⟨0, by decide⟩ * 3 ^ c.a ⟨0, by decide⟩) % 2 ^ (k + 4) = 13 * 2 ^ k + 1 → False) ∧
    (∀ {K S n e : ℕ}, 4 ≤ S → 3 ^ K < 2 ^ S → 1 ≤ e →
      (n % 8 = 1 ∨ n % 8 = 3 ∨ n % 80 = 53 ∨ n % 80 = 71 ∨ n % 80 = 77 ∨ n % 80 = 79) →
      2 ^ S - 3 ^ K ≠ n ^ e) ∧
    (∀ {K S e : ℕ}, 2 ≤ K → 1 ≤ S → 3 ^ K < 2 ^ S → 1 ≤ e → 2 ^ S - 3 ^ K ≠ 61 ^ e) ∧
    ((∃ r : RatThreeCascade 2,
        r.x₀ = 101 / 47 ∧ r.x₁ = 143 / 47 ∧ r.x₂ = 119 / 47 ∧
        r.w₀ * 9 - 3 = 64 * (3 / 47 : ℚ) ∧ Nat.Prime (4 ^ 3 - 3 ^ 3)) ∧
     (∃ r : RatThabitTwoCircuit 1 1,
        r.x₀ = 7 / 23 ∧ r.x₁ = 11 / 23 ∧ Nat.Prime (3 * 2 ^ 1 - 1)) ∧
     (∃ r : RatThabitTwoCircuit 3 1,
        r.x₀ = 19 / 119 ∧ r.x₁ = 11 / 119 ∧ Nat.Prime (3 * 2 ^ 3 - 1)) ∧
     (3 ^ 2 - 2 ^ 3 = 1 ^ 1 ∧ 3 ^ 4 - 2 ^ 5 = 7 ^ 2 ∧
      3 ^ 4 - 2 ^ 2 = 77 ^ 1 ∧ 77 % 80 = 77 ∧
      3 ^ 4 - 2 ^ 1 = 79 ^ 1 ∧ 79 % 80 = 79 ∧
      3 ^ 7 - 2 ^ 11 = 139 ∧ 139 % 8 = 3) ∧
     (∃ c : CascadeMCircuitNeg 2,
        c.w ⟨0, by decide⟩ = 1 ∧ c.a ⟨0, by decide⟩ = 4 ∧
        c.d ⟨0, by decide⟩ = 1 ∧ c.a ⟨1, by decide⟩ = 3)) :=
  ⟨fun hm2 c hw0 hcoll => all_m_circuit_cascade_mersenne_exponential_gap_and_trivialization hm2 c hw0 hcoll,
   fun hm2 hpr c hcoll => all_m_circuit_cascade_prime_four_pow_sub_three_pow_classification hm2 hpr c hcoll,
   fun hm2 c hcoll => all_m_circuit_cascade_mod_two_pow_2m_plus_one_trivial hm2 c hcoll,
   fun c {_} hk hpr hcoll => two_circuit_d1_two_thabit_prime_empty c hk hpr hcoll,
   fun hS hlt he hn => denom_ne_pow_all_e_mod80_sixty_pct_zero_baker hS hlt he hn,
   fun hK hS hlt he => denom_ne_sixty_one_pow_all_e_zero_baker hK hS hlt he,
   wave5_double_falsification_witnesses⟩

end Wave5DoubleFalsificationAndMaster

end AllMCircuitCascadeTwoAdicTowerThabitAndPowerExclusionAllKZeroPNT

end
