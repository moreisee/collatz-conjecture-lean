module

public import Collatz.FiveAndSevenXOneTwoAndThreeCycles
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify

/-!
# Phase 25 Pillar 2 Wave 4: Complete ALL-`m`, ALL-`K`, ALL-`a` `m_0 = 3^a` Constant-Prefix `m`-Circuit Classification, `100%` Mersenne-Valley `2`-Circuit Theorem, & Universal `50%`-Density `k ≥ 1` General `2`-Circuit Collapse with Quadratic-Reciprocity / Fermat Obstructions

Pure-theory ALL-`K` / ALL-`m` global no-cycle mechanisms for `3x + 1` depending **ONLY on committed
`HEAD == 92723d5`**, with **ZERO** `K_max` / `m_max` sieves, **ZERO** Baker/Rhin/PNT/Mihăilescu
hypotheses, and **ZERO** compiler overrides. Every theorem is paired with explicit brutal
falsification witnesses in `3x - 1` (`{5, 7}`, `{17..91}`) and positive `ℤ_{(2)}` rational cycles:

1. **§1. Complete ALL-`m`, ALL-`K`, ALL-`a` Constant-Prefix `m`-Circuit Rigidity**:
   - **`m_circuit_no_valley_divisible_by_three`**: Universal mod-`3` lock `(c.w i * 2^(c.a i)) % 3 ≠ 1`
     on EVERY valley of EVERY general `m`-circuit (`∀ m ≥ 1, ∀ K ≥ 1`).
   - **`const_prefix_m_circuit_three_free_mod8_five_seven_empty` (`[IU2A]`)**: For EVERY `m ≥ 1`,
     `a ≥ 0`, and odd `u` with `u % 8 ∈ {5, 7}` (`50%` of ALL odd `m_0 = 3^a * u`, including ALL
     multiples of `3`!), ZERO constant-prefix `m`-circuits of `3x + 1` exist.
   - **`const_prefix_m_circuit_three_pow_classification_all_m_all_K`**: For EVERY `m ≥ 1`, EVERY
     `a ≥ 0`, and EVERY constant-prefix `m`-circuit `c` with `∀ i, c.w i = 3^a`, **`a = 0`** and
     **`∀ i, c.a i = 1 ∧ c.d i = 1`** (`{1}` ONLY!).
     * Kills ALL `a ≥ 1` (`m_0 = 3, 9, 27, ...`) and ALL nontrivial Mersenne-valley `m`-circuits
       (`a = 0`, `x_i = 2^{a_i} - 1` for all `i`) across EVERY `m ≥ 1` and EVERY `K ≥ 1`, using a
       brand-new pure-`ℕ` **`4 * c.a i > 7 * c.d i`** local-excess contradiction against the
       universal `2048 < 2187` ceiling `4 * ∑ a_i < 7 * ∑ d_i`!

2. **§2. `100%` Mersenne-Valley General `2`-Circuit Classification (Upgrading `[IV2]` from `75%` to `100%`)**:
   - **`general_two_circuit_single_mersenne_valley_classification_100pct`**: For EVERY general
     `2`-circuit `c` of `3x + 1` (ZERO constant-prefix assumption — `w_1, a_0, a_1, d_0, d_1`
     completely unbounded!) containing EVEN ONE Mersenne valley `c.w 0 = 1` (`x_0 = 2^{a_0} - 1`),
     **`c = {1}`** (`a_0 = a_1 = d_0 = d_1 = w_1 = 1`)!
     * Even `a_0` (`50%`) dies in 1 line by `3 ∣ (2^{a_0} - 1)`; odd `a_0` (`50%`) forces `d_0 = 1`,
       `a_1 = 1`, and collapses via pure-`ℕ` `p = 2` LTE `2^{d_1} ≤ a_0 + 1 < 2(d_1 + 1)`.

3. **§3. `[IV2]` Universal `50%`-Density `k ≥ 1` General `2`-Circuit Collapse Engine & Prime-RHS Exclusion**:
   - **`universal_k_collapse_general_two_circuit`**: For EVERY `k ≥ 1`, whenever a general
     `2`-circuit satisfies `w_0 * 3^{a_0} ≡ 2^k + 1 (mod 2^{k+2})` (union density `∑ 2^{-(k+1)} = 50%`),
     **`d_0 = k`** and **`a_1 = 1`** are forced automatically, collapsing the entire `2`-circuit to
     `w_0 * (2^{a_0 + d_1 + k + 1} - 3^{a_0 + 1}) = M_{k, d_1} := 2^{d_1 + k + 1} + 2^k - 3`
     together with the universal mod-`3` lock `(2^{d_1 + 1} * (w_0 * 2^{a_0} - 1)) % 3 = 1`.
   - **`universal_prime_rhs_collapsed_two_circuit_classification`**: Whenever `M_{k, d_1}` is prime
     (for ANY `k ≥ 1, d_1 ≥ 1`: ALL Mersenne primes at `k = 1`, ALL Fermat primes at `k = 2`, ALL
     `2^{d_1 + k + 1} + 2^k - 3` primes for `k ≥ 3`!), `c = {1}` ONLY (`k = 1, M_{1,1} = 7`).
   - **`k_one_collapsed_two_circuit_mersenne_prime_pow_classification`**: Extends `k = 1` to ALL
     prime powers `2^{d_1 + 2} - 1 = p^e` (`∀ e ≥ 1`, ZERO Catalan/Mihăilescu!).

4. **§4. Quadratic-Reciprocity & Fermat-Order Obstructions for `k = 1` and `k = 2` Collapsed `2`-Circuits**:
   - **`k_one_collapsed_two_circuit_fermat_pow_two_drop_empty`**: For EVERY `t ≥ 2` (`d_1 + 2 = 2^t`,
     i.e., `d_1 ∈ {2, 6, 14, 30, ...}`), ZERO `k = 1` collapsed `2`-circuits exist (ALL `a_0, w_0, w_1`).
   - **`k_one_collapsed_two_circuit_odd_even_drop_qr_dichotomy`**: At `k = 1`, every odd `d_1 ≥ 1`
     forces `a_0 % 2 = 1 ∧ w_0 % 24 = 1` (by Quadratic Reciprocity `(2/p) = +1`, killing `91.7%` of
     odd `w_0` & `50%` of `a_0`), while every even `d_1 ≥ 2` forces `3 ∣ w_0`.
   - **`k_two_collapsed_two_circuit_seventy_five_pct_drop_kill_and_mod120_lock`**: At `k = 2`
     (`M_{2, d_1} = 2^{d_1 + 3} + 1`):
     * ALL even `d_1` (`50%`) are **IMPOSSIBLE** (by Quadratic Reciprocity `(-2/p) = +1 ⇒ D % 8 ∈ {1, 3}`);
     * ALL `d_1 % 4 = 1` (`25%`, incl. ALL Fermat numbers `F_t = 2^{2^t} + 1`, prime OR composite!)
       are **IMPOSSIBLE** (`orderOf (2^m : ZMod p) = 8 ⇒ D % 8 = 1`);
     * Remaining `d_1 % 4 = 3` (`25%`) forces **`a_0 % 2 = 0 ∧ D % 8 = 5 ∧ ¬(5 ∣ D) ∧ w_0 % 120 = 5`**
       (`98.33%` of odd `w_0` killed even on the surviving `25%` — combined `99.58%` kill!).

5. **§5. Double Brutal Falsification Contrast (`3x - 1` & Positive `ℤ_{(2)}` Rational Cycles)**:
   - **`wave4_double_falsification_witnesses`**: Explicitly constructs `3x - 1`'s `{5, 7}` (nontrivial
     `m_0 = 3^0 = 1` constant-prefix `1`-circuit), `{17..91}` (nontrivial `w_0 = 1` `2`-circuit with
     `w_1 = 5, d_1 = 3 > 2`), AND three positive `ℤ_{(2)}` rational collapsed `2`-circuits
     (`{7/23, 11/23}` at `k = 1, d_1 + 2 = 2^2`; `{11/23, 7/23}` at `k = 2, d_1 = 1, M = 17` prime;
     `{19/55, 7/55}` at `k = 3, d_1 = 1, M = 37` prime), certifying every obstruction genuinely uses
     BOTH `3x + 1` sign structure AND `ℤ`-integrality!
-/

@[expose] public section

namespace ThreePowConstPrefixMCircuitsAndGeneralTwoCircuitCollapseAllKZeroPNT

open FiveAndSevenXOneTwoAndThreeCycles

/-! ## §0. General `m`-Circuit Structures, Pure-`ℕ` `p = 2, 3` LTE, & Universal `4 ∑ a_i < 7 ∑ d_i` Ceiling -/

section GeneralMCircuitAndLteFoundations

/-- A positive `m`-circuit of `3x + 1` in canonical odd-valley coordinates `y_i = 2^{a_i} w_i - 1`
(with `a_i ≥ 1` consecutive `v = 1` odd steps, `d_i ≥ 1` extra halvings `b_i = d_i + 1 ≥ 2`, and
completely arbitrary odd valley prefixes `w_i ≥ 1` — ZERO constant-prefix assumption!). -/
structure GeneralMCircuitPos (m : ℕ) where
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
structure GeneralMCircuitNeg (m : ℕ) where
  hm : 0 < m
  a : Fin m → ℕ
  d : Fin m → ℕ
  w : Fin m → ℕ
  ha_pos : ∀ i, 1 ≤ a i
  hd_pos : ∀ i, 1 ≤ d i
  hw_odd : ∀ i, w i % 2 = 1
  hstep : ∀ i : Fin m,
    w i * 3 ^ a i + 1 = 2 ^ d i * (w (nextIdx hm i) * 2 ^ a (nextIdx hm i) + 1)

private def prevIdx {m : ℕ} (hm : 0 < m) (i : Fin m) : Fin m :=
  ⟨(i.1 + m - 1) % m, Nat.mod_lt _ hm⟩

private lemma nextIdx_prevIdx {m : ℕ} (hm : 0 < m) (i : Fin m) :
    nextIdx hm (prevIdx hm i) = i := by
  ext
  simp only [nextIdx, prevIdx]
  have h1 : (i.1 + m - 1) % m + 1 ≡ (i.1 + m - 1) + 1 [MOD m] :=
    Nat.ModEq.add_right 1 (Nat.mod_modEq _ m)
  have h2 : (i.1 + m - 1) + 1 = i.1 + m := by omega
  rw [Nat.ModEq] at h1
  rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]

private lemma nextIdx_bijective_w4 {m : ℕ} (hm : 0 < m) : Function.Bijective (nextIdx hm) := by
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
    exact ⟨prevIdx hm i, nextIdx_prevIdx hm i⟩

private lemma three_pow_mod_four_w4 (n : ℕ) : 3 ^ n % 4 = if n % 2 = 0 then 1 else 3 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Nat.mul_mod, ih]; split_ifs <;> omega

private lemma three_pow_mod_eight_w4 (n : ℕ) : 3 ^ n % 8 = if n % 2 = 0 then 1 else 3 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Nat.mul_mod, ih]; split_ifs <;> omega

private lemma two_pow_mod_three_w4 (n : ℕ) : 2 ^ n % 3 = if n % 2 = 0 then 1 else 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Nat.mul_mod, ih]; split_ifs <;> omega

private lemma four_pow_mod_five_w4 (n : ℕ) : 4 ^ n % 5 = if n % 2 = 0 then 1 else 4 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Nat.mul_mod, ih]; split_ifs <;> omega

private lemma nine_pow_mod_five_w4 (n : ℕ) : 9 ^ n % 5 = if n % 2 = 0 then 1 else 4 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Nat.mul_mod, ih]; split_ifs <;> omega

private lemma two_pow_mul_odd_eq {e1 e2 u1 u2 : ℕ}
    (hu1 : u1 % 2 = 1) (hu2 : u2 % 2 = 1) (heq : 2 ^ e1 * u1 = 2 ^ e2 * u2) :
    e1 = e2 ∧ u1 = u2 := by
  have he : e1 = e2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsub : 2 ^ e2 = 2 ^ e1 * 2 ^ (e2 - e1) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
      rw [hsub, mul_assoc] at heq
      have hpos : 0 < 2 ^ e1 := Nat.one_le_pow _ _ (by decide)
      have hu : u1 = 2 ^ (e2 - e1) * u2 := Nat.eq_of_mul_eq_mul_left hpos heq
      have h2d : 2 ∣ 2 ^ (e2 - e1) := by
        have h1 : 1 ≤ e2 - e1 := by omega
        calc 2 = 2 ^ 1 := by decide
          _ ∣ 2 ^ (e2 - e1) := Nat.pow_dvd_pow 2 h1
      have : u1 % 2 = 0 := by rw [hu]; exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h2d u2)
      omega
    · have hsub : 2 ^ e1 = 2 ^ e2 * 2 ^ (e1 - e2) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]
      rw [hsub, mul_assoc] at heq
      have hpos : 0 < 2 ^ e2 := Nat.one_le_pow _ _ (by decide)
      have hu : 2 ^ (e1 - e2) * u1 = u2 := Nat.eq_of_mul_eq_mul_left hpos heq
      have h2d : 2 ∣ 2 ^ (e1 - e2) := by
        have h1 : 1 ≤ e1 - e2 := by omega
        calc 2 = 2 ^ 1 := by decide
          _ ∣ 2 ^ (e1 - e2) := Nat.pow_dvd_pow 2 h1
      have : u2 % 2 = 0 := by rw [← hu]; exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h2d u1)
      omega
  subst he
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (Nat.one_le_pow _ _ (by decide)) heq⟩

/-- Global strict product inequality `3 ^ (∑ a_i) < 2 ^ (∑ a_i + ∑ d_i)` for EVERY `m`-circuit. -/
private lemma generalMCircuitPos_three_pow_lt_two_pow {m : ℕ} (c : GeneralMCircuitPos m) :
    3 ^ (∑ i : Fin m, c.a i) < 2 ^ ((∑ i : Fin m, c.a i) + ∑ i : Fin m, c.d i) := by
  have hstep_lt : ∀ i : Fin m,
      c.w i * 3 ^ c.a i < 2 ^ c.d i * (c.w (nextIdx c.hm i) * 2 ^ c.a (nextIdx c.hm i)) := by
    intro i
    have hs := c.hstep i
    have hw_pos : 1 ≤ c.w i := by have := c.hw_odd i; omega
    have h3_pos : 1 ≤ 3 ^ c.a i := Nat.one_le_pow _ _ (by decide)
    have h1 : 1 ≤ c.w i * 3 ^ c.a i := Nat.mul_pos hw_pos h3_pos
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
      Fintype.prod_bijective (nextIdx c.hm) (nextIdx_bijective_w4 c.hm) _ _ (fun _ => rfl)
    have hpa : ∏ i : Fin m, 2 ^ c.a (nextIdx c.hm i) = ∏ i : Fin m, 2 ^ c.a i :=
      Fintype.prod_bijective (nextIdx c.hm) (nextIdx_bijective_w4 c.hm) _ _ (fun _ => rfl)
    rw [h1, h2, hpw, hpa, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, pow_add]
    ring
  rw [hlhs, hrhs] at hprod_lt
  exact Nat.lt_of_mul_lt_mul_left hprod_lt

/-- **Universal Rational Slope Ceiling (`4 * ∑ a_i < 7 * ∑ d_i`)**:
From `2048 = 2^11 < 2187 = 3^7` and `3 ^ (∑ a_i) < 2 ^ (∑ a_i + ∑ d_i)`, EVERY positive
`m`-circuit of `3x + 1` satisfies `4 * ∑ a_i < 7 * ∑ d_i`! -/
private lemma generalMCircuitPos_four_sum_a_lt_seven_sum_d {m : ℕ} (c : GeneralMCircuitPos m) :
    4 * (∑ i : Fin m, c.a i) < 7 * (∑ i : Fin m, c.d i) := by
  set K := ∑ i : Fin m, c.a i
  set D := ∑ i : Fin m, c.d i
  have hK_pos : 1 ≤ K := by
    have hmem : (⟨0, c.hm⟩ : Fin m) ∈ Finset.univ := Finset.mem_univ _
    have hle : c.a ⟨0, c.hm⟩ ≤ K := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
    have := c.ha_pos ⟨0, c.hm⟩; omega
  have hlt : 3 ^ K < 2 ^ (K + D) := generalMCircuitPos_three_pow_lt_two_pow c
  have hpow7 : (3 ^ K) ^ 7 < (2 ^ (K + D)) ^ 7 := Nat.pow_lt_pow_left hlt (by decide)
  have h2187 : 2187 ^ K < 2 ^ (7 * (K + D)) := by
    have hl : (3 ^ K) ^ 7 = 2187 ^ K := by rw [← pow_mul, mul_comm K 7, pow_mul]; norm_num
    have hr : (2 ^ (K + D)) ^ 7 = 2 ^ (7 * (K + D)) := by rw [← pow_mul, mul_comm]
    rwa [hl, hr] at hpow7
  have h2048 : 2 ^ (11 * K) < 2187 ^ K := by
    have hl : 2 ^ (11 * K) = 2048 ^ K := by rw [pow_mul]; norm_num
    rw [hl]
    exact Nat.pow_lt_pow_left (by decide : 2048 < 2187) (by omega)
  have h2lt : 2 ^ (11 * K) < 2 ^ (7 * (K + D)) := lt_trans h2048 h2187
  have hexp : 11 * K < 7 * (K + D) := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2lt
  omega

-- Pure-ℕ `p = 2` and `p = 3` Lifting-the-Exponent (LTE) Toolkit (standalone, zero dependencies).

private lemma three_pow_two_pow_exact_w4 (k : ℕ) :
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
    · have hpow : 3 ^ (2 ^ (k + 2)) = (3 ^ (2 ^ (k + 1))) ^ 2 := by
        rw [← pow_mul, pow_succ]
      rw [hpow, heq]
      have hsq : 2 ^ (k + 4) * 2 ^ (k + 2) = (2 ^ (k + 3)) ^ 2 := by
        rw [← pow_add, sq, ← pow_add]; congr 1; omega
      calc (1 + 2 ^ (k + 3) * u) ^ 2
          = 1 + 2 * (2 ^ (k + 3) * u) + (2 ^ (k + 3)) ^ 2 * u ^ 2 := by ring
        _ = 1 + 2 ^ (k + 4) * u + (2 ^ (k + 4) * 2 ^ (k + 2)) * u ^ 2 := by
            rw [← hsq, pow_succ']; ring
        _ = 1 + 2 ^ (k + 4) * (u + 2 ^ (k + 2) * u ^ 2) := by ring

private lemma one_add_two_pow_mul_pow_mod_w4 (a u q : ℕ) (ha : 2 ≤ a) :
    (1 + 2 ^ a * u) ^ q % 2 ^ (a + 1) = (1 + q * 2 ^ a * u) % 2 ^ (a + 1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hmul_mod : ((1 + 2 ^ a * u) ^ q * (1 + 2 ^ a * u)) % 2 ^ (a + 1) =
        ((1 + q * 2 ^ a * u) * (1 + 2 ^ a * u)) % 2 ^ (a + 1) := by
      rw [Nat.mul_mod, ih, ← Nat.mul_mod]
    rw [pow_succ, hmul_mod]
    have hsq_dvd : 2 ^ (a + 1) ∣ 2 ^ a * 2 ^ a := by
      rw [← pow_add]; exact Nat.pow_dvd_pow 2 (by omega)
    rcases hsq_dvd with ⟨t, ht⟩
    have hexp : (1 + q * 2 ^ a * u) * (1 + 2 ^ a * u) =
        (1 + (q + 1) * 2 ^ a * u) + 2 ^ (a + 1) * (t * q * u ^ 2) := by
      calc (1 + q * 2 ^ a * u) * (1 + 2 ^ a * u)
          = 1 + (q + 1) * 2 ^ a * u + (2 ^ a * 2 ^ a) * (q * u ^ 2) := by ring
        _ = (1 + (q + 1) * 2 ^ a * u) + 2 ^ (a + 1) * (t * q * u ^ 2) := by rw [ht]; ring
    rw [hexp, Nat.add_mul_mod_self_left]

/-- Pure-`ℕ` `p = 2` LTE order theorem: `2^B ∣ 3^t - 1 → 2^(B - 2) ∣ t` for all `B ≥ 3`. -/
private lemma two_pow_dvd_three_pow_sub_one_ord_w4 {B t : ℕ} (hB : 3 ≤ B)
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
    have h3m8 := three_pow_mod_eight_w4 t
    rw [hm8] at h3m8
    exact Nat.dvd_of_mod_eq_zero (by split_ifs at h3m8 <;> omega)
  | succ k ih =>
    intro hdvd
    have hprev : 2 ^ (k + 3) ∣ 3 ^ t - 1 :=
      dvd_trans (Nat.pow_dvd_pow 2 (by omega : k + 3 ≤ k + 4)) hdvd
    obtain ⟨q, hq⟩ := ih hprev
    obtain ⟨u, hu_odd, heq⟩ := three_pow_two_pow_exact_w4 k
    have hge1 : 1 ≤ 3 ^ t := Nat.one_le_pow _ _ (by decide)
    have hmod_next : 3 ^ t % 2 ^ (k + 4) = 1 := by
      have h1lt : 1 < 2 ^ (k + 4) := by
        calc 1 < 2 ^ 1 := by decide
          _ ≤ 2 ^ (k + 4) := Nat.pow_le_pow_right (by decide) (by omega)
      have hm0 : (3 ^ t - 1) % 2 ^ (k + 4) = 0 := Nat.mod_eq_zero_of_dvd hdvd
      have hadd : (3 ^ t - 1) + 1 = 3 ^ t := Nat.sub_add_cancel hge1
      rw [← hadd, Nat.add_mod, hm0, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt h1lt]
    have hpow_q : 3 ^ t = (1 + 2 ^ (k + 3) * u) ^ q := by rw [hq, pow_mul, heq]
    rw [hpow_q, one_add_two_pow_mul_pow_mod_w4 (k + 3) u q (by omega)] at hmod_next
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

private lemma two_pow_two_mul_three_pow_exact_w4 (k : ℕ) :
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
    · have hpow : 2 ^ (2 * 3 ^ (k + 1)) = (2 ^ (2 * 3 ^ k)) ^ 3 := by
        rw [← pow_mul, pow_succ]; ring_nf
      rw [hpow, heq]
      have h1 : 3 ^ (k + 2) * 3 ^ (k + 1) = 3 * (3 ^ (k + 1)) ^ 2 := by rw [pow_succ', sq]; ring
      have h2 : 3 ^ (k + 2) * 3 ^ (2 * k + 1) = (3 ^ (k + 1)) ^ 3 := by
        rw [← pow_add, show k + 2 + (2 * k + 1) = (k + 1) * 3 by omega, pow_mul]
      calc (1 + 3 ^ (k + 1) * u) ^ 3
          = 1 + 3 * (3 ^ (k + 1) * u) + 3 * (3 ^ (k + 1)) ^ 2 * u ^ 2 + (3 ^ (k + 1)) ^ 3 * u ^ 3 := by ring
        _ = 1 + 3 ^ (k + 2) * u + 3 ^ (k + 2) * 3 ^ (k + 1) * u ^ 2 + 3 ^ (k + 2) * 3 ^ (2 * k + 1) * u ^ 3 := by
            rw [← h1, ← h2, pow_succ']; ring
        _ = 1 + 3 ^ (k + 2) * (u + 3 ^ (k + 1) * u ^ 2 + 3 ^ (2 * k + 1) * u ^ 3) := by ring

private lemma one_add_three_pow_mul_pow_mod_w4 (a u q : ℕ) (ha : 1 ≤ a) :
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

/-- Pure-`ℕ` `p = 3` LTE order theorem: `3^A ∣ 2^d - 1 → 2 * 3^(A - 1) ∣ d` for all `A ≥ 1`. -/
private lemma three_pow_dvd_two_pow_sub_one_ord_w4 {A d : ℕ} (hA : 1 ≤ A)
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
      have h2m3 := two_pow_mod_three_w4 d
      rw [hmod3] at h2m3
      exact Nat.dvd_of_mod_eq_zero (by split_ifs at h2m3 <;> omega)
    | succ a' =>
      have ha1 : 1 ≤ a' + 1 := by omega
      have hdvd_prev : 3 ^ (a' + 1) ∣ 2 ^ d - 1 :=
        dvd_trans (Nat.pow_dvd_pow 3 (by omega : a' + 1 ≤ a' + 2)) hdvd
      obtain ⟨q, hq⟩ := ih ha1 hdvd_prev
      simp only [Nat.add_sub_cancel] at hq ⊢
      obtain ⟨u, hu_ndvd, heq⟩ := two_pow_two_mul_three_pow_exact_w4 a'
      have hge1 : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide)
      have hmod_next : 2 ^ d % 3 ^ (a' + 2) = 1 := by
        have h1lt : 1 < 3 ^ (a' + 2) := by
          calc 1 < 3 ^ 1 := by decide
            _ ≤ 3 ^ (a' + 2) := Nat.pow_le_pow_right (by decide) (by omega)
        have hm0 : (2 ^ d - 1) % 3 ^ (a' + 2) = 0 := Nat.mod_eq_zero_of_dvd hdvd
        have hadd : (2 ^ d - 1) + 1 = 2 ^ d := Nat.sub_add_cancel hge1
        rw [← hadd, Nat.add_mod, hm0, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt h1lt]
      have hpow_q : 2 ^ d = (1 + 3 ^ (a' + 1) * u) ^ q := by rw [hq, pow_mul, heq]
      rw [hpow_q, one_add_three_pow_mul_pow_mod_w4 (a' + 1) u q (by omega)] at hmod_next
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

/-- ZERO-Catalan pure-`ℕ` Mersenne prime-power exclusion: `2^B - 1` is NEVER `p^e` (`e ≥ 2`, `B ≥ 2`). -/
private lemma mersenne_ne_prime_pow_ge_two_w4 {B p e : ℕ} (hB : 2 ≤ B) (hp : p.Prime) (he : 2 ≤ e) :
    2 ^ B - 1 ≠ p ^ e := by
  intro heq
  have hp_odd : p % 2 = 1 := by
    by_contra h
    have hp2 : p = 2 := (Nat.Prime.eq_two_or_odd hp).resolve_right (by omega)
    subst hp2
    have h4 : 2 ^ B ≥ 4 := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) hB
    have h2e : 2 ∣ 2 ^ e := by
      calc 2 = 2 ^ 1 := by decide
        _ ∣ 2 ^ e := Nat.pow_dvd_pow 2 (by omega)
    have h2b : 2 ∣ 2 ^ B := by
      calc 2 = 2 ^ 1 := by decide
        _ ∣ 2 ^ B := Nat.pow_dvd_pow 2 (by omega)
    have h0 := Nat.mod_eq_zero_of_dvd h2e
    have hb0 := Nat.mod_eq_zero_of_dvd h2b
    omega
  have hB_ge3 : 3 ≤ B := by
    by_contra hlt
    have hB2 : B = 2 := by omega
    subst hB2
    have : 4 ≤ p ^ e := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ p ^ 2 := Nat.pow_le_pow_left hp.two_le 2
        _ ≤ p ^ e := Nat.pow_le_pow_right hp.one_lt.le he
    omega
  have h8 : (2 ^ B - 1) % 4 = 3 := by
    have h4d : 4 ∣ 2 ^ B := by
      calc 4 = 2 ^ 2 := by decide
        _ ∣ 2 ^ B := Nat.pow_dvd_pow 2 (by omega)
    have h40 := Nat.mod_eq_zero_of_dvd h4d
    have hge4 : 4 ≤ 2 ^ B := Nat.le_of_dvd (Nat.one_le_pow _ _ (by decide)) h4d
    omega
  have he_odd : e % 2 = 1 := by
    by_contra h
    have hev : e = 2 * (e / 2) := by omega
    have hsq : p ^ e = (p ^ (e / 2)) ^ 2 := by
      conv_lhs => rw [hev]
      rw [mul_comm, pow_mul]
    have hodd_q : (p ^ (e / 2)) % 2 = 1 := by
      have : (p ^ (e / 2)) % 2 = (p % 2) ^ (e / 2) % 2 := Nat.pow_mod p (e / 2) 2
      rw [hp_odd, one_pow] at this; exact this
    have hmod4 : (p ^ e) % 4 = 1 := by
      rw [hsq, sq, Nat.mul_mod]
      have : p ^ (e / 2) % 4 = 1 ∨ p ^ (e / 2) % 4 = 3 := by omega
      rcases this with h1 | h3
      · rw [h1]
      · rw [h3]
    omega
  have hp_mod4 : p % 4 = 3 := by
    by_contra h
    have hp1 : p % 4 = 1 := by omega
    have hpe1 : p ^ e % 4 = 1 := by rw [Nat.pow_mod, hp1, one_pow]; decide
    omega
  -- Now `2^B = p^e + 1 = (p + 1) * (∑_{j=0}^{e-1} (-1)^j p^j)` where the alternating sum is ODD!
  have h2B : p ^ e + 1 = 2 ^ B := by
    have h1 : 1 ≤ 2 ^ B := Nat.one_le_pow _ _ (by decide)
    omega
  have hodd_cofac : ∃ q : ℕ, q % 2 = 1 ∧ 1 < q ∧ p ^ e + 1 = (p + 1) * q := by
    have he_ge3 : 3 ≤ e := by omega
    -- Prove by induction on `k` (where `e = 2*k + 1`) that `∃ q, q % 2 = 1 ∧ (k ≥ 1 → 1 < q) ∧ p^(2k+1) + 1 = (p+1)*q`
    have hgen : ∀ k : ℕ, ∃ q : ℕ, q % 2 = 1 ∧ (1 ≤ k → 1 < q) ∧ p ^ (2 * k + 1) + 1 = (p + 1) * q := by
      intro k
      induction k with
      | zero => exact ⟨1, by decide, by omega, by ring⟩
      | succ k ih =>
        rcases ih with ⟨q, hq_odd, _, hq_eq⟩
        have h1lt : 1 ≤ p ^ (2 * k + 1) := Nat.one_le_pow _ _ (by omega)
        have hstep : p ^ (2 * (k + 1) + 1) + 1 = (p + 1) * (p ^ (2 * k + 1) * (p - 1) + q) := by
          have hp1 : 1 ≤ p := hp.one_lt.le
          zify [hp1] at hq_eq ⊢
          have hexp : (p : ℤ) ^ (2 * (k + 1) + 1) = (p : ℤ) ^ (2 * k + 1) * (p : ℤ) ^ 2 := by
            rw [← pow_add, show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega]
          rw [hexp]
          linear_combination hq_eq
        refine ⟨p ^ (2 * k + 1) * (p - 1) + q, ?_, ?_, hstep⟩
        · have hev_p1 : (p - 1) % 2 = 0 := by omega
          have hm0 : (p ^ (2 * k + 1) * (p - 1)) % 2 = 0 := by rw [Nat.mul_mod, hev_p1]; norm_num
          omega
        · intro _
          have hp_ge3 : 3 ≤ p := by omega
          have hp1_ge2 : 2 ≤ p - 1 := by omega
          have hpow_ge3 : 3 ≤ p ^ (2 * k + 1) := by
            calc 3 ≤ p := hp_ge3
              _ = p ^ 1 := (pow_one p).symm
              _ ≤ p ^ (2 * k + 1) := Nat.pow_le_pow_right hp.one_lt.le (by omega)
          have hmul_ge6 : 6 ≤ p ^ (2 * k + 1) * (p - 1) := by nlinarith
          omega
    rcases hgen (e / 2) with ⟨q, hq_odd, hq_gt, hq_eq⟩
    rw [show 2 * (e / 2) + 1 = e by omega] at hq_eq
    exact ⟨q, hq_odd, hq_gt (by omega), hq_eq⟩
  rcases hodd_cofac with ⟨q, hq_odd, hq_gt1, hfac⟩
  rw [h2B] at hfac
  have hqdvd : q ∣ 2 ^ B := ⟨p + 1, by rw [mul_comm, hfac]⟩
  have hq_min_prime : q.minFac.Prime := Nat.minFac_prime (by omega)
  have hq_min_dvd2 : q.minFac ∣ 2 ^ B := dvd_trans (Nat.minFac_dvd q) hqdvd
  have hq_min_eq2 : q.minFac = 2 := by
    have := hq_min_prime.dvd_of_dvd_pow hq_min_dvd2
    exact (Nat.prime_dvd_prime_iff_eq hq_min_prime Nat.prime_two).mp this
  have h2q : 2 ∣ q := hq_min_eq2 ▸ Nat.minFac_dvd q
  have : q % 2 = 0 := Nat.mod_eq_zero_of_dvd h2q
  omega

end GeneralMCircuitAndLteFoundations

/-! ## §1. Complete ALL-`m`, ALL-`K`, ALL-`a` Constant-Prefix `m`-Circuit Rigidity -/

section ConstantPrefixMCircuitsAllM

/-- **THEOREM 1 (Universal Mod-`3` Non-Divisibility of Every Valley in Every `m`-Circuit)**:
For **EVERY `m ≥ 1`**, **EVERY `K ≥ 1`**, and **EVERY** general `m`-circuit `c : GeneralMCircuitPos m`,
NO valley `y_i = c.w i * 2^(c.a i) - 1` is divisible by `3`: `(c.w i * 2 ^ c.a i) % 3 ≠ 1`! -/
theorem m_circuit_no_valley_divisible_by_three {m : ℕ} (c : GeneralMCircuitPos m) (i : Fin m) :
    (c.w i * 2 ^ c.a i) % 3 ≠ 1 := by
  intro hmod1
  let j := prevIdx c.hm i
  have hj := c.hstep j
  rw [nextIdx_prevIdx] at hj
  have h3d : 3 ∣ 3 ^ c.a j := by
    calc 3 = 3 ^ 1 := by decide
      _ ∣ 3 ^ c.a j := Nat.pow_dvd_pow 3 (c.ha_pos j)
  have hwj_pos : 1 ≤ c.w j := by have := c.hw_odd j; omega
  have h3pos : 1 ≤ c.w j * 3 ^ c.a j := Nat.mul_pos hwj_pos (Nat.one_le_pow _ _ (by decide))
  have hlhs_mod3 : (c.w j * 3 ^ c.a j - 1) % 3 = 2 := by
    have hm0 : (c.w j * 3 ^ c.a j) % 3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h3d _)
    omega
  have hwi_pos : 1 ≤ c.w i * 2 ^ c.a i :=
    Nat.mul_pos (by have := c.hw_odd i; omega) (Nat.one_le_pow _ _ (by decide))
  have hrhs_mod3 : (2 ^ c.d j * (c.w i * 2 ^ c.a i - 1)) % 3 = 0 := by
    have h0 : (c.w i * 2 ^ c.a i - 1) % 3 = 0 := by omega
    rw [Nat.mul_mod, h0]; norm_num
  omega

/-- Key divisibility for any constant-prefix `m`-circuit (`∀ i, c.w i = m₀`): `m₀ ∣ 2 ^ c.d i - 1`. -/
private lemma const_prefix_dvd_two_pow_d_sub_one {m m₀ : ℕ} (c : GeneralMCircuitPos m)
    (hw : ∀ i, c.w i = m₀) (i : Fin m) :
    m₀ ∣ 2 ^ c.d i - 1 := by
  have hs := c.hstep i
  rw [hw i, hw (nextIdx c.hm i)] at hs
  have h1 : 1 ≤ m₀ * 3 ^ c.a i := by
    have hm0 : 1 ≤ m₀ := by have := c.hw_odd i; rw [hw i] at this; omega
    exact Nat.mul_pos hm0 (Nat.one_le_pow _ _ (by decide))
  have h2 : 1 ≤ m₀ * 2 ^ c.a (nextIdx c.hm i) := by
    have hm0 : 1 ≤ m₀ := by have := c.hw_odd i; rw [hw i] at this; omega
    exact Nat.mul_pos hm0 (Nat.one_le_pow _ _ (by decide))
  have h3 : 1 ≤ 2 ^ c.d i := Nat.one_le_pow _ _ (by decide)
  have hz : ((2 ^ c.d i - 1 : ℕ) : ℤ) =
      (m₀ : ℤ) * ((2 : ℤ) ^ c.d i * (2 : ℤ) ^ c.a (nextIdx c.hm i) - (3 : ℤ) ^ c.a i) := by
    zify [h1, h2, h3] at hs ⊢
    linear_combination hs
  have hdvd_z : (m₀ : ℤ) ∣ ((2 ^ c.d i - 1 : ℕ) : ℤ) := ⟨_, hz⟩
  exact Int.natCast_dvd_natCast.mp hdvd_z

/-- **THEOREM 2 (`[IU2A]` Universal `3`-Free Part Mod-`8` Law — `50%` of ALL Odd `m₀`, Incl. Multiples of `3`!)**:
For **EVERY `m ≥ 1`**, **EVERY `K ≥ 1`**, **EVERY `a ≥ 0`**, and **EVERY odd `u` with `u % 8 ∈ {5, 7}`**,
ZERO constant-prefix `m`-circuits of `3x + 1` exist with `∀ i, c.w i = 3 ^ a * u`! -/
theorem const_prefix_m_circuit_three_free_mod8_five_seven_empty {m a u : ℕ}
    (hu : u % 8 = 5 ∨ u % 8 = 7) (c : GeneralMCircuitPos m)
    (hw : ∀ i, c.w i = 3 ^ a * u) : False := by
  let i0 : Fin m := ⟨0, c.hm⟩
  set m₀ := 3 ^ a * u
  have hm0_mod8 : m₀ % 8 = 5 ∨ m₀ % 8 = 7 := by
    have h3m := three_pow_mod_eight_w4 a
    have hmul : m₀ % 8 = (3 ^ a % 8 * (u % 8)) % 8 := Nat.mul_mod (3 ^ a) u 8
    rw [h3m] at hmul
    rcases hu with hu5 | hu7 <;> split_ifs at hmul <;> omega
  have hs := c.hstep i0
  rw [hw i0, hw (nextIdx c.hm i0)] at hs
  have hprod_mod8 : (m₀ * 3 ^ c.a i0) % 8 = 5 ∨ (m₀ * 3 ^ c.a i0) % 8 = 7 := by
    have h3m := three_pow_mod_eight_w4 (c.a i0)
    have hmul : (m₀ * 3 ^ c.a i0) % 8 = (m₀ % 8 * (3 ^ c.a i0 % 8)) % 8 := Nat.mul_mod _ _ 8
    rw [h3m] at hmul
    rcases hm0_mod8 with h5 | h7 <;> split_ifs at hmul <;> omega
  have h1 : 1 ≤ m₀ * 3 ^ c.a i0 :=
    Nat.mul_pos (by omega) (Nat.one_le_pow _ _ (by decide))
  have hlhs_mod8 : (m₀ * 3 ^ c.a i0 - 1) % 8 = 4 ∨ (m₀ * 3 ^ c.a i0 - 1) % 8 = 6 := by omega
  have hd_le2 : c.d i0 ≤ 2 := by
    by_contra hgt
    have h8d : 8 ∣ 2 ^ c.d i0 := by
      calc 8 = 2 ^ 3 := by decide
        _ ∣ 2 ^ c.d i0 := Nat.pow_dvd_pow 2 (by omega)
    have hrhs0 : (2 ^ c.d i0 * (m₀ * 2 ^ c.a (nextIdx c.hm i0) - 1)) % 8 = 0 :=
      Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h8d _)
    omega
  have hdvd : m₀ ∣ 2 ^ c.d i0 - 1 := const_prefix_dvd_two_pow_d_sub_one c hw i0
  have hpos : 0 < 2 ^ c.d i0 - 1 := by
    have : 2 ≤ 2 ^ c.d i0 := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ c.d i0 := Nat.pow_le_pow_right (by decide) (c.hd_pos i0)
    omega
  have hle3 : m₀ ≤ 3 := by
    have h1le := Nat.le_of_dvd hpos hdvd
    have h2le : 2 ^ c.d i0 ≤ 4 := by
      calc 2 ^ c.d i0 ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) hd_le2
        _ = 4 := by decide
    omega
  omega

/-- **THEOREM 3 (COMPLETE ALL-`m`, ALL-`K`, ALL-`a` `m_0 = 3^a` CONSTANT-PREFIX `m`-CIRCUIT CLASSIFICATION)**:
For **EVERY `m ≥ 1`**, **EVERY `K ≥ 1`**, **EVERY `a ≥ 0`**, and **EVERY** constant-prefix
`m`-circuit `c : GeneralMCircuitPos m` with `∀ i, c.w i = 3 ^ a`:
**`a = 0 ∧ ∀ i : Fin m, c.a i = 1 ∧ c.d i = 1`**!
In particular:
- ALL `a ≥ 1` (`m_0 = 3, 9, 27, 81, ...`) have **ZERO** constant-prefix `m`-circuits for EVERY `m ≥ 1, K ≥ 1`;
- ALL `a = 0` (**ALL Mersenne-valley `m`-circuits** `x_i = 2^{a_i} - 1` for EVERY `i`) collapse
  unconditionally to the trivial cycle `{1}` for EVERY `m ≥ 1, K ≥ 1`!
Proved with **ZERO** Baker, **ZERO** Mihăilescu, **ZERO** sieves, via the pure-`ℕ` `4 * a_i > 7 * d_i`
local-excess contradiction against `4 * ∑ a_i < 7 * ∑ d_i` (`2048 < 2187`)! -/
theorem const_prefix_m_circuit_three_pow_classification_all_m_all_K {m a : ℕ}
    (c : GeneralMCircuitPos m) (hw : ∀ i, c.w i = 3 ^ a) :
    a = 0 ∧ ∀ i : Fin m, c.a i = 1 ∧ c.d i = 1 := by
  have hstep_pow : ∀ i : Fin m,
      3 ^ (a + c.a i) - 1 = 2 ^ c.d i * (3 ^ a * 2 ^ c.a (nextIdx c.hm i) - 1) := by
    intro i
    have hs := c.hstep i
    rw [hw i, hw (nextIdx c.hm i), ← pow_add] at hs
    exact hs
  -- Universal LTE bound: `2 ^ c.d i ≤ 4 * (a + c.a i)` for EVERY `i`.
  have hlte_bound : ∀ i : Fin m, 2 ^ c.d i ≤ 4 * (a + c.a i) := by
    intro i
    by_cases hd3 : 3 ≤ c.d i
    · have hdvd : 2 ^ c.d i ∣ 3 ^ (a + c.a i) - 1 := ⟨_, hstep_pow i⟩
      have hord : 2 ^ (c.d i - 2) ∣ a + c.a i := two_pow_dvd_three_pow_sub_one_ord_w4 hd3 hdvd
      have hpos : 0 < a + c.a i := by have := c.ha_pos i; omega
      have hle : 2 ^ (c.d i - 2) ≤ a + c.a i := Nat.le_of_dvd hpos hord
      have h4 : 2 ^ c.d i = 4 * 2 ^ (c.d i - 2) := by
        calc 2 ^ c.d i = 2 ^ (2 + (c.d i - 2)) := by congr 1; omega
          _ = 4 * 2 ^ (c.d i - 2) := by rw [pow_add]; norm_num
      omega
    · have hle4 : 2 ^ c.d i ≤ 4 := by
        calc 2 ^ c.d i ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) (by omega)
          _ = 4 := by decide
      have := c.ha_pos i; omega
  -- Case split on `a = 0`, `a = 1`, `a ≥ 2`:
  match a with
  | 0 =>
    refine ⟨rfl, ?_⟩
    have ha_odd : ∀ i : Fin m, c.a i % 2 = 1 := by
      intro i
      have hne := m_circuit_no_valley_divisible_by_three c i
      rw [hw i, pow_zero, one_mul, two_pow_mod_three_w4] at hne
      split_ifs at hne with hev
      · exact absurd rfl hne
      · omega
    have hd_one : ∀ i : Fin m, c.d i = 1 := by
      intro i
      have hs := hstep_pow i
      simp only [zero_add, pow_zero, one_mul] at hs
      have h3m8 : 3 ^ c.a i % 8 = 3 := by
        rw [three_pow_mod_eight_w4]; simp [ha_odd i]
      have hge1 : 1 ≤ 3 ^ c.a i := Nat.one_le_pow _ _ (by decide)
      have hlhs : (3 ^ c.a i - 1) % 8 = 2 := by omega
      by_contra hne1
      have hd2 : 2 ≤ c.d i := by have := c.hd_pos i; omega
      have h4d : 4 ∣ 2 ^ c.d i := by
        calc 4 = 2 ^ 2 := by decide
          _ ∣ 2 ^ c.d i := Nat.pow_dvd_pow 2 hd2
      have h0 : (2 ^ c.d i * (2 ^ c.a (nextIdx c.hm i) - 1)) % 4 = 0 :=
        Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h4d _)
      omega
    have ha_next_one : ∀ i : Fin m, c.a (nextIdx c.hm i) = 1 := by
      intro i
      have hs := hstep_pow i
      simp only [zero_add, pow_zero, one_mul, hd_one i, pow_one] at hs
      have h3m8 : 3 ^ c.a i % 8 = 3 := by
        rw [three_pow_mod_eight_w4]; simp [ha_odd i]
      have hge1 : 1 ≤ 3 ^ c.a i := Nat.one_le_pow _ _ (by decide)
      have hsub : (2 ^ c.a (nextIdx c.hm i) - 1) % 4 = 1 := by omega
      by_contra hne1
      have ha2 : 2 ≤ c.a (nextIdx c.hm i) := by have := c.ha_pos (nextIdx c.hm i); omega
      have h4d : 4 ∣ 2 ^ c.a (nextIdx c.hm i) := by
        calc 4 = 2 ^ 2 := by decide
          _ ∣ 2 ^ c.a (nextIdx c.hm i) := Nat.pow_dvd_pow 2 ha2
      have hge4 : 4 ≤ 2 ^ c.a (nextIdx c.hm i) := Nat.le_of_dvd (Nat.one_le_pow _ _ (by decide)) h4d
      have h0 := Nat.mod_eq_zero_of_dvd h4d
      omega
    intro i
    have hai : c.a i = 1 := by
      have := ha_next_one (prevIdx c.hm i)
      rwa [nextIdx_prevIdx] at this
    exact ⟨hai, hd_one i⟩
  | 1 =>
    exfalso
    -- Every `i` has `3 ∣ 2^d_i - 1 ⇒ d_i` even, and `3 % 8 = 3 ⇒ d_i ≠ 2`, so `d_i ≥ 4` even.
    have hd_even : ∀ i : Fin m, c.d i % 2 = 0 := by
      intro i
      have h3d : 3 ∣ 2 ^ c.d i - 1 := by simpa using const_prefix_dvd_two_pow_d_sub_one c hw i
      have hge1 : 1 ≤ 2 ^ c.d i := Nat.one_le_pow _ _ (by decide)
      have hm3 : 2 ^ c.d i % 3 = 1 := by omega
      rw [two_pow_mod_three_w4] at hm3
      split_ifs at hm3 with h
      · exact h
      · omega
    have hd_ge4 : ∀ i : Fin m, 4 ≤ c.d i := by
      intro i
      have hev := hd_even i
      have hpos := c.hd_pos i
      by_contra hlt4
      have hd2 : c.d i = 2 := by omega
      have hs := hstep_pow i
      rw [hd2] at hs
      have h3m8 := three_pow_mod_eight_w4 (1 + c.a i)
      have hge1 : 1 ≤ 3 ^ (1 + c.a i) := Nat.one_le_pow _ _ (by decide)
      have hlhs8 : (3 ^ (1 + c.a i) - 1) % 8 = 0 ∨ (3 ^ (1 + c.a i) - 1) % 8 = 2 := by
        split_ifs at h3m8 <;> omega
      have hodd : (3 ^ 1 * 2 ^ c.a (nextIdx c.hm i) - 1) % 2 = 1 := by
        have h2d : 2 ∣ 2 ^ c.a (nextIdx c.hm i) := by
          calc 2 = 2 ^ 1 := by decide
            _ ∣ 2 ^ c.a (nextIdx c.hm i) := Nat.pow_dvd_pow 2 (c.ha_pos _)
        have h0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h2d 3)
        have hge2 : 2 ≤ 3 ^ 1 * 2 ^ c.a (nextIdx c.hm i) := by
          have := Nat.le_of_dvd (Nat.one_le_pow _ _ (by decide)) h2d; norm_num; omega
        omega
      have hrhs8 : (2 ^ 2 * (3 ^ 1 * 2 ^ c.a (nextIdx c.hm i) - 1)) % 8 = 4 := by omega
      omega
    -- Local excess: EVERY `i` satisfies `7 * c.d i ≤ 4 * c.a i`!
    have hexcess : ∀ i : Fin m, 7 * c.d i ≤ 4 * c.a i := by
      intro i
      by_cases hd6 : 6 ≤ c.d i
      · have h2gt : ∀ d : ℕ, 6 ≤ d → 7 * d + 4 < 2 ^ d := by
          intro d hd
          induction d with
          | zero => omega
          | succ d ih =>
            by_cases h6 : d < 6
            · have hd5 : d = 5 := by omega
              subst hd5; decide
            · have := ih (by omega); rw [pow_succ]; omega
        have := hlte_bound i
        have := h2gt (c.d i) hd6
        omega
      · have hd4 : c.d i = 4 := by have := hd_ge4 i; have := hd_even i; omega
        have hs := hstep_pow i
        rw [hd4] at hs
        -- Prove `2 ≤ c.a (nextIdx c.hm i)`: if `= 1`, then `c.d (nextIdx c.hm i) = 3` (odd!), contradiction!
        have ha_next_ge2 : 2 ≤ c.a (nextIdx c.hm i) := by
          by_contra hlt2
          set j := nextIdx c.hm i
          have haj1 : c.a j = 1 := by have := c.ha_pos j; omega
          have hsj := hstep_pow j
          rw [haj1] at hsj
          have hoddj : (3 ^ 1 * 2 ^ c.a (nextIdx c.hm j) - 1) % 2 = 1 := by
            have h2d : 2 ∣ 2 ^ c.a (nextIdx c.hm j) := by
              calc 2 = 2 ^ 1 := by decide
                _ ∣ 2 ^ c.a (nextIdx c.hm j) := Nat.pow_dvd_pow 2 (c.ha_pos _)
            have h0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h2d 3)
            have hge2 : 2 ≤ 3 ^ 1 * 2 ^ c.a (nextIdx c.hm j) := by
              have := Nat.le_of_dvd (Nat.one_le_pow _ _ (by decide)) h2d; norm_num; omega
            omega
          have h8eq : 2 ^ 3 * 1 = 2 ^ c.d j * (3 ^ 1 * 2 ^ c.a (nextIdx c.hm j) - 1) := by
            rw [← hsj]; decide
          have hdj3 : c.d j = 3 := (two_pow_mul_odd_eq (by decide) hoddj h8eq).1.symm
          have := hd_even j; omega
        -- `3^(1 + a_i) - 1 = 16 * (3 * 2^{a_{next}} - 1) ⇒ 3^{a_i} + 5 = 16 * 2^{a_{next}}` (divisible by `64`!)
        have h3eq : 3 ^ c.a i + 5 = 16 * 2 ^ c.a (nextIdx c.hm i) := by
          have hge1 : 1 ≤ 3 ^ (1 + c.a i) := Nat.one_le_pow _ _ (by decide)
          have hge2 : 1 ≤ 3 ^ 1 * 2 ^ c.a (nextIdx c.hm i) :=
            Nat.mul_pos (by decide) (Nat.one_le_pow _ _ (by decide))
          have hpow1 : 3 ^ (1 + c.a i) = 3 * 3 ^ c.a i := by rw [pow_add, pow_one]
          rw [hpow1] at hs hge1
          zify [hge1, hge2] at hs
          have hz : ((3 ^ c.a i + 5 : ℕ) : ℤ) = ((16 * 2 ^ c.a (nextIdx c.hm i) : ℕ) : ℤ) := by
            push_cast; linarith
          exact_mod_cast hz
        have h64 : 64 ∣ 3 ^ c.a i + 5 := by
          rw [h3eq]
          have h4d : 4 ∣ 2 ^ c.a (nextIdx c.hm i) := by
            calc 4 = 2 ^ 2 := by decide
              _ ∣ 2 ^ c.a (nextIdx c.hm i) := Nat.pow_dvd_pow 2 ha_next_ge2
          rcases h4d with ⟨q, hq⟩
          exact ⟨q, by rw [hq]; ring⟩
        have hmod64 : (3 ^ c.a i + 5) % 64 = 0 := Nat.mod_eq_zero_of_dvd h64
        have ha_ge11 : 11 ≤ c.a i := by
          by_contra hlt11
          set ai := c.a i
          have hlt11' : ai < 11 := by omega
          interval_cases ai <;> norm_num at hmod64
        omega
    have hsum_le : 7 * (∑ i : Fin m, c.d i) ≤ 4 * (∑ i : Fin m, c.a i) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum (fun i _ => hexcess i)
    have hsum_lt := generalMCircuitPos_four_sum_a_lt_seven_sum_d c
    omega
  | a' + 2 =>
    exfalso
    set a := a' + 2
    have ha_le_3pow : ∀ n : ℕ, 1 ≤ n → n ≤ 3 ^ (n - 1) := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
        cases n with
        | zero => decide
        | succ n =>
          have := ih (by omega)
          simp only [Nat.add_sub_cancel] at this ⊢
          rw [pow_succ]; omega
    have h9lt : ∀ d : ℕ, 6 ≤ d → 9 * d < 2 ^ d := by
      intro d hd
      induction d with
      | zero => omega
      | succ d ih =>
        by_cases h6 : d < 6
        · have hd5 : d = 5 := by omega
          subst hd5; decide
        · have := ih (by omega); rw [pow_succ]; omega
    have hexcess : ∀ i : Fin m, 7 * c.d i ≤ 4 * c.a i := by
      intro i
      have h3ad : 3 ^ a ∣ 2 ^ c.d i - 1 := const_prefix_dvd_two_pow_d_sub_one c hw i
      have hord : 2 * 3 ^ (a - 1) ∣ c.d i := three_pow_dvd_two_pow_sub_one_ord_w4 (by omega) h3ad
      have hd_ge : 2 * 3 ^ (a - 1) ≤ c.d i := Nat.le_of_dvd (c.hd_pos i) hord
      have ha_le : a ≤ 3 ^ (a - 1) := ha_le_3pow a (by omega)
      have hd6 : 6 ≤ c.d i := by
        have h3ge : 3 ≤ 3 ^ (a - 1) := by
          calc 3 = 3 ^ 1 := by decide
            _ ≤ 3 ^ (a - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have h1 := hlte_bound i
      have h2 := h9lt (c.d i) hd6
      omega
    have hsum_le : 7 * (∑ i : Fin m, c.d i) ≤ 4 * (∑ i : Fin m, c.a i) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum (fun i _ => hexcess i)
    have hsum_lt := generalMCircuitPos_four_sum_a_lt_seven_sum_d c
    omega

end ConstantPrefixMCircuitsAllM

/-! ## §2. `100%` Mersenne-Valley General `2`-Circuit Classification & Universal `50%`-Density `k ≥ 1` Collapse Engine -/

section GeneralTwoCircuitCollapseEngine

/-- **THEOREM 4 (`100%` MERSENNE-VALLEY GENERAL `2`-CIRCUIT CLASSIFICATION — UPGRADING `[IV2]` FROM `75%` TO `100%`!)**:
For **EVERY** general `2`-circuit `c : GeneralMCircuitPos 2` of `3x + 1` (ZERO constant-prefix
assumption — `w_1, a_0, a_1, d_0, d_1` completely unbounded!) containing **EVEN ONE Mersenne
valley `c.w 0 = 1`** (`x_0 = 2^{a_0} - 1`):
**`c.a 0 = 1 ∧ c.a 1 = 1 ∧ c.d 0 = 1 ∧ c.d 1 = 1 ∧ c.w 1 = 1`** (`{1}` ONLY)!
Contrasts directly with `3x - 1`'s nontrivial `{17..91}` `2`-circuit (`w_0 = 1, a_0 = 4, x_0 = 17`)! -/
theorem general_two_circuit_single_mersenne_valley_classification_100pct
    (c : GeneralMCircuitPos 2) (hw0 : c.w ⟨0, by decide⟩ = 1) :
    c.a ⟨0, by decide⟩ = 1 ∧ c.a ⟨1, by decide⟩ = 1 ∧
    c.d ⟨0, by decide⟩ = 1 ∧ c.d ⟨1, by decide⟩ = 1 ∧
    c.w ⟨1, by decide⟩ = 1 := by
  set a₀ := c.a ⟨0, by decide⟩
  set a₁ := c.a ⟨1, by decide⟩
  set d₀ := c.d ⟨0, by decide⟩
  set d₁ := c.d ⟨1, by decide⟩
  set w₁ := c.w ⟨1, by decide⟩
  have ha0_pos : 1 ≤ a₀ := c.ha_pos ⟨0, by decide⟩
  have ha1_pos : 1 ≤ a₁ := c.ha_pos ⟨1, by decide⟩
  have hd0_pos : 1 ≤ d₀ := c.hd_pos ⟨0, by decide⟩
  have hd1_pos : 1 ≤ d₁ := c.hd_pos ⟨1, by decide⟩
  have hw1_odd : w₁ % 2 = 1 := c.hw_odd ⟨1, by decide⟩
  -- Step 1 (`50%` even `a₀` killed in 1 line by `3 ∤ x₀`!):
  have ha0_odd : a₀ % 2 = 1 := by
    have hne := m_circuit_no_valley_divisible_by_three c ⟨0, by decide⟩
    change (c.w ⟨0, by decide⟩ * 2 ^ a₀) % 3 ≠ 1 at hne
    rw [hw0, one_mul, two_pow_mod_three_w4] at hne
    split_ifs at hne with hev
    · exact absurd rfl hne
    · omega
  -- Step 2 (Odd `a₀` forces `d₀ = 1` and `a₁ = 1` via mod-`8`!):
  have hstep0 : 3 ^ a₀ - 1 = 2 ^ d₀ * (w₁ * 2 ^ a₁ - 1) := by
    have h := c.hstep ⟨0, by decide⟩
    have hnxt : nextIdx c.hm ⟨0, by decide⟩ = ⟨1, by decide⟩ := by ext; simp [nextIdx]
    rw [hnxt, hw0, one_mul] at h; exact h
  have hstep1 : w₁ * 3 ^ a₁ - 1 = 2 ^ d₁ * (2 ^ a₀ - 1) := by
    have h := c.hstep ⟨1, by decide⟩
    have hnxt : nextIdx c.hm ⟨1, by decide⟩ = ⟨0, by decide⟩ := by ext; simp [nextIdx]
    rw [hnxt, hw0, one_mul] at h; exact h
  have h3m8 : 3 ^ a₀ % 8 = 3 := by rw [three_pow_mod_eight_w4]; simp [ha0_odd]
  have h3ge1 : 1 ≤ 3 ^ a₀ := Nat.one_le_pow _ _ (by decide)
  have hlhs8 : (3 ^ a₀ - 1) % 8 = 2 := by omega
  have hd0_eq1 : d₀ = 1 := by
    by_contra hne
    have h4d : 4 ∣ 2 ^ d₀ := by
      calc 4 = 2 ^ 2 := by decide
        _ ∣ 2 ^ d₀ := Nat.pow_dvd_pow 2 (by omega)
    have h0 : (2 ^ d₀ * (w₁ * 2 ^ a₁ - 1)) % 4 = 0 :=
      Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h4d _)
    omega
  have ha1_eq1 : a₁ = 1 := by
    rw [hd0_eq1, pow_one] at hstep0
    have hmod4 : (w₁ * 2 ^ a₁ - 1) % 4 = 1 := by omega
    by_contra hne
    have h4d : 4 ∣ 2 ^ a₁ := by
      calc 4 = 2 ^ 2 := by decide
        _ ∣ 2 ^ a₁ := Nat.pow_dvd_pow 2 (by omega)
    have h0 : (w₁ * 2 ^ a₁) % 4 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h4d w₁)
    have hge4 : 4 ≤ w₁ * 2 ^ a₁ := Nat.le_of_dvd (Nat.mul_pos (by omega) (Nat.one_le_pow _ _ (by decide)))
      (dvd_mul_of_dvd_right h4d w₁)
    omega
  -- Step 3 (Eliminate `w₁`: `3 ^ (a₀ + 1) - 1 = 2 ^ (d₁ + 2) * (2 ^ a₀ - 1)`!):
  simp only [hd0_eq1, ha1_eq1, pow_one] at hstep0 hstep1
  have hmain : 3 ^ (a₀ + 1) - 1 = 2 ^ (d₁ + 2) * (2 ^ a₀ - 1) := by
    have hw2 : 1 ≤ w₁ * 2 := by omega
    have hw3 : 1 ≤ w₁ * 3 := by omega
    have h2ge1 : 1 ≤ 2 ^ a₀ := Nat.one_le_pow _ _ (by decide)
    have h3s_ge1 : 1 ≤ 3 ^ (a₀ + 1) := Nat.one_le_pow _ _ (by decide)
    zify [h3ge1, hw2, hw3, h2ge1, h3s_ge1] at hstep0 hstep1 ⊢
    rw [pow_succ, pow_add]
    have h4eq : (2 : ℤ) ^ 2 = 4 := by decide
    rw [h4eq]
    linear_combination 3 * hstep0 + 4 * hstep1
  -- Step 4 (Pure-`ℕ` `p = 2` LTE `2 ^ d₁ ≤ a₀ + 1` vs `3 ^ (a₀ + 1) < 2 ^ (a₀ + 2 + d₁)` ⇒ `d₁ ≤ 2`!):
  have hlte : 2 ^ d₁ ≤ a₀ + 1 := by
    have hdvd : 2 ^ (d₁ + 2) ∣ 3 ^ (a₀ + 1) - 1 := ⟨_, hmain⟩
    have hord := two_pow_dvd_three_pow_sub_one_ord_w4 (by omega) hdvd
    rw [Nat.add_sub_cancel] at hord
    exact Nat.le_of_dvd (by omega) hord
  have h3lt : 3 ^ (a₀ + 1) < 2 ^ (a₀ + 1 + 1 + d₁) := by
    have h := generalMCircuitPos_three_pow_lt_two_pow c
    have hsum_a : ∑ i : Fin 2, c.a i = a₀ + a₁ := Fin.sum_univ_two c.a
    have hsum_d : ∑ i : Fin 2, c.d i = d₀ + d₁ := Fin.sum_univ_two c.d
    rw [hsum_a, hsum_d, ha1_eq1, hd0_eq1] at h
    rwa [show a₀ + 1 + (1 + d₁) = a₀ + 1 + 1 + d₁ by omega] at h
  have ha0_lt : a₀ + 1 < 2 * (d₁ + 1) := by
    have h9 : 9 ^ (a₀ + 1) < 4 ^ (a₀ + 1) * 4 ^ (d₁ + 1) := by
      have hexp : a₀ + 1 + 1 + d₁ = (a₀ + 1) + (d₁ + 1) := by omega
      calc 9 ^ (a₀ + 1) = (3 ^ (a₀ + 1)) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        _ < (2 ^ (a₀ + 1 + 1 + d₁)) ^ 2 := Nat.pow_lt_pow_left h3lt (by decide)
        _ = 4 ^ (a₀ + 1 + 1 + d₁) := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        _ = 4 ^ (a₀ + 1) * 4 ^ (d₁ + 1) := by rw [hexp, pow_add]
    have h8 : 4 ^ (a₀ + 1) * 2 ^ (a₀ + 1) < 9 ^ (a₀ + 1) := by
      calc 4 ^ (a₀ + 1) * 2 ^ (a₀ + 1) = (4 * 2) ^ (a₀ + 1) := (mul_pow 4 2 _).symm
        _ = 8 ^ (a₀ + 1) := by norm_num
        _ < 9 ^ (a₀ + 1) := Nat.pow_lt_pow_left (by decide) (by omega)
    have h2 : 2 ^ (a₀ + 1) < 2 ^ (2 * (d₁ + 1)) := by
      have h4d : 4 ^ (d₁ + 1) = 2 ^ (2 * (d₁ + 1)) := by rw [pow_mul]; norm_num
      rw [← h4d]; exact Nat.lt_of_mul_lt_mul_left (lt_trans h8 h9)
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2
  have hd1_le2 : d₁ ≤ 2 := by
    by_contra hgt
    have h3 : ∀ n : ℕ, 3 ≤ n → 2 * (n + 1) ≤ 2 ^ n := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
        by_cases h3' : n < 3
        · have hn2 : n = 2 := by omega
          subst hn2; decide
        · have := ih (by omega); rw [pow_succ]; omega
    have := h3 d₁ (by omega); omega
  have ha0_le4 : a₀ ≤ 4 := by omega
  have hfin : a₀ = 1 ∧ d₁ = 1 := by
    interval_cases d₁ <;> interval_cases a₀ <;>
      first | exact ⟨rfl, rfl⟩ | norm_num at hmain
  rcases hfin with ⟨ha0_eq1, hd1_eq1⟩
  have hw1_eq1 : w₁ = 1 := by rw [ha0_eq1] at hstep0; omega
  exact ⟨ha0_eq1, ha1_eq1, hd0_eq1, hd1_eq1, hw1_eq1⟩

/-- **THEOREM 5 (`[IV2]` UNIVERSAL `50%`-DENSITY `k ≥ 1` GENERAL `2`-CIRCUIT COLLAPSE ENGINE)**:
For **EVERY `k ≥ 1`** and **EVERY general `2`-circuit `c : GeneralMCircuitPos 2`** satisfying
`(c.w 0 * 3 ^ c.a 0) % 2 ^ (k + 2) = 2 ^ k + 1` (disjoint union density `∑_{k ≥ 1} 2^{-(k+1)} = 50%`!):
1. **`c.d 0 = k ∧ c.a 1 = 1`** (automatic `1`-step valley collapse, ZERO constant-prefix assumption!);
2. **Exact Denominator Strict Positivity**: `3 ^ (c.a 0 + 1) < 2 ^ (c.a 0 + c.d 1 + k + 1)`;
3. **Exact Collapsed Master Equation**:
   `c.w 0 * (2 ^ (c.a 0 + c.d 1 + k + 1) - 3 ^ (c.a 0 + 1)) = 2 ^ (c.d 1 + k + 1) + 2 ^ k - 3`;
4. **Universal Mod-`3` Lock**: `(2 ^ (c.d 1 + 1) * (c.w 0 * 2 ^ c.a 0 - 1)) % 3 = 1`! -/
theorem universal_k_collapse_general_two_circuit (c : GeneralMCircuitPos 2) {k : ℕ} (hk : 1 ≤ k)
    (hcoll : (c.w ⟨0, by decide⟩ * 3 ^ c.a ⟨0, by decide⟩) % 2 ^ (k + 2) = 2 ^ k + 1) :
    c.d ⟨0, by decide⟩ = k ∧
    c.a ⟨1, by decide⟩ = 1 ∧
    3 ^ (c.a ⟨0, by decide⟩ + 1) < 2 ^ (c.a ⟨0, by decide⟩ + c.d ⟨1, by decide⟩ + k + 1) ∧
    c.w ⟨0, by decide⟩ *
      (2 ^ (c.a ⟨0, by decide⟩ + c.d ⟨1, by decide⟩ + k + 1) - 3 ^ (c.a ⟨0, by decide⟩ + 1)) =
      2 ^ (c.d ⟨1, by decide⟩ + k + 1) + 2 ^ k - 3 ∧
    (2 ^ (c.d ⟨1, by decide⟩ + 1) * (c.w ⟨0, by decide⟩ * 2 ^ c.a ⟨0, by decide⟩ - 1)) % 3 = 1 := by
  set a₀ := c.a ⟨0, by decide⟩
  set a₁ := c.a ⟨1, by decide⟩
  set d₀ := c.d ⟨0, by decide⟩
  set d₁ := c.d ⟨1, by decide⟩
  set w₀ := c.w ⟨0, by decide⟩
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
  -- Write `w₀ * 3^a₀ = 2^(k+2) * q + (2^k + 1)` ⇒ `w₀ * 3^a₀ - 1 = 2^k * (4*q + 1)`!
  set q := (w₀ * 3 ^ a₀) / 2 ^ (k + 2)
  have hdiv : w₀ * 3 ^ a₀ = 2 ^ (k + 2) * q + (2 ^ k + 1) := by
    have hdm := Nat.div_add_mod (w₀ * 3 ^ a₀) (2 ^ (k + 2))
    rw [hcoll] at hdm; exact hdm.symm
  have hfac_lhs : w₀ * 3 ^ a₀ - 1 = 2 ^ k * (4 * q + 1) := by
    have h4 : 2 ^ (k + 2) = 2 ^ k * 4 := by rw [pow_add]; norm_num
    rw [hdiv, h4, Nat.add_sub_assoc (by omega : 1 ≤ 2 ^ k + 1), Nat.add_sub_cancel]; ring
  have hodd_rhs : (w₁ * 2 ^ a₁ - 1) % 2 = 1 := by
    have h2d : 2 ∣ 2 ^ a₁ := by
      calc 2 = 2 ^ 1 := by decide
        _ ∣ 2 ^ a₁ := Nat.pow_dvd_pow 2 ha1_pos
    have h0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h2d w₁)
    have hw1_ge1 : 1 ≤ w₁ := by omega
    have hge2 : 2 ≤ w₁ * 2 ^ a₁ := by
      have := Nat.le_of_dvd (Nat.one_le_pow _ _ (by decide)) h2d; nlinarith
    omega
  have h2eq : 2 ^ k * (4 * q + 1) = 2 ^ d₀ * (w₁ * 2 ^ a₁ - 1) := by rw [← hfac_lhs, hstep0]
  obtain ⟨hd0_eq, hquot_eq⟩ := two_pow_mul_odd_eq (by omega : (4 * q + 1) % 2 = 1) hodd_rhs h2eq
  have hd0_k : d₀ = k := hd0_eq.symm
  have ha1_1 : a₁ = 1 := by
    have hw2_ge1 : 1 ≤ w₁ * 2 ^ a₁ := Nat.mul_pos (by omega) (Nat.one_le_pow _ _ (by decide))
    have hmod4 : (w₁ * 2 ^ a₁) % 4 = 2 := by omega
    by_contra hne
    have h4d : 4 ∣ 2 ^ a₁ := by
      calc 4 = 2 ^ 2 := by decide
        _ ∣ 2 ^ a₁ := Nat.pow_dvd_pow 2 (by omega)
    have h0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h4d w₁)
    omega
  have h3lt : 3 ^ (a₀ + 1) < 2 ^ (a₀ + d₁ + k + 1) := by
    have h := generalMCircuitPos_three_pow_lt_two_pow c
    have hsum_a : ∑ i : Fin 2, c.a i = a₀ + a₁ := Fin.sum_univ_two c.a
    have hsum_d : ∑ i : Fin 2, c.d i = d₀ + d₁ := Fin.sum_univ_two c.d
    rw [hsum_a, hsum_d, ha1_1, hd0_k] at h
    have hexp : a₀ + 1 + (k + d₁) = a₀ + d₁ + k + 1 := by omega
    rwa [hexp] at h
  -- Exact collapsed master equation via `zify` + `linear_combination`:
  have hmaster : w₀ * (2 ^ (a₀ + d₁ + k + 1) - 3 ^ (a₀ + 1)) = 2 ^ (d₁ + k + 1) + 2 ^ k - 3 := by
    rw [hd0_k, ha1_1, pow_one] at hstep0
    rw [ha1_1, pow_one] at hstep1
    have hle1 : 1 ≤ w₀ * 3 ^ a₀ := Nat.mul_pos (by omega) (Nat.one_le_pow _ _ (by decide))
    have hle2 : 1 ≤ w₁ * 2 := by omega
    have hle3 : 1 ≤ w₁ * 3 := by omega
    have hle4 : 1 ≤ w₀ * 2 ^ a₀ := Nat.mul_pos (by omega) (Nat.one_le_pow _ _ (by decide))
    have hleD : 3 ^ (a₀ + 1) ≤ 2 ^ (a₀ + d₁ + k + 1) := le_of_lt h3lt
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
  -- Universal mod-3 lock directly from `hstep1` (with `a₁ = 1`):
  have hmod3 : (2 ^ (d₁ + 1) * (w₀ * 2 ^ a₀ - 1)) % 3 = 1 := by
    rw [ha1_1, pow_one] at hstep1
    have hw1_ge1 : 1 ≤ w₁ := by omega
    have hm2 : (2 ^ d₁ * (w₀ * 2 ^ a₀ - 1)) % 3 = 2 := by rw [← hstep1]; omega
    rw [pow_succ', mul_assoc, Nat.mul_mod, hm2]
  exact ⟨hd0_k, ha1_1, h3lt, hmaster, hmod3⟩

/-- **THEOREM 6 (`[IV2]` UNIVERSAL PRIME-RHS `M_{k, d₁}` COLLAPSED `2`-CIRCUIT CLASSIFICATION — ALL `k ≥ 1, d₁ ≥ 1`)**:
For **EVERY `k ≥ 1`** and **EVERY general `2`-circuit `c : GeneralMCircuitPos 2`** satisfying the
`k`-collapse congruence `w₀ * 3^{a₀} % 2^{k+2} = 2^k + 1`:
If **`M_{k, d₁} = 2 ^ (d₁ + k + 1) + 2 ^ k - 3` is PRIME** (covering ALL Mersenne primes at `k = 1`,
ALL Fermat primes at `k = 2`, AND ALL generalized `2^{d₁+k+1} + 2^k - 3` primes for ALL `k ≥ 3`!),
then **`k = 1` and `c = {1}`** (`a₀ = a₁ = d₀ = d₁ = w₀ = w₁ = 1`, `M_{1, 1} = 7`)! -/
theorem universal_prime_rhs_collapsed_two_circuit_classification (c : GeneralMCircuitPos 2)
    {k : ℕ} (hk : 1 ≤ k)
    (hcoll : (c.w ⟨0, by decide⟩ * 3 ^ c.a ⟨0, by decide⟩) % 2 ^ (k + 2) = 2 ^ k + 1)
    (hprime : Nat.Prime (2 ^ (c.d ⟨1, by decide⟩ + k + 1) + 2 ^ k - 3)) :
    k = 1 ∧ c.a ⟨0, by decide⟩ = 1 ∧ c.a ⟨1, by decide⟩ = 1 ∧
    c.d ⟨0, by decide⟩ = 1 ∧ c.d ⟨1, by decide⟩ = 1 ∧
    c.w ⟨0, by decide⟩ = 1 ∧ c.w ⟨1, by decide⟩ = 1 := by
  obtain ⟨hd0_k, _, h3lt, hmaster, _⟩ := universal_k_collapse_general_two_circuit c hk hcoll
  set a₀ := c.a ⟨0, by decide⟩
  set d₁ := c.d ⟨1, by decide⟩
  set w₀ := c.w ⟨0, by decide⟩
  set D := 2 ^ (a₀ + d₁ + k + 1) - 3 ^ (a₀ + 1)
  set M := 2 ^ (d₁ + k + 1) + 2 ^ k - 3
  have ha0_pos : 1 ≤ a₀ := c.ha_pos ⟨0, by decide⟩
  have hd1_pos : 1 ≤ d₁ := c.hd_pos ⟨1, by decide⟩
  have hD_ne1 : D ≠ 1 := by
    have h8d : 8 ∣ 2 ^ (a₀ + d₁ + k + 1) := by
      calc 8 = 2 ^ 3 := by decide
        _ ∣ 2 ^ (a₀ + d₁ + k + 1) := Nat.pow_dvd_pow 2 (by omega)
    have h80 := Nat.mod_eq_zero_of_dvd h8d
    have h3m8 := three_pow_mod_eight_w4 (a₀ + 1)
    have hsub : D + 3 ^ (a₀ + 1) = 2 ^ (a₀ + d₁ + k + 1) := Nat.sub_add_cancel (le_of_lt h3lt)
    have hm := congrArg (· % 8) hsub
    rw [h80, Nat.add_mod, h3m8] at hm
    split_ifs at hm <;> omega
  have hDdvdM : D ∣ M := ⟨w₀, by rw [mul_comm, hmaster]⟩
  have hDM : D = M := (hprime.eq_one_or_self_of_dvd D hDdvdM).resolve_left hD_ne1
  have hw0_1 : w₀ = 1 := by
    rw [hDM] at hmaster
    exact Nat.eq_of_mul_eq_mul_right hprime.pos (by simpa using hmaster)
  obtain ⟨ha0, ha1, hd0, hd1, hw1⟩ := general_two_circuit_single_mersenne_valley_classification_100pct c hw0_1
  exact ⟨by omega, ha0, ha1, hd0, hd1, hw0_1, hw1⟩

/-- **COROLLARY 6B (`k = 1` ALL-`e` Mersenne Prime-Power Exclusion, ZERO Catalan/Mihăilescu!)**:
At `k = 1` (`w₀ * 3^{a₀} % 8 = 3`), if `2 ^ (d₁ + 2) - 1 = p ^ e` for ANY prime `p` and ANY `e ≥ 1`,
then `c = {1}` ONLY! -/
theorem k_one_collapsed_two_circuit_mersenne_prime_pow_classification (c : GeneralMCircuitPos 2)
    (hcoll : (c.w ⟨0, by decide⟩ * 3 ^ c.a ⟨0, by decide⟩) % 8 = 3)
    {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (hpe : 2 ^ (c.d ⟨1, by decide⟩ + 2) - 1 = p ^ e) :
    c.a ⟨0, by decide⟩ = 1 ∧ c.a ⟨1, by decide⟩ = 1 ∧
    c.d ⟨0, by decide⟩ = 1 ∧ c.d ⟨1, by decide⟩ = 1 ∧
    c.w ⟨0, by decide⟩ = 1 ∧ c.w ⟨1, by decide⟩ = 1 := by
  have hd1_pos : 1 ≤ c.d ⟨1, by decide⟩ := c.hd_pos ⟨1, by decide⟩
  have he1 : e = 1 := by
    by_contra hne
    exact mersenne_ne_prime_pow_ge_two_w4 (by omega) hp (by omega) hpe
  subst he1; rw [pow_one] at hpe
  have hM_eq : 2 ^ (c.d ⟨1, by decide⟩ + 1 + 1) + 2 ^ 1 - 3 = 2 ^ (c.d ⟨1, by decide⟩ + 2) - 1 := by
    rw [show c.d ⟨1, by decide⟩ + 1 + 1 = c.d ⟨1, by decide⟩ + 2 by omega]
    have : 4 ≤ 2 ^ (c.d ⟨1, by decide⟩ + 2) := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (c.d ⟨1, by decide⟩ + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hprime : Nat.Prime (2 ^ (c.d ⟨1, by decide⟩ + 1 + 1) + 2 ^ 1 - 3) := by
    rw [hM_eq, hpe]; exact hp
  obtain ⟨_, ha0, ha1, hd0, hd1, hw0, hw1⟩ :=
    universal_prime_rhs_collapsed_two_circuit_classification c (k := 1) (by decide) hcoll hprime
  exact ⟨ha0, ha1, hd0, hd1, hw0, hw1⟩

end GeneralTwoCircuitCollapseEngine

/-! ## §3. Quadratic-Reciprocity & Fermat-Order Obstructions for `k = 1` and `k = 2` Collapsed `2`-Circuits -/

section QuadraticReciprocityAndFermatOrderObstructions

/-- Generic divisor-lifting lemma: if `S ⊆ ℤ/Mℤ` contains `1`, is closed under multiplication,
and contains every prime factor of `N`, then every positive divisor `D ∣ N` satisfies `S (D % M)`. -/
private lemma dvd_mod_closed {N M : ℕ} (S : ℕ → Prop)
    (h1 : S (1 % M))
    (hmul : ∀ a b, S (a % M) → S (b % M) → S ((a * b) % M))
    (hprimes : ∀ p, p.Prime → p ∣ N → S (p % M)) :
    ∀ D, 0 < D → D ∣ N → S (D % M) := by
  intro D
  induction D using Nat.strongRecOn with
  | ind D ih =>
    intro hDpos hDN
    by_cases hD1 : D = 1
    · subst hD1; exact h1
    · set p := D.minFac
      have hp : p.Prime := Nat.minFac_prime hD1
      have hpD : p ∣ D := Nat.minFac_dvd D
      have hpN : p ∣ N := dvd_trans hpD hDN
      have hq_pos : 0 < D / p := Nat.div_pos (Nat.le_of_dvd hDpos hpD) hp.pos
      have hq_lt : D / p < D := Nat.div_lt_self hDpos hp.one_lt
      have hqD : D / p ∣ D := ⟨p, (Nat.div_mul_cancel hpD).symm⟩
      have hqN : D / p ∣ N := dvd_trans hqD hDN
      have hD_eq : D = p * (D / p) := (Nat.mul_div_cancel' hpD).symm
      rw [hD_eq]
      exact hmul p (D / p) (hprimes p hp hpN) (ih (D / p) hq_lt hq_pos hqN)

/-- Every prime factor `p ∣ 2 ^ (4 * m) + 1` (`m ≥ 1`) satisfies `p % 8 = 1` via `orderOf (2^m : ZMod p) = 8`. -/
private lemma prime_mod8_one_of_dvd_two_pow_four_mul_add_one {m p : ℕ} (hm : 1 ≤ m)
    (hp : p.Prime) (hdvd : p ∣ 2 ^ (4 * m) + 1) : p % 8 = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by
    intro h2; subst h2
    have h2d : 2 ∣ 2 ^ (4 * m) := by
      calc 2 = 2 ^ 1 := by decide
        _ ∣ 2 ^ (4 * m) := Nat.pow_dvd_pow 2 (by omega)
    have h0 := Nat.mod_eq_zero_of_dvd h2d
    have h1 := Nat.mod_eq_zero_of_dvd hdvd
    omega
  have hzero : ((2 ^ (4 * m) + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
  set x : ZMod p := (2 : ZMod p) ^ m
  have hx4 : x ^ 4 = -1 := by
    have hpow : x ^ 4 = ((2 ^ (4 * m) : ℕ) : ZMod p) := by
      simp only [x, ← pow_mul, mul_comm m 4, Nat.cast_pow, Nat.cast_ofNat]
    have hcast : ((2 ^ (4 * m) + 1 : ℕ) : ZMod p) = x ^ 4 + 1 := by
      rw [Nat.cast_add, Nat.cast_one, hpow]
    rw [hcast] at hzero
    exact eq_neg_of_add_eq_zero_left hzero
  have hx8 : x ^ 8 = 1 := by
    calc x ^ 8 = (x ^ 4) ^ 2 := by ring
      _ = (-1 : ZMod p) ^ 2 := by rw [hx4]
      _ = 1 := by ring
  have hneg1_ne1 : (-1 : ZMod p) ≠ 1 := by
    intro h
    have h2z : ((2 : ℕ) : ZMod p) = 0 := by
      have : (2 : ZMod p) = 1 - (-1) := by ring
      rw [Nat.cast_ofNat, this, h, sub_self]
    have h2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2z
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2dvd)
  have hx0 : x ≠ 0 := by
    intro h0
    have : x ^ 4 = 0 := by rw [h0]; norm_num
    rw [hx4] at this
    exact one_ne_zero (neg_eq_zero.mp this)
  have hord_dvd8 : orderOf x ∣ 8 := orderOf_dvd_of_pow_eq_one hx8
  have hord_ndvd4 : ¬(orderOf x ∣ 4) := by
    intro hd
    have : x ^ 4 = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
    rw [hx4] at this
    exact hneg1_ne1 this
  have hord_eq8 : orderOf x = 8 := by
    have hle8 : orderOf x ≤ 8 := Nat.le_of_dvd (by decide) hord_dvd8
    have hpos : 0 < orderOf x := Nat.pos_of_dvd_of_pos hord_dvd8 (by decide)
    set o := orderOf x
    interval_cases o <;> simp_all
  have hfermat : x ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx0
  have h8dvd : 8 ∣ p - 1 := hord_eq8 ▸ orderOf_dvd_of_pow_eq_one hfermat
  have hp_ge2 : 2 ≤ p := hp.two_le
  omega

/-- Every prime factor of `2 ^ (2 ^ t) - 1` (`t ≥ 2`) is `3`, `5`, or `≡ 1 (mod 8)`. -/
private lemma prime_dvd_two_pow_two_pow_sub_one {t p : ℕ} (hp : p.Prime)
    (hdvd : p ∣ 2 ^ (2 ^ t) - 1) : p = 3 ∨ p = 5 ∨ p % 8 = 1 := by
  induction t with
  | zero =>
    have : p ∣ 1 := by simpa using hdvd
    exact absurd (Nat.le_of_dvd (by decide) this) (by have := hp.two_le; omega)
  | succ t ih =>
    cases t with
    | zero =>
      have h3 : p ∣ 3 := by simpa using hdvd
      left; exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3
    | succ t' =>
      cases t' with
      | zero =>
        have h15 : p ∣ 3 * 5 := by simpa using hdvd
        rcases hp.dvd_mul.mp h15 with h3 | h5
        · left; exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3
        · right; left; exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h5
      | succ t'' =>
        set u := t'' + 2
        have hfac : 2 ^ (2 ^ (u + 1)) - 1 = (2 ^ (2 ^ u) - 1) * (2 ^ (2 ^ u) + 1) := by
          have hge1 : 1 ≤ 2 ^ (2 ^ u) := Nat.one_le_pow _ _ (by decide)
          have hge1' : 1 ≤ 2 ^ (2 ^ (u + 1)) := Nat.one_le_pow _ _ (by decide)
          zify [hge1, hge1']
          rw [show 2 ^ (u + 1) = 2 ^ u * 2 by rw [pow_succ], pow_mul]
          ring
        rw [hfac] at hdvd
        rcases hp.dvd_mul.mp hdvd with hl | hr
        · exact ih hl
        · right; right
          have h4m : 2 ^ u = 4 * 2 ^ t'' := by
            rw [show u = 2 + t'' by omega, pow_add]; norm_num
          rw [h4m] at hr
          exact prime_mod8_one_of_dvd_two_pow_four_mul_add_one (Nat.one_le_pow _ _ (by decide)) hp hr

/-- Every prime factor `p ∣ 2 ^ m - 1` (`m` odd) satisfies `p % 8 = 1 ∨ p % 8 = 7` via QR `(2/p) = +1`. -/
private lemma prime_mod8_one_or_seven_of_dvd_two_pow_odd_sub_one {m p : ℕ} (hm : m % 2 = 1)
    (hp : p.Prime) (hdvd : p ∣ 2 ^ m - 1) : p % 8 = 1 ∨ p % 8 = 7 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by
    intro h2; subst h2
    have h2d : 2 ∣ 2 ^ m := by
      calc 2 = 2 ^ 1 := by decide
        _ ∣ 2 ^ m := Nat.pow_dvd_pow 2 (by omega)
    have h0 := Nat.mod_eq_zero_of_dvd h2d
    have h1 := Nat.mod_eq_zero_of_dvd hdvd
    have hge2 : 2 ≤ 2 ^ m := Nat.le_of_dvd (Nat.one_le_pow _ _ (by decide)) h2d
    omega
  have hge1 : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by decide)
  have h2m_one : (2 : ZMod p) ^ m = 1 := by
    have hzero : ((2 ^ m - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
    have hcast : ((2 ^ m - 1 : ℕ) : ZMod p) = (2 : ZMod p) ^ m - 1 := by
      rw [Nat.cast_sub hge1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [hcast] at hzero
    exact sub_eq_zero.mp hzero
  have hsq : IsSquare (2 : ZMod p) := by
    refine ⟨(2 : ZMod p) ^ (m / 2 + 1), ?_⟩
    rw [← pow_add, show m / 2 + 1 + (m / 2 + 1) = m + 1 by omega, pow_succ, h2m_one, one_mul]
  exact (ZMod.exists_sq_eq_two_iff hp2).mp hsq

/-- Every prime factor `p ∣ 2 ^ m + 1` (`m` odd) satisfies `p % 8 = 1 ∨ p % 8 = 3` via QR `(-2/p) = +1`. -/
private lemma prime_mod8_one_or_three_of_dvd_two_pow_odd_add_one {m p : ℕ} (hm : m % 2 = 1)
    (hp : p.Prime) (hdvd : p ∣ 2 ^ m + 1) : p % 8 = 1 ∨ p % 8 = 3 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by
    intro h2; subst h2
    have h2d : 2 ∣ 2 ^ m := by
      calc 2 = 2 ^ 1 := by decide
        _ ∣ 2 ^ m := Nat.pow_dvd_pow 2 (by omega)
    have h0 := Nat.mod_eq_zero_of_dvd h2d
    have h1 := Nat.mod_eq_zero_of_dvd hdvd
    omega
  have h2m_neg1 : (2 : ZMod p) ^ m = -1 := by
    have hzero : ((2 ^ m + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
    have hcast : ((2 ^ m + 1 : ℕ) : ZMod p) = (2 : ZMod p) ^ m + 1 := by
      rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [hcast] at hzero
    exact eq_neg_of_add_eq_zero_left hzero
  have hsq : IsSquare (-2 : ZMod p) := by
    refine ⟨(2 : ZMod p) ^ (m / 2 + 1), ?_⟩
    rw [← pow_add, show m / 2 + 1 + (m / 2 + 1) = m + 1 by omega, pow_succ, h2m_neg1, neg_one_mul]
  exact (ZMod.exists_sq_eq_neg_two_iff hp2).mp hsq

/-- Every prime factor `p ∣ 2 ^ (2 * u) + 1` (`u ≥ 1`) satisfies `p % 4 = 1` via `(-1/p) = +1`. -/
private lemma prime_mod4_one_of_dvd_two_pow_even_add_one {u p : ℕ} (hu : 1 ≤ u)
    (hp : p.Prime) (hdvd : p ∣ 2 ^ (2 * u) + 1) : p % 4 = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_odd : p % 2 = 1 := by
    by_contra h
    have hp2 : p = 2 := (Nat.Prime.eq_two_or_odd hp).resolve_right (by omega)
    subst hp2
    have h2d : 2 ∣ 2 ^ (2 * u) := by
      calc 2 = 2 ^ 1 := by decide
        _ ∣ 2 ^ (2 * u) := Nat.pow_dvd_pow 2 (by omega)
    have h0 := Nat.mod_eq_zero_of_dvd h2d
    have h1 := Nat.mod_eq_zero_of_dvd hdvd
    omega
  have h2u_neg1 : (2 : ZMod p) ^ (2 * u) = -1 := by
    have hzero : ((2 ^ (2 * u) + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
    have hcast : ((2 ^ (2 * u) + 1 : ℕ) : ZMod p) = (2 : ZMod p) ^ (2 * u) + 1 := by
      rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [hcast] at hzero
    exact eq_neg_of_add_eq_zero_left hzero
  have hsq : IsSquare (-1 : ZMod p) := by
    refine ⟨(2 : ZMod p) ^ u, ?_⟩
    rw [← pow_add, ← two_mul, h2u_neg1]
  have hne3 : p % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff.mp hsq
  omega

/-- **THEOREM 7 (`k = 1` ALL-`t` FERMAT POWER-OF-TWO DROP `d₁ + 2 = 2^t` EXCLUSION — BRAND-NEW!)**:
For **EVERY `t ≥ 2`** and **EVERY general `2`-circuit `c : GeneralMCircuitPos 2`** satisfying
`w₀ * 3^{a₀} % 8 = 3` (`k = 1`) and `c.d 1 + 2 = 2 ^ t` (`d₁ ∈ {2, 6, 14, 30, 62, ...}`):
**`False`**! (ALL `a₀, w₀, w₁, K` completely unbounded; falsified over `ℤ_{(2)}` at `t = 2` by `{7/23, 11/23}`!) -/
theorem k_one_collapsed_two_circuit_fermat_pow_two_drop_empty (c : GeneralMCircuitPos 2)
    (hcoll : (c.w ⟨0, by decide⟩ * 3 ^ c.a ⟨0, by decide⟩) % 8 = 3)
    {t : ℕ} (ht : 2 ≤ t) (hd1_pow : c.d ⟨1, by decide⟩ + 2 = 2 ^ t) : False := by
  obtain ⟨_, _, h3lt, hmaster, _⟩ := universal_k_collapse_general_two_circuit c (k := 1) (by decide) hcoll
  set a₀ := c.a ⟨0, by decide⟩
  set d₁ := c.d ⟨1, by decide⟩
  set w₀ := c.w ⟨0, by decide⟩
  set D := 2 ^ (a₀ + d₁ + 1 + 1) - 3 ^ (a₀ + 1)
  have ha0_pos : 1 ≤ a₀ := c.ha_pos ⟨0, by decide⟩
  have hd1_pos : 1 ≤ d₁ := c.hd_pos ⟨1, by decide⟩
  have hDpos : 0 < D := by omega
  have hM_eq : 2 ^ (d₁ + 1 + 1) + 2 ^ 1 - 3 = 2 ^ (2 ^ t) - 1 := by
    have he : d₁ + 1 + 1 = 2 ^ t := by omega
    rw [he]
    have h4 : 4 ≤ 2 ^ (2 ^ t) := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (2 ^ t) := Nat.pow_le_pow_right (by decide) (by
          calc 2 ≤ 2 ^ 2 := by decide
            _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) ht)
    omega
  rw [hM_eq] at hmaster
  have hDdvd : D ∣ 2 ^ (2 ^ t) - 1 := ⟨w₀, by rw [mul_comm, hmaster]⟩
  -- `3 ∤ D` ALWAYS (since `3 ∣ 3^(a₀+1)` and `3 ∤ 2^S`):
  have h3ndvd : ¬(3 ∣ D) := by
    intro h3D
    have hsub : D + 3 ^ (a₀ + 1) = 2 ^ (a₀ + d₁ + 1 + 1) := Nat.sub_add_cancel (le_of_lt h3lt)
    have h3p : 3 ∣ 3 ^ (a₀ + 1) := by
      calc 3 = 3 ^ 1 := by decide
        _ ∣ 3 ^ (a₀ + 1) := Nat.pow_dvd_pow 3 (by omega)
    have h3_2pow : 3 ∣ 2 ^ (a₀ + d₁ + 1 + 1) := hsub ▸ dvd_add h3D h3p
    have hm := Nat.mod_eq_zero_of_dvd h3_2pow
    rw [two_pow_mod_three_w4] at hm
    split_ifs at hm
  -- `D % 8`: `7` if `a₀ + 1` even, `5` if `a₀ + 1` odd!
  have h8d : 8 ∣ 2 ^ (a₀ + d₁ + 1 + 1) := by
    calc 8 = 2 ^ 3 := by decide
      _ ∣ 2 ^ (a₀ + d₁ + 1 + 1) := Nat.pow_dvd_pow 2 (by omega)
  have h80 := Nat.mod_eq_zero_of_dvd h8d
  have hsub : D + 3 ^ (a₀ + 1) = 2 ^ (a₀ + d₁ + 1 + 1) := Nat.sub_add_cancel (le_of_lt h3lt)
  have hDmod8 : D % 8 = if (a₀ + 1) % 2 = 0 then 7 else 5 := by
    have hm := congrArg (· % 8) hsub
    rw [h80, Nat.add_mod, three_pow_mod_eight_w4] at hm
    split_ifs at hm ⊢ <;> omega
  by_cases hpar : (a₀ + 1) % 2 = 0
  · -- Even `a₀ + 1` ⇒ `D % 8 = 7`, impossible since every prime factor of `D` is `5` or `≡ 1 (mod 8)`!
    have hD7 : D % 8 = 7 := by rw [hDmod8]; simp [hpar]
    have hD15 : D % 8 = 1 ∨ D % 8 = 5 := by
      apply dvd_mod_closed (N := D) (M := 8) (fun r => r = 1 ∨ r = 5)
      · left; decide
      · intro x y hx hy
        rw [Nat.mul_mod]
        rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy] <;> decide
      · intro p hp hpD
        rcases prime_dvd_two_pow_two_pow_sub_one hp (dvd_trans hpD hDdvd) with rfl | rfl | h1
        · exact absurd hpD h3ndvd
        · right; decide
        · left; exact h1
      · exact hDpos
      · exact dvd_refl D
    omega
  · -- Odd `a₀ + 1`: `5 ∤ D` too (since `4 ∣ 2^t`!), forcing `D % 8 = 1`, contradicting `D % 8 = 5`!
    have hD5 : D % 8 = 5 := by rw [hDmod8]; simp [hpar]
    have h5ndvd : ¬(5 ∣ D) := by
      intro h5D
      have h4_2t : 4 ∣ 2 ^ t := by
        calc 4 = 2 ^ 2 := by decide
          _ ∣ 2 ^ t := Nat.pow_dvd_pow 2 ht
      rcases h4_2t with ⟨r, hr⟩
      have hexp2 : a₀ + d₁ + 1 + 1 = a₀ + 4 * r := by omega
      have h2pow_mod5 : 2 ^ (a₀ + d₁ + 1 + 1) % 5 = 2 ^ a₀ % 5 := by
        rw [hexp2, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (2 ^ 4)]
        norm_num
      have h2m5 : 2 ^ a₀ % 5 = if a₀ % 4 = 0 then 1 else if a₀ % 4 = 1 then 2 else if a₀ % 4 = 2 then 4 else 3 := by
        have hper : 2 ^ a₀ % 5 = 2 ^ (a₀ % 4) % 5 := by
          have hd := (Nat.div_add_mod a₀ 4).symm
          conv_lhs => rw [hd, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (2 ^ 4)]
          norm_num
        rw [hper]
        have hlt4 : a₀ % 4 < 4 := Nat.mod_lt a₀ (by decide)
        set rem := a₀ % 4
        interval_cases rem <;> decide
      have h3m5 : 3 ^ (a₀ + 1) % 5 = if a₀ % 4 = 0 then 3 else if a₀ % 4 = 1 then 4 else if a₀ % 4 = 2 then 2 else 1 := by
        have hper : 3 ^ (a₀ + 1) % 5 = 3 ^ ((a₀ + 1) % 4) % 5 := by
          have hd := (Nat.div_add_mod (a₀ + 1) 4).symm
          conv_lhs => rw [hd, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (3 ^ 4)]
          norm_num
        rw [hper]
        have hlt4 : a₀ % 4 < 4 := Nat.mod_lt a₀ (by decide)
        set rem := a₀ % 4
        have hrem1 : (a₀ + 1) % 4 = (rem + 1) % 4 := by omega
        rw [hrem1]
        interval_cases rem <;> decide
      have hD50 := Nat.mod_eq_zero_of_dvd h5D
      have hm5 := congrArg (· % 5) hsub
      rw [h2pow_mod5, Nat.add_mod, hD50, zero_add, Nat.mod_mod, h2m5, h3m5] at hm5
      have ha0_even : a₀ % 2 = 0 := by omega
      have hrem_even : a₀ % 4 = 0 ∨ a₀ % 4 = 2 := by omega
      rcases hrem_even with h0 | h2
      · simp [h0] at hm5
      · simp [h2] at hm5
    have hD1 : D % 8 = 1 := by
      apply dvd_mod_closed (N := D) (M := 8) (fun r => r = 1)
      · decide
      · intro x y hx hy; rw [Nat.mul_mod, hx, hy]
      · intro p hp hpD
        rcases prime_dvd_two_pow_two_pow_sub_one hp (dvd_trans hpD hDdvd) with rfl | rfl | h1
        · exact absurd hpD h3ndvd
        · exact absurd hpD h5ndvd
        · exact h1
      · exact hDpos
      · exact dvd_refl D
    omega

/-- **THEOREM 8 (`k = 1` ODD/EVEN DROP QUADRATIC-RECIPROCITY DICHOTOMY — `91.7%` `w₀` KILL FOR ODD `d₁`!)**:
For **EVERY general `2`-circuit `c : GeneralMCircuitPos 2`** with `w₀ * 3^{a₀} % 8 = 3` (`k = 1`):
1. If **`d₁` is ODD**: **`a₀ % 2 = 1 ∧ w₀ % 24 = 1`** (killing `11/12 = 91.7%` of all odd `w₀`
   and `50%` of all `a₀` simultaneously via Quadratic Reciprocity `(2/p) = +1`!);
2. If **`d₁` is EVEN**: **`3 ∣ w₀`** (killing `100%` of all coprime-to-`3` `w₀`!)! -/
theorem k_one_collapsed_two_circuit_odd_even_drop_qr_dichotomy (c : GeneralMCircuitPos 2)
    (hcoll : (c.w ⟨0, by decide⟩ * 3 ^ c.a ⟨0, by decide⟩) % 8 = 3) :
    (c.d ⟨1, by decide⟩ % 2 = 1 →
      c.a ⟨0, by decide⟩ % 2 = 1 ∧ c.w ⟨0, by decide⟩ % 24 = 1) ∧
    (c.d ⟨1, by decide⟩ % 2 = 0 →
      3 ∣ c.w ⟨0, by decide⟩) := by
  obtain ⟨_, _, h3lt, hmaster, _⟩ := universal_k_collapse_general_two_circuit c (k := 1) (by decide) hcoll
  set a₀ := c.a ⟨0, by decide⟩
  set d₁ := c.d ⟨1, by decide⟩
  set w₀ := c.w ⟨0, by decide⟩
  set D := 2 ^ (a₀ + d₁ + 1 + 1) - 3 ^ (a₀ + 1)
  have ha0_pos : 1 ≤ a₀ := c.ha_pos ⟨0, by decide⟩
  have hd1_pos : 1 ≤ d₁ := c.hd_pos ⟨1, by decide⟩
  have hDpos : 0 < D := by omega
  have hM_eq : 2 ^ (d₁ + 1 + 1) + 2 ^ 1 - 3 = 2 ^ (d₁ + 2) - 1 := by
    rw [show d₁ + 1 + 1 = d₁ + 2 by omega]
    have h4 : 4 ≤ 2 ^ (d₁ + 2) := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (d₁ + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  rw [hM_eq] at hmaster
  have hDdvd : D ∣ 2 ^ (d₁ + 2) - 1 := ⟨w₀, by rw [mul_comm, hmaster]⟩
  have hsub : D + 3 ^ (a₀ + 1) = 2 ^ (a₀ + d₁ + 1 + 1) := Nat.sub_add_cancel (le_of_lt h3lt)
  constructor
  · intro hd1_odd
    have hD17 : D % 8 = 1 ∨ D % 8 = 7 := by
      apply dvd_mod_closed (N := 2 ^ (d₁ + 2) - 1) (M := 8) (fun r => r = 1 ∨ r = 7)
      · left; decide
      · intro x y hx hy
        rw [Nat.mul_mod]
        rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy] <;> decide
      · intro p hp hpN
        exact prime_mod8_one_or_seven_of_dvd_two_pow_odd_sub_one (by omega) hp hpN
      · exact hDpos
      · exact hDdvd
    have h8d : 8 ∣ 2 ^ (a₀ + d₁ + 1 + 1) := by
      calc 8 = 2 ^ 3 := by decide
        _ ∣ 2 ^ (a₀ + d₁ + 1 + 1) := Nat.pow_dvd_pow 2 (by omega)
    have h80 := Nat.mod_eq_zero_of_dvd h8d
    have hm8 := congrArg (· % 8) hsub
    rw [h80, Nat.add_mod, three_pow_mod_eight_w4] at hm8
    have ha0_odd : a₀ % 2 = 1 := by split_ifs at hm8 <;> omega
    have hw0_mod8 : w₀ % 8 = 1 := by
      have h3m8 : 3 ^ a₀ % 8 = 3 := by rw [three_pow_mod_eight_w4]; simp [ha0_odd]
      have hmul : (w₀ * 3 ^ a₀) % 8 = (w₀ % 8 * 3) % 8 := by rw [Nat.mul_mod, h3m8]
      rw [hcoll] at hmul
      omega
    have hD_mod3 : D % 3 = 1 := by
      have h3p : 3 ^ (a₀ + 1) % 3 = 0 := by
        exact Nat.mod_eq_zero_of_dvd (by
          calc 3 = 3 ^ 1 := by decide
            _ ∣ 3 ^ (a₀ + 1) := Nat.pow_dvd_pow 3 (by omega))
      have hm3 := congrArg (· % 3) hsub
      rw [two_pow_mod_three_w4, Nat.add_mod, h3p, add_zero, Nat.mod_mod] at hm3
      have hev : (a₀ + d₁ + 1 + 1) % 2 = 0 := by omega
      simp [hev] at hm3; exact hm3
    have hM_mod3 : (2 ^ (d₁ + 2) - 1) % 3 = 1 := by
      have h2m := two_pow_mod_three_w4 (d₁ + 2)
      have hodd2 : (d₁ + 2) % 2 = 1 := by omega
      have hge2 : 2 ≤ 2 ^ (d₁ + 2) := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ (d₁ + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      simp [hodd2] at h2m; omega
    have hw0_mod3 : w₀ % 3 = 1 := by
      have hm3 := congrArg (· % 3) hmaster
      rw [Nat.mul_mod, hD_mod3, mul_one, Nat.mod_mod, hM_mod3] at hm3
      exact hm3
    exact ⟨ha0_odd, by omega⟩
  · intro hd1_even
    have h3M : 3 ∣ 2 ^ (d₁ + 2) - 1 := by
      have h2m := two_pow_mod_three_w4 (d₁ + 2)
      have hev : (d₁ + 2) % 2 = 0 := by omega
      have hge1 : 1 ≤ 2 ^ (d₁ + 2) := Nat.one_le_pow _ _ (by decide)
      simp [hev] at h2m
      exact Nat.dvd_of_mod_eq_zero (by omega)
    have h3ndvdD : ¬(3 ∣ D) := by
      intro h3D
      have h3p : 3 ∣ 3 ^ (a₀ + 1) := by
        calc 3 = 3 ^ 1 := by decide
          _ ∣ 3 ^ (a₀ + 1) := Nat.pow_dvd_pow 3 (by omega)
      have hm := Nat.mod_eq_zero_of_dvd (hsub ▸ dvd_add h3D h3p)
      rw [two_pow_mod_three_w4] at hm
      split_ifs at hm
    rw [← hmaster] at h3M
    exact (Nat.prime_three.dvd_mul.mp h3M).resolve_right h3ndvdD

/-- **THEOREM 9 (`k = 2` `75%`-DENSITY DROP KILL + `w₀ % 120 = 5` LOCK — `99.58%` COMBINED KILL!)**:
For **EVERY general `2`-circuit `c : GeneralMCircuitPos 2`** with `w₀ * 3^{a₀} % 16 = 5` (`k = 2`,
where `M_{2, d₁} = 2 ^ (d₁ + 3) + 1`):
1. **ALL EVEN `d₁` (`50%`) → `False`** (via Quadratic Reciprocity `(-2/p) = +1 ⇒ D % 8 ∈ {1, 3}`);
2. **ALL `d₁ % 4 = 1` (`25%`, incl. ALL Fermat numbers `F_t = 2^{2^t} + 1`, prime OR composite!) → `False`**
   (via `orderOf (2^m : ZMod p) = 8 ⇒ D % 8 = 1`);
3. **Remaining `d₁ % 4 = 3` (`25%`)**: forces **`a₀ % 2 = 0 ∧ D % 8 = 5 ∧ ¬(5 ∣ D) ∧ w₀ % 120 = 5`**
   (`98.33%` of all odd `w₀` killed even on the surviving `25%` of `d₁`!)! -/
theorem k_two_collapsed_two_circuit_seventy_five_pct_drop_kill_and_mod120_lock
    (c : GeneralMCircuitPos 2)
    (hcoll : (c.w ⟨0, by decide⟩ * 3 ^ c.a ⟨0, by decide⟩) % 16 = 5) :
    c.d ⟨1, by decide⟩ % 4 = 3 ∧
    c.a ⟨0, by decide⟩ % 2 = 0 ∧
    (2 ^ (c.a ⟨0, by decide⟩ + c.d ⟨1, by decide⟩ + 3) - 3 ^ (c.a ⟨0, by decide⟩ + 1)) % 8 = 5 ∧
    ¬(5 ∣ 2 ^ (c.a ⟨0, by decide⟩ + c.d ⟨1, by decide⟩ + 3) - 3 ^ (c.a ⟨0, by decide⟩ + 1)) ∧
    c.w ⟨0, by decide⟩ % 120 = 5 := by
  obtain ⟨_, _, h3lt, hmaster, hmod3⟩ :=
    universal_k_collapse_general_two_circuit c (k := 2) (by decide) hcoll
  set a₀ := c.a ⟨0, by decide⟩
  set d₁ := c.d ⟨1, by decide⟩
  set w₀ := c.w ⟨0, by decide⟩
  set D := 2 ^ (a₀ + d₁ + 3) - 3 ^ (a₀ + 1)
  have ha0_pos : 1 ≤ a₀ := c.ha_pos ⟨0, by decide⟩
  have hd1_pos : 1 ≤ d₁ := c.hd_pos ⟨1, by decide⟩
  have h3lt' : 3 ^ (a₀ + 1) < 2 ^ (a₀ + d₁ + 3) := by
    have : a₀ + d₁ + 2 + 1 = a₀ + d₁ + 3 := by omega
    rwa [← this]
  have hDpos : 0 < D := by omega
  have hmaster' : w₀ * D = 2 ^ (d₁ + 3) + 1 := by
    have h2 : 2 ^ (d₁ + 2 + 1) + 2 ^ 2 - 3 = 2 ^ (d₁ + 3) + 1 :=
      Nat.add_sub_assoc (by decide : 3 ≤ 2 ^ 2) (2 ^ (d₁ + 3))
    rw [h2] at hmaster; exact hmaster
  have hDdvd : D ∣ 2 ^ (d₁ + 3) + 1 := ⟨w₀, by rw [mul_comm, hmaster']⟩
  have hsub : D + 3 ^ (a₀ + 1) = 2 ^ (a₀ + d₁ + 3) := Nat.sub_add_cancel (le_of_lt h3lt')
  have h8d : 8 ∣ 2 ^ (a₀ + d₁ + 3) := by
    calc 8 = 2 ^ 3 := by decide
      _ ∣ 2 ^ (a₀ + d₁ + 3) := Nat.pow_dvd_pow 2 (by omega)
  have h80 := Nat.mod_eq_zero_of_dvd h8d
  have hDmod8 : D % 8 = if (a₀ + 1) % 2 = 0 then 7 else 5 := by
    have hm := congrArg (· % 8) hsub
    rw [h80, Nat.add_mod, three_pow_mod_eight_w4] at hm
    split_ifs at hm ⊢ <;> omega
  have hD57 : D % 8 = 5 ∨ D % 8 = 7 := by split_ifs at hDmod8 <;> omega
  -- Part 1: Rule out `d₁ % 2 = 0` (`d₁ + 3` odd ⇒ `D % 8 ∈ {1, 3}`, contradiction!).
  have hd1_odd : d₁ % 2 = 1 := by
    by_contra hev
    have hm_odd : (d₁ + 3) % 2 = 1 := by omega
    have hD13 : D % 8 = 1 ∨ D % 8 = 3 := by
      apply dvd_mod_closed (N := 2 ^ (d₁ + 3) + 1) (M := 8) (fun r => r = 1 ∨ r = 3)
      · left; decide
      · intro x y hx hy
        rw [Nat.mul_mod]
        rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy] <;> decide
      · intro p hp hpN
        exact prime_mod8_one_or_three_of_dvd_two_pow_odd_add_one hm_odd hp hpN
      · exact hDpos
      · exact hDdvd
    omega
  -- Part 2: Rule out `d₁ % 4 = 1` (`d₁ + 3 = 4 * m` ⇒ `D % 8 = 1`, contradiction!).
  have hd1_mod4 : d₁ % 4 = 3 := by
    by_contra hne3
    have h1 : d₁ % 4 = 1 := by omega
    set m := (d₁ + 3) / 4
    have h4m : d₁ + 3 = 4 * m := by omega
    rw [h4m] at hDdvd
    have hD1 : D % 8 = 1 := by
      apply dvd_mod_closed (N := 2 ^ (4 * m) + 1) (M := 8) (fun r => r = 1)
      · decide
      · intro x y hx hy; rw [Nat.mul_mod, hx, hy]
      · intro p hp hpN
        exact prime_mod8_one_of_dvd_two_pow_four_mul_add_one (by omega) hp hpN
      · exact hDpos
      · exact hDdvd
    omega
  -- Part 3: For `d₁ % 4 = 3`, write `d₁ + 3 = 2 * u` (`u` odd ≥ 3): `D % 4 = 1 ⇒ a₀` even, `D % 8 = 5`!
  set u := (d₁ + 3) / 2
  have h2u : d₁ + 3 = 2 * u := by omega
  have hu_odd : u % 2 = 1 := by omega
  have hu_pos : 1 ≤ u := by omega
  have hDmod4 : D % 4 = 1 := by
    rw [h2u] at hDdvd
    apply dvd_mod_closed (N := 2 ^ (2 * u) + 1) (M := 4) (fun r => r = 1)
    · decide
    · intro x y hx hy; rw [Nat.mul_mod, hx, hy]
    · intro p hp hpN
      exact prime_mod4_one_of_dvd_two_pow_even_add_one hu_pos hp hpN
    · exact hDpos
    · exact hDdvd
  have ha0_even : a₀ % 2 = 0 := by
    by_contra hodd
    have hpar : (a₀ + 1) % 2 = 0 := by omega
    have hD7 : D % 8 = 7 := by rw [hDmod8]; simp [hpar]
    omega
  have hD5 : D % 8 = 5 := by
    have hpar : (a₀ + 1) % 2 ≠ 0 := by omega
    rw [hDmod8]; simp [hpar]
  -- Prove `¬(5 ∣ D)`: write `a₀ = 2 * r`, `2^(2r+2u) = 4^(r+u)`, `3^(2r+1) = 3 * 9^r`!
  have h5ndvdD : ¬(5 ∣ D) := by
    intro h5D
    set r := a₀ / 2
    have ha0_2r : a₀ = 2 * r := by omega
    have h2S : 2 ^ (a₀ + d₁ + 3) = 4 ^ (r + u) := by
      rw [show a₀ + d₁ + 3 = 2 * (r + u) by omega, pow_mul]; norm_num
    have h3K : 3 ^ (a₀ + 1) = 3 * 9 ^ r := by
      rw [ha0_2r, pow_succ', pow_mul]; norm_num
    have hD50 := Nat.mod_eq_zero_of_dvd h5D
    have hm5 := congrArg (· % 5) hsub
    rw [h2S, h3K, Nat.add_mod, hD50, zero_add, Nat.mod_mod, Nat.mul_mod,
        four_pow_mod_five_w4, nine_pow_mod_five_w4] at hm5
    have hflip : (r + u) % 2 = if r % 2 = 0 then 1 else 0 := by split_ifs <;> omega
    by_cases hr0 : r % 2 = 0
    · simp [hr0, hflip] at hm5
    · have hr1 : (r + u) % 2 = 0 := by omega
      simp [hr0, hr1] at hm5
  -- Prove `5 ∣ w₀` from `5 ∣ 2^(2u) + 1 = w₀ * D` and `¬(5 ∣ D)`:
  have h5w0 : 5 ∣ w₀ := by
    have h5M : 5 ∣ 2 ^ (d₁ + 3) + 1 := by
      rw [h2u, pow_mul]
      have h4u : (2 ^ 2) ^ u % 5 = 4 := by
        have : (2 : ℕ) ^ 2 = 4 := by decide
        rw [this, four_pow_mod_five_w4]; simp [hu_odd]
      exact Nat.dvd_of_mod_eq_zero (by omega)
    rw [← hmaster'] at h5M
    exact ((by decide : Nat.Prime 5).dvd_mul.mp h5M).resolve_right h5ndvdD
  -- Combine `w₀ % 8 = 5`, `w₀ % 5 = 0`, and `w₀ % 3 = 2` ⇒ `w₀ % 120 = 5`!
  have hw0_mod8 : w₀ % 8 = 5 := by
    have h3m8 : 3 ^ a₀ % 8 = 1 := by rw [three_pow_mod_eight_w4]; simp [ha0_even]
    have hm8 : (w₀ * 3 ^ a₀) % 8 = 5 := by omega
    rw [Nat.mul_mod, h3m8, mul_one, Nat.mod_mod] at hm8
    exact hm8
  have hw0_mod3 : w₀ % 3 = 2 := by
    have h2d : 2 ^ (d₁ + 1) % 3 = 1 := by
      rw [two_pow_mod_three_w4]; simp [show (d₁ + 1) % 2 = 0 by omega]
    have h2a : 2 ^ a₀ % 3 = 1 := by
      rw [two_pow_mod_three_w4]; simp [ha0_even]
    have hw0_pos : 1 ≤ w₀ := by omega
    have hge1 : 1 ≤ w₀ * 2 ^ a₀ := Nat.mul_pos hw0_pos (Nat.one_le_pow _ _ (by decide))
    rw [Nat.mul_mod, h2d, one_mul, Nat.mod_mod] at hmod3
    have hmul3 : (w₀ * 2 ^ a₀) % 3 = w₀ % 3 := by rw [Nat.mul_mod, h2a, mul_one, Nat.mod_mod]
    omega
  have hw0_mod5 : w₀ % 5 = 0 := Nat.mod_eq_zero_of_dvd h5w0
  exact ⟨hd1_mod4, ha0_even, hD5, h5ndvdD, by omega⟩

end QuadraticReciprocityAndFermatOrderObstructions

/-! ## §4. Double Brutal Falsification Contrast (`3x - 1` & Positive `ℤ_{(2)}` Rational Cycles) & Wave 4 Master -/

section DoubleFalsificationAndMaster

/-- Explicit `ℤ_{(2)}` positive rational collapsed `2`-circuit (`a₁ = 1`, `d₀ = k`) witnessing why
every `ℤ`-integrality obstruction (`d₁ + 2 = 2^t`, prime `M_{k, d₁}`, `k = 2` `d₁ % 4 = 1`)
genuinely fails over `ℤ_{(2)}`! -/
structure RatCollapsedTwoCircuit (k a₀ d₁ : ℕ) where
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
  hstep1 : w₁ * 3 - 1 = (2 : ℚ) ^ d₁ * x₀

/-- **THEOREM 10 (DOUBLE BRUTAL FALSIFICATION CONTRAST — `3x - 1` & POSITIVE `ℤ_{(2)}` RATIONAL CYCLES)**:
Certifies that EVERY Wave 4 obstruction passes the mandatory brutal falsification filter:
1. **`3x - 1` `{5, 7}` (`GeneralMCircuitNeg 1`)**: Nontrivial `m₀ = 3^0 = 1` constant-prefix
   `1`-circuit (`a₀ = 2, d₀ = 1, w₀ = 1`), falsifying Theorem 3 (`const_prefix_m_circuit_three_pow`)
   under `3x - 1`!
2. **`3x - 1` `{17..91}` (`GeneralMCircuitNeg 2`)**: Nontrivial `2`-circuit with `w₀ = 1, a₀ = 4`
   (`x₀ = 17`) AND `w₁ = 5 % 8 = 5, d₁ = 3 > 2`, falsifying BOTH Theorem 4 (`100%` Mersenne-valley
   `2`-circuit kill) AND Theorem 2's mod-`8` `d_i ≤ 2` cap under `3x - 1`!
3. **Positive `ℤ_{(2)}` Rational Witness 1 (`k = 1, d₁ = 2, a₀ = 1`)**: `{7/23, 11/23}` with
   `d₁ + 2 = 4 = 2^2`, falsifying Theorem 7 (`d₁ + 2 = 2^t`) over `ℤ_{(2)}`!
4. **Positive `ℤ_{(2)}` Rational Witness 2 (`k = 2, d₁ = 1, a₀ = 1`)**: `{11/23, 7/23}` with
   `M_{2, 1} = 17` PRIME AND `d₁ % 4 = 1`, falsifying BOTH Theorem 6 (prime `M_{k, d₁}`) AND
   Theorem 9 (`k = 2, d₁ % 4 = 1` Fermat kill) over `ℤ_{(2)}`!
5. **Positive `ℤ_{(2)}` Rational Witness 3 (`k = 3, d₁ = 1, a₀ = 1`)**: `{19/55, 7/55}` with
   `M_{3, 1} = 37` PRIME, falsifying Theorem 6 at `k = 3` over `ℤ_{(2)}`! -/
theorem wave4_double_falsification_witnesses :
    (∃ c : GeneralMCircuitNeg 1,
      c.w ⟨0, by decide⟩ = 3 ^ 0 ∧ c.a ⟨0, by decide⟩ = 2 ∧ c.d ⟨0, by decide⟩ = 1) ∧
    (∃ c : GeneralMCircuitNeg 2,
      c.w ⟨0, by decide⟩ = 1 ∧ c.a ⟨0, by decide⟩ = 4 ∧
      c.w ⟨1, by decide⟩ % 8 = 5 ∧ 2 < c.d ⟨1, by decide⟩) ∧
    (∃ r : RatCollapsedTwoCircuit 1 1 2, r.x₀ = 7 / 23 ∧ r.x₁ = 11 / 23 ∧ 2 + 2 = 2 ^ 2) ∧
    (∃ r : RatCollapsedTwoCircuit 2 1 1,
      r.x₀ = 11 / 23 ∧ r.x₁ = 7 / 23 ∧ Nat.Prime (2 ^ (1 + 2 + 1) + 2 ^ 2 - 3) ∧ 1 % 4 = 1) ∧
    (∃ r : RatCollapsedTwoCircuit 3 1 1,
      r.x₀ = 19 / 55 ∧ r.x₁ = 7 / 55 ∧ Nat.Prime (2 ^ (1 + 3 + 1) + 2 ^ 3 - 3)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨by decide, fun _ => 2, fun _ => 1, fun _ => 1,
      fun _ => by decide, fun _ => by decide, fun _ => by decide, ?_⟩, rfl, rfl, rfl⟩
    intro i; fin_cases i; decide
  · let c2 : GeneralMCircuitNeg 2 :=
      { hm := by decide
        a := fun i => if i.1 = 0 then 4 else 3
        d := fun i => if i.1 = 0 then 1 else 3
        w := fun i => if i.1 = 0 then 1 else 5
        ha_pos := fun i => by fin_cases i <;> decide
        hd_pos := fun i => by fin_cases i <;> decide
        hw_odd := fun i => by fin_cases i <;> decide
        hstep := fun i => by fin_cases i <;> decide }
    exact ⟨c2, by decide, by decide, by decide, by decide⟩
  · refine ⟨⟨15 / 23, 17 / 23, 7 / 23, 11 / 23,
      by norm_num, by norm_num,
      by rw [show (7 / 23 : ℚ) = mkRat 7 23 by norm_num]; decide,
      by rw [show (11 / 23 : ℚ) = mkRat 11 23 by norm_num]; decide,
      by norm_num, by norm_num, by norm_num, by norm_num⟩, rfl, rfl, rfl⟩
  · refine ⟨⟨17 / 23, 15 / 23, 11 / 23, 7 / 23,
      by norm_num, by norm_num,
      by rw [show (11 / 23 : ℚ) = mkRat 11 23 by norm_num]; decide,
      by rw [show (7 / 23 : ℚ) = mkRat 7 23 by norm_num]; decide,
      by norm_num, by norm_num, by norm_num, by norm_num⟩, rfl, rfl, by decide, rfl⟩
  · refine ⟨⟨37 / 55, 31 / 55, 19 / 55, 7 / 55,
      by norm_num, by norm_num,
      by rw [show (19 / 55 : ℚ) = mkRat 19 55 by norm_num]; decide,
      by rw [show (7 / 55 : ℚ) = mkRat 7 55 by norm_num]; decide,
      by norm_num, by norm_num, by norm_num, by norm_num⟩, rfl, rfl, by decide⟩

/-- **PHASE 25 PILLAR 2 WAVE 4 MASTER CAPSTONE**:
Unifies ALL pure-theory ALL-`m` / ALL-`K` results of Wave 4 (ZERO Baker, ZERO sieves, ZERO `K_max`):
1. Universal `3 ∤ y_i` lock on EVERY valley of EVERY `m`-circuit;
2. `[IU2A]` `50%` odd-`m₀` (`u % 8 ∈ {5, 7}`) constant-prefix `m`-circuit kill (incl. multiples of `3`);
3. Complete ALL-`m`, ALL-`K`, ALL-`a` `m₀ = 3^a` constant-prefix `m`-circuit classification (`{1}` ONLY);
4. `100%` Mersenne-valley general `2`-circuit classification (`w₀ = 1 ⇒ {1}` ONLY);
5. Universal `50%`-density `k ≥ 1` general `2`-circuit collapse + Prime-RHS `M_{k, d₁}` classification;
6. `k = 1` ALL-`t` Fermat `d₁ + 2 = 2^t` kill + odd/even `d₁` Quadratic-Reciprocity dichotomy (`w₀ % 24 = 1` vs `3 ∣ w₀`);
7. `k = 2` `75%`-density drop kill (`d₁ % 2 = 0` & `d₁ % 4 = 1`) + `w₀ % 120 = 5` lock (`99.58%` kill!);
8. Complete double brutal falsification contrast (`3x - 1` + `ℤ_{(2)}` rational cycles). -/
theorem phase25_pillar2_wave4_const_prefix_three_pow_and_general_two_circuit_master :
    (∀ {m : ℕ} (c : GeneralMCircuitPos m) (i : Fin m), (c.w i * 2 ^ c.a i) % 3 ≠ 1) ∧
    (∀ {m a u : ℕ}, (u % 8 = 5 ∨ u % 8 = 7) →
      ∀ c : GeneralMCircuitPos m, (∀ i, c.w i = 3 ^ a * u) → False) ∧
    (∀ {m a : ℕ} (c : GeneralMCircuitPos m), (∀ i, c.w i = 3 ^ a) →
      a = 0 ∧ ∀ i : Fin m, c.a i = 1 ∧ c.d i = 1) ∧
    (∀ (c : GeneralMCircuitPos 2), c.w ⟨0, by decide⟩ = 1 →
      c.a ⟨0, by decide⟩ = 1 ∧ c.a ⟨1, by decide⟩ = 1 ∧
      c.d ⟨0, by decide⟩ = 1 ∧ c.d ⟨1, by decide⟩ = 1 ∧ c.w ⟨1, by decide⟩ = 1) ∧
    (∀ (c : GeneralMCircuitPos 2) {k : ℕ}, 1 ≤ k →
      (c.w ⟨0, by decide⟩ * 3 ^ c.a ⟨0, by decide⟩) % 2 ^ (k + 2) = 2 ^ k + 1 →
      Nat.Prime (2 ^ (c.d ⟨1, by decide⟩ + k + 1) + 2 ^ k - 3) →
      k = 1 ∧ c.a ⟨0, by decide⟩ = 1 ∧ c.a ⟨1, by decide⟩ = 1 ∧
      c.d ⟨0, by decide⟩ = 1 ∧ c.d ⟨1, by decide⟩ = 1 ∧
      c.w ⟨0, by decide⟩ = 1 ∧ c.w ⟨1, by decide⟩ = 1) ∧
    (∀ (c : GeneralMCircuitPos 2),
      (c.w ⟨0, by decide⟩ * 3 ^ c.a ⟨0, by decide⟩) % 8 = 3 →
      ∀ {t : ℕ}, 2 ≤ t → c.d ⟨1, by decide⟩ + 2 = 2 ^ t → False) ∧
    (∀ (c : GeneralMCircuitPos 2),
      (c.w ⟨0, by decide⟩ * 3 ^ c.a ⟨0, by decide⟩) % 16 = 5 →
      c.d ⟨1, by decide⟩ % 4 = 3 ∧ c.a ⟨0, by decide⟩ % 2 = 0 ∧
      (2 ^ (c.a ⟨0, by decide⟩ + c.d ⟨1, by decide⟩ + 3) - 3 ^ (c.a ⟨0, by decide⟩ + 1)) % 8 = 5 ∧
      ¬(5 ∣ 2 ^ (c.a ⟨0, by decide⟩ + c.d ⟨1, by decide⟩ + 3) - 3 ^ (c.a ⟨0, by decide⟩ + 1)) ∧
      c.w ⟨0, by decide⟩ % 120 = 5) ∧
    ((∃ c : GeneralMCircuitNeg 1,
        c.w ⟨0, by decide⟩ = 3 ^ 0 ∧ c.a ⟨0, by decide⟩ = 2 ∧ c.d ⟨0, by decide⟩ = 1) ∧
     (∃ c : GeneralMCircuitNeg 2,
        c.w ⟨0, by decide⟩ = 1 ∧ c.a ⟨0, by decide⟩ = 4 ∧
        c.w ⟨1, by decide⟩ % 8 = 5 ∧ 2 < c.d ⟨1, by decide⟩) ∧
     (∃ r : RatCollapsedTwoCircuit 1 1 2, r.x₀ = 7 / 23 ∧ r.x₁ = 11 / 23 ∧ 2 + 2 = 2 ^ 2) ∧
     (∃ r : RatCollapsedTwoCircuit 2 1 1,
        r.x₀ = 11 / 23 ∧ r.x₁ = 7 / 23 ∧ Nat.Prime (2 ^ (1 + 2 + 1) + 2 ^ 2 - 3) ∧ 1 % 4 = 1) ∧
     (∃ r : RatCollapsedTwoCircuit 3 1 1,
        r.x₀ = 19 / 55 ∧ r.x₁ = 7 / 55 ∧ Nat.Prime (2 ^ (1 + 3 + 1) + 2 ^ 3 - 3))) :=
  ⟨fun c i => m_circuit_no_valley_divisible_by_three c i,
   fun hu c hw => const_prefix_m_circuit_three_free_mod8_five_seven_empty hu c hw,
   fun c hw => const_prefix_m_circuit_three_pow_classification_all_m_all_K c hw,
   fun c hw0 => general_two_circuit_single_mersenne_valley_classification_100pct c hw0,
   fun c {_} hk hcoll hpr => universal_prime_rhs_collapsed_two_circuit_classification c hk hcoll hpr,
   fun c hcoll {_} ht hpow => k_one_collapsed_two_circuit_fermat_pow_two_drop_empty c hcoll ht hpow,
   fun c hcoll => k_two_collapsed_two_circuit_seventy_five_pct_drop_kill_and_mod120_lock c hcoll,
   wave4_double_falsification_witnesses⟩

end DoubleFalsificationAndMaster

end ThreePowConstPrefixMCircuitsAndGeneralTwoCircuitCollapseAllKZeroPNT

end
