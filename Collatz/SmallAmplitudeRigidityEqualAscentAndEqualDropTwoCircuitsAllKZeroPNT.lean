module

public import Collatz.FiveAndSevenXOneTwoAndThreeCycles
public import Collatz.UnboundedNineToTwelveAndTwoHundredOddStepDirectZeroPNT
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
# Phase 25 Pillar 2 Wave 6: ALL-`K` Sharp Small-Amplitude Cycle Rigidity (`16 x_min ≤ 9 x_max + 7`), Equal-Ascent `2`-Circuit Zero-Baker Gap Exclusion (`|d₀ - d₁| ∈ {2, 4, 6, 8}`), & Equal-Drop `2`-Circuit Quadratic-Reciprocity / Fermat-Order Exclusions

Pure-theory ALL-`K` global no-cycle mechanisms for `3x + 1` depending **ONLY on committed
`HEAD == 92723d5`**, with **ZERO** `K_max` sieves, **ZERO** Baker/Rhin/PNT hypotheses, and
**ZERO** compiler overrides. Every theorem is paired with explicit brutal falsification witnesses
in `3x - 1` (`{5, 7}`) and positive `ℤ_{(2)}` rational cycles:

1. **§1. ALL-`K` Sharp Small-Amplitude Cycle Rigidity (`∀ K ≥ 2`, `SyrOddCycleAny 3 1 K`)**:
   - **`three_x_plus_one_cycle_amplitude_gt_three_halves`**: For EVERY nontrivial `3x + 1` cycle
     of ANY length `K ≥ 2`, **`3 * x_min < 2 * x_max`** (`x_max / x_min > 3/2`)!
     * Immediately falsified by `3x - 1`'s `{5, 7}` (`15 > 14`, ratio `1.40 < 1.50`)!
   - **`three_x_plus_one_cycle_small_amplitude_dichotomy_and_sixteen_ninths`**:
     * **Tight-Amplitude Lock**: If `4 * x_max < 9 * x_min` (`x_max / x_min < 9/4`), then EVERY step
       satisfies `v_j ∈ {1, 2}`, NO two consecutive `1`s occur (`¬(v_j = 1 ∧ v_{j+1} = 1)`), AND
       at least one `(2, 2)` block MUST occur (`∃ j, v_j = 2 ∧ v_{j+1} = 2`)!
     * **Universal Sharp `16/9` Amplitude Floor**: UNCONDITIONALLY for EVERY nontrivial `3x + 1`
       cycle (`∀ K ≥ 2`), **`16 * x_min ≤ 9 * x_max + 7`**!
       (100% SHARP over `ℤ_{(2)}`: EXACT equality `16 * x_min = 9 * x_max + 7` attained on BOTH
       `{23/5, 37/5, 29/5}` and `{319/13, 485/13, 367/13, 557/13, 421/13}`; falsified by `3x - 1`'s
       `{5, 7}` where `16 * 5 = 80 > 70 = 9 * 7 + 7`!)

2. **§2. ALL-`K` Equal-Ascent `2`-Circuit (`a₀ = a₁ = a`) Exact Difference Law & Zero-Baker `|d₀ - d₁| ∈ {2, 4, 6, 8}` Exclusion**:
   - **`two_pow_sub_three_pow_ge_221_of_S_ge_10`**: Pure-`ℕ` ZERO-Baker Diophantine floor
     `∀ X ≥ 10, Y ≥ 2, 3^Y < 2^X → 221 ≤ 2^X - 3^Y` via our 4-prime `(2^B, p)` exponential-order
     coupling engine `{5, 41, 17, 257}`.
   - **`equal_ascent_two_circuit_exact_difference_law`**: For EVERY equal-ascent `2`-circuit
     (`a₀ = a₁ = a`, ALL `a, d₀, d₁, w₀, w₁` unbounded!):
     * `d₀ = d₁ → w₀ = w₁`;
     * `d₁ < d₀ → w₁ < w₀ ∧ 2 ^ d₁ ∣ (w₀ - w₁)` AND writing `t := (w₀ - w₁) / 2 ^ d₁`:
       **`t % 2 = 1 ∧ t * (2 ^ (2 * a + d₀ + d₁) - 3 ^ (2 * a)) = (3 ^ a - 2 ^ a) * (2 ^ (d₀ - d₁) - 1)`**!
   - **`no_equal_ascent_two_circuit_even_drop_gap_le_eight_zero_baker`**: For EVERY `a ≥ 1`,
     EVERY `d₀, d₁ ≥ 1`, and EVERY odd `w₀, w₁`, ZERO equal-ascent `2`-circuits of `3x + 1` exist
     with `d₀ ≠ d₁`, `(d₀ + d₁) % 2 = 0`, and `|d₀ - d₁| ≤ 8` (i.e., `|d₀ - d₁| ∈ {2, 4, 6, 8}`)!
     * Proved via `D = (2^{a+r} - 3^a)(2^{a+r} + 3^a) ≥ 221 * 2 * 3^a = 442 * 3^a > 255 * 3^a ≥ RHS`!
     * Falsified over `ℤ_{(2)}` at `a = 1, d₀ = 3, d₁ = 1` (`|d₀ - d₁| = 2`) by `{19/55, 7/55}`!

3. **§3. ALL-`K` Equal-Drop `2`-Circuit (`d₀ = d₁ = d`) Universal Divisibility & QR / Fermat-Order Exclusions**:
   - **`equal_drop_two_circuit_universal_divisibility_law`**: For EVERY equal-drop `2`-circuit
     (`d₀ = d₁ = d`, `a₀ < a₁`, ALL `d, a₀, a₁, w₀, w₁` unbounded!):
     * Exact factored equations `w₀ * D = (2^d - 1)(2^{d+a₁} + 3^{a₁})` & `w₁ * D = (2^d - 1)(2^{d+a₀} + 3^{a₀})`;
     * **Universal Eliminated Divisibility**: **`D = 2^{a₀+a₁+2d} - 3^{a₀+a₁} ∣ (2^d - 1) * (3^{a₁ - a₀} - 2^{a₁ - a₀})`**!
   - **`no_equal_drop_unit_ascent_gap_odd_or_pow_two_d`**: For EVERY equal-drop `2`-circuit with
     `|a₁ - a₀| = 1` (ALL `a₀ ≥ 1, w₀, w₁` unbounded!):
     * **`D ∣ 2^d - 1`** AND **`D % 8 = 5`** ALWAYS;
     * **ALL ODD `d ≥ 1` (`50%` of ALL `d`!) → `False`** (via Quadratic Reciprocity `(2/p) = +1 ⇒ D % 8 ∈ {1, 7}`);
     * **ALL `d = 2^t` (`∀ t ≥ 1`!) → `False`** (via Fermat-order factorization + `3 ∤ D` + `5 ∤ D` ⇒ `D % 8 = 1`)!
     * Falsified over `ℤ_{(2)}` at `d = 1` (ODD) by `{29/5, 23/5}` AND at `d = 2 = 2^1` by `{49/101, 31/101}`!

4. **§4. Double Brutal Falsification Contrast (`3x - 1` & Positive `ℤ_{(2)}` Cycles) & Wave 6 Master Capstone**:
   - **`wave6_double_falsification_witnesses`** & **`phase25_pillar2_wave6_amplitude_equal_ascent_and_equal_drop_master`**.
-/

@[expose] public section

namespace SmallAmplitudeRigidityEqualAscentAndEqualDropTwoCircuitsAllKZeroPNT

open FiveAndSevenXOneTwoAndThreeCycles
open UnboundedNineToTwelveAndTwoHundredOddStepDirectZeroPNT

/-! ## §0. Shared Helpers, Pure-`ℕ` `p = 2` LTE, & 4-Prime Exponential-Order Coupling (`2^X - 3^Y ≥ 221`) -/

section Wave6Foundations

private lemma three_pow_mod_eight_w6 (n : ℕ) : 3 ^ n % 8 = if n % 2 = 0 then 1 else 3 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Nat.mul_mod, ih]; split_ifs <;> omega

private lemma two_pow_mod_three_w6 (n : ℕ) : 2 ^ n % 3 = if n % 2 = 0 then 1 else 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Nat.mul_mod, ih]; split_ifs <;> omega

private lemma four_pow_mod_five_w6 (n : ℕ) : 4 ^ n % 5 = if n % 2 = 0 then 1 else 4 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Nat.mul_mod, ih]; split_ifs <;> omega

private lemma nine_pow_mod_five_w6 (n : ℕ) : 9 ^ n % 5 = if n % 2 = 0 then 1 else 4 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Nat.mul_mod, ih]; split_ifs <;> omega

private lemma nextIdx_bijective_w6 {m : ℕ} (hm : 0 < m) : Function.Bijective (nextIdx hm) := by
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
    refine ⟨⟨(i.1 + m - 1) % m, Nat.mod_lt _ hm⟩, ?_⟩
    ext
    simp only [nextIdx]
    have h1 : (i.1 + m - 1) % m + 1 ≡ (i.1 + m - 1) + 1 [MOD m] :=
      Nat.ModEq.add_right 1 (Nat.mod_modEq _ m)
    have h2 : (i.1 + m - 1) + 1 = i.1 + m := by omega
    rw [Nat.ModEq] at h1
    rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]

private lemma two_pow_mul_odd_eq_w6 {e1 e2 u1 u2 : ℕ}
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

-- Fast O(log e) binary modular exponentiation for 4-prime coupling check (depth ≤ 16).
private def powModFuel6 : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
    if e == 0 then 1 % m
    else
      let half := powModFuel6 fuel a (e / 2) m
      let sq := (half * half) % m
      if e % 2 == 0 then sq else (sq * (a % m)) % m

private lemma powModFuel6_eq : ∀ fuel a e m, e < 2 ^ fuel → powModFuel6 fuel a e m = a ^ e % m
  | 0, a, e, m, h => by
    have he : e = 0 := by omega
    subst he; simp [powModFuel6]
  | fuel + 1, a, e, m, h => by
    unfold powModFuel6
    by_cases he : e = 0
    · subst he; simp
    · have hhalf_lt : e / 2 < 2 ^ fuel := by rw [pow_succ] at h; omega
      have ih := powModFuel6_eq fuel a (e / 2) m hhalf_lt
      simp only [beq_iff_eq, he, ↓reduceIte, ih]
      have hsq : ((a ^ (e / 2) % m) * (a ^ (e / 2) % m)) % m = a ^ (2 * (e / 2)) % m := by
        rw [← Nat.mul_mod, ← pow_add, two_mul]
      rw [hsq]
      split_ifs with hpar
      · congr 1; congr 1; omega
      · rw [← Nat.mul_mod, ← pow_succ]
        congr 1; congr 1; omega

private def powMod6 (a e m : ℕ) : ℕ :=
  if e < 65536 then powModFuel6 16 a e m else a ^ e % m

private lemma powMod6_eq (a e m : ℕ) : powMod6 a e m = a ^ e % m := by
  unfold powMod6
  split_ifs with h
  · exact powModFuel6_eq 16 a e m (by omega)
  · rfl

private def anyPow2_6 : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, lo, f => f lo
  | d + 1, lo, f => anyPow2_6 d lo f || anyPow2_6 d (lo + 2 ^ d) f

private lemma anyPow2_6_sound : ∀ d lo f, anyPow2_6 d lo f = true → ∃ k, f k = true
  | 0, lo, f, h => ⟨lo, h⟩
  | d + 1, lo, f, h => by
    simp only [anyPow2_6, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · exact anyPow2_6_sound d lo f h1
    · exact anyPow2_6_sound d (lo + 2 ^ d) f h2

private def allPow2_6 : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, lo, f => f lo
  | d + 1, lo, f => allPow2_6 d lo f && allPow2_6 d (lo + 2 ^ d) f

private lemma allPow2_6_sound : ∀ d lo f, allPow2_6 d lo f = true →
    ∀ k, lo ≤ k → k < lo + 2 ^ d → f k = true
  | 0, lo, f, h, k, hlo, hhi => by
    have hk : k = lo := by omega
    subst hk; exact h
  | d + 1, lo, f, h, k, hlo, hhi => by
    simp only [allPow2_6, Bool.and_eq_true] at h
    rw [pow_succ] at hhi
    by_cases hmid : k < lo + 2 ^ d
    · exact allPow2_6_sound d lo f h.1 k hlo hmid
    · exact allPow2_6_sound d (lo + 2 ^ d) f h.2 k (by omega) (by omega)

-- Pure-ℕ `p = 2` LTE order theorem (`2^B ∣ 3^t - 1 → 2^(B - 2) ∣ t`, `B ≥ 3`).
private lemma three_pow_two_pow_exact_w6 (k : ℕ) :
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

private lemma one_add_two_pow_mul_pow_mod_w6 (a u q : ℕ) (ha : 2 ≤ a) :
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

private lemma two_pow_dvd_three_pow_sub_one_ord_w6 {B t : ℕ} (hB : 3 ≤ B)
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
    have h3m8 := three_pow_mod_eight_w6 t
    rw [hm8] at h3m8
    exact Nat.dvd_of_mod_eq_zero (by split_ifs at h3m8 <;> omega)
  | succ k ih =>
    intro hdvd
    have hprev : 2 ^ (k + 3) ∣ 3 ^ t - 1 :=
      dvd_trans (Nat.pow_dvd_pow 2 (by omega : k + 3 ≤ k + 4)) hdvd
    obtain ⟨q, hq⟩ := ih hprev
    obtain ⟨u, hu_odd, heq⟩ := three_pow_two_pow_exact_w6 k
    have hge1 : 1 ≤ 3 ^ t := Nat.one_le_pow _ _ (by decide)
    have hmod_next : 3 ^ t % 2 ^ (k + 4) = 1 := by
      have h1lt : 1 < 2 ^ (k + 4) := by
        calc 1 < 2 ^ 1 := by decide
          _ ≤ 2 ^ (k + 4) := Nat.pow_le_pow_right (by decide) (by omega)
      have hm0 : (3 ^ t - 1) % 2 ^ (k + 4) = 0 := Nat.mod_eq_zero_of_dvd hdvd
      have hadd : (3 ^ t - 1) + 1 = 3 ^ t := Nat.sub_add_cancel hge1
      rw [← hadd, Nat.add_mod, hm0, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt h1lt]
    have hpow_q : 3 ^ t = (1 + 2 ^ (k + 3) * u) ^ q := by rw [hq, pow_mul, heq]
    rw [hpow_q, one_add_two_pow_mul_pow_mod_w6 (k + 3) u q (by omega)] at hmod_next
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

private lemma pow_mod_period_w6 {a ord m : ℕ} (hm : 1 < m) (hper : a ^ ord % m = 1) (n : ℕ) :
    a ^ n % m = a ^ (n % ord) % m := by
  have hdiv := (Nat.div_add_mod n ord).symm
  conv_lhs => rw [hdiv, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (a ^ ord), hper, one_pow,
    Nat.mod_eq_of_lt hm, one_mul, Nat.mod_mod]

private def isPowMod6 (a p ord r : ℕ) : Bool :=
  (List.range ord).any (fun s => powMod6 a s p == r)

private lemma coupling2_rejects_w6 {B p ord2 X Y D : ℕ}
    (hB : 3 ≤ B) (hp : 1 < p) (hord2_pos : 0 < ord2)
    (h3per : powMod6 3 (2 ^ (B - 2)) p = 1) (h2per : powMod6 2 ord2 p = 1)
    (hX : B ≤ X) (hlt : 3 ^ Y < 2 ^ X) (hD : D = 2 ^ X - 3 ^ Y)
    (k₀ : ℕ) (hk₀ : (D + powMod6 3 k₀ (2 ^ B)) % 2 ^ B = 0)
    (hfail : isPowMod6 2 p ord2 ((D + powMod6 3 k₀ p) % p) = false) : False := by
  subst hD
  rw [powMod6_eq] at h3per h2per hk₀ hfail
  have h2B_dvd : 2 ^ B ∣ 2 ^ X := Nat.pow_dvd_pow 2 hX
  have h2X_eq : (2 ^ X - 3 ^ Y) + 3 ^ Y = 2 ^ X := Nat.sub_add_cancel (le_of_lt hlt)
  have hk₀' : ((2 ^ X - 3 ^ Y) + 3 ^ k₀) % 2 ^ B = 0 := by
    rwa [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at hk₀
  have h3_same2B : 3 ^ Y % 2 ^ B = 3 ^ k₀ % 2 ^ B := by
    have h1 : ((2 ^ X - 3 ^ Y) + 3 ^ Y) % 2 ^ B = 0 := by
      rw [h2X_eq]; exact Nat.mod_eq_zero_of_dvd h2B_dvd
    have hme : (2 ^ X - 3 ^ Y) + 3 ^ Y ≡ (2 ^ X - 3 ^ Y) + 3 ^ k₀ [MOD 2 ^ B] := by
      rw [Nat.ModEq, h1, hk₀']
    exact Nat.ModEq.add_left_cancel' (2 ^ X - 3 ^ Y) hme
  have h3_same_p : 3 ^ Y % p = 3 ^ k₀ % p := by
    by_cases hle : k₀ ≤ Y
    · have hsub_dvd : 2 ^ B ∣ 3 ^ Y - 3 ^ k₀ := by
        have hle3 : 3 ^ k₀ ≤ 3 ^ Y := Nat.pow_le_pow_right (by decide) hle
        have hme : (3 ^ Y - 3 ^ k₀) + 3 ^ k₀ ≡ 0 + 3 ^ k₀ [MOD 2 ^ B] := by
          rw [Nat.sub_add_cancel hle3, zero_add]; exact h3_same2B
        exact Nat.dvd_of_mod_eq_zero (Nat.ModEq.add_right_cancel' (3 ^ k₀) hme)
      have hfac : 3 ^ Y - 3 ^ k₀ = 3 ^ k₀ * (3 ^ (Y - k₀) - 1) := by
        have h1 : 1 ≤ 3 ^ (Y - k₀) := Nat.one_le_pow _ _ (by decide)
        have h2 : 3 ^ k₀ ≤ 3 ^ Y := Nat.pow_le_pow_right (by decide) hle
        have h3 : (3 : ℤ) ^ Y = (3 : ℤ) ^ k₀ * (3 : ℤ) ^ (Y - k₀) := by rw [← pow_add, Nat.add_sub_of_le hle]
        zify [h1, h2]; rw [h3]; ring
      rw [hfac] at hsub_dvd
      have hcop : Nat.Coprime (2 ^ B) (3 ^ k₀) := (by decide : Nat.Coprime 2 3).pow B k₀
      obtain ⟨r, hr⟩ := two_pow_dvd_three_pow_sub_one_ord_w6 hB (hcop.dvd_of_dvd_mul_left hsub_dvd)
      have hYeq : Y = k₀ + 2 ^ (B - 2) * r := by omega
      have hr1 : (3 ^ (2 ^ (B - 2))) ^ r % p = 1 := by
        rw [Nat.pow_mod, h3per, one_pow, Nat.mod_eq_of_lt hp]
      rw [hYeq, pow_add, pow_mul, Nat.mul_mod, hr1, mul_one, Nat.mod_mod]
    · have hle' : Y ≤ k₀ := by omega
      have hsub_dvd : 2 ^ B ∣ 3 ^ k₀ - 3 ^ Y := by
        have hle3 : 3 ^ Y ≤ 3 ^ k₀ := Nat.pow_le_pow_right (by decide) hle'
        have hme : (3 ^ k₀ - 3 ^ Y) + 3 ^ Y ≡ 0 + 3 ^ Y [MOD 2 ^ B] := by
          rw [Nat.sub_add_cancel hle3, zero_add]; exact h3_same2B.symm
        exact Nat.dvd_of_mod_eq_zero (Nat.ModEq.add_right_cancel' (3 ^ Y) hme)
      have hfac : 3 ^ k₀ - 3 ^ Y = 3 ^ Y * (3 ^ (k₀ - Y) - 1) := by
        have h1 : 1 ≤ 3 ^ (k₀ - Y) := Nat.one_le_pow _ _ (by decide)
        have h2 : 3 ^ Y ≤ 3 ^ k₀ := Nat.pow_le_pow_right (by decide) hle'
        have h3 : (3 : ℤ) ^ k₀ = (3 : ℤ) ^ Y * (3 : ℤ) ^ (k₀ - Y) := by rw [← pow_add, Nat.add_sub_of_le hle']
        zify [h1, h2]; rw [h3]; ring
      rw [hfac] at hsub_dvd
      have hcop : Nat.Coprime (2 ^ B) (3 ^ Y) := (by decide : Nat.Coprime 2 3).pow B Y
      obtain ⟨r, hr⟩ := two_pow_dvd_three_pow_sub_one_ord_w6 hB (hcop.dvd_of_dvd_mul_left hsub_dvd)
      have hk0eq : k₀ = Y + 2 ^ (B - 2) * r := by omega
      have hr1 : (3 ^ (2 ^ (B - 2))) ^ r % p = 1 := by
        rw [Nat.pow_mod, h3per, one_pow, Nat.mod_eq_of_lt hp]
      rw [hk0eq, pow_add, pow_mul, Nat.mul_mod, hr1, mul_one, Nat.mod_mod]
  have heq_p : ((2 ^ X - 3 ^ Y) + 3 ^ k₀ % p) % p = 2 ^ (X % ord2) % p := by
    rw [Nat.add_mod, Nat.mod_mod, ← h3_same_p, ← Nat.add_mod, h2X_eq]
    exact pow_mod_period_w6 hp h2per X
  have htrue : isPowMod6 2 p ord2 (((2 ^ X - 3 ^ Y) + 3 ^ k₀ % p) % p) = true := by
    unfold isPowMod6
    rw [List.any_eq_true]
    exact ⟨X % ord2, List.mem_range.mpr (Nat.mod_lt X hord2_pos), by rw [beq_iff_eq, powMod6_eq, heq_p]⟩
  rw [hfail] at htrue; cases htrue

private def checkSmallDCoupling6 (D : ℕ) : Bool :=
  let checkLvl (B p ord2 : ℕ) : Bool :=
    anyPow2_6 (B - 2) 0 (fun k₀ =>
      ((D + powMod6 3 k₀ (2 ^ B)) % 2 ^ B == 0) &&
      !(isPowMod6 2 p ord2 ((D + powMod6 3 k₀ p) % p)))
  if D % 24 == 5 || D % 24 == 7 || D % 24 == 13 || D % 24 == 23 then
    checkLvl 4 5 4 || checkLvl 5 41 20 || checkLvl 6 17 8 || checkLvl 10 257 16
  else true

private lemma all_D_lt_221_coupling6_ok :
    allPow2_6 8 0 (fun D => if D < 221 then checkSmallDCoupling6 D else true) = true := by decide

private lemma powMod6_3_256_257 : powMod6 3 256 257 = 1 := by decide

/-- **ZERO-BAKER DIOPHANTINE FLOOR `221 ≤ 2^X - 3^Y` (`∀ X ≥ 10, Y ≥ 2`)**:
For EVERY `X ≥ 10` and `Y ≥ 2` with `3^Y < 2^X`, **`221 ≤ 2 ^ X - 3 ^ Y`** (proved via our 4-prime
`(2^B, p)` exponential-order coupling engine `{5, 41, 17, 257}`, ZERO Baker!). -/
theorem two_pow_sub_three_pow_ge_221_of_S_ge_10 {X Y : ℕ} (hX : 10 ≤ X) (hY : 2 ≤ Y)
    (hlt : 3 ^ Y < 2 ^ X) : 221 ≤ 2 ^ X - 3 ^ Y := by
  by_contra hlt221
  set D := 2 ^ X - 3 ^ Y
  have hD_lt : D < 221 := by omega
  have h80 : 2 ^ X % 8 = 0 := Nat.mod_eq_zero_of_dvd (by
    calc 8 = 2 ^ 3 := by decide
      _ ∣ 2 ^ X := Nat.pow_dvd_pow 2 (by omega))
  have h30 : 3 ^ Y % 3 = 0 := Nat.mod_eq_zero_of_dvd (by
    calc 3 = 3 ^ 1 := by decide
      _ ∣ 3 ^ Y := Nat.pow_dvd_pow 3 (by omega))
  have hsub : D + 3 ^ Y = 2 ^ X := Nat.sub_add_cancel (le_of_lt hlt)
  have hD8 : D % 8 = 5 ∨ D % 8 = 7 := by
    have hm := congrArg (· % 8) hsub
    rw [h80, Nat.add_mod, three_pow_mod_eight_w6] at hm
    split_ifs at hm <;> omega
  have hD3 : D % 3 = 1 ∨ D % 3 = 2 := by
    have hm := congrArg (· % 3) hsub
    rw [two_pow_mod_three_w6, Nat.add_mod, h30] at hm
    split_ifs at hm <;> omega
  have hmod24 : D % 24 = 5 ∨ D % 24 = 7 ∨ D % 24 = 13 ∨ D % 24 = 23 := by omega
  have hchk := allPow2_6_sound 8 0 _ all_D_lt_221_coupling6_ok D (Nat.zero_le D) (by omega)
  simp only [hD_lt, ↓reduceIte] at hchk
  unfold checkSmallDCoupling6 at hchk
  have hcond : (D % 24 == 5 || D % 24 == 7 || D % 24 == 13 || D % 24 == 23) = true := by
    rcases hmod24 with h | h | h | h <;> simp [h]
  simp only [hcond, ↓reduceIte, Bool.or_eq_true] at hchk
  have hlvl : ∀ {B p ord2}, 3 ≤ B → 1 < p → 0 < ord2 →
      powMod6 3 (2 ^ (B - 2)) p = 1 → powMod6 2 ord2 p = 1 → B ≤ X →
      anyPow2_6 (B - 2) 0 (fun k₀ =>
        ((D + powMod6 3 k₀ (2 ^ B)) % 2 ^ B == 0) &&
        !(isPowMod6 2 p ord2 ((D + powMod6 3 k₀ p) % p))) = true → False := by
    intro B p ord2 hB hp hord h3p h2p hBX hok
    rcases anyPow2_6_sound (B - 2) 0 _ hok with ⟨k₀, h1⟩
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h1
    exact coupling2_rejects_w6 hB hp hord h3p h2p hBX hlt rfl k₀ h1.1 h1.2
  rcases hchk with ((h5 | h41) | h17) | h257
  · exact hlvl (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) h5
  · exact hlvl (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) h41
  · exact hlvl (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) h17
  · exact hlvl (by decide) (by decide) (by decide) powMod6_3_256_257 (by decide) hX h257

end Wave6Foundations

/-! ## §1. ALL-`K` Sharp Small-Amplitude Cycle Rigidity (`∀ K ≥ 2`, `SyrOddCycleAny 3 1 K`) -/

section SmallAmplitudeRigidity

private lemma syr3_all_ge_three_w6 {K : ℕ} (hK : 2 ≤ K) (c : SyrOddCycleAny 3 1 K) (i : Fin K) :
    3 ≤ c.x i := by
  have hx_pos := c.hx_pos i
  have hx_odd := c.hx_odd i
  by_contra hlt
  have h1 : c.x i = 1 := by omega
  have hstep : 3 * c.x i + 1 = 2 ^ c.v i * c.x (nextIdx c.hk i) := by exact_mod_cast c.hstep i
  rw [h1] at hstep
  have hxn_odd : c.x (nextIdx c.hk i) % 2 = 1 := c.hx_odd (nextIdx c.hk i)
  have hxn_eq1 : c.x (nextIdx c.hk i) = 1 := by
    have h4 : 2 ^ 2 * 1 = 2 ^ c.v i * c.x (nextIdx c.hk i) := by simpa using hstep
    exact (two_pow_mul_odd_eq_w6 (by decide) hxn_odd h4).2.symm
  have hnext_eq : nextIdx c.hk i = i := c.hx_inj (by rw [hxn_eq1, h1])
  have hval : (i.1 + 1) % K = i.1 := congrArg Fin.val hnext_eq
  by_cases hi : i.1 + 1 < K
  · rw [Nat.mod_eq_of_lt hi] at hval; omega
  · have : i.1 + 1 = K := by have := i.2; omega
    rw [this, Nat.mod_self] at hval; omega

private lemma syr3_three_pow_lt_two_pow_sum_w6 {K : ℕ} (c : SyrOddCycleAny 3 1 K) :
    3 ^ K < 2 ^ (∑ i : Fin K, c.v i) := by
  have hstep_lt : ∀ i : Fin K, 3 * c.x i < 2 ^ c.v i * c.x (nextIdx c.hk i) := by
    intro i
    have hs : 3 * c.x i + 1 = 2 ^ c.v i * c.x (nextIdx c.hk i) := by exact_mod_cast c.hstep i
    omega
  have hprod_lt : ∏ i : Fin K, (3 * c.x i) < ∏ i : Fin K, (2 ^ c.v i * c.x (nextIdx c.hk i)) := by
    let i0 : Fin K := ⟨0, c.hk⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
    have hle : ∏ i ∈ Finset.univ.erase i0, (3 * c.x i) ≤
        ∏ i ∈ Finset.univ.erase i0, (2 ^ c.v i * c.x (nextIdx c.hk i)) :=
      Finset.prod_le_prod (fun i _ => le_of_lt (hstep_lt i))
    have hpos : 0 < ∏ i ∈ Finset.univ.erase i0, (2 ^ c.v i * c.x (nextIdx c.hk i)) :=
      Finset.prod_pos (fun i _ => Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) (c.hx_pos _))
    calc (3 * c.x i0) * ∏ i ∈ Finset.univ.erase i0, (3 * c.x i)
        ≤ (3 * c.x i0) * ∏ i ∈ Finset.univ.erase i0, (2 ^ c.v i * c.x (nextIdx c.hk i)) :=
          Nat.mul_le_mul_left _ hle
      _ < (2 ^ c.v i0 * c.x (nextIdx c.hk i0)) *
            ∏ i ∈ Finset.univ.erase i0, (2 ^ c.v i * c.x (nextIdx c.hk i)) :=
          Nat.mul_lt_mul_of_pos_right (hstep_lt i0) hpos
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hprod_lt
  have hpx : ∏ i : Fin K, c.x (nextIdx c.hk i) = ∏ i : Fin K, c.x i :=
    Fintype.prod_bijective (nextIdx c.hk) (nextIdx_bijective_w6 c.hk) _ _ (fun _ => rfl)
  rw [hpx, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_pow_eq_pow_sum] at hprod_lt
  exact Nat.lt_of_mul_lt_mul_right hprod_lt

private lemma syr3_sum_v_lt_two_K_w6 {K : ℕ} (hK : 2 ≤ K) (c : SyrOddCycleAny 3 1 K) :
    (∑ i : Fin K, c.v i) < 2 * K := by
  have hstep_lt : ∀ i : Fin K, 2 ^ c.v i * c.x (nextIdx c.hk i) < 4 * c.x i := by
    intro i
    have hs : 3 * c.x i + 1 = 2 ^ c.v i * c.x (nextIdx c.hk i) := by exact_mod_cast c.hstep i
    have h3 := syr3_all_ge_three_w6 hK c i
    omega
  have hprod_lt : ∏ i : Fin K, (2 ^ c.v i * c.x (nextIdx c.hk i)) < ∏ i : Fin K, (4 * c.x i) := by
    let i0 : Fin K := ⟨0, c.hk⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
    have hle : ∏ i ∈ Finset.univ.erase i0, (2 ^ c.v i * c.x (nextIdx c.hk i)) ≤
        ∏ i ∈ Finset.univ.erase i0, (4 * c.x i) :=
      Finset.prod_le_prod (fun i _ => le_of_lt (hstep_lt i))
    have hpos : 0 < ∏ i ∈ Finset.univ.erase i0, (4 * c.x i) :=
      Finset.prod_pos (fun i _ => Nat.mul_pos (by decide) (c.hx_pos _))
    calc (2 ^ c.v i0 * c.x (nextIdx c.hk i0)) * ∏ i ∈ Finset.univ.erase i0, (2 ^ c.v i * c.x (nextIdx c.hk i))
        ≤ (2 ^ c.v i0 * c.x (nextIdx c.hk i0)) * ∏ i ∈ Finset.univ.erase i0, (4 * c.x i) :=
          Nat.mul_le_mul_left _ hle
      _ < (4 * c.x i0) * ∏ i ∈ Finset.univ.erase i0, (4 * c.x i) :=
          Nat.mul_lt_mul_of_pos_right (hstep_lt i0) hpos
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hprod_lt
  have hpx : ∏ i : Fin K, c.x (nextIdx c.hk i) = ∏ i : Fin K, c.x i :=
    Fintype.prod_bijective (nextIdx c.hk) (nextIdx_bijective_w6 c.hk) _ _ (fun _ => rfl)
  rw [hpx, Finset.prod_pow_eq_pow_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod_lt
  have h2lt : 2 ^ (∑ i : Fin K, c.v i) < 2 ^ (2 * K) := by
    have h4 : 4 ^ K = 2 ^ (2 * K) := by rw [pow_mul]; norm_num
    rw [← h4]; exact Nat.lt_of_mul_lt_mul_right hprod_lt
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2lt

/-- **THEOREM 1 (ALL-`K` STRICT `3/2` CYCLE AMPLITUDE FLOOR)**:
For **EVERY `K ≥ 2`** and **EVERY** primitive `3x + 1` cycle `c : SyrOddCycleAny 3 1 K`,
if `iMin` attains the minimum and `iMax` attains the maximum, then **`3 * c.x iMin < 2 * c.x iMax`**
(`x_max / x_min > 3/2`)! Immediately falsified by `3x - 1`'s `{5, 7}` (`15 > 14`)! -/
theorem three_x_plus_one_cycle_amplitude_gt_three_halves {K : ℕ} (hK : 2 ≤ K)
    (c : SyrOddCycleAny 3 1 K) (iMin iMax : Fin K)
    (hmin : ∀ i, c.x iMin ≤ c.x i) (hmax : ∀ i, c.x i ≤ c.x iMax) :
    3 * c.x iMin < 2 * c.x iMax := by
  have hex_v1 : ∃ j : Fin K, c.v j = 1 := by
    by_contra hnone
    push Not at hnone
    have hge2 : ∀ j : Fin K, 2 ≤ c.v j := fun j => by have := c.hv_pos j; have := hnone j; omega
    have hsum_ge : 2 * K ≤ ∑ j : Fin K, c.v j := by
      calc 2 * K = ∑ _j : Fin K, 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
        _ ≤ ∑ j : Fin K, c.v j := Finset.sum_le_sum (fun j _ => hge2 j)
    have := syr3_sum_v_lt_two_K_w6 hK c
    omega
  rcases hex_v1 with ⟨j, hj1⟩
  have hs : 3 * c.x j + 1 = 2 ^ c.v j * c.x (nextIdx c.hk j) := by exact_mod_cast c.hstep j
  rw [hj1, pow_one] at hs
  have h1 := hmin j
  have h2 := hmax (nextIdx c.hk j)
  omega

/-- **THEOREM 2 (ALL-`K` SHARP `16/9` SMALL-AMPLITUDE RIGIDITY & TIGHT-OSCILLATION DICHOTOMY)**:
For **EVERY `K ≥ 2`** and **EVERY** primitive `3x + 1` cycle `c : SyrOddCycleAny 3 1 K`
(with `iMin`, `iMax` attaining min/max):
1. **Tight-Amplitude Structural Lock**: If `4 * c.x iMax < 9 * c.x iMin`, then:
   - `∀ j : Fin K, c.v j = 1 ∨ c.v j = 2` (ZERO steps with `v_j ≥ 3`!);
   - `∀ j : Fin K, ¬(c.v j = 1 ∧ c.v (nextIdx c.hk j) = 1)` (ZERO `(1, 1)` blocks!);
   - `∃ j : Fin K, c.v j = 2 ∧ c.v (nextIdx c.hk j) = 2` (MUST contain a `(2, 2)` block!);
2. **Universal Sharp `16/9` Amplitude Floor**: UNCONDITIONALLY, **`16 * c.x iMin ≤ 9 * c.x iMax + 7`**!
   (Exact equality attained in `ℤ_{(2)}` on BOTH `{23/5, 37/5, 29/5}` and `{319/13..557/13}`;
   falsified by `3x - 1`'s `{5, 7}` where `16 * 5 = 80 > 70 = 9 * 7 + 7`!) -/
theorem three_x_plus_one_cycle_small_amplitude_dichotomy_and_sixteen_ninths {K : ℕ} (hK : 2 ≤ K)
    (c : SyrOddCycleAny 3 1 K) (iMin iMax : Fin K)
    (hmin : ∀ i, c.x iMin ≤ c.x i) (hmax : ∀ i, c.x i ≤ c.x iMax) :
    (4 * c.x iMax < 9 * c.x iMin →
      (∀ j : Fin K, c.v j = 1 ∨ c.v j = 2) ∧
      (∀ j : Fin K, ¬(c.v j = 1 ∧ c.v (nextIdx c.hk j) = 1)) ∧
      (∃ j : Fin K, c.v j = 2 ∧ c.v (nextIdx c.hk j) = 2)) ∧
    16 * c.x iMin ≤ 9 * c.x iMax + 7 := by
  have htight : 4 * c.x iMax < 9 * c.x iMin →
      (∀ j : Fin K, c.v j = 1 ∨ c.v j = 2) ∧
      (∀ j : Fin K, ¬(c.v j = 1 ∧ c.v (nextIdx c.hk j) = 1)) ∧
      (∃ j : Fin K, c.v j = 2 ∧ c.v (nextIdx c.hk j) = 2) := by
    intro hamp
    have hv12 : ∀ j : Fin K, c.v j = 1 ∨ c.v j = 2 := by
      intro j
      have hpos := c.hv_pos j
      by_contra hgt
      have hv3 : 3 ≤ c.v j := by omega
      have h8 : 8 ≤ 2 ^ c.v j := by
        calc 8 = 2 ^ 3 := by decide
          _ ≤ 2 ^ c.v j := Nat.pow_le_pow_right (by decide) hv3
      have hs : 3 * c.x j + 1 = 2 ^ c.v j * c.x (nextIdx c.hk j) := by exact_mod_cast c.hstep j
      have h8le : 8 * c.x (nextIdx c.hk j) ≤ 3 * c.x j + 1 := by
        calc 8 * c.x (nextIdx c.hk j) ≤ 2 ^ c.v j * c.x (nextIdx c.hk j) := Nat.mul_le_mul_right _ h8
          _ = 3 * c.x j + 1 := hs.symm
      have h3min := syr3_all_ge_three_w6 hK c iMin
      have := hmin (nextIdx c.hk j)
      have := hmax j
      omega
    have hno11 : ∀ j : Fin K, ¬(c.v j = 1 ∧ c.v (nextIdx c.hk j) = 1) := by
      intro j ⟨hv0, hv1⟩
      let j1 := nextIdx c.hk j
      let j2 := nextIdx c.hk j1
      have hs0 : 3 * c.x j + 1 = 2 ^ c.v j * c.x j1 := by exact_mod_cast c.hstep j
      have hs1 : 3 * c.x j1 + 1 = 2 ^ c.v j1 * c.x j2 := by exact_mod_cast c.hstep j1
      rw [hv0, pow_one] at hs0
      rw [hv1, pow_one] at hs1
      have h95 : 4 * c.x j2 = 9 * c.x j + 5 := by omega
      have := hmin j
      have := hmax j2
      omega
    have hex22 : ∃ j : Fin K, c.v j = 2 ∧ c.v (nextIdx c.hk j) = 2 := by
      by_contra hnone
      push Not at hnone
      have halt : ∀ j : Fin K, c.v j + c.v (nextIdx c.hk j) = 3 := by
        intro j
        rcases hv12 j with h1 | h2 <;> rcases hv12 (nextIdx c.hk j) with hn1 | hn2
        · exact absurd ⟨h1, hn1⟩ (hno11 j)
        · omega
        · omega
        · exact absurd hn2 (hnone j h2)
      have hsum_add : (∑ j : Fin K, c.v j) + (∑ j : Fin K, c.v (nextIdx c.hk j)) = 3 * K := by
        rw [← Finset.sum_add_distrib]
        calc ∑ j : Fin K, (c.v j + c.v (nextIdx c.hk j)) = ∑ _j : Fin K, 3 :=
              Finset.sum_congr rfl (fun j _ => halt j)
          _ = 3 * K := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
      have hshift : ∑ j : Fin K, c.v (nextIdx c.hk j) = ∑ j : Fin K, c.v j :=
        Fintype.sum_bijective (nextIdx c.hk) (nextIdx_bijective_w6 c.hk) _ _ (fun _ => rfl)
      rw [hshift] at hsum_add
      have h2S : 2 * (∑ j : Fin K, c.v j) = 3 * K := by omega
      have h3lt := syr3_three_pow_lt_two_pow_sum_w6 c
      have h9lt : 9 ^ K < 8 ^ K := by
        calc 9 ^ K = (3 ^ K) ^ 2 := by rw [← pow_mul, mul_comm K 2, pow_mul]; norm_num
          _ < (2 ^ (∑ j : Fin K, c.v j)) ^ 2 := Nat.pow_lt_pow_left h3lt (by decide)
          _ = 2 ^ (2 * ∑ j : Fin K, c.v j) := by rw [← pow_mul, mul_comm]
          _ = 2 ^ (3 * K) := by rw [h2S]
          _ = 8 ^ K := by rw [pow_mul]; norm_num
      have h8le9 : 8 ^ K ≤ 9 ^ K := Nat.pow_le_pow_left (by decide) K
      omega
    exact ⟨hv12, hno11, hex22⟩
  refine ⟨htight, ?_⟩
  by_cases hamp : 4 * c.x iMax < 9 * c.x iMin
  · rcases (htight hamp).2.2 with ⟨j, hv0, hv1⟩
    let j1 := nextIdx c.hk j
    let j2 := nextIdx c.hk j1
    have hs0 : 3 * c.x j + 1 = 2 ^ c.v j * c.x j1 := by exact_mod_cast c.hstep j
    have hs1 : 3 * c.x j1 + 1 = 2 ^ c.v j1 * c.x j2 := by exact_mod_cast c.hstep j1
    rw [hv0] at hs0; rw [hv1] at hs1
    have h16 : 16 * c.x j2 = 9 * c.x j + 7 := by norm_num at hs0 hs1; omega
    have := hmin j2
    have := hmax j
    omega
  · omega

end SmallAmplitudeRigidity

/-! ## §2. ALL-`K` Equal-Ascent `2`-Circuit (`a₀ = a₁ = a`) Exact Difference Law & Zero-Baker `|d₀ - d₁| ∈ {2, 4, 6, 8}` Exclusion -/

section EqualAscentTwoCircuits

/-- A general positive `2`-circuit of `3x + 1` in odd-valley coordinates (`a₀, a₁, d₀, d₁ ≥ 1`,
`w₀, w₁` completely arbitrary odd integers — ZERO constant-prefix assumption!). -/
structure SymTwoCircuitPos where
  a₀ : ℕ
  a₁ : ℕ
  d₀ : ℕ
  d₁ : ℕ
  w₀ : ℕ
  w₁ : ℕ
  ha0_pos : 1 ≤ a₀
  ha1_pos : 1 ≤ a₁
  hd0_pos : 1 ≤ d₀
  hd1_pos : 1 ≤ d₁
  hw0_odd : w₀ % 2 = 1
  hw1_odd : w₁ % 2 = 1
  hstep0 : w₀ * 3 ^ a₀ - 1 = 2 ^ d₀ * (w₁ * 2 ^ a₁ - 1)
  hstep1 : w₁ * 3 ^ a₁ - 1 = 2 ^ d₁ * (w₀ * 2 ^ a₀ - 1)

private lemma symTwoCircuitPos_exact_eliminated (c : SymTwoCircuitPos) :
    3 ^ (c.a₀ + c.a₁) < 2 ^ (c.a₀ + c.a₁ + c.d₀ + c.d₁) ∧
    c.w₀ * (2 ^ (c.a₀ + c.a₁ + c.d₀ + c.d₁) - 3 ^ (c.a₀ + c.a₁)) =
      2 ^ (c.d₀ + c.a₁) * (2 ^ c.d₁ - 1) + 3 ^ c.a₁ * (2 ^ c.d₀ - 1) ∧
    c.w₁ * (2 ^ (c.a₀ + c.a₁ + c.d₀ + c.d₁) - 3 ^ (c.a₀ + c.a₁)) =
      2 ^ (c.d₁ + c.a₀) * (2 ^ c.d₀ - 1) + 3 ^ c.a₀ * (2 ^ c.d₁ - 1) := by
  have hw0_pos : 1 ≤ c.w₀ := by have := c.hw0_odd; omega
  have hw1_pos : 1 ≤ c.w₁ := by have := c.hw1_odd; omega
  have hlt0 : c.w₀ * 3 ^ c.a₀ < 2 ^ c.d₀ * (c.w₁ * 2 ^ c.a₁) := by
    have h1 : 1 ≤ c.w₀ * 3 ^ c.a₀ := Nat.mul_pos hw0_pos (Nat.one_le_pow _ _ (by decide))
    have h2 : 1 ≤ c.w₁ * 2 ^ c.a₁ := Nat.mul_pos hw1_pos (Nat.one_le_pow _ _ (by decide))
    have h2d : 2 ≤ 2 ^ c.d₀ := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ c.d₀ := Nat.pow_le_pow_right (by decide) c.hd0_pos
    have hexp : 2 ^ c.d₀ * (c.w₁ * 2 ^ c.a₁ - 1) + 2 ^ c.d₀ = 2 ^ c.d₀ * (c.w₁ * 2 ^ c.a₁) := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel h2]
    have := c.hstep0; omega
  have hlt1 : c.w₁ * 3 ^ c.a₁ < 2 ^ c.d₁ * (c.w₀ * 2 ^ c.a₀) := by
    have h1 : 1 ≤ c.w₁ * 3 ^ c.a₁ := Nat.mul_pos hw1_pos (Nat.one_le_pow _ _ (by decide))
    have h2 : 1 ≤ c.w₀ * 2 ^ c.a₀ := Nat.mul_pos hw0_pos (Nat.one_le_pow _ _ (by decide))
    have h2d : 2 ≤ 2 ^ c.d₁ := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ c.d₁ := Nat.pow_le_pow_right (by decide) c.hd1_pos
    have hexp : 2 ^ c.d₁ * (c.w₀ * 2 ^ c.a₀ - 1) + 2 ^ c.d₁ = 2 ^ c.d₁ * (c.w₀ * 2 ^ c.a₀) := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel h2]
    have := c.hstep1; omega
  have h3lt : 3 ^ (c.a₀ + c.a₁) < 2 ^ (c.a₀ + c.a₁ + c.d₀ + c.d₁) := by
    have hmul : (c.w₀ * 3 ^ c.a₀) * (c.w₁ * 3 ^ c.a₁) <
        (2 ^ c.d₀ * (c.w₁ * 2 ^ c.a₁)) * (2 ^ c.d₁ * (c.w₀ * 2 ^ c.a₀)) :=
      Nat.mul_lt_mul'' hlt0 hlt1
    have hl : (c.w₀ * 3 ^ c.a₀) * (c.w₁ * 3 ^ c.a₁) = (c.w₀ * c.w₁) * 3 ^ (c.a₀ + c.a₁) := by
      rw [pow_add]; ring
    have hr : (2 ^ c.d₀ * (c.w₁ * 2 ^ c.a₁)) * (2 ^ c.d₁ * (c.w₀ * 2 ^ c.a₀)) =
        (c.w₀ * c.w₁) * 2 ^ (c.a₀ + c.a₁ + c.d₀ + c.d₁) := by
      rw [pow_add, pow_add, pow_add]; ring
    rw [hl, hr] at hmul
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hle0a : 1 ≤ c.w₀ * 3 ^ c.a₀ := Nat.mul_pos hw0_pos (Nat.one_le_pow _ _ (by decide))
  have hle0b : 1 ≤ c.w₁ * 2 ^ c.a₁ := Nat.mul_pos hw1_pos (Nat.one_le_pow _ _ (by decide))
  have hle1a : 1 ≤ c.w₁ * 3 ^ c.a₁ := Nat.mul_pos hw1_pos (Nat.one_le_pow _ _ (by decide))
  have hle1b : 1 ≤ c.w₀ * 2 ^ c.a₀ := Nat.mul_pos hw0_pos (Nat.one_le_pow _ _ (by decide))
  have hleD : 3 ^ (c.a₀ + c.a₁) ≤ 2 ^ (c.a₀ + c.a₁ + c.d₀ + c.d₁) := le_of_lt h3lt
  have h2d0 : 1 ≤ 2 ^ c.d₀ := Nat.one_le_pow _ _ (by decide)
  have h2d1 : 1 ≤ 2 ^ c.d₁ := Nat.one_le_pow _ _ (by decide)
  have heq0 : c.w₀ * (2 ^ (c.a₀ + c.a₁ + c.d₀ + c.d₁) - 3 ^ (c.a₀ + c.a₁)) =
      2 ^ (c.d₀ + c.a₁) * (2 ^ c.d₁ - 1) + 3 ^ c.a₁ * (2 ^ c.d₀ - 1) := by
    have hs0 := c.hstep0; have hs1 := c.hstep1
    zify [hle0a, hle0b, hle1a, hle1b, hleD, h2d0, h2d1] at hs0 hs1 ⊢
    rw [pow_add, pow_add, pow_add, pow_add, pow_add]
    linear_combination -(2 : ℤ) ^ c.d₀ * (2 : ℤ) ^ c.a₁ * hs1 - (3 : ℤ) ^ c.a₁ * hs0
  have heq1 : c.w₁ * (2 ^ (c.a₀ + c.a₁ + c.d₀ + c.d₁) - 3 ^ (c.a₀ + c.a₁)) =
      2 ^ (c.d₁ + c.a₀) * (2 ^ c.d₀ - 1) + 3 ^ c.a₀ * (2 ^ c.d₁ - 1) := by
    have hs0 := c.hstep0; have hs1 := c.hstep1
    zify [hle0a, hle0b, hle1a, hle1b, hleD, h2d0, h2d1] at hs0 hs1 ⊢
    rw [pow_add, pow_add, pow_add, pow_add, pow_add]
    linear_combination -(2 : ℤ) ^ c.d₁ * (2 : ℤ) ^ c.a₀ * hs0 - (3 : ℤ) ^ c.a₀ * hs1
  exact ⟨h3lt, heq0, heq1⟩

/-- **THEOREM 3 (ALL-`K` EQUAL-ASCENT `2`-CIRCUIT EXACT FACTORED DIFFERENCE LAW)**:
For **EVERY** equal-ascent `2`-circuit `c : SymTwoCircuitPos` with `c.a₀ = c.a₁` (`a := c.a₀`):
1. If `c.d₀ = c.d₁`, then `c.w₀ = c.w₁` (collapses to a `1`-circuit);
2. If `c.d₁ < c.d₀`, then `c.w₁ < c.w₀`, **`2 ^ c.d₁ ∣ (c.w₀ - c.w₁)`**, AND writing
   `t := (c.w₀ - c.w₁) / 2 ^ c.d₁`:
   **`t % 2 = 1`** AND
   **`t * (2 ^ (2 * a + c.d₀ + c.d₁) - 3 ^ (2 * a)) = (3 ^ a - 2 ^ a) * (2 ^ (c.d₀ - c.d₁) - 1)`**! -/
theorem equal_ascent_two_circuit_exact_difference_law (c : SymTwoCircuitPos) (ha : c.a₀ = c.a₁) :
    (c.d₀ = c.d₁ → c.w₀ = c.w₁) ∧
    (c.d₁ < c.d₀ →
      c.w₁ < c.w₀ ∧
      2 ^ c.d₁ ∣ (c.w₀ - c.w₁) ∧
      ((c.w₀ - c.w₁) / 2 ^ c.d₁) % 2 = 1 ∧
      ((c.w₀ - c.w₁) / 2 ^ c.d₁) * (2 ^ (2 * c.a₀ + c.d₀ + c.d₁) - 3 ^ (2 * c.a₀)) =
        (3 ^ c.a₀ - 2 ^ c.a₀) * (2 ^ (c.d₀ - c.d₁) - 1)) := by
  obtain ⟨h3lt, heq0, heq1⟩ := symTwoCircuitPos_exact_eliminated c
  set a := c.a₀
  rw [← ha, ← two_mul] at h3lt heq0 heq1
  set D := 2 ^ (2 * a + c.d₀ + c.d₁) - 3 ^ (2 * a)
  have hDpos : 0 < D := Nat.sub_pos_of_lt h3lt
  constructor
  · intro hd
    rw [hd] at heq0 heq1
    exact Nat.eq_of_mul_eq_mul_right hDpos (heq0.trans heq1.symm)
  · intro hdlt
    have h2lt3 : 2 ^ a < 3 ^ a := Nat.pow_lt_pow_left (by decide) (by have := c.ha0_pos; omega)
    have h2d_lt : 2 ^ c.d₁ < 2 ^ c.d₀ := Nat.pow_lt_pow_right (by decide) hdlt
    have hdiff_z : ((c.w₀ : ℤ) - (c.w₁ : ℤ)) * (D : ℤ) =
        ((3 ^ a - 2 ^ a : ℕ) : ℤ) * ((2 ^ c.d₁ : ℕ) : ℤ) * ((2 ^ (c.d₀ - c.d₁) - 1 : ℕ) : ℤ) := by
      have h2d0 : 1 ≤ 2 ^ c.d₀ := Nat.one_le_pow _ _ (by decide)
      have h2d1 : 1 ≤ 2 ^ c.d₁ := Nat.one_le_pow _ _ (by decide)
      have h2dd : 1 ≤ 2 ^ (c.d₀ - c.d₁) := Nat.one_le_pow _ _ (by decide)
      zify [h2d0, h2d1, h2dd, le_of_lt h2lt3] at heq0 heq1 ⊢
      have hp1 : (2 : ℤ) ^ (c.d₀ + a) = (2 : ℤ) ^ c.d₀ * (2 : ℤ) ^ a := pow_add 2 c.d₀ a
      have hp2 : (2 : ℤ) ^ (c.d₁ + a) = (2 : ℤ) ^ c.d₁ * (2 : ℤ) ^ a := pow_add 2 c.d₁ a
      have hp3 : (2 : ℤ) ^ c.d₀ = (2 : ℤ) ^ c.d₁ * (2 : ℤ) ^ (c.d₀ - c.d₁) := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hdlt)]
      rw [hp1] at heq0
      rw [hp2] at heq1
      rw [hp3] at heq0 heq1
      linear_combination heq0 - heq1
    have hw1_lt_w0 : c.w₁ < c.w₀ := by
      have hrhs_pos : (0 : ℤ) <
          ((3 ^ a - 2 ^ a : ℕ) : ℤ) * ((2 ^ c.d₁ : ℕ) : ℤ) * ((2 ^ (c.d₀ - c.d₁) - 1 : ℕ) : ℤ) := by
        have h1 : (0 : ℤ) < ((3 ^ a - 2 ^ a : ℕ) : ℤ) := by exact_mod_cast (show 0 < 3 ^ a - 2 ^ a by omega)
        have h2 : (0 : ℤ) < ((2 ^ c.d₁ : ℕ) : ℤ) := by positivity
        have h3 : (0 : ℤ) < ((2 ^ (c.d₀ - c.d₁) - 1 : ℕ) : ℤ) := by
          have : 2 ≤ 2 ^ (c.d₀ - c.d₁) := by
            calc 2 = 2 ^ 1 := by decide
              _ ≤ 2 ^ (c.d₀ - c.d₁) := Nat.pow_le_pow_right (by decide) (by omega)
          exact_mod_cast (show 0 < 2 ^ (c.d₀ - c.d₁) - 1 by omega)
        positivity
      have hDz : (0 : ℤ) < (D : ℤ) := by exact_mod_cast hDpos
      have hsub_pos : (0 : ℤ) < (c.w₀ : ℤ) - (c.w₁ : ℤ) := by nlinarith
      omega
    have hdiff_nat : (c.w₀ - c.w₁) * D = 2 ^ c.d₁ * ((3 ^ a - 2 ^ a) * (2 ^ (c.d₀ - c.d₁) - 1)) := by
      have hz : (((c.w₀ - c.w₁) * D : ℕ) : ℤ) =
          ((2 ^ c.d₁ * ((3 ^ a - 2 ^ a) * (2 ^ (c.d₀ - c.d₁) - 1)) : ℕ) : ℤ) := by
        push_cast [le_of_lt hw1_lt_w0]
        rw [hdiff_z]; push_cast; ring
      exact_mod_cast hz
    have hD_odd : D % 2 = 1 := by
      have h2d : 2 ∣ 2 ^ (2 * a + c.d₀ + c.d₁) := by
        calc 2 = 2 ^ 1 := by decide
          _ ∣ 2 ^ (2 * a + c.d₀ + c.d₁) := Nat.pow_dvd_pow 2 (by have := c.ha0_pos; omega)
      have h0 := Nat.mod_eq_zero_of_dvd h2d
      have h3odd : 3 ^ (2 * a) % 2 = 1 := by rw [Nat.pow_mod]; norm_num
      have hsub : D + 3 ^ (2 * a) = 2 ^ (2 * a + c.d₀ + c.d₁) := Nat.sub_add_cancel (le_of_lt h3lt)
      omega
    have hcop : Nat.Coprime (2 ^ c.d₁) D := by
      have h2D : Nat.Coprime 2 D := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hD_odd)
      exact h2D.pow_left c.d₁
    have h2d1_dvd : 2 ^ c.d₁ ∣ (c.w₀ - c.w₁) :=
      hcop.dvd_of_dvd_mul_right ⟨(3 ^ a - 2 ^ a) * (2 ^ (c.d₀ - c.d₁) - 1), by rw [hdiff_nat]⟩
    set t := (c.w₀ - c.w₁) / 2 ^ c.d₁
    have ht_eq : t * D = (3 ^ a - 2 ^ a) * (2 ^ (c.d₀ - c.d₁) - 1) := by
      have hmul : 2 ^ c.d₁ * (t * D) = 2 ^ c.d₁ * ((3 ^ a - 2 ^ a) * (2 ^ (c.d₀ - c.d₁) - 1)) := by
        rw [← mul_assoc, Nat.mul_div_cancel' h2d1_dvd, hdiff_nat]
      exact Nat.eq_of_mul_eq_mul_left (Nat.one_le_pow _ _ (by decide)) hmul
    have ht_odd : t % 2 = 1 := by
      have h32_odd : (3 ^ a - 2 ^ a) % 2 = 1 := by
        have h3o : 3 ^ a % 2 = 1 := by rw [Nat.pow_mod]; norm_num
        have h2e : 2 ^ a % 2 = 0 := Nat.mod_eq_zero_of_dvd (by
          calc 2 = 2 ^ 1 := by decide
            _ ∣ 2 ^ a := Nat.pow_dvd_pow 2 c.ha0_pos)
        omega
      have hdd_odd : (2 ^ (c.d₀ - c.d₁) - 1) % 2 = 1 := by
        have h2e : 2 ^ (c.d₀ - c.d₁) % 2 = 0 := Nat.mod_eq_zero_of_dvd (by
          calc 2 = 2 ^ 1 := by decide
            _ ∣ 2 ^ (c.d₀ - c.d₁) := Nat.pow_dvd_pow 2 (by omega))
        have h1 : 1 ≤ 2 ^ (c.d₀ - c.d₁) := Nat.one_le_pow _ _ (by decide)
        omega
      have hm := congrArg (· % 2) ht_eq
      rw [Nat.mul_mod t D, hD_odd, Nat.mul_mod (3 ^ a - 2 ^ a), h32_odd, hdd_odd] at hm
      omega
    exact ⟨hw1_lt_w0, h2d1_dvd, ht_odd, ht_eq⟩

private def checkEqualAscentSmall : Bool :=
  (List.range 9).all (fun a' =>
    let a := a' + 1
    (List.range 16).all (fun d1' =>
      let d₁ := d1' + 1
      ([2, 4, 6, 8] : List ℕ).all (fun diff =>
        let d₀ := d₁ + diff
        let r := (d₀ + d₁) / 2
        if a + r ≤ 9 && 3 ^ (2 * a) < 2 ^ (2 * a + d₀ + d₁) then
          let D := 2 ^ (2 * a + d₀ + d₁) - 3 ^ (2 * a)
          ((3 ^ a - 2 ^ a) * (2 ^ diff - 1)) % D != 0
        else true)))

private lemma checkEqualAscentSmall_ok : checkEqualAscentSmall = true := by decide

/-- **THEOREM 4 (ALL-`K` ZERO-BAKER EQUAL-ASCENT `2`-CIRCUIT EVEN-GAP EXCLUSION `|d₀ - d₁| ∈ {2, 4, 6, 8}`)**:
For **EVERY** equal-ascent `2`-circuit `c : SymTwoCircuitPos` (`c.a₀ = c.a₁`, ALL `a ≥ 1`, ALL
`d₀, d₁ ≥ 1`, ALL odd `w₀, w₁` unbounded, ZERO Baker!):
NO primitive equal-ascent `2`-circuit exists with `c.d₁ < c.d₀`, `(c.d₀ + c.d₁) % 2 = 0`, and
`c.d₀ - c.d₁ ≤ 8` (i.e., `c.d₀ - c.d₁ ∈ {2, 4, 6, 8}`)!
Falsified over `ℤ_{(2)}` at `a = 1, d₀ = 3, d₁ = 1` (`d₀ - d₁ = 2`) by `{19/55, 7/55}`! -/
theorem no_equal_ascent_two_circuit_even_drop_gap_le_eight_zero_baker (c : SymTwoCircuitPos)
    (ha : c.a₀ = c.a₁) (hdlt : c.d₁ < c.d₀) (hev : (c.d₀ + c.d₁) % 2 = 0)
    (hgap : c.d₀ - c.d₁ ≤ 8) : False := by
  obtain ⟨_, _, ht_odd, ht_eq⟩ := (equal_ascent_two_circuit_exact_difference_law c ha).2 hdlt
  set a := c.a₀
  set r := (c.d₀ + c.d₁) / 2
  have h2r : c.d₀ + c.d₁ = 2 * r := by omega
  have ha_pos : 1 ≤ a := c.ha0_pos
  have hd1_pos : 1 ≤ c.d₁ := c.hd1_pos
  have h3lt_full : 3 ^ (2 * a) < 2 ^ (2 * a + c.d₀ + c.d₁) := by
    have h := (symTwoCircuitPos_exact_eliminated c).1
    rwa [← ha, ← two_mul] at h
  have h3lt_half : 3 ^ a < 2 ^ (a + r) := by
    by_contra hle
    push Not at hle
    have hsq : (2 ^ (a + r)) ^ 2 ≤ (3 ^ a) ^ 2 := Nat.pow_le_pow_left hle 2
    have hl : (2 ^ (a + r)) ^ 2 = 2 ^ (2 * a + c.d₀ + c.d₁) := by
      rw [← pow_mul]; congr 1; omega
    have hr : (3 ^ a) ^ 2 = 3 ^ (2 * a) := by rw [← pow_mul, mul_comm]
    omega
  by_cases h10 : 10 ≤ a + r
  · -- Large regime `a + r ≥ 10`: `221 ≤ 2^(a + r) - 3^a` (ZERO Baker!) ⇒ `442 * 3^a < D ≤ 255 * 3^a`!
    have h221 : 221 ≤ 2 ^ (a + r) - 3 ^ a := by
      by_cases ha1 : a = 1
      · rw [ha1] at h10 ⊢
        have h1024 : 1024 ≤ 2 ^ (1 + r) := by
          calc 1024 = 2 ^ 10 := by decide
            _ ≤ 2 ^ (1 + r) := Nat.pow_le_pow_right (by decide) h10
        omega
      · exact two_pow_sub_three_pow_ge_221_of_S_ge_10 h10 (by omega) h3lt_half
    have hD_fac : 2 ^ (2 * a + c.d₀ + c.d₁) - 3 ^ (2 * a) =
        (2 ^ (a + r) - 3 ^ a) * (2 ^ (a + r) + 3 ^ a) := by
      have h1 : 2 ^ (2 * a + c.d₀ + c.d₁) = (2 ^ (a + r)) ^ 2 := by
        rw [← pow_mul]; congr 1; omega
      have h2 : 3 ^ (2 * a) = (3 ^ a) ^ 2 := by rw [← pow_mul, mul_comm]
      rw [h1, h2] at h3lt_full ⊢
      zify [le_of_lt h3lt_full, le_of_lt h3lt_half]
      ring
    have hD_gt : 442 * 3 ^ a < 2 ^ (2 * a + c.d₀ + c.d₁) - 3 ^ (2 * a) := by
      rw [hD_fac]
      have hsum_gt : 2 * 3 ^ a < 2 ^ (a + r) + 3 ^ a := by omega
      calc 442 * 3 ^ a = 221 * (2 * 3 ^ a) := by ring
        _ < 221 * (2 ^ (a + r) + 3 ^ a) := Nat.mul_lt_mul_of_pos_left hsum_gt (by decide)
        _ ≤ (2 ^ (a + r) - 3 ^ a) * (2 ^ (a + r) + 3 ^ a) := Nat.mul_le_mul_right _ h221
    have hD_le : 2 ^ (2 * a + c.d₀ + c.d₁) - 3 ^ (2 * a) ≤ 255 * 3 ^ a := by
      have ht_pos : 1 ≤ (c.w₀ - c.w₁) / 2 ^ c.d₁ :=
        Nat.pos_of_ne_zero (fun h0 => by rw [h0] at ht_odd; simp at ht_odd)
      have h255 : 2 ^ (c.d₀ - c.d₁) - 1 ≤ 255 := by
        have : 2 ^ (c.d₀ - c.d₁) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) hgap
        omega
      calc 2 ^ (2 * a + c.d₀ + c.d₁) - 3 ^ (2 * a)
          = 1 * (2 ^ (2 * a + c.d₀ + c.d₁) - 3 ^ (2 * a)) := (one_mul _).symm
        _ ≤ ((c.w₀ - c.w₁) / 2 ^ c.d₁) * (2 ^ (2 * a + c.d₀ + c.d₁) - 3 ^ (2 * a)) :=
            Nat.mul_le_mul_right _ ht_pos
        _ = (3 ^ a - 2 ^ a) * (2 ^ (c.d₀ - c.d₁) - 1) := ht_eq
        _ ≤ 3 ^ a * 255 := Nat.mul_le_mul (Nat.sub_le _ _) h255
        _ = 255 * 3 ^ a := mul_comm _ _
    omega
  · -- Small regime `a + r ≤ 9`: finite check via `checkEqualAscentSmall_ok`!
    have ha_le9 : a ≤ 9 := by omega
    have hd1_le16 : c.d₁ ≤ 16 := by omega
    have hdiff_mem : c.d₀ - c.d₁ ∈ ([2, 4, 6, 8] : List ℕ) := by
      have hdiff_even : (c.d₀ - c.d₁) % 2 = 0 := by omega
      have hdiff_pos : 1 ≤ c.d₀ - c.d₁ := by omega
      have : c.d₀ - c.d₁ = 2 ∨ c.d₀ - c.d₁ = 4 ∨ c.d₀ - c.d₁ = 6 ∨ c.d₀ - c.d₁ = 8 := by omega
      rcases this with h | h | h | h <;> simp [h]
    have hchk := checkEqualAscentSmall_ok
    unfold checkEqualAscentSmall at hchk
    have h1 := List.all_eq_true.mp hchk (a - 1) (List.mem_range.mpr (by omega))
    have h2 := List.all_eq_true.mp h1 (c.d₁ - 1) (List.mem_range.mpr (by omega))
    have h3 := List.all_eq_true.mp h2 (c.d₀ - c.d₁) hdiff_mem
    rw [show a - 1 + 1 = a by omega, show c.d₁ - 1 + 1 = c.d₁ by omega,
        show c.d₁ + (c.d₀ - c.d₁) = c.d₀ by omega] at h3
    have hcond : (decide (a + (c.d₀ + c.d₁) / 2 ≤ 9) &&
        decide (3 ^ (2 * a) < 2 ^ (2 * a + c.d₀ + c.d₁))) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, h3lt_full⟩
    simp only [hcond, ↓reduceIte, bne_iff_ne] at h3
    have hmod0 : ((3 ^ a - 2 ^ a) * (2 ^ (c.d₀ - c.d₁) - 1)) %
        (2 ^ (2 * a + c.d₀ + c.d₁) - 3 ^ (2 * a)) = 0 := by
      rw [← ht_eq, Nat.mul_mod_left]
    exact h3 hmod0

end EqualAscentTwoCircuits

/-! ## §3. ALL-`K` Equal-Drop `2`-Circuit (`d₀ = d₁ = d`) Universal Divisibility & QR / Fermat-Order Exclusions -/

section EqualDropTwoCircuits

private lemma dvd_mod_closed_w6 {N M : ℕ} (S : ℕ → Prop)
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
      have hqN : D / p ∣ N := dvd_trans ⟨p, (Nat.div_mul_cancel hpD).symm⟩ hDN
      rw [← Nat.mul_div_cancel' hpD]
      exact hmul p (D / p) (hprimes p hp hpN) (ih (D / p) hq_lt hq_pos hqN)

private lemma prime_mod8_one_or_seven_of_dvd_two_pow_odd_sub_one_w6 {m p : ℕ} (hm : m % 2 = 1)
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

private lemma prime_mod8_one_of_dvd_two_pow_four_mul_add_one_w6 {m p : ℕ} (hm : 1 ≤ m)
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

private lemma prime_dvd_two_pow_two_pow_sub_one_w6 {t p : ℕ} (hp : p.Prime)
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
          exact prime_mod8_one_of_dvd_two_pow_four_mul_add_one_w6 (Nat.one_le_pow _ _ (by decide)) hp hr

/-- **THEOREM 5 (ALL-`K` EQUAL-DROP `2`-CIRCUIT UNIVERSAL DIVISIBILITY LAW)**:
For **EVERY** equal-drop `2`-circuit `c : SymTwoCircuitPos` with `c.d₀ = c.d₁` (`d := c.d₀`) and
`c.a₀ < c.a₁` (ALL `d, a₀, a₁, w₀, w₁` completely unbounded!):
1. `c.w₀ * (2 ^ (c.a₀ + c.a₁ + 2 * d) - 3 ^ (c.a₀ + c.a₁)) = (2 ^ d - 1) * (2 ^ (d + c.a₁) + 3 ^ c.a₁)`;
2. `c.w₁ * (2 ^ (c.a₀ + c.a₁ + 2 * d) - 3 ^ (c.a₀ + c.a₁)) = (2 ^ d - 1) * (2 ^ (d + c.a₀) + 3 ^ c.a₀)`;
3. **Universal Eliminated Divisibility**:
   **`(2 ^ (c.a₀ + c.a₁ + 2 * d) - 3 ^ (c.a₀ + c.a₁)) ∣ (2 ^ d - 1) * (3 ^ (c.a₁ - c.a₀) - 2 ^ (c.a₁ - c.a₀))`**! -/
theorem equal_drop_two_circuit_universal_divisibility_law (c : SymTwoCircuitPos)
    (hd : c.d₀ = c.d₁) (halt : c.a₀ < c.a₁) :
    3 ^ (c.a₀ + c.a₁) < 2 ^ (c.a₀ + c.a₁ + 2 * c.d₀) ∧
    c.w₀ * (2 ^ (c.a₀ + c.a₁ + 2 * c.d₀) - 3 ^ (c.a₀ + c.a₁)) =
      (2 ^ c.d₀ - 1) * (2 ^ (c.d₀ + c.a₁) + 3 ^ c.a₁) ∧
    c.w₁ * (2 ^ (c.a₀ + c.a₁ + 2 * c.d₀) - 3 ^ (c.a₀ + c.a₁)) =
      (2 ^ c.d₀ - 1) * (2 ^ (c.d₀ + c.a₀) + 3 ^ c.a₀) ∧
    (2 ^ (c.a₀ + c.a₁ + 2 * c.d₀) - 3 ^ (c.a₀ + c.a₁)) ∣
      (2 ^ c.d₀ - 1) * (3 ^ (c.a₁ - c.a₀) - 2 ^ (c.a₁ - c.a₀)) := by
  obtain ⟨h3lt, heq0, heq1⟩ := symTwoCircuitPos_exact_eliminated c
  set d := c.d₀
  rw [← hd] at h3lt heq0 heq1
  have hexp : c.a₀ + c.a₁ + d + d = c.a₀ + c.a₁ + 2 * d := by omega
  rw [hexp] at h3lt heq0 heq1
  have hf0 : c.w₀ * (2 ^ (c.a₀ + c.a₁ + 2 * d) - 3 ^ (c.a₀ + c.a₁)) =
      (2 ^ d - 1) * (2 ^ (d + c.a₁) + 3 ^ c.a₁) := by rw [heq0]; ring
  have hf1 : c.w₁ * (2 ^ (c.a₀ + c.a₁ + 2 * d) - 3 ^ (c.a₀ + c.a₁)) =
      (2 ^ d - 1) * (2 ^ (d + c.a₀) + 3 ^ c.a₀) := by rw [heq1]; ring
  set D := 2 ^ (c.a₀ + c.a₁ + 2 * d) - 3 ^ (c.a₀ + c.a₁)
  -- Eliminate `3^a₁` between `hf0` and `hf1`: `D ∣ 2^(d + a₀) * (2^d - 1) * (3^(a₁ - a₀) - 2^(a₁ - a₀))`!
  have hdvd_mul : D ∣ 2 ^ (d + c.a₀) * ((2 ^ d - 1) * (3 ^ (c.a₁ - c.a₀) - 2 ^ (c.a₁ - c.a₀))) := by
    have h2lt3 : 2 ^ (c.a₁ - c.a₀) ≤ 3 ^ (c.a₁ - c.a₀) := Nat.pow_le_pow_left (by decide) _
    have hcomb_z : ((2 ^ (d + c.a₀) * ((2 ^ d - 1) * (3 ^ (c.a₁ - c.a₀) - 2 ^ (c.a₁ - c.a₀))) : ℕ) : ℤ) =
        (D : ℤ) * ((3 : ℤ) ^ (c.a₁ - c.a₀) * (c.w₁ : ℤ) - (c.w₀ : ℤ)) := by
      have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide)
      zify [h1, h2lt3] at hf0 hf1 ⊢
      have hp3 : (3 : ℤ) ^ c.a₁ = (3 : ℤ) ^ c.a₀ * (3 : ℤ) ^ (c.a₁ - c.a₀) := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt halt)]
      have hp2 : (2 : ℤ) ^ (d + c.a₁) = (2 : ℤ) ^ (d + c.a₀) * (2 : ℤ) ^ (c.a₁ - c.a₀) := by
        rw [← pow_add]; congr 1; omega
      rw [hp3, hp2] at hf0
      linear_combination hf0 - (3 : ℤ) ^ (c.a₁ - c.a₀) * hf1
    have hdvd_z : (D : ℤ) ∣
        ((2 ^ (d + c.a₀) * ((2 ^ d - 1) * (3 ^ (c.a₁ - c.a₀) - 2 ^ (c.a₁ - c.a₀))) : ℕ) : ℤ) :=
      ⟨_, hcomb_z⟩
    exact Int.natCast_dvd_natCast.mp hdvd_z
  have hD_odd : D % 2 = 1 := by
    have h2d : 2 ∣ 2 ^ (c.a₀ + c.a₁ + 2 * d) := by
      calc 2 = 2 ^ 1 := by decide
        _ ∣ 2 ^ (c.a₀ + c.a₁ + 2 * d) := Nat.pow_dvd_pow 2 (by have := c.ha0_pos; omega)
    have h0 := Nat.mod_eq_zero_of_dvd h2d
    have h3odd : 3 ^ (c.a₀ + c.a₁) % 2 = 1 := by rw [Nat.pow_mod]; norm_num
    have hsub : D + 3 ^ (c.a₀ + c.a₁) = 2 ^ (c.a₀ + c.a₁ + 2 * d) := Nat.sub_add_cancel (le_of_lt h3lt)
    omega
  have hcop : Nat.Coprime D (2 ^ (d + c.a₀)) :=
    (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hD_odd)).pow_right _
  exact ⟨h3lt, hf0, hf1, hcop.dvd_of_dvd_mul_left hdvd_mul⟩

/-- **THEOREM 6 (ALL-`K` EQUAL-DROP UNIT-ASCENT-GAP `|a₁ - a₀| = 1` QUADRATIC-RECIPROCITY & FERMAT EXCLUSIONS!)**:
For **EVERY** equal-drop `2`-circuit `c : SymTwoCircuitPos` with `c.d₀ = c.d₁` (`d := c.d₀`) and
`c.a₁ = c.a₀ + 1` (ALL `a₀ ≥ 1`, ALL odd `w₀, w₁` completely unbounded, ZERO Baker!):
1. **`D ∣ 2 ^ d - 1`** AND **`D % 8 = 5`** (where `D = 2 ^ (2 * c.a₀ + 2 * d + 1) - 3 ^ (2 * c.a₀ + 1)`);
2. **ALL ODD `d ≥ 1` (`50%` of ALL `d`!) → `False`** (via Quadratic Reciprocity `(2/p) = +1 ⇒ D % 8 ∈ {1, 7}`);
3. **ALL `d = 2 ^ t` (`∀ t ≥ 1`!) → `False`** (via Fermat-order factorization + `3 ∤ D` + `5 ∤ D` ⇒ `D % 8 = 1`)!
Falsified over `ℤ_{(2)}` at `d = 1` (ODD) by `{29/5, 23/5}` AND at `d = 2 = 2^1` by `{49/101, 31/101}`! -/
theorem no_equal_drop_unit_ascent_gap_odd_or_pow_two_d (c : SymTwoCircuitPos)
    (hd : c.d₀ = c.d₁) (ha1 : c.a₁ = c.a₀ + 1) :
    let D := 2 ^ (2 * c.a₀ + 2 * c.d₀ + 1) - 3 ^ (2 * c.a₀ + 1)
    (D ∣ 2 ^ c.d₀ - 1 ∧ D % 8 = 5) ∧
    (c.d₀ % 2 = 1 → False) ∧
    (∀ t : ℕ, 1 ≤ t → c.d₀ = 2 ^ t → False) := by
  intro D
  obtain ⟨h3lt, _, _, hdvd⟩ := equal_drop_two_circuit_universal_divisibility_law c hd (by omega)
  set a := c.a₀
  set d := c.d₀
  have hS_eq : a + c.a₁ + 2 * d = 2 * a + 2 * d + 1 := by omega
  have hK_eq : a + c.a₁ = 2 * a + 1 := by omega
  have hdiff : c.a₁ - a = 1 := by omega
  rw [hS_eq, hK_eq] at h3lt hdvd
  rw [hdiff] at hdvd
  have hdvd' : D ∣ 2 ^ d - 1 := by simpa using hdvd
  have hDpos : 0 < D := Nat.sub_pos_of_lt h3lt
  have hsub : D + 3 ^ (2 * a + 1) = 2 ^ (2 * a + 2 * d + 1) := Nat.sub_add_cancel (le_of_lt h3lt)
  have hD5 : D % 8 = 5 := by
    have h80 : 2 ^ (2 * a + 2 * d + 1) % 8 = 0 := Nat.mod_eq_zero_of_dvd (by
      calc 8 = 2 ^ 3 := by decide
        _ ∣ 2 ^ (2 * a + 2 * d + 1) := Nat.pow_dvd_pow 2 (by have := c.ha0_pos; have := c.hd0_pos; omega))
    have h3m8 : 3 ^ (2 * a + 1) % 8 = 3 := by rw [three_pow_mod_eight_w6]; simp
    have hm := congrArg (· % 8) hsub
    rw [h80, Nat.add_mod, h3m8] at hm
    omega
  have h3ndvdD : ¬(3 ∣ D) := by
    intro h3D
    have h3p : 3 ∣ 3 ^ (2 * a + 1) := by
      calc 3 = 3 ^ 1 := by decide
        _ ∣ 3 ^ (2 * a + 1) := Nat.pow_dvd_pow 3 (by omega)
    have hm := Nat.mod_eq_zero_of_dvd (hsub ▸ dvd_add h3D h3p)
    rw [two_pow_mod_three_w6] at hm
    split_ifs at hm
  refine ⟨⟨hdvd', hD5⟩, ?_, ?_⟩
  · -- Part 2: ALL ODD `d ≥ 1` → `False` via QR `(2/p) = +1`!
    intro hd_odd
    have hD17 : D % 8 = 1 ∨ D % 8 = 7 := by
      apply dvd_mod_closed_w6 (N := 2 ^ d - 1) (M := 8) (fun r => r = 1 ∨ r = 7)
      · left; decide
      · intro x y hx hy
        rw [Nat.mul_mod]
        rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy] <;> decide
      · intro p hp hpN
        exact prime_mod8_one_or_seven_of_dvd_two_pow_odd_sub_one_w6 hd_odd hp hpN
      · exact hDpos
      · exact hdvd'
    omega
  · -- Part 3: ALL `d = 2 ^ t` (`t ≥ 1`) → `False` via Fermat-order factorization + `3 ∤ D` + `5 ∤ D`!
    intro t ht hdt
    by_cases ht1 : t = 1
    · subst ht1
      have hd2 : d = 2 := by simpa using hdt
      rw [hd2] at hdvd'
      have hle3 : D ≤ 3 := Nat.le_of_dvd (by decide) hdvd'
      omega
    · have ht2 : 2 ≤ t := by omega
      have h5ndvdD : ¬(5 ∣ D) := by
        intro h5D
        have h4d : 4 ∣ 2 * d := by
          rw [hdt]
          have : 4 ∣ 2 ^ t := by
            calc 4 = 2 ^ 2 := by decide
              _ ∣ 2 ^ t := Nat.pow_dvd_pow 2 ht2
          exact dvd_mul_of_dvd_right this 2
        rcases h4d with ⟨q, hq⟩
        have h2S_5 : 2 ^ (2 * a + 2 * d + 1) % 5 = (2 * 4 ^ a) % 5 := by
          have hexp : 2 * a + 2 * d + 1 = 1 + 2 * a + 4 * q := by omega
          rw [hexp, pow_add, pow_add, pow_one, pow_mul, pow_mul, Nat.mul_mod,
              Nat.pow_mod (2 ^ 4)]
          norm_num
        have h3K_5 : 3 ^ (2 * a + 1) % 5 = (3 * 9 ^ a) % 5 := by
          rw [pow_succ', pow_mul]; norm_num
        have hD50 := Nat.mod_eq_zero_of_dvd h5D
        have hm5 := congrArg (· % 5) hsub
        rw [Nat.add_mod, hD50, zero_add, Nat.mod_mod, h2S_5, h3K_5,
            Nat.mul_mod 2 (4 ^ a), Nat.mul_mod 3 (9 ^ a),
            four_pow_mod_five_w6, nine_pow_mod_five_w6] at hm5
        split_ifs at hm5 <;> omega
      rw [hdt] at hdvd'
      have hD1 : D % 8 = 1 := by
        apply dvd_mod_closed_w6 (N := D) (M := 8) (fun r => r = 1)
        · decide
        · intro x y hx hy; rw [Nat.mul_mod, hx, hy]
        · intro p hp hpD
          rcases prime_dvd_two_pow_two_pow_sub_one_w6 hp (dvd_trans hpD hdvd') with rfl | rfl | h1
          · exact absurd hpD h3ndvdD
          · exact absurd hpD h5ndvdD
          · exact h1
        · exact hDpos
        · exact dvd_refl D
      omega

end EqualDropTwoCircuits

/-! ## §4. Double Brutal Falsification Contrast (`3x - 1` & Positive `ℤ_{(2)}` Cycles) & Wave 6 Master -/

section Wave6DoubleFalsificationAndMaster

/-- Explicit positive `ℤ_{(2)}` rational `2`-circuit (`a₀, a₁, d₀, d₁`) certifying why equal-ascent
and equal-drop `ℤ`-integrality obstructions genuinely fail over `ℤ_{(2)}`. -/
structure RatSymTwoCircuit (a₀ a₁ d₀ d₁ : ℕ) where
  w₀ : ℚ
  w₁ : ℚ
  x₀ : ℚ
  x₁ : ℚ
  hx0_pos : 0 < x₀
  hx1_pos : 0 < x₁
  hden0_odd : x₀.den % 2 = 1
  hden1_odd : x₁.den % 2 = 1
  hx0_def : x₀ = w₀ * (2 : ℚ) ^ a₀ - 1
  hx1_def : x₁ = w₁ * (2 : ℚ) ^ a₁ - 1
  hstep0 : w₀ * (3 : ℚ) ^ a₀ - 1 = (2 : ℚ) ^ d₀ * x₁
  hstep1 : w₁ * (3 : ℚ) ^ a₁ - 1 = (2 : ℚ) ^ d₁ * x₀

/-- Explicit positive `ℤ_{(2)}` rational `3x + 1` cycle of length `K` certifying exact sharpness
`16 * x_min = 9 * x_max + 7` of Theorem 2 over `ℤ_{(2)}`. -/
structure RatPosCycleW6 (K : ℕ) where
  hk : 0 < K
  x : Fin K → ℚ
  v : Fin K → ℕ
  hx_pos : ∀ i, 0 < x i
  hden_odd : ∀ i, (x i).den % 2 = 1
  hv_pos : ∀ i, 1 ≤ v i
  hstep : ∀ i : Fin K, 3 * x i + 1 = (2 : ℚ) ^ (v i) * x (nextIdx hk i)

/-- **THEOREM 7 (DOUBLE BRUTAL FALSIFICATION CONTRAST — `3x - 1` & POSITIVE `ℤ_{(2)}` RATIONAL CYCLES)**:
Certifies that EVERY Wave 6 theorem passes the mandatory brutal falsification filter:
1. **`3x - 1` `{5, 7}` Amplitude Violation**: `x_min = 5, x_max = 7` violates BOTH `3 * x_min < 2 * x_max`
   (`15 > 14`) AND `16 * x_min ≤ 9 * x_max + 7` (`80 > 70`)!
2. **Positive `ℤ_{(2)}` Exact-Sharpness Witnesses (`16 * x_min = 9 * x_max + 7`)**:
   - `K = 3`: `{23/5, 37/5, 29/5}` (`v = [1, 2, 2]`), attaining `16 * (23/5) = 9 * (37/5) + 7`;
   - `K = 5`: `{319/13, 485/13, 367/13, 557/13, 421/13}` (`v = [1, 2, 1, 2, 2]`), attaining
     `16 * (319/13) = 9 * (557/13) + 7`!
3. **Positive `ℤ_{(2)}` Equal-Ascent `2`-Circuit Witness (`a₀ = a₁ = 1, d₀ = 3, d₁ = 1`)**:
   `{19/55, 7/55}` (`d₀ - d₁ = 2 ≤ 8` even), falsifying Theorem 4 over `ℤ_{(2)}`!
4. **Positive `ℤ_{(2)}` Equal-Drop `2`-Circuit Witnesses (`a₀ = 1, a₁ = 2`)**:
   - `d = 1` (ODD): `{29/5, 23/5}`, falsifying Theorem 6's odd-`d` exclusion over `ℤ_{(2)}`!
   - `d = 2 = 2^1` (POWER OF 2): `{49/101, 31/101}`, falsifying Theorem 6's `d = 2^t` exclusion over `ℤ_{(2)}`! -/
theorem wave6_double_falsification_witnesses :
    -- (1) 3x - 1 {5, 7} violates both 3/2 and 16/9 amplitude bounds:
    (3 * 5 - 1 = 2 * 7 ∧ 3 * 7 - 1 = 4 * 5 ∧ 2 * 7 < 3 * 5 ∧ 9 * 7 + 7 < 16 * 5) ∧
    -- (2) Sharp Z_{(2)} equality 16 * x_min = 9 * x_max + 7 at K = 3 and K = 5:
    (∃ r : RatPosCycleW6 3,
      r.x ⟨0, by decide⟩ = 23 / 5 ∧ r.x ⟨1, by decide⟩ = 37 / 5 ∧
      16 * r.x ⟨0, by decide⟩ = 9 * r.x ⟨1, by decide⟩ + 7) ∧
    (∃ r : RatPosCycleW6 5,
      r.x ⟨0, by decide⟩ = 319 / 13 ∧ r.x ⟨3, by decide⟩ = 557 / 13 ∧
      16 * r.x ⟨0, by decide⟩ = 9 * r.x ⟨3, by decide⟩ + 7) ∧
    -- (3) Z_{(2)} equal-ascent 2-circuit (a0=a1=1, d0=3, d1=1, d0-d1=2):
    (∃ r : RatSymTwoCircuit 1 1 3 1, r.x₀ = 19 / 55 ∧ r.x₁ = 7 / 55) ∧
    -- (4) Z_{(2)} equal-drop 2-circuits (a0=1, a1=2) at d = 1 (odd) and d = 2 = 2^1:
    (∃ r : RatSymTwoCircuit 1 2 1 1, r.x₀ = 29 / 5 ∧ r.x₁ = 23 / 5) ∧
    (∃ r : RatSymTwoCircuit 1 2 2 2, r.x₀ = 49 / 101 ∧ r.x₁ = 31 / 101) := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_⟩
  · let r3 : RatPosCycleW6 3 :=
      { hk := by decide
        x := fun i => match i.1 with | 0 => 23 / 5 | 1 => 37 / 5 | _ => 29 / 5
        v := fun i => match i.1 with | 0 => 1 | _ => 2
        hx_pos := fun i => by fin_cases i <;> norm_num
        hden_odd := fun i => by
          fin_cases i
          · rw [show (23 / 5 : ℚ) = mkRat 23 5 by norm_num]; decide
          · rw [show (37 / 5 : ℚ) = mkRat 37 5 by norm_num]; decide
          · rw [show (29 / 5 : ℚ) = mkRat 29 5 by norm_num]; decide
        hv_pos := fun i => by fin_cases i <;> decide
        hstep := fun i => by fin_cases i <;> norm_num [nextIdx] }
    exact ⟨r3, rfl, rfl, by norm_num [r3]⟩
  · let r5 : RatPosCycleW6 5 :=
      { hk := by decide
        x := fun i => match i.1 with
          | 0 => 319 / 13 | 1 => 485 / 13 | 2 => 367 / 13 | 3 => 557 / 13 | _ => 421 / 13
        v := fun i => match i.1 with | 0 => 1 | 2 => 1 | _ => 2
        hx_pos := fun i => by fin_cases i <;> norm_num
        hden_odd := fun i => by
          fin_cases i
          · rw [show (319 / 13 : ℚ) = mkRat 319 13 by norm_num]; decide
          · rw [show (485 / 13 : ℚ) = mkRat 485 13 by norm_num]; decide
          · rw [show (367 / 13 : ℚ) = mkRat 367 13 by norm_num]; decide
          · rw [show (557 / 13 : ℚ) = mkRat 557 13 by norm_num]; decide
          · rw [show (421 / 13 : ℚ) = mkRat 421 13 by norm_num]; decide
        hv_pos := fun i => by fin_cases i <;> decide
        hstep := fun i => by fin_cases i <;> norm_num [nextIdx] }
    exact ⟨r5, rfl, rfl, by norm_num [r5]⟩
  · refine ⟨⟨37 / 55, 31 / 55, 19 / 55, 7 / 55,
      by norm_num, by norm_num,
      by rw [show (19 / 55 : ℚ) = mkRat 19 55 by norm_num]; decide,
      by rw [show (7 / 55 : ℚ) = mkRat 7 55 by norm_num]; decide,
      by norm_num, by norm_num, by norm_num, by norm_num⟩, rfl, rfl⟩
  · refine ⟨⟨17 / 5, 7 / 5, 29 / 5, 23 / 5,
      by norm_num, by norm_num,
      by rw [show (29 / 5 : ℚ) = mkRat 29 5 by norm_num]; decide,
      by rw [show (23 / 5 : ℚ) = mkRat 23 5 by norm_num]; decide,
      by norm_num, by norm_num, by norm_num, by norm_num⟩, rfl, rfl⟩
  · refine ⟨⟨75 / 101, 33 / 101, 49 / 101, 31 / 101,
      by norm_num, by norm_num,
      by rw [show (49 / 101 : ℚ) = mkRat 49 101 by norm_num]; decide,
      by rw [show (31 / 101 : ℚ) = mkRat 31 101 by norm_num]; decide,
      by norm_num, by norm_num, by norm_num, by norm_num⟩, rfl, rfl⟩

/-- **PHASE 25 PILLAR 2 WAVE 6 MASTER CAPSTONE**:
Unifies ALL pure-theory ALL-`K` results of Wave 6 (ZERO Baker, ZERO sieves, ZERO `K_max`):
1. Universal `3 * x_min < 2 * x_max` & sharp `16 * x_min ≤ 9 * x_max + 7` amplitude floor + tight-oscillation lock;
2. Zero-Baker Diophantine floor `221 ≤ 2^X - 3^Y` (`∀ X ≥ 10, Y ≥ 2`);
3. Equal-ascent `2`-circuit exact factored difference law & zero-Baker `|d₀ - d₁| ∈ {2, 4, 6, 8}` exclusion;
4. Equal-drop `2`-circuit universal divisibility `D ∣ (2^d - 1)(3^{a₁-a₀} - 2^{a₁-a₀})` & QR/Fermat odd-`d` and `d = 2^t` exclusions at `|a₁ - a₀| = 1`;
5. Complete double brutal falsification contrast (`3x - 1` & positive `ℤ_{(2)}` rational cycles). -/
theorem phase25_pillar2_wave6_amplitude_equal_ascent_and_equal_drop_master :
    (∀ {K : ℕ}, 2 ≤ K → ∀ (c : SyrOddCycleAny 3 1 K) (iMin iMax : Fin K),
      (∀ i, c.x iMin ≤ c.x i) → (∀ i, c.x i ≤ c.x iMax) →
      3 * c.x iMin < 2 * c.x iMax ∧ 16 * c.x iMin ≤ 9 * c.x iMax + 7) ∧
    (∀ {X Y : ℕ}, 10 ≤ X → 2 ≤ Y → 3 ^ Y < 2 ^ X → 221 ≤ 2 ^ X - 3 ^ Y) ∧
    (∀ (c : SymTwoCircuitPos), c.a₀ = c.a₁ → c.d₁ < c.d₀ →
      (c.d₀ + c.d₁) % 2 = 0 → c.d₀ - c.d₁ ≤ 8 → False) ∧
    (∀ (c : SymTwoCircuitPos), c.d₀ = c.d₁ → c.a₀ < c.a₁ →
      (2 ^ (c.a₀ + c.a₁ + 2 * c.d₀) - 3 ^ (c.a₀ + c.a₁)) ∣
        (2 ^ c.d₀ - 1) * (3 ^ (c.a₁ - c.a₀) - 2 ^ (c.a₁ - c.a₀))) ∧
    (∀ (c : SymTwoCircuitPos), c.d₀ = c.d₁ → c.a₁ = c.a₀ + 1 →
      (c.d₀ % 2 = 1 → False) ∧ (∀ t : ℕ, 1 ≤ t → c.d₀ = 2 ^ t → False)) ∧
    ((3 * 5 - 1 = 2 * 7 ∧ 3 * 7 - 1 = 4 * 5 ∧ 2 * 7 < 3 * 5 ∧ 9 * 7 + 7 < 16 * 5) ∧
     (∃ r : RatPosCycleW6 3,
        r.x ⟨0, by decide⟩ = 23 / 5 ∧ r.x ⟨1, by decide⟩ = 37 / 5 ∧
        16 * r.x ⟨0, by decide⟩ = 9 * r.x ⟨1, by decide⟩ + 7) ∧
     (∃ r : RatPosCycleW6 5,
        r.x ⟨0, by decide⟩ = 319 / 13 ∧ r.x ⟨3, by decide⟩ = 557 / 13 ∧
        16 * r.x ⟨0, by decide⟩ = 9 * r.x ⟨3, by decide⟩ + 7) ∧
     (∃ r : RatSymTwoCircuit 1 1 3 1, r.x₀ = 19 / 55 ∧ r.x₁ = 7 / 55) ∧
     (∃ r : RatSymTwoCircuit 1 2 1 1, r.x₀ = 29 / 5 ∧ r.x₁ = 23 / 5) ∧
     (∃ r : RatSymTwoCircuit 1 2 2 2, r.x₀ = 49 / 101 ∧ r.x₁ = 31 / 101)) :=
  ⟨fun hK c iMin iMax hmin hmax =>
    ⟨three_x_plus_one_cycle_amplitude_gt_three_halves hK c iMin iMax hmin hmax,
     (three_x_plus_one_cycle_small_amplitude_dichotomy_and_sixteen_ninths hK c iMin iMax hmin hmax).2⟩,
   fun hX hY hlt => two_pow_sub_three_pow_ge_221_of_S_ge_10 hX hY hlt,
   fun c ha hdlt hev hgap => no_equal_ascent_two_circuit_even_drop_gap_le_eight_zero_baker c ha hdlt hev hgap,
   fun c hd halt => (equal_drop_two_circuit_universal_divisibility_law c hd halt).2.2.2,
   fun c hd ha1 =>
    ⟨(no_equal_drop_unit_ascent_gap_odd_or_pow_two_d c hd ha1).2.1,
     (no_equal_drop_unit_ascent_gap_odd_or_pow_two_d c hd ha1).2.2⟩,
   wave6_double_falsification_witnesses⟩

end Wave6DoubleFalsificationAndMaster

end SmallAmplitudeRigidityEqualAscentAndEqualDropTwoCircuitsAllKZeroPNT

end
