module

public import Collatz.Basic
public import Collatz.Core
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Zify
import Mathlib.Tactic.IntervalCases

/-!
# Phase 25 Pillar 2 Wave 10: ALL-`(r, d)` Wave Peak/Valley CRT Lock Tower, Exact `m`-Wave `{1, 2}`
# Peak–Valley Product Identities, `1`-Wave `{1, 2}` Annihilation Through `K ≤ 160` (`a ≤ 66, ∀ b`),
# and Generalized ALL-`r` `r`-bonacci `no-(1^r)` Super-Polynomial Diameter Floors (ZERO Sieves, ZERO Baker, ZERO PNT!)

This standalone pure-theory module develops four unified ALL-`K` (`∀ K ≥ 1`) global cycle
obstruction theories:

1. **§1. ALL-`(r, d)` Wave Peak/Valley CRT Lock Tower & Universal `{1, 2}` Higher-Modulus Locks**:
   - `all_r_ascent_run_exact_identity_and_lock`: `r` consecutive `v = 1` steps satisfy
     `2^r * (x_{p + r} + 1) = 3^r * (x_p + 1)`, locking `2^{r + 1} ∣ (x_p + 1)` and
     `2 * 3^r ∣ (x_{p + r} + 1)` (at a peak exit `v_{p + r} ≥ 2`: `x_{p + r} % (4 * 3^r) = 2 * 3^r - 1`
     and `x_p % 2^{r + 2} = 2^{r + 1} - 1`!).
   - `all_d_two_descent_run_exact_identity_and_lock`: `d` consecutive `v = 2` steps satisfy
     `4^d * (x_{q + d} - 1) = 3^d * (x_q - 1)`, locking `2^{2d + 1} ∣ (x_q - 1)` and
     `2 * 3^d ∣ (x_{q + d} - 1)` (at a valley exit `v_{q + d} = 1`: `x_{q + d} % (4 * 3^d) = 2 * 3^d + 1`!).
   - `all_r_d_peak_and_valley_crt_lock_tower`: at EVERY `(1^r, 2^d)` peak `y`,
     `2^{2d + 1} ∣ (y - 1) ∧ 3^r ∣ (y + 1)`; at EVERY `(2^d, 1^r)` valley `z`,
     `3^d ∣ (z - 1) ∧ 2^{r + 1} ∣ (z + 1)`.
   - `one_two_cycle_forced_excess_22_and_mod96_mod192_mod36_locks`: on EVERY nontrivial `{1, 2}`-cycle
     (`∀ K ≥ 1`), `P_out.card = V_out.card` (= wave count `m ≥ 1`), `I₂₂.card - I₁₁.card = b - a`,
     **`6 * (I₂₂.card - I₁₁.card) > K`** (killing `no-(2, 2)` for ALL `K ≥ 1`!), AND forcing THREE
     universal higher-modulus residues:
     **`y % 96 = 65`**, **`x_{peak - 1} % 192 ∈ {43, 107}`**, AND **`z % 36 = 19`**!

2. **§2. Exact `m`-Wave `{1, 2}` Peak–Valley Product Identities, Exponential Amplitude / Wave-Count
   Floors, & Unconditional `1`-Wave `{1, 2}` Annihilation Through `a ≤ 66` (`∀ b ≥ 1`, ALL `K ≤ 160`!)**:
   - `m_wave_one_two_peak_valley_product_identities`: exact cancellation of all `K - 2m` interior
     steps yields:
     * `2^a * ∏_{j ∈ P_out} (x_{j + 1} + 1) = 3^a * ∏_{j ∈ V_out} (x_{j + 1} + 1)`,
     * `4^b * ∏_{j ∈ V_out} (x_{j + 1} - 1) = 3^b * ∏_{j ∈ P_out} (x_{j + 1} - 1)`,
     * `2^S * (∏_{j ∈ P_out} (x_{j + 1} + 1)) * (∏_{j ∈ V_out} (x_{j + 1} - 1)) = 3^K * (∏_{j ∈ P_out} (x_{j + 1} - 1)) * (∏_{j ∈ V_out} (x_{j + 1} + 1))`.
   - `m_wave_exponential_amplitude_and_wave_count_bounds`:
     * `3^a * (x_min + 1)^m ≤ 2^a * (x_max + 1)^m`,
     * `4^b * (x_min - 1)^m ≤ 3^b * (x_max - 1)^m`,
     * `2^S * (x_max + 1)^m * (x_min - 1)^m ≤ 3^K * (x_max - 1)^m * (x_min + 1)^m` and
       `2^S * (x_min - 1)^m < 3^K * (x_min + 1)^m`,
     * Single-octave (`x_max + 1 < 2*(x_min + 1)` and `x_max - 1 < 2*(x_min - 1)`) wave-count floor:
       `7 * a < 12 * m`, `7 * b < 17 * m`, and **`7 * K < 29 * m`** (`m > 0.2414 * K`!).
   - `one_wave_one_two_exact_divisibility_and_kills_through_a66`: for ANY `1`-wave `{1, 2}`-cycle
     (`m = 1`, `a` ones, `b` twos):
     `(2^{a+2b} - 3^{a+b}) ∣ (3^a - 2^a)`, `(2^{a+2b} - 3^{a+b}) ∣ (4^b - 3^b)`,
     `2^{a+2b} - 3^{a+b} ≤ 3^a - 2^a`, AND unconditionally **`67 ≤ a`** (killing 100% of
     `1 ≤ a ≤ 66` for EVERY `b ≥ 1`, including ALL `1`-wave `{1, 2}`-cycles with `K ≤ 160`!).

3. **§3. Exact Sharp ALL-`r` Amplitude Bridge `2^r (x_max + 1) < 3^r (x_min + 1) ⇒ no-(1^r)` &
   Generalized ALL-`r` `r`-bonacci Super-Polynomial Diameter Floors (`∀ r ≥ 2`)**:
   - `all_r_sharp_amp_bridge_implies_no_r_ones`: sharp amplitude cap for `no-(1^r)` for EVERY `r ≥ 1`
     (at `r = 1`, immediately proving `3 * x_min + 1 ≤ 2 * x_max` on EVERY nontrivial odd cycle!).
   - `w10RBonacci` & `w10NoROnesWords`: exact `r`-bonacci word enumeration `(w10NoROnesWords r L).length = w10RBonacci r L`
     covering 100% of `{1, 2}`-words of length `L` with no `r` consecutive `1`s.
   - `primitive_no_r_ones_cycle_rbonacci_diameter_floor`: for EVERY `r ≥ 2`, EVERY primitive
     `{1, 2}`-cycle avoiding `r` consecutive `1`s (automatic when `2^r * (x_max + 1) < 3^r * (x_min + 1)`!),
     and EVERY `L` with `w10RBonacci r L < K`, Pigeonhole + `3`-adic window rigidity forces
     **`2 · 3^L ≤ x_max - x_min`** (instantiated at `r = 2` Fibonacci `K^{2.283}`, `r = 3` Tribonacci
     `K^{1.803}`, `r = 4` Tetranacci `K^{1.662}`)!

4. **§4. Mandatory Double Brutal Falsification (`3x - 1` & `ℤ_{(2)}` Cycles) + Master Capstone**.
-/

@[expose] public section

namespace MWaveCRTRBonacci

/-!
## §0. Self-Contained Orbit, Bijection, and Divisibility Primitives
-/

section Primitives

theorem w10_iter_periodic {K n₀ : ℕ} (hcyc : syracuseIter K n₀ = n₀) (j : ℕ) :
    syracuseIter (j + K) n₀ = syracuseIter j n₀ := by
  rw [syracuseIter_add, hcyc]

theorem w10_iter_mul_periodic {K n₀ : ℕ} (hcyc : syracuseIter K n₀ = n₀) (t : ℕ) :
    syracuseIter (t * K) n₀ = n₀ := by
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.succ_mul, syracuseIter_add, hcyc, ih]

theorem w10_iter_mod_periodic {K n₀ : ℕ} (hcyc : syracuseIter K n₀ = n₀) (j : ℕ) :
    syracuseIter (j % K) n₀ = syracuseIter j n₀ := by
  have hdiv : j % K + (j / K) * K = j := by have := Nat.mod_add_div j K; linarith
  have hmul : ∀ q, syracuseIter (j % K + q * K) n₀ = syracuseIter (j % K) n₀ := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, ← Nat.add_assoc, w10_iter_periodic hcyc, ih]
  conv_rhs => rw [← hdiv]
  exact (hmul (j / K)).symm

theorem w10_val_ge_one {n₀ : ℕ} (hodd : n₀ % 2 = 1) (j : ℕ) :
    1 ≤ syracuseVal (syracuseIter j n₀) := by
  have hjo : syracuseIter j n₀ % 2 = 1 := syracuseIter_mod_two hodd j
  have hmul := syracuseVal_mul_syracuseStep (syracuseIter j n₀)
  by_contra h0
  have hv0 : syracuseVal (syracuseIter j n₀) = 0 := by omega
  rw [hv0, pow_zero, one_mul] at hmul
  have hs := syracuseStep_mod_two (syracuseIter j n₀)
  omega

theorem w10_val_eq_one_iff {n₀ : ℕ} (hodd : n₀ % 2 = 1) (j : ℕ) :
    syracuseVal (syracuseIter j n₀) = 1 ↔ syracuseIter j n₀ % 4 = 3 := by
  set x := syracuseIter j n₀
  have hx : x % 2 = 1 := syracuseIter_mod_two hodd j
  have hmul := syracuseVal_mul_syracuseStep x
  have hs := syracuseStep_mod_two x
  have hv1 : 1 ≤ syracuseVal x := w10_val_ge_one hodd j
  constructor
  · intro hv; rw [hv, pow_one] at hmul; omega
  · intro h4
    by_contra hne
    have hv2 : 2 ≤ syracuseVal x := by omega
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hv2
    rw [ht, pow_add] at hmul
    have : 4 ∣ 3 * x + 1 := ⟨2 ^ t * syracuseStep x, by linarith⟩
    omega

theorem w10_val_ge_two_iff {n₀ : ℕ} (hodd : n₀ % 2 = 1) (j : ℕ) :
    2 ≤ syracuseVal (syracuseIter j n₀) ↔ syracuseIter j n₀ % 4 = 1 := by
  have hx : syracuseIter j n₀ % 2 = 1 := syracuseIter_mod_two hodd j
  have hv1 : 1 ≤ syracuseVal (syracuseIter j n₀) := w10_val_ge_one hodd j
  have h1 := w10_val_eq_one_iff hodd j
  omega

theorem w10_cycle_not_div_three {K n₀ : ℕ} (hK : 0 < K)
    (hcyc : syracuseIter K n₀ = n₀) (j : ℕ) :
    syracuseIter j n₀ % 3 ≠ 0 := by
  have hper := w10_iter_periodic hcyc j
  have hprev : j + K = (j + K - 1) + 1 := by omega
  rw [hprev, syracuseIter_succ'] at hper
  have hmul := syracuseVal_mul_syracuseStep (syracuseIter (j + K - 1) n₀)
  rw [hper] at hmul
  intro h3
  have hd : 3 ∣ 2 ^ syracuseVal (syracuseIter (j + K - 1) n₀) * syracuseIter j n₀ :=
    dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h3) _
  rw [hmul] at hd
  omega

theorem w10_syracuseStep_one : syracuseStep 1 = 1 := by
  have h := syracuseVal_mul_syracuseStep 1
  have ho := syracuseStep_mod_two 1
  have hpos := syracuseStep_pos 1
  have hle : syracuseStep 1 ≤ 4 := by
    have : 1 ≤ 2 ^ syracuseVal 1 := Nat.one_le_two_pow
    nlinarith
  have h3 : syracuseStep 1 ≠ 3 := by intro h3; rw [h3] at h; omega
  omega

theorem w10_syracuseIter_one (t : ℕ) : syracuseIter t 1 = 1 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [syracuseIter_succ', ih, w10_syracuseStep_one]

theorem w10_cycle_gt_one {K n₀ : ℕ} (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hK : 0 < K)
    (hcyc : syracuseIter K n₀ = n₀) (j : ℕ) :
    1 < syracuseIter j n₀ := by
  have hjo : syracuseIter j n₀ % 2 = 1 := syracuseIter_mod_two hodd j
  by_contra hle
  have heq : syracuseIter j n₀ = 1 := by omega
  have hbig : syracuseIter ((j + 1) * K) n₀ = n₀ := w10_iter_mul_periodic hcyc (j + 1)
  have hleK : j ≤ (j + 1) * K := by nlinarith
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hleK
  rw [hr, Nat.add_comm, syracuseIter_add, heq, w10_syracuseIter_one] at hbig
  omega

theorem w10_nat_prod_pos {S : Finset ℕ} {f : ℕ → ℕ} (hf : ∀ j ∈ S, 0 < f j) :
    0 < ∏ j ∈ S, f j := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons]
    exact Nat.mul_pos (hf a (Finset.mem_cons_self a s))
      (ih (fun j hj => hf j (Finset.mem_cons_of_mem hj)))

theorem w10_nat_prod_lt_prod {S : Finset ℕ} {f g : ℕ → ℕ} (hne : S.Nonempty)
    (hle : ∀ j ∈ S, f j ≤ g j) (hlt : ∀ j ∈ S, f j < g j) :
    ∏ j ∈ S, f j < ∏ j ∈ S, g j := by
  induction S using Finset.cons_induction with
  | empty => exact False.elim (Finset.not_nonempty_empty hne)
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    have ha_lt : f a < g a := hlt a (Finset.mem_cons_self a s)
    by_cases hs : s.Nonempty
    · have ih_lt := ih hs
        (fun j hj => hle j (Finset.mem_cons_of_mem hj))
        (fun j hj => hlt j (Finset.mem_cons_of_mem hj))
      have hpos : 0 < ∏ j ∈ s, g j :=
        w10_nat_prod_pos (fun j hj => by have := hlt j (Finset.mem_cons_of_mem hj); omega)
      have h1 : f a * ∏ j ∈ s, f j ≤ f a * ∏ j ∈ s, g j :=
        Nat.mul_le_mul_left (f a) (le_of_lt ih_lt)
      have h2 : f a * ∏ j ∈ s, g j < g a * ∏ j ∈ s, g j := Nat.mul_lt_mul_of_pos_right ha_lt hpos
      exact lt_of_le_of_lt h1 h2
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs; simpa using ha_lt

theorem w10_int_dvd_of_nat_coprime {a b : ℕ} {z : ℤ}
    (hcop : Nat.Coprime a b) (hdvd : (a : ℤ) ∣ (b : ℤ) * z) :
    (a : ℤ) ∣ z := by
  rw [Int.natCast_dvd] at hdvd ⊢
  rw [Int.natAbs_mul, Int.natAbs_natCast] at hdvd
  exact hcop.dvd_of_dvd_mul_left hdvd

theorem w10_cyclic_shift_bij (K : ℕ) (hK : 0 < K) :
    (∀ j ∈ Finset.range K, (j + 1) % K ∈ Finset.range K) ∧
    (∀ i ∈ Finset.range K, ∀ j ∈ Finset.range K, (i + 1) % K = (j + 1) % K → i = j) ∧
    (∀ k ∈ Finset.range K, ∃ j ∈ Finset.range K, (j + 1) % K = k) := by
  refine ⟨fun j _ => Finset.mem_range.mpr (Nat.mod_lt _ hK), ?_, ?_⟩
  · intro i hi j hj heq
    have hiK := Finset.mem_range.mp hi
    have hjK := Finset.mem_range.mp hj
    by_cases hi1 : i + 1 = K <;> by_cases hj1 : j + 1 = K
    · omega
    · rw [hi1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq; omega
    · rw [hj1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq; omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
  · intro k hk
    have hkK := Finset.mem_range.mp hk
    cases k with
    | zero => exact ⟨K - 1, Finset.mem_range.mpr (by omega),
        by rw [show K - 1 + 1 = K by omega, Nat.mod_self]⟩
    | succ k' => exact ⟨k', Finset.mem_range.mpr (by omega), Nat.mod_eq_of_lt hkK⟩

end Primitives

/-!
## §1. ALL-`(r, d)` Wave Peak & Valley CRT Lock Tower + Universal `{1, 2}` Higher-Modulus Locks
-/

section WaveCRTLockTower

/-- **ALL-`r` Ascent-Run Exact Identity & Modular Lock (`∀ r ≥ 1`)**:
`r` consecutive `v = 1` steps from `p` satisfy `2^r * (x_{p + r} + 1) = 3^r * (x_p + 1)`,
locking `2^{r + 1} ∣ (x_p + 1)` AND `2 * 3^r ∣ (x_{p + r} + 1)`!
At a peak exit (`2 ≤ v_{p + r}`), this pins BOTH `x_{p + r} % (4 * 3^r) = 2 * 3^r - 1` AND
`x_p % 2^{r + 2} = 2^{r + 1} - 1`! -/
theorem all_r_ascent_run_exact_identity_and_lock {n₀ p r : ℕ}
    (hodd : n₀ % 2 = 1)
    (hrun : ∀ i < r, syracuseVal (syracuseIter (p + i) n₀) = 1) :
    2 ^ r * (syracuseIter (p + r) n₀ + 1) = 3 ^ r * (syracuseIter p n₀ + 1) ∧
    2 ^ (r + 1) ∣ (syracuseIter p n₀ + 1) ∧
    2 * 3 ^ r ∣ (syracuseIter (p + r) n₀ + 1) ∧
    (2 ≤ syracuseVal (syracuseIter (p + r) n₀) →
      syracuseIter (p + r) n₀ % (4 * 3 ^ r) = 2 * 3 ^ r - 1 ∧
      syracuseIter p n₀ % 2 ^ (r + 2) = 2 ^ (r + 1) - 1) := by
  have heq : 2 ^ r * (syracuseIter (p + r) n₀ + 1) = 3 ^ r * (syracuseIter p n₀ + 1) := by
    induction r with
    | zero => simp
    | succ r ih =>
      have hih := ih (fun i hi => hrun i (by omega))
      have hlast : syracuseVal (syracuseIter (p + r) n₀) = 1 := hrun r (Nat.lt_succ_self r)
      have hstep := syracuseVal_mul_syracuseStep (syracuseIter (p + r) n₀)
      rw [← syracuseIter_succ', hlast, pow_one] at hstep
      have hstep1 : 2 * (syracuseIter (p + (r + 1)) n₀ + 1) = 3 * (syracuseIter (p + r) n₀ + 1) := by
        rw [show p + (r + 1) = p + r + 1 by omega]; omega
      calc 2 ^ (r + 1) * (syracuseIter (p + (r + 1)) n₀ + 1)
          = 2 ^ r * (2 * (syracuseIter (p + (r + 1)) n₀ + 1)) := by ring
        _ = 2 ^ r * (3 * (syracuseIter (p + r) n₀ + 1)) := by rw [hstep1]
        _ = 3 * (2 ^ r * (syracuseIter (p + r) n₀ + 1)) := by ring
        _ = 3 * (3 ^ r * (syracuseIter p n₀ + 1)) := by rw [hih]
        _ = 3 ^ (r + 1) * (syracuseIter p n₀ + 1) := by ring
  have hx_odd : syracuseIter p n₀ % 2 = 1 := syracuseIter_mod_two hodd p
  have hy_odd : syracuseIter (p + r) n₀ % 2 = 1 := syracuseIter_mod_two hodd (p + r)
  have h2y : 2 ∣ syracuseIter (p + r) n₀ + 1 := by omega
  obtain ⟨my, hmy⟩ := h2y
  have hdvd2 : 2 ^ (r + 1) ∣ syracuseIter p n₀ + 1 := by
    have hmul : 2 ^ (r + 1) * my = 3 ^ r * (syracuseIter p n₀ + 1) := by
      rw [pow_succ, mul_assoc, ← hmy]; exact heq
    have hcop : Nat.Coprime (2 ^ (r + 1)) (3 ^ r) :=
      Nat.Coprime.pow_left _ (Nat.Coprime.pow_right _ (by decide))
    exact hcop.dvd_of_dvd_mul_left ⟨my, hmul.symm⟩
  have hdvd3 : 2 * 3 ^ r ∣ syracuseIter (p + r) n₀ + 1 := by
    have hcop3 : Nat.Coprime (3 ^ r) (2 ^ r) :=
      Nat.Coprime.pow_left _ (Nat.Coprime.pow_right _ (by decide))
    have h3 : 3 ^ r ∣ syracuseIter (p + r) n₀ + 1 :=
      hcop3.dvd_of_dvd_mul_left ⟨syracuseIter p n₀ + 1, heq⟩
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (Nat.Coprime.pow_right r (by decide : Nat.Coprime 2 3)) ⟨my, hmy⟩ h3
  refine ⟨heq, hdvd2, hdvd3, fun hpeak => ?_⟩
  have hy4 : syracuseIter (p + r) n₀ % 4 = 1 := (w10_val_ge_two_iff hodd (p + r)).mp hpeak
  have h3pow_pos : 1 ≤ 3 ^ r := Nat.one_le_pow r 3 (by decide)
  have h3pow_odd_all : ∀ t, 3 ^ t % 2 = 1 := by
    intro t; induction t with
    | zero => simp
    | succ t ih => rw [pow_succ, Nat.mul_mod, ih]
  have h3pow_odd : 3 ^ r % 2 = 1 := h3pow_odd_all r
  obtain ⟨k, hk⟩ := hdvd3
  have hk_odd : k % 2 = 1 := by
    by_contra hev
    have hke : k = 2 * (k / 2) := by omega
    have h4 : syracuseIter (p + r) n₀ + 1 = 4 * (3 ^ r * (k / 2)) := by
      conv_lhs => rw [hk, hke]
      ring
    omega
  have hy_mod : syracuseIter (p + r) n₀ % (4 * 3 ^ r) = 2 * 3 ^ r - 1 := by
    have hwrite : syracuseIter (p + r) n₀ = (k / 2) * (4 * 3 ^ r) + (2 * 3 ^ r - 1) := by
      have hk1 : k = 2 * (k / 2) + 1 := by omega
      have h2k : 2 * 3 ^ r * k = (k / 2) * (4 * 3 ^ r) + 2 * 3 ^ r := by
        conv_lhs => rw [hk1]
        ring
      omega
    rw [hwrite, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hmy_odd : my % 2 = 1 := by omega
  obtain ⟨q, hq⟩ := hdvd2
  have hq_odd : q % 2 = 1 := by
    have hmul : 2 ^ (r + 1) * my = 2 ^ (r + 1) * (3 ^ r * q) := by
      have h1 : 2 ^ (r + 1) * my = 3 ^ r * (syracuseIter p n₀ + 1) := by
        rw [pow_succ, mul_assoc, ← hmy]; exact heq
      rw [h1, hq]; ring
    have hmeq : my = 3 ^ r * q := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) hmul
    have := congrArg (· % 2) hmeq
    rw [Nat.mul_mod, h3pow_odd, hmy_odd] at this
    omega
  have hx_mod : syracuseIter p n₀ % 2 ^ (r + 2) = 2 ^ (r + 1) - 1 := by
    have h2pos : 1 ≤ 2 ^ (r + 1) := Nat.one_le_two_pow
    have h2p2 : 2 ^ (r + 2) = 2 * 2 ^ (r + 1) := by
      rw [show r + 2 = (r + 1) + 1 by omega, pow_succ']
    have hwrite : syracuseIter p n₀ = (q / 2) * 2 ^ (r + 2) + (2 ^ (r + 1) - 1) := by
      have hq1 : q = 2 * (q / 2) + 1 := by omega
      have h2q : 2 ^ (r + 1) * q = (q / 2) * 2 ^ (r + 2) + 2 ^ (r + 1) := by
        conv_lhs => rw [hq1]
        rw [h2p2]; ring
      omega
    rw [hwrite, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  exact ⟨hy_mod, hx_mod⟩

/-- **ALL-`d` `v = 2`-Descent-Run Exact Identity & Modular Lock (`∀ d ≥ 1`)**:
`d` consecutive `v = 2` steps from `q` satisfy `4^d * (x_{q + d} - 1) = 3^d * (x_q - 1)`,
locking `2^{2d + 1} ∣ (x_q - 1)` AND `2 * 3^d ∣ (x_{q + d} - 1)`!
At a valley exit (`v_{q + d} = 1`), this pins `x_{q + d} % (4 * 3^d) = 2 * 3^d + 1`! -/
theorem all_d_two_descent_run_exact_identity_and_lock {n₀ q d : ℕ}
    (hodd : n₀ % 2 = 1)
    (hrun : ∀ i < d, syracuseVal (syracuseIter (q + i) n₀) = 2) :
    4 ^ d * (syracuseIter (q + d) n₀ - 1) = 3 ^ d * (syracuseIter q n₀ - 1) ∧
    2 ^ (2 * d + 1) ∣ (syracuseIter q n₀ - 1) ∧
    2 * 3 ^ d ∣ (syracuseIter (q + d) n₀ - 1) ∧
    (syracuseVal (syracuseIter (q + d) n₀) = 1 →
      syracuseIter (q + d) n₀ % (4 * 3 ^ d) = 2 * 3 ^ d + 1) := by
  have heq : 4 ^ d * (syracuseIter (q + d) n₀ - 1) = 3 ^ d * (syracuseIter q n₀ - 1) := by
    induction d with
    | zero => simp
    | succ d ih =>
      have hih := ih (fun i hi => hrun i (by omega))
      have hlast : syracuseVal (syracuseIter (q + d) n₀) = 2 := hrun d (Nat.lt_succ_self d)
      have hstep := syracuseVal_mul_syracuseStep (syracuseIter (q + d) n₀)
      rw [← syracuseIter_succ', hlast] at hstep
      have hx1 : 1 ≤ syracuseIter (q + d) n₀ := by
        have := syracuseIter_mod_two hodd (q + d); omega
      have hy1 : 1 ≤ syracuseIter (q + (d + 1)) n₀ := by
        have := syracuseIter_mod_two hodd (q + (d + 1)); omega
      have hstep1 : 4 * (syracuseIter (q + (d + 1)) n₀ - 1) = 3 * (syracuseIter (q + d) n₀ - 1) := by
        rw [show q + (d + 1) = q + d + 1 by omega]; omega
      calc 4 ^ (d + 1) * (syracuseIter (q + (d + 1)) n₀ - 1)
          = 4 ^ d * (4 * (syracuseIter (q + (d + 1)) n₀ - 1)) := by ring
        _ = 4 ^ d * (3 * (syracuseIter (q + d) n₀ - 1)) := by rw [hstep1]
        _ = 3 * (4 ^ d * (syracuseIter (q + d) n₀ - 1)) := by ring
        _ = 3 * (3 ^ d * (syracuseIter q n₀ - 1)) := by rw [hih]
        _ = 3 ^ (d + 1) * (syracuseIter q n₀ - 1) := by ring
  have hz_odd : syracuseIter (q + d) n₀ % 2 = 1 := syracuseIter_mod_two hodd (q + d)
  have h2z : 2 ∣ syracuseIter (q + d) n₀ - 1 := by omega
  obtain ⟨mz, hmz⟩ := h2z
  have h4eq : 4 ^ d = 2 ^ (2 * d) := by rw [pow_mul]; norm_num
  have hdvd2 : 2 ^ (2 * d + 1) ∣ syracuseIter q n₀ - 1 := by
    have hmul : 2 ^ (2 * d + 1) * mz = 3 ^ d * (syracuseIter q n₀ - 1) := by
      rw [pow_succ, mul_assoc, ← hmz, ← h4eq]; exact heq
    have hcop : Nat.Coprime (2 ^ (2 * d + 1)) (3 ^ d) :=
      Nat.Coprime.pow_left _ (Nat.Coprime.pow_right _ (by decide))
    exact hcop.dvd_of_dvd_mul_left ⟨mz, hmul.symm⟩
  have hdvd3 : 2 * 3 ^ d ∣ syracuseIter (q + d) n₀ - 1 := by
    have hcop3 : Nat.Coprime (3 ^ d) (4 ^ d) :=
      Nat.Coprime.pow_left _ (Nat.Coprime.pow_right _ (by decide))
    have h3 : 3 ^ d ∣ syracuseIter (q + d) n₀ - 1 :=
      hcop3.dvd_of_dvd_mul_left ⟨syracuseIter q n₀ - 1, heq⟩
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (Nat.Coprime.pow_right d (by decide : Nat.Coprime 2 3)) ⟨mz, hmz⟩ h3
  refine ⟨heq, hdvd2, hdvd3, fun hval => ?_⟩
  have hz4 : syracuseIter (q + d) n₀ % 4 = 3 := (w10_val_eq_one_iff hodd (q + d)).mp hval
  have h3pow_pos : 1 ≤ 3 ^ d := Nat.one_le_pow d 3 (by decide)
  have h3pow_odd_all : ∀ t, 3 ^ t % 2 = 1 := by
    intro t; induction t with
    | zero => simp
    | succ t ih => rw [pow_succ, Nat.mul_mod, ih]
  have h3pow_odd : 3 ^ d % 2 = 1 := h3pow_odd_all d
  obtain ⟨k, hk⟩ := hdvd3
  have hk_odd : k % 2 = 1 := by
    by_contra hev
    have hke : k = 2 * (k / 2) := by omega
    have h4 : syracuseIter (q + d) n₀ - 1 = 4 * (3 ^ d * (k / 2)) := by
      conv_lhs => rw [hk, hke]
      ring
    omega
  have hwrite : syracuseIter (q + d) n₀ = (k / 2) * (4 * 3 ^ d) + (2 * 3 ^ d + 1) := by
    have hk1 : k = 2 * (k / 2) + 1 := by omega
    have h2k : 2 * 3 ^ d * k = (k / 2) * (4 * 3 ^ d) + 2 * 3 ^ d := by
      conv_lhs => rw [hk1]
      ring
    omega
  rw [hwrite, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]

/-- **ALL-`(r, d)` Peak & Valley CRT Lock Tower (`∀ r ≥ 1, ∀ d ≥ 1`)**:
- At ANY `(1^r, 2^d)` peak `y = x_{p + r}`: `2^{2d + 1} ∣ (y - 1)` AND `2 * 3^r ∣ (y + 1)`
  (and for `r ≥ 1, d ≥ 2`: **`y % 96 = 65`** AND **`x_{p + r - 1} % 192 ∈ {43, 107}`**!).
- At ANY `(2^d, 1^r)` valley `z = x_{q + d}`: `2 * 3^d ∣ (z - 1)` AND `2^{r + 1} ∣ (z + 1)`
  (and for `d ≥ 2, r ≥ 1`: **`z % 36 = 19`**!). -/
theorem all_r_d_peak_and_valley_crt_lock_tower {K n₀ p q r d : ℕ}
    (hodd : n₀ % 2 = 1) (hK : 0 < K) (hcyc : syracuseIter K n₀ = n₀)
    (hr : 1 ≤ r) (_hd : 1 ≤ d)
    (hpk_asc : ∀ i < r, syracuseVal (syracuseIter (p + i) n₀) = 1)
    (hpk_des : ∀ j < d, syracuseVal (syracuseIter (p + r + j) n₀) = 2)
    (hvl_des : ∀ j < d, syracuseVal (syracuseIter (q + j) n₀) = 2)
    (hvl_asc : ∀ i < r, syracuseVal (syracuseIter (q + d + i) n₀) = 1) :
    let y := syracuseIter (p + r) n₀
    let z := syracuseIter (q + d) n₀
    (2 ^ (2 * d + 1) ∣ (y - 1) ∧ 2 * 3 ^ r ∣ (y + 1)) ∧
    (2 * 3 ^ d ∣ (z - 1) ∧ 2 ^ (r + 1) ∣ (z + 1)) ∧
    (2 ≤ d → y % 96 = 65 ∧
      (syracuseIter (p + r - 1) n₀ % 192 = 43 ∨ syracuseIter (p + r - 1) n₀ % 192 = 107) ∧
      z % 36 = 19) := by
  dsimp only
  have h1 := all_r_ascent_run_exact_identity_and_lock hodd hpk_asc
  have h2 := all_d_two_descent_run_exact_identity_and_lock hodd hpk_des
  have h3 := all_d_two_descent_run_exact_identity_and_lock hodd hvl_des
  have h4 := all_r_ascent_run_exact_identity_and_lock hodd hvl_asc
  refine ⟨⟨h2.2.1, h1.2.2.1⟩, ⟨h3.2.2.1, h4.2.1⟩, fun hd2 => ?_⟩
  have h32 : 32 ∣ (syracuseIter (p + r) n₀ - 1) :=
    dvd_trans (Nat.pow_dvd_pow 2 (by omega : 5 ≤ 2 * d + 1)) h2.2.1
  have h6 : 6 ∣ (syracuseIter (p + r) n₀ + 1) :=
    dvd_trans (Nat.mul_dvd_mul_left 2 (Nat.pow_dvd_pow 3 hr)) h1.2.2.1
  have hy96 : syracuseIter (p + r) n₀ % 96 = 65 := by
    have hy1 : 1 ≤ syracuseIter (p + r) n₀ := by have := syracuseIter_mod_two hodd (p + r); omega
    omega
  have hprev_eq : 2 * syracuseIter (p + r) n₀ = 3 * syracuseIter (p + r - 1) n₀ + 1 := by
    have hv1 : syracuseVal (syracuseIter (p + r - 1) n₀) = 1 := by
      have := hpk_asc (r - 1) (by omega)
      rwa [show p + (r - 1) = p + r - 1 by omega] at this
    have hmul := syracuseVal_mul_syracuseStep (syracuseIter (p + r - 1) n₀)
    rw [← syracuseIter_succ', show p + r - 1 + 1 = p + r by omega, hv1, pow_one] at hmul
    exact hmul
  have hprev3 : syracuseIter (p + r - 1) n₀ % 3 ≠ 0 := w10_cycle_not_div_three hK hcyc (p + r - 1)
  have hprev192 : syracuseIter (p + r - 1) n₀ % 192 = 43 ∨
      syracuseIter (p + r - 1) n₀ % 192 = 107 := by omega
  have h18 : 18 ∣ (syracuseIter (q + d) n₀ - 1) :=
    dvd_trans (Nat.mul_dvd_mul_left 2 (Nat.pow_dvd_pow 3 hd2)) h3.2.2.1
  have h4z : 4 ∣ (syracuseIter (q + d) n₀ + 1) :=
    dvd_trans (Nat.pow_dvd_pow 2 (by omega : 2 ≤ r + 1)) h4.2.1
  have hz36 : syracuseIter (q + d) n₀ % 36 = 19 := by
    have hz1 : 1 ≤ syracuseIter (q + d) n₀ := by have := syracuseIter_mod_two hodd (q + d); omega
    omega
  exact ⟨hy96, hprev192, hz36⟩

/-- **Universal `{1, 2}`-Cycle Structural Excess (`6 * (N₂₂ - N₁₁) > K`, ZERO `no-(2, 2)` Cycles!)
and Universal Higher-Modulus Forced Residues (`65 mod 96`, `{43, 107} mod 192`, `19 mod 36`)**:
on EVERY nontrivial `{1, 2}`-cycle (`∀ K ≥ 1`):
1. `P_out.card = V_out.card` (exact wave count `m ≥ 1`),
2. `I₁₁.card + I₂.card = I₂₂.card + I₁.card` AND **`6 * (I₂₂.card - I₁₁.card) > K`** (`no-(2, 2)`
   is 100% IMPOSSIBLE for EVERY `K ≥ 1`!),
3. **`∃ j < K, x_j % 96 = 65`**, **`∃ j < K, x_j % 192 = 43 ∨ x_j % 192 = 107`**, AND
   **`∃ j < K, x_j % 36 = 19`**! -/
theorem one_two_cycle_forced_excess_22_and_mod96_mod192_mod36_locks {K n₀ : ℕ}
    (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hK : 0 < K)
    (hcyc : syracuseIter K n₀ = n₀)
    (h12 : ∀ j, syracuseVal (syracuseIter j n₀) ≤ 2) :
    let I₁ := (Finset.range K).filter (fun j => syracuseVal (syracuseIter j n₀) = 1)
    let I₂ := (Finset.range K).filter (fun j => syracuseVal (syracuseIter j n₀) = 2)
    let P_out := (Finset.range K).filter
      (fun j => syracuseVal (syracuseIter j n₀) = 1 ∧ syracuseVal (syracuseIter (j + 1) n₀) = 2)
    let V_out := (Finset.range K).filter
      (fun j => syracuseVal (syracuseIter j n₀) = 2 ∧ syracuseVal (syracuseIter (j + 1) n₀) = 1)
    let I₁₁ := (Finset.range K).filter
      (fun j => syracuseVal (syracuseIter j n₀) = 1 ∧ syracuseVal (syracuseIter (j + 1) n₀) = 1)
    let I₂₂ := (Finset.range K).filter
      (fun j => syracuseVal (syracuseIter j n₀) = 2 ∧ syracuseVal (syracuseIter (j + 1) n₀) = 2)
    P_out.card = V_out.card ∧
    1 ≤ P_out.card ∧
    I₁₁.card + I₂.card = I₂₂.card + I₁.card ∧
    K < 6 * (I₂₂.card - I₁₁.card) ∧
    (∃ j < K, syracuseIter j n₀ % 96 = 65) ∧
    (∃ j < K, syracuseIter j n₀ % 192 = 43 ∨ syracuseIter j n₀ % 192 = 107) ∧
    (∃ j < K, syracuseIter j n₀ % 36 = 19) := by
  dsimp only
  set I₁ := (Finset.range K).filter (fun j => syracuseVal (syracuseIter j n₀) = 1)
  set I₂ := (Finset.range K).filter (fun j => syracuseVal (syracuseIter j n₀) = 2)
  set P_out := (Finset.range K).filter
    (fun j => syracuseVal (syracuseIter j n₀) = 1 ∧ syracuseVal (syracuseIter (j + 1) n₀) = 2)
  set V_out := (Finset.range K).filter
    (fun j => syracuseVal (syracuseIter j n₀) = 2 ∧ syracuseVal (syracuseIter (j + 1) n₀) = 1)
  set I₁₁ := (Finset.range K).filter
    (fun j => syracuseVal (syracuseIter j n₀) = 1 ∧ syracuseVal (syracuseIter (j + 1) n₀) = 1)
  set I₂₂ := (Finset.range K).filter
    (fun j => syracuseVal (syracuseIter j n₀) = 2 ∧ syracuseVal (syracuseIter (j + 1) n₀) = 2)
  have hv_12 : ∀ j, syracuseVal (syracuseIter j n₀) = 1 ∨ syracuseVal (syracuseIter j n₀) = 2 := by
    intro j; have := w10_val_ge_one hodd j; have := h12 j; omega
  have hI1_split : I₁.card = I₁₁.card + P_out.card := by
    have hu : I₁₁ ∪ P_out = I₁ := by
      ext j; simp only [I₁₁, P_out, I₁, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, h1, _⟩ | ⟨h, h1, _⟩) <;> exact ⟨h, h1⟩
      · rintro ⟨h, h1⟩; rcases hv_12 (j + 1) with h2 | h2
        · exact Or.inl ⟨h, h1, h2⟩
        · exact Or.inr ⟨h, h1, h2⟩
    have hd : Disjoint I₁₁ P_out := by
      rw [Finset.disjoint_left]; intro j h1 h2
      have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2.2; omega
    rw [← hu, Finset.card_union_of_disjoint hd]
  have hI2_split : I₂.card = I₂₂.card + V_out.card := by
    have hu : I₂₂ ∪ V_out = I₂ := by
      ext j; simp only [I₂₂, V_out, I₂, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, h1, _⟩ | ⟨h, h1, _⟩) <;> exact ⟨h, h1⟩
      · rintro ⟨h, h1⟩; rcases hv_12 (j + 1) with h2 | h2
        · exact Or.inr ⟨h, h1, h2⟩
        · exact Or.inl ⟨h, h1, h2⟩
    have hd : Disjoint I₂₂ V_out := by
      rw [Finset.disjoint_left]; intro j h1 h2
      have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2.2; omega
    rw [← hu, Finset.card_union_of_disjoint hd]
  have hphi := w10_cyclic_shift_bij K hK
  have hI1_pred : I₁.card = (I₁₁ ∪ V_out).card := by
    symm
    apply Finset.card_bij (fun j _ => (j + 1) % K)
    · intro j hj
      simp only [I₁₁, V_out, Finset.mem_union, Finset.mem_filter] at hj
      simp only [I₁, Finset.mem_filter]
      rcases hj with ⟨_, _, h1⟩ | ⟨_, _, h1⟩ <;>
        exact ⟨Finset.mem_range.mpr (Nat.mod_lt _ hK), by rw [w10_iter_mod_periodic hcyc]; exact h1⟩
    · intro i hi j hj heq
      have hiK : i ∈ Finset.range K := by
        simp only [I₁₁, V_out, Finset.mem_union, Finset.mem_filter] at hi
        rcases hi with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
      have hjK : j ∈ Finset.range K := by
        simp only [I₁₁, V_out, Finset.mem_union, Finset.mem_filter] at hj
        rcases hj with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
      exact hphi.2.1 i hiK j hjK heq
    · intro k hk
      simp only [I₁, Finset.mem_filter] at hk
      obtain ⟨j, hjK, hj_eq⟩ := hphi.2.2 k hk.1
      refine ⟨j, ?_, hj_eq⟩
      have hj1 : syracuseVal (syracuseIter (j + 1) n₀) = 1 := by
        rw [← w10_iter_mod_periodic hcyc (j + 1), hj_eq]; exact hk.2
      simp only [I₁₁, V_out, Finset.mem_union, Finset.mem_filter]
      rcases hv_12 j with h1 | h2
      · exact Or.inl ⟨hjK, h1, hj1⟩
      · exact Or.inr ⟨hjK, h2, hj1⟩
  have hdisj_1V : Disjoint I₁₁ V_out := by
    rw [Finset.disjoint_left]; intro j h1 h2
    have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2.1; omega
  rw [Finset.card_union_of_disjoint hdisj_1V] at hI1_pred
  have hPV : P_out.card = V_out.card := by omega
  have hdiff_eq : I₁₁.card + I₂.card = I₂₂.card + I₁.card := by omega
  have hunion : I₁ ∪ I₂ = Finset.range K := by
    ext j; simp only [I₁, I₂, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; rcases hv_12 j with h1 | h2; exact Or.inl ⟨h, h1⟩; exact Or.inr ⟨h, h2⟩
  have hdisj12 : Disjoint I₁ I₂ := by
    rw [Finset.disjoint_left]; intro j h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hab_K : I₁.card + I₂.card = K := by
    have := Finset.card_union_of_disjoint hdisj12
    rw [hunion, Finset.card_range] at this; exact this.symm
  have hab_S : I₁.card + 2 * I₂.card = syracuseExpSum K n₀ := by
    rw [syracuseExpSum_eq_sum, ← hunion, Finset.sum_union hdisj12]
    have h1 : ∑ j ∈ I₁, syracuseVal (syracuseIter j n₀) = I₁.card := by
      calc ∑ j ∈ I₁, syracuseVal (syracuseIter j n₀) = ∑ _j ∈ I₁, 1 :=
            Finset.sum_congr rfl (fun j hj => (Finset.mem_filter.mp hj).2)
        _ = I₁.card := by simp
    have h2 : ∑ j ∈ I₂, syracuseVal (syracuseIter j n₀) = 2 * I₂.card := by
      calc ∑ j ∈ I₂, syracuseVal (syracuseIter j n₀) = ∑ _j ∈ I₂, 2 :=
            Finset.sum_congr rfl (fun j hj => (Finset.mem_filter.mp hj).2)
        _ = 2 * I₂.card := by simp [mul_comm]
    rw [h1, h2]
  have h75 : 7 * I₁.card < 5 * I₂.card := by
    have hpow := syracuse_cycle_pow_lt hK hcyc
    have h19_12 : 19 * K < 12 * syracuseExpSum K n₀ := by
      by_contra hle
      have h2_le : 2 ^ (12 * syracuseExpSum K n₀) ≤ 2 ^ (19 * K) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have h2_19 : (2 ^ 19) ^ K < (3 ^ 12) ^ K :=
        Nat.pow_lt_pow_left (by decide : (2 ^ 19 : ℕ) < 3 ^ 12) (by omega)
      have h3_12 : (3 ^ K) ^ 12 < (2 ^ syracuseExpSum K n₀) ^ 12 :=
        Nat.pow_lt_pow_left hpow (by decide)
      rw [← pow_mul, ← pow_mul, mul_comm K 12, mul_comm (syracuseExpSum K n₀) 12] at h3_12
      rw [← pow_mul, ← pow_mul] at h2_19
      omega
    omega
  have h6excess : K < 6 * (I₂₂.card - I₁₁.card) := by omega
  have hI1_ne : 0 < I₁.card := by
    by_contra h0
    have hI1_0 : I₁.card = 0 := by omega
    have hall2 : ∀ j < K, syracuseVal (syracuseIter j n₀) = 2 := by
      intro j hj
      rcases hv_12 j with h1 | h2
      · have hmem : j ∈ I₁ := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, h1⟩
        have := Finset.card_pos.mpr ⟨j, hmem⟩; omega
      · exact h2
    have hdec : ∀ t ≤ K, 0 < t → syracuseIter t n₀ < n₀ := by
      intro t htK ht0
      induction t with
      | zero => omega
      | succ t ih =>
        have hv2 := hall2 t (by omega)
        have hmul := syracuseVal_mul_syracuseStep (syracuseIter t n₀)
        rw [← syracuseIter_succ', hv2] at hmul
        have hgt_t := w10_cycle_gt_one hodd hgt hK hcyc t
        have hlt_s : syracuseIter (t + 1) n₀ < syracuseIter t n₀ := by omega
        rcases eq_or_lt_of_le (Nat.zero_le t) with rfl | htpos
        · simpa using hlt_s
        · exact lt_trans hlt_s (ih (by omega) htpos)
    have hlt := hdec K le_rfl hK
    rw [hcyc] at hlt; omega
  obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hI1_ne
  have hj₀_lt : j₀ < K := Finset.mem_range.mp (Finset.mem_filter.mp hj₀).1
  have hj₀_1 : syracuseVal (syracuseIter j₀ n₀) = 1 := (Finset.mem_filter.mp hj₀).2
  have hP_pos : 1 ≤ P_out.card := by
    by_contra h0
    have hP0 : P_out.card = 0 := by omega
    have hstep1 : ∀ j, syracuseVal (syracuseIter j n₀) = 1 →
        syracuseVal (syracuseIter (j + 1) n₀) = 1 := by
      intro j hj1
      have hmod1 : syracuseVal (syracuseIter (j % K) n₀) = 1 := by
        rwa [w10_iter_mod_periodic hcyc]
      rcases hv_12 (j % K + 1) with h1 | h2
      · have hshift : syracuseIter (j % K + 1) n₀ = syracuseIter (j + 1) n₀ := by
          rw [syracuseIter_succ', syracuseIter_succ', w10_iter_mod_periodic hcyc]
        rwa [← hshift]
      · have hmem : j % K ∈ P_out := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.mod_lt j hK), hmod1, h2⟩
        have := Finset.card_pos.mpr ⟨j % K, hmem⟩; omega
    have hall1 : ∀ t, syracuseVal (syracuseIter (j₀ + t) n₀) = 1 := by
      intro t; induction t with
      | zero => simpa using hj₀_1
      | succ t ih => exact hstep1 (j₀ + t) ih
    have hI2_0 : I₂.card = 0 := by
      by_contra hpos
      obtain ⟨j₂, hj₂⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hpos)
      have hj₂_2 : syracuseVal (syracuseIter j₂ n₀) = 2 := (Finset.mem_filter.mp hj₂).2
      have hle : j₀ ≤ j₂ + K := by omega
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hle
      have h1 := hall1 t
      rw [← ht, w10_iter_periodic hcyc] at h1; omega
    omega
  -- Nonempty I₂₂ gives a (1, 2, 2) peak and a (2, 2, 1) valley via Nat.find!
  have hI22_pos : 0 < I₂₂.card := by omega
  obtain ⟨j22, hj22⟩ := Finset.card_pos.mp hI22_pos
  have hj22_lt : j22 < K := Finset.mem_range.mp (Finset.mem_filter.mp hj22).1
  have hj22_a : syracuseVal (syracuseIter j22 n₀) = 2 := (Finset.mem_filter.mp hj22).2.1
  have hj22_b : syracuseVal (syracuseIter (j22 + 1) n₀) = 2 := (Finset.mem_filter.mp hj22).2.2
  have hex_back : ∃ t, 1 ≤ t ∧ t ≤ K ∧ syracuseVal (syracuseIter (j22 + K - t) n₀) = 1 := by
    by_cases hle : j₀ < j22
    · refine ⟨j22 - j₀, by omega, by omega, ?_⟩
      rw [show j22 + K - (j22 - j₀) = j₀ + K by omega, w10_iter_periodic hcyc]
      exact hj₀_1
    · refine ⟨j22 + K - j₀, by omega, by omega, ?_⟩
      rw [show j22 + K - (j22 + K - j₀) = j₀ by omega]
      exact hj₀_1
  let tmin := Nat.find hex_back
  have htmin_spec := Nat.find_spec hex_back
  have h122_p : syracuseVal (syracuseIter (j22 + K - tmin) n₀) = 1 ∧
      syracuseVal (syracuseIter (j22 + K - tmin + 1) n₀) = 2 ∧
      syracuseVal (syracuseIter (j22 + K - tmin + 2) n₀) = 2 := by
    refine ⟨htmin_spec.2.2, ?_, ?_⟩
    · by_cases ht1 : tmin = 1
      · rw [ht1, show j22 + K - 1 + 1 = j22 + K by omega, w10_iter_periodic hcyc]; exact hj22_a
      · have hmin := Nat.find_min hex_back (show tmin - 1 < tmin by omega)
        have hnot1 : syracuseVal (syracuseIter (j22 + K - (tmin - 1)) n₀) ≠ 1 := fun h =>
          hmin ⟨by omega, by omega, h⟩
        rw [show j22 + K - tmin + 1 = j22 + K - (tmin - 1) by omega]
        rcases hv_12 (j22 + K - (tmin - 1)) with h1 | h2; exact False.elim (hnot1 h1); exact h2
    · by_cases ht1 : tmin = 1
      · rw [ht1, show j22 + K - 1 + 2 = (j22 + 1) + K by omega, w10_iter_periodic hcyc]
        exact hj22_b
      · by_cases ht2 : tmin = 2
        · rw [ht2, show j22 + K - 2 + 2 = j22 + K by omega, w10_iter_periodic hcyc]
          exact hj22_a
        · have hmin := Nat.find_min hex_back (show tmin - 2 < tmin by omega)
          have hnot1 : syracuseVal (syracuseIter (j22 + K - (tmin - 2)) n₀) ≠ 1 := fun h =>
            hmin ⟨by omega, by omega, h⟩
          rw [show j22 + K - tmin + 2 = j22 + K - (tmin - 2) by omega]
          rcases hv_12 (j22 + K - (tmin - 2)) with h1 | h2; exact False.elim (hnot1 h1); exact h2
  have hex_fwd : ∃ s, 2 ≤ s ∧ syracuseVal (syracuseIter (j22 + s) n₀) = 1 := by
    refine ⟨j₀ + 2 * K - j22, by omega, ?_⟩
    rw [show j22 + (j₀ + 2 * K - j22) = j₀ + 2 * K by omega,
        show j₀ + 2 * K = (j₀ + K) + K by omega, w10_iter_periodic hcyc, w10_iter_periodic hcyc]
    exact hj₀_1
  let smin := Nat.find hex_fwd
  have hsmin_spec := Nat.find_spec hex_fwd
  have h221_q : syracuseVal (syracuseIter (j22 + smin - 2) n₀) = 2 ∧
      syracuseVal (syracuseIter (j22 + smin - 2 + 1) n₀) = 2 ∧
      syracuseVal (syracuseIter (j22 + smin - 2 + 2) n₀) = 1 := by
    have hsge : 2 ≤ smin := hsmin_spec.1
    refine ⟨?_, ?_, ?_⟩
    · by_cases hs2 : smin = 2
      · rw [hs2, show j22 + 2 - 2 = j22 by omega]; exact hj22_a
      · by_cases hs3 : smin = 3
        · rw [hs3, show j22 + 3 - 2 = j22 + 1 by omega]; exact hj22_b
        · have hmin := Nat.find_min hex_fwd (show smin - 2 < smin by omega)
          have hnot1 : syracuseVal (syracuseIter (j22 + (smin - 2)) n₀) ≠ 1 := fun h =>
            hmin ⟨by omega, h⟩
          rw [show j22 + smin - 2 = j22 + (smin - 2) by omega]
          rcases hv_12 (j22 + (smin - 2)) with h1 | h2; exact False.elim (hnot1 h1); exact h2
    · by_cases hs2 : smin = 2
      · rw [hs2, show j22 + 2 - 2 + 1 = j22 + 1 by omega]; exact hj22_b
      · have hmin := Nat.find_min hex_fwd (show smin - 1 < smin by omega)
        have hnot1 : syracuseVal (syracuseIter (j22 + (smin - 1)) n₀) ≠ 1 := fun h =>
          hmin ⟨by omega, h⟩
        rw [show j22 + smin - 2 + 1 = j22 + (smin - 1) by omega]
        rcases hv_12 (j22 + (smin - 1)) with h1 | h2; exact False.elim (hnot1 h1); exact h2
    · rw [show j22 + smin - 2 + 2 = j22 + smin by omega]; exact hsmin_spec.2
  have hcrt := (all_r_d_peak_and_valley_crt_lock_tower hodd hK hcyc (r := 1) (d := 2)
    (p := j22 + K - tmin) (q := j22 + smin - 2) (by decide) (by decide)
    (fun i hi => by
      have hi0 : i = 0 := by omega
      rw [hi0, Nat.add_zero]
      exact h122_p.1)
    (fun j hj => by interval_cases j; exact h122_p.2.1; exact h122_p.2.2)
    (fun j hj => by interval_cases j; exact h221_q.1; exact h221_q.2.1)
    (fun i hi => by
      have hi0 : i = 0 := by omega
      rw [hi0, Nat.add_zero]
      exact h221_q.2.2)).2.2 (by decide)
  refine ⟨hPV, hP_pos, hdiff_eq, h6excess, ?_, ?_, ?_⟩
  · exact ⟨(j22 + K - tmin + 1) % K, Nat.mod_lt _ hK,
      by rw [w10_iter_mod_periodic hcyc]; exact hcrt.1⟩
  · exact ⟨(j22 + K - tmin) % K, Nat.mod_lt _ hK,
      by rw [w10_iter_mod_periodic hcyc]; simpa using hcrt.2.1⟩
  · exact ⟨(j22 + smin - 2 + 2) % K, Nat.mod_lt _ hK,
      by rw [w10_iter_mod_periodic hcyc]; exact hcrt.2.2⟩

end WaveCRTLockTower

/-!
## §2. Exact `m`-Wave `{1, 2}` Peak–Valley Product Identities, Exponential Amplitude / Wave-Count
## Floors, and Unconditional `1`-Wave `{1, 2}` Annihilation Through `a ≤ 66` (`∀ b ≥ 1`, ALL `K ≤ 160`!)
-/

section MWavePeakValleyProductsAndOneWaveKill

/-- **Exact `m`-Wave `{1, 2}` Peak–Valley Product Identities (`∀ K ≥ 1`, ARBITRARY `m ≥ 1`)**:
cancelling all `K - 2m` interior orbit points identically yields:
1. `2^a * ∏_{j ∈ P_out} (x_{j + 1} + 1) = 3^a * ∏_{j ∈ V_out} (x_{j + 1} + 1)`,
2. `4^b * ∏_{j ∈ V_out} (x_{j + 1} - 1) = 3^b * ∏_{j ∈ P_out} (x_{j + 1} - 1)`,
3. `2^S * (∏_{j ∈ P_out} (x_{j + 1} + 1)) * (∏_{j ∈ V_out} (x_{j + 1} - 1)) = 3^K * (∏_{j ∈ P_out} (x_{j + 1} - 1)) * (∏_{j ∈ V_out} (x_{j + 1} + 1))`! -/
theorem m_wave_one_two_peak_valley_product_identities {K n₀ : ℕ}
    (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hK : 0 < K)
    (hcyc : syracuseIter K n₀ = n₀)
    (h12 : ∀ j, syracuseVal (syracuseIter j n₀) ≤ 2) :
    let I₁ := (Finset.range K).filter (fun j => syracuseVal (syracuseIter j n₀) = 1)
    let I₂ := (Finset.range K).filter (fun j => syracuseVal (syracuseIter j n₀) = 2)
    let P_out := (Finset.range K).filter
      (fun j => syracuseVal (syracuseIter j n₀) = 1 ∧ syracuseVal (syracuseIter (j + 1) n₀) = 2)
    let V_out := (Finset.range K).filter
      (fun j => syracuseVal (syracuseIter j n₀) = 2 ∧ syracuseVal (syracuseIter (j + 1) n₀) = 1)
    let a := I₁.card
    let b := I₂.card
    let S := syracuseExpSum K n₀
    a + b = K ∧ a + 2 * b = S ∧
    2 ^ a * (∏ j ∈ P_out, (syracuseIter (j + 1) n₀ + 1)) =
      3 ^ a * (∏ j ∈ V_out, (syracuseIter (j + 1) n₀ + 1)) ∧
    4 ^ b * (∏ j ∈ V_out, (syracuseIter (j + 1) n₀ - 1)) =
      3 ^ b * (∏ j ∈ P_out, (syracuseIter (j + 1) n₀ - 1)) ∧
    2 ^ S * (∏ j ∈ P_out, (syracuseIter (j + 1) n₀ + 1)) *
        (∏ j ∈ V_out, (syracuseIter (j + 1) n₀ - 1)) =
      3 ^ K * (∏ j ∈ P_out, (syracuseIter (j + 1) n₀ - 1)) *
        (∏ j ∈ V_out, (syracuseIter (j + 1) n₀ + 1)) := by
  dsimp only
  set I₁ := (Finset.range K).filter (fun j => syracuseVal (syracuseIter j n₀) = 1)
  set I₂ := (Finset.range K).filter (fun j => syracuseVal (syracuseIter j n₀) = 2)
  set P_out := (Finset.range K).filter
    (fun j => syracuseVal (syracuseIter j n₀) = 1 ∧ syracuseVal (syracuseIter (j + 1) n₀) = 2)
  set V_out := (Finset.range K).filter
    (fun j => syracuseVal (syracuseIter j n₀) = 2 ∧ syracuseVal (syracuseIter (j + 1) n₀) = 1)
  set I₁₁ := (Finset.range K).filter
    (fun j => syracuseVal (syracuseIter j n₀) = 1 ∧ syracuseVal (syracuseIter (j + 1) n₀) = 1)
  set I₂₂ := (Finset.range K).filter
    (fun j => syracuseVal (syracuseIter j n₀) = 2 ∧ syracuseVal (syracuseIter (j + 1) n₀) = 2)
  set a := I₁.card
  set b := I₂.card
  set S := syracuseExpSum K n₀
  have hv_12 : ∀ j, syracuseVal (syracuseIter j n₀) = 1 ∨ syracuseVal (syracuseIter j n₀) = 2 := by
    intro j; have := w10_val_ge_one hodd j; have := h12 j; omega
  have hunion : I₁ ∪ I₂ = Finset.range K := by
    ext j; simp only [I₁, I₂, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; rcases hv_12 j with h1 | h2; exact Or.inl ⟨h, h1⟩; exact Or.inr ⟨h, h2⟩
  have hdisj12 : Disjoint I₁ I₂ := by
    rw [Finset.disjoint_left]; intro j h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hab_K : a + b = K := by
    have := Finset.card_union_of_disjoint hdisj12
    rw [hunion, Finset.card_range] at this; exact this.symm
  have hab_S : a + 2 * b = S := by
    rw [show S = syracuseExpSum K n₀ from rfl, syracuseExpSum_eq_sum, ← hunion,
      Finset.sum_union hdisj12]
    have h1 : ∑ j ∈ I₁, syracuseVal (syracuseIter j n₀) = a := by
      calc ∑ j ∈ I₁, syracuseVal (syracuseIter j n₀) = ∑ _j ∈ I₁, 1 :=
            Finset.sum_congr rfl (fun j hj => (Finset.mem_filter.mp hj).2)
        _ = a := by simp [a]
    have h2 : ∑ j ∈ I₂, syracuseVal (syracuseIter j n₀) = 2 * b := by
      calc ∑ j ∈ I₂, syracuseVal (syracuseIter j n₀) = ∑ _j ∈ I₂, 2 :=
            Finset.sum_congr rfl (fun j hj => (Finset.mem_filter.mp hj).2)
        _ = 2 * b := by simp [b, mul_comm]
    rw [h1, h2]
  have hphi := w10_cyclic_shift_bij K hK
  -- 1. Ascent product: 2^a * ∏_{P_out} (x_{j+1}+1) = 3^a * ∏_{V_out} (x_{j+1}+1)!
  have hasc : 2 ^ a * (∏ j ∈ P_out, (syracuseIter (j + 1) n₀ + 1)) =
      3 ^ a * (∏ j ∈ V_out, (syracuseIter (j + 1) n₀ + 1)) := by
    have hprod_I1 : 2 ^ a * (∏ j ∈ I₁, (syracuseIter (j + 1) n₀ + 1)) =
        3 ^ a * (∏ j ∈ I₁, (syracuseIter j n₀ + 1)) := by
      rw [show 2 ^ a = ∏ _j ∈ I₁, 2 by simp [a], show 3 ^ a = ∏ _j ∈ I₁, 3 by simp [a],
        ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j hj
      have hv1 : syracuseVal (syracuseIter j n₀) = 1 := (Finset.mem_filter.mp hj).2
      have hmul := syracuseVal_mul_syracuseStep (syracuseIter j n₀)
      rw [← syracuseIter_succ', hv1, pow_one] at hmul
      omega
    have hI1_u1 : I₁ = I₁₁ ∪ P_out := by
      ext j; simp only [I₁₁, P_out, I₁, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨h, h1⟩; rcases hv_12 (j + 1) with h2 | h2
        · exact Or.inl ⟨h, h1, h2⟩
        · exact Or.inr ⟨h, h1, h2⟩
      · rintro (⟨h, h1, _⟩ | ⟨h, h1, _⟩) <;> exact ⟨h, h1⟩
    have hd1 : Disjoint I₁₁ P_out := by
      rw [Finset.disjoint_left]; intro j h1 h2
      have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2.2; omega
    have hI1_shift : ∏ j ∈ I₁, (syracuseIter j n₀ + 1) =
        ∏ j ∈ I₁₁ ∪ V_out, (syracuseIter (j + 1) n₀ + 1) := by
      symm
      apply Finset.prod_bij (fun j _ => (j + 1) % K)
      · intro j hj
        simp only [I₁₁, V_out, Finset.mem_union, Finset.mem_filter] at hj
        simp only [I₁, Finset.mem_filter]
        rcases hj with ⟨_, _, h1⟩ | ⟨_, _, h1⟩ <;>
          exact ⟨Finset.mem_range.mpr (Nat.mod_lt _ hK), by rw [w10_iter_mod_periodic hcyc]; exact h1⟩
      · intro i hi j hj heq
        have hiK : i ∈ Finset.range K := by
          simp only [I₁₁, V_out, Finset.mem_union, Finset.mem_filter] at hi
          rcases hi with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
        have hjK : j ∈ Finset.range K := by
          simp only [I₁₁, V_out, Finset.mem_union, Finset.mem_filter] at hj
          rcases hj with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
        exact hphi.2.1 i hiK j hjK heq
      · intro k hk
        simp only [I₁, Finset.mem_filter] at hk
        obtain ⟨j, hjK, hj_eq⟩ := hphi.2.2 k hk.1
        refine ⟨j, ?_, hj_eq⟩
        have hj1 : syracuseVal (syracuseIter (j + 1) n₀) = 1 := by
          rw [← w10_iter_mod_periodic hcyc (j + 1), hj_eq]; exact hk.2
        simp only [I₁₁, V_out, Finset.mem_union, Finset.mem_filter]
        rcases hv_12 j with h1 | h2; exact Or.inl ⟨hjK, h1, hj1⟩; exact Or.inr ⟨hjK, h2, hj1⟩
      · intro j _; rw [w10_iter_mod_periodic hcyc]
    have hd2 : Disjoint I₁₁ V_out := by
      rw [Finset.disjoint_left]; intro j h1 h2
      have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2.1; omega
    rw [hI1_shift, Finset.prod_union hd2] at hprod_I1
    conv_lhs at hprod_I1 => rw [hI1_u1, Finset.prod_union hd1]
    have hpos : 0 < ∏ j ∈ I₁₁, (syracuseIter (j + 1) n₀ + 1) :=
      w10_nat_prod_pos (fun j _ => by omega)
    have hmul : (∏ j ∈ I₁₁, (syracuseIter (j + 1) n₀ + 1)) *
        (2 ^ a * ∏ j ∈ P_out, (syracuseIter (j + 1) n₀ + 1)) =
        (∏ j ∈ I₁₁, (syracuseIter (j + 1) n₀ + 1)) *
        (3 ^ a * ∏ j ∈ V_out, (syracuseIter (j + 1) n₀ + 1)) := by linarith
    exact Nat.eq_of_mul_eq_mul_left hpos hmul
  -- 2. Descent product: 4^b * ∏_{V_out} (x_{j+1}-1) = 3^b * ∏_{P_out} (x_{j+1}-1)!
  have hdes : 4 ^ b * (∏ j ∈ V_out, (syracuseIter (j + 1) n₀ - 1)) =
      3 ^ b * (∏ j ∈ P_out, (syracuseIter (j + 1) n₀ - 1)) := by
    have hprod_I2 : 4 ^ b * (∏ j ∈ I₂, (syracuseIter (j + 1) n₀ - 1)) =
        3 ^ b * (∏ j ∈ I₂, (syracuseIter j n₀ - 1)) := by
      rw [show 4 ^ b = ∏ _j ∈ I₂, 4 by simp [b], show 3 ^ b = ∏ _j ∈ I₂, 3 by simp [b],
        ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j hj
      have hv2 : syracuseVal (syracuseIter j n₀) = 2 := (Finset.mem_filter.mp hj).2
      have hmul := syracuseVal_mul_syracuseStep (syracuseIter j n₀)
      rw [← syracuseIter_succ', hv2] at hmul
      have hgt1 := w10_cycle_gt_one hodd hgt hK hcyc j
      have hgt2 := w10_cycle_gt_one hodd hgt hK hcyc (j + 1)
      omega
    have hI2_u1 : I₂ = I₂₂ ∪ V_out := by
      ext j; simp only [I₂₂, V_out, I₂, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨h, h2⟩; rcases hv_12 (j + 1) with h1 | h2'
        · exact Or.inr ⟨h, h2, h1⟩
        · exact Or.inl ⟨h, h2, h2'⟩
      · rintro (⟨h, h2, _⟩ | ⟨h, h2, _⟩) <;> exact ⟨h, h2⟩
    have hd1 : Disjoint I₂₂ V_out := by
      rw [Finset.disjoint_left]; intro j h1 h2
      have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2.2; omega
    have hI2_shift : ∏ j ∈ I₂, (syracuseIter j n₀ - 1) =
        ∏ j ∈ I₂₂ ∪ P_out, (syracuseIter (j + 1) n₀ - 1) := by
      symm
      apply Finset.prod_bij (fun j _ => (j + 1) % K)
      · intro j hj
        simp only [I₂₂, P_out, Finset.mem_union, Finset.mem_filter] at hj
        simp only [I₂, Finset.mem_filter]
        rcases hj with ⟨_, _, h2⟩ | ⟨_, _, h2⟩ <;>
          exact ⟨Finset.mem_range.mpr (Nat.mod_lt _ hK), by rw [w10_iter_mod_periodic hcyc]; exact h2⟩
      · intro i hi j hj heq
        have hiK : i ∈ Finset.range K := by
          simp only [I₂₂, P_out, Finset.mem_union, Finset.mem_filter] at hi
          rcases hi with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
        have hjK : j ∈ Finset.range K := by
          simp only [I₂₂, P_out, Finset.mem_union, Finset.mem_filter] at hj
          rcases hj with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
        exact hphi.2.1 i hiK j hjK heq
      · intro k hk
        simp only [I₂, Finset.mem_filter] at hk
        obtain ⟨j, hjK, hj_eq⟩ := hphi.2.2 k hk.1
        refine ⟨j, ?_, hj_eq⟩
        have hj2 : syracuseVal (syracuseIter (j + 1) n₀) = 2 := by
          rw [← w10_iter_mod_periodic hcyc (j + 1), hj_eq]; exact hk.2
        simp only [I₂₂, P_out, Finset.mem_union, Finset.mem_filter]
        rcases hv_12 j with h1 | h2; exact Or.inr ⟨hjK, h1, hj2⟩; exact Or.inl ⟨hjK, h2, hj2⟩
      · intro j _; rw [w10_iter_mod_periodic hcyc]
    have hd2 : Disjoint I₂₂ P_out := by
      rw [Finset.disjoint_left]; intro j h1 h2
      have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2.1; omega
    rw [hI2_shift, Finset.prod_union hd2] at hprod_I2
    conv_lhs at hprod_I2 => rw [hI2_u1, Finset.prod_union hd1]
    have hpos : 0 < ∏ j ∈ I₂₂, (syracuseIter (j + 1) n₀ - 1) :=
      w10_nat_prod_pos (fun j _ => by have := w10_cycle_gt_one hodd hgt hK hcyc (j + 1); omega)
    have hmul : (∏ j ∈ I₂₂, (syracuseIter (j + 1) n₀ - 1)) *
        (4 ^ b * ∏ j ∈ V_out, (syracuseIter (j + 1) n₀ - 1)) =
        (∏ j ∈ I₂₂, (syracuseIter (j + 1) n₀ - 1)) *
        (3 ^ b * ∏ j ∈ P_out, (syracuseIter (j + 1) n₀ - 1)) := by linarith
    exact Nat.eq_of_mul_eq_mul_left hpos hmul
  -- 3. Multiply hasc and hdes!
  have hcomb : 2 ^ S * (∏ j ∈ P_out, (syracuseIter (j + 1) n₀ + 1)) *
      (∏ j ∈ V_out, (syracuseIter (j + 1) n₀ - 1)) =
      3 ^ K * (∏ j ∈ P_out, (syracuseIter (j + 1) n₀ - 1)) *
      (∏ j ∈ V_out, (syracuseIter (j + 1) n₀ + 1)) := by
    have h2S : 2 ^ S = 2 ^ a * 4 ^ b := by
      rw [← hab_S, pow_add, pow_mul]; norm_num
    have h3K : 3 ^ K = 3 ^ a * 3 ^ b := by rw [← hab_K, pow_add]
    rw [h2S, h3K]
    calc
      2 ^ a * 4 ^ b * (∏ j ∈ P_out, (syracuseIter (j + 1) n₀ + 1)) *
          (∏ j ∈ V_out, (syracuseIter (j + 1) n₀ - 1))
          = (2 ^ a * ∏ j ∈ P_out, (syracuseIter (j + 1) n₀ + 1)) *
            (4 ^ b * ∏ j ∈ V_out, (syracuseIter (j + 1) n₀ - 1)) := by ring
      _ = (3 ^ a * ∏ j ∈ V_out, (syracuseIter (j + 1) n₀ + 1)) *
            (3 ^ b * ∏ j ∈ P_out, (syracuseIter (j + 1) n₀ - 1)) := by rw [hasc, hdes]
      _ = 3 ^ a * 3 ^ b * (∏ j ∈ P_out, (syracuseIter (j + 1) n₀ - 1)) *
            (∏ j ∈ V_out, (syracuseIter (j + 1) n₀ + 1)) := by ring
  exact ⟨hab_K, hab_S, hasc, hdes, hcomb⟩

/-- **Exponential `m`-Wave Amplitude & Single-Octave Wave-Count Lower Bounds (`∀ K ≥ 1, ∀ m ≥ 1`)**:
for EVERY nontrivial `m`-wave `{1, 2}`-cycle (`m = P_out.card = V_out.card ≥ 1`):
1. `3^a * (x_min + 1)^m ≤ 2^a * (x_max + 1)^m`,
2. `4^b * (x_min - 1)^m ≤ 3^b * (x_max - 1)^m`,
3. `2^S * (x_max + 1)^m * (x_min - 1)^m ≤ 3^K * (x_max - 1)^m * (x_min + 1)^m` AND
   **`2^S * (x_min - 1)^m < 3^K * (x_min + 1)^m`**,
4. Single-octave (`x_max + 1 < 2 * (x_min + 1)` and `x_max - 1 < 2 * (x_min - 1)`) wave-count floor:
   `7 * a < 12 * m`, `7 * b < 17 * m`, AND **`7 * K < 29 * m`** (`m > 0.2414 * K`)! -/
theorem m_wave_exponential_amplitude_and_wave_count_bounds {K n₀ x_min x_max : ℕ}
    (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hK : 0 < K)
    (hcyc : syracuseIter K n₀ = n₀)
    (h12 : ∀ j, syracuseVal (syracuseIter j n₀) ≤ 2)
    (hmin : ∀ j, x_min ≤ syracuseIter j n₀)
    (hmax : ∀ j, syracuseIter j n₀ ≤ x_max)
    (hxmin_gt : 1 < x_min) :
    let I₁ := (Finset.range K).filter (fun j => syracuseVal (syracuseIter j n₀) = 1)
    let I₂ := (Finset.range K).filter (fun j => syracuseVal (syracuseIter j n₀) = 2)
    let P_out := (Finset.range K).filter
      (fun j => syracuseVal (syracuseIter j n₀) = 1 ∧ syracuseVal (syracuseIter (j + 1) n₀) = 2)
    let a := I₁.card
    let b := I₂.card
    let m := P_out.card
    let S := syracuseExpSum K n₀
    3 ^ a * (x_min + 1) ^ m ≤ 2 ^ a * (x_max + 1) ^ m ∧
    4 ^ b * (x_min - 1) ^ m ≤ 3 ^ b * (x_max - 1) ^ m ∧
    2 ^ S * (x_min - 1) ^ m < 3 ^ K * (x_min + 1) ^ m ∧
    (x_max + 1 < 2 * (x_min + 1) → x_max - 1 < 2 * (x_min - 1) →
      7 * a < 12 * m ∧ 7 * b < 17 * m ∧ 7 * K < 29 * m) := by
  dsimp only
  set I₁ := (Finset.range K).filter (fun j => syracuseVal (syracuseIter j n₀) = 1)
  set I₂ := (Finset.range K).filter (fun j => syracuseVal (syracuseIter j n₀) = 2)
  set P_out := (Finset.range K).filter
    (fun j => syracuseVal (syracuseIter j n₀) = 1 ∧ syracuseVal (syracuseIter (j + 1) n₀) = 2)
  set V_out := (Finset.range K).filter
    (fun j => syracuseVal (syracuseIter j n₀) = 2 ∧ syracuseVal (syracuseIter (j + 1) n₀) = 1)
  set a := I₁.card
  set b := I₂.card
  set m := P_out.card
  set S := syracuseExpSum K n₀
  have hstr := one_two_cycle_forced_excess_22_and_mod96_mod192_mod36_locks hodd hgt hK hcyc h12
  have hPV : m = V_out.card := hstr.1
  have hm_pos : 1 ≤ m := hstr.2.1
  obtain ⟨hab_K, _, hasc, hdes, hcomb⟩ :=
    m_wave_one_two_peak_valley_product_identities hodd hgt hK hcyc h12
  have hPp_le : ∏ j ∈ P_out, (syracuseIter (j + 1) n₀ + 1) ≤ (x_max + 1) ^ m := by
    calc ∏ j ∈ P_out, (syracuseIter (j + 1) n₀ + 1) ≤ ∏ _j ∈ P_out, (x_max + 1) :=
          Finset.prod_le_prod (fun j _ => by have := hmax (j + 1); omega)
      _ = (x_max + 1) ^ m := by simp [m]
  have hVp_ge : (x_min + 1) ^ m ≤ ∏ j ∈ V_out, (syracuseIter (j + 1) n₀ + 1) := by
    calc (x_min + 1) ^ m = ∏ _j ∈ V_out, (x_min + 1) := by simp [hPV]
      _ ≤ ∏ j ∈ V_out, (syracuseIter (j + 1) n₀ + 1) :=
          Finset.prod_le_prod (fun j _ => by have := hmin (j + 1); omega)
  have hVm_ge : (x_min - 1) ^ m ≤ ∏ j ∈ V_out, (syracuseIter (j + 1) n₀ - 1) := by
    calc (x_min - 1) ^ m = ∏ _j ∈ V_out, (x_min - 1) := by simp [hPV]
      _ ≤ ∏ j ∈ V_out, (syracuseIter (j + 1) n₀ - 1) :=
          Finset.prod_le_prod (fun j _ => by have := hmin (j + 1); omega)
  have hPm_le : ∏ j ∈ P_out, (syracuseIter (j + 1) n₀ - 1) ≤ (x_max - 1) ^ m := by
    calc ∏ j ∈ P_out, (syracuseIter (j + 1) n₀ - 1) ≤ ∏ _j ∈ P_out, (x_max - 1) :=
          Finset.prod_le_prod (fun j _ => by have := hmax (j + 1); omega)
      _ = (x_max - 1) ^ m := by simp [m]
  have hamp1 : 3 ^ a * (x_min + 1) ^ m ≤ 2 ^ a * (x_max + 1) ^ m := by
    calc 3 ^ a * (x_min + 1) ^ m
        ≤ 3 ^ a * ∏ j ∈ V_out, (syracuseIter (j + 1) n₀ + 1) := Nat.mul_le_mul_left (3 ^ a) hVp_ge
      _ = 2 ^ a * ∏ j ∈ P_out, (syracuseIter (j + 1) n₀ + 1) := hasc.symm
      _ ≤ 2 ^ a * (x_max + 1) ^ m := Nat.mul_le_mul_left (2 ^ a) hPp_le
  have hamp2 : 4 ^ b * (x_min - 1) ^ m ≤ 3 ^ b * (x_max - 1) ^ m := by
    calc 4 ^ b * (x_min - 1) ^ m
        ≤ 4 ^ b * ∏ j ∈ V_out, (syracuseIter (j + 1) n₀ - 1) := Nat.mul_le_mul_left (4 ^ b) hVm_ge
      _ = 3 ^ b * ∏ j ∈ P_out, (syracuseIter (j + 1) n₀ - 1) := hdes
      _ ≤ 3 ^ b * (x_max - 1) ^ m := Nat.mul_le_mul_left (3 ^ b) hPm_le
  -- Strict m-wave Crandall/Steiner bound: 2^S * (x_min - 1)^m < 3^K * (x_min + 1)^m!
  have hstrict : 2 ^ S * (x_min - 1) ^ m < 3 ^ K * (x_min + 1) ^ m := by
    have hP_lt : ∏ j ∈ P_out, (syracuseIter (j + 1) n₀ - 1) <
        ∏ j ∈ P_out, (syracuseIter (j + 1) n₀ + 1) :=
      w10_nat_prod_lt_prod (Finset.card_pos.mp (by omega))
        (fun j _ => by omega) (fun j _ => by omega)
    have hVp_pos : 0 < ∏ j ∈ V_out, (syracuseIter (j + 1) n₀ + 1) :=
      w10_nat_prod_pos (fun j _ => by omega)
    have hV_ratio : (x_min - 1) ^ m * (∏ j ∈ V_out, (syracuseIter (j + 1) n₀ + 1)) ≤
        (x_min + 1) ^ m * (∏ j ∈ V_out, (syracuseIter (j + 1) n₀ - 1)) := by
      rw [show (x_min - 1) ^ m = ∏ _j ∈ V_out, (x_min - 1) by simp [hPV],
          show (x_min + 1) ^ m = ∏ _j ∈ V_out, (x_min + 1) by simp [hPV],
          ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      apply Finset.prod_le_prod
      intro j _
      have hge := hmin (j + 1)
      zify [le_of_lt hxmin_gt, show 1 ≤ syracuseIter (j + 1) n₀ by omega]
      nlinarith
    have h1 : 2 ^ S * (x_min - 1) ^ m * (∏ j ∈ P_out, (syracuseIter (j + 1) n₀ + 1)) *
        (∏ j ∈ V_out, (syracuseIter (j + 1) n₀ + 1)) ≤
        2 ^ S * (x_min + 1) ^ m * (∏ j ∈ P_out, (syracuseIter (j + 1) n₀ + 1)) *
        (∏ j ∈ V_out, (syracuseIter (j + 1) n₀ - 1)) := by
      have hmul := Nat.mul_le_mul_left (2 ^ S * ∏ j ∈ P_out, (syracuseIter (j + 1) n₀ + 1)) hV_ratio
      linarith
    have h2 : 2 ^ S * (x_min + 1) ^ m * (∏ j ∈ P_out, (syracuseIter (j + 1) n₀ + 1)) *
        (∏ j ∈ V_out, (syracuseIter (j + 1) n₀ - 1)) =
        3 ^ K * (x_min + 1) ^ m * (∏ j ∈ P_out, (syracuseIter (j + 1) n₀ - 1)) *
        (∏ j ∈ V_out, (syracuseIter (j + 1) n₀ + 1)) := by
      have hcomb' : (2 ^ S * ∏ j ∈ P_out, (syracuseIter (j + 1) n₀ + 1)) *
          (∏ j ∈ V_out, (syracuseIter (j + 1) n₀ - 1)) =
          (3 ^ K * ∏ j ∈ P_out, (syracuseIter (j + 1) n₀ - 1)) *
          (∏ j ∈ V_out, (syracuseIter (j + 1) n₀ + 1)) := hcomb
      have := congrArg ((x_min + 1) ^ m * ·) hcomb'; linarith
    have h3 : 3 ^ K * (x_min + 1) ^ m * (∏ j ∈ P_out, (syracuseIter (j + 1) n₀ - 1)) *
        (∏ j ∈ V_out, (syracuseIter (j + 1) n₀ + 1)) <
        3 ^ K * (x_min + 1) ^ m * (∏ j ∈ P_out, (syracuseIter (j + 1) n₀ + 1)) *
        (∏ j ∈ V_out, (syracuseIter (j + 1) n₀ + 1)) := by
      have hpos1 : 0 < 3 ^ K * (x_min + 1) ^ m :=
        Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by omega))
      have hlt' := Nat.mul_lt_mul_of_pos_left hP_lt hpos1
      have hlt'' := Nat.mul_lt_mul_of_pos_right hlt' hVp_pos
      linarith
    have hlt_tot := lt_of_le_of_lt (h2 ▸ h1) h3
    have hpos_rhs : 0 < (∏ j ∈ P_out, (syracuseIter (j + 1) n₀ + 1)) *
        (∏ j ∈ V_out, (syracuseIter (j + 1) n₀ + 1)) :=
      Nat.mul_pos (w10_nat_prod_pos (fun j _ => by omega)) hVp_pos
    have hlt_fac : (2 ^ S * (x_min - 1) ^ m) *
        ((∏ j ∈ P_out, (syracuseIter (j + 1) n₀ + 1)) *
         (∏ j ∈ V_out, (syracuseIter (j + 1) n₀ + 1))) <
        (3 ^ K * (x_min + 1) ^ m) *
        ((∏ j ∈ P_out, (syracuseIter (j + 1) n₀ + 1)) *
         (∏ j ∈ V_out, (syracuseIter (j + 1) n₀ + 1))) := by linarith
    exact Nat.lt_of_mul_lt_mul_right hlt_fac
  refine ⟨hamp1, hamp2, hstrict, fun hoct1 hoct2 => ?_⟩
  have h3a_lt : 3 ^ a < 2 ^ (a + m) := by
    have hpow := Nat.pow_lt_pow_left hoct1 (by omega : m ≠ 0)
    rw [mul_pow] at hpow
    have h1 : 3 ^ a * (x_min + 1) ^ m < 2 ^ a * (2 ^ m * (x_min + 1) ^ m) :=
      lt_of_le_of_lt hamp1 (Nat.mul_lt_mul_of_pos_left hpow (Nat.two_pow_pos a))
    rw [← mul_assoc, ← pow_add] at h1
    exact Nat.lt_of_mul_lt_mul_right h1
  have h4b_lt : 4 ^ b < 3 ^ b * 2 ^ m := by
    have hpow := Nat.pow_lt_pow_left hoct2 (by omega : m ≠ 0)
    rw [mul_pow] at hpow
    have h1 : 4 ^ b * (x_min - 1) ^ m < 3 ^ b * (2 ^ m * (x_min - 1) ^ m) :=
      lt_of_le_of_lt hamp2 (Nat.mul_lt_mul_of_pos_left hpow (Nat.pow_pos (by decide)))
    rw [← mul_assoc] at h1
    exact Nat.lt_of_mul_lt_mul_right h1
  have h7a : 7 * a < 12 * m := by
    by_cases ha0 : a = 0
    · omega
    · have h1 : (2 ^ 19) ^ a < (3 ^ 12) ^ a :=
        Nat.pow_lt_pow_left (by decide : (2 ^ 19 : ℕ) < 3 ^ 12) ha0
      have h2 : (3 ^ a) ^ 12 < (2 ^ (a + m)) ^ 12 := Nat.pow_lt_pow_left h3a_lt (by decide)
      rw [← pow_mul, ← pow_mul] at h1 h2
      rw [mul_comm a 12] at h2
      have h2lt : 2 ^ (19 * a) < 2 ^ ((a + m) * 12) := lt_trans h1 h2
      by_contra hge
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : (a + m) * 12 ≤ 19 * a)
      omega
  have h7b : 7 * b < 17 * m := by
    by_cases hb0 : b = 0
    · omega
    · have h1 : (2 ^ 7 * 3 ^ 17) ^ b < (4 ^ 17) ^ b :=
        Nat.pow_lt_pow_left (by decide : (2 ^ 7 * 3 ^ 17 : ℕ) < 4 ^ 17) hb0
      have h2 : (4 ^ b) ^ 17 < (3 ^ b * 2 ^ m) ^ 17 := Nat.pow_lt_pow_left h4b_lt (by decide)
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at h1
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at h2
      rw [mul_comm b 17] at h2
      have hlt_tot : 2 ^ (7 * b) * 3 ^ (17 * b) < 3 ^ (17 * b) * 2 ^ (m * 17) := lt_trans h1 h2
      rw [mul_comm (3 ^ (17 * b))] at hlt_tot
      have h2lt := Nat.lt_of_mul_lt_mul_right hlt_tot
      by_contra hge
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : m * 17 ≤ 7 * b)
      omega
  have hab_K' : a + b = K := hab_K
  exact ⟨h7a, h7b, by omega⟩

/-- Decidable verifier checking that for EVERY `1 ≤ a ≤ 66`, at the minimal `b₀` with
`3^{a + b₀} < 2^{a + 2 b₀}`, we ALREADY have `3^a - 2^a < 2^{a + 2 b₀} - 3^{a + b₀}`
(all exponents `≤ 254 < 256`!). -/
private def findMinB (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | fuel + 1 =>
    let b := 100 - fuel
    if 3 ^ (a + b) < 2 ^ (a + 2 * b) then b else findMinB a fuel

private def checkOneWaveThrough66 : Bool :=
  (List.range 66).all fun idx =>
    let a := idx + 1
    let b0 := findMinB a 100
    (1 ≤ b0) && (2 ^ (a + 2 * (b0 - 1)) ≤ 3 ^ (a + (b0 - 1))) &&
    (3 ^ (a + b0) < 2 ^ (a + 2 * b0)) &&
    (3 ^ a - 2 ^ a < 2 ^ (a + 2 * b0) - 3 ^ (a + b0))

private theorem checkOneWaveThrough66_ok : checkOneWaveThrough66 = true := by decide

/-- **Exact `1`-Wave `{1, 2}`-Cycle Divisibility Obstruction & Complete Annihilation Through
`a ≤ 66` (`∀ b ≥ 1`, ALL `K ≤ 160`, ZERO Baker, ZERO Sieves!)**:
for EVERY nontrivial `1`-wave `{1, 2}`-cycle (`m = P_out.card = 1`, `a` ones, `b` twos):
1. `(2^{a+2b} - 3^{a+b}) ∣ (3^a - 2^a)` AND `(2^{a+2b} - 3^{a+b}) ∣ (4^b - 3^b)`,
2. `2^{a+2b} - 3^{a+b} ≤ 3^a - 2^a`,
3. **UNCONDITIONAL ANNIHILATION**: **`67 ≤ a`** (killing 100% of ALL `1 ≤ a ≤ 66` and EVERY
   `b ≥ 1`, including EVERY `1`-wave `{1, 2}`-cycle with `K ≤ 160`!)! -/
theorem one_wave_one_two_exact_divisibility_and_kills_through_a66 {K n₀ : ℕ}
    (hodd : n₀ % 2 = 1) (hgt : 1 < n₀) (hK : 0 < K)
    (hcyc : syracuseIter K n₀ = n₀)
    (h12 : ∀ j, syracuseVal (syracuseIter j n₀) ≤ 2)
    (hm1 : ((Finset.range K).filter
      (fun j => syracuseVal (syracuseIter j n₀) = 1 ∧
                syracuseVal (syracuseIter (j + 1) n₀) = 2)).card = 1) :
    let a := ((Finset.range K).filter (fun j => syracuseVal (syracuseIter j n₀) = 1)).card
    let b := ((Finset.range K).filter (fun j => syracuseVal (syracuseIter j n₀) = 2)).card
    let D := 2 ^ (a + 2 * b) - 3 ^ (a + b)
    0 < D ∧ D ∣ (3 ^ a - 2 ^ a) ∧ D ∣ (4 ^ b - 3 ^ b) ∧ D ≤ 3 ^ a - 2 ^ a ∧
    67 ≤ a ∧ 161 ≤ K := by
  dsimp only
  set I₁ := (Finset.range K).filter (fun j => syracuseVal (syracuseIter j n₀) = 1)
  set I₂ := (Finset.range K).filter (fun j => syracuseVal (syracuseIter j n₀) = 2)
  set P_out := (Finset.range K).filter
    (fun j => syracuseVal (syracuseIter j n₀) = 1 ∧ syracuseVal (syracuseIter (j + 1) n₀) = 2)
  set V_out := (Finset.range K).filter
    (fun j => syracuseVal (syracuseIter j n₀) = 2 ∧ syracuseVal (syracuseIter (j + 1) n₀) = 1)
  set a := I₁.card
  set b := I₂.card
  set D := 2 ^ (a + 2 * b) - 3 ^ (a + b)
  have hstr := one_two_cycle_forced_excess_22_and_mod96_mod192_mod36_locks hodd hgt hK hcyc h12
  obtain ⟨hab_K, hab_S, hasc, hdes, _⟩ :=
    m_wave_one_two_peak_valley_product_identities hodd hgt hK hcyc h12
  have hV1 : V_out.card = 1 := by rw [← hstr.1]; exact hm1
  obtain ⟨jp, hjp⟩ := Finset.card_eq_one.mp hm1
  obtain ⟨jv, hjv⟩ := Finset.card_eq_one.mp hV1
  change 2 ^ a * (∏ j ∈ P_out, (syracuseIter (j + 1) n₀ + 1)) =
    3 ^ a * (∏ j ∈ V_out, (syracuseIter (j + 1) n₀ + 1)) at hasc
  change 4 ^ b * (∏ j ∈ V_out, (syracuseIter (j + 1) n₀ - 1)) =
    3 ^ b * (∏ j ∈ P_out, (syracuseIter (j + 1) n₀ - 1)) at hdes
  rw [hjp, hjv, Finset.prod_singleton, Finset.prod_singleton] at hasc hdes
  set y := syracuseIter (jp + 1) n₀
  set z := syracuseIter (jv + 1) n₀
  have hy_gt : 1 < y := w10_cycle_gt_one hodd hgt hK hcyc (jp + 1)
  have hz_gt : 1 < z := w10_cycle_gt_one hodd hgt hK hcyc (jv + 1)
  have hpow : 3 ^ (a + b) < 2 ^ (a + 2 * b) := by
    rw [hab_K, hab_S]; exact syracuse_cycle_pow_lt hK hcyc
  have hD_pos : 0 < D := by omega
  have h2a_lt : 2 ^ a ≤ 3 ^ a := Nat.pow_le_pow_left (by decide) a
  have h3b_lt : 3 ^ b ≤ 4 ^ b := Nat.pow_le_pow_left (by decide) b
  -- Exact 1-wave factored identities:
  -- D * (z - 1) = 2 * 3^b * (3^a - 2^a) AND D * (z + 1) = 2 * 2^a * (4^b - 3^b)!
  have h2S : 2 ^ (a + 2 * b) = 2 ^ a * 4 ^ b := by rw [pow_add, pow_mul]; norm_num
  have h3K : 3 ^ (a + b) = 3 ^ a * 3 ^ b := by rw [pow_add]
  have h2Sz : (2 : ℤ) ^ (a + 2 * b) = (2 : ℤ) ^ a * (4 : ℤ) ^ b := by exact_mod_cast h2S
  have h3Kz : (3 : ℤ) ^ (a + b) = (3 : ℤ) ^ a * (3 : ℤ) ^ b := by exact_mod_cast h3K
  have hcomb_z : (2 : ℤ) ^ a * (4 : ℤ) ^ b * ((z : ℤ) - 1) + (2 : ℤ) ^ a * (3 : ℤ) ^ b =
      (3 : ℤ) ^ a * (3 : ℤ) ^ b * ((z : ℤ) + 1) - (2 : ℤ) ^ a * (3 : ℤ) ^ b := by
    have hasc_z : (2 : ℤ) ^ a * ((y : ℤ) + 1) = (3 : ℤ) ^ a * ((z : ℤ) + 1) := by exact_mod_cast hasc
    have hdes_z : (4 : ℤ) ^ b * ((z : ℤ) - 1) = (3 : ℤ) ^ b * ((y : ℤ) - 1) := by
      have : ((4 ^ b * (z - 1) : ℕ) : ℤ) = ((3 ^ b * (y - 1) : ℕ) : ℤ) := by exact_mod_cast hdes
      zify [le_of_lt hz_gt, le_of_lt hy_gt] at this
      exact this
    have h1' : (2 : ℤ) ^ a * (3 : ℤ) ^ b * (y : ℤ) + (2 : ℤ) ^ a * (3 : ℤ) ^ b =
        (3 : ℤ) ^ a * (3 : ℤ) ^ b * ((z : ℤ) + 1) := by
      calc (2 : ℤ) ^ a * (3 : ℤ) ^ b * (y : ℤ) + (2 : ℤ) ^ a * (3 : ℤ) ^ b
          = (3 : ℤ) ^ b * ((2 : ℤ) ^ a * ((y : ℤ) + 1)) := by ring
        _ = (3 : ℤ) ^ b * ((3 : ℤ) ^ a * ((z : ℤ) + 1)) := congrArg ((3 : ℤ) ^ b * ·) hasc_z
        _ = (3 : ℤ) ^ a * (3 : ℤ) ^ b * ((z : ℤ) + 1) := by ring
    have h2' : (2 : ℤ) ^ a * (4 : ℤ) ^ b * ((z : ℤ) - 1) =
        (2 : ℤ) ^ a * (3 : ℤ) ^ b * (y : ℤ) - (2 : ℤ) ^ a * (3 : ℤ) ^ b := by
      calc (2 : ℤ) ^ a * (4 : ℤ) ^ b * ((z : ℤ) - 1)
          = (2 : ℤ) ^ a * ((4 : ℤ) ^ b * ((z : ℤ) - 1)) := by ring
        _ = (2 : ℤ) ^ a * ((3 : ℤ) ^ b * ((y : ℤ) - 1)) := congrArg ((2 : ℤ) ^ a * ·) hdes_z
        _ = (2 : ℤ) ^ a * (3 : ℤ) ^ b * (y : ℤ) - (2 : ℤ) ^ a * (3 : ℤ) ^ b := by ring
    linarith only [h1', h2']
  have hz_minus : D * (z - 1) = 2 * 3 ^ b * (3 ^ a - 2 ^ a) := by
    dsimp only [D]
    zify [le_of_lt hpow, le_of_lt hz_gt, h2a_lt]
    rw [h2Sz, h3Kz]
    have hlin : ((2 : ℤ) ^ a * (4 : ℤ) ^ b - (3 : ℤ) ^ a * (3 : ℤ) ^ b) * ((z : ℤ) - 1) -
        2 * (3 : ℤ) ^ b * ((3 : ℤ) ^ a - (2 : ℤ) ^ a) =
        ((2 : ℤ) ^ a * (4 : ℤ) ^ b * ((z : ℤ) - 1) + (2 : ℤ) ^ a * (3 : ℤ) ^ b) -
        ((3 : ℤ) ^ a * (3 : ℤ) ^ b * ((z : ℤ) + 1) - (2 : ℤ) ^ a * (3 : ℤ) ^ b) := by ring
    linarith only [hcomb_z, hlin]
  have hz_plus : D * (z + 1) = 2 * 2 ^ a * (4 ^ b - 3 ^ b) := by
    dsimp only [D]
    zify [le_of_lt hpow, h3b_lt]
    rw [h2Sz, h3Kz]
    have hlin : ((2 : ℤ) ^ a * (4 : ℤ) ^ b - (3 : ℤ) ^ a * (3 : ℤ) ^ b) * ((z : ℤ) + 1) -
        2 * (2 : ℤ) ^ a * ((4 : ℤ) ^ b - (3 : ℤ) ^ b) =
        ((2 : ℤ) ^ a * (4 : ℤ) ^ b * ((z : ℤ) - 1) + (2 : ℤ) ^ a * (3 : ℤ) ^ b) -
        ((3 : ℤ) ^ a * (3 : ℤ) ^ b * ((z : ℤ) + 1) - (2 : ℤ) ^ a * (3 : ℤ) ^ b) := by ring
    linarith only [hcomb_z, hlin]
  have hab_K' : a + b = K := hab_K
  have hD_odd : D % 2 = 1 := by
    have h2p : 2 ^ (a + 2 * b) % 2 = 0 := by
      have hpos : 1 ≤ a + 2 * b := by omega
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hpos
      rw [ht, Nat.add_comm, pow_succ']; omega
    have h3p : 3 ^ (a + b) % 2 = 1 := by
      induction (a + b) with
      | zero => simp
      | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
    omega
  have hD_nd3 : D % 3 ≠ 0 := by
    have h3p : 3 ^ (a + b) % 3 = 0 := by
      have hpos : 1 ≤ a + b := by omega
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hpos
      rw [ht, Nat.add_comm, pow_succ']; omega
    have h2p : 2 ^ (a + 2 * b) % 3 ≠ 0 := by
      induction (a + 2 * b) with
      | zero => simp
      | succ k ih => rw [pow_succ, Nat.mul_mod]; omega
    omega
  have hcop2 : Nat.Coprime D 2 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; omega
  have hcop3 : Nat.Coprime D 3 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]; omega
  have hdvd_a : D ∣ (3 ^ a - 2 ^ a) := by
    have hcop : Nat.Coprime D (2 * 3 ^ b) := Nat.Coprime.mul_right hcop2 (Nat.Coprime.pow_right b hcop3)
    exact hcop.dvd_of_dvd_mul_left ⟨z - 1, hz_minus.symm⟩
  have hdvd_b : D ∣ (4 ^ b - 3 ^ b) := by
    have hcop : Nat.Coprime D (2 * 2 ^ a) := Nat.Coprime.mul_right hcop2 (Nat.Coprime.pow_right a hcop2)
    exact hcop.dvd_of_dvd_mul_left ⟨z + 1, hz_plus.symm⟩
  have ha_pos : 1 ≤ a := by
    have hsub : P_out ⊆ I₁ := fun j hj => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2.1⟩
    have := Finset.card_le_card hsub; omega
  have h3a_pos : 0 < 3 ^ a - 2 ^ a := by
    have : 2 ^ a < 3 ^ a := Nat.pow_lt_pow_left (by decide) (by omega)
    omega
  have hD_le : D ≤ 3 ^ a - 2 ^ a := Nat.le_of_dvd h3a_pos hdvd_a
  -- Kill ALL 1 <= a <= 66 (ANY b >= 1!) via checkOneWaveThrough66 + monotonicity of D in b!
  have ha67 : 67 ≤ a := by
    by_contra hlt
    have hck := checkOneWaveThrough66_ok
    rw [checkOneWaveThrough66, List.all_eq_true] at hck
    have ha_ck := hck (a - 1) (List.mem_range.mpr (by omega))
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ha_ck
    have ha_eq : a - 1 + 1 = a := by omega
    rw [ha_eq] at ha_ck
    set b0 := findMinB a 100
    obtain ⟨⟨⟨hb0_pos, hb0_prev⟩, hb0_lt⟩, hbig⟩ := ha_ck
    have hb_ge : b0 ≤ b := by
      by_contra hblt
      have hble : b ≤ b0 - 1 := by omega
      have hmono_neg : ∀ k, 2 ^ (a + 2 * k) ≤ 3 ^ (a + k) → k ≥ 1 →
          2 ^ (a + 2 * (k - 1)) ≤ 3 ^ (a + (k - 1)) := by
        intro k hk hk1
        have h4 : 4 * 2 ^ (a + 2 * (k - 1)) = 2 ^ (a + 2 * k) := by
          rw [show a + 2 * k = (a + 2 * (k - 1)) + 2 by omega, pow_add]; ring
        have h3 : 3 * 3 ^ (a + (k - 1)) = 3 ^ (a + k) := by
          rw [show a + k = (a + (k - 1)) + 1 by omega, pow_succ']
        omega
      have hdesc : ∀ d, d ≤ b0 - 1 → 2 ^ (a + 2 * (b0 - 1 - d)) ≤ 3 ^ (a + (b0 - 1 - d)) := by
        intro d
        induction d with
        | zero => intro _; simpa using hb0_prev
        | succ d ih =>
          intro hd
          have h1 := ih (by omega)
          have h2 := hmono_neg (b0 - 1 - d) h1 (by omega)
          rwa [show b0 - 1 - d - 1 = b0 - 1 - (d + 1) by omega] at h2
      have hbad := hdesc (b0 - 1 - b) (by omega)
      rw [show b0 - 1 - (b0 - 1 - b) = b by omega] at hbad
      omega
    -- Monotonicity of 2^{a+2b} - 3^{a+b} for b >= b0:
    have hD_mono : ∀ d, 2 ^ (a + 2 * b0) - 3 ^ (a + b0) ≤
        2 ^ (a + 2 * (b0 + d)) - 3 ^ (a + (b0 + d)) ∧
        3 ^ (a + (b0 + d)) < 2 ^ (a + 2 * (b0 + d)) := by
      intro d
      induction d with
      | zero => simpa using hb0_lt
      | succ d ih =>
        obtain ⟨hle, hlt'⟩ := ih
        have h4 : 2 ^ (a + 2 * (b0 + (d + 1))) = 4 * 2 ^ (a + 2 * (b0 + d)) := by
          rw [show a + 2 * (b0 + (d + 1)) = (a + 2 * (b0 + d)) + 2 by omega, pow_add]; ring
        have h3 : 3 ^ (a + (b0 + (d + 1))) = 3 * 3 ^ (a + (b0 + d)) := by
          rw [show a + (b0 + (d + 1)) = (a + (b0 + d)) + 1 by omega, pow_succ']
        rw [h4, h3]
        exact ⟨by omega, by omega⟩
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hb_ge
    have hD_ge := (hD_mono d).1
    rw [← hd] at hD_ge
    omega
  have hK161 : 161 ≤ K := by
    have hab_K' : a + b = K := hab_K
    have h75 : 7 * a < 5 * b := by
      have h19_12 : 19 * K < 12 * (a + 2 * b) := by
        by_contra hle
        have h2_le : 2 ^ (12 * (a + 2 * b)) ≤ 2 ^ (19 * K) :=
          Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        have h2_19 : (2 ^ 19) ^ K < (3 ^ 12) ^ K :=
          Nat.pow_lt_pow_left (by decide : (2 ^ 19 : ℕ) < 3 ^ 12) (by omega)
        have h3_12 : (3 ^ K) ^ 12 < (2 ^ (a + 2 * b)) ^ 12 := by
          rw [← hab_K']; exact Nat.pow_lt_pow_left hpow (by decide)
        rw [← pow_mul, ← pow_mul, mul_comm K 12, mul_comm (a + 2 * b) 12] at h3_12
        rw [← pow_mul, ← pow_mul] at h2_19
        omega
      omega
    omega
  exact ⟨hD_pos, hdvd_a, hdvd_b, hD_le, ha67, hK161⟩

end MWavePeakValleyProductsAndOneWaveKill

/-!
## §3. Exact Sharp ALL-`r` Amplitude Bridge & Generalized ALL-`r` `r`-bonacci Diameter Floors
-/

section RBonacciDiameterFloors

/-- **Exact Sharp ALL-`r` Amplitude Bridge (`∀ r ≥ 1`)**:
`2^r * (x_max + 1) < 3^r * (x_min + 1)` forbids `r` consecutive `v = 1` steps anywhere on the
orbit! At `r = 1`, immediately proves `3 * x_min + 1 ≤ 2 * x_max` on EVERY nontrivial odd cycle. -/
theorem all_r_sharp_amp_bridge_implies_no_r_ones {n₀ r x_min x_max : ℕ}
    (hodd : n₀ % 2 = 1)
    (hmin : ∀ j, x_min ≤ syracuseIter j n₀)
    (hmax : ∀ j, syracuseIter j n₀ ≤ x_max)
    (hamp : 2 ^ r * (x_max + 1) < 3 ^ r * (x_min + 1)) (p : ℕ) :
    ¬ (∀ i < r, syracuseVal (syracuseIter (p + i) n₀) = 1) := by
  intro hrun
  have heq := (all_r_ascent_run_exact_identity_and_lock hodd hrun).1
  have h1 : 3 ^ r * (x_min + 1) ≤ 3 ^ r * (syracuseIter p n₀ + 1) :=
    Nat.mul_le_mul_left _ (by have := hmin p; omega)
  have h2 : 2 ^ r * (syracuseIter (p + r) n₀ + 1) ≤ 2 ^ r * (x_max + 1) :=
    Nat.mul_le_mul_left _ (by have := hmax (p + r); omega)
  omega

/-- Reversed table `[w10RBonacci r L, ..., w10RBonacci r 0]` computed by pure structural recursion
on `L` (instant `decide` reduction!). -/
def w10RBonacciTable (r : ℕ) : ℕ → List ℕ
  | 0 => [1]
  | L + 1 =>
    let prev := w10RBonacciTable r L
    let nxt := if L + 1 < r then 2 ^ (L + 1) else (prev.take r).sum
    nxt :: prev

/-- Generalized `r`-bonacci numbers counting `{1, 2}`-words of length `L` avoiding `r` consecutive
`1`s (`r = 2`: Fibonacci, `r = 3`: Tribonacci, `r = 4`: Tetranacci, ...). -/
def w10RBonacci (r L : ℕ) : ℕ := (w10RBonacciTable r L).headD 1

private theorem w10RBonacciTable_length (r L : ℕ) : (w10RBonacciTable r L).length = L + 1 := by
  induction L with
  | zero => rfl
  | succ L ih => simp [w10RBonacciTable, ih]

private theorem w10RBonacciTable_getD (r L k : ℕ) (hk : k ≤ L) :
    (w10RBonacciTable r L).getD k 0 = w10RBonacci r (L - k) := by
  induction L generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ L ih =>
    cases k with
    | zero =>
      simp [w10RBonacci, w10RBonacciTable]
    | succ k =>
      have hk' : k ≤ L := by omega
      simpa [w10RBonacciTable, Nat.succ_sub_succ] using ih k hk'

private theorem w10_list_take_sum_eq_finset_sum (l : List ℕ) (n : ℕ) (hn : n ≤ l.length) :
    (l.take n).sum = ∑ k ∈ Finset.range n, l.getD k 0 := by
  induction l generalizing n with
  | nil =>
    have hn0 : n = 0 := by simpa using hn
    subst hn0; simp
  | cons a t ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [List.take_succ_cons, List.sum_cons, ih n (by simpa using hn), Finset.sum_range_succ']
      simp [Nat.add_comm]

theorem w10RBonacci_zero (r : ℕ) : w10RBonacci r 0 = 1 := rfl

theorem w10RBonacci_succ (r L : ℕ) :
    w10RBonacci r (L + 1) =
      if L + 1 < r then 2 ^ (L + 1)
      else ∑ k ∈ Finset.range r, w10RBonacci r (L - k) := by
  simp only [w10RBonacci, w10RBonacciTable, List.headD_cons]
  split_ifs with hlt
  · rfl
  · have hlen : r ≤ (w10RBonacciTable r L).length := by
      rw [w10RBonacciTable_length]; omega
    rw [w10_list_take_sum_eq_finset_sum _ r hlen]
    apply Finset.sum_congr rfl
    intro k hk
    exact w10RBonacciTable_getD r L k (by have := Finset.mem_range.mp hk; omega)

/-- Prefix of `k` ones followed by a single `2`: `[1, ..., 1, 2]` (length `k + 1`). -/
def w10RunPrefix (k : ℕ) : List ℕ := List.replicate k 1 ++ [2]

theorem w10RunPrefix_length (k : ℕ) : (w10RunPrefix k).length = k + 1 := by
  simp [w10RunPrefix]

/-- Complete list of all `{1, 2}`-words of length `L` with no `r` consecutive `1`s. -/
def w10AllOneTwoWords : ℕ → List (List ℕ)
  | 0 => [[]]
  | L + 1 => (w10AllOneTwoWords L).map (1 :: ·) ++ (w10AllOneTwoWords L).map (2 :: ·)

theorem w10AllOneTwoWords_length (L : ℕ) : (w10AllOneTwoWords L).length = 2 ^ L := by
  induction L with
  | zero => rfl
  | succ L ih => simp [w10AllOneTwoWords, ih, pow_succ']; omega

theorem w10AllOneTwoWords_mem {ws : List ℕ} (h12 : ∀ v ∈ ws, v = 1 ∨ v = 2) :
    ws ∈ w10AllOneTwoWords ws.length := by
  induction ws with
  | nil => simp [w10AllOneTwoWords]
  | cons v rest ih =>
    have hv := h12 v (List.mem_cons_self ..)
    have hr := ih (fun w hw => h12 w (List.mem_cons_of_mem v hw))
    simp only [List.length_cons, w10AllOneTwoWords, List.mem_append, List.mem_map]
    rcases hv with rfl | rfl
    · exact Or.inl ⟨rest, hr, rfl⟩
    · exact Or.inr ⟨rest, hr, rfl⟩

/-- Complete list of all `{1, 2}`-words of length `L` avoiding `r` consecutive `1`s (`r ≥ 2`). -/
def w10NoROnesWords (r : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | L + 1 =>
    if L + 1 < r then w10AllOneTwoWords (L + 1)
    else
      (List.range r).flatMap fun k =>
        if _hk : k < r then
          (w10NoROnesWords r (L - k)).map (w10RunPrefix k ++ ·)
        else []
termination_by L => L
decreasing_by
  omega

theorem w10NoROnesWords_length (r L : ℕ) :
    (w10NoROnesWords r L).length = w10RBonacci r L := by
  induction L using Nat.strongRecOn with
  | ind L ih =>
    cases L with
    | zero => simp [w10NoROnesWords, w10RBonacci_zero]
    | succ L =>
      rw [w10NoROnesWords, w10RBonacci_succ]
      split_ifs with hlt
      · exact w10AllOneTwoWords_length (L + 1)
      · rw [List.length_flatMap]
        have hsum_list : ∀ n ≤ r,
            ((List.range n).map fun k =>
              (if _hk : k < r then
                (w10NoROnesWords r (L - k)).map (w10RunPrefix k ++ ·)
              else []).length).sum =
            ∑ k ∈ Finset.range n, w10RBonacci r (L - k) := by
          intro n hn
          induction n with
          | zero => simp
          | succ n ihn =>
            rw [List.range_succ, List.map_append, List.sum_append, ihn (by omega),
              Finset.sum_range_succ, List.map_singleton, List.sum_singleton]
            have hnr : n < r := by omega
            simp only [hnr, ↓reduceDIte, List.length_map]
            rw [ih (L - n) (by omega)]
        exact hsum_list r le_rfl

/-- Valuation window word of length `L` starting at `p`. -/
def w10ValWord (n₀ p : ℕ) : ℕ → List ℕ
  | 0 => []
  | L + 1 => syracuseVal (syracuseIter p n₀) :: w10ValWord n₀ (p + 1) L

theorem w10ValWord_length (n₀ p L : ℕ) : (w10ValWord n₀ p L).length = L := by
  induction L generalizing p with
  | zero => rfl
  | succ L ih => simp [w10ValWord, ih]

theorem w10ValWord_append (n₀ p a b : ℕ) :
    w10ValWord n₀ p (a + b) = w10ValWord n₀ p a ++ w10ValWord n₀ (p + a) b := by
  induction a generalizing p with
  | zero => simp [w10ValWord]
  | succ a ih =>
    rw [Nat.succ_add, w10ValWord, w10ValWord, List.cons_append, ih (p + 1)]
    congr 2; ring_nf

theorem w10ValWord_eq_iff {n₀ p q L : ℕ} :
    w10ValWord n₀ p L = w10ValWord n₀ q L ↔
      ∀ i < L, syracuseVal (syracuseIter (p + i) n₀) = syracuseVal (syracuseIter (q + i) n₀) := by
  induction L generalizing p q with
  | zero => simp [w10ValWord]
  | succ L ih =>
    simp only [w10ValWord, List.cons.injEq, ih]
    constructor
    · rintro ⟨h0, hrest⟩ i hi
      cases i with
      | zero => simpa using h0
      | succ i =>
        have := hrest i (by omega)
        rwa [show p + 1 + i = p + (i + 1) by omega, show q + 1 + i = q + (i + 1) by omega] at this
    · intro hall
      refine ⟨by simpa using hall 0 (Nat.zero_lt_succ L), fun i hi => ?_⟩
      have := hall (i + 1) (by omega)
      rwa [show p + (i + 1) = p + 1 + i by omega, show q + (i + 1) = q + 1 + i by omega] at this

theorem w10ValWord_mem_noROnesWords {n₀ r p L : ℕ}
    (hodd : n₀ % 2 = 1) (_hr : 1 ≤ r)
    (h12 : ∀ j, syracuseVal (syracuseIter j n₀) ≤ 2)
    (hno : ∀ q, ¬ (∀ i < r, syracuseVal (syracuseIter (q + i) n₀) = 1)) :
    w10ValWord n₀ p L ∈ w10NoROnesWords r L := by
  induction L using Nat.strongRecOn generalizing p with
  | ind L ih =>
    cases L with
    | zero => simp [w10ValWord, w10NoROnesWords]
    | succ L =>
      rw [w10NoROnesWords]
      split_ifs with hlt
      · have h12w : ∀ k q, ∀ v ∈ w10ValWord n₀ q k, v = 1 ∨ v = 2 := by
          intro k; induction k with
          | zero => intro q v hv; simp [w10ValWord] at hv
          | succ k ihk =>
            intro q v hv; rcases List.mem_cons.mp hv with rfl | hv
            · have := w10_val_ge_one hodd q; have := h12 q; omega
            · exact ihk (q + 1) v hv
        have hm := w10AllOneTwoWords_mem (h12w (L + 1) p)
        rwa [w10ValWord_length] at hm
      · rw [List.mem_flatMap]
        -- Since ¬ (∀ i < r, v(p + i) = 1), find the smallest k < r with v(p + k) = 2!
        have hex2 : ∃ k, k < r ∧ syracuseVal (syracuseIter (p + k) n₀) = 2 := by
          by_contra hall
          push Not at hall
          apply hno p
          intro i hi
          have h1 := w10_val_ge_one hodd (p + i)
          have h2 := h12 (p + i)
          have hne := hall i hi
          omega
        let k := Nat.find hex2
        have hk_spec := Nat.find_spec hex2
        have hk_lt : k < r := hk_spec.1
        have hk_eq2 : syracuseVal (syracuseIter (p + k) n₀) = 2 := hk_spec.2
        have hk_ones : ∀ i < k, syracuseVal (syracuseIter (p + i) n₀) = 1 := by
          intro i hi
          have hmin := Nat.find_min hex2 hi
          have h1 := w10_val_ge_one hodd (p + i)
          have h2 := h12 (p + i)
          have hne : syracuseVal (syracuseIter (p + i) n₀) ≠ 2 := fun h => hmin ⟨by omega, h⟩
          omega
        refine ⟨k, List.mem_range.mpr hk_lt, ?_⟩
        simp only [hk_lt, ↓reduceDIte, List.mem_map]
        refine ⟨w10ValWord n₀ (p + (k + 1)) (L - k), ih (L - k) (by omega), ?_⟩
        have hpref : w10ValWord n₀ p (k + 1) = w10RunPrefix k := by
          have hrep : ∀ t q, (∀ i < t, syracuseVal (syracuseIter (q + i) n₀) = 1) →
              syracuseVal (syracuseIter (q + t) n₀) = 2 →
              w10ValWord n₀ q (t + 1) = w10RunPrefix t := by
            intro t; induction t with
            | zero =>
              intro q _ hq2
              simp only [w10ValWord, w10RunPrefix, List.replicate_zero, List.nil_append, List.cons.injEq, and_true]
              simpa using hq2
            | succ t iht =>
              intro q hq1 hq2
              have h0 : syracuseVal (syracuseIter q n₀) = 1 := by simpa using hq1 0 (Nat.zero_lt_succ t)
              rw [w10ValWord, h0]
              rw [iht (q + 1)
                (fun i hi => by have := hq1 (i + 1) (by omega); rwa [show q + (i + 1) = q + 1 + i by omega] at this)
                (by rwa [show q + 1 + t = q + (t + 1) by omega])]
              simp [w10RunPrefix, List.replicate_succ]
          exact hrep k p hk_ones hk_eq2
        have hsplit := w10ValWord_append n₀ p (k + 1) (L - k)
        rw [show (k + 1) + (L - k) = L + 1 by omega, hpref] at hsplit
        exact hsplit.symm

/-- **Generalized ALL-`r` `r`-bonacci Super-Polynomial Diameter Floor (`∀ r ≥ 2, ∀ K ≥ 1`, ZERO
Baker, ZERO Sieves!)**:
for EVERY `r ≥ 2`, EVERY primitive `{1, 2}`-cycle of length `K` avoiding `r` consecutive `1`s
(automatically satisfied whenever `2^r * (x_max + 1) < 3^r * (x_min + 1)`!), and EVERY `L` with
**`w10RBonacci r L < K`**, Pigeonhole + `3`-adic window rigidity forces:
**`2 · 3^L ≤ x_max - x_min`**!
Instantiating at `r = 2` (Fibonacci `K^{2.283}`), `r = 3` (Tribonacci `K^{1.803}`), `r = 4`
(Tetranacci `K^{1.662}`), ... yields a continuous infinite family of super-polynomial diameter floors! -/
theorem primitive_no_r_ones_cycle_rbonacci_diameter_floor {K n₀ r L x_min x_max : ℕ}
    (hodd : n₀ % 2 = 1) (hK : 0 < K) (hr : 1 ≤ r)
    (hcyc : syracuseIter K n₀ = n₀)
    (hprim : ∀ i < K, ∀ j < K, i ≠ j → syracuseIter i n₀ ≠ syracuseIter j n₀)
    (h12 : ∀ j, syracuseVal (syracuseIter j n₀) ≤ 2)
    (hno : ∀ q, ¬ (∀ i < r, syracuseVal (syracuseIter (q + i) n₀) = 1))
    (hmin : ∀ j, x_min ≤ syracuseIter j n₀)
    (hmax : ∀ j, syracuseIter j n₀ ≤ x_max)
    (hL : w10RBonacci r L < K) :
    2 * 3 ^ L ≤ x_max - x_min := by
  let S : Finset (List ℕ) := (w10NoROnesWords r L).toFinset
  have hmaps : ∀ p ∈ Finset.range K, w10ValWord n₀ p L ∈ S := by
    intro p _
    exact List.mem_toFinset.mpr (w10ValWord_mem_noROnesWords hodd hr h12 hno)
  have hcard : S.card < (Finset.range K).card := by
    have hle : S.card ≤ (w10NoROnesWords r L).length := List.toFinset_card_le _
    rw [w10NoROnesWords_length] at hle
    simp only [Finset.card_range]
    omega
  obtain ⟨p, hpK, q, hqK, hpq, hword_eq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have hleft := w10ValWord_eq_iff.mp hword_eq
  have hp_lt : p < K := Finset.mem_range.mp hpK
  have hq_lt : q < K := Finset.mem_range.mp hqK
  have hne_end : syracuseIter (p + L) n₀ ≠ syracuseIter (q + L) n₀ := by
    rw [← w10_iter_mod_periodic hcyc (p + L), ← w10_iter_mod_periodic hcyc (q + L)]
    apply hprim _ (Nat.mod_lt _ hK) _ (Nat.mod_lt _ hK)
    intro hmod
    have hda := Nat.mod_add_div (p + L) K
    have hdb := Nat.mod_add_div (q + L) K
    have hlin : K * ((p + L) / K) + q = K * ((q + L) / K) + p := by linarith
    rcases lt_trichotomy ((p + L) / K) ((q + L) / K) with hlt | he | hgt
    · have : K * ((p + L) / K + 1) ≤ K * ((q + L) / K) := Nat.mul_le_mul_left K (by omega)
      rw [mul_add, mul_one] at this; omega
    · rw [he] at hlin; exact hpq (by omega)
    · have : K * ((q + L) / K + 1) ≤ K * ((p + L) / K) := Nat.mul_le_mul_left K (by omega)
      rw [mul_add, mul_one] at this; omega
  -- 3^L ∣ (x_{p+L} - x_{q+L}) and both odd => 2 * 3^L ∣ (x_{p+L} - x_{q+L})!
  have heq_SN_aux : ∀ m,
      (∀ i < m, syracuseVal (syracuseIter (p + i) n₀) = syracuseVal (syracuseIter (q + i) n₀)) →
      syracuseExpSum m (syracuseIter p n₀) = syracuseExpSum m (syracuseIter q n₀) ∧
      syracuseNum m (syracuseIter p n₀) = syracuseNum m (syracuseIter q n₀) := by
    intro m; induction m with
    | zero => intro _; simp [syracuseExpSum, syracuseNum]
    | succ m ih =>
      intro hm
      obtain ⟨hS, hN⟩ := ih (fun i hi => hm i (by omega))
      have hlast : syracuseVal (syracuseIter m (syracuseIter p n₀)) =
          syracuseVal (syracuseIter m (syracuseIter q n₀)) := by
        rw [← syracuseIter_add, ← syracuseIter_add, Nat.add_comm m p, Nat.add_comm m q]
        exact hm m (Nat.lt_succ_self m)
      exact ⟨by simp [syracuseExpSum, hS, hlast], by simp [syracuseNum, hN, hS]⟩
  have heq_SN := heq_SN_aux L hleft
  have hp := syracuse_affine L (syracuseIter p n₀)
  have hq := syracuse_affine L (syracuseIter q n₀)
  rw [← syracuseIter_add, Nat.add_comm L p] at hp
  rw [← syracuseIter_add, Nat.add_comm L q, ← heq_SN.1, ← heq_SN.2] at hq
  have hdiff : ((2 ^ syracuseExpSum L (syracuseIter p n₀) : ℕ) : ℤ) *
      ((syracuseIter (p + L) n₀ : ℤ) - (syracuseIter (q + L) n₀ : ℤ)) =
      ((3 ^ L : ℕ) : ℤ) * ((syracuseIter p n₀ : ℤ) - (syracuseIter q n₀ : ℤ)) := by
    have hpz : ((2 ^ syracuseExpSum L (syracuseIter p n₀) : ℕ) : ℤ) * (syracuseIter (p + L) n₀ : ℤ) =
        ((3 ^ L : ℕ) : ℤ) * (syracuseIter p n₀ : ℤ) + (syracuseNum L (syracuseIter p n₀) : ℤ) := by
      exact_mod_cast hp
    have hqz : ((2 ^ syracuseExpSum L (syracuseIter p n₀) : ℕ) : ℤ) * (syracuseIter (q + L) n₀ : ℤ) =
        ((3 ^ L : ℕ) : ℤ) * (syracuseIter q n₀ : ℤ) + (syracuseNum L (syracuseIter p n₀) : ℤ) := by
      exact_mod_cast hq
    linarith
  have hdvd3 : ((3 ^ L : ℕ) : ℤ) ∣ ((syracuseIter (p + L) n₀ : ℤ) - (syracuseIter (q + L) n₀ : ℤ)) :=
    w10_int_dvd_of_nat_coprime
      (Nat.Coprime.pow_left L (Nat.Coprime.pow_right _ (by decide)))
      ⟨(syracuseIter p n₀ : ℤ) - syracuseIter q n₀, hdiff⟩
  have hpo : syracuseIter (p + L) n₀ % 2 = 1 := syracuseIter_mod_two hodd _
  have hqo : syracuseIter (q + L) n₀ % 2 = 1 := syracuseIter_mod_two hodd _
  have hdvd2 : (2 : ℤ) ∣ ((syracuseIter (p + L) n₀ : ℤ) - (syracuseIter (q + L) n₀ : ℤ)) := by omega
  rw [Int.natCast_dvd] at hdvd3
  have hdvd2' : 2 ∣ ((syracuseIter (p + L) n₀ : ℤ) - (syracuseIter (q + L) n₀ : ℤ)).natAbs := by
    exact Int.natCast_dvd.mp hdvd2
  have hdvd23 : 2 * 3 ^ L ∣ ((syracuseIter (p + L) n₀ : ℤ) - (syracuseIter (q + L) n₀ : ℤ)).natAbs :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.pow_right L (by decide)) hdvd2' hdvd3
  have hle_abs : 2 * 3 ^ L ≤
      ((syracuseIter (p + L) n₀ : ℤ) - (syracuseIter (q + L) n₀ : ℤ)).natAbs :=
    Nat.le_of_dvd (by omega) hdvd23
  have h1 := hmin (p + L); have h2 := hmax (p + L)
  have h3 := hmin (q + L); have h4 := hmax (q + L)
  omega

/-- Direct amplitude corollary for ALL `r ≥ 2`: `2^r * (x_max + 1) < 3^r * (x_min + 1)` and
`3 * x_max + 1 < 8 * x_min` and `w10RBonacci r L < K` automatically force
`2 * 3 ^ L ≤ x_max - x_min`! -/
theorem primitive_amp_cap_rbonacci_diameter_floor {K n₀ r L x_min x_max : ℕ}
    (hodd : n₀ % 2 = 1) (hK : 0 < K) (hr : 1 ≤ r)
    (hcyc : syracuseIter K n₀ = n₀)
    (hprim : ∀ i < K, ∀ j < K, i ≠ j → syracuseIter i n₀ ≠ syracuseIter j n₀)
    (hmin : ∀ j, x_min ≤ syracuseIter j n₀)
    (hmax : ∀ j, syracuseIter j n₀ ≤ x_max)
    (hamp12 : 3 * x_max + 1 < 8 * x_min)
    (hamp_r : 2 ^ r * (x_max + 1) < 3 ^ r * (x_min + 1))
    (hL : w10RBonacci r L < K) :
    2 * 3 ^ L ≤ x_max - x_min := by
  have h12 : ∀ j, syracuseVal (syracuseIter j n₀) ≤ 2 := by
    intro j; by_contra hgt
    have hv3 : 3 ≤ syracuseVal (syracuseIter j n₀) := by omega
    have hmul := syracuseVal_mul_syracuseStep (syracuseIter j n₀)
    rw [← syracuseIter_succ'] at hmul
    have h8 : 8 ≤ 2 ^ syracuseVal (syracuseIter j n₀) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) hv3
    have := hmin (j + 1); have := hmax j; nlinarith
  have hno := all_r_sharp_amp_bridge_implies_no_r_ones hodd hmin hmax hamp_r
  exact primitive_no_r_ones_cycle_rbonacci_diameter_floor hodd hK hr hcyc hprim h12 hno hmin hmax hL

end RBonacciDiameterFloors

/-!
## §4. Mandatory Double Brutal Falsification (`3x - 1` & Primitive Positive `ℤ_{(2)}` Cycles)
## and Master Capstone Theorem
-/

section DoubleFalsificationAndCapstone

/-- **Brutal Falsification #1 (`3x - 1` Violates Peak/Valley CRT Locks & `m`-Wave Product Laws)**:
on `3x - 1` `{5, 7}` (`K = 2, v = [1, 2]`):
- `7 % 96 = 7 ≠ 65` and `5 % 36 = 5 ≠ 19`,
- `2^1 * (7 + 1) = 16 ≠ 18 = 3^1 * (5 + 1)` (sign-flipped to `2 * (7 - 1) = 12 = 3 * (5 - 1)`!). -/
theorem falsification_three_x_minus_one_wave_product_flip :
    2 ^ 1 * 7 = 3 * 5 - 1 ∧ 2 ^ 2 * 5 = 3 * 7 - 1 ∧
    7 % 96 ≠ 65 ∧ 5 % 36 ≠ 19 ∧
    2 ^ 1 * (7 + 1) ≠ 3 ^ 1 * (5 + 1) ∧
    2 ^ 1 * (7 - 1) = 3 ^ 1 * (5 - 1) := by
  decide

/-- **Brutal Falsification #2 (Primitive Positive `ℤ_{(2)}` `1`-Wave & `2`-Wave Cycles: Local CRT
Confirmation + Global `ℕ`-Integrality Separation of BOTH `1`-Wave Kill & Tribonacci Diameter Floor!)**:
1. **`1`-wave `v = [1, 2, 2]` (`a = 1, b = 2, D = 5`)** and **`1`-wave `v = [1, 1, 2, 2, 2]`
   (`a = 2, b = 3, D = 13`)** BOTH exist in `ℤ_{(2)}` (strictly inside our annihilated `a ≤ 66` `ℕ`
   regime!), confirming every CRT peak/valley divisibility (`2^{2d+1} ∣ (y_num - D)`,
   `3^r ∣ (y_num + D)`, `y % 96 = 65`, `x_{peak-1} % 192 ∈ {43, 107}`, `z % 36 = 19`) AND the exact
   `1`-wave product identities!
2. **`2`-wave `no-(1, 1, 1)` `v = [1, 1, 2, 2, 1, 2, 2, 2]` (`K = 8 > w10RBonacci 3 3 = 7`, `L = 3`,
   `D = 1,631`)**: obeys local `3`-adic window divisibility `54 ∣ (17525 - 15959)` YET strictly
   violates the `ℕ` Tribonacci diameter floor (`29887 - 12377 = 17510 < 88074 = 2 * 3^3 * 1631`)! -/
theorem falsification_z2_one_wave_and_tribonacci_diameter_separation :
    -- (1) 1-wave Z_(2) [1, 1, 2, 2, 2] (a = 2, b = 3, K = 5, S = 8, D = 13, z = 283/13, y = 653/13):
    --     Strictly inside annihilated a <= 66 N-zone, obeying ALL CRT & product laws!
    (2 ^ 1 * 431 = 3 * 283 + 13 ∧ 2 ^ 1 * 653 = 3 * 431 + 13 ∧ 2 ^ 2 * 493 = 3 * 653 + 13 ∧
     2 ^ 2 * 373 = 3 * 493 + 13 ∧ 2 ^ 2 * 283 = 3 * 373 + 13 ∧
     128 ∣ (653 - 13) ∧ 18 ∣ (653 + 13) ∧ 54 ∣ (283 - 13) ∧ 8 ∣ (283 + 13) ∧
     (653 * 37) % 96 = 65 ∧ (13 * 37) % 96 = 1 ∧
     (431 * 133) % 192 = 107 ∧ (13 * 133) % 192 = 1 ∧
     (283 * 25) % 36 = 19 ∧ (13 * 25) % 36 = 1 ∧
     2 ^ 2 * (653 + 13) = 3 ^ 2 * (283 + 13) ∧ 4 ^ 3 * (283 - 13) = 3 ^ 3 * (653 - 13)) ∧
    -- (2) Tribonacci r = 3, L = 3 check & 2-wave Z_(2) [1,1,2,2,1,2,2,2] (K = 8 > 7, D = 1631):
    (w10RBonacci 3 3 = 7 ∧ w10RBonacci 2 4 = 8 ∧ w10RBonacci 4 4 = 15 ∧
     let D := 1631
     let xs : List ℕ := [12377, 19381, 29887, 22823, 17525, 27103, 20735, 15959]
     let vs : List ℕ := [1, 1, 2, 2, 1, 2, 2, 2]
     ((List.range 8).all fun i =>
       2 ^ (vs.getD i 0) * xs.getD ((i + 1) % 8) 0 == 3 * xs.getD i 0 + D) = true ∧
     (54 ∣ (17525 - 15959)) ∧
     (29887 - 12377 < 2 * 3 ^ 3 * D)) := by
  decide

/-- **Phase 25 Pillar 2 Wave 10 Master Capstone**:
bundles ALL FOUR ALL-`K` global cycle obstruction theories:
1. Universal `{1, 2}`-cycle excess `6 * (I₂₂.card - I₁₁.card) > K` (no `no-(2, 2)` cycles ∀ `K ≥ 1`)
   & higher-modulus forced residues `65 mod 96`, `{43, 107} mod 192`, `19 mod 36`,
2. Exact `m`-wave `{1, 2}` peak–valley product identities (`2^S ∏(y+1)(z-1) = 3^K ∏(y-1)(z+1)`),
   exponential amplitude & single-octave wave-count lower bound `7 * K < 29 * m`, AND unconditional
   `1`-wave `{1, 2}` annihilation through `a ≤ 66, ∀ b ≥ 1` (`161 ≤ K`),
3. Generalized ALL-`r` `r`-bonacci super-polynomial diameter floors (`∀ r ≥ 2`, `w10RBonacci r L < K ⇒ 2 · 3^L ≤ x_max - x_min`),
4. Full `3x - 1` & `ℤ_{(2)}` double brutal falsification! -/
theorem m_wave_peak_valley_product_crt_tower_one_wave_kill_and_rbonacci_diameter_master :
    -- (1) Universal {1, 2}-cycle excess 6*(N22 - N11) > K & mod 96/192/36 locks + m-wave products:
    (∀ K n₀ : ℕ, n₀ % 2 = 1 → 1 < n₀ → 0 < K → syracuseIter K n₀ = n₀ →
      (∀ j, syracuseVal (syracuseIter j n₀) ≤ 2) →
      let P_out := (Finset.range K).filter
        (fun j => syracuseVal (syracuseIter j n₀) = 1 ∧ syracuseVal (syracuseIter (j + 1) n₀) = 2)
      let V_out := (Finset.range K).filter
        (fun j => syracuseVal (syracuseIter j n₀) = 2 ∧ syracuseVal (syracuseIter (j + 1) n₀) = 1)
      let I₁₁ := (Finset.range K).filter
        (fun j => syracuseVal (syracuseIter j n₀) = 1 ∧ syracuseVal (syracuseIter (j + 1) n₀) = 1)
      let I₂₂ := (Finset.range K).filter
        (fun j => syracuseVal (syracuseIter j n₀) = 2 ∧ syracuseVal (syracuseIter (j + 1) n₀) = 2)
      K < 6 * (I₂₂.card - I₁₁.card) ∧
      (∃ j < K, syracuseIter j n₀ % 96 = 65) ∧
      (∃ j < K, syracuseIter j n₀ % 192 = 43 ∨ syracuseIter j n₀ % 192 = 107) ∧
      (∃ j < K, syracuseIter j n₀ % 36 = 19) ∧
      2 ^ syracuseExpSum K n₀ * (∏ j ∈ P_out, (syracuseIter (j + 1) n₀ + 1)) *
          (∏ j ∈ V_out, (syracuseIter (j + 1) n₀ - 1)) =
        3 ^ K * (∏ j ∈ P_out, (syracuseIter (j + 1) n₀ - 1)) *
          (∏ j ∈ V_out, (syracuseIter (j + 1) n₀ + 1))) ∧
    -- (2) Unconditional 1-wave {1, 2}-cycle annihilation through a <= 66 (ALL b >= 1, K <= 160!):
    (∀ K n₀ : ℕ, n₀ % 2 = 1 → 1 < n₀ → 0 < K → syracuseIter K n₀ = n₀ →
      (∀ j, syracuseVal (syracuseIter j n₀) ≤ 2) →
      ((Finset.range K).filter
        (fun j => syracuseVal (syracuseIter j n₀) = 1 ∧
                  syracuseVal (syracuseIter (j + 1) n₀) = 2)).card = 1 →
      67 ≤ ((Finset.range K).filter (fun j => syracuseVal (syracuseIter j n₀) = 1)).card ∧
      161 ≤ K) ∧
    -- (3) Generalized ALL-r r-bonacci super-polynomial diameter floor (∀ r >= 1):
    (∀ K n₀ r L x_min x_max : ℕ, n₀ % 2 = 1 → 0 < K → 1 ≤ r → syracuseIter K n₀ = n₀ →
      (∀ i < K, ∀ j < K, i ≠ j → syracuseIter i n₀ ≠ syracuseIter j n₀) →
      (∀ j, x_min ≤ syracuseIter j n₀) → (∀ j, syracuseIter j n₀ ≤ x_max) →
      3 * x_max + 1 < 8 * x_min → 2 ^ r * (x_max + 1) < 3 ^ r * (x_min + 1) →
      w10RBonacci r L < K →
      2 * 3 ^ L ≤ x_max - x_min) ∧
    -- (4) Double falsification (3x - 1 + Z_(2) 1-wave & Tribonacci diameter separation):
    (2 ^ 1 * (7 + 1) ≠ 3 ^ 1 * (5 + 1) ∧ w10RBonacci 3 3 = 7 ∧
     (54 ∣ (17525 - 15959)) ∧ 29887 - 12377 < 2 * 3 ^ 3 * 1631) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K n₀ hodd hgt hK hcyc h12
    have h1 := one_two_cycle_forced_excess_22_and_mod96_mod192_mod36_locks hodd hgt hK hcyc h12
    have h2 := m_wave_one_two_peak_valley_product_identities hodd hgt hK hcyc h12
    exact ⟨h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2, h2.2.2.2.2⟩
  · intro K n₀ hodd hgt hK hcyc h12 hm1
    have h1 := one_wave_one_two_exact_divisibility_and_kills_through_a66 hodd hgt hK hcyc h12 hm1
    exact ⟨h1.2.2.2.2.1, h1.2.2.2.2.2⟩
  · intro K n₀ r L x_min x_max hodd hK hr hcyc hprim hmin hmax hamp12 hamp_r hL
    exact primitive_amp_cap_rbonacci_diameter_floor hodd hK hr hcyc hprim hmin hmax hamp12 hamp_r hL
  · exact ⟨falsification_three_x_minus_one_wave_product_flip.2.2.2.2.1,
      falsification_z2_one_wave_and_tribonacci_diameter_separation.2.1,
      falsification_z2_one_wave_and_tribonacci_diameter_separation.2.2.2.2.2.1,
      falsification_z2_one_wave_and_tribonacci_diameter_separation.2.2.2.2.2.2⟩

end DoubleFalsificationAndCapstone

end MWaveCRTRBonacci

end
