module

public import Collatz.FiveAndSevenXOneTwoAndThreeCycles
public import Collatz.UnboundedThreeOddStepThousandAndDirectHundredZeroPNT
public import Collatz.UnboundedFourToEightCyclesAndTwoHundredToThreeFiftyZeroPNT
public import Collatz.UnboundedUpToTenThousandAndDirectSixtyCyclesZeroPNT
public import Collatz.UnboundedNineToTwelveAndTwoHundredOddStepDirectZeroPNT

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Unbounded `C.K = 13..15`, Deep Direct-Return (`5x±1 ≤ 400`, `7x±1 ≤ 250`, `13..19x±1 ≤ 60`), & `C.K = 3, 4` to `125,001` (ZERO PNT)

This standalone module formalizes pure-`ℕ` unbounded & direct-return cycle eliminations strictly within standard Lean foundations (`{propext, Classical.choice, Quot.sound}`), ZERO Baker, ZERO Rhin, ZERO Route-C, ZERO `N₀`-sieve, default heartbeats, and targeted `Mathlib` imports:

1. **§1 — Complete Unbounded `C.K = 13..15` Elementary Closures (`[EO2] + [EP2] + [ER2]`, ZERO PNT)**:
   - `unbounded_thirteen_odd_step_5_to_51_complete` & `unbounded_thirteen_odd_step_axbMCycle_5_to_51`:
     ZERO `SyrOddCycleAny a b 13` across ALL `48` signs `[5..51]` (`max B_min = 63` at `11x + 1`);
     every `AxbMCycle a b m` (`C.K = 13`) collapses strictly to `{1}` (`5-, 7+, 9-, 15+, 17-, 31+, 33-`).
   - `unbounded_k7_5_to_61_empty`, `unbounded_fourteen_odd_step_5_to_61_complete`, &
     `unbounded_fourteen_odd_step_axbMCycle_5_to_61`:
     ZERO `SyrOddCycleAny a b 7` and ZERO `SyrOddCycleAny a b 14` across ALL `58` signs `[5..61]`
     (`max B_min = 119` at `39x + 1`); every `AxbMCycle` (`C.K = 14`) collapses strictly to `{1}` or `5+: {1, 3}`.
   - `unbounded_fifteen_odd_step_5_to_41_complete` & `unbounded_fifteen_odd_step_axbMCycle_5_to_41`:
     ZERO `SyrOddCycleAny a b 15` across ALL `38` signs `[5..41]` (`max B_min = 29` at `7x - 1`);
     every `AxbMCycle` (`C.K = 15`) collapses strictly to `{1}` or `5+: {13, 33, 83}, {17, 43, 27}`.

2. **§2 — Deep Direct-Return Elementary Completions (`1 ≤ C.K ≤ 400` / `250` / `60`)**:
   - `five_x_pm_one_le_400_complete`: extends `[1..200]` to `1 ≤ C.K ≤ 400` (`5x + 1` peak `B = 31,271` at `k = 351` -> ONLY `{1, 3}, {13, 33, 83}, {17, 43, 27}`; `5x - 1` peak `B = 28,050` at `k = 292` -> ONLY `{1}`).
   - `seven_x_pm_one_le_250_complete`: extends `[1..150]` to `1 ≤ C.K ≤ 250` (`7x + 1` peak `B = 9,315` at `k = 244` -> ONLY `{1}`; `7x - 1` peak `B = 13,321` at `k = 218` -> `False`).
   - `thirteen_to_nineteen_le_60_complete`: across `a ∈ {13, 15, 17, 19}` and BOTH signs `b ∈ {±1}` (`1 ≤ C.K ≤ 60`, `[EL2]`): ONLY `15x + 1 {1}` (`B = 1,118`) and `17x - 1 {1}` (`B = 169`), all other `6` sign-cases `False`!

3. **§3 — Extended Unbounded `C.K = 3, 4` Across `[30,003..125,001]` (`95,000` Signs) & Complete `[3..125,001]` Closure**:
   - `unbounded_three_odd_step_30003_to_125001_complete` & `unbounded_four_odd_step_30003_to_125001_complete`:
     ZERO primitive `3`-cycles or `4`-cycles across ALL `95,000` sign-cases `[30,003..125,001]`; every `AxbMCycle` (`C.K ∈ {3, 4}`) collapses strictly to `{1}` at `32767+, 32769-, 65535+, 65537-`.
   - Joined end-to-end with committed `[3..30,001]` closures in `unbounded_three_odd_step_3_to_125001_complete`,
     `unbounded_three_odd_step_axbMCycle_3_to_125001`, `unbounded_four_odd_step_3_to_125001_complete`, and
     `unbounded_four_odd_step_axbMCycle_3_to_125001` (`62,500` odd moduli = `125,000` sign-cases `[3..125,001]`).

4. **§4 — Master Capstone**:
   - `unbounded_thirteen_to_fifteen_and_four_hundred_direct_master`.
-/

@[expose] public section

namespace UnboundedThirteenToFifteenAndFourHundredDirectZeroPNT

open FiveAndSevenXOneTwoAndThreeCycles
open UnboundedNineToTwelveAndTwoHundredOddStepDirectZeroPNT

/-!
## §0. Raw `ℕ`-Primitive `1024`-Bit Barrier & Multi-Tier Direct-Return Engine
-/

section RawKernelEngine

/-- Raw `ℕ`-primitive odd-part stripping with explicit fuel (kernel-fast). -/
def oddPartR : ℕ → ℕ → ℕ
  | 0, n => n
  | Nat.succ fuel, n =>
    match Nat.beq (Nat.mod n 2) 0 with
    | true => oddPartR fuel (Nat.div n 2)
    | false => n

/-- Raw `ℕ`-primitive Syracuse step `n ↦ (a * n ± 1) / 2^{v₂(a*n ± 1)}`. -/
def syrStepR (a : ℕ) (isPlus : Bool) (n : ℕ) : ℕ :=
  let an := Nat.mul a n
  let y := match isPlus with | true => Nat.add an 1 | false => Nat.sub an 1
  oddPartR (Nat.add an 1) y

private lemma oddPartR_eq : ∀ fuel n : ℕ, oddPartR fuel n = oddPartFuel fuel n
  | 0, _ => rfl
  | Nat.succ fuel, n => by
    unfold oddPartR oddPartFuel
    by_cases h : n % 2 = 0
    · have hb : Nat.beq (Nat.mod n 2) 0 = true := Nat.beq_eq.mpr h
      simp only [hb, h, ↓reduceIte]
      exact oddPartR_eq fuel (n / 2)
    · have hb : Nat.beq (Nat.mod n 2) 0 = false := by
        cases hc : Nat.beq (Nat.mod n 2) 0 with
        | false => rfl
        | true => exact absurd (Nat.beq_eq.mp hc) h
      simp only [hb, h, ↓reduceIte]

theorem syrStepR_eq (a : ℕ) (isPlus : Bool) (n : ℕ) :
    syrStepR a isPlus n = syrStepFast a isPlus n := by
  unfold syrStepR syrStepFast
  rw [oddPartR_eq]
  cases isPlus <;> rfl

private lemma xSeqAny_step_r {a k : ℕ} {b : ℤ} (c : SyrOddCycleAny a b k) (r : ℕ) :
    (a : ℤ) * (xSeqAny c r : ℤ) + b = ((2 ^ vSeqAny c r * xSeqAny c (r + 1) : ℕ) : ℤ) := by
  let idx : Fin k := ⟨r % k, Nat.mod_lt _ c.hk⟩
  have hnext : nextIdx c.hk idx = ⟨(r + 1) % k, Nat.mod_lt _ c.hk⟩ := by
    ext; exact Nat.mod_add_mod r k 1
  have h := c.hstep idx
  dsimp [xSeqAny, vSeqAny] at *
  rwa [hnext] at h

private lemma xSeqAny_plus_lower_r {a k : ℕ} (ha : 1 ≤ a) (c : SyrOddCycleAny a 1 k) :
    ∀ r : ℕ, 1 ≤ r → a ^ r * xSeqAny c 0 < 2 ^ sSumAny c r * xSeqAny c r := by
  intro r hr
  induction r with
  | zero => omega
  | succ r ih =>
    have hs : sSumAny c (r + 1) = sSumAny c r + vSeqAny c r := Finset.sum_range_succ _ _
    have hstep_nat : a * xSeqAny c r + 1 = 2 ^ vSeqAny c r * xSeqAny c (r + 1) := by
      exact_mod_cast xSeqAny_step_r c r
    rcases eq_or_lt_of_le (Nat.zero_le r) with h0 | hr1
    · obtain rfl : r = 0 := h0.symm
      simp only [sSumAny, Finset.range_one, Finset.sum_singleton, zero_add, pow_one] at hstep_nat ⊢
      omega
    · have ih' := ih hr1
      calc a ^ (r + 1) * xSeqAny c 0 = a * (a ^ r * xSeqAny c 0) := by rw [pow_succ']; ring
        _ < a * (2 ^ sSumAny c r * xSeqAny c r) := Nat.mul_lt_mul_of_pos_left ih' ha
        _ = 2 ^ sSumAny c r * (a * xSeqAny c r) := by ring
        _ < 2 ^ sSumAny c r * (a * xSeqAny c r + 1) :=
          Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (pow_pos (by decide) _)
        _ = 2 ^ sSumAny c r * (2 ^ vSeqAny c r * xSeqAny c (r + 1)) := by rw [hstep_nat]
        _ = 2 ^ sSumAny c (r + 1) * xSeqAny c (r + 1) := by rw [hs, pow_add]; ring

private lemma xSeqAny_plus_upper_r {a k B : ℕ} (c : SyrOddCycleAny a 1 k) (hB : ∀ i, B ≤ c.x i) :
    ∀ r : ℕ, 2 ^ sSumAny c r * B ^ r * xSeqAny c r ≤ (a * B + 1) ^ r * xSeqAny c 0 := by
  intro r
  induction r with
  | zero => simp [sSumAny]
  | succ r ih =>
    have hs : sSumAny c (r + 1) = sSumAny c r + vSeqAny c r := Finset.sum_range_succ _ _
    have hstep_nat : a * xSeqAny c r + 1 = 2 ^ vSeqAny c r * xSeqAny c (r + 1) := by
      exact_mod_cast xSeqAny_step_r c r
    have hBr : B ≤ xSeqAny c r := hB _
    have hlin : B * (2 ^ vSeqAny c r * xSeqAny c (r + 1)) ≤ (a * B + 1) * xSeqAny c r := by
      calc B * (2 ^ vSeqAny c r * xSeqAny c (r + 1)) = B * (a * xSeqAny c r + 1) := by rw [hstep_nat]
        _ = a * B * xSeqAny c r + B := by ring
        _ ≤ a * B * xSeqAny c r + xSeqAny c r := by omega
        _ = (a * B + 1) * xSeqAny c r := by ring
    calc 2 ^ sSumAny c (r + 1) * B ^ (r + 1) * xSeqAny c (r + 1)
        = (2 ^ sSumAny c r * B ^ r) * (B * (2 ^ vSeqAny c r * xSeqAny c (r + 1))) := by
          rw [hs, pow_add, pow_succ']; ring
      _ ≤ (2 ^ sSumAny c r * B ^ r) * ((a * B + 1) * xSeqAny c r) := by gcongr
      _ = (a * B + 1) * (2 ^ sSumAny c r * B ^ r * xSeqAny c r) := by ring
      _ ≤ (a * B + 1) * ((a * B + 1) ^ r * xSeqAny c 0) := by gcongr
      _ = (a * B + 1) ^ (r + 1) * xSeqAny c 0 := by rw [pow_succ']; ring

private lemma xSeqAny_minus_upper_r {a k : ℕ} (ha : 1 ≤ a) (c : SyrOddCycleAny a (-1) k) :
    ∀ r : ℕ, 1 ≤ r → 2 ^ sSumAny c r * xSeqAny c r < a ^ r * xSeqAny c 0 := by
  intro r hr
  induction r with
  | zero => omega
  | succ r ih =>
    have hs : sSumAny c (r + 1) = sSumAny c r + vSeqAny c r := Finset.sum_range_succ _ _
    have hxpos : 1 ≤ xSeqAny c r := c.hx_pos _
    have hge1 : 1 ≤ a * xSeqAny c r := by nlinarith
    have hstep_nat : 2 ^ vSeqAny c r * xSeqAny c (r + 1) + 1 = a * xSeqAny c r := by
      have h := xSeqAny_step_r c r
      omega
    rcases eq_or_lt_of_le (Nat.zero_le r) with h0 | hr1
    · obtain rfl : r = 0 := h0.symm
      simp only [sSumAny, Finset.range_one, Finset.sum_singleton, zero_add, pow_one] at hstep_nat ⊢
      omega
    · have ih' := ih hr1
      calc 2 ^ sSumAny c (r + 1) * xSeqAny c (r + 1)
          = 2 ^ sSumAny c r * (2 ^ vSeqAny c r * xSeqAny c (r + 1)) := by rw [hs, pow_add]; ring
        _ < 2 ^ sSumAny c r * (a * xSeqAny c r) := by
          apply Nat.mul_lt_mul_of_pos_left _ (pow_pos (by decide) _)
          omega
        _ = a * (2 ^ sSumAny c r * xSeqAny c r) := by ring
        _ < a * (a ^ r * xSeqAny c 0) := Nat.mul_lt_mul_of_pos_left ih' ha
        _ = a ^ (r + 1) * xSeqAny c 0 := by rw [pow_succ']; ring

private lemma xSeqAny_minus_lower_r {a k B : ℕ} (ha : 1 ≤ a) (_hB_pos : 1 ≤ B)
    (c : SyrOddCycleAny a (-1) k) (hB : ∀ i, B ≤ c.x i) :
    ∀ r : ℕ, (a * B - 1) ^ r * xSeqAny c 0 ≤ 2 ^ sSumAny c r * B ^ r * xSeqAny c r := by
  intro r
  induction r with
  | zero => simp [sSumAny]
  | succ r ih =>
    have hs : sSumAny c (r + 1) = sSumAny c r + vSeqAny c r := Finset.sum_range_succ _ _
    have hxpos : 1 ≤ xSeqAny c r := c.hx_pos _
    have hge1 : 1 ≤ a * xSeqAny c r := by nlinarith
    have hstep_nat : 2 ^ vSeqAny c r * xSeqAny c (r + 1) + 1 = a * xSeqAny c r := by
      have h := xSeqAny_step_r c r
      omega
    have hBr : B ≤ xSeqAny c r := hB _
    have haB1 : 1 ≤ a * B := by nlinarith
    have hsub_le : (a * B - 1) * xSeqAny c r ≤ B * (2 ^ vSeqAny c r * xSeqAny c (r + 1)) := by
      have hL : (a * B - 1) * xSeqAny c r + xSeqAny c r = a * B * xSeqAny c r := by
        zify [haB1]; ring
      have hR : B * (2 ^ vSeqAny c r * xSeqAny c (r + 1)) + B = a * B * xSeqAny c r := by
        calc B * (2 ^ vSeqAny c r * xSeqAny c (r + 1)) + B
            = B * (2 ^ vSeqAny c r * xSeqAny c (r + 1) + 1) := by ring
          _ = B * (a * xSeqAny c r) := by rw [hstep_nat]
          _ = a * B * xSeqAny c r := by ring
      omega
    calc (a * B - 1) ^ (r + 1) * xSeqAny c 0
        = (a * B - 1) * ((a * B - 1) ^ r * xSeqAny c 0) := by rw [pow_succ']; ring
      _ ≤ (a * B - 1) * (2 ^ sSumAny c r * B ^ r * xSeqAny c r) := by gcongr
      _ = 2 ^ sSumAny c r * B ^ r * ((a * B - 1) * xSeqAny c r) := by ring
      _ ≤ 2 ^ sSumAny c r * B ^ r * (B * (2 ^ vSeqAny c r * xSeqAny c (r + 1))) := by gcongr
      _ = 2 ^ sSumAny c (r + 1) * B ^ (r + 1) * xSeqAny c (r + 1) := by
          rw [hs, pow_add, pow_succ']; ring

/-- Raw binary exponentiation `a^k` in `O(log₂ k)` steps. -/
def fastPowR (a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 1
  | Nat.succ fuel, k =>
    let h := fastPowR a fuel (Nat.div k 2)
    match Nat.beq (Nat.mod k 2) 0 with
    | true => Nat.mul h h
    | false => Nat.mul a (Nat.mul h h)

private lemma fastPowR_eq (a : ℕ) :
    ∀ fuel k : ℕ, k < 2 ^ fuel → fastPowR a fuel k = a ^ k := by
  intro fuel
  induction fuel with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0; simp [fastPowR]
  | succ fuel ih =>
    intro k hk
    cases k with
    | zero => simp [fastPowR]
    | succ k' =>
      have hk_div : (k' + 1) / 2 < 2 ^ fuel := by rw [pow_succ'] at hk; omega
      have ih' := ih ((k' + 1) / 2) hk_div
      simp only [fastPowR]
      change (match Nat.beq ((k' + 1) % 2) 0 with
        | true => fastPowR a fuel ((k' + 1) / 2) * fastPowR a fuel ((k' + 1) / 2)
        | false => a * (fastPowR a fuel ((k' + 1) / 2) * fastPowR a fuel ((k' + 1) / 2))) = a ^ (k' + 1)
      rw [ih']
      by_cases he : (k' + 1) % 2 = 0
      · have hb : Nat.beq ((k' + 1) % 2) 0 = true := Nat.beq_eq.mpr he
        simp only [hb]
        rw [← pow_add, show (k' + 1) / 2 + (k' + 1) / 2 = k' + 1 by omega]
      · have hb : Nat.beq ((k' + 1) % 2) 0 = false := by
          cases hc : Nat.beq ((k' + 1) % 2) 0 with
          | false => rfl
          | true => exact absurd (Nat.beq_eq.mp hc) he
        simp only [hb]
        rw [← pow_add, ← pow_succ', show (k' + 1) / 2 + (k' + 1) / 2 + 1 = k' + 1 by omega]

/-- Raw `2^16`-step jumper for `ceilLog2` up to `2^1024`. -/
def ceilLog2Jump16R (N : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, K, p2 => (K, p2)
  | Nat.succ fuel, K, p2 =>
    let nextP := Nat.mul p2 65536
    match Nat.ble nextP N with
    | false => (K, p2)
    | true => ceilLog2Jump16R N fuel (Nat.add K 16) nextP

/-- Raw `2`-step finish for `ceil(log₂(N + 1))`. -/
def ceilLog2PairAuxR (N : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, K, p2 => (K, p2)
  | Nat.succ fuel, K, p2 =>
    match Nat.ble p2 N with
    | false => (K, p2)
    | true => ceilLog2PairAuxR N fuel (Nat.add K 1) (Nat.mul p2 2)

/-- Raw `1024`-bit `ceil(log₂(N + 1))` returning `(K, 2^K)` for `1 ≤ N < ((2 ^ 256) ^ 2) ^ 2`. -/
def ceilLog2Fast1024 (N : ℕ) : ℕ × ℕ :=
  let mid := ceilLog2Jump16R N 64 0 1
  ceilLog2PairAuxR N 17 mid.1 mid.2

private lemma ceilLog2PairAuxR_spec (N : ℕ) (hN : 1 ≤ N) :
    ∀ fuel K p2, p2 = 2 ^ K → N < p2 * 2 ^ fuel → (K = 0 ∨ p2 / 2 ≤ N) →
      let res := ceilLog2PairAuxR N fuel K p2
      res.2 = 2 ^ res.1 ∧ N < res.2 ∧ (1 ≤ res.1 ∧ 2 ^ (res.1 - 1) ≤ N) := by
  intro fuel
  induction fuel with
  | zero =>
    intro K p2 hp2 hlt hlow
    unfold ceilLog2PairAuxR
    simp only [pow_zero, mul_one] at hlt
    have hK1 : 1 ≤ K := by
      by_contra h0
      have hK0 : K = 0 := by omega
      rw [hK0, pow_zero] at hp2; omega
    refine ⟨hp2, hlt, hK1, ?_⟩
    rcases hlow with h0 | hle
    · omega
    · have hp_div : p2 / 2 = 2 ^ (K - 1) := by
        obtain ⟨K', hK'⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
        rw [hp2, hK', pow_succ]
        exact Nat.mul_div_left (2 ^ K') (by decide)
      rwa [← hp_div]
  | succ fuel ih =>
    intro K p2 hp2 hlt hlow
    unfold ceilLog2PairAuxR
    by_cases hltp : N < p2
    · have hb : Nat.ble p2 N = false := by
        cases hc : Nat.ble p2 N with
        | false => rfl
        | true => exact absurd (Nat.le_of_ble_eq_true hc) (by omega)
      change (let r := match Nat.ble p2 N with | false => (K, p2) | true => ceilLog2PairAuxR N fuel (K + 1) (p2 * 2); r.2 = 2 ^ r.1 ∧ N < r.2 ∧ 1 ≤ r.1 ∧ 2 ^ (r.1 - 1) ≤ N)
      rw [hb]
      have hK1 : 1 ≤ K := by
        by_contra h0
        have hK0 : K = 0 := by omega
        rw [hK0, pow_zero] at hp2; omega
      refine ⟨hp2, hltp, hK1, ?_⟩
      rcases hlow with h0 | hle
      · omega
      · have hp_div : p2 / 2 = 2 ^ (K - 1) := by
          obtain ⟨K', hK'⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
          rw [hp2, hK', pow_succ]
          exact Nat.mul_div_left (2 ^ K') (by decide)
        rwa [← hp_div]
    · have hle : p2 ≤ N := by omega
      have hb : Nat.ble p2 N = true := Nat.ble_eq_true_of_le hle
      change (let r := match Nat.ble p2 N with | false => (K, p2) | true => ceilLog2PairAuxR N fuel (K + 1) (p2 * 2); r.2 = 2 ^ r.1 ∧ N < r.2 ∧ 1 ≤ r.1 ∧ 2 ^ (r.1 - 1) ≤ N)
      rw [hb]
      have hp2' : p2 * 2 = 2 ^ (K + 1) := by rw [hp2, pow_succ]
      have hlt' : N < (p2 * 2) * 2 ^ fuel := by
        rw [pow_succ'] at hlt
        calc N < p2 * (2 * 2 ^ fuel) := hlt
          _ = (p2 * 2) * 2 ^ fuel := by ring
      have hlow' : K + 1 = 0 ∨ (p2 * 2) / 2 ≤ N := by
        right; rw [Nat.mul_div_left p2 (by decide)]; omega
      exact ih (K + 1) (p2 * 2) hp2' hlt' hlow'

private lemma ceilLog2Jump16R_spec (N : ℕ) :
    ∀ fuel K p2 : ℕ, p2 = 2 ^ K → N < p2 * (2 ^ 16) ^ fuel → (K = 0 ∨ p2 ≤ N) →
      let mid := ceilLog2Jump16R N fuel K p2
      mid.2 = 2 ^ mid.1 ∧ N < mid.2 * 65536 ∧ (mid.1 = 0 ∨ mid.2 ≤ N) := by
  intro fuel
  induction fuel with
  | zero =>
    intro K p2 hp2 hlt hlow
    unfold ceilLog2Jump16R
    simp only [pow_zero, mul_one] at hlt
    refine ⟨hp2, lt_of_lt_of_le hlt (Nat.le_mul_of_pos_right p2 (by decide)), hlow⟩
  | succ fuel ih =>
    intro K p2 hp2 hlt hlow
    unfold ceilLog2Jump16R
    by_cases hltp : N < p2 * 65536
    · have hb : Nat.ble (p2 * 65536) N = false := by
        cases hc : Nat.ble (p2 * 65536) N with
        | false => rfl
        | true => exact absurd (Nat.le_of_ble_eq_true hc) (by omega)
      change (let m := match Nat.ble (p2 * 65536) N with | false => (K, p2) | true => ceilLog2Jump16R N fuel (K + 16) (p2 * 65536); m.2 = 2 ^ m.1 ∧ N < m.2 * 65536 ∧ (m.1 = 0 ∨ m.2 ≤ N))
      rw [hb]
      exact ⟨hp2, hltp, hlow⟩
    · have hle : p2 * 65536 ≤ N := by omega
      have hb : Nat.ble (p2 * 65536) N = true := Nat.ble_eq_true_of_le hle
      change (let m := match Nat.ble (p2 * 65536) N with | false => (K, p2) | true => ceilLog2Jump16R N fuel (K + 16) (p2 * 65536); m.2 = 2 ^ m.1 ∧ N < m.2 * 65536 ∧ (m.1 = 0 ∨ m.2 ≤ N))
      rw [hb]
      have h65536 : (65536 : ℕ) = 2 ^ 16 := by decide
      have hp2' : p2 * 65536 = 2 ^ (K + 16) := by rw [hp2, h65536, ← pow_add]
      have hlt' : N < (p2 * 65536) * (2 ^ 16) ^ fuel := by
        calc N < p2 * (2 ^ 16) ^ (fuel + 1) := hlt
          _ = p2 * (2 ^ 16 * (2 ^ 16) ^ fuel) := by rw [pow_succ']
          _ = (p2 * 65536) * (2 ^ 16) ^ fuel := by rw [← h65536]; ring
      exact ih (K + 16) (p2 * 65536) hp2' hlt' (Or.inr hle)

private lemma ceilLog2Fast1024_spec {N : ℕ} (hN1 : 1 ≤ N) (hN2 : N < ((2 ^ 256) ^ 2) ^ 2) :
    let res := ceilLog2Fast1024 N
    res.2 = 2 ^ res.1 ∧ N < res.2 ∧ (1 ≤ res.1 ∧ 2 ^ (res.1 - 1) ≤ N) := by
  have hpow_eq : (((2 : ℕ) ^ 256) ^ 2) ^ 2 = (2 ^ 16) ^ 64 := by
    have h256 : (2 : ℕ) ^ 256 = (2 ^ 16) ^ 16 := by rw [← pow_mul]
    calc (((2 : ℕ) ^ 256) ^ 2) ^ 2 = (((2 ^ 16) ^ 16) ^ 2) ^ 2 := by rw [h256]
      _ = ((2 ^ 16) ^ 32) ^ 2 := by rw [← pow_mul (2 ^ 16) 16 2]
      _ = (2 ^ 16) ^ 64 := by rw [← pow_mul (2 ^ 16) 32 2]
  have hN2' : N < 1 * (2 ^ 16) ^ 64 := by rw [one_mul, ← hpow_eq]; exact hN2
  have hmid := ceilLog2Jump16R_spec N 64 0 1 (pow_zero 2).symm hN2' (Or.inl rfl)
  dsimp only at hmid
  rcases hmid with ⟨hp2, hlt, hlow⟩
  have hlow2 : (ceilLog2Jump16R N 64 0 1).1 = 0 ∨ (ceilLog2Jump16R N 64 0 1).2 / 2 ≤ N := by
    rcases hlow with h0 | hle
    · exact Or.inl h0
    · exact Or.inr (le_trans (Nat.div_le_self _ 2) hle)
  have hlt17 : N < (ceilLog2Jump16R N 64 0 1).2 * 2 ^ 17 := by
    have hpow : (65536 : ℕ) ≤ 2 ^ 17 := by decide
    exact lt_of_lt_of_le hlt (Nat.mul_le_mul_left _ hpow)
  exact ceilLog2PairAuxR_spec N hN1 17 _ _ hp2 hlt17 hlow2

/-- Raw pure-`ℕ` barrier check supporting exponents `k < 1024` and `a^k < 2^1024`. -/
def checkBmin1024 (a : ℕ) (isPlus : Bool) (B k : ℕ) : Bool :=
  let pa := fastPowR a 10 k
  let res := ceilLog2Fast1024 pa
  match isPlus with
  | true =>
    Nat.ble (Nat.add (fastPowR (Nat.add (Nat.mul a B) 1) 10 k) 1)
      (Nat.mul res.2 (fastPowR B 10 k))
  | false =>
    Nat.ble (Nat.add (Nat.mul (Nat.div res.2 2) (fastPowR B 10 k)) 1)
      (fastPowR (Nat.sub (Nat.mul a B) 1) 10 k)

theorem syrOddCycleAny_min_lt_1024 {a B k : ℕ} {b : ℤ}
    (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1) (hB : 1 ≤ B) (hk1 : 1 ≤ k)
    (hk10 : k < 2 ^ 10) (hpa : a ^ k < ((2 ^ 256) ^ 2) ^ 2)
    (hchk : checkBmin1024 a (decide (b = 1)) B k = true)
    (c : SyrOddCycleAny a b k) : ∃ i₀ : Fin k, c.x i₀ < B := by
  by_contra hnone
  have hge : ∀ i : Fin k, B ≤ c.x i := fun i => by by_contra hc; exact hnone ⟨i, by omega⟩
  have ha1 : 1 ≤ a := by omega
  have hpa1 : 1 ≤ a ^ k := Nat.one_le_pow k a ha1
  have hfast : fastPowR a 10 k = a ^ k := fastPowR_eq a 10 k hk10
  have hBpow : fastPowR B 10 k = B ^ k := fastPowR_eq B 10 k hk10
  have hP : fastPowR (Nat.add (Nat.mul a B) 1) 10 k = (a * B + 1) ^ k := fastPowR_eq (a * B + 1) 10 k hk10
  have hM : fastPowR (Nat.sub (Nat.mul a B) 1) 10 k = (a * B - 1) ^ k := fastPowR_eq (a * B - 1) 10 k hk10
  have hf := ceilLog2Fast1024_spec hpa1 hpa
  have hxk : xSeqAny c k = xSeqAny c 0 := by dsimp [xSeqAny]; congr 1; ext; exact Nat.mod_self k
  have hx0_pos : 1 ≤ xSeqAny c 0 := c.hx_pos _
  let S := sSumAny c k
  unfold checkBmin1024 at hchk
  dsimp only at hchk
  rw [hfast, hBpow, hP, hM] at hchk
  rcases hb with rfl | rfl
  · simp only [decide_true] at hchk
    have hlt_chk : (a * B + 1) ^ k < (ceilLog2Fast1024 (a ^ k)).2 * B ^ k := by
      have hle := Nat.le_of_ble_eq_true hchk
      change (a * B + 1) ^ k + 1 ≤ (ceilLog2Fast1024 (a ^ k)).2 * B ^ k at hle
      omega
    have hlow := xSeqAny_plus_lower_r ha1 c k hk1
    have hup := xSeqAny_plus_upper_r c hge k
    rw [hxk] at hlow hup
    have haS : a ^ k < 2 ^ S := Nat.lt_of_mul_lt_mul_right hlow
    have hB_le : 2 ^ S * B ^ k ≤ (a * B + 1) ^ k := Nat.le_of_mul_le_mul_right hup hx0_pos
    have hK_le_S : (ceilLog2Fast1024 (a ^ k)).1 ≤ S := by
      by_contra hlt_SK
      have hS_le : S ≤ (ceilLog2Fast1024 (a ^ k)).1 - 1 := by omega
      have hpow_le : 2 ^ S ≤ 2 ^ ((ceilLog2Fast1024 (a ^ k)).1 - 1) :=
        Nat.pow_le_pow_right (by decide) hS_le
      omega
    have hpow_le2 : (ceilLog2Fast1024 (a ^ k)).2 ≤ 2 ^ S := by
      rw [hf.1]; exact Nat.pow_le_pow_right (by decide) hK_le_S
    have hmul_le : (ceilLog2Fast1024 (a ^ k)).2 * B ^ k ≤ (a * B + 1) ^ k :=
      le_trans (Nat.mul_le_mul_right (B ^ k) hpow_le2) hB_le
    omega
  · have hdec : decide ((-1 : ℤ) = 1) = false := by decide
    simp only [hdec] at hchk
    have hlt_chk : ((ceilLog2Fast1024 (a ^ k)).2 / 2) * B ^ k < (a * B - 1) ^ k := by
      have hle := Nat.le_of_ble_eq_true hchk
      change ((ceilLog2Fast1024 (a ^ k)).2 / 2) * B ^ k + 1 ≤ (a * B - 1) ^ k at hle
      omega
    have hup := xSeqAny_minus_upper_r ha1 c k hk1
    have hlow := xSeqAny_minus_lower_r ha1 hB c hge k
    rw [hxk] at hup hlow
    have hSa : 2 ^ S < a ^ k := Nat.lt_of_mul_lt_mul_right hup
    have hB_le : (a * B - 1) ^ k ≤ 2 ^ S * B ^ k := Nat.le_of_mul_le_mul_right hlow hx0_pos
    have hS_le : S ≤ (ceilLog2Fast1024 (a ^ k)).1 - 1 := by
      by_contra hgt
      have hK_le : (ceilLog2Fast1024 (a ^ k)).1 ≤ S := by omega
      have hpow_ge : 2 ^ (ceilLog2Fast1024 (a ^ k)).1 ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) hK_le
      rw [← hf.1] at hpow_ge
      omega
    have hdiv_eq : (ceilLog2Fast1024 (a ^ k)).2 / 2 = 2 ^ ((ceilLog2Fast1024 (a ^ k)).1 - 1) := by
      obtain ⟨K', hK'⟩ : ∃ K', (ceilLog2Fast1024 (a ^ k)).1 = K' + 1 :=
        ⟨(ceilLog2Fast1024 (a ^ k)).1 - 1, by omega⟩
      rw [hf.1, hK', pow_succ]
      exact Nat.mul_div_left (2 ^ K') (by decide)
    have hpow_le2 : 2 ^ S ≤ (ceilLog2Fast1024 (a ^ k)).2 / 2 := by
      rw [hdiv_eq]; exact Nat.pow_le_pow_right (by decide) hS_le
    have hmul_le : (a * B - 1) ^ k ≤ ((ceilLog2Fast1024 (a ^ k)).2 / 2) * B ^ k :=
      le_trans hB_le (Nat.mul_le_mul_right (B ^ k) hpow_le2)
    omega

/-- Raw binary-tree conjunction `∀ i < 2 ^ d, p (base + i) = true`. -/
def allTreeR (p : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, base => p base
  | Nat.succ d, base => allTreeR p d base && allTreeR p d (Nat.add base (fastPowR 2 5 d))

theorem allTreeR_sound (p : ℕ → Bool) :
    ∀ d base : ℕ, d < 32 → allTreeR p d base = true → ∀ i : ℕ, i < 2 ^ d → p (base + i) = true := by
  intro d
  induction d with
  | zero =>
    intro base _ hchk i hi
    have hi0 : i = 0 := by omega
    subst hi0; simpa [allTreeR] using hchk
  | succ d ih =>
    intro base hd hchk i hi
    unfold allTreeR at hchk
    simp only [Bool.and_eq_true] at hchk
    have hd_lt : d < 2 ^ 5 := by omega
    have hpow : fastPowR 2 5 d = 2 ^ d := fastPowR_eq 2 5 d hd_lt
    by_cases hlt : i < 2 ^ d
    · exact ih base (by omega) hchk.1 i hlt
    · have hi2 : i - 2 ^ d < 2 ^ d := by rw [pow_succ'] at hi; omega
      have hrec := ih (Nat.add base (fastPowR 2 5 d)) (by omega) hchk.2 (i - 2 ^ d) hi2
      rw [show Nat.add base (fastPowR 2 5 d) + (i - 2 ^ d) = base + i by
        change base + fastPowR 2 5 d + (i - 2 ^ d) = base + i; rw [hpow]; omega] at hrec
      exact hrec

/-- Raw direct-return bounded chunk checker (`0` = passed, `1` = failed, `cur + 2` = continue). -/
def directChunkR (a : ℕ) (isPlus : Bool) (x₀ : ℕ) (allowFlag : Bool) : ℕ → ℕ → ℕ
  | 0, cur => Nat.add cur 2
  | Nat.succ rem, cur =>
    match Nat.beq cur x₀ with
    | true => match allowFlag with | true => 0 | false => 1
    | false =>
      match Nat.ble x₀ cur with
      | false => 0
      | true => directChunkR a isPlus x₀ allowFlag rem (syrStepR a isPlus cur)

/-- Raw macro-blocked direct-return checker executing `bl` chunks of `cs` steps each. -/
def directMacroR (a : ℕ) (isPlus : Bool) (x₀ : ℕ) (allowFlag : Bool) (cs : ℕ) :
    ℕ → ℕ → Bool
  | 0, _ => true
  | Nat.succ bl, cur =>
    match directChunkR a isPlus x₀ allowFlag cs cur with
    | 0 => true
    | 1 => false
    | nxt => directMacroR a isPlus x₀ allowFlag cs bl (Nat.sub nxt 2)

private lemma syrOddCycleAny_rotate_min_r {a k : ℕ} {b : ℤ} (c : SyrOddCycleAny a b k) :
    ∃ (i₀ : Fin k) (c' : SyrOddCycleAny a b k),
      c'.x ⟨0, c'.hk⟩ = c.x i₀ ∧
      (∀ j : Fin k, c.x i₀ ≤ c.x j) ∧
      (∀ r : Fin k, r.1 ≠ 0 → c'.x ⟨0, c'.hk⟩ < c'.x r) := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, c.hk⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi0_min⟩ := Finset.exists_min_image Finset.univ c.x hne
  have hi0_all : ∀ j : Fin k, c.x i₀ ≤ c.x j := fun j => hi0_min j (Finset.mem_univ j)
  let x' : Fin k → ℕ := fun r => c.x (shiftIdx c.hk i₀ r.1)
  let v' : Fin k → ℕ := fun r => c.v (shiftIdx c.hk i₀ r.1)
  have hshift_inj : Function.Injective (fun r : Fin k => shiftIdx c.hk i₀ r.1) :=
    (shiftIdx_bijective c.hk i₀).injective
  let c' : SyrOddCycleAny a b k :=
    { hk := c.hk
      x := x'
      v := v'
      hx_pos := fun r => c.hx_pos _
      hx_odd := fun r => c.hx_odd _
      hx_inj := c.hx_inj.comp hshift_inj
      hv_pos := fun r => c.hv_pos _
      hstep := fun r => by
        have hnext : shiftIdx c.hk i₀ (nextIdx c.hk r).1 =
            nextIdx c.hk (shiftIdx c.hk i₀ r.1) := by
          ext; dsimp [shiftIdx, nextIdx]; rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
        dsimp [x', v']
        rw [hnext]
        exact c.hstep _ }
  have hx0_eq : c'.x ⟨0, c'.hk⟩ = c.x i₀ := by dsimp [c', x']; rw [shiftIdx_zero]
  have hmin_lt : ∀ r : Fin k, r.1 ≠ 0 → c'.x ⟨0, c'.hk⟩ < c'.x r := by
    intro r hr0
    have h0r : (⟨0, c.hk⟩ : Fin k) ≠ r := fun h => hr0 (congrArg Fin.val h).symm
    have hne_x : c'.x ⟨0, c'.hk⟩ ≠ c'.x r := fun h => h0r (c'.hx_inj h)
    have hle : c'.x ⟨0, c'.hk⟩ ≤ c'.x r := by rw [hx0_eq]; exact hi0_all _
    omega
  exact ⟨i₀, c', hx0_eq, hi0_all, hmin_lt⟩

private lemma directChunkR_of_false {a k : ℕ} {b : ℤ}
    (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1)
    (c : SyrOddCycleAny a b k)
    (hmin : ∀ r : Fin k, r.1 ≠ 0 → c.x ⟨0, c.hk⟩ < c.x r) :
    let x₀ := c.x ⟨0, c.hk⟩
    ∀ steps idx : ℕ, 1 ≤ idx → idx ≤ k →
      directChunkR a (decide (b = 1)) x₀ false steps (xSeqAny c idx) =
        if k < idx + steps then 1 else xSeqAny c (idx + steps) + 2 := by
  intro x₀
  have hcur : ∀ r : ℕ, (syrStepR a (decide (b = 1)))^[r] x₀ = xSeqAny c r := by
    intro r
    induction r with
    | zero => simp [xSeqAny, x₀]
    | succ r ih =>
      rw [Function.iterate_succ_apply', ih, syrStepR_eq]
      have hstep := syrOddCycleAny_step_syrStepFast ha hb c ⟨r % k, Nat.mod_lt _ c.hk⟩
      dsimp [xSeqAny] at hstep ⊢
      have hnext : nextIdx c.hk ⟨r % k, Nat.mod_lt _ c.hk⟩ =
          ⟨(r + 1) % k, Nat.mod_lt _ c.hk⟩ := by
        ext; exact Nat.mod_add_mod r k 1
      rwa [hnext] at hstep
  intro steps
  induction steps with
  | zero =>
    intro idx _ hik
    unfold directChunkR
    rw [Nat.add_zero]
    split_ifs with h
    · omega
    · rfl
  | succ steps ih =>
    intro idx h1 hik
    unfold directChunkR
    by_cases heq : idx + steps < k
    · have hidx_lt : idx < k := by omega
      have hne0 : (⟨idx % k, Nat.mod_lt _ c.hk⟩ : Fin k).1 ≠ 0 := by
        change idx % k ≠ 0; rw [Nat.mod_eq_of_lt hidx_lt]; omega
      have hgt : x₀ < xSeqAny c idx := hmin _ hne0
      have hbeq : Nat.beq (xSeqAny c idx) x₀ = false := by
        cases hc : Nat.beq (xSeqAny c idx) x₀ with
        | false => rfl
        | true => have h := Nat.beq_eq.mp hc; omega
      have hble : Nat.ble x₀ (xSeqAny c idx) = true := Nat.ble_eq_true_of_le (by omega)
      change (match Nat.beq (xSeqAny c idx) x₀ with
        | true => 1
        | false => match Nat.ble x₀ (xSeqAny c idx) with
          | false => 0
          | true => directChunkR a (decide (b = 1)) x₀ false steps (syrStepR a (decide (b = 1)) (xSeqAny c idx))) =
          if k < idx + (steps + 1) then 1 else xSeqAny c (idx + (steps + 1)) + 2
      rw [hbeq, hble]
      have hnext : syrStepR a (decide (b = 1)) (xSeqAny c idx) = xSeqAny c (idx + 1) := by
        calc syrStepR a (decide (b = 1)) (xSeqAny c idx)
            = syrStepR a (decide (b = 1)) ((syrStepR a (decide (b = 1)))^[idx] x₀) := by rw [hcur idx]
          _ = (syrStepR a (decide (b = 1)))^[idx + 1] x₀ := (Function.iterate_succ_apply' _ _ _).symm
          _ = xSeqAny c (idx + 1) := hcur (idx + 1)
      rw [hnext, ih (idx + 1) (by omega) (by omega)]
      simp only [show idx + 1 + steps = idx + (steps + 1) by omega]
    · by_cases hit : idx = k
      · have hxk : xSeqAny c idx = x₀ := by
          rw [hit]; dsimp [xSeqAny, x₀]; congr 1; ext; exact Nat.mod_self k
        have hbeq : Nat.beq (xSeqAny c idx) x₀ = true := Nat.beq_eq.mpr hxk
        have hklt : k < idx + (steps + 1) := by omega
        change (match Nat.beq (xSeqAny c idx) x₀ with
          | true => 1
          | false => match Nat.ble x₀ (xSeqAny c idx) with
            | false => 0
            | true => directChunkR a (decide (b = 1)) x₀ false steps (syrStepR a (decide (b = 1)) (xSeqAny c idx))) =
            if k < idx + (steps + 1) then 1 else xSeqAny c (idx + (steps + 1)) + 2
        rw [hbeq]; simp [hklt]
      · have hidx_lt : idx < k := by omega
        have hne0 : (⟨idx % k, Nat.mod_lt _ c.hk⟩ : Fin k).1 ≠ 0 := by
          change idx % k ≠ 0; rw [Nat.mod_eq_of_lt hidx_lt]; omega
        have hgt : x₀ < xSeqAny c idx := hmin _ hne0
        have hbeq : Nat.beq (xSeqAny c idx) x₀ = false := by
          cases hc : Nat.beq (xSeqAny c idx) x₀ with
          | false => rfl
          | true => have h := Nat.beq_eq.mp hc; omega
        have hble : Nat.ble x₀ (xSeqAny c idx) = true := Nat.ble_eq_true_of_le (by omega)
        change (match Nat.beq (xSeqAny c idx) x₀ with
          | true => 1
          | false => match Nat.ble x₀ (xSeqAny c idx) with
            | false => 0
            | true => directChunkR a (decide (b = 1)) x₀ false steps (syrStepR a (decide (b = 1)) (xSeqAny c idx))) =
            if k < idx + (steps + 1) then 1 else xSeqAny c (idx + (steps + 1)) + 2
        rw [hbeq, hble]
        have hnext : syrStepR a (decide (b = 1)) (xSeqAny c idx) = xSeqAny c (idx + 1) := by
          calc syrStepR a (decide (b = 1)) (xSeqAny c idx)
              = syrStepR a (decide (b = 1)) ((syrStepR a (decide (b = 1)))^[idx] x₀) := by rw [hcur idx]
            _ = (syrStepR a (decide (b = 1)))^[idx + 1] x₀ := (Function.iterate_succ_apply' _ _ _).symm
            _ = xSeqAny c (idx + 1) := hcur (idx + 1)
        rw [hnext, ih (idx + 1) (by omega) (by omega)]
        have h1lt : k < idx + 1 + steps := by omega
        have h2lt : k < idx + (steps + 1) := by omega
        simp [h1lt, h2lt]

theorem directMacroR_sound {a k cs bl : ℕ} {b : ℤ} {allowed : List ℕ}
    (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1)
    (hc1 : 1 ≤ cs) (hk1 : 1 ≤ k) (hk_le : k ≤ cs * bl)
    (c : SyrOddCycleAny a b k)
    (hmin : ∀ r : Fin k, r.1 ≠ 0 → c.x ⟨0, c.hk⟩ < c.x r)
    (hok : directMacroR a (decide (b = 1)) (c.x ⟨0, c.hk⟩)
      (allowed.contains (c.x ⟨0, c.hk⟩)) cs bl
      (syrStepR a (decide (b = 1)) (c.x ⟨0, c.hk⟩)) = true) :
    c.x ⟨0, c.hk⟩ ∈ allowed := by
  by_contra hnot
  have hflag : allowed.contains (c.x ⟨0, c.hk⟩) = false := by
    cases hc : allowed.contains (c.x ⟨0, c.hk⟩) with
    | false => rfl
    | true => exact absurd (List.contains_iff_mem.mp hc) hnot
  rw [hflag] at hok
  have hs1 : syrStepR a (decide (b = 1)) (c.x ⟨0, c.hk⟩) = xSeqAny c 1 := by
    rw [syrStepR_eq]
    have hstep := syrOddCycleAny_step_syrStepFast ha hb c ⟨0, c.hk⟩
    have hnext : nextIdx c.hk ⟨0, c.hk⟩ = ⟨1 % k, Nat.mod_lt 1 c.hk⟩ := by
      ext; dsimp [nextIdx]
    rw [hnext] at hstep
    simpa [xSeqAny] using hstep
  have hwalk : ∀ bl' idx : ℕ, 1 ≤ idx → idx ≤ k → k < idx + cs * bl' →
      directMacroR a (decide (b = 1)) (c.x ⟨0, c.hk⟩) false cs bl' (xSeqAny c idx) = false := by
    intro bl'
    induction bl' with
    | zero => intro idx _ hik hlt; omega
    | succ bl' ih =>
      intro idx hi1 hik hlt
      unfold directMacroR
      have hres := directChunkR_of_false ha hb c hmin cs idx hi1 hik
      rw [hres]
      by_cases hhit : k < idx + cs
      · simp [hhit]
      · simp only [hhit, ↓reduceIte]
        have hidx2 : idx + cs ≤ k := by omega
        have hlt2 : k < (idx + cs) + cs * bl' := by rw [Nat.mul_succ] at hlt; omega
        have hrec := ih (idx + cs) (by omega) hidx2 hlt2
        simpa [Nat.add_sub_cancel] using hrec
  have hk_lt : k < 1 + cs * bl := by omega
  have hfalse := hwalk bl 1 (le_refl 1) hk1 hk_lt
  rw [hs1] at hok
  rw [hok] at hfalse
  exact absurd hfalse (by decide)

/-- Raw exact-`k` walker eliminating sub-cycles (`step < k, cur ≤ x₀ -> true`) for fixed-`k` censuses. -/
def walkExactKR (a : ℕ) (isPlus : Bool) (x₀ k : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | Nat.succ rem, step, cur =>
    match Nat.ble (Nat.add step 1) k with
    | true =>
      match Nat.ble cur x₀ with
      | true => true
      | false => walkExactKR a isPlus x₀ k rem (Nat.add step 1) (syrStepR a isPlus cur)
    | false =>
      match Nat.beq cur x₀ with
      | true => false
      | false => true

private lemma walkExactKR_sound {a k : ℕ} {b : ℤ}
    (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1) (c : SyrOddCycleAny a b k)
    (hmin : ∀ r : Fin k, r.1 ≠ 0 → c.x ⟨0, c.hk⟩ < c.x r) :
    let x₀ := c.x ⟨0, c.hk⟩
    ∀ rem step : ℕ, 1 ≤ step → step ≤ k → rem = k + 1 - step →
      walkExactKR a (decide (b = 1)) x₀ k rem step
        ((syrStepR a (decide (b = 1)))^[step] x₀) = true →
      False := by
  intro x₀ rem
  have horb : ∀ r : ℕ, (syrStepR a (decide (b = 1)))^[r] x₀ = xSeqAny c r := by
    intro r
    induction r with
    | zero => simp [xSeqAny, x₀]
    | succ r ih =>
      rw [Function.iterate_succ_apply', ih, syrStepR_eq]
      have hstep := syrOddCycleAny_step_syrStepFast ha hb c ⟨r % k, Nat.mod_lt _ c.hk⟩
      dsimp [xSeqAny] at hstep ⊢
      have hnext : nextIdx c.hk ⟨r % k, Nat.mod_lt _ c.hk⟩ =
          ⟨(r + 1) % k, Nat.mod_lt _ c.hk⟩ := by
        ext; exact Nat.mod_add_mod r k 1
      rwa [hnext] at hstep
  induction rem with
  | zero => intro step _ hle hrem _; omega
  | succ rem ih =>
    intro step hs1 hsk hrem hok
    unfold walkExactKR at hok
    by_cases hlt : step < k
    · have hble1 : Nat.ble (Nat.add step 1) k = true :=
        Nat.ble_eq_true_of_le (by change step + 1 ≤ k; omega)
      have hcur_gt : x₀ < (syrStepR a (decide (b = 1)))^[step] x₀ := by
        rw [horb step]
        dsimp [xSeqAny]
        have hm : step % k = step := Nat.mod_eq_of_lt hlt
        let idx : Fin k := ⟨step % k, Nat.mod_lt _ c.hk⟩
        have hne0 : idx.1 ≠ 0 := by dsimp [idx]; rw [hm]; omega
        exact hmin idx hne0
      have hble2 : Nat.ble ((syrStepR a (decide (b = 1)))^[step] x₀) x₀ = false := by
        cases hc : Nat.ble ((syrStepR a (decide (b = 1)))^[step] x₀) x₀ with
        | false => rfl
        | true => have h := Nat.le_of_ble_eq_true hc; omega
      change (match Nat.ble (Nat.add step 1) k with
        | true => match Nat.ble ((syrStepR a (decide (b = 1)))^[step] x₀) x₀ with
          | true => true
          | false => walkExactKR a (decide (b = 1)) x₀ k rem (Nat.add step 1)
              (syrStepR a (decide (b = 1)) ((syrStepR a (decide (b = 1)))^[step] x₀))
        | false => _) = true at hok
      rw [hble1, hble2] at hok
      dsimp only at hok
      rw [show Nat.add step 1 = step + 1 from rfl,
        ← Function.iterate_succ_apply' (syrStepR a (decide (b = 1))) step x₀] at hok
      exact ih (step + 1) (by omega) (by omega) (by omega) hok
    · have hstep_eq : step = k := by omega
      have hble1 : Nat.ble (Nat.add step 1) k = false := by
        cases hc : Nat.ble (Nat.add step 1) k with
        | false => rfl
        | true => have h := Nat.le_of_ble_eq_true hc; change step + 1 ≤ k at h; omega
      have hret : (syrStepR a (decide (b = 1)))^[step] x₀ = x₀ := by
        rw [hstep_eq, horb k]
        dsimp [xSeqAny, x₀]
        congr 1; ext; exact Nat.mod_self k
      have hbeq : Nat.beq ((syrStepR a (decide (b = 1)))^[step] x₀) x₀ = true :=
        Nat.beq_eq.mpr hret
      change (match Nat.ble (Nat.add step 1) k with
        | true => _
        | false => match Nat.beq ((syrStepR a (decide (b = 1)))^[step] x₀) x₀ with
          | true => false
          | false => true) = true at hok
      rw [hble1, hbeq] at hok
      dsimp only at hok
      exact Bool.noConfusion hok

/-- Raw binary-search witness finder for least `B` satisfying `checkBmin1024`. -/
def findBminBinR (a : ℕ) (isPlus : Bool) (k : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, hi => hi
  | Nat.succ fuel, lo, hi =>
    match Nat.ble hi (Nat.add lo 1) with
    | true => hi
    | false =>
      let mid := Nat.div (Nat.add lo hi) 2
      match checkBmin1024 a isPlus mid k with
      | true => findBminBinR a isPlus k fuel lo mid
      | false => findBminBinR a isPlus k fuel mid hi

/-- Self-certifying fixed-`k` empty per-sign checker using raw `ℕ` primitives. -/
def checkFixedKSignR (a : ℕ) (isPlus : Bool) (k dOdd : ℕ) : Bool :=
  match checkBmin1024 a isPlus 1 k with
  | true => true
  | false =>
    let B := findBminBinR a isPlus k 10 1 512
    Nat.ble 1 B && Nat.ble B (Nat.mul 2 (fastPowR 2 4 dOdd)) &&
      checkBmin1024 a isPlus B k &&
      allTreeR (fun i =>
        let x₀ := Nat.add (Nat.mul 2 i) 1
        match Nat.ble x₀ (Nat.sub B 1) with
        | true => walkExactKR a isPlus x₀ k k 1 (syrStepR a isPlus x₀)
        | false => true) dOdd 0

theorem checkFixedKSignR_empty_sound {a k dOdd : ℕ} {b : ℤ}
    (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1) (hk1 : 1 ≤ k) (hk10 : k < 2 ^ 10)
    (hdOdd : dOdd < 16) (hpa : a ^ k < ((2 ^ 256) ^ 2) ^ 2)
    (hchk : checkFixedKSignR a (decide (b = 1)) k dOdd = true)
    (c : SyrOddCycleAny a b k) : False := by
  unfold checkFixedKSignR at hchk
  cases h1 : checkBmin1024 a (decide (b = 1)) 1 k with
  | true =>
    obtain ⟨i_lt, hi_lt⟩ := syrOddCycleAny_min_lt_1024 ha hb (le_refl 1) hk1 hk10 hpa h1 c
    have hpos := c.hx_pos i_lt
    omega
  | false =>
    rw [h1] at hchk
    dsimp only at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨⟨hB1, hBcov⟩, hBmin⟩, htree⟩
    have hB1' : 1 ≤ findBminBinR a (decide (b = 1)) k 10 1 512 := Nat.le_of_ble_eq_true hB1
    have hd4 : dOdd < 2 ^ 4 := by omega
    have hpow4 : fastPowR 2 4 dOdd = 2 ^ dOdd := fastPowR_eq 2 4 dOdd hd4
    have hBcov' : findBminBinR a (decide (b = 1)) k 10 1 512 ≤ 2 * 2 ^ dOdd := by
      have h := Nat.le_of_ble_eq_true hBcov
      rwa [show Nat.mul 2 (fastPowR 2 4 dOdd) = 2 * 2 ^ dOdd by
        change 2 * fastPowR 2 4 dOdd = 2 * 2 ^ dOdd; rw [hpow4]] at h
    obtain ⟨i₀, c', hx0_eq, hi0_all, hmin_lt⟩ := syrOddCycleAny_rotate_min_r c
    obtain ⟨i_lt, hi_lt⟩ := syrOddCycleAny_min_lt_1024 ha hb hB1' hk1 hk10 hpa hBmin c
    have hx0_lt : c.x i₀ < findBminBinR a (decide (b = 1)) k 10 1 512 := lt_of_le_of_lt (hi0_all i_lt) hi_lt
    have hx0_odd : c.x i₀ % 2 = 1 := c.hx_odd i₀
    have hx0_ge1 : 1 ≤ c.x i₀ := c.hx_pos i₀
    let idx := (c.x i₀ - 1) / 2
    have hidx_lt : idx < 2 ^ dOdd := by omega
    have hleaf := allTreeR_sound _ dOdd 0 (by omega) htree idx hidx_lt
    have hx0_build : 2 * (0 + idx) + 1 = c.x i₀ := by omega
    change (let x₀ := 2 * (0 + idx) + 1
      match x₀.ble (findBminBinR a (decide (b = 1)) k 10 1 512 - 1) with
      | true => walkExactKR a (decide (b = 1)) x₀ k k 1 (syrStepR a (decide (b = 1)) x₀)
      | false => true) = true at hleaf
    dsimp only at hleaf
    rw [hx0_build] at hleaf
    have hble_lt : Nat.ble (c.x i₀) (findBminBinR a (decide (b = 1)) k 10 1 512 - 1) = true :=
      Nat.ble_eq_true_of_le (by omega)
    rw [hble_lt] at hleaf
    dsimp only at hleaf
    rw [← hx0_eq] at hleaf
    have h1eq : syrStepR a (decide (b = 1)) (c'.x ⟨0, c'.hk⟩) =
        (syrStepR a (decide (b = 1)))^[1] (c'.x ⟨0, c'.hk⟩) := by rw [Function.iterate_one]
    rw [h1eq] at hleaf
    exact walkExactKR_sound ha hb c' hmin_lt k 1 (le_refl 1) hk1 (by omega) hleaf

/-- Generic raw range-emptiness helper over `[a_lo..a_hi]`. -/
theorem empty_fixedKR_of_range (a_lo a_hi k dOdd : ℕ)
    (ha3 : 3 ≤ a_lo) (hpow : a_hi ^ k < ((2 ^ 256) ^ 2) ^ 2) (hk1 : 1 ≤ k) (hk10 : k < 2 ^ 10)
    (hdOdd : dOdd < 16)
    (hchk : ∀ a : ℕ, a_lo ≤ a → a ≤ a_hi → a % 2 = 1 →
      checkFixedKSignR a true k dOdd && checkFixedKSignR a false k dOdd = true) :
    ∀ a : ℕ, a_lo ≤ a → a ≤ a_hi → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b k → False := by
  have hd : decide ((-1 : ℤ) = 1) = false := by decide
  intro a ha_lo ha_hi ha_odd b hb c
  have hpa : a ^ k < ((2 ^ 256) ^ 2) ^ 2 := lt_of_le_of_lt (Nat.pow_le_pow_left ha_hi k) hpow
  have hpj := hchk a ha_lo ha_hi ha_odd
  simp only [Bool.and_eq_true] at hpj
  have hc_sign : checkFixedKSignR a (decide (b = 1)) k dOdd = true := by
    rcases hb with rfl | rfl
    · simpa using hpj.1
    · simpa [hd] using hpj.2
  exact checkFixedKSignR_empty_sound (by omega) hb hk1 hk10 hdOdd hpa hc_sign c

private lemma syrOddCycleAny_fixed1_eq_r {a k : ℕ} {b : ℤ} (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1)
    (h1 : syrStepFast a (decide (b = 1)) 1 = 1)
    (c : SyrOddCycleAny a b k) (i₀ : Fin k) (hx : c.x i₀ = 1) :
    k = 1 ∧ c.x i₀ = 1 := by
  have hper := syrOddCycleAny_period_eq_of_orbit (i₀ := i₀) ha hb c 1 (le_refl 1)
    (fun r hr1 hr2 => by omega) (by rw [Function.iterate_one, hx]; exact h1)
  exact ⟨hper.1, hx⟩

private lemma k2_pair_eq_r {x : Fin 2 → ℕ} (hk : 1 ≤ 2) (i₀ : Fin 2)
    {u v : ℕ} (h0 : x i₀ = u) (h1 : x (nextIdx hk i₀) = v) :
    x ⟨0, hk⟩ = u ∨ x ⟨0, hk⟩ = v := by
  fin_cases i₀
  · left; exact h0
  · right; have hn : nextIdx hk ⟨1, by decide⟩ = ⟨0, hk⟩ := by ext; simp [nextIdx]
    rw [hn] at h1; exact h1

private lemma k3_triple_eq_r {x : Fin 3 → ℕ} (hk : 0 < 3) (i₀ : Fin 3)
    {u v w : ℕ} (h0 : x i₀ = u) (h1 : x (nextIdx hk i₀) = v)
    (h2 : x (nextIdx hk (nextIdx hk i₀)) = w) :
    x ⟨0, hk⟩ = u ∨ x ⟨0, hk⟩ = v ∨ x ⟨0, hk⟩ = w := by
  fin_cases i₀
  · exact Or.inl h0
  · have hn2 : nextIdx hk (nextIdx hk ⟨1, by decide⟩) = ⟨0, hk⟩ := by ext; simp [nextIdx]
    rw [hn2] at h2; exact Or.inr (Or.inr h2)
  · have hn1 : nextIdx hk ⟨2, by decide⟩ = ⟨0, hk⟩ := by ext; simp [nextIdx]
    rw [hn1] at h1; exact Or.inr (Or.inl h1)

/-- Raw chunked odd-prefix checker for `B_lo ≤ x₀ < B_hi` (`2^dChunk` leaves starting at `baseLeaf`). -/
def checkOddPrefixRangeChunkR (a : ℕ) (isPlus : Bool) (cs bl B_lo B_hi : ℕ)
    (allowed : List ℕ) (dChunk baseLeaf : ℕ) : Bool :=
  allTreeR (fun i =>
    let x₀ := Nat.add (Nat.mul 2 i) 1
    match Nat.ble x₀ (Nat.sub B_hi 1) with
    | false => true
    | true =>
      match Nat.ble B_lo x₀ with
      | false => true
      | true =>
        let allow := allowed.contains x₀
        directMacroR a isPlus x₀ allow cs bl (syrStepR a isPlus x₀)) dChunk baseLeaf

private lemma checkOddPrefixRangeChunkR_sound {a cs bl B_lo B_hi : ℕ} {isPlus : Bool}
    {allowed : List ℕ} {dChunk baseLeaf : ℕ} (hd : dChunk < 32)
    (hchk : checkOddPrefixRangeChunkR a isPlus cs bl B_lo B_hi allowed dChunk baseLeaf = true) :
    ∀ idx : ℕ, baseLeaf ≤ idx → idx < baseLeaf + 2 ^ dChunk →
      B_lo ≤ 2 * idx + 1 → 2 * idx + 1 < B_hi →
      directMacroR a isPlus (2 * idx + 1) (allowed.contains (2 * idx + 1)) cs bl
        (syrStepR a isPlus (2 * idx + 1)) = true := by
  intro idx hlo hhi hBlo hBhi
  have hleaf := allTreeR_sound _ dChunk baseLeaf hd hchk (idx - baseLeaf) (by omega)
  have hidx_eq : 2 * (baseLeaf + (idx - baseLeaf)) + 1 = 2 * idx + 1 := by omega
  change (let x₀ := 2 * (baseLeaf + (idx - baseLeaf)) + 1
    match x₀.ble (B_hi - 1) with
    | false => true
    | true => match B_lo.ble x₀ with
      | false => true
      | true => directMacroR a isPlus x₀ (allowed.contains x₀) cs bl (syrStepR a isPlus x₀)) = true at hleaf
  dsimp only at hleaf
  rw [hidx_eq] at hleaf
  have h1 : Nat.ble (2 * idx + 1) (B_hi - 1) = true := Nat.ble_eq_true_of_le (by omega)
  have h2 : Nat.ble B_lo (2 * idx + 1) = true := Nat.ble_eq_true_of_le hBlo
  rw [h1, h2] at hleaf
  exact hleaf

/-- Raw `checkBmin1024` tree filter across `k ∈ [k_lo..k_hi]` excluding `excl` (`k_hi - k_lo < 256`). -/
def checkBminRangeFilteredR (a : ℕ) (isPlus : Bool) (B k_lo k_hi : ℕ) (excl : List ℕ) : Bool :=
  allTreeR (fun j =>
    let k := Nat.add k_lo j
    match Nat.ble k k_hi with
    | false => true
    | true =>
      match excl.contains k with
      | true => true
      | false => checkBmin1024 a isPlus B k) 8 0

/-- Complete outlier-split range theorem (normal band `[0..B_in)` + up to 2 guarded outlier tiers). -/
theorem checkDirectSplitExcl_sound
    {a k_lo k_hi B_in B1 B2 K1 K2 cs_lo bl_lo cs1 bl1 cs2 bl2 N_in N1_lo N1_hi N2_lo N2_hi k : ℕ}
    {b : ℤ} {allowed excl1 excl2 : List ℕ}
    (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1)
    (hBin1 : 1 ≤ B_in) (hcs_lo : 1 ≤ cs_lo)
    (hk_lo : k_lo ≤ k) (hk_hi : k ≤ k_hi) (hk_diff : k_hi - k_lo < 256)
    (hk1 : 1 ≤ k) (hk10 : k < 2 ^ 10) (hpa : a ^ k < ((2 ^ 256) ^ 2) ^ 2)
    (h_lo_cap : k_hi ≤ cs_lo * bl_lo) (h_in_cov : B_in ≤ 2 * N_in)
    (hB_in : checkBminRangeFilteredR a (decide (b = 1)) B_in k_lo k_hi (excl1 ++ excl2) = true)
    (hpre_lo : ∀ idx, idx < N_in → 2 * idx + 1 < B_in →
      directMacroR a (decide (b = 1)) (2 * idx + 1) (allowed.contains (2 * idx + 1)) cs_lo bl_lo
        (syrStepR a (decide (b = 1)) (2 * idx + 1)) = true)
    (h_tier1 : k ∈ excl1 → B_in ≤ B1 ∧ 1 ≤ cs1 ∧ K1 ≤ cs1 * bl1 ∧
      2 * N1_lo ≤ B_in ∧ B1 ≤ 2 * N1_hi ∧
      excl1.all (fun k' => Nat.ble k' K1 && checkBmin1024 a (decide (b = 1)) B1 k') = true ∧
      (∀ idx, N1_lo ≤ idx → idx < N1_hi → B_in ≤ 2 * idx + 1 → 2 * idx + 1 < B1 →
        directMacroR a (decide (b = 1)) (2 * idx + 1) ([].contains (2 * idx + 1)) cs1 bl1
          (syrStepR a (decide (b = 1)) (2 * idx + 1)) = true))
    (h_tier2 : k ∈ excl2 → B_in ≤ B2 ∧ 1 ≤ cs2 ∧ K2 ≤ cs2 * bl2 ∧
      2 * N2_lo ≤ B_in ∧ B2 ≤ 2 * N2_hi ∧
      excl2.all (fun k' => Nat.ble k' K2 && checkBmin1024 a (decide (b = 1)) B2 k') = true ∧
      (∀ idx, N2_lo ≤ idx → idx < N2_hi → B_in ≤ 2 * idx + 1 → 2 * idx + 1 < B2 →
        directMacroR a (decide (b = 1)) (2 * idx + 1) ([].contains (2 * idx + 1)) cs2 bl2
          (syrStepR a (decide (b = 1)) (2 * idx + 1)) = true))
    (c : SyrOddCycleAny a b k) :
    ∃ i₀ : Fin k, (∀ j : Fin k, c.x i₀ ≤ c.x j) ∧ c.x i₀ ∈ allowed := by
  obtain ⟨i₀, c', hx0_eq, hi0_all, hmin_lt⟩ := syrOddCycleAny_rotate_min_r c
  have hx0_odd : c.x i₀ % 2 = 1 := c.hx_odd i₀
  have hx0_ge1 : 1 ≤ c.x i₀ := c.hx_pos i₀
  let idx := (c.x i₀ - 1) / 2
  have hx0_build : 2 * idx + 1 = c.x i₀ := by omega
  by_cases hm1 : k ∈ excl1
  · obtain ⟨hB1_ge, hcs1, h1_cap, h1lo, h1hi, hE1, hpre_1⟩ := h_tier1 hm1
    rw [List.all_eq_true] at hE1
    have hspec := hE1 k hm1
    simp only [Bool.and_eq_true] at hspec
    have hk_le1 : k ≤ K1 := Nat.le_of_ble_eq_true hspec.1
    obtain ⟨i_lt, hi_lt⟩ := syrOddCycleAny_min_lt_1024 ha hb (le_trans hBin1 hB1_ge) hk1 hk10 hpa hspec.2 c
    have hx0_lt : c.x i₀ < B1 := lt_of_le_of_lt (hi0_all i_lt) hi_lt
    by_cases hlt_in : c.x i₀ < B_in
    · have hleaf := hpre_lo idx (by omega) (by omega)
      rw [hx0_build, ← hx0_eq] at hleaf
      have hmem := directMacroR_sound ha hb hcs_lo hk1 (le_trans hk_hi h_lo_cap) c' hmin_lt hleaf
      rw [hx0_eq] at hmem
      exact ⟨i₀, hi0_all, hmem⟩
    · have hleaf := hpre_1 idx (by omega) (by omega) (by omega) (by omega)
      rw [hx0_build, ← hx0_eq] at hleaf
      have hmem := directMacroR_sound ha hb hcs1 hk1 (le_trans hk_le1 h1_cap) c' hmin_lt hleaf
      cases hmem
  · by_cases hm2 : k ∈ excl2
    · obtain ⟨hB2_ge, hcs2, h2_cap, h2lo, h2hi, hE2, hpre_2⟩ := h_tier2 hm2
      rw [List.all_eq_true] at hE2
      have hspec := hE2 k hm2
      simp only [Bool.and_eq_true] at hspec
      have hk_le2 : k ≤ K2 := Nat.le_of_ble_eq_true hspec.1
      obtain ⟨i_lt, hi_lt⟩ := syrOddCycleAny_min_lt_1024 ha hb (le_trans hBin1 hB2_ge) hk1 hk10 hpa hspec.2 c
      have hx0_lt : c.x i₀ < B2 := lt_of_le_of_lt (hi0_all i_lt) hi_lt
      by_cases hlt_in : c.x i₀ < B_in
      · have hleaf := hpre_lo idx (by omega) (by omega)
        rw [hx0_build, ← hx0_eq] at hleaf
        have hmem := directMacroR_sound ha hb hcs_lo hk1 (le_trans hk_hi h_lo_cap) c' hmin_lt hleaf
        rw [hx0_eq] at hmem
        exact ⟨i₀, hi0_all, hmem⟩
      · have hleaf := hpre_2 idx (by omega) (by omega) (by omega) (by omega)
        rw [hx0_build, ← hx0_eq] at hleaf
        have hmem := directMacroR_sound ha hb hcs2 hk1 (le_trans hk_le2 h2_cap) c' hmin_lt hleaf
        cases hmem
    · have hj_lt : k - k_lo < 2 ^ 8 := by omega
      have hleaf := allTreeR_sound _ 8 0 (by decide) hB_in (k - k_lo) hj_lt
      have hk_eq : k_lo + (0 + (k - k_lo)) = k := by omega
      change (let k' := k_lo + (0 + (k - k_lo))
        match k'.ble k_hi with
        | false => true
        | true => match (excl1 ++ excl2).contains k' with
          | true => true
          | false => checkBmin1024 a (decide (b = 1)) B_in k') = true at hleaf
      dsimp only at hleaf
      rw [hk_eq] at hleaf
      have hble : Nat.ble k k_hi = true := Nat.ble_eq_true_of_le hk_hi
      have hnc : (excl1 ++ excl2).contains k = false := by
        cases hc : (excl1 ++ excl2).contains k with
        | false => rfl
        | true =>
          rcases List.mem_append.mp (List.contains_iff_mem.mp hc) with h | h
          · exact absurd h hm1
          · exact absurd h hm2
      rw [hble, hnc] at hleaf
      dsimp only at hleaf
      obtain ⟨i_lt, hi_lt⟩ := syrOddCycleAny_min_lt_1024 ha hb hBin1 hk1 hk10 hpa hleaf c
      have hx0_lt : c.x i₀ < B_in := lt_of_le_of_lt (hi0_all i_lt) hi_lt
      have hleaf_lo := hpre_lo idx (by omega) (by omega)
      rw [hx0_build, ← hx0_eq] at hleaf_lo
      have hmem := directMacroR_sound ha hb hcs_lo hk1 (le_trans hk_hi h_lo_cap) c' hmin_lt hleaf_lo
      rw [hx0_eq] at hmem
      exact ⟨i₀, hi0_all, hmem⟩

end RawKernelEngine


/-!
## §1. Complete Unbounded `C.K = 13..15` Elementary Closures (`[EO2] + [EP2] + [ER2]`, ZERO PNT)
-/

section UnboundedK13To15Closures

/-- Exact `k = 1` fixed-point `{1}` census across `5 ≤ a ≤ 61` (`7` `2^v ∓ 1` pairs). -/
theorem unbounded_k1_5_to_61_exact :
    ∀ a : ℕ, 5 ≤ a → a ≤ 61 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ c : SyrOddCycleAny a b 1,
        c.x ⟨0, c.hk⟩ = 1 ∧
        ((a = 5 ∧ b = -1) ∨ (a = 7 ∧ b = 1) ∨ (a = 9 ∧ b = -1) ∨
         (a = 15 ∧ b = 1) ∨ (a = 17 ∧ b = -1) ∨ (a = 31 ∧ b = 1) ∨
         (a = 33 ∧ b = -1)) := by
  intro a ha5 ha61 _ b hb c
  obtain ⟨hx1, heq⟩ := syrOddCycleAny_k1_min_one (by omega) hb c
  refine ⟨hx1, ?_⟩
  let v := c.v ⟨0, c.hk⟩
  change (a : ℤ) + b = ((2 ^ v : ℕ) : ℤ) at heq
  have hv_lt : v ≤ 5 := by
    by_contra hgt
    have hv6 : 6 ≤ v := by omega
    have hpow : (64 : ℕ) ≤ 2 ^ v := by
      have h6 : (2 : ℕ) ^ 6 = 64 := by decide
      rw [← h6]; exact Nat.pow_le_pow_right (by decide) hv6
    have hpowZ : (64 : ℤ) ≤ ((2 ^ v : ℕ) : ℤ) := by exact_mod_cast hpow
    omega
  rcases hb with rfl | rfl <;> (interval_cases v <;> norm_num at heq <;> omega)

def checkK13_5_51 (j : ℕ) : Bool :=
  let a := Nat.add (Nat.mul 2 j) 5
  match Nat.ble a 51 with
  | true => checkFixedKSignR a true 13 5 && checkFixedKSignR a false 13 5
  | false => true

def checkK7_5_61 (j : ℕ) : Bool :=
  let a := Nat.add (Nat.mul 2 j) 5
  match Nat.ble a 61 with
  | true => checkFixedKSignR a true 7 6 && checkFixedKSignR a false 7 6
  | false => true

def checkK14_5_61 (j : ℕ) : Bool :=
  let a := Nat.add (Nat.mul 2 j) 5
  match Nat.ble a 61 with
  | true => checkFixedKSignR a true 14 6 && checkFixedKSignR a false 14 6
  | false => true

def checkK15_5_41 (j : ℕ) : Bool :=
  let a := Nat.add (Nat.mul 2 j) 5
  match Nat.ble a 41 with
  | true => checkFixedKSignR a true 15 4 && checkFixedKSignR a false 15 4
  | false => true

private lemma k13_5_51_ok : allTreeR checkK13_5_51 5 0 = true := by decide
private lemma k7_5_61_ok : allTreeR checkK7_5_61 5 0 = true := by decide
private lemma k14_5_61_ok : allTreeR checkK14_5_61 5 0 = true := by decide
private lemma k15_5_41_ok : allTreeR checkK15_5_41 5 0 = true := by decide

/-- **Pillar 1a (`Unbounded C.K = 13 Across [5..51]`, `48` Sign-Cases, ZERO PNT, `[EO2]`)**:
Across ALL `24` odd moduli `5 ≤ a ≤ 51` (`max B_min = 63` at `11x + 1`), ZERO primitive `13`-odd-step cycles exist! -/
theorem unbounded_thirteen_odd_step_5_to_51_complete :
    ∀ a : ℕ, 5 ≤ a → a ≤ 51 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 13 → False := by
  have hpow : (51 : ℕ) ^ 13 < ((2 ^ 256) ^ 2) ^ 2 := by
    calc (51 : ℕ) ^ 13 < (2 ^ 6) ^ 13 := Nat.pow_lt_pow_left (by decide) (by decide)
      _ = 2 ^ 78 := by rw [← pow_mul]
      _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by decide)
      _ ≤ ((2 ^ 256) ^ 2) ^ 2 := by
        calc (2 : ℕ) ^ 256 ≤ (2 ^ 256) ^ 2 := Nat.le_self_pow (by decide) _
          _ ≤ ((2 ^ 256) ^ 2) ^ 2 := Nat.le_self_pow (by decide) _
  apply empty_fixedKR_of_range 5 51 13 5 (by decide) hpow (by decide) (by decide) (by decide)
  intro a ha5 ha51 ha_odd
  let j := (a - 5) / 2
  have hj_lt : j < 2 ^ 5 := by omega
  have ha_eq : 2 * j + 5 = a := by omega
  have hpj := allTreeR_sound checkK13_5_51 5 0 (by decide) k13_5_51_ok j hj_lt
  rw [Nat.zero_add] at hpj; dsimp [checkK13_5_51] at hpj; rw [ha_eq] at hpj
  have hble : Nat.ble a 51 = true := Nat.ble_eq_true_of_le ha51
  rwa [hble] at hpj

/-- Complete `AxbMCycle a b m` (`C.K = 13`) characterization across `[5..51]` (`13` is prime -> ONLY `{1}`!): -/
theorem unbounded_thirteen_odd_step_axbMCycle_5_to_51 :
    (∀ a, 5 ≤ a → a ≤ 51 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 13 →
      (∀ t, 0 < t → t < C.S → compIterPM a b t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) → False) ∧
    (∀ a, 5 ≤ a → a ≤ 51 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 13 →
      C.t ⟨0, C.hm⟩ = 1 ∧
      ((a = 5 ∧ b = -1) ∨ (a = 7 ∧ b = 1) ∨ (a = 9 ∧ b = -1) ∨
       (a = 15 ∧ b = 1) ∨ (a = 17 ∧ b = -1) ∨ (a = 31 ∧ b = 1) ∨
       (a = 33 ∧ b = -1))) := by
  refine ⟨?_, ?_⟩
  · intro a ha5 ha51 ha_odd b hb m C hK hmin
    obtain ⟨c, _⟩ := axbMCycle_to_syrOddCycleAny_of_minPeriod (by omega) ha_odd hb C hmin
    rw [hK] at c
    exact unbounded_thirteen_odd_step_5_to_51_complete a ha5 ha51 ha_odd b hb c
  · intro a ha5 ha51 ha_odd b hb m C hK
    obtain ⟨K_min, Q, hK1, _, hK_eq, hdvd, _, c, hc0⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by omega) ha_odd hb C
    rw [hK] at hK_eq hdvd
    have hK_le13 : K_min ≤ 13 := Nat.le_of_dvd (by decide) hdvd
    have hK_cases : K_min = 1 ∨ K_min = 13 := by
      interval_cases K_min <;> (first | exact Or.inl rfl | exact Or.inr rfl | omega)
    rcases hK_cases with rfl | rfl
    · obtain ⟨hx1, hab⟩ := unbounded_k1_5_to_61_exact a ha5 (by omega) ha_odd b hb c
      exact ⟨by rw [← hc0, hx1], hab⟩
    · exact False.elim (unbounded_thirteen_odd_step_5_to_51_complete a ha5 ha51 ha_odd b hb c)

/-- Empty `k = 7` census across `5 ≤ a ≤ 61` (`58` sign-cases, `max B_min = 119` at `39x + 1`). -/
theorem unbounded_k7_5_to_61_empty :
    ∀ a : ℕ, 5 ≤ a → a ≤ 61 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 7 → False := by
  have hpow : (61 : ℕ) ^ 7 < ((2 ^ 256) ^ 2) ^ 2 := by
    calc (61 : ℕ) ^ 7 < (2 ^ 6) ^ 7 := Nat.pow_lt_pow_left (by decide) (by decide)
      _ = 2 ^ 42 := by rw [← pow_mul]
      _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by decide)
      _ ≤ ((2 ^ 256) ^ 2) ^ 2 := by
        calc (2 : ℕ) ^ 256 ≤ (2 ^ 256) ^ 2 := Nat.le_self_pow (by decide) _
          _ ≤ ((2 ^ 256) ^ 2) ^ 2 := Nat.le_self_pow (by decide) _
  apply empty_fixedKR_of_range 5 61 7 6 (by decide) hpow (by decide) (by decide) (by decide)
  intro a ha5 ha61 ha_odd
  let j := (a - 5) / 2
  have hj_lt : j < 2 ^ 5 := by omega
  have ha_eq : 2 * j + 5 = a := by omega
  have hpj := allTreeR_sound checkK7_5_61 5 0 (by decide) k7_5_61_ok j hj_lt
  rw [Nat.zero_add] at hpj; dsimp [checkK7_5_61] at hpj; rw [ha_eq] at hpj
  have hble : Nat.ble a 61 = true := Nat.ble_eq_true_of_le ha61
  rwa [hble] at hpj

/-- **Pillar 1b (`Unbounded C.K = 14 Across [5..61]`, `58` Sign-Cases, ZERO PNT, `[EP2]`)**:
Across ALL `29` odd moduli `5 ≤ a ≤ 61` (`max B_min = 119` at `39x + 1`), ZERO primitive `14`-odd-step cycles exist! -/
theorem unbounded_fourteen_odd_step_5_to_61_complete :
    ∀ a : ℕ, 5 ≤ a → a ≤ 61 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 14 → False := by
  have hpow : (61 : ℕ) ^ 14 < ((2 ^ 256) ^ 2) ^ 2 := by
    calc (61 : ℕ) ^ 14 < (2 ^ 6) ^ 14 := Nat.pow_lt_pow_left (by decide) (by decide)
      _ = 2 ^ 84 := by rw [← pow_mul]
      _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by decide)
      _ ≤ ((2 ^ 256) ^ 2) ^ 2 := by
        calc (2 : ℕ) ^ 256 ≤ (2 ^ 256) ^ 2 := Nat.le_self_pow (by decide) _
          _ ≤ ((2 ^ 256) ^ 2) ^ 2 := Nat.le_self_pow (by decide) _
  apply empty_fixedKR_of_range 5 61 14 6 (by decide) hpow (by decide) (by decide) (by decide)
  intro a ha5 ha61 ha_odd
  let j := (a - 5) / 2
  have hj_lt : j < 2 ^ 5 := by omega
  have ha_eq : 2 * j + 5 = a := by omega
  have hpj := allTreeR_sound checkK14_5_61 5 0 (by decide) k14_5_61_ok j hj_lt
  rw [Nat.zero_add] at hpj; dsimp [checkK14_5_61] at hpj; rw [ha_eq] at hpj
  have hble : Nat.ble a 61 = true := Nat.ble_eq_true_of_le ha61
  rwa [hble] at hpj

/-- Complete `AxbMCycle a b m` (`C.K = 14`) characterization across `[5..61]`:
(1) Minimal-period `C.K = 14` `AxbMCycle`s vanish across ALL `58` sign-cases;
(2) ANY `C : AxbMCycle a b m` (`C.K = 14`, `5 ≤ a ≤ 61`) collapses strictly to `{1}` or `5+: {1, 3}`! -/
theorem unbounded_fourteen_odd_step_axbMCycle_5_to_61 :
    (∀ a, 5 ≤ a → a ≤ 61 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 14 →
      (∀ t, 0 < t → t < C.S → compIterPM a b t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) → False) ∧
    (∀ a, 5 ≤ a → a ≤ 61 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 14 →
      C.t ⟨0, C.hm⟩ = 1 ∨ (a = 5 ∧ b = 1 ∧ C.t ⟨0, C.hm⟩ = 3)) := by
  refine ⟨?_, ?_⟩
  · intro a ha5 ha61 ha_odd b hb m C hK hmin
    obtain ⟨c, _⟩ := axbMCycle_to_syrOddCycleAny_of_minPeriod (by omega) ha_odd hb C hmin
    rw [hK] at c
    exact unbounded_fourteen_odd_step_5_to_61_complete a ha5 ha61 ha_odd b hb c
  · intro a ha5 ha61 ha_odd b hb m C hK
    obtain ⟨K_min, Q, hK1, _, hK_eq, hdvd, _, c, hc0⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by omega) ha_odd hb C
    rw [hK] at hK_eq hdvd
    have hK_le14 : K_min ≤ 14 := Nat.le_of_dvd (by decide) hdvd
    have hK_cases : K_min = 1 ∨ K_min = 2 ∨ K_min = 7 ∨ K_min = 14 := by
      interval_cases K_min <;> (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
        exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl)) | omega)
    rcases hK_cases with rfl | rfl | rfl | rfl
    · left; rw [← hc0]; exact (syrOddCycleAny_k1_min_one (by omega) hb c).1
    · rcases unbounded_k2_5_to_501_complete a ha5 (by omega) ha_odd b hb c with
        ⟨rfl, rfl, i₀, h1, h3⟩ | ⟨rfl, _⟩
      · rcases k2_pair_eq_r c.hk i₀ h1 h3 with h | h
        · left; rw [← hc0, h]
        · right; exact ⟨rfl, rfl, by rw [← hc0, h]⟩
      · omega
    · exact False.elim (unbounded_k7_5_to_61_empty a ha5 ha61 ha_odd b hb c)
    · exact False.elim (unbounded_fourteen_odd_step_5_to_61_complete a ha5 ha61 ha_odd b hb c)

/-- **Pillar 1c (`Unbounded C.K = 15 Across [5..41]`, `38` Sign-Cases, ZERO PNT, `[ER2]`)**:
Across ALL `19` odd moduli `5 ≤ a ≤ 41` (`max B_min = 29` at `7x - 1`), ZERO primitive `15`-odd-step cycles exist! -/
theorem unbounded_fifteen_odd_step_5_to_41_complete :
    ∀ a : ℕ, 5 ≤ a → a ≤ 41 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 15 → False := by
  have hpow : (41 : ℕ) ^ 15 < ((2 ^ 256) ^ 2) ^ 2 := by
    calc (41 : ℕ) ^ 15 < (2 ^ 6) ^ 15 := Nat.pow_lt_pow_left (by decide) (by decide)
      _ = 2 ^ 90 := by rw [← pow_mul]
      _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by decide)
      _ ≤ ((2 ^ 256) ^ 2) ^ 2 := by
        calc (2 : ℕ) ^ 256 ≤ (2 ^ 256) ^ 2 := Nat.le_self_pow (by decide) _
          _ ≤ ((2 ^ 256) ^ 2) ^ 2 := Nat.le_self_pow (by decide) _
  apply empty_fixedKR_of_range 5 41 15 4 (by decide) hpow (by decide) (by decide) (by decide)
  intro a ha5 ha41 ha_odd
  let j := (a - 5) / 2
  have hj_lt : j < 2 ^ 5 := by omega
  have ha_eq : 2 * j + 5 = a := by omega
  have hpj := allTreeR_sound checkK15_5_41 5 0 (by decide) k15_5_41_ok j hj_lt
  rw [Nat.zero_add] at hpj; dsimp [checkK15_5_41] at hpj; rw [ha_eq] at hpj
  have hble : Nat.ble a 41 = true := Nat.ble_eq_true_of_le ha41
  rwa [hble] at hpj

/-- Complete `AxbMCycle a b m` (`C.K = 15`) characterization across `[5..41]`:
(1) Minimal-period `C.K = 15` `AxbMCycle`s vanish across ALL `38` sign-cases;
(2) ANY `C : AxbMCycle a b m` (`C.K = 15`, `5 ≤ a ≤ 41`) collapses strictly to `{1}` or
`5+: {13, 33, 83}, {17, 43, 27}`! -/
theorem unbounded_fifteen_odd_step_axbMCycle_5_to_41 :
    (∀ a, 5 ≤ a → a ≤ 41 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 15 →
      (∀ t, 0 < t → t < C.S → compIterPM a b t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) → False) ∧
    (∀ a, 5 ≤ a → a ≤ 41 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 15 →
      C.t ⟨0, C.hm⟩ = 1 ∨ (a = 5 ∧ b = 1 ∧ C.t ⟨0, C.hm⟩ ∈ [13, 33, 83, 17, 43, 27])) := by
  refine ⟨?_, ?_⟩
  · intro a ha5 ha41 ha_odd b hb m C hK hmin
    obtain ⟨c, _⟩ := axbMCycle_to_syrOddCycleAny_of_minPeriod (by omega) ha_odd hb C hmin
    rw [hK] at c
    exact unbounded_fifteen_odd_step_5_to_41_complete a ha5 ha41 ha_odd b hb c
  · intro a ha5 ha41 ha_odd b hb m C hK
    obtain ⟨K_min, Q, hK1, _, hK_eq, hdvd, _, c, hc0⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by omega) ha_odd hb C
    rw [hK] at hK_eq hdvd
    have hK_le15 : K_min ≤ 15 := Nat.le_of_dvd (by decide) hdvd
    have hK_cases : K_min = 1 ∨ K_min = 3 ∨ K_min = 5 ∨ K_min = 15 := by
      interval_cases K_min <;> (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
        exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl)) | omega)
    rcases hK_cases with rfl | rfl | rfl | rfl
    · left; rw [← hc0]; exact (syrOddCycleAny_k1_min_one (by omega) hb c).1
    · right
      rcases unbounded_k3_5_to_251_complete a ha5 (by omega) ha_odd b hb c with
        ⟨rfl, rfl, ⟨i₀, h13, h33, h83⟩ | ⟨i₀, h17, h43, h27⟩⟩
      · refine ⟨rfl, rfl, ?_⟩; rw [← hc0]
        rcases k3_triple_eq_r c.hk i₀ h13 h33 h83 with h | h | h <;> rw [h] <;> decide
      · refine ⟨rfl, rfl, ?_⟩; rw [← hc0]
        rcases k3_triple_eq_r c.hk i₀ h17 h43 h27 with h | h | h <;> rw [h] <;> decide
    · exact False.elim (unbounded_k5_5_to_501_empty a ha5 (by omega) ha_odd b hb c)
    · exact False.elim (unbounded_fifteen_odd_step_5_to_41_complete a ha5 ha41 ha_odd b hb c)

end UnboundedK13To15Closures


/-!
## §2. Deep Direct-Return Completions (`5x±1 ≤ 400`, `7x±1 ≤ 250`, & `13..19x±1 ≤ 60`, ZERO PNT)
-/

section DirectReturnFourHundredAndHigherA

private lemma d5p4_bin_ok : checkBminRangeFilteredR 5 true 2728 201 400 [205, 264, 323, 351, 382] = true := by decide
private lemma d5p4_e1_ok : ([205, 264, 323, 351] : List ℕ).all (fun k' => Nat.ble k' 354 && checkBmin1024 5 true 31271 k') = true := by decide
private lemma d5p4_e2_ok : ([382] : List ℕ).all (fun k' => Nat.ble k' 384 && checkBmin1024 5 true 4697 k') = true := by decide
private lemma d5p4_lo_c0 : checkOddPrefixRangeChunkR 5 true 50 8 0 2728 [1, 13, 17] 8 0 = true := by decide
private lemma d5p4_lo_c1 : checkOddPrefixRangeChunkR 5 true 50 8 0 2728 [1, 13, 17] 8 256 = true := by decide
private lemma d5p4_lo_c2 : checkOddPrefixRangeChunkR 5 true 50 8 0 2728 [1, 13, 17] 8 512 = true := by decide
private lemma d5p4_lo_c3 : checkOddPrefixRangeChunkR 5 true 50 8 0 2728 [1, 13, 17] 8 768 = true := by decide
private lemma d5p4_lo_c4 : checkOddPrefixRangeChunkR 5 true 50 8 0 2728 [1, 13, 17] 8 1024 = true := by decide
private lemma d5p4_lo_c5 : checkOddPrefixRangeChunkR 5 true 50 8 0 2728 [1, 13, 17] 8 1280 = true := by decide
private lemma d5p4_lo_all (m : ℕ) (hm : m < 6) :
    checkOddPrefixRangeChunkR 5 true 50 8 0 2728 [1, 13, 17] 8 (0 + 256 * m) = true := by
  match m with
  | 0 => exact d5p4_lo_c0
  | 1 => exact d5p4_lo_c1
  | 2 => exact d5p4_lo_c2
  | 3 => exact d5p4_lo_c3
  | 4 => exact d5p4_lo_c4
  | 5 => exact d5p4_lo_c5
  | _ + 6 => omega

private lemma d5p4_hi1_c0 : checkOddPrefixRangeChunkR 5 true 59 6 2728 31271 [] 8 1280 = true := by decide
private lemma d5p4_hi1_c1 : checkOddPrefixRangeChunkR 5 true 59 6 2728 31271 [] 8 1536 = true := by decide
private lemma d5p4_hi1_c2 : checkOddPrefixRangeChunkR 5 true 59 6 2728 31271 [] 8 1792 = true := by decide
private lemma d5p4_hi1_c3 : checkOddPrefixRangeChunkR 5 true 59 6 2728 31271 [] 8 2048 = true := by decide
private lemma d5p4_hi1_c4 : checkOddPrefixRangeChunkR 5 true 59 6 2728 31271 [] 8 2304 = true := by decide
private lemma d5p4_hi1_c5 : checkOddPrefixRangeChunkR 5 true 59 6 2728 31271 [] 8 2560 = true := by decide
private lemma d5p4_hi1_c6 : checkOddPrefixRangeChunkR 5 true 59 6 2728 31271 [] 8 2816 = true := by decide
private lemma d5p4_hi1_c7 : checkOddPrefixRangeChunkR 5 true 59 6 2728 31271 [] 8 3072 = true := by decide
private lemma d5p4_hi1_c8 : checkOddPrefixRangeChunkR 5 true 59 6 2728 31271 [] 8 3328 = true := by decide
private lemma d5p4_hi1_c9 : checkOddPrefixRangeChunkR 5 true 59 6 2728 31271 [] 8 3584 = true := by decide
private lemma d5p4_hi1_c10 : checkOddPrefixRangeChunkR 5 true 59 6 2728 31271 [] 8 3840 = true := by decide
private lemma d5p4_hi1_c11 : checkOddPrefixRangeChunkR 5 true 59 6 2728 31271 [] 8 4096 = true := by decide
private lemma d5p4_hi1_c12 : checkOddPrefixRangeChunkR 5 true 59 6 2728 31271 [] 8 4352 = true := by decide
private lemma d5p4_hi1_c13 : checkOddPrefixRangeChunkR 5 true 59 6 2728 31271 [] 8 4608 = true := by decide
private lemma d5p4_hi1_c14 : checkOddPrefixRangeChunkR 5 true 59 6 2728 31271 [] 8 4864 = true := by decide
private lemma d5p4_hi1_c15 : checkOddPrefixRangeChunkR 5 true 59 6 2728 31271 [] 8 5120 = true := by decide
private lemma d5p4_hi1_c16 : checkOddPrefixRangeChunkR 5 true 59 6 2728 31271 [] 8 5376 = true := by decide
private lemma d5p4_hi1_c17 : checkOddPrefixRangeChunkR 5 true 59 6 2728 31271 [] 8 5632 = true := by decide
private lemma d5p4_hi1_c18 : checkOddPrefixRangeChunkR 5 true 59 6 2728 31271 [] 8 5888 = true := by decide
private lemma d5p4_hi1_c19 : checkOddPrefixRangeChunkR 5 true 59 6 2728 31271 [] 8 6144 = true := by decide
private lemma d5p4_hi1_c20 : checkOddPrefixRangeChunkR 5 true 59 6 2728 31271 [] 8 6400 = true := by decide
private lemma d5p4_hi1_c21 : checkOddPrefixRangeChunkR 5 true 59 6 2728 31271 [] 8 6656 = true := by decide
private lemma d5p4_hi1_c22 : checkOddPrefixRangeChunkR 5 true 59 6 2728 31271 [] 8 6912 = true := by decide
private lemma d5p4_hi1_c23 : checkOddPrefixRangeChunkR 5 true 59 6 2728 31271 [] 8 7168 = true := by decide
private lemma d5p4_hi1_c24 : checkOddPrefixRangeChunkR 5 true 59 6 2728 31271 [] 8 7424 = true := by decide
private lemma d5p4_hi1_c25 : checkOddPrefixRangeChunkR 5 true 59 6 2728 31271 [] 8 7680 = true := by decide
private lemma d5p4_hi1_c26 : checkOddPrefixRangeChunkR 5 true 59 6 2728 31271 [] 8 7936 = true := by decide
private lemma d5p4_hi1_c27 : checkOddPrefixRangeChunkR 5 true 59 6 2728 31271 [] 8 8192 = true := by decide
private lemma d5p4_hi1_c28 : checkOddPrefixRangeChunkR 5 true 59 6 2728 31271 [] 8 8448 = true := by decide
private lemma d5p4_hi1_c29 : checkOddPrefixRangeChunkR 5 true 59 6 2728 31271 [] 8 8704 = true := by decide
private lemma d5p4_hi1_c30 : checkOddPrefixRangeChunkR 5 true 59 6 2728 31271 [] 8 8960 = true := by decide
private lemma d5p4_hi1_c31 : checkOddPrefixRangeChunkR 5 true 59 6 2728 31271 [] 8 9216 = true := by decide
private lemma d5p4_hi1_c32 : checkOddPrefixRangeChunkR 5 true 59 6 2728 31271 [] 8 9472 = true := by decide
private lemma d5p4_hi1_c33 : checkOddPrefixRangeChunkR 5 true 59 6 2728 31271 [] 8 9728 = true := by decide
private lemma d5p4_hi1_c34 : checkOddPrefixRangeChunkR 5 true 59 6 2728 31271 [] 8 9984 = true := by decide
private lemma d5p4_hi1_c35 : checkOddPrefixRangeChunkR 5 true 59 6 2728 31271 [] 8 10240 = true := by decide
private lemma d5p4_hi1_c36 : checkOddPrefixRangeChunkR 5 true 59 6 2728 31271 [] 8 10496 = true := by decide
private lemma d5p4_hi1_c37 : checkOddPrefixRangeChunkR 5 true 59 6 2728 31271 [] 8 10752 = true := by decide
private lemma d5p4_hi1_c38 : checkOddPrefixRangeChunkR 5 true 59 6 2728 31271 [] 8 11008 = true := by decide
private lemma d5p4_hi1_c39 : checkOddPrefixRangeChunkR 5 true 59 6 2728 31271 [] 8 11264 = true := by decide
private lemma d5p4_hi1_c40 : checkOddPrefixRangeChunkR 5 true 59 6 2728 31271 [] 8 11520 = true := by decide
private lemma d5p4_hi1_c41 : checkOddPrefixRangeChunkR 5 true 59 6 2728 31271 [] 8 11776 = true := by decide
private lemma d5p4_hi1_c42 : checkOddPrefixRangeChunkR 5 true 59 6 2728 31271 [] 8 12032 = true := by decide
private lemma d5p4_hi1_c43 : checkOddPrefixRangeChunkR 5 true 59 6 2728 31271 [] 8 12288 = true := by decide
private lemma d5p4_hi1_c44 : checkOddPrefixRangeChunkR 5 true 59 6 2728 31271 [] 8 12544 = true := by decide
private lemma d5p4_hi1_c45 : checkOddPrefixRangeChunkR 5 true 59 6 2728 31271 [] 8 12800 = true := by decide
private lemma d5p4_hi1_c46 : checkOddPrefixRangeChunkR 5 true 59 6 2728 31271 [] 8 13056 = true := by decide
private lemma d5p4_hi1_c47 : checkOddPrefixRangeChunkR 5 true 59 6 2728 31271 [] 8 13312 = true := by decide
private lemma d5p4_hi1_c48 : checkOddPrefixRangeChunkR 5 true 59 6 2728 31271 [] 8 13568 = true := by decide
private lemma d5p4_hi1_c49 : checkOddPrefixRangeChunkR 5 true 59 6 2728 31271 [] 8 13824 = true := by decide
private lemma d5p4_hi1_c50 : checkOddPrefixRangeChunkR 5 true 59 6 2728 31271 [] 8 14080 = true := by decide
private lemma d5p4_hi1_c51 : checkOddPrefixRangeChunkR 5 true 59 6 2728 31271 [] 8 14336 = true := by decide
private lemma d5p4_hi1_c52 : checkOddPrefixRangeChunkR 5 true 59 6 2728 31271 [] 8 14592 = true := by decide
private lemma d5p4_hi1_c53 : checkOddPrefixRangeChunkR 5 true 59 6 2728 31271 [] 8 14848 = true := by decide
private lemma d5p4_hi1_c54 : checkOddPrefixRangeChunkR 5 true 59 6 2728 31271 [] 8 15104 = true := by decide
private lemma d5p4_hi1_c55 : checkOddPrefixRangeChunkR 5 true 59 6 2728 31271 [] 8 15360 = true := by decide
private lemma d5p4_hi1_c56 : checkOddPrefixRangeChunkR 5 true 59 6 2728 31271 [] 8 15616 = true := by decide
private lemma d5p4_hi1_all (m : ℕ) (hm : m < 57) :
    checkOddPrefixRangeChunkR 5 true 59 6 2728 31271 [] 8 (1280 + 256 * m) = true := by
  match m with
  | 0 => exact d5p4_hi1_c0
  | 1 => exact d5p4_hi1_c1
  | 2 => exact d5p4_hi1_c2
  | 3 => exact d5p4_hi1_c3
  | 4 => exact d5p4_hi1_c4
  | 5 => exact d5p4_hi1_c5
  | 6 => exact d5p4_hi1_c6
  | 7 => exact d5p4_hi1_c7
  | 8 => exact d5p4_hi1_c8
  | 9 => exact d5p4_hi1_c9
  | 10 => exact d5p4_hi1_c10
  | 11 => exact d5p4_hi1_c11
  | 12 => exact d5p4_hi1_c12
  | 13 => exact d5p4_hi1_c13
  | 14 => exact d5p4_hi1_c14
  | 15 => exact d5p4_hi1_c15
  | 16 => exact d5p4_hi1_c16
  | 17 => exact d5p4_hi1_c17
  | 18 => exact d5p4_hi1_c18
  | 19 => exact d5p4_hi1_c19
  | 20 => exact d5p4_hi1_c20
  | 21 => exact d5p4_hi1_c21
  | 22 => exact d5p4_hi1_c22
  | 23 => exact d5p4_hi1_c23
  | 24 => exact d5p4_hi1_c24
  | 25 => exact d5p4_hi1_c25
  | 26 => exact d5p4_hi1_c26
  | 27 => exact d5p4_hi1_c27
  | 28 => exact d5p4_hi1_c28
  | 29 => exact d5p4_hi1_c29
  | 30 => exact d5p4_hi1_c30
  | 31 => exact d5p4_hi1_c31
  | 32 => exact d5p4_hi1_c32
  | 33 => exact d5p4_hi1_c33
  | 34 => exact d5p4_hi1_c34
  | 35 => exact d5p4_hi1_c35
  | 36 => exact d5p4_hi1_c36
  | 37 => exact d5p4_hi1_c37
  | 38 => exact d5p4_hi1_c38
  | 39 => exact d5p4_hi1_c39
  | 40 => exact d5p4_hi1_c40
  | 41 => exact d5p4_hi1_c41
  | 42 => exact d5p4_hi1_c42
  | 43 => exact d5p4_hi1_c43
  | 44 => exact d5p4_hi1_c44
  | 45 => exact d5p4_hi1_c45
  | 46 => exact d5p4_hi1_c46
  | 47 => exact d5p4_hi1_c47
  | 48 => exact d5p4_hi1_c48
  | 49 => exact d5p4_hi1_c49
  | 50 => exact d5p4_hi1_c50
  | 51 => exact d5p4_hi1_c51
  | 52 => exact d5p4_hi1_c52
  | 53 => exact d5p4_hi1_c53
  | 54 => exact d5p4_hi1_c54
  | 55 => exact d5p4_hi1_c55
  | 56 => exact d5p4_hi1_c56
  | _ + 57 => omega

private lemma d5p4_hi2_c0 : checkOddPrefixRangeChunkR 5 true 64 6 2728 4697 [] 8 1280 = true := by decide
private lemma d5p4_hi2_c1 : checkOddPrefixRangeChunkR 5 true 64 6 2728 4697 [] 8 1536 = true := by decide
private lemma d5p4_hi2_c2 : checkOddPrefixRangeChunkR 5 true 64 6 2728 4697 [] 8 1792 = true := by decide
private lemma d5p4_hi2_c3 : checkOddPrefixRangeChunkR 5 true 64 6 2728 4697 [] 8 2048 = true := by decide
private lemma d5p4_hi2_c4 : checkOddPrefixRangeChunkR 5 true 64 6 2728 4697 [] 8 2304 = true := by decide
private lemma d5p4_hi2_all (m : ℕ) (hm : m < 5) :
    checkOddPrefixRangeChunkR 5 true 64 6 2728 4697 [] 8 (1280 + 256 * m) = true := by
  match m with
  | 0 => exact d5p4_hi2_c0
  | 1 => exact d5p4_hi2_c1
  | 2 => exact d5p4_hi2_c2
  | 3 => exact d5p4_hi2_c3
  | 4 => exact d5p4_hi2_c4
  | _ + 5 => omega

private lemma d5m4_bin_ok : checkBminRangeFilteredR 5 false 3242 201 400 [233, 292, 320, 379] = true := by decide
private lemma d5m4_e1_ok : ([233, 292] : List ℕ).all (fun k' => Nat.ble k' 294 && checkBmin1024 5 false 28050 k') = true := by decide
private lemma d5m4_e2_ok : ([320, 379] : List ℕ).all (fun k' => Nat.ble k' 384 && checkBmin1024 5 false 10175 k') = true := by decide
private lemma d5m4_lo_c0 : checkOddPrefixRangeChunkR 5 false 50 8 0 3242 [1] 8 0 = true := by decide
private lemma d5m4_lo_c1 : checkOddPrefixRangeChunkR 5 false 50 8 0 3242 [1] 8 256 = true := by decide
private lemma d5m4_lo_c2 : checkOddPrefixRangeChunkR 5 false 50 8 0 3242 [1] 8 512 = true := by decide
private lemma d5m4_lo_c3 : checkOddPrefixRangeChunkR 5 false 50 8 0 3242 [1] 8 768 = true := by decide
private lemma d5m4_lo_c4 : checkOddPrefixRangeChunkR 5 false 50 8 0 3242 [1] 8 1024 = true := by decide
private lemma d5m4_lo_c5 : checkOddPrefixRangeChunkR 5 false 50 8 0 3242 [1] 8 1280 = true := by decide
private lemma d5m4_lo_c6 : checkOddPrefixRangeChunkR 5 false 50 8 0 3242 [1] 8 1536 = true := by decide
private lemma d5m4_lo_all (m : ℕ) (hm : m < 7) :
    checkOddPrefixRangeChunkR 5 false 50 8 0 3242 [1] 8 (0 + 256 * m) = true := by
  match m with
  | 0 => exact d5m4_lo_c0
  | 1 => exact d5m4_lo_c1
  | 2 => exact d5m4_lo_c2
  | 3 => exact d5m4_lo_c3
  | 4 => exact d5m4_lo_c4
  | 5 => exact d5m4_lo_c5
  | 6 => exact d5m4_lo_c6
  | _ + 7 => omega

private lemma d5m4_hi1_c0 : checkOddPrefixRangeChunkR 5 false 49 6 3242 28050 [] 8 1536 = true := by decide
private lemma d5m4_hi1_c1 : checkOddPrefixRangeChunkR 5 false 49 6 3242 28050 [] 8 1792 = true := by decide
private lemma d5m4_hi1_c2 : checkOddPrefixRangeChunkR 5 false 49 6 3242 28050 [] 8 2048 = true := by decide
private lemma d5m4_hi1_c3 : checkOddPrefixRangeChunkR 5 false 49 6 3242 28050 [] 8 2304 = true := by decide
private lemma d5m4_hi1_c4 : checkOddPrefixRangeChunkR 5 false 49 6 3242 28050 [] 8 2560 = true := by decide
private lemma d5m4_hi1_c5 : checkOddPrefixRangeChunkR 5 false 49 6 3242 28050 [] 8 2816 = true := by decide
private lemma d5m4_hi1_c6 : checkOddPrefixRangeChunkR 5 false 49 6 3242 28050 [] 8 3072 = true := by decide
private lemma d5m4_hi1_c7 : checkOddPrefixRangeChunkR 5 false 49 6 3242 28050 [] 8 3328 = true := by decide
private lemma d5m4_hi1_c8 : checkOddPrefixRangeChunkR 5 false 49 6 3242 28050 [] 8 3584 = true := by decide
private lemma d5m4_hi1_c9 : checkOddPrefixRangeChunkR 5 false 49 6 3242 28050 [] 8 3840 = true := by decide
private lemma d5m4_hi1_c10 : checkOddPrefixRangeChunkR 5 false 49 6 3242 28050 [] 8 4096 = true := by decide
private lemma d5m4_hi1_c11 : checkOddPrefixRangeChunkR 5 false 49 6 3242 28050 [] 8 4352 = true := by decide
private lemma d5m4_hi1_c12 : checkOddPrefixRangeChunkR 5 false 49 6 3242 28050 [] 8 4608 = true := by decide
private lemma d5m4_hi1_c13 : checkOddPrefixRangeChunkR 5 false 49 6 3242 28050 [] 8 4864 = true := by decide
private lemma d5m4_hi1_c14 : checkOddPrefixRangeChunkR 5 false 49 6 3242 28050 [] 8 5120 = true := by decide
private lemma d5m4_hi1_c15 : checkOddPrefixRangeChunkR 5 false 49 6 3242 28050 [] 8 5376 = true := by decide
private lemma d5m4_hi1_c16 : checkOddPrefixRangeChunkR 5 false 49 6 3242 28050 [] 8 5632 = true := by decide
private lemma d5m4_hi1_c17 : checkOddPrefixRangeChunkR 5 false 49 6 3242 28050 [] 8 5888 = true := by decide
private lemma d5m4_hi1_c18 : checkOddPrefixRangeChunkR 5 false 49 6 3242 28050 [] 8 6144 = true := by decide
private lemma d5m4_hi1_c19 : checkOddPrefixRangeChunkR 5 false 49 6 3242 28050 [] 8 6400 = true := by decide
private lemma d5m4_hi1_c20 : checkOddPrefixRangeChunkR 5 false 49 6 3242 28050 [] 8 6656 = true := by decide
private lemma d5m4_hi1_c21 : checkOddPrefixRangeChunkR 5 false 49 6 3242 28050 [] 8 6912 = true := by decide
private lemma d5m4_hi1_c22 : checkOddPrefixRangeChunkR 5 false 49 6 3242 28050 [] 8 7168 = true := by decide
private lemma d5m4_hi1_c23 : checkOddPrefixRangeChunkR 5 false 49 6 3242 28050 [] 8 7424 = true := by decide
private lemma d5m4_hi1_c24 : checkOddPrefixRangeChunkR 5 false 49 6 3242 28050 [] 8 7680 = true := by decide
private lemma d5m4_hi1_c25 : checkOddPrefixRangeChunkR 5 false 49 6 3242 28050 [] 8 7936 = true := by decide
private lemma d5m4_hi1_c26 : checkOddPrefixRangeChunkR 5 false 49 6 3242 28050 [] 8 8192 = true := by decide
private lemma d5m4_hi1_c27 : checkOddPrefixRangeChunkR 5 false 49 6 3242 28050 [] 8 8448 = true := by decide
private lemma d5m4_hi1_c28 : checkOddPrefixRangeChunkR 5 false 49 6 3242 28050 [] 8 8704 = true := by decide
private lemma d5m4_hi1_c29 : checkOddPrefixRangeChunkR 5 false 49 6 3242 28050 [] 8 8960 = true := by decide
private lemma d5m4_hi1_c30 : checkOddPrefixRangeChunkR 5 false 49 6 3242 28050 [] 8 9216 = true := by decide
private lemma d5m4_hi1_c31 : checkOddPrefixRangeChunkR 5 false 49 6 3242 28050 [] 8 9472 = true := by decide
private lemma d5m4_hi1_c32 : checkOddPrefixRangeChunkR 5 false 49 6 3242 28050 [] 8 9728 = true := by decide
private lemma d5m4_hi1_c33 : checkOddPrefixRangeChunkR 5 false 49 6 3242 28050 [] 8 9984 = true := by decide
private lemma d5m4_hi1_c34 : checkOddPrefixRangeChunkR 5 false 49 6 3242 28050 [] 8 10240 = true := by decide
private lemma d5m4_hi1_c35 : checkOddPrefixRangeChunkR 5 false 49 6 3242 28050 [] 8 10496 = true := by decide
private lemma d5m4_hi1_c36 : checkOddPrefixRangeChunkR 5 false 49 6 3242 28050 [] 8 10752 = true := by decide
private lemma d5m4_hi1_c37 : checkOddPrefixRangeChunkR 5 false 49 6 3242 28050 [] 8 11008 = true := by decide
private lemma d5m4_hi1_c38 : checkOddPrefixRangeChunkR 5 false 49 6 3242 28050 [] 8 11264 = true := by decide
private lemma d5m4_hi1_c39 : checkOddPrefixRangeChunkR 5 false 49 6 3242 28050 [] 8 11520 = true := by decide
private lemma d5m4_hi1_c40 : checkOddPrefixRangeChunkR 5 false 49 6 3242 28050 [] 8 11776 = true := by decide
private lemma d5m4_hi1_c41 : checkOddPrefixRangeChunkR 5 false 49 6 3242 28050 [] 8 12032 = true := by decide
private lemma d5m4_hi1_c42 : checkOddPrefixRangeChunkR 5 false 49 6 3242 28050 [] 8 12288 = true := by decide
private lemma d5m4_hi1_c43 : checkOddPrefixRangeChunkR 5 false 49 6 3242 28050 [] 8 12544 = true := by decide
private lemma d5m4_hi1_c44 : checkOddPrefixRangeChunkR 5 false 49 6 3242 28050 [] 8 12800 = true := by decide
private lemma d5m4_hi1_c45 : checkOddPrefixRangeChunkR 5 false 49 6 3242 28050 [] 8 13056 = true := by decide
private lemma d5m4_hi1_c46 : checkOddPrefixRangeChunkR 5 false 49 6 3242 28050 [] 8 13312 = true := by decide
private lemma d5m4_hi1_c47 : checkOddPrefixRangeChunkR 5 false 49 6 3242 28050 [] 8 13568 = true := by decide
private lemma d5m4_hi1_c48 : checkOddPrefixRangeChunkR 5 false 49 6 3242 28050 [] 8 13824 = true := by decide
private lemma d5m4_hi1_all (m : ℕ) (hm : m < 49) :
    checkOddPrefixRangeChunkR 5 false 49 6 3242 28050 [] 8 (1536 + 256 * m) = true := by
  match m with
  | 0 => exact d5m4_hi1_c0
  | 1 => exact d5m4_hi1_c1
  | 2 => exact d5m4_hi1_c2
  | 3 => exact d5m4_hi1_c3
  | 4 => exact d5m4_hi1_c4
  | 5 => exact d5m4_hi1_c5
  | 6 => exact d5m4_hi1_c6
  | 7 => exact d5m4_hi1_c7
  | 8 => exact d5m4_hi1_c8
  | 9 => exact d5m4_hi1_c9
  | 10 => exact d5m4_hi1_c10
  | 11 => exact d5m4_hi1_c11
  | 12 => exact d5m4_hi1_c12
  | 13 => exact d5m4_hi1_c13
  | 14 => exact d5m4_hi1_c14
  | 15 => exact d5m4_hi1_c15
  | 16 => exact d5m4_hi1_c16
  | 17 => exact d5m4_hi1_c17
  | 18 => exact d5m4_hi1_c18
  | 19 => exact d5m4_hi1_c19
  | 20 => exact d5m4_hi1_c20
  | 21 => exact d5m4_hi1_c21
  | 22 => exact d5m4_hi1_c22
  | 23 => exact d5m4_hi1_c23
  | 24 => exact d5m4_hi1_c24
  | 25 => exact d5m4_hi1_c25
  | 26 => exact d5m4_hi1_c26
  | 27 => exact d5m4_hi1_c27
  | 28 => exact d5m4_hi1_c28
  | 29 => exact d5m4_hi1_c29
  | 30 => exact d5m4_hi1_c30
  | 31 => exact d5m4_hi1_c31
  | 32 => exact d5m4_hi1_c32
  | 33 => exact d5m4_hi1_c33
  | 34 => exact d5m4_hi1_c34
  | 35 => exact d5m4_hi1_c35
  | 36 => exact d5m4_hi1_c36
  | 37 => exact d5m4_hi1_c37
  | 38 => exact d5m4_hi1_c38
  | 39 => exact d5m4_hi1_c39
  | 40 => exact d5m4_hi1_c40
  | 41 => exact d5m4_hi1_c41
  | 42 => exact d5m4_hi1_c42
  | 43 => exact d5m4_hi1_c43
  | 44 => exact d5m4_hi1_c44
  | 45 => exact d5m4_hi1_c45
  | 46 => exact d5m4_hi1_c46
  | 47 => exact d5m4_hi1_c47
  | 48 => exact d5m4_hi1_c48
  | _ + 49 => omega

private lemma d5m4_hi2_c0 : checkOddPrefixRangeChunkR 5 false 64 6 3242 10175 [] 8 1536 = true := by decide
private lemma d5m4_hi2_c1 : checkOddPrefixRangeChunkR 5 false 64 6 3242 10175 [] 8 1792 = true := by decide
private lemma d5m4_hi2_c2 : checkOddPrefixRangeChunkR 5 false 64 6 3242 10175 [] 8 2048 = true := by decide
private lemma d5m4_hi2_c3 : checkOddPrefixRangeChunkR 5 false 64 6 3242 10175 [] 8 2304 = true := by decide
private lemma d5m4_hi2_c4 : checkOddPrefixRangeChunkR 5 false 64 6 3242 10175 [] 8 2560 = true := by decide
private lemma d5m4_hi2_c5 : checkOddPrefixRangeChunkR 5 false 64 6 3242 10175 [] 8 2816 = true := by decide
private lemma d5m4_hi2_c6 : checkOddPrefixRangeChunkR 5 false 64 6 3242 10175 [] 8 3072 = true := by decide
private lemma d5m4_hi2_c7 : checkOddPrefixRangeChunkR 5 false 64 6 3242 10175 [] 8 3328 = true := by decide
private lemma d5m4_hi2_c8 : checkOddPrefixRangeChunkR 5 false 64 6 3242 10175 [] 8 3584 = true := by decide
private lemma d5m4_hi2_c9 : checkOddPrefixRangeChunkR 5 false 64 6 3242 10175 [] 8 3840 = true := by decide
private lemma d5m4_hi2_c10 : checkOddPrefixRangeChunkR 5 false 64 6 3242 10175 [] 8 4096 = true := by decide
private lemma d5m4_hi2_c11 : checkOddPrefixRangeChunkR 5 false 64 6 3242 10175 [] 8 4352 = true := by decide
private lemma d5m4_hi2_c12 : checkOddPrefixRangeChunkR 5 false 64 6 3242 10175 [] 8 4608 = true := by decide
private lemma d5m4_hi2_c13 : checkOddPrefixRangeChunkR 5 false 64 6 3242 10175 [] 8 4864 = true := by decide
private lemma d5m4_hi2_all (m : ℕ) (hm : m < 14) :
    checkOddPrefixRangeChunkR 5 false 64 6 3242 10175 [] 8 (1536 + 256 * m) = true := by
  match m with
  | 0 => exact d5m4_hi2_c0
  | 1 => exact d5m4_hi2_c1
  | 2 => exact d5m4_hi2_c2
  | 3 => exact d5m4_hi2_c3
  | 4 => exact d5m4_hi2_c4
  | 5 => exact d5m4_hi2_c5
  | 6 => exact d5m4_hi2_c6
  | 7 => exact d5m4_hi2_c7
  | 8 => exact d5m4_hi2_c8
  | 9 => exact d5m4_hi2_c9
  | 10 => exact d5m4_hi2_c10
  | 11 => exact d5m4_hi2_c11
  | 12 => exact d5m4_hi2_c12
  | 13 => exact d5m4_hi2_c13
  | _ + 14 => omega

private lemma d7p250_bin_ok : checkBminRangeFilteredR 7 true 611 151 250 [161, 187, 213, 239, 244] = true := by decide
private lemma d7p250_e1_ok : ([161, 187, 213, 239, 244] : List ℕ).all (fun k' => Nat.ble k' 245 && checkBmin1024 7 true 9315 k') = true := by decide
private lemma d7p250_lo_c0 : checkOddPrefixRangeChunkR 7 true 50 5 0 611 [1] 8 0 = true := by decide
private lemma d7p250_lo_c1 : checkOddPrefixRangeChunkR 7 true 50 5 0 611 [1] 8 256 = true := by decide
private lemma d7p250_lo_all (m : ℕ) (hm : m < 2) :
    checkOddPrefixRangeChunkR 7 true 50 5 0 611 [1] 8 (0 + 256 * m) = true := by
  match m with
  | 0 => exact d7p250_lo_c0
  | 1 => exact d7p250_lo_c1
  | _ + 2 => omega

private lemma d7p250_hi1_c0 : checkOddPrefixRangeChunkR 7 true 49 5 611 9315 [] 8 256 = true := by decide
private lemma d7p250_hi1_c1 : checkOddPrefixRangeChunkR 7 true 49 5 611 9315 [] 8 512 = true := by decide
private lemma d7p250_hi1_c2 : checkOddPrefixRangeChunkR 7 true 49 5 611 9315 [] 8 768 = true := by decide
private lemma d7p250_hi1_c3 : checkOddPrefixRangeChunkR 7 true 49 5 611 9315 [] 8 1024 = true := by decide
private lemma d7p250_hi1_c4 : checkOddPrefixRangeChunkR 7 true 49 5 611 9315 [] 8 1280 = true := by decide
private lemma d7p250_hi1_c5 : checkOddPrefixRangeChunkR 7 true 49 5 611 9315 [] 8 1536 = true := by decide
private lemma d7p250_hi1_c6 : checkOddPrefixRangeChunkR 7 true 49 5 611 9315 [] 8 1792 = true := by decide
private lemma d7p250_hi1_c7 : checkOddPrefixRangeChunkR 7 true 49 5 611 9315 [] 8 2048 = true := by decide
private lemma d7p250_hi1_c8 : checkOddPrefixRangeChunkR 7 true 49 5 611 9315 [] 8 2304 = true := by decide
private lemma d7p250_hi1_c9 : checkOddPrefixRangeChunkR 7 true 49 5 611 9315 [] 8 2560 = true := by decide
private lemma d7p250_hi1_c10 : checkOddPrefixRangeChunkR 7 true 49 5 611 9315 [] 8 2816 = true := by decide
private lemma d7p250_hi1_c11 : checkOddPrefixRangeChunkR 7 true 49 5 611 9315 [] 8 3072 = true := by decide
private lemma d7p250_hi1_c12 : checkOddPrefixRangeChunkR 7 true 49 5 611 9315 [] 8 3328 = true := by decide
private lemma d7p250_hi1_c13 : checkOddPrefixRangeChunkR 7 true 49 5 611 9315 [] 8 3584 = true := by decide
private lemma d7p250_hi1_c14 : checkOddPrefixRangeChunkR 7 true 49 5 611 9315 [] 8 3840 = true := by decide
private lemma d7p250_hi1_c15 : checkOddPrefixRangeChunkR 7 true 49 5 611 9315 [] 8 4096 = true := by decide
private lemma d7p250_hi1_c16 : checkOddPrefixRangeChunkR 7 true 49 5 611 9315 [] 8 4352 = true := by decide
private lemma d7p250_hi1_c17 : checkOddPrefixRangeChunkR 7 true 49 5 611 9315 [] 8 4608 = true := by decide
private lemma d7p250_hi1_all (m : ℕ) (hm : m < 18) :
    checkOddPrefixRangeChunkR 7 true 49 5 611 9315 [] 8 (256 + 256 * m) = true := by
  match m with
  | 0 => exact d7p250_hi1_c0
  | 1 => exact d7p250_hi1_c1
  | 2 => exact d7p250_hi1_c2
  | 3 => exact d7p250_hi1_c3
  | 4 => exact d7p250_hi1_c4
  | 5 => exact d7p250_hi1_c5
  | 6 => exact d7p250_hi1_c6
  | 7 => exact d7p250_hi1_c7
  | 8 => exact d7p250_hi1_c8
  | 9 => exact d7p250_hi1_c9
  | 10 => exact d7p250_hi1_c10
  | 11 => exact d7p250_hi1_c11
  | 12 => exact d7p250_hi1_c12
  | 13 => exact d7p250_hi1_c13
  | 14 => exact d7p250_hi1_c14
  | 15 => exact d7p250_hi1_c15
  | 16 => exact d7p250_hi1_c16
  | 17 => exact d7p250_hi1_c17
  | _ + 18 => omega

private lemma d7m250_bin_ok : checkBminRangeFilteredR 7 false 1636 151 250 [192, 218] = true := by decide
private lemma d7m250_e1_ok : ([192, 218] : List ℕ).all (fun k' => Nat.ble k' 220 && checkBmin1024 7 false 13321 k') = true := by decide
private lemma d7m250_lo_c0 : checkOddPrefixRangeChunkR 7 false 50 5 0 1636 [] 8 0 = true := by decide
private lemma d7m250_lo_c1 : checkOddPrefixRangeChunkR 7 false 50 5 0 1636 [] 8 256 = true := by decide
private lemma d7m250_lo_c2 : checkOddPrefixRangeChunkR 7 false 50 5 0 1636 [] 8 512 = true := by decide
private lemma d7m250_lo_c3 : checkOddPrefixRangeChunkR 7 false 50 5 0 1636 [] 8 768 = true := by decide
private lemma d7m250_lo_all (m : ℕ) (hm : m < 4) :
    checkOddPrefixRangeChunkR 7 false 50 5 0 1636 [] 8 (0 + 256 * m) = true := by
  match m with
  | 0 => exact d7m250_lo_c0
  | 1 => exact d7m250_lo_c1
  | 2 => exact d7m250_lo_c2
  | 3 => exact d7m250_lo_c3
  | _ + 4 => omega

private lemma d7m250_hi1_c0 : checkOddPrefixRangeChunkR 7 false 44 5 1636 13321 [] 8 768 = true := by decide
private lemma d7m250_hi1_c1 : checkOddPrefixRangeChunkR 7 false 44 5 1636 13321 [] 8 1024 = true := by decide
private lemma d7m250_hi1_c2 : checkOddPrefixRangeChunkR 7 false 44 5 1636 13321 [] 8 1280 = true := by decide
private lemma d7m250_hi1_c3 : checkOddPrefixRangeChunkR 7 false 44 5 1636 13321 [] 8 1536 = true := by decide
private lemma d7m250_hi1_c4 : checkOddPrefixRangeChunkR 7 false 44 5 1636 13321 [] 8 1792 = true := by decide
private lemma d7m250_hi1_c5 : checkOddPrefixRangeChunkR 7 false 44 5 1636 13321 [] 8 2048 = true := by decide
private lemma d7m250_hi1_c6 : checkOddPrefixRangeChunkR 7 false 44 5 1636 13321 [] 8 2304 = true := by decide
private lemma d7m250_hi1_c7 : checkOddPrefixRangeChunkR 7 false 44 5 1636 13321 [] 8 2560 = true := by decide
private lemma d7m250_hi1_c8 : checkOddPrefixRangeChunkR 7 false 44 5 1636 13321 [] 8 2816 = true := by decide
private lemma d7m250_hi1_c9 : checkOddPrefixRangeChunkR 7 false 44 5 1636 13321 [] 8 3072 = true := by decide
private lemma d7m250_hi1_c10 : checkOddPrefixRangeChunkR 7 false 44 5 1636 13321 [] 8 3328 = true := by decide
private lemma d7m250_hi1_c11 : checkOddPrefixRangeChunkR 7 false 44 5 1636 13321 [] 8 3584 = true := by decide
private lemma d7m250_hi1_c12 : checkOddPrefixRangeChunkR 7 false 44 5 1636 13321 [] 8 3840 = true := by decide
private lemma d7m250_hi1_c13 : checkOddPrefixRangeChunkR 7 false 44 5 1636 13321 [] 8 4096 = true := by decide
private lemma d7m250_hi1_c14 : checkOddPrefixRangeChunkR 7 false 44 5 1636 13321 [] 8 4352 = true := by decide
private lemma d7m250_hi1_c15 : checkOddPrefixRangeChunkR 7 false 44 5 1636 13321 [] 8 4608 = true := by decide
private lemma d7m250_hi1_c16 : checkOddPrefixRangeChunkR 7 false 44 5 1636 13321 [] 8 4864 = true := by decide
private lemma d7m250_hi1_c17 : checkOddPrefixRangeChunkR 7 false 44 5 1636 13321 [] 8 5120 = true := by decide
private lemma d7m250_hi1_c18 : checkOddPrefixRangeChunkR 7 false 44 5 1636 13321 [] 8 5376 = true := by decide
private lemma d7m250_hi1_c19 : checkOddPrefixRangeChunkR 7 false 44 5 1636 13321 [] 8 5632 = true := by decide
private lemma d7m250_hi1_c20 : checkOddPrefixRangeChunkR 7 false 44 5 1636 13321 [] 8 5888 = true := by decide
private lemma d7m250_hi1_c21 : checkOddPrefixRangeChunkR 7 false 44 5 1636 13321 [] 8 6144 = true := by decide
private lemma d7m250_hi1_c22 : checkOddPrefixRangeChunkR 7 false 44 5 1636 13321 [] 8 6400 = true := by decide
private lemma d7m250_hi1_c23 : checkOddPrefixRangeChunkR 7 false 44 5 1636 13321 [] 8 6656 = true := by decide
private lemma d7m250_hi1_all (m : ℕ) (hm : m < 24) :
    checkOddPrefixRangeChunkR 7 false 44 5 1636 13321 [] 8 (768 + 256 * m) = true := by
  match m with
  | 0 => exact d7m250_hi1_c0
  | 1 => exact d7m250_hi1_c1
  | 2 => exact d7m250_hi1_c2
  | 3 => exact d7m250_hi1_c3
  | 4 => exact d7m250_hi1_c4
  | 5 => exact d7m250_hi1_c5
  | 6 => exact d7m250_hi1_c6
  | 7 => exact d7m250_hi1_c7
  | 8 => exact d7m250_hi1_c8
  | 9 => exact d7m250_hi1_c9
  | 10 => exact d7m250_hi1_c10
  | 11 => exact d7m250_hi1_c11
  | 12 => exact d7m250_hi1_c12
  | 13 => exact d7m250_hi1_c13
  | 14 => exact d7m250_hi1_c14
  | 15 => exact d7m250_hi1_c15
  | 16 => exact d7m250_hi1_c16
  | 17 => exact d7m250_hi1_c17
  | 18 => exact d7m250_hi1_c18
  | 19 => exact d7m250_hi1_c19
  | 20 => exact d7m250_hi1_c20
  | 21 => exact d7m250_hi1_c21
  | 22 => exact d7m250_hi1_c22
  | 23 => exact d7m250_hi1_c23
  | _ + 24 => omega

private lemma d13p60_b_ok : checkBminRangeFilteredR 13 true 86 1 60 ([] ++ []) = true := by decide
private lemma d13p60_c0 : checkOddPrefixRangeChunkR 13 true 30 2 0 86 [] 6 0 = true := by decide
private lemma d13p60_all (m : ℕ) (hm : m < 1) :
    checkOddPrefixRangeChunkR 13 true 30 2 0 86 [] 6 (0 + 64 * m) = true := by
  match m with
  | 0 => exact d13p60_c0
  | _ + 1 => omega

private lemma d13m60_b_ok : checkBminRangeFilteredR 13 false 254 1 60 ([] ++ []) = true := by decide
private lemma d13m60_c0 : checkOddPrefixRangeChunkR 13 false 30 2 0 254 [] 7 0 = true := by decide
private lemma d13m60_all (m : ℕ) (hm : m < 1) :
    checkOddPrefixRangeChunkR 13 false 30 2 0 254 [] 7 (0 + 128 * m) = true := by
  match m with
  | 0 => exact d13m60_c0
  | _ + 1 => omega

private lemma d15p60_b_ok : checkBminRangeFilteredR 15 true 1118 1 60 ([] ++ []) = true := by decide
private lemma d15p60_c0 : checkOddPrefixRangeChunkR 15 true 30 2 0 1118 [1] 8 0 = true := by decide
private lemma d15p60_c1 : checkOddPrefixRangeChunkR 15 true 30 2 0 1118 [1] 8 256 = true := by decide
private lemma d15p60_c2 : checkOddPrefixRangeChunkR 15 true 30 2 0 1118 [1] 8 512 = true := by decide
private lemma d15p60_all (m : ℕ) (hm : m < 3) :
    checkOddPrefixRangeChunkR 15 true 30 2 0 1118 [1] 8 (0 + 256 * m) = true := by
  match m with
  | 0 => exact d15p60_c0
  | 1 => exact d15p60_c1
  | 2 => exact d15p60_c2
  | _ + 3 => omega

private lemma d15m60_b_ok : checkBminRangeFilteredR 15 false 152 1 60 ([] ++ []) = true := by decide
private lemma d15m60_c0 : checkOddPrefixRangeChunkR 15 false 30 2 0 152 [] 7 0 = true := by decide
private lemma d15m60_all (m : ℕ) (hm : m < 1) :
    checkOddPrefixRangeChunkR 15 false 30 2 0 152 [] 7 (0 + 128 * m) = true := by
  match m with
  | 0 => exact d15m60_c0
  | _ + 1 => omega

private lemma d17p60_b_ok : checkBminRangeFilteredR 17 true 332 1 60 ([] ++ []) = true := by decide
private lemma d17p60_c0 : checkOddPrefixRangeChunkR 17 true 30 2 0 332 [] 8 0 = true := by decide
private lemma d17p60_all (m : ℕ) (hm : m < 1) :
    checkOddPrefixRangeChunkR 17 true 30 2 0 332 [] 8 (0 + 256 * m) = true := by
  match m with
  | 0 => exact d17p60_c0
  | _ + 1 => omega

private lemma d17m60_b_ok : checkBminRangeFilteredR 17 false 169 1 60 ([] ++ []) = true := by decide
private lemma d17m60_c0 : checkOddPrefixRangeChunkR 17 false 30 2 0 169 [1] 7 0 = true := by decide
private lemma d17m60_all (m : ℕ) (hm : m < 1) :
    checkOddPrefixRangeChunkR 17 false 30 2 0 169 [1] 7 (0 + 128 * m) = true := by
  match m with
  | 0 => exact d17m60_c0
  | _ + 1 => omega

private lemma d19p60_b_ok : checkBminRangeFilteredR 19 true 38 1 60 ([] ++ []) = true := by decide
private lemma d19p60_c0 : checkOddPrefixRangeChunkR 19 true 30 2 0 38 [] 5 0 = true := by decide
private lemma d19p60_all (m : ℕ) (hm : m < 1) :
    checkOddPrefixRangeChunkR 19 true 30 2 0 38 [] 5 (0 + 32 * m) = true := by
  match m with
  | 0 => exact d19p60_c0
  | _ + 1 => omega

private lemma d19m60_b_ok : checkBminRangeFilteredR 19 false 34 1 60 ([] ++ []) = true := by decide
private lemma d19m60_c0 : checkOddPrefixRangeChunkR 19 false 30 2 0 34 [] 5 0 = true := by decide
private lemma d19m60_all (m : ℕ) (hm : m < 1) :
    checkOddPrefixRangeChunkR 19 false 30 2 0 34 [] 5 (0 + 32 * m) = true := by
  match m with
  | 0 => exact d19m60_c0
  | _ + 1 => omega


/-- **Pillar 2a (`Deep Direct-Return 5x ± 1 for 1 ≤ C.K ≤ 400`)**:
- `5x + 1` (`[1..200]` from `five_x_pm_one_le_200_complete` + `[201..400]` peak `B = 31,271` at `k = 351`):
  ONLY `{1, 3}` (`k = 2`), `{13, 33, 83}` (`k = 3`), and `{17, 43, 27}` (`k = 3`); ZERO `AxbMCycle 5 1 m` with minimal period `4 ≤ C.K ≤ 400`.
- `5x - 1` (`[201..400]` peak `B = 28,050` at `k = 292`): ONLY `{1}` (`k = 1`); ZERO `AxbMCycle 5 (-1) m` with minimal period `2 ≤ C.K ≤ 400`. -/
theorem five_x_pm_one_le_400_complete :
    (∀ k : ℕ, 1 ≤ k → k ≤ 400 → ∀ c : SyrOddCycleAny 5 1 k,
      (k = 2 ∧ ∃ i₀, c.x i₀ = 1 ∧ c.x (nextIdx c.hk i₀) = 3) ∨
      (k = 3 ∧
        ((∃ i₀, c.x i₀ = 13 ∧ c.x (nextIdx c.hk i₀) = 33 ∧
            c.x (nextIdx c.hk (nextIdx c.hk i₀)) = 83) ∨
         (∃ i₀, c.x i₀ = 17 ∧ c.x (nextIdx c.hk i₀) = 43 ∧
            c.x (nextIdx c.hk (nextIdx c.hk i₀)) = 27)))) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 5 1 m, 1 ≤ C.K → C.K ≤ 400 →
      C.t ⟨0, C.hm⟩ ∈ [1, 3, 13, 33, 83, 17, 43, 27]) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 5 1 m, 4 ≤ C.K → C.K ≤ 400 →
      (∀ t, 0 < t → t < C.S → compIterPM 5 1 t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) → False) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ 400 → ∀ c : SyrOddCycleAny 5 (-1) k,
      k = 1 ∧ c.x ⟨0, c.hk⟩ = 1) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 5 (-1) m, 1 ≤ C.K → C.K ≤ 400 → C.t ⟨0, C.hm⟩ = 1) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 5 (-1) m, 2 ≤ C.K → C.K ≤ 400 →
      (∀ t, 0 < t → t < C.S → compIterPM 5 (-1) t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) → False) := by
  have h5_200 : (5 : ℕ) ^ 200 < (2 ^ 256) ^ 2 := by
    have h100 : (5 : ℕ) ^ 100 < 2 ^ 250 := by
      calc (5 : ℕ) ^ 100 = ((5 : ℕ) ^ 2) ^ 50 := by rw [← pow_mul]
        _ < (2 ^ 5) ^ 50 := Nat.pow_lt_pow_left (by decide) (by decide)
        _ = 2 ^ 250 := by rw [← pow_mul]
    have h250 : (2 : ℕ) ^ 250 ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by decide)
    calc (5 : ℕ) ^ 200 = ((5 : ℕ) ^ 100) ^ 2 := by rw [← pow_mul]
      _ < (2 ^ 250) ^ 2 := Nat.pow_lt_pow_left h100 (by decide)
      _ ≤ (2 ^ 256) ^ 2 := Nat.pow_le_pow_left h250 2
  have h5_400_lt : (5 : ℕ) ^ 200 * (5 : ℕ) ^ 200 < ((2 ^ 256) ^ 2) ^ 2 := by
    rw [← sq]
    exact Nat.pow_lt_pow_left h5_200 (by decide)
  have hp5_400 : ∀ {k}, k ≤ 400 → 5 ^ k < ((2 ^ 256) ^ 2) ^ 2 := by
    intro k hk
    have hk1 : k = k / 2 + (k - k / 2) := by omega
    have h1 : (5 : ℕ) ^ (k / 2) ≤ (5 : ℕ) ^ 200 := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : (5 : ℕ) ^ (k - k / 2) ≤ (5 : ℕ) ^ 200 := Nat.pow_le_pow_right (by decide) (by omega)
    have hle : (5 : ℕ) ^ k ≤ (5 : ℕ) ^ 200 * (5 : ℕ) ^ 200 := by
      conv_lhs => rw [hk1, pow_add]
      exact Nat.mul_le_mul h1 h2
    exact lt_of_le_of_lt hle h5_400_lt
  have h5p_1 : syrStepFast 5 true 1 = 3 ∧ (syrStepFast 5 true)^[2] 1 = 1 := by decide
  have h5p_13 : (∀ r : ℕ, 1 ≤ r → r < 3 → (syrStepFast 5 true)^[r] 13 ≠ 13) ∧
      (syrStepFast 5 true)^[3] 13 = 13 := by
    refine ⟨?_, by decide⟩; intro r hr1 hr2; interval_cases r <;> decide
  have h5p_17 : (∀ r : ℕ, 1 ≤ r → r < 3 → (syrStepFast 5 true)^[r] 17 ≠ 17) ∧
      (syrStepFast 5 true)^[3] 17 = 17 := by
    refine ⟨?_, by decide⟩; intro r hr1 hr2; interval_cases r <;> decide
  have h5m_1 : syrStepFast 5 (decide ((-1 : ℤ) = 1)) 1 = 1 := by decide
  have hsyr_p : ∀ k : ℕ, 1 ≤ k → k ≤ 400 → ∀ c : SyrOddCycleAny 5 1 k,
      (k = 2 ∧ ∃ i₀, c.x i₀ = 1 ∧ c.x (nextIdx c.hk i₀) = 3) ∨
      (k = 3 ∧
        ((∃ i₀, c.x i₀ = 13 ∧ c.x (nextIdx c.hk i₀) = 33 ∧
            c.x (nextIdx c.hk (nextIdx c.hk i₀)) = 83) ∨
         (∃ i₀, c.x i₀ = 17 ∧ c.x (nextIdx c.hk i₀) = 43 ∧
            c.x (nextIdx c.hk (nextIdx c.hk i₀)) = 27))) := by
    intro k hk1 hk400 c
    by_cases hk200 : k ≤ 200
    · exact five_x_pm_one_le_200_complete.1 k hk1 hk200 c
    · have hk201 : 201 ≤ k := by omega
      obtain ⟨i₀, _, hmem⟩ := checkDirectSplitExcl_sound
        (k_lo := 201) (k_hi := 400) (B_in := 2728) (B1 := 31271) (B2 := 4697)
        (K1 := 354) (K2 := 384) (cs_lo := 50) (bl_lo := 8) (cs1 := 59) (bl1 := 6)
        (cs2 := 64) (bl2 := 6) (N_in := 1536) (N1_lo := 1280) (N1_hi := 15872)
        (N2_lo := 1280) (N2_hi := 2560) (allowed := [1, 13, 17])
        (excl1 := [205, 264, 323, 351]) (excl2 := [382])
        (by decide) (Or.inl rfl) (by decide) (by decide)
        hk201 hk400 (by decide) hk1 (by omega) (hp5_400 hk400) (by decide) (by decide)
        d5p4_bin_ok
        (fun idx hidx hlt => by
          let q := idx / 256
          have hq : q < 6 := by omega
          exact checkOddPrefixRangeChunkR_sound (by decide) (d5p4_lo_all q hq) idx (by omega) (by omega) (Nat.zero_le _) hlt)
        (fun _ => ⟨by decide, by decide, by decide, by decide, by decide, d5p4_e1_ok,
          fun idx hlo hhi hBlo hBhi => by
            let q := (idx - 1280) / 256
            have hq : q < 57 := by omega
            exact checkOddPrefixRangeChunkR_sound (by decide) (d5p4_hi1_all q hq) idx (by omega) (by omega) hBlo hBhi⟩)
        (fun _ => ⟨by decide, by decide, by decide, by decide, by decide, d5p4_e2_ok,
          fun idx hlo hhi hBlo hBhi => by
            let q := (idx - 1280) / 256
            have hq : q < 5 := by omega
            exact checkOddPrefixRangeChunkR_sound (by decide) (d5p4_hi2_all q hq) idx (by omega) (by omega) hBlo hBhi⟩)
        c
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with hx1 | hx13 | hx17
      · have hper := syrOddCycleAny_period_eq_of_orbit (i₀ := i₀) (by decide) (Or.inl rfl) c 2 (by decide)
          (fun r hr1 hr2 => by
            have hr : r = 1 := by omega
            subst hr; rw [Function.iterate_one, hx1]; decide)
          (by rw [hx1]; exact h5p_1.2)
        omega
      · have hper := syrOddCycleAny_period_eq_of_orbit (i₀ := i₀) (by decide) (Or.inl rfl) c 3 (by decide)
          (fun r hr1 hr2 => by rw [hx13]; exact h5p_13.1 r hr1 hr2)
          (by rw [hx13]; exact h5p_13.2)
        omega
      · have hper := syrOddCycleAny_period_eq_of_orbit (i₀ := i₀) (by decide) (Or.inl rfl) c 3 (by decide)
          (fun r hr1 hr2 => by rw [hx17]; exact h5p_17.1 r hr1 hr2)
          (by rw [hx17]; exact h5p_17.2)
        omega
  have hsyr_m : ∀ k : ℕ, 1 ≤ k → k ≤ 400 → ∀ c : SyrOddCycleAny 5 (-1) k,
      k = 1 ∧ c.x ⟨0, c.hk⟩ = 1 := by
    intro k hk1 hk400 c
    by_cases hk200 : k ≤ 200
    · exact five_x_pm_one_le_200_complete.2.2.2.1 k hk1 hk200 c
    · have hk201 : 201 ≤ k := by omega
      obtain ⟨i₀, _, hmem⟩ := checkDirectSplitExcl_sound
        (k_lo := 201) (k_hi := 400) (B_in := 3242) (B1 := 28050) (B2 := 10175)
        (K1 := 294) (K2 := 384) (cs_lo := 50) (bl_lo := 8) (cs1 := 49) (bl1 := 6)
        (cs2 := 64) (bl2 := 6) (N_in := 1792) (N1_lo := 1536) (N1_hi := 14080)
        (N2_lo := 1536) (N2_hi := 5120) (allowed := [1])
        (excl1 := [233, 292]) (excl2 := [320, 379])
        (by decide) (Or.inr rfl) (by decide) (by decide)
        hk201 hk400 (by decide) hk1 (by omega) (hp5_400 hk400) (by decide) (by decide)
        d5m4_bin_ok
        (fun idx hidx hlt => by
          let q := idx / 256
          have hq : q < 7 := by omega
          exact checkOddPrefixRangeChunkR_sound (by decide) (d5m4_lo_all q hq) idx (by omega) (by omega) (Nat.zero_le _) hlt)
        (fun _ => ⟨by decide, by decide, by decide, by decide, by decide, d5m4_e1_ok,
          fun idx hlo hhi hBlo hBhi => by
            let q := (idx - 1536) / 256
            have hq : q < 49 := by omega
            exact checkOddPrefixRangeChunkR_sound (by decide) (d5m4_hi1_all q hq) idx (by omega) (by omega) hBlo hBhi⟩)
        (fun _ => ⟨by decide, by decide, by decide, by decide, by decide, d5m4_e2_ok,
          fun idx hlo hhi hBlo hBhi => by
            let q := (idx - 1536) / 256
            have hq : q < 14 := by omega
            exact checkOddPrefixRangeChunkR_sound (by decide) (d5m4_hi2_all q hq) idx (by omega) (by omega) hBlo hBhi⟩)
        c
      rw [List.mem_singleton] at hmem
      have hper := syrOddCycleAny_fixed1_eq_r (by decide) (Or.inr rfl) h5m_1 c i₀ hmem
      omega
  refine ⟨hsyr_p, ?_, ?_, hsyr_m, ?_, ?_⟩
  · intro m C _ hK400
    obtain ⟨K_min, Q, hK1, _, hK_eq, hdvd, _, c, hc0⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by decide) (by decide) (Or.inl rfl) C
    have hKmin_le : K_min ≤ 400 := le_trans (Nat.le_of_dvd (by omega) hdvd) hK400
    rcases hsyr_p K_min hK1 hKmin_le c with ⟨rfl, i₀, h1, h3⟩ | ⟨rfl, ⟨i₀, h13, h33, h83⟩ | ⟨i₀, h17, h43, h27⟩⟩
    · rcases k2_pair_eq_r c.hk i₀ h1 h3 with h | h <;> rw [← hc0, h] <;> decide
    · rcases k3_triple_eq_r c.hk i₀ h13 h33 h83 with h | h | h <;> rw [← hc0, h] <;> decide
    · rcases k3_triple_eq_r c.hk i₀ h17 h43 h27 with h | h | h <;> rw [← hc0, h] <;> decide
  · intro m C hK4 hK400 hmin
    obtain ⟨c, _⟩ := axbMCycle_to_syrOddCycleAny_of_minPeriod (by decide) (by decide) (Or.inl rfl) C hmin
    rcases hsyr_p C.K (by omega) hK400 c with ⟨h2, _⟩ | ⟨h3, _⟩ <;> omega
  · intro m C _ hK400
    obtain ⟨K_min, Q, hK1, _, hK_eq, hdvd, _, c, hc0⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by decide) (by decide) (Or.inr rfl) C
    have hKmin_le : K_min ≤ 400 := le_trans (Nat.le_of_dvd (by omega) hdvd) hK400
    obtain ⟨_, hx1⟩ := hsyr_m K_min hK1 hKmin_le c
    rw [← hc0, hx1]
  · intro m C hK2 hK400 hmin
    obtain ⟨c, _⟩ := axbMCycle_to_syrOddCycleAny_of_minPeriod (by decide) (by decide) (Or.inr rfl) C hmin
    obtain ⟨h1, _⟩ := hsyr_m C.K (by omega) hK400 c
    omega

/-- **Pillar 2b (`Deep Direct-Return 7x ± 1 for 1 ≤ C.K ≤ 250`)**:
- `7x + 1` (`[1..150]` from `seven_x_pm_one_le_150_complete` + `[151..250]` peak `B = 9,315` at `k = 244`):
  ONLY `{1}` (`k = 1`); ZERO `AxbMCycle 7 1 m` with minimal period `2 ≤ C.K ≤ 250`.
- `7x - 1` (`[151..250]` peak `B = 13,321` at `k = 218`): **EMPTY (`False`)** for ALL `1 ≤ C.K ≤ 250`! -/
theorem seven_x_pm_one_le_250_complete :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → ∀ c : SyrOddCycleAny 7 1 k, k = 1 ∧ c.x ⟨0, c.hk⟩ = 1) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 7 1 m, 1 ≤ C.K → C.K ≤ 250 → C.t ⟨0, C.hm⟩ = 1) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 7 1 m, 2 ≤ C.K → C.K ≤ 250 →
      (∀ t, 0 < t → t < C.S → compIterPM 7 1 t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) → False) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → SyrOddCycleAny 7 (-1) k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 7 (-1) m, 1 ≤ C.K → C.K ≤ 250 → False) := by
  have h7_250 : (7 : ℕ) ^ 250 < ((2 ^ 256) ^ 2) ^ 2 := by
    have h75 : (7 : ℕ) ^ 75 < 2 ^ 225 := by
      calc (7 : ℕ) ^ 75 < (2 ^ 3) ^ 75 := Nat.pow_lt_pow_left (by decide) (by decide)
        _ = 2 ^ 225 := by rw [← pow_mul]
    have h225 : (2 : ℕ) ^ 225 ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by decide)
    have h150 : (7 : ℕ) ^ 150 < (2 ^ 256) ^ 2 := by
      calc (7 : ℕ) ^ 150 = ((7 : ℕ) ^ 75) ^ 2 := by rw [← pow_mul]
        _ < (2 ^ 225) ^ 2 := Nat.pow_lt_pow_left h75 (by decide)
        _ ≤ (2 ^ 256) ^ 2 := Nat.pow_le_pow_left h225 2
    have h300 : (7 : ℕ) ^ 300 < ((2 ^ 256) ^ 2) ^ 2 := by
      calc (7 : ℕ) ^ 300 = ((7 : ℕ) ^ 150) ^ 2 := by rw [← pow_mul]
        _ < ((2 ^ 256) ^ 2) ^ 2 := Nat.pow_lt_pow_left h150 (by decide)
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by decide)) h300
  have hp7_250 : ∀ {k}, k ≤ 250 → 7 ^ k < ((2 ^ 256) ^ 2) ^ 2 := fun hk =>
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hk) h7_250
  have h7p_1 : syrStepFast 7 (decide ((1 : ℤ) = 1)) 1 = 1 := by decide
  have hsyr_p : ∀ k : ℕ, 1 ≤ k → k ≤ 250 → ∀ c : SyrOddCycleAny 7 1 k,
      k = 1 ∧ c.x ⟨0, c.hk⟩ = 1 := by
    intro k hk1 hk250 c
    by_cases hk150 : k ≤ 150
    · exact seven_x_pm_one_le_150_complete.1 k hk1 hk150 c
    · have hk151 : 151 ≤ k := by omega
      obtain ⟨i₀, _, hmem⟩ := checkDirectSplitExcl_sound
        (k_lo := 151) (k_hi := 250) (B_in := 611) (B1 := 9315) (B2 := 0)
        (K1 := 245) (K2 := 0) (cs_lo := 50) (bl_lo := 5) (cs1 := 49) (bl1 := 5)
        (cs2 := 1) (bl2 := 1) (N_in := 512) (N1_lo := 256) (N1_hi := 4864)
        (N2_lo := 0) (N2_hi := 0) (allowed := [1])
        (excl1 := [161, 187, 213, 239, 244]) (excl2 := [])
        (by decide) (Or.inl rfl) (by decide) (by decide)
        hk151 hk250 (by decide) hk1 (by omega) (hp7_250 hk250) (by decide) (by decide)
        d7p250_bin_ok
        (fun idx hidx hlt => by
          let q := idx / 256
          have hq : q < 2 := by omega
          exact checkOddPrefixRangeChunkR_sound (by decide) (d7p250_lo_all q hq) idx (by omega) (by omega) (Nat.zero_le _) hlt)
        (fun _ => ⟨by decide, by decide, by decide, by decide, by decide, d7p250_e1_ok,
          fun idx hlo hhi hBlo hBhi => by
            let q := (idx - 256) / 256
            have hq : q < 18 := by omega
            exact checkOddPrefixRangeChunkR_sound (by decide) (d7p250_hi1_all q hq) idx (by omega) (by omega) hBlo hBhi⟩)
        (fun hk => False.elim (by cases hk))
        c
      rw [List.mem_singleton] at hmem
      have hper := syrOddCycleAny_fixed1_eq_r (by decide) (Or.inl rfl) h7p_1 c i₀ hmem
      omega
  have hsyr_m : ∀ k : ℕ, 1 ≤ k → k ≤ 250 → SyrOddCycleAny 7 (-1) k → False := by
    intro k hk1 hk250 c
    by_cases hk150 : k ≤ 150
    · exact seven_x_pm_one_le_150_complete.2.2.2.1 k hk1 hk150 c
    · have hk151 : 151 ≤ k := by omega
      obtain ⟨_, _, hmem⟩ := checkDirectSplitExcl_sound
        (k_lo := 151) (k_hi := 250) (B_in := 1636) (B1 := 13321) (B2 := 0)
        (K1 := 220) (K2 := 0) (cs_lo := 50) (bl_lo := 5) (cs1 := 44) (bl1 := 5)
        (cs2 := 1) (bl2 := 1) (N_in := 1024) (N1_lo := 768) (N1_hi := 6912)
        (N2_lo := 0) (N2_hi := 0) (allowed := [])
        (excl1 := [192, 218]) (excl2 := [])
        (by decide) (Or.inr rfl) (by decide) (by decide)
        hk151 hk250 (by decide) hk1 (by omega) (hp7_250 hk250) (by decide) (by decide)
        d7m250_bin_ok
        (fun idx hidx hlt => by
          let q := idx / 256
          have hq : q < 4 := by omega
          exact checkOddPrefixRangeChunkR_sound (by decide) (d7m250_lo_all q hq) idx (by omega) (by omega) (Nat.zero_le _) hlt)
        (fun _ => ⟨by decide, by decide, by decide, by decide, by decide, d7m250_e1_ok,
          fun idx hlo hhi hBlo hBhi => by
            let q := (idx - 768) / 256
            have hq : q < 24 := by omega
            exact checkOddPrefixRangeChunkR_sound (by decide) (d7m250_hi1_all q hq) idx (by omega) (by omega) hBlo hBhi⟩)
        (fun hk => False.elim (by cases hk))
        c
      cases hmem
  refine ⟨hsyr_p, ?_, ?_, hsyr_m, ?_⟩
  · intro m C _ hK250
    obtain ⟨K_min, Q, hK1, _, hK_eq, hdvd, _, c, hc0⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by decide) (by decide) (Or.inl rfl) C
    have hKmin_le : K_min ≤ 250 := le_trans (Nat.le_of_dvd (by omega) hdvd) hK250
    obtain ⟨_, hx1⟩ := hsyr_p K_min hK1 hKmin_le c
    rw [← hc0, hx1]
  · intro m C hK2 hK250 hmin
    obtain ⟨c, _⟩ := axbMCycle_to_syrOddCycleAny_of_minPeriod (by decide) (by decide) (Or.inl rfl) C hmin
    obtain ⟨h1, _⟩ := hsyr_p C.K (by omega) hK250 c
    omega
  · intro m C _ hK250
    obtain ⟨K_min, Q, hK1, _, hK_eq, hdvd, _, c, _⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by decide) (by decide) (Or.inr rfl) C
    have hKmin_le : K_min ≤ 250 := le_trans (Nat.le_of_dvd (by omega) hdvd) hK250
    exact hsyr_m K_min hK1 hKmin_le c

/-- **Pillar 2c (`Deep Direct-Return 13x ± 1, 15x ± 1, 17x ± 1, 19x ± 1 for 1 ≤ C.K ≤ 60`, `[EL2]`)**:
Across ALL `8` sign-cases for `a ∈ {13, 15, 17, 19}` and `1 ≤ C.K ≤ 60`:
- `15x + 1` and `17x - 1`: ONLY `{1}` (`k = 1`, `C.t ⟨0, C.hm⟩ = 1`; ZERO `2 ≤ C.K ≤ 60` minimal cycles);
- `13x + 1, 13x - 1, 15x - 1, 17x + 1, 19x + 1, 19x - 1`: **EMPTY (`False`)** for ALL `1 ≤ C.K ≤ 60`! -/
theorem thirteen_to_nineteen_le_60_complete :
    (∀ k : ℕ, 1 ≤ k → k ≤ 60 → SyrOddCycleAny 13 1 k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 13 1 m, 1 ≤ C.K → C.K ≤ 60 → False) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ 60 → SyrOddCycleAny 13 (-1) k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 13 (-1) m, 1 ≤ C.K → C.K ≤ 60 → False) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ 60 → ∀ c : SyrOddCycleAny 15 1 k, k = 1 ∧ c.x ⟨0, c.hk⟩ = 1) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 15 1 m, 1 ≤ C.K → C.K ≤ 60 → C.t ⟨0, C.hm⟩ = 1) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 15 1 m, 2 ≤ C.K → C.K ≤ 60 →
      (∀ t, 0 < t → t < C.S → compIterPM 15 1 t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) → False) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ 60 → SyrOddCycleAny 15 (-1) k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 15 (-1) m, 1 ≤ C.K → C.K ≤ 60 → False) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ 60 → SyrOddCycleAny 17 1 k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 17 1 m, 1 ≤ C.K → C.K ≤ 60 → False) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ 60 → ∀ c : SyrOddCycleAny 17 (-1) k, k = 1 ∧ c.x ⟨0, c.hk⟩ = 1) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 17 (-1) m, 1 ≤ C.K → C.K ≤ 60 → C.t ⟨0, C.hm⟩ = 1) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 17 (-1) m, 2 ≤ C.K → C.K ≤ 60 →
      (∀ t, 0 < t → t < C.S → compIterPM 17 (-1) t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) → False) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ 60 → SyrOddCycleAny 19 1 k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 19 1 m, 1 ≤ C.K → C.K ≤ 60 → False) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ 60 → SyrOddCycleAny 19 (-1) k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 19 (-1) m, 1 ≤ C.K → C.K ≤ 60 → False) := by
  have h19_60 : (19 : ℕ) ^ 60 < ((2 ^ 256) ^ 2) ^ 2 := by
    have h30 : (19 : ℕ) ^ 30 < 2 ^ 150 := by
      calc (19 : ℕ) ^ 30 < (2 ^ 5) ^ 30 := Nat.pow_lt_pow_left (by decide) (by decide)
        _ = 2 ^ 150 := by rw [← pow_mul]
    have h150 : (2 : ℕ) ^ 150 ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by decide)
    calc (19 : ℕ) ^ 60 = ((19 : ℕ) ^ 30) ^ 2 := by rw [← pow_mul]
      _ < (2 ^ 150) ^ 2 := Nat.pow_lt_pow_left h30 (by decide)
      _ ≤ (2 ^ 256) ^ 2 := Nat.pow_le_pow_left h150 2
      _ ≤ ((2 ^ 256) ^ 2) ^ 2 := Nat.le_self_pow (by decide) _
  have hpa_le : ∀ {a k : ℕ}, a ≤ 19 → k ≤ 60 → a ^ k < ((2 ^ 256) ^ 2) ^ 2 := by
    intro a k ha hk
    calc a ^ k ≤ 19 ^ k := Nat.pow_le_pow_left ha k
      _ ≤ 19 ^ 60 := Nat.pow_le_pow_right (by decide) hk
      _ < ((2 ^ 256) ^ 2) ^ 2 := h19_60
  have h13p : ∀ k : ℕ, 1 ≤ k → k ≤ 60 → SyrOddCycleAny 13 1 k → False := fun k hk1 hk60 c => by
    obtain ⟨_, _, hmem⟩ := checkDirectSplitExcl_sound
      (k_lo := 1) (k_hi := 60) (B_in := 86) (B1 := 0) (B2 := 0)
      (K1 := 0) (K2 := 0) (cs_lo := 30) (bl_lo := 2) (cs1 := 1) (bl1 := 1)
      (cs2 := 1) (bl2 := 1) (N_in := 64) (N1_lo := 0) (N1_hi := 0)
      (N2_lo := 0) (N2_hi := 0) (allowed := []) (excl1 := []) (excl2 := [])
      (by decide) (Or.inl rfl) (by decide) (by decide)
      hk1 hk60 (by decide) hk1 (by omega) (hpa_le (by decide) hk60) (by decide) (by decide)
      d13p60_b_ok
      (fun idx hidx hlt => by
        simpa using checkOddPrefixRangeChunkR_sound (by decide) (d13p60_all 0 (by decide)) idx (by omega) (by omega) (Nat.zero_le _) hlt)
      (fun hk => False.elim (by cases hk)) (fun hk => False.elim (by cases hk)) c
    cases hmem
  have h13m : ∀ k : ℕ, 1 ≤ k → k ≤ 60 → SyrOddCycleAny 13 (-1) k → False := fun k hk1 hk60 c => by
    obtain ⟨_, _, hmem⟩ := checkDirectSplitExcl_sound
      (k_lo := 1) (k_hi := 60) (B_in := 254) (B1 := 0) (B2 := 0)
      (K1 := 0) (K2 := 0) (cs_lo := 30) (bl_lo := 2) (cs1 := 1) (bl1 := 1)
      (cs2 := 1) (bl2 := 1) (N_in := 128) (N1_lo := 0) (N1_hi := 0)
      (N2_lo := 0) (N2_hi := 0) (allowed := []) (excl1 := []) (excl2 := [])
      (by decide) (Or.inr rfl) (by decide) (by decide)
      hk1 hk60 (by decide) hk1 (by omega) (hpa_le (by decide) hk60) (by decide) (by decide)
      d13m60_b_ok
      (fun idx hidx hlt => by
        simpa using checkOddPrefixRangeChunkR_sound (by decide) (d13m60_all 0 (by decide)) idx (by omega) (by omega) (Nat.zero_le _) hlt)
      (fun hk => False.elim (by cases hk)) (fun hk => False.elim (by cases hk)) c
    cases hmem
  have h15p_1 : syrStepFast 15 (decide ((1 : ℤ) = 1)) 1 = 1 := by decide
  have h15p : ∀ k : ℕ, 1 ≤ k → k ≤ 60 → ∀ c : SyrOddCycleAny 15 1 k, k = 1 ∧ c.x ⟨0, c.hk⟩ = 1 :=
    fun k hk1 hk60 c => by
      obtain ⟨i₀, _, hmem⟩ := checkDirectSplitExcl_sound
        (k_lo := 1) (k_hi := 60) (B_in := 1118) (B1 := 0) (B2 := 0)
        (K1 := 0) (K2 := 0) (cs_lo := 30) (bl_lo := 2) (cs1 := 1) (bl1 := 1)
        (cs2 := 1) (bl2 := 1) (N_in := 768) (N1_lo := 0) (N1_hi := 0)
        (N2_lo := 0) (N2_hi := 0) (allowed := [1]) (excl1 := []) (excl2 := [])
        (by decide) (Or.inl rfl) (by decide) (by decide)
        hk1 hk60 (by decide) hk1 (by omega) (hpa_le (by decide) hk60) (by decide) (by decide)
        d15p60_b_ok
        (fun idx hidx hlt => by
          let q := idx / 256
          have hq : q < 3 := by omega
          exact checkOddPrefixRangeChunkR_sound (by decide) (d15p60_all q hq) idx (by omega) (by omega) (Nat.zero_le _) hlt)
        (fun hk => False.elim (by cases hk)) (fun hk => False.elim (by cases hk)) c
      rw [List.mem_singleton] at hmem
      have hper := syrOddCycleAny_fixed1_eq_r (by decide) (Or.inl rfl) h15p_1 c i₀ hmem
      have hi0_eq : i₀ = ⟨0, c.hk⟩ := Fin.ext (by omega)
      rw [hi0_eq] at hper
      exact hper
  have h15m : ∀ k : ℕ, 1 ≤ k → k ≤ 60 → SyrOddCycleAny 15 (-1) k → False := fun k hk1 hk60 c => by
    obtain ⟨_, _, hmem⟩ := checkDirectSplitExcl_sound
      (k_lo := 1) (k_hi := 60) (B_in := 152) (B1 := 0) (B2 := 0)
      (K1 := 0) (K2 := 0) (cs_lo := 30) (bl_lo := 2) (cs1 := 1) (bl1 := 1)
      (cs2 := 1) (bl2 := 1) (N_in := 128) (N1_lo := 0) (N1_hi := 0)
      (N2_lo := 0) (N2_hi := 0) (allowed := []) (excl1 := []) (excl2 := [])
      (by decide) (Or.inr rfl) (by decide) (by decide)
      hk1 hk60 (by decide) hk1 (by omega) (hpa_le (by decide) hk60) (by decide) (by decide)
      d15m60_b_ok
      (fun idx hidx hlt => by
        simpa using checkOddPrefixRangeChunkR_sound (by decide) (d15m60_all 0 (by decide)) idx (by omega) (by omega) (Nat.zero_le _) hlt)
      (fun hk => False.elim (by cases hk)) (fun hk => False.elim (by cases hk)) c
    cases hmem
  have h17p : ∀ k : ℕ, 1 ≤ k → k ≤ 60 → SyrOddCycleAny 17 1 k → False := fun k hk1 hk60 c => by
    obtain ⟨_, _, hmem⟩ := checkDirectSplitExcl_sound
      (k_lo := 1) (k_hi := 60) (B_in := 332) (B1 := 0) (B2 := 0)
      (K1 := 0) (K2 := 0) (cs_lo := 30) (bl_lo := 2) (cs1 := 1) (bl1 := 1)
      (cs2 := 1) (bl2 := 1) (N_in := 256) (N1_lo := 0) (N1_hi := 0)
      (N2_lo := 0) (N2_hi := 0) (allowed := []) (excl1 := []) (excl2 := [])
      (by decide) (Or.inl rfl) (by decide) (by decide)
      hk1 hk60 (by decide) hk1 (by omega) (hpa_le (by decide) hk60) (by decide) (by decide)
      d17p60_b_ok
      (fun idx hidx hlt => by
        simpa using checkOddPrefixRangeChunkR_sound (by decide) (d17p60_all 0 (by decide)) idx (by omega) (by omega) (Nat.zero_le _) hlt)
      (fun hk => False.elim (by cases hk)) (fun hk => False.elim (by cases hk)) c
    cases hmem
  have h17m_1 : syrStepFast 17 (decide ((-1 : ℤ) = 1)) 1 = 1 := by decide
  have h17m : ∀ k : ℕ, 1 ≤ k → k ≤ 60 → ∀ c : SyrOddCycleAny 17 (-1) k, k = 1 ∧ c.x ⟨0, c.hk⟩ = 1 :=
    fun k hk1 hk60 c => by
      obtain ⟨i₀, _, hmem⟩ := checkDirectSplitExcl_sound
        (k_lo := 1) (k_hi := 60) (B_in := 169) (B1 := 0) (B2 := 0)
        (K1 := 0) (K2 := 0) (cs_lo := 30) (bl_lo := 2) (cs1 := 1) (bl1 := 1)
        (cs2 := 1) (bl2 := 1) (N_in := 128) (N1_lo := 0) (N1_hi := 0)
        (N2_lo := 0) (N2_hi := 0) (allowed := [1]) (excl1 := []) (excl2 := [])
        (by decide) (Or.inr rfl) (by decide) (by decide)
        hk1 hk60 (by decide) hk1 (by omega) (hpa_le (by decide) hk60) (by decide) (by decide)
        d17m60_b_ok
        (fun idx hidx hlt => by
          simpa using checkOddPrefixRangeChunkR_sound (by decide) (d17m60_all 0 (by decide)) idx (by omega) (by omega) (Nat.zero_le _) hlt)
        (fun hk => False.elim (by cases hk)) (fun hk => False.elim (by cases hk)) c
      rw [List.mem_singleton] at hmem
      have hper := syrOddCycleAny_fixed1_eq_r (by decide) (Or.inr rfl) h17m_1 c i₀ hmem
      have hi0_eq : i₀ = ⟨0, c.hk⟩ := Fin.ext (by omega)
      rw [hi0_eq] at hper
      exact hper
  have h19p : ∀ k : ℕ, 1 ≤ k → k ≤ 60 → SyrOddCycleAny 19 1 k → False := fun k hk1 hk60 c => by
    obtain ⟨_, _, hmem⟩ := checkDirectSplitExcl_sound
      (k_lo := 1) (k_hi := 60) (B_in := 38) (B1 := 0) (B2 := 0)
      (K1 := 0) (K2 := 0) (cs_lo := 30) (bl_lo := 2) (cs1 := 1) (bl1 := 1)
      (cs2 := 1) (bl2 := 1) (N_in := 32) (N1_lo := 0) (N1_hi := 0)
      (N2_lo := 0) (N2_hi := 0) (allowed := []) (excl1 := []) (excl2 := [])
      (by decide) (Or.inl rfl) (by decide) (by decide)
      hk1 hk60 (by decide) hk1 (by omega) (hpa_le (by decide) hk60) (by decide) (by decide)
      d19p60_b_ok
      (fun idx hidx hlt => by
        simpa using checkOddPrefixRangeChunkR_sound (by decide) (d19p60_all 0 (by decide)) idx (by omega) (by omega) (Nat.zero_le _) hlt)
      (fun hk => False.elim (by cases hk)) (fun hk => False.elim (by cases hk)) c
    cases hmem
  have h19m : ∀ k : ℕ, 1 ≤ k → k ≤ 60 → SyrOddCycleAny 19 (-1) k → False := fun k hk1 hk60 c => by
    obtain ⟨_, _, hmem⟩ := checkDirectSplitExcl_sound
      (k_lo := 1) (k_hi := 60) (B_in := 34) (B1 := 0) (B2 := 0)
      (K1 := 0) (K2 := 0) (cs_lo := 30) (bl_lo := 2) (cs1 := 1) (bl1 := 1)
      (cs2 := 1) (bl2 := 1) (N_in := 32) (N1_lo := 0) (N1_hi := 0)
      (N2_lo := 0) (N2_hi := 0) (allowed := []) (excl1 := []) (excl2 := [])
      (by decide) (Or.inr rfl) (by decide) (by decide)
      hk1 hk60 (by decide) hk1 (by omega) (hpa_le (by decide) hk60) (by decide) (by decide)
      d19m60_b_ok
      (fun idx hidx hlt => by
        simpa using checkOddPrefixRangeChunkR_sound (by decide) (d19m60_all 0 (by decide)) idx (by omega) (by omega) (Nat.zero_le _) hlt)
      (fun hk => False.elim (by cases hk)) (fun hk => False.elim (by cases hk)) c
    cases hmem
  refine ⟨h13p, ?_, h13m, ?_, h15p, ?_, ?_, h15m, ?_, h17p, ?_, h17m, ?_, ?_, h19p, ?_, h19m, ?_⟩
  · intro m C _ hK60
    obtain ⟨K_min, _, hK1, _, _, hdvd, _, c, _⟩ := axbMCycle_to_syrOddCycleAny_minOrbit (by decide) (by decide) (Or.inl rfl) C
    exact h13p K_min hK1 (le_trans (Nat.le_of_dvd (by omega) hdvd) hK60) c
  · intro m C _ hK60
    obtain ⟨K_min, _, hK1, _, _, hdvd, _, c, _⟩ := axbMCycle_to_syrOddCycleAny_minOrbit (by decide) (by decide) (Or.inr rfl) C
    exact h13m K_min hK1 (le_trans (Nat.le_of_dvd (by omega) hdvd) hK60) c
  · intro m C _ hK60
    obtain ⟨K_min, _, hK1, _, _, hdvd, _, c, hc0⟩ := axbMCycle_to_syrOddCycleAny_minOrbit (by decide) (by decide) (Or.inl rfl) C
    rw [← hc0]; exact (h15p K_min hK1 (le_trans (Nat.le_of_dvd (by omega) hdvd) hK60) c).2
  · intro m C hK2 hK60 hmin
    obtain ⟨c, _⟩ := axbMCycle_to_syrOddCycleAny_of_minPeriod (by decide) (by decide) (Or.inl rfl) C hmin
    obtain ⟨h1, _⟩ := h15p C.K (by omega) hK60 c; omega
  · intro m C _ hK60
    obtain ⟨K_min, _, hK1, _, _, hdvd, _, c, _⟩ := axbMCycle_to_syrOddCycleAny_minOrbit (by decide) (by decide) (Or.inr rfl) C
    exact h15m K_min hK1 (le_trans (Nat.le_of_dvd (by omega) hdvd) hK60) c
  · intro m C _ hK60
    obtain ⟨K_min, _, hK1, _, _, hdvd, _, c, _⟩ := axbMCycle_to_syrOddCycleAny_minOrbit (by decide) (by decide) (Or.inl rfl) C
    exact h17p K_min hK1 (le_trans (Nat.le_of_dvd (by omega) hdvd) hK60) c
  · intro m C _ hK60
    obtain ⟨K_min, _, hK1, _, _, hdvd, _, c, hc0⟩ := axbMCycle_to_syrOddCycleAny_minOrbit (by decide) (by decide) (Or.inr rfl) C
    rw [← hc0]; exact (h17m K_min hK1 (le_trans (Nat.le_of_dvd (by omega) hdvd) hK60) c).2
  · intro m C hK2 hK60 hmin
    obtain ⟨c, _⟩ := axbMCycle_to_syrOddCycleAny_of_minPeriod (by decide) (by decide) (Or.inr rfl) C hmin
    obtain ⟨h1, _⟩ := h17m C.K (by omega) hK60 c; omega
  · intro m C _ hK60
    obtain ⟨K_min, _, hK1, _, _, hdvd, _, c, _⟩ := axbMCycle_to_syrOddCycleAny_minOrbit (by decide) (by decide) (Or.inl rfl) C
    exact h19p K_min hK1 (le_trans (Nat.le_of_dvd (by omega) hdvd) hK60) c
  · intro m C _ hK60
    obtain ⟨K_min, _, hK1, _, _, hdvd, _, c, _⟩ := axbMCycle_to_syrOddCycleAny_minOrbit (by decide) (by decide) (Or.inr rfl) C
    exact h19m K_min hK1 (le_trans (Nat.le_of_dvd (by omega) hdvd) hK60) c

end DirectReturnFourHundredAndHigherA


/-!
## §3. Extended Unbounded `C.K = 3, 4` Across `[30,003..125,001]` (`95,000` Signs) & Complete `[3..125,001]` Closure
-/

section UnboundedThirtyToHundredTwentyFiveThousandK3AndK4

/-- Exact `k = 1` fixed-point `{1}` census across `30,003 ≤ a ≤ 125,001`:
ONLY `2^{15} ± 1` (`32767+, 32769-`) and `2^{16} ± 1` (`65535+, 65537-`). -/
theorem unbounded_k1_30003_to_125001_exact :
    ∀ a : ℕ, 30003 ≤ a → a ≤ 125001 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ c : SyrOddCycleAny a b 1,
        c.x ⟨0, c.hk⟩ = 1 ∧
        ((a = 32767 ∧ b = 1) ∨ (a = 32769 ∧ b = -1) ∨
         (a = 65535 ∧ b = 1) ∨ (a = 65537 ∧ b = -1)) := by
  intro a ha30003 ha125001 _ b hb c
  obtain ⟨hx1, heq⟩ := syrOddCycleAny_k1_min_one (by omega) hb c
  refine ⟨hx1, ?_⟩
  let v := c.v ⟨0, c.hk⟩
  change (a : ℤ) + b = ((2 ^ v : ℕ) : ℤ) at heq
  have hv_lt : v ≤ 16 := by
    by_contra hgt
    have hv17 : 17 ≤ v := by omega
    have hpow : (131072 : ℕ) ≤ 2 ^ v := by
      have h17 : (2 : ℕ) ^ 17 = 131072 := by decide
      rw [← h17]; exact Nat.pow_le_pow_right (by decide) hv17
    have hpowZ : (131072 : ℤ) ≤ ((2 ^ v : ℕ) : ℤ) := by exact_mod_cast hpow
    omega
  rcases hb with rfl | rfl <;> (interval_cases v <;> norm_num at heq <;> omega)

def checkK2_125k (j : ℕ) : Bool :=
  let a := 2 * j + 30003
  if a ≤ 125001 then checkFixedKSignR a true 2 4 && checkFixedKSignR a false 2 4 else true

def checkK3_125k (j : ℕ) : Bool :=
  let a := 2 * j + 30003
  if a ≤ 125001 then checkFixedKSignR a true 3 3 && checkFixedKSignR a false 3 3 else true

def checkK4_125k (j : ℕ) : Bool :=
  let a := 2 * j + 30003
  if a ≤ 125001 then checkFixedKSignR a true 4 6 && checkFixedKSignR a false 4 6 else true

private lemma k2_125k_c0 : allTreeR checkK2_125k 12 0 = true := by decide
private lemma k2_125k_c1 : allTreeR checkK2_125k 12 4096 = true := by decide
private lemma k2_125k_c2 : allTreeR checkK2_125k 12 8192 = true := by decide
private lemma k2_125k_c3 : allTreeR checkK2_125k 12 12288 = true := by decide
private lemma k2_125k_c4 : allTreeR checkK2_125k 12 16384 = true := by decide
private lemma k2_125k_c5 : allTreeR checkK2_125k 12 20480 = true := by decide
private lemma k2_125k_c6 : allTreeR checkK2_125k 12 24576 = true := by decide
private lemma k2_125k_c7 : allTreeR checkK2_125k 12 28672 = true := by decide
private lemma k2_125k_c8 : allTreeR checkK2_125k 12 32768 = true := by decide
private lemma k2_125k_c9 : allTreeR checkK2_125k 12 36864 = true := by decide
private lemma k2_125k_c10 : allTreeR checkK2_125k 12 40960 = true := by decide
private lemma k2_125k_c11 : allTreeR checkK2_125k 12 45056 = true := by decide
private lemma k2_125k_all (m : ℕ) (hm : m < 12) :
    allTreeR checkK2_125k 12 (4096 * m) = true := by
  match m with
  | 0 => exact k2_125k_c0
  | 1 => exact k2_125k_c1
  | 2 => exact k2_125k_c2
  | 3 => exact k2_125k_c3
  | 4 => exact k2_125k_c4
  | 5 => exact k2_125k_c5
  | 6 => exact k2_125k_c6
  | 7 => exact k2_125k_c7
  | 8 => exact k2_125k_c8
  | 9 => exact k2_125k_c9
  | 10 => exact k2_125k_c10
  | 11 => exact k2_125k_c11
  | _ + 12 => omega

private lemma k3_125k_c0 : allTreeR checkK3_125k 12 0 = true := by decide
private lemma k3_125k_c1 : allTreeR checkK3_125k 12 4096 = true := by decide
private lemma k3_125k_c2 : allTreeR checkK3_125k 12 8192 = true := by decide
private lemma k3_125k_c3 : allTreeR checkK3_125k 12 12288 = true := by decide
private lemma k3_125k_c4 : allTreeR checkK3_125k 12 16384 = true := by decide
private lemma k3_125k_c5 : allTreeR checkK3_125k 12 20480 = true := by decide
private lemma k3_125k_c6 : allTreeR checkK3_125k 12 24576 = true := by decide
private lemma k3_125k_c7 : allTreeR checkK3_125k 12 28672 = true := by decide
private lemma k3_125k_c8 : allTreeR checkK3_125k 12 32768 = true := by decide
private lemma k3_125k_c9 : allTreeR checkK3_125k 12 36864 = true := by decide
private lemma k3_125k_c10 : allTreeR checkK3_125k 12 40960 = true := by decide
private lemma k3_125k_c11 : allTreeR checkK3_125k 12 45056 = true := by decide
private lemma k3_125k_all (m : ℕ) (hm : m < 12) :
    allTreeR checkK3_125k 12 (4096 * m) = true := by
  match m with
  | 0 => exact k3_125k_c0
  | 1 => exact k3_125k_c1
  | 2 => exact k3_125k_c2
  | 3 => exact k3_125k_c3
  | 4 => exact k3_125k_c4
  | 5 => exact k3_125k_c5
  | 6 => exact k3_125k_c6
  | 7 => exact k3_125k_c7
  | 8 => exact k3_125k_c8
  | 9 => exact k3_125k_c9
  | 10 => exact k3_125k_c10
  | 11 => exact k3_125k_c11
  | _ + 12 => omega

private lemma k4_125k_c0 : allTreeR checkK4_125k 12 0 = true := by decide
private lemma k4_125k_c1 : allTreeR checkK4_125k 12 4096 = true := by decide
private lemma k4_125k_c2 : allTreeR checkK4_125k 12 8192 = true := by decide
private lemma k4_125k_c3 : allTreeR checkK4_125k 12 12288 = true := by decide
private lemma k4_125k_c4 : allTreeR checkK4_125k 12 16384 = true := by decide
private lemma k4_125k_c5 : allTreeR checkK4_125k 12 20480 = true := by decide
private lemma k4_125k_c6 : allTreeR checkK4_125k 12 24576 = true := by decide
private lemma k4_125k_c7 : allTreeR checkK4_125k 12 28672 = true := by decide
private lemma k4_125k_c8 : allTreeR checkK4_125k 12 32768 = true := by decide
private lemma k4_125k_c9 : allTreeR checkK4_125k 12 36864 = true := by decide
private lemma k4_125k_c10 : allTreeR checkK4_125k 12 40960 = true := by decide
private lemma k4_125k_c11 : allTreeR checkK4_125k 12 45056 = true := by decide
private lemma k4_125k_all (m : ℕ) (hm : m < 12) :
    allTreeR checkK4_125k 12 (4096 * m) = true := by
  match m with
  | 0 => exact k4_125k_c0
  | 1 => exact k4_125k_c1
  | 2 => exact k4_125k_c2
  | 3 => exact k4_125k_c3
  | 4 => exact k4_125k_c4
  | 5 => exact k4_125k_c5
  | 6 => exact k4_125k_c6
  | 7 => exact k4_125k_c7
  | 8 => exact k4_125k_c8
  | 9 => exact k4_125k_c9
  | 10 => exact k4_125k_c10
  | 11 => exact k4_125k_c11
  | _ + 12 => omega


/-- Empty `k = 2` census across `[30,003..125,001]` (`95,000` sign-cases, `max B_min = 21` at `46341x - 1`):
ZERO `SyrOddCycleAny a b 2` cycles exist anywhere in `ℕ`! -/
theorem unbounded_k2_30003_to_125001_empty :
    ∀ a : ℕ, 30003 ≤ a → a ≤ 125001 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 2 → False := by
  have hpow : (125001 : ℕ) ^ 2 < ((2 ^ 256) ^ 2) ^ 2 := by
    calc (125001 : ℕ) ^ 2 < (2 ^ 17) ^ 2 := Nat.pow_lt_pow_left (by decide) (by decide)
      _ = 2 ^ 34 := by rw [← pow_mul]
      _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by decide)
      _ ≤ ((2 ^ 256) ^ 2) ^ 2 := by
        calc (2 : ℕ) ^ 256 ≤ (2 ^ 256) ^ 2 := Nat.le_self_pow (by decide) _
          _ ≤ ((2 ^ 256) ^ 2) ^ 2 := Nat.le_self_pow (by decide) _
  apply empty_fixedKR_of_range 30003 125001 2 4 (by decide) hpow (by decide) (by decide) (by decide)
  intro a ha30003 ha125001 ha_odd
  let j := (a - 30003) / 2
  have ha_eq : 2 * j + 30003 = a := by omega
  let q := j / 4096
  have hq : q < 12 := by omega
  have hpj := allTreeR_sound checkK2_125k 12 (4096 * q) (by decide) (k2_125k_all q hq) (j - 4096 * q) (by omega)
  rw [show 4096 * q + (j - 4096 * q) = j by omega] at hpj
  dsimp [checkK2_125k] at hpj; rw [ha_eq] at hpj
  simpa [ha125001] using hpj

/-- **Pillar 3a (`Unbounded C.K = 3 Across [30,003..125,001]`, `95,000` Sign-Cases, ZERO PNT)**:
Across ALL `47,500` odd moduli `30,003 ≤ a ≤ 125,001` and BOTH signs `b ∈ {±1}` (`max B_min = 11` at `41285x + 1`),
there are **ZERO primitive `3`-odd-step cycles (`SyrOddCycleAny a b 3 → False`)**! -/
theorem unbounded_three_odd_step_30003_to_125001_complete :
    ∀ a : ℕ, 30003 ≤ a → a ≤ 125001 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 3 → False := by
  have hpow : (125001 : ℕ) ^ 3 < ((2 ^ 256) ^ 2) ^ 2 := by
    calc (125001 : ℕ) ^ 3 < (2 ^ 17) ^ 3 := Nat.pow_lt_pow_left (by decide) (by decide)
      _ = 2 ^ 51 := by rw [← pow_mul]
      _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by decide)
      _ ≤ ((2 ^ 256) ^ 2) ^ 2 := by
        calc (2 : ℕ) ^ 256 ≤ (2 ^ 256) ^ 2 := Nat.le_self_pow (by decide) _
          _ ≤ ((2 ^ 256) ^ 2) ^ 2 := Nat.le_self_pow (by decide) _
  apply empty_fixedKR_of_range 30003 125001 3 3 (by decide) hpow (by decide) (by decide) (by decide)
  intro a ha30003 ha125001 ha_odd
  let j := (a - 30003) / 2
  have ha_eq : 2 * j + 30003 = a := by omega
  let q := j / 4096
  have hq : q < 12 := by omega
  have hpj := allTreeR_sound checkK3_125k 12 (4096 * q) (by decide) (k3_125k_all q hq) (j - 4096 * q) (by omega)
  rw [show 4096 * q + (j - 4096 * q) = j by omega] at hpj
  dsimp [checkK3_125k] at hpj; rw [ha_eq] at hpj
  simpa [ha125001] using hpj

theorem unbounded_three_odd_step_axbMCycle_30003_to_125001 :
    (∀ a, 30003 ≤ a → a ≤ 125001 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 3 →
      (∀ t, 0 < t → t < C.S → compIterPM a b t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) → False) ∧
    (∀ a, 30003 ≤ a → a ≤ 125001 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 3 →
      C.t ⟨0, C.hm⟩ = 1 ∧
      ((a = 32767 ∧ b = 1) ∨ (a = 32769 ∧ b = -1) ∨
       (a = 65535 ∧ b = 1) ∨ (a = 65537 ∧ b = -1))) := by
  refine ⟨?_, ?_⟩
  · intro a ha30003 ha125001 ha_odd b hb m C hK hmin
    obtain ⟨c, _⟩ := axbMCycle_to_syrOddCycleAny_of_minPeriod (by omega) ha_odd hb C hmin
    rw [hK] at c
    exact unbounded_three_odd_step_30003_to_125001_complete a ha30003 ha125001 ha_odd b hb c
  · intro a ha30003 ha125001 ha_odd b hb m C hK
    obtain ⟨K_min, Q, hK1, _, hK_eq, hdvd, _, c, hc0⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by omega) ha_odd hb C
    rw [hK] at hK_eq hdvd
    have hK_le3 : K_min ≤ 3 := Nat.le_of_dvd (by decide) hdvd
    have hK_cases : K_min = 1 ∨ K_min = 3 := by
      interval_cases K_min <;> (first | exact Or.inl rfl | exact Or.inr rfl | omega)
    rcases hK_cases with rfl | rfl
    · obtain ⟨hx1, hab⟩ := unbounded_k1_30003_to_125001_exact a ha30003 ha125001 ha_odd b hb c
      exact ⟨by rw [← hc0, hx1], hab⟩
    · exact False.elim (unbounded_three_odd_step_30003_to_125001_complete a ha30003 ha125001 ha_odd b hb c)

/-- **Pillar 3b (`Unbounded C.K = 4 Across [30,003..125,001]`, `95,000` Sign-Cases, ZERO PNT)**:
Across ALL `47,500` odd moduli `30,003 ≤ a ≤ 125,001` and BOTH signs `b ∈ {±1}` (`max B_min = 80` at `55109x - 1`),
there are **ZERO primitive `4`-odd-step cycles (`SyrOddCycleAny a b 4 → False`)**! -/
theorem unbounded_four_odd_step_30003_to_125001_complete :
    ∀ a : ℕ, 30003 ≤ a → a ≤ 125001 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 4 → False := by
  have hpow : (125001 : ℕ) ^ 4 < ((2 ^ 256) ^ 2) ^ 2 := by
    calc (125001 : ℕ) ^ 4 < (2 ^ 17) ^ 4 := Nat.pow_lt_pow_left (by decide) (by decide)
      _ = 2 ^ 68 := by rw [← pow_mul]
      _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by decide)
      _ ≤ ((2 ^ 256) ^ 2) ^ 2 := by
        calc (2 : ℕ) ^ 256 ≤ (2 ^ 256) ^ 2 := Nat.le_self_pow (by decide) _
          _ ≤ ((2 ^ 256) ^ 2) ^ 2 := Nat.le_self_pow (by decide) _
  apply empty_fixedKR_of_range 30003 125001 4 6 (by decide) hpow (by decide) (by decide) (by decide)
  intro a ha30003 ha125001 ha_odd
  let j := (a - 30003) / 2
  have ha_eq : 2 * j + 30003 = a := by omega
  let q := j / 4096
  have hq : q < 12 := by omega
  have hpj := allTreeR_sound checkK4_125k 12 (4096 * q) (by decide) (k4_125k_all q hq) (j - 4096 * q) (by omega)
  rw [show 4096 * q + (j - 4096 * q) = j by omega] at hpj
  dsimp [checkK4_125k] at hpj; rw [ha_eq] at hpj
  simpa [ha125001] using hpj

theorem unbounded_four_odd_step_axbMCycle_30003_to_125001 :
    (∀ a, 30003 ≤ a → a ≤ 125001 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 4 →
      (∀ t, 0 < t → t < C.S → compIterPM a b t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) → False) ∧
    (∀ a, 30003 ≤ a → a ≤ 125001 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 4 →
      C.t ⟨0, C.hm⟩ = 1 ∧
      ((a = 32767 ∧ b = 1) ∨ (a = 32769 ∧ b = -1) ∨
       (a = 65535 ∧ b = 1) ∨ (a = 65537 ∧ b = -1))) := by
  refine ⟨?_, ?_⟩
  · intro a ha30003 ha125001 ha_odd b hb m C hK hmin
    obtain ⟨c, _⟩ := axbMCycle_to_syrOddCycleAny_of_minPeriod (by omega) ha_odd hb C hmin
    rw [hK] at c
    exact unbounded_four_odd_step_30003_to_125001_complete a ha30003 ha125001 ha_odd b hb c
  · intro a ha30003 ha125001 ha_odd b hb m C hK
    obtain ⟨K_min, Q, hK1, _, hK_eq, hdvd, _, c, hc0⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by omega) ha_odd hb C
    rw [hK] at hK_eq hdvd
    have hK_le4 : K_min ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    have hK_cases : K_min = 1 ∨ K_min = 2 ∨ K_min = 4 := by
      interval_cases K_min <;> (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | omega)
    rcases hK_cases with rfl | rfl | rfl
    · obtain ⟨hx1, hab⟩ := unbounded_k1_30003_to_125001_exact a ha30003 ha125001 ha_odd b hb c
      exact ⟨by rw [← hc0, hx1], hab⟩
    · exact False.elim (unbounded_k2_30003_to_125001_empty a ha30003 ha125001 ha_odd b hb c)
    · exact False.elim (unbounded_four_odd_step_30003_to_125001_complete a ha30003 ha125001 ha_odd b hb c)

/-- **Full Unbounded `C.K = 3` Closure Across `[3..125,001]` (`62,500` Odd Moduli = `125,000` Sign-Cases, ZERO PNT)**:
Unifies committed `[3..1,001]`, `[1,003..10,001]`, `[10,003..30,001]`, and new `[30,003..125,001]`:
- For EVERY `3 ≤ a ≤ 125,001` (`(a, b) ≠ (5, 1)`): **ZERO `SyrOddCycleAny a b 3`**;
- For `a = 5, b = 1`: ONLY `{13, 33, 83}` and `{17, 43, 27}`;
- Every minimal-period `C.K = 3` `AxbMCycle` (`(a, b) ≠ (5, 1)`) is `False`;
- ANY `AxbMCycle a b m` (`C.K = 3`, `3 ≤ a ≤ 125,001`) collapses strictly to `{1}` (`a + b = 2^v`) or `5+: [13, 33, 83, 17, 43, 27]`! -/
theorem unbounded_three_odd_step_3_to_125001_complete :
    (∀ a : ℕ, 3 ≤ a → a ≤ 125001 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ c : SyrOddCycleAny a b 3,
        a = 5 ∧ b = 1 ∧
        ((∃ i₀, c.x i₀ = 13 ∧ c.x (nextIdx c.hk i₀) = 33 ∧
            c.x (nextIdx c.hk (nextIdx c.hk i₀)) = 83) ∨
         (∃ i₀, c.x i₀ = 17 ∧ c.x (nextIdx c.hk i₀) = 43 ∧
            c.x (nextIdx c.hk (nextIdx c.hk i₀)) = 27))) ∧
    (∀ a : ℕ, 3 ≤ a → a ≤ 125001 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ¬ (a = 5 ∧ b = 1) → SyrOddCycleAny a b 3 → False) ∧
    (∀ a, 3 ≤ a → a ≤ 125001 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 3 →
      (∀ t, 0 < t → t < C.S → compIterPM a b t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) →
      a = 5 ∧ b = 1) ∧
    (∀ a, 3 ≤ a → a ≤ 125001 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 3 →
      C.t ⟨0, C.hm⟩ = 1 ∨ (a = 5 ∧ b = 1 ∧ C.t ⟨0, C.hm⟩ ∈ [13, 33, 83, 17, 43, 27])) := by
  have h1 : ∀ a : ℕ, 3 ≤ a → a ≤ 125001 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ c : SyrOddCycleAny a b 3,
        a = 5 ∧ b = 1 ∧
        ((∃ i₀, c.x i₀ = 13 ∧ c.x (nextIdx c.hk i₀) = 33 ∧
            c.x (nextIdx c.hk (nextIdx c.hk i₀)) = 83) ∨
         (∃ i₀, c.x i₀ = 17 ∧ c.x (nextIdx c.hk i₀) = 43 ∧
            c.x (nextIdx c.hk (nextIdx c.hk i₀)) = 27)) := by
    intro a ha3 ha125001 ha_odd b hb c
    have hsp : a ≤ 1001 ∨ (1003 ≤ a ∧ a ≤ 10001) ∨ (10003 ≤ a ∧ a ≤ 30001) ∨ (30003 ≤ a ∧ a ≤ 125001) := by omega
    rcases hsp with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact UnboundedThreeOddStepThousandAndDirectHundredZeroPNT.unbounded_three_odd_step_3_to_1001_complete.1
        a ha3 h ha_odd b hb ⟨c.hk, c.x, c.v, c.hx_pos, c.hx_odd, c.hx_inj, c.hv_pos, c.hstep⟩
    · exact False.elim (UnboundedUpToTenThousandAndDirectSixtyCyclesZeroPNT.unbounded_three_odd_step_1003_to_10001_complete
        a h1 h2 ha_odd b hb ⟨c.hk, c.x, c.v, c.hx_pos, c.hx_odd, c.hx_inj, c.hv_pos, c.hstep⟩)
    · exact False.elim (unbounded_three_odd_step_10003_to_30001_complete a h1 h2 ha_odd b hb c)
    · exact False.elim (unbounded_three_odd_step_30003_to_125001_complete a h1 h2 ha_odd b hb c)
  refine ⟨h1, ?_, ?_, ?_⟩
  · intro a ha3 ha125001 ha_odd b hb hne c
    obtain ⟨ha5, hb1, _⟩ := h1 a ha3 ha125001 ha_odd b hb c
    exact hne ⟨ha5, hb1⟩
  · intro a ha3 ha125001 ha_odd b hb m C hK hmin
    obtain ⟨c, _⟩ := axbMCycle_to_syrOddCycleAny_of_minPeriod ha3 ha_odd hb C hmin
    rw [hK] at c
    obtain ⟨ha5, hb1, _⟩ := h1 a ha3 ha125001 ha_odd b hb c
    exact ⟨ha5, hb1⟩
  · intro a ha3 ha125001 ha_odd b hb m C hK
    obtain ⟨K_min, Q, hK1, _, hK_eq, hdvd, _, c, hc0⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit ha3 ha_odd hb C
    rw [hK] at hK_eq hdvd
    have hK_le3 : K_min ≤ 3 := Nat.le_of_dvd (by decide) hdvd
    have hK_cases : K_min = 1 ∨ K_min = 3 := by
      interval_cases K_min <;> (first | exact Or.inl rfl | exact Or.inr rfl | omega)
    rcases hK_cases with rfl | rfl
    · left; rw [← hc0]; exact (syrOddCycleAny_k1_min_one ha3 hb c).1
    · right
      obtain ⟨rfl, rfl, ⟨i₀, h13, h33, h83⟩ | ⟨i₀, h17, h43, h27⟩⟩ := h1 a ha3 ha125001 ha_odd b hb c
      · refine ⟨rfl, rfl, ?_⟩; rw [← hc0]
        rcases k3_triple_eq_r c.hk i₀ h13 h33 h83 with h | h | h <;> rw [h] <;> decide
      · refine ⟨rfl, rfl, ?_⟩; rw [← hc0]
        rcases k3_triple_eq_r c.hk i₀ h17 h43 h27 with h | h | h <;> rw [h] <;> decide

/-- **Full Unbounded `C.K = 4` Closure Across `[3..125,001]` (`62,500` Odd Moduli = `125,000` Sign-Cases, ZERO PNT)**:
Unifies committed `[3..2,001]`, `[2,003..10,001]`, `[10,003..30,001]`, and new `[30,003..125,001]`:
- Across ALL `125,000` sign-cases `3 ≤ a ≤ 125,001`: **ZERO `SyrOddCycleAny a b 4`** and **ZERO minimal-period `C.K = 4` `AxbMCycle`s**;
- ANY `AxbMCycle a b m` (`C.K = 4`, `3 ≤ a ≤ 125,001`) collapses strictly to `{1}`, `3-: {5, 7}`, `5+: {1, 3}`, or `181+: {27, 611}, {35, 99}`
  (and for `2,003 ≤ a ≤ 125,001` strictly to `{1}`)! -/
theorem unbounded_four_odd_step_3_to_125001_complete :
    (∀ a : ℕ, 3 ≤ a → a ≤ 125001 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 4 → False) ∧
    (∀ a, 3 ≤ a → a ≤ 125001 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 4 →
      (∀ t, 0 < t → t < C.S → compIterPM a b t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) → False) ∧
    (∀ a, 3 ≤ a → a ≤ 125001 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 4 →
      C.t ⟨0, C.hm⟩ = 1 ∨
      (a = 3 ∧ b = -1 ∧ (C.t ⟨0, C.hm⟩ = 5 ∨ C.t ⟨0, C.hm⟩ = 7)) ∨
      (a = 5 ∧ b = 1 ∧ (C.t ⟨0, C.hm⟩ = 1 ∨ C.t ⟨0, C.hm⟩ = 3)) ∨
      (a = 181 ∧ b = 1 ∧
        (C.t ⟨0, C.hm⟩ = 27 ∨ C.t ⟨0, C.hm⟩ = 611 ∨ C.t ⟨0, C.hm⟩ = 35 ∨ C.t ⟨0, C.hm⟩ = 99))) ∧
    (∀ a, 2003 ≤ a → a ≤ 125001 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 4 → C.t ⟨0, C.hm⟩ = 1) := by
  have hsyr : ∀ a : ℕ, 3 ≤ a → a ≤ 125001 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 4 → False := by
    intro a ha3 ha125001 ha_odd b hb c
    have hsp : a ≤ 2001 ∨ (2003 ≤ a ∧ a ≤ 10001) ∨ (10003 ≤ a ∧ a ≤ 30001) ∨ (30003 ≤ a ∧ a ≤ 125001) := by omega
    rcases hsp with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact UnboundedFourToEightCyclesAndTwoHundredToThreeFiftyZeroPNT.unbounded_four_odd_step_3_to_2001_complete
        a ha3 h ha_odd b hb ⟨c.hk, c.x, c.v, c.hx_pos, c.hx_odd, c.hx_inj, c.hv_pos, c.hstep⟩
    · exact UnboundedUpToTenThousandAndDirectSixtyCyclesZeroPNT.unbounded_four_odd_step_2003_to_10001_complete
        a h1 h2 ha_odd b hb ⟨c.hk, c.x, c.v, c.hx_pos, c.hx_odd, c.hx_inj, c.hv_pos, c.hstep⟩
    · exact unbounded_four_odd_step_10003_to_30001_complete a h1 h2 ha_odd b hb c
    · exact unbounded_four_odd_step_30003_to_125001_complete a h1 h2 ha_odd b hb c
  refine ⟨hsyr, ?_, ?_, ?_⟩
  · intro a ha3 ha125001 ha_odd b hb m C hK hmin
    obtain ⟨c, _⟩ := axbMCycle_to_syrOddCycleAny_of_minPeriod ha3 ha_odd hb C hmin
    rw [hK] at c
    exact hsyr a ha3 ha125001 ha_odd b hb c
  · intro a ha3 ha125001 ha_odd b hb m C hK
    have hsp : a ≤ 2001 ∨ (2003 ≤ a ∧ a ≤ 10001) ∨ (10003 ≤ a ∧ a ≤ 30001) ∨ (30003 ≤ a ∧ a ≤ 125001) := by omega
    rcases hsp with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact UnboundedFourToEightCyclesAndTwoHundredToThreeFiftyZeroPNT.unbounded_four_odd_step_axbMCycle_3_to_2001.2
        a ha3 h ha_odd b hb m C hK
    · exact Or.inl (UnboundedUpToTenThousandAndDirectSixtyCyclesZeroPNT.unbounded_four_odd_step_axbMCycle_2003_to_10001.2
        a h1 h2 ha_odd b hb m C hK).1
    · exact Or.inl (unbounded_four_odd_step_axbMCycle_10003_to_30001.2 a h1 h2 ha_odd b hb m C hK).1
    · exact Or.inl (unbounded_four_odd_step_axbMCycle_30003_to_125001.2 a h1 h2 ha_odd b hb m C hK).1
  · intro a ha2003 ha125001 ha_odd b hb m C hK
    have hsp : a ≤ 10001 ∨ (10003 ≤ a ∧ a ≤ 30001) ∨ (30003 ≤ a ∧ a ≤ 125001) := by omega
    rcases hsp with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (UnboundedUpToTenThousandAndDirectSixtyCyclesZeroPNT.unbounded_four_odd_step_axbMCycle_2003_to_10001.2
        a ha2003 h ha_odd b hb m C hK).1
    · exact (unbounded_four_odd_step_axbMCycle_10003_to_30001.2 a h1 h2 ha_odd b hb m C hK).1
    · exact (unbounded_four_odd_step_axbMCycle_30003_to_125001.2 a h1 h2 ha_odd b hb m C hK).1

end UnboundedThirtyToHundredTwentyFiveThousandK3AndK4

/-!
## §4. Master Capstone (`Unbounded C.K = 13..15`, Direct-Return `≤ 400`, & `K = 3, 4 ≤ 125,001`, ZERO PNT)
-/

section UnboundedThirteenToFifteenAndFourHundredDirectMaster

/-- **Master Capstone (`Unbounded C.K = 13..15`, `5x±1 ≤ 400` / `7x±1 ≤ 250` / `13..19x±1 ≤ 60`, & `K = 3, 4 [3..125,001]`, ZERO PNT)**:
Unifies ALL four pillars:
1. Unbounded `C.K = 13 [5..51]` (`48` signs -> ONLY `{1}`), `C.K = 14 [5..61]` (`58` signs -> ZERO primitive `7`- & `14`-cycles, ONLY `{1}` or `5+:{1,3}`), and `C.K = 15 [5..41]` (`38` signs -> ONLY `{1}` or `5+:{13,33,83},{17,43,27}`).
2. Deep direct-return `5x ± 1 (1 ≤ C.K ≤ 400)`, `7x ± 1 (1 ≤ C.K ≤ 250)`, and `13..19x ± 1 (1 ≤ C.K ≤ 60)` (`8` signs).
3. Extended unbounded `C.K = 3, 4` across `[30,003..125,001]` (`95,000` sign-cases -> ONLY `{1}` at `32767+, 32769-, 65535+, 65537-`) and complete unified `[3..125,001]` (`125,000` sign-cases) closures! -/
theorem unbounded_thirteen_to_fifteen_and_four_hundred_direct_master :
    (∀ a : ℕ, 5 ≤ a → a ≤ 51 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 13 → False) ∧
    (∀ a : ℕ, 5 ≤ a → a ≤ 61 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 14 → False) ∧
    (∀ a : ℕ, 5 ≤ a → a ≤ 41 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 15 → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 5 1 m, 4 ≤ C.K → C.K ≤ 400 →
      (∀ t, 0 < t → t < C.S → compIterPM 5 1 t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 5 (-1) m, 2 ≤ C.K → C.K ≤ 400 →
      (∀ t, 0 < t → t < C.S → compIterPM 5 (-1) t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 7 1 m, 1 ≤ C.K → C.K ≤ 250 → C.t ⟨0, C.hm⟩ = 1) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 7 (-1) m, 1 ≤ C.K → C.K ≤ 250 → False) ∧
    ((∀ m : ℕ, ∀ C : AxbMCycle 15 1 m, 1 ≤ C.K → C.K ≤ 60 → C.t ⟨0, C.hm⟩ = 1) ∧
     (∀ m : ℕ, ∀ C : AxbMCycle 17 (-1) m, 1 ≤ C.K → C.K ≤ 60 → C.t ⟨0, C.hm⟩ = 1) ∧
     (∀ m : ℕ, ∀ C : AxbMCycle 13 1 m, 1 ≤ C.K → C.K ≤ 60 → False) ∧
     (∀ m : ℕ, ∀ C : AxbMCycle 19 (-1) m, 1 ≤ C.K → C.K ≤ 60 → False)) ∧
    (∀ a : ℕ, 30003 ≤ a → a ≤ 125001 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 3 → False) ∧
    (∀ a : ℕ, 30003 ≤ a → a ≤ 125001 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 4 → False) ∧
    (∀ a : ℕ, 3 ≤ a → a ≤ 125001 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 4 → False) :=
  ⟨unbounded_thirteen_odd_step_5_to_51_complete,
   unbounded_fourteen_odd_step_5_to_61_complete,
   unbounded_fifteen_odd_step_5_to_41_complete,
   five_x_pm_one_le_400_complete.2.2.1,
   five_x_pm_one_le_400_complete.2.2.2.2.2,
   seven_x_pm_one_le_250_complete.2.1,
   seven_x_pm_one_le_250_complete.2.2.2.2,
   ⟨thirteen_to_nineteen_le_60_complete.2.2.2.2.2.1,
    thirteen_to_nineteen_le_60_complete.2.2.2.2.2.2.2.2.2.2.2.2.1,
    thirteen_to_nineteen_le_60_complete.2.1,
    thirteen_to_nineteen_le_60_complete.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩,
   unbounded_three_odd_step_30003_to_125001_complete,
   unbounded_four_odd_step_30003_to_125001_complete,
   unbounded_four_odd_step_3_to_125001_complete.1⟩

end UnboundedThirteenToFifteenAndFourHundredDirectMaster

end UnboundedThirteenToFifteenAndFourHundredDirectZeroPNT

end
