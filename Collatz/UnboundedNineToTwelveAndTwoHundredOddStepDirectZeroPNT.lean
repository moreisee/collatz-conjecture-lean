module

public import Collatz.FiveAndSevenXOneTwoAndThreeCycles

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Unbounded `C.K = 9..12`, Deep Direct-Return (`5x±1 ≤ 200`, `7x±1 ≤ 150`, `9x±1 ≤ 80`, `11x±1 ≤ 100`), & `C.K = 3, 4` to `30,001` (ZERO PNT)

This standalone module formalizes pure-`ℕ` unbounded & direct-return cycle eliminations from Reports
`EI..EN` strictly within standard Lean foundations (`{propext, Classical.choice, Quot.sound}`),
ZERO Baker, ZERO Rhin, ZERO Route-C, ZERO `N₀`-sieve, default heartbeats, and targeted `Mathlib` imports:

1. **§1 — Complete Unbounded `C.K = 9..12` Elementary Closures (`[EI2]..[EN4]`, ZERO PNT)**:
   - `unbounded_nine_odd_step_axbMCycle_103_to_251` & `unbounded_nine_odd_step_axbMCycle_5_to_251`:
     ZERO `SyrOddCycleAny a b 9` across `[103..251]` (`150` signs -> ONLY `{1}` at `127+, 129-`) and full `[5..251]` (`248` signs).
   - `unbounded_ten_odd_step_axbMCycle_5_to_501`: ZERO `SyrOddCycleAny a b 10` across ALL `498` signs `5 ≤ a ≤ 501`
     (`max B_min = 253`), ZERO minimal-period `C.K = 10` `AxbMCycle`s, and every `AxbMCycle` (`C.K = 10`)
     collapses strictly to `{1}`, `5+:{1,3}`, or `181+:{27,611},{35,99}` (`a ≠ 181` ONLY `{1}` or `5+:{1,3}`).
   - `unbounded_eleven_odd_step_axbMCycle_5_to_101`: ZERO `SyrOddCycleAny a b 11` across `98` signs (`max B_min = 44`);
     every `AxbMCycle` (`C.K = 11`) collapses strictly to `{1}`.
   - `unbounded_twelve_odd_step_axbMCycle_5_to_61`: ZERO `SyrOddCycleAny a b 12` across `58` signs (`max B_min = 58`);
     every `AxbMCycle` (`C.K = 12`) collapses strictly to `{1}` or `5+:{1,3},{13,33,83},{17,43,27}`.

2. **§2 — Deep Direct-Return Elementary Completions (`1 ≤ C.K ≤ 200` / `150` / `80` / `100`)**:
   - `five_x_pm_one_le_200_complete`: `5x + 1` (`B_max = 2,728`) ONLY `{1,3}, {13,33,83}, {17,43,27}`;
     `5x - 1` (`B_max = 28,050` at `k = 146`, `k ≠ 146` `B_max = 3,242`) ONLY `{1}`.
   - `seven_x_pm_one_le_150_complete`: `7x + 1` (`B_max = 3,927` at `k = 135`) ONLY `{1}`;
     `7x - 1` (`B_max = 13,321` at `k = 109`) `False`.
   - `nine_x_pm_one_le_80_complete`: `9x + 1` (`B_max = 557`) `False`; `9x - 1` (`B_max = 1,411`) ONLY `{1}`.
   - `eleven_x_pm_one_le_100_complete`: `11x + 1` (`B_max = 4,711` at `k ∈ {37, 74}`) and `11x - 1` (`B_max = 530`) BOTH `False`.

3. **§3 — Extended Unbounded `C.K = 3, 4` Across `[10,003..30,001]` (`20,000` Moduli = `40,000` Signs)**:
   - `unbounded_three_odd_step_10003_to_30001_complete` & `unbounded_four_odd_step_10003_to_30001_complete`:
     ZERO primitive `3`-cycles or `4`-cycles across ALL `20,000` signs each; every `AxbMCycle` (`C.K ∈ {3, 4}`)
     collapses strictly to `{1}` at `16383+, 16385-`.

4. **§4 — Master Capstone**:
   - `unbounded_nine_to_twelve_and_two_hundred_direct_master`.
-/

@[expose] public section

namespace UnboundedNineToTwelveAndTwoHundredOddStepDirectZeroPNT

open FiveAndSevenXOneTwoAndThreeCycles

/-!
## §0. Pure-`ℕ` Unbounded & Outlier-Split High-`B` Direct-Return Engine + Bidirectional `AxbMCycle` Bridge
-/

section UnboundedAndDirectTenKEngine

/-- Positive odd-step `ax + b` cycle of exact length `k ≥ 1` with pairwise distinct odd elements. -/
structure SyrOddCycleAny (a : ℕ) (b : ℤ) (k : ℕ) where
  hk : 1 ≤ k
  x : Fin k → ℕ
  v : Fin k → ℕ
  hx_pos : ∀ i, 1 ≤ x i
  hx_odd : ∀ i, x i % 2 = 1
  hx_inj : Function.Injective x
  hv_pos : ∀ i, 1 ≤ v i
  hstep : ∀ i, (a : ℤ) * (x i : ℤ) + b =
    ((2 ^ v i * x (nextIdx (by omega) i) : ℕ) : ℤ)

/-- Pure-`ℕ` structural `2`-valuation stripping with explicit fuel. -/
def oddPartFuel : ℕ → ℕ → ℕ
  | 0, n => n
  | fuel + 1, n => if n % 2 = 0 then oddPartFuel fuel (n / 2) else n

/-- Pure-`ℕ` Syracuse step `n ↦ (a * n ± 1) / 2^{v₂(a*n ± 1)}`. -/
def syrStepFast (a : ℕ) (isPlus : Bool) (n : ℕ) : ℕ :=
  let y := if isPlus then a * n + 1 else a * n - 1
  oddPartFuel (a * n + 1) y

theorem oddPartFuel_pow_two_mul :
    ∀ s fuel x : ℕ, s ≤ fuel → x % 2 = 1 → oddPartFuel fuel (2 ^ s * x) = x := by
  intro s
  induction s with
  | zero =>
    intro fuel x _ hx
    cases fuel with
    | zero => simp [oddPartFuel]
    | succ fuel =>
      unfold oddPartFuel
      rw [pow_zero, one_mul]
      have hnot : x % 2 ≠ 0 := by omega
      simp [hnot]
  | succ s ih =>
    intro fuel x hsf hx
    cases fuel with
    | zero => omega
    | succ fuel =>
      unfold oddPartFuel
      have hev : (2 ^ (s + 1) * x) % 2 = 0 := by
        rw [pow_succ', mul_assoc]
        exact Nat.mul_mod_right 2 (2 ^ s * x)
      have hdiv : (2 ^ (s + 1) * x) / 2 = 2 ^ s * x := by
        rw [pow_succ', mul_assoc]
        exact Nat.mul_div_right (2 ^ s * x) (by decide)
      simp only [hev, ↓reduceIte, hdiv]
      exact ih fuel x (by omega) hx

theorem syrOddCycleAny_step_syrStepFast {a k : ℕ} {b : ℤ} (_ha : 3 ≤ a) (hb : b = 1 ∨ b = -1)
    (c : SyrOddCycleAny a b k) (i : Fin k) :
    syrStepFast a (decide (b = 1)) (c.x i) = c.x (nextIdx c.hk i) := by
  unfold syrStepFast
  have hcyc := c.hstep i
  have hxpos : 1 ≤ c.x i := c.hx_pos i
  have hy_eq : (if decide (b = 1) then a * c.x i + 1 else a * c.x i - 1) =
      2 ^ c.v i * c.x (nextIdx c.hk i) := by
    rcases hb with rfl | rfl
    · simp only [decide_true, ↓reduceIte]
      have hz : ((a * c.x i + 1 : ℕ) : ℤ) =
          ((2 ^ c.v i * c.x (nextIdx c.hk i) : ℕ) : ℤ) := by
        push_cast; exact hcyc
      exact_mod_cast hz
    · have hdec : decide ((-1 : ℤ) = 1) = false := by decide
      simp only [hdec, Bool.false_eq_true, ↓reduceIte]
      have hge1 : 1 ≤ a * c.x i := by nlinarith
      have hz : ((a * c.x i - 1 : ℕ) : ℤ) =
          ((2 ^ c.v i * c.x (nextIdx c.hk i) : ℕ) : ℤ) := by
        have hsub : ((a * c.x i - 1 : ℕ) : ℤ) = (a : ℤ) * (c.x i : ℤ) + (-1 : ℤ) := by omega
        rw [hsub]
        exact hcyc
      exact_mod_cast hz
  have hle : c.v i ≤ a * c.x i + 1 := by
    have hv_pow : c.v i < 2 ^ c.v i := Nat.lt_two_pow_self
    have hnext : 1 ≤ c.x (nextIdx c.hk i) := c.hx_pos _
    have hle1 : 2 ^ c.v i ≤ a * c.x i + 1 := by
      have hle0 : 2 ^ c.v i ≤ 2 ^ c.v i * c.x (nextIdx c.hk i) := Nat.le_mul_of_pos_right _ hnext
      rw [← hy_eq] at hle0
      split_ifs at hle0 <;> omega
    omega
  rw [hy_eq]
  exact oddPartFuel_pow_two_mul (c.v i) (a * c.x i + 1) (c.x (nextIdx c.hk i)) hle (c.hx_odd _)

def xSeqAny {a k : ℕ} {b : ℤ} (c : SyrOddCycleAny a b k) (r : ℕ) : ℕ :=
  c.x ⟨r % k, Nat.mod_lt _ c.hk⟩

def vSeqAny {a k : ℕ} {b : ℤ} (c : SyrOddCycleAny a b k) (r : ℕ) : ℕ :=
  c.v ⟨r % k, Nat.mod_lt _ c.hk⟩

def sSumAny {a k : ℕ} {b : ℤ} (c : SyrOddCycleAny a b k) (r : ℕ) : ℕ :=
  ∑ j ∈ Finset.range r, vSeqAny c j

private lemma xSeqAny_step {a k : ℕ} {b : ℤ} (c : SyrOddCycleAny a b k) (r : ℕ) :
    (a : ℤ) * (xSeqAny c r : ℤ) + b = ((2 ^ vSeqAny c r * xSeqAny c (r + 1) : ℕ) : ℤ) := by
  let idx : Fin k := ⟨r % k, Nat.mod_lt _ c.hk⟩
  have hnext : nextIdx c.hk idx = ⟨(r + 1) % k, Nat.mod_lt _ c.hk⟩ := by
    ext; exact Nat.mod_add_mod r k 1
  have h := c.hstep idx
  dsimp [xSeqAny, vSeqAny] at *
  rwa [hnext] at h

private lemma xSeqAny_plus_lower {a k : ℕ} (ha : 1 ≤ a) (c : SyrOddCycleAny a 1 k) :
    ∀ r : ℕ, 1 ≤ r → a ^ r * xSeqAny c 0 < 2 ^ sSumAny c r * xSeqAny c r := by
  intro r hr
  induction r with
  | zero => omega
  | succ r ih =>
    have hs : sSumAny c (r + 1) = sSumAny c r + vSeqAny c r := Finset.sum_range_succ _ _
    have hstep_nat : a * xSeqAny c r + 1 = 2 ^ vSeqAny c r * xSeqAny c (r + 1) := by
      exact_mod_cast xSeqAny_step c r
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

private lemma xSeqAny_plus_upper {a k B : ℕ} (c : SyrOddCycleAny a 1 k) (hB : ∀ i, B ≤ c.x i) :
    ∀ r : ℕ, 2 ^ sSumAny c r * B ^ r * xSeqAny c r ≤ (a * B + 1) ^ r * xSeqAny c 0 := by
  intro r
  induction r with
  | zero => simp [sSumAny]
  | succ r ih =>
    have hs : sSumAny c (r + 1) = sSumAny c r + vSeqAny c r := Finset.sum_range_succ _ _
    have hstep_nat : a * xSeqAny c r + 1 = 2 ^ vSeqAny c r * xSeqAny c (r + 1) := by
      exact_mod_cast xSeqAny_step c r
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

private lemma xSeqAny_minus_upper {a k : ℕ} (ha : 1 ≤ a) (c : SyrOddCycleAny a (-1) k) :
    ∀ r : ℕ, 1 ≤ r → 2 ^ sSumAny c r * xSeqAny c r < a ^ r * xSeqAny c 0 := by
  intro r hr
  induction r with
  | zero => omega
  | succ r ih =>
    have hs : sSumAny c (r + 1) = sSumAny c r + vSeqAny c r := Finset.sum_range_succ _ _
    have hxpos : 1 ≤ xSeqAny c r := c.hx_pos _
    have hge1 : 1 ≤ a * xSeqAny c r := by nlinarith
    have hstep_nat : 2 ^ vSeqAny c r * xSeqAny c (r + 1) + 1 = a * xSeqAny c r := by
      have h := xSeqAny_step c r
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

private lemma xSeqAny_minus_lower {a k B : ℕ} (ha : 1 ≤ a) (_hB_pos : 1 ≤ B)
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
      have h := xSeqAny_step c r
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

/-- `O(log₂ N / 16)` kernel `2^16`-step jumper for `ceilLog2`. -/
def ceilLog2Jump16 (N : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, K, p2 => (K, p2)
  | fuel + 1, K, p2 =>
    if N < p2 * 65536 then (K, p2)
    else ceilLog2Jump16 N fuel (K + 16) (p2 * 65536)

/-- Pure-`ℕ` `2`-step finish for `ceil(log₂(N + 1))`. -/
def ceilLog2PairAux (N : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, K, p2 => (K, p2)
  | fuel + 1, K, p2 =>
    if N < p2 then (K, p2)
    else ceilLog2PairAux N fuel (K + 1) (p2 * 2)

/-- Shallow-depth `ceil(log₂(N + 1))` returning `(K, 2^K)` for all `1 ≤ N < (2 ^ 256) ^ 2`. -/
def ceilLog2Fast (N : ℕ) : ℕ × ℕ :=
  let mid := ceilLog2Jump16 N 32 0 1
  ceilLog2PairAux N 17 mid.1 mid.2

/-- Binary exponentiation `a^k` in `O(log₂ k)` kernel frames (`fuel` bits). -/
def fastPow (a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 1
  | fuel + 1, k =>
    let h := fastPow a fuel (k / 2)
    if k % 2 = 0 then h * h else a * (h * h)

private lemma fastPow_eq (a : ℕ) :
    ∀ fuel k : ℕ, k < 2 ^ fuel → fastPow a fuel k = a ^ k := by
  intro fuel
  induction fuel with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0; simp [fastPow]
  | succ fuel ih =>
    intro k hk
    cases k with
    | zero => simp [fastPow]
    | succ k' =>
      have hk_div : (k' + 1) / 2 < 2 ^ fuel := by rw [pow_succ'] at hk; omega
      have ih' := ih ((k' + 1) / 2) hk_div
      simp only [fastPow]
      rw [ih']
      split_ifs with he
      · rw [← pow_add, show (k' + 1) / 2 + (k' + 1) / 2 = k' + 1 by omega]
      · rw [← pow_add, ← pow_succ', show (k' + 1) / 2 + (k' + 1) / 2 + 1 = k' + 1 by omega]

private lemma ceilLog2PairAux_spec (N : ℕ) (hN : 1 ≤ N) :
    ∀ fuel K p2, p2 = 2 ^ K → N < p2 * 2 ^ fuel → (K = 0 ∨ p2 / 2 ≤ N) →
      let res := ceilLog2PairAux N fuel K p2
      res.2 = 2 ^ res.1 ∧ N < res.2 ∧ (1 ≤ res.1 ∧ 2 ^ (res.1 - 1) ≤ N) := by
  intro fuel
  induction fuel with
  | zero =>
    intro K p2 hp2 hlt hlow
    unfold ceilLog2PairAux
    simp only [pow_zero, mul_one] at hlt
    have hK1 : 1 ≤ K := by
      by_contra h0
      have hK0 : K = 0 := by omega
      rw [hK0, pow_zero] at hp2
      omega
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
    unfold ceilLog2PairAux
    by_cases hltp : N < p2
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hltp)]
      have hK1 : 1 ≤ K := by
        by_contra h0
        have hK0 : K = 0 := by omega
        rw [hK0, pow_zero] at hp2
        omega
      refine ⟨hp2, hltp, hK1, ?_⟩
      rcases hlow with h0 | hle
      · omega
      · have hp_div : p2 / 2 = 2 ^ (K - 1) := by
          obtain ⟨K', hK'⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
          rw [hp2, hK', pow_succ]
          exact Nat.mul_div_left (2 ^ K') (by decide)
        rwa [← hp_div]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hltp)]
      have hp2' : p2 * 2 = 2 ^ (K + 1) := by rw [hp2, pow_succ]
      have hlt' : N < (p2 * 2) * 2 ^ fuel := by
        rw [pow_succ'] at hlt
        calc N < p2 * (2 * 2 ^ fuel) := hlt
          _ = (p2 * 2) * 2 ^ fuel := by ring
      have hlow' : K + 1 = 0 ∨ (p2 * 2) / 2 ≤ N := by
        right; rw [Nat.mul_div_left p2 (by decide)]; omega
      exact ih (K + 1) (p2 * 2) hp2' hlt' hlow'

private lemma ceilLog2Jump16_spec (N : ℕ) :
    ∀ fuel K p2 : ℕ, p2 = 2 ^ K → N < p2 * (2 ^ 16) ^ fuel → (K = 0 ∨ p2 ≤ N) →
      let mid := ceilLog2Jump16 N fuel K p2
      mid.2 = 2 ^ mid.1 ∧ N < mid.2 * 65536 ∧ (mid.1 = 0 ∨ mid.2 ≤ N) := by
  intro fuel
  induction fuel with
  | zero =>
    intro K p2 hp2 hlt hlow
    unfold ceilLog2Jump16
    simp only [pow_zero, mul_one] at hlt
    refine ⟨hp2, ?_, hlow⟩
    exact lt_of_lt_of_le hlt (Nat.le_mul_of_pos_right p2 (by decide))
  | succ fuel ih =>
    intro K p2 hp2 hlt hlow
    unfold ceilLog2Jump16
    by_cases hltp : N < p2 * 65536
    · simp only [hltp, ↓reduceIte]
      exact ⟨hp2, trivial, hlow⟩
    · simp only [hltp, ↓reduceIte]
      have h65536 : (65536 : ℕ) = 2 ^ 16 := by decide
      have hp2' : p2 * 65536 = 2 ^ (K + 16) := by rw [hp2, h65536, ← pow_add]
      have hlt' : N < (p2 * 65536) * (2 ^ 16) ^ fuel := by
        calc N < p2 * (2 ^ 16) ^ (fuel + 1) := hlt
          _ = p2 * (2 ^ 16 * (2 ^ 16) ^ fuel) := by rw [pow_succ']
          _ = (p2 * 65536) * (2 ^ 16) ^ fuel := by rw [← h65536]; ring
      exact ih (K + 16) (p2 * 65536) hp2' hlt' (Or.inr (by omega))

private lemma ceilLog2Fast_spec {N : ℕ} (hN1 : 1 ≤ N) (hN2 : N < (2 ^ 256) ^ 2) :
    let res := ceilLog2Fast N
    res.2 = 2 ^ res.1 ∧ N < res.2 ∧ (1 ≤ res.1 ∧ 2 ^ (res.1 - 1) ≤ N) := by
  have hpow_eq : ((2 : ℕ) ^ 256) ^ 2 = (2 ^ 16) ^ 32 := by
    calc ((2 : ℕ) ^ 256) ^ 2 = ((2 ^ 16) ^ 16) ^ 2 := by rw [show (2 : ℕ) ^ 256 = (2 ^ 16) ^ 16 by rw [← pow_mul]]
      _ = (2 ^ 16) ^ 32 := by rw [← pow_mul]
  have hN2' : N < 1 * (2 ^ 16) ^ 32 := by rw [one_mul, ← hpow_eq]; exact hN2
  have hmid := ceilLog2Jump16_spec N 32 0 1 (pow_zero 2).symm hN2' (Or.inl rfl)
  dsimp only at hmid
  rcases hmid with ⟨hp2, hlt, hlow⟩
  have hlow2 : (ceilLog2Jump16 N 32 0 1).1 = 0 ∨ (ceilLog2Jump16 N 32 0 1).2 / 2 ≤ N := by
    rcases hlow with h0 | hle
    · exact Or.inl h0
    · exact Or.inr (le_trans (Nat.div_le_self _ 2) hle)
  have hlt17 : N < (ceilLog2Jump16 N 32 0 1).2 * 2 ^ 17 := by
    have hpow : (65536 : ℕ) ≤ 2 ^ 17 := by decide
    exact lt_of_lt_of_le hlt (Nat.mul_le_mul_left _ hpow)
  exact ceilLog2PairAux_spec N hN1 17 _ _ hp2 hlt17 hlow2

/-- Kernel-friendly pure-`ℕ` elementary barrier check: `(a*B + 1)^k < 2^K₀ * B^k` (`isPlus = true`)
or `2^K₁ * B^k < (a*B - 1)^k` (`isPlus = false`). -/
def checkBminFast (a : ℕ) (isPlus : Bool) (B k : ℕ) : Bool :=
  let pa := fastPow a 15 k
  let res := ceilLog2Fast pa
  if isPlus then fastPow (a * B + 1) 15 k < res.2 * fastPow B 15 k
  else (res.2 / 2) * fastPow B 15 k < fastPow (a * B - 1) 15 k

/-- Single-`k` elementary `x_min < B` barrier theorem (ZERO Baker / ZERO Rhin / ZERO PNT). -/
theorem syrOddCycleAny_min_lt_fast {a B k : ℕ} {b : ℤ}
    (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1) (hB : 1 ≤ B) (hk1 : 1 ≤ k)
    (hk15 : k < 2 ^ 15) (hpa : a ^ k < (2 ^ 256) ^ 2)
    (hchk : checkBminFast a (decide (b = 1)) B k = true)
    (c : SyrOddCycleAny a b k) : ∃ i₀ : Fin k, c.x i₀ < B := by
  by_contra hnone
  have hge : ∀ i : Fin k, B ≤ c.x i := fun i => by by_contra hc; exact hnone ⟨i, by omega⟩
  have ha1 : 1 ≤ a := by omega
  have hpa1 : 1 ≤ a ^ k := Nat.one_le_pow k a ha1
  have hfast : fastPow a 15 k = a ^ k := fastPow_eq a 15 k hk15
  have hBpow : fastPow B 15 k = B ^ k := fastPow_eq B 15 k hk15
  have hP : fastPow (a * B + 1) 15 k = (a * B + 1) ^ k := fastPow_eq (a * B + 1) 15 k hk15
  have hM : fastPow (a * B - 1) 15 k = (a * B - 1) ^ k := fastPow_eq (a * B - 1) 15 k hk15
  have hf := ceilLog2Fast_spec hpa1 hpa
  have hxk : xSeqAny c k = xSeqAny c 0 := by dsimp [xSeqAny]; congr 1; ext; exact Nat.mod_self k
  have hx0_pos : 1 ≤ xSeqAny c 0 := c.hx_pos _
  let S := sSumAny c k
  unfold checkBminFast at hchk
  dsimp only at hchk
  rw [hfast, hBpow, hP, hM] at hchk
  rcases hb with rfl | rfl
  · simp only [decide_true, ↓reduceIte, decide_eq_true_eq] at hchk
    have hlow := xSeqAny_plus_lower ha1 c k hk1
    have hup := xSeqAny_plus_upper c hge k
    rw [hxk] at hlow hup
    have haS : a ^ k < 2 ^ S := Nat.lt_of_mul_lt_mul_right hlow
    have hB_le : 2 ^ S * B ^ k ≤ (a * B + 1) ^ k := Nat.le_of_mul_le_mul_right hup hx0_pos
    have hK_le_S : (ceilLog2Fast (a ^ k)).1 ≤ S := by
      by_contra hlt_SK
      have hS_le : S ≤ (ceilLog2Fast (a ^ k)).1 - 1 := by omega
      have hpow_le : 2 ^ S ≤ 2 ^ ((ceilLog2Fast (a ^ k)).1 - 1) :=
        Nat.pow_le_pow_right (by decide) hS_le
      omega
    have hpow_le2 : (ceilLog2Fast (a ^ k)).2 ≤ 2 ^ S := by
      rw [hf.1]; exact Nat.pow_le_pow_right (by decide) hK_le_S
    have hmul_le : (ceilLog2Fast (a ^ k)).2 * B ^ k ≤ (a * B + 1) ^ k :=
      le_trans (Nat.mul_le_mul_right (B ^ k) hpow_le2) hB_le
    omega
  · have hdec : decide ((-1 : ℤ) = 1) = false := by decide
    simp only [hdec, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hchk
    have hup := xSeqAny_minus_upper ha1 c k hk1
    have hlow := xSeqAny_minus_lower ha1 hB c hge k
    rw [hxk] at hup hlow
    have hSa : 2 ^ S < a ^ k := Nat.lt_of_mul_lt_mul_right hup
    have hB_le : (a * B - 1) ^ k ≤ 2 ^ S * B ^ k := Nat.le_of_mul_le_mul_right hlow hx0_pos
    have hS_le : S ≤ (ceilLog2Fast (a ^ k)).1 - 1 := by
      by_contra hgt
      have hK_le : (ceilLog2Fast (a ^ k)).1 ≤ S := by omega
      have hpow_ge : 2 ^ (ceilLog2Fast (a ^ k)).1 ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) hK_le
      rw [← hf.1] at hpow_ge
      omega
    have hdiv_eq : (ceilLog2Fast (a ^ k)).2 / 2 = 2 ^ ((ceilLog2Fast (a ^ k)).1 - 1) := by
      obtain ⟨K', hK'⟩ : ∃ K', (ceilLog2Fast (a ^ k)).1 = K' + 1 :=
        ⟨(ceilLog2Fast (a ^ k)).1 - 1, by omega⟩
      rw [hf.1, hK', pow_succ]
      exact Nat.mul_div_left (2 ^ K') (by decide)
    have hpow_le2 : 2 ^ S ≤ (ceilLog2Fast (a ^ k)).2 / 2 := by
      rw [hdiv_eq]; exact Nat.pow_le_pow_right (by decide) hS_le
    have hmul_le : (a * B - 1) ^ k ≤ ((ceilLog2Fast (a ^ k)).2 / 2) * B ^ k :=
      le_trans hB_le (Nat.mul_le_mul_right (B ^ k) hpow_le2)
    omega

/-- Balanced binary-tree conjunction over `2 ^ d` indices `[base .. base + 2^d)`. -/
def allTree (p : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, base => p base
  | d + 1, base => allTree p d base && allTree p d (base + 2 ^ d)

theorem allTree_sound (p : ℕ → Bool) :
    ∀ d base : ℕ, allTree p d base = true →
      ∀ j : ℕ, j < 2 ^ d → p (base + j) = true := by
  intro d
  induction d with
  | zero =>
    intro base h j hj
    have hj0 : j = 0 := by omega
    subst hj0
    simpa [allTree] using h
  | succ d ih =>
    intro base h j hj
    unfold allTree at h
    simp only [Bool.and_eq_true] at h
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
    rw [hpow] at hj
    by_cases hlt : j < 2 ^ d
    · exact ih base h.1 j hlt
    · have hj2 : j - 2 ^ d < 2 ^ d := by omega
      have hsum : base + j = (base + 2 ^ d) + (j - 2 ^ d) := by omega
      rw [hsum]
      exact ih (base + 2 ^ d) h.2 (j - 2 ^ d) hj2

/-- Balanced binary-tree maximum over `2 ^ d` indices `[base .. base + 2^d)`. -/
def maxTree (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, base => f base
  | d + 1, base => max (maxTree f d base) (maxTree f d (base + 2 ^ d))

/-- Balanced `dK`-depth barrier checker for all `1 ≤ k ≤ K_cap` against `B`. -/
def checkBminRangeFast (a : ℕ) (isPlus : Bool) (B K_cap dK : ℕ) : Bool :=
  allTree (fun j =>
    let k := j + 1
    if k ≤ K_cap then checkBminFast a isPlus B k else true) dK 0

private lemma syrOddCycleAny_min_lt_range {a B K_cap dK k : ℕ} {b : ℤ}
    (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1) (hB : 1 ≤ B) (hk1 : 1 ≤ k) (hk2 : k ≤ K_cap)
    (hKd : K_cap ≤ 2 ^ dK) (hk15 : k < 2 ^ 15) (hpa : a ^ k < (2 ^ 256) ^ 2)
    (hchk : checkBminRangeFast a (decide (b = 1)) B K_cap dK = true)
    (c : SyrOddCycleAny a b k) : ∃ i₀ : Fin k, c.x i₀ < B := by
  have hj := allTree_sound _ dK 0 hchk (k - 1) (by omega)
  dsimp only at hj
  have hk_eq : 0 + (k - 1) + 1 = k := by omega
  rw [hk_eq] at hj
  simp only [hk2, ↓reduceIte] at hj
  exact syrOddCycleAny_min_lt_fast ha hb hB hk1 hk15 hpa hj c

/-- Exact-`k` primitive-cycle checker for a minimal seed `x₀`:
returns `false` ONLY if `x₀` strictly stays `> x₀` at steps `1 .. k-1`, returns to `x₀` at step `k`,
and `x₀ ∉ allowed`! Automatically discards all sub-cycles of period `< k`. -/
def walkExactK (a : ℕ) (isPlus : Bool) (x₀ : ℕ) (allowed : List ℕ) (k : ℕ) :
    ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | rem + 1, step, cur =>
    if step < k then
      if cur ≤ x₀ then true
      else walkExactK a isPlus x₀ allowed k rem (step + 1) (syrStepFast a isPlus cur)
    else
      (cur != x₀) || allowed.contains x₀

def directExactK (a : ℕ) (isPlus : Bool) (x₀ : ℕ) (allowed : List ℕ) (k : ℕ) : Bool :=
  walkExactK a isPlus x₀ allowed k k 1 (syrStepFast a isPlus x₀)

private lemma walkExactK_sound {a k : ℕ} {b : ℤ} {allowed : List ℕ}
    (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1) (c : SyrOddCycleAny a b k)
    (hmin : ∀ r : Fin k, r.1 ≠ 0 → c.x ⟨0, c.hk⟩ < c.x r) :
    let x₀ := c.x ⟨0, c.hk⟩
    ∀ rem step : ℕ, 1 ≤ step → step ≤ k → rem = k + 1 - step →
      walkExactK a (decide (b = 1)) x₀ allowed k rem step
        ((syrStepFast a (decide (b = 1)))^[step] x₀) = true →
      x₀ ∈ allowed := by
  intro x₀ rem
  have horb : ∀ r : ℕ, (syrStepFast a (decide (b = 1)))^[r] x₀ = xSeqAny c r := by
    intro r
    induction r with
    | zero => simp [xSeqAny, x₀]
    | succ r ih =>
      rw [Function.iterate_succ_apply', ih]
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
    unfold walkExactK at hok
    by_cases hlt : step < k
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)] at hok
      have hcur_gt : x₀ < (syrStepFast a (decide (b = 1)))^[step] x₀ := by
        rw [horb step]
        dsimp [xSeqAny]
        have hm : step % k = step := Nat.mod_eq_of_lt hlt
        let idx : Fin k := ⟨step % k, Nat.mod_lt _ c.hk⟩
        have hne0 : idx.1 ≠ 0 := by dsimp [idx]; rw [hm]; omega
        exact hmin idx hne0
      have hnot : ¬ ((syrStepFast a (decide (b = 1)))^[step] x₀ ≤ x₀) := by omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)] at hok
      rw [← Function.iterate_succ_apply' (syrStepFast a (decide (b = 1))) step x₀] at hok
      exact ih (step + 1) (by omega) (by omega) (by omega) hok
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)] at hok
      have heq_k : step = k := by omega
      subst heq_k
      have hret : (syrStepFast a (decide (b = 1)))^[step] x₀ = x₀ := by
        rw [horb step]
        dsimp [xSeqAny, x₀]
        congr 1; ext; exact Nat.mod_self step
      rw [hret] at hok
      simp only [bne_self_eq_false, Bool.false_or, List.contains_eq_mem, decide_eq_true_eq] at hok
      exact hok

theorem directExactK_sound {a k : ℕ} {b : ℤ} {allowed : List ℕ}
    (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1)
    (c : SyrOddCycleAny a b k)
    (hmin : ∀ r : Fin k, r.1 ≠ 0 → c.x ⟨0, c.hk⟩ < c.x r)
    (hok : directExactK a (decide (b = 1)) (c.x ⟨0, c.hk⟩) allowed k = true) :
    c.x ⟨0, c.hk⟩ ∈ allowed := by
  unfold directExactK at hok
  change walkExactK a (decide (b = 1)) (c.x ⟨0, c.hk⟩) allowed k k 1
    ((syrStepFast a (decide (b = 1)))^[1] (c.x ⟨0, c.hk⟩)) = true at hok
  exact walkExactK_sound ha hb c hmin k 1 (le_refl 1) c.hk (by omega) hok

/-- `O(log₂ hi)` binary-search witness finder for least `B` satisfying `checkBminFast`. -/
def findBminBin (a : ℕ) (isPlus : Bool) (k : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, hi => hi
  | fuel + 1, lo, hi =>
    if hi ≤ lo + 1 then hi
    else
      let mid := (lo + hi) / 2
      if checkBminFast a isPlus mid k then findBminBin a isPlus k fuel lo mid
      else findBminBin a isPlus k fuel mid hi

/-- Self-certifying fixed-`k` per-sign checker with instant `B = 1` fast-path. -/
def checkFixedKSign (a : ℕ) (isPlus : Bool) (k dOdd : ℕ) (allowed : List ℕ) : Bool :=
  if checkBminFast a isPlus 1 k then true
  else
    let B := findBminBin a isPlus k 10 1 512
    decide (1 ≤ B) && decide (B ≤ 2 * 2 ^ dOdd) && checkBminFast a isPlus B k &&
      allTree (fun i =>
        let x₀ := 2 * i + 1
        if x₀ < B then directExactK a isPlus x₀ allowed k else true) dOdd 0

private lemma syrOddCycleAny_rotate_min {a k : ℕ} {b : ℤ} (c : SyrOddCycleAny a b k) :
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

theorem checkFixedKSign_sound {a k dOdd : ℕ} {b : ℤ} {allowed : List ℕ}
    (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1) (hk1 : 1 ≤ k) (hk15 : k < 2 ^ 15)
    (hpa : a ^ k < (2 ^ 256) ^ 2)
    (hchk : checkFixedKSign a (decide (b = 1)) k dOdd allowed = true)
    (c : SyrOddCycleAny a b k) :
    ∃ i₀ : Fin k, (∀ j : Fin k, c.x i₀ ≤ c.x j) ∧ c.x i₀ ∈ allowed := by
  unfold checkFixedKSign at hchk
  by_cases h1 : checkBminFast a (decide (b = 1)) 1 k = true
  · obtain ⟨i_lt, hi_lt⟩ := syrOddCycleAny_min_lt_fast ha hb (le_refl 1) hk1 hk15 hpa h1 c
    have hpos := c.hx_pos i_lt
    omega
  · have hnot1 : checkBminFast a (decide (b = 1)) 1 k = false := Bool.eq_false_iff.mpr h1
    rw [hnot1] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨hB1, hBcov⟩, hBmin⟩, htree⟩
    let B := findBminBin a (decide (b = 1)) k 10 1 512
    obtain ⟨i₀, c', hx0_eq, hi0_all, hmin_lt⟩ := syrOddCycleAny_rotate_min c
    obtain ⟨i_lt, hi_lt⟩ := syrOddCycleAny_min_lt_fast ha hb hB1 hk1 hk15 hpa hBmin c
    have hx0_lt : c.x i₀ < B := lt_of_le_of_lt (hi0_all i_lt) hi_lt
    have hx0_odd : c.x i₀ % 2 = 1 := c.hx_odd i₀
    have hx0_ge1 : 1 ≤ c.x i₀ := c.hx_pos i₀
    let idx := (c.x i₀ - 1) / 2
    have hidx_lt : idx < 2 ^ dOdd := by omega
    have hleaf := allTree_sound _ dOdd 0 htree idx hidx_lt
    have hx0_build : 2 * (0 + idx) + 1 = c.x i₀ := by omega
    rw [hx0_build] at hleaf
    have hx0_lt' : c.x i₀ < findBminBin a (decide (b = 1)) k 10 1 512 := hx0_lt
    simp only [hx0_lt', ↓reduceIte] at hleaf
    rw [← hx0_eq] at hleaf
    have hmem := directExactK_sound ha hb c' hmin_lt hleaf
    rw [hx0_eq] at hmem
    exact ⟨i₀, hi0_all, hmem⟩

/-- Generic range-emptiness helper for fixed-`k` unbounded elimination over `[a_lo..a_hi]`. -/
theorem empty_fixedK_of_range (a_lo a_hi k dOdd : ℕ)
    (ha3 : 3 ≤ a_lo) (hpow : a_hi ^ k < (2 ^ 256) ^ 2) (hk1 : 1 ≤ k) (hk15 : k < 2 ^ 15)
    (hchk : ∀ a : ℕ, a_lo ≤ a → a ≤ a_hi → a % 2 = 1 →
      checkFixedKSign a true k dOdd [] && checkFixedKSign a false k dOdd [] = true) :
    ∀ a : ℕ, a_lo ≤ a → a ≤ a_hi → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b k → False := by
  have hd : decide ((-1 : ℤ) = 1) = false := by decide
  intro a ha_lo ha_hi ha_odd b hb c
  have hpa : a ^ k < (2 ^ 256) ^ 2 := lt_of_le_of_lt (Nat.pow_le_pow_left ha_hi k) hpow
  have hpj := hchk a ha_lo ha_hi ha_odd
  simp only [Bool.and_eq_true] at hpj
  have hc_sign : checkFixedKSign a (decide (b = 1)) k dOdd [] = true := by
    rcases hb with rfl | rfl
    · simpa using hpj.1
    · simpa [hd] using hpj.2
  obtain ⟨_, _, hmem⟩ := checkFixedKSign_sound (by omega) hb hk1 hk15 hpa hc_sign c
  simp at hmem

/-- Bounded `chunkSize`-step direct-return kernel (`0` = passed, `1` = failed, `cur + 2` = continue). -/
def directChunk (a : ℕ) (isPlus : Bool) (x₀ : ℕ) (allowed : List ℕ) : ℕ → ℕ → ℕ
  | 0, cur => cur + 2
  | rem + 1, cur =>
    if cur == x₀ then if allowed.contains x₀ then 0 else 1
    else if cur < x₀ then 0
    else directChunk a isPlus x₀ allowed rem (syrStepFast a isPlus cur)

/-- Macro-blocked direct-return checker executing `blocks` chunks of `chunkSize` steps each. -/
def directMacro (a : ℕ) (isPlus : Bool) (x₀ : ℕ) (allowed : List ℕ) (chunkSize : ℕ) :
    ℕ → ℕ → Bool
  | 0, _ => true
  | blocks + 1, cur =>
    match directChunk a isPlus x₀ allowed chunkSize cur with
    | 0 => true
    | 1 => false
    | nxt => directMacro a isPlus x₀ allowed chunkSize blocks (nxt - 2)

private lemma directChunk_of_not_mem {a k : ℕ} {b : ℤ} {allowed : List ℕ}
    (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1)
    (c : SyrOddCycleAny a b k)
    (hmin : ∀ r : Fin k, r.1 ≠ 0 → c.x ⟨0, c.hk⟩ < c.x r)
    (hnot : c.x ⟨0, c.hk⟩ ∉ allowed) :
    let x₀ := c.x ⟨0, c.hk⟩
    ∀ steps idx : ℕ, 1 ≤ idx → idx ≤ k →
      directChunk a (decide (b = 1)) x₀ allowed steps (xSeqAny c idx) =
        if k < idx + steps then 1 else xSeqAny c (idx + steps) + 2 := by
  intro x₀
  have hcur : ∀ r : ℕ, (syrStepFast a (decide (b = 1)))^[r] x₀ = xSeqAny c r := by
    intro r
    induction r with
    | zero => simp [xSeqAny, x₀]
    | succ r ih =>
      rw [Function.iterate_succ_apply', ih]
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
    unfold directChunk
    rw [Nat.add_zero]
    split_ifs with h
    · omega
    · rfl
  | succ steps ih =>
    intro idx h1 hik
    unfold directChunk
    by_cases heq : idx + steps < k
    · have hidx_lt : idx < k := by omega
      have hne0 : (⟨idx % k, Nat.mod_lt _ c.hk⟩ : Fin k).1 ≠ 0 := by
        change idx % k ≠ 0; rw [Nat.mod_eq_of_lt hidx_lt]; omega
      have hgt : x₀ < xSeqAny c idx := hmin _ hne0
      have hbeq : (xSeqAny c idx == x₀) = false := beq_false_of_ne (by omega)
      have hnlt : ¬ (xSeqAny c idx < x₀) := by omega
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hnlt]
      have hnext : syrStepFast a (decide (b = 1)) (xSeqAny c idx) = xSeqAny c (idx + 1) := by
        calc syrStepFast a (decide (b = 1)) (xSeqAny c idx)
            = syrStepFast a (decide (b = 1)) ((syrStepFast a (decide (b = 1)))^[idx] x₀) := by
              rw [hcur idx]
          _ = (syrStepFast a (decide (b = 1)))^[idx + 1] x₀ :=
              (Function.iterate_succ_apply' _ _ _).symm
          _ = xSeqAny c (idx + 1) := hcur (idx + 1)
      rw [hnext, ih (idx + 1) (by omega) (by omega)]
      simp only [show idx + 1 + steps = idx + (steps + 1) by omega]
    · by_cases hit : idx = k
      · have hidx_eq : idx = k := hit
        rw [hidx_eq]
        have hxk : xSeqAny c k = x₀ := by
          dsimp [xSeqAny, x₀]; congr 1; ext; exact Nat.mod_self k
        have hklt : k < k + (steps + 1) := by omega
        simp [hxk, hklt]; exact hnot
      · have hidx_lt : idx < k := by omega
        have hne0 : (⟨idx % k, Nat.mod_lt _ c.hk⟩ : Fin k).1 ≠ 0 := by
          change idx % k ≠ 0; rw [Nat.mod_eq_of_lt hidx_lt]; omega
        have hgt : x₀ < xSeqAny c idx := hmin _ hne0
        have hbeq : (xSeqAny c idx == x₀) = false := beq_false_of_ne (by omega)
        have hnlt : ¬ (xSeqAny c idx < x₀) := by omega
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hnlt]
        have hnext : syrStepFast a (decide (b = 1)) (xSeqAny c idx) = xSeqAny c (idx + 1) := by
          calc syrStepFast a (decide (b = 1)) (xSeqAny c idx)
              = syrStepFast a (decide (b = 1)) ((syrStepFast a (decide (b = 1)))^[idx] x₀) := by
                rw [hcur idx]
            _ = (syrStepFast a (decide (b = 1)))^[idx + 1] x₀ :=
                (Function.iterate_succ_apply' _ _ _).symm
            _ = xSeqAny c (idx + 1) := hcur (idx + 1)
        rw [hnext, ih (idx + 1) (by omega) (by omega)]
        have h1lt : k < idx + 1 + steps := by omega
        have h2lt : k < idx + (steps + 1) := by omega
        simp [h1lt, h2lt]

private lemma directMacro_sound {a k chunkSize blocks : ℕ} {b : ℤ} {allowed : List ℕ}
    (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1)
    (hc1 : 1 ≤ chunkSize) (hk1 : 1 ≤ k) (hk_le : k ≤ chunkSize * blocks)
    (c : SyrOddCycleAny a b k)
    (hmin : ∀ r : Fin k, r.1 ≠ 0 → c.x ⟨0, c.hk⟩ < c.x r)
    (hok : directMacro a (decide (b = 1)) (c.x ⟨0, c.hk⟩) allowed chunkSize blocks
      (syrStepFast a (decide (b = 1)) (c.x ⟨0, c.hk⟩)) = true) :
    c.x ⟨0, c.hk⟩ ∈ allowed := by
  by_contra hnot
  have hs1 : syrStepFast a (decide (b = 1)) (c.x ⟨0, c.hk⟩) = xSeqAny c 1 := by
    have hstep := syrOddCycleAny_step_syrStepFast ha hb c ⟨0, c.hk⟩
    have hnext : nextIdx c.hk ⟨0, c.hk⟩ = ⟨1 % k, Nat.mod_lt 1 c.hk⟩ := by
      ext; dsimp [nextIdx]
    rw [hnext] at hstep
    simpa [xSeqAny] using hstep
  have hwalk : ∀ bl idx : ℕ, 1 ≤ idx → idx ≤ k → k < idx + chunkSize * bl →
      directMacro a (decide (b = 1)) (c.x ⟨0, c.hk⟩) allowed chunkSize bl (xSeqAny c idx) = false := by
    intro bl
    induction bl with
    | zero => intro idx _ hik hlt; omega
    | succ bl ih =>
      intro idx hi1 hik hlt
      unfold directMacro
      have hres := directChunk_of_not_mem ha hb c hmin hnot chunkSize idx hi1 hik
      rw [hres]
      by_cases hhit : k < idx + chunkSize
      · simp [hhit]
      · simp only [hhit, ↓reduceIte]
        have hidx2 : idx + chunkSize ≤ k := by omega
        have hlt2 : k < (idx + chunkSize) + chunkSize * bl := by rw [Nat.mul_succ] at hlt; omega
        have hrec := ih (idx + chunkSize) (by omega) hidx2 hlt2
        simpa [Nat.add_sub_cancel] using hrec
  have hk_lt : k < 1 + chunkSize * blocks := by omega
  have hfalse := hwalk blocks 1 (le_refl 1) hk1 hk_lt
  rw [hs1] at hok
  rw [hok] at hfalse
  exact absurd hfalse (by decide)

/-- Balanced `dK`-depth maximum `B_min` over `1 ≤ k ≤ K_cap`. -/
def maxBminTree (a : ℕ) (isPlus : Bool) (K_cap dK : ℕ) : ℕ :=
  maxTree (fun j =>
    let k := j + 1
    if k ≤ K_cap then findBminBin a isPlus k 10 0 512 else 0) dK 0

/-- Balanced `dOdd`-depth odd-prefix direct-return checker over `1 ≤ x₀ < hi`. -/
def checkOddPrefixTree (a : ℕ) (isPlus : Bool) (chunkSize blocks : ℕ) (allowed : List ℕ)
    (hi dOdd : ℕ) : Bool :=
  allTree (fun i =>
    let x₀ := 2 * i + 1
    if x₀ < hi then directMacro a isPlus x₀ allowed chunkSize blocks (syrStepFast a isPlus x₀)
    else true) dOdd 0

/-- Chunked odd-prefix direct-return checker starting at leaf index `baseLeaf` (`2^dChunk` leaves). -/
def checkOddPrefixChunk (a : ℕ) (isPlus : Bool) (chunkSize blocks hi : ℕ) (allowed : List ℕ)
    (dChunk baseLeaf : ℕ) : Bool :=
  allTree (fun i =>
    let x₀ := 2 * i + 1
    if x₀ < hi then directMacro a isPlus x₀ allowed chunkSize blocks (syrStepFast a isPlus x₀)
    else true) dChunk baseLeaf

private lemma checkOddPrefixChunk_sound {a chunkSize blocks hi : ℕ} {isPlus : Bool}
    {allowed : List ℕ} {dChunk baseLeaf : ℕ}
    (hchk : checkOddPrefixChunk a isPlus chunkSize blocks hi allowed dChunk baseLeaf = true) :
    ∀ idx : ℕ, baseLeaf ≤ idx → idx < baseLeaf + 2 ^ dChunk → 2 * idx + 1 < hi →
      directMacro a isPlus (2 * idx + 1) allowed chunkSize blocks
        (syrStepFast a isPlus (2 * idx + 1)) = true := by
  intro idx h1 h2 hlt
  have h := allTree_sound _ dChunk baseLeaf hchk (idx - baseLeaf) (by omega)
  dsimp only at h
  have hsum : baseLeaf + (idx - baseLeaf) = idx := by omega
  rw [hsum] at h
  simpa [hlt] using h

private lemma checkOddPrefixTree_sound {a chunkSize blocks hi dOdd : ℕ} {isPlus : Bool}
    {allowed : List ℕ} (hcov : hi ≤ 2 * 2 ^ dOdd)
    (hchk : checkOddPrefixTree a isPlus chunkSize blocks allowed hi dOdd = true) :
    ∀ x₀ : ℕ, 1 ≤ x₀ → x₀ % 2 = 1 → x₀ < hi →
      directMacro a isPlus x₀ allowed chunkSize blocks (syrStepFast a isPlus x₀) = true := by
  intro x₀ hx1 hx_odd hx_lt
  let i := (x₀ - 1) / 2
  have hi_lt : i < 2 ^ dOdd := by omega
  have hleaf := allTree_sound _ dOdd 0 hchk i hi_lt
  dsimp only at hleaf
  have hx_eq : 2 * (0 + i) + 1 = x₀ := by omega
  rw [hx_eq] at hleaf
  simpa [hx_lt] using hleaf

/-- Self-certifying multi-`k` (`1 ≤ k ≤ K_cap`) per-sign checker using fast `B = 1` short-circuit. -/
def checkDirectSignAuto (a : ℕ) (isPlus : Bool) (K_cap dK dOdd chunkSize blocks : ℕ)
    (allowed : List ℕ) : Bool :=
  if checkBminRangeFast a isPlus 1 K_cap dK then true
  else
    let Bmax := maxBminTree a isPlus K_cap dK
    decide (1 ≤ Bmax) && decide (Bmax ≤ 2 * 2 ^ dOdd) &&
      checkBminRangeFast a isPlus Bmax K_cap dK &&
      checkOddPrefixTree a isPlus chunkSize blocks allowed Bmax dOdd

theorem checkDirectSignAuto_sound {a K_cap dK dOdd chunkSize blocks k : ℕ} {b : ℤ}
    {allowed : List ℕ}
    (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1) (hk1 : 1 ≤ k) (hk2 : k ≤ K_cap)
    (hKd : K_cap ≤ 2 ^ dK) (hk15 : k < 2 ^ 15) (hpa : a ^ k < (2 ^ 256) ^ 2)
    (hc1 : 1 ≤ chunkSize) (hk_bl : k ≤ chunkSize * blocks)
    (hchk : checkDirectSignAuto a (decide (b = 1)) K_cap dK dOdd chunkSize blocks allowed = true)
    (c : SyrOddCycleAny a b k) :
    ∃ i₀ : Fin k, (∀ j : Fin k, c.x i₀ ≤ c.x j) ∧ c.x i₀ ∈ allowed := by
  unfold checkDirectSignAuto at hchk
  by_cases h1 : checkBminRangeFast a (decide (b = 1)) 1 K_cap dK = true
  · obtain ⟨i_lt, hi_lt⟩ := syrOddCycleAny_min_lt_range ha hb (le_refl 1) hk1 hk2 hKd hk15 hpa h1 c
    have hpos := c.hx_pos i_lt
    omega
  · have hnot1 : checkBminRangeFast a (decide (b = 1)) 1 K_cap dK = false := Bool.eq_false_iff.mpr h1
    rw [hnot1] at hchk
    dsimp only at hchk
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨hB, hcov⟩, hbmin⟩, hrange⟩
    let Bmax := maxBminTree a (decide (b = 1)) K_cap dK
    obtain ⟨i₀, c', hx0_eq, hi0_all, hmin_lt⟩ := syrOddCycleAny_rotate_min c
    obtain ⟨i_lt, hi_lt⟩ := syrOddCycleAny_min_lt_range ha hb hB hk1 hk2 hKd hk15 hpa hbmin c
    have hx0_lt : c.x i₀ < Bmax := lt_of_le_of_lt (hi0_all i_lt) hi_lt
    have hok := checkOddPrefixTree_sound hcov hrange (c.x i₀) (c.hx_pos i₀) (c.hx_odd i₀) hx0_lt
    rw [← hx0_eq] at hok
    have hmem := directMacro_sound ha hb hc1 hk1 hk_bl c' hmin_lt hok
    rw [hx0_eq] at hmem
    exact ⟨i₀, hi0_all, hmem⟩

/-- Chunked explicit-`B` direct-return soundness theorem (supports `B ≤ 4,711` across `dChunk` slices!). -/
theorem checkDirectChunked_sound {a B K_cap dK chunkSize blocks k N_cov : ℕ} {b : ℤ}
    {allowed : List ℕ}
    (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1) (hB1 : 1 ≤ B) (hBcov : B ≤ 2 * N_cov)
    (hk1 : 1 ≤ k) (hk2 : k ≤ K_cap) (hKd : K_cap ≤ 2 ^ dK) (hk15 : k < 2 ^ 15)
    (hpa : a ^ k < (2 ^ 256) ^ 2) (hc1 : 1 ≤ chunkSize) (hk_bl : k ≤ chunkSize * blocks)
    (hBchk : checkBminRangeFast a (decide (b = 1)) B K_cap dK = true)
    (hleaves : ∀ idx < N_cov, 2 * idx + 1 < B →
      directMacro a (decide (b = 1)) (2 * idx + 1) allowed chunkSize blocks
        (syrStepFast a (decide (b = 1)) (2 * idx + 1)) = true)
    (c : SyrOddCycleAny a b k) :
    ∃ i₀ : Fin k, (∀ j : Fin k, c.x i₀ ≤ c.x j) ∧ c.x i₀ ∈ allowed := by
  obtain ⟨i₀, c', hx0_eq, hi0_all, hmin_lt⟩ := syrOddCycleAny_rotate_min c
  obtain ⟨i_lt, hi_lt⟩ := syrOddCycleAny_min_lt_range ha hb hB1 hk1 hk2 hKd hk15 hpa hBchk c
  have hx0_lt : c.x i₀ < B := lt_of_le_of_lt (hi0_all i_lt) hi_lt
  have hx0_pos : 1 ≤ c.x i₀ := c.hx_pos i₀
  have hx0_odd : c.x i₀ % 2 = 1 := c.hx_odd i₀
  let idx := (c.x i₀ - 1) / 2
  have hidx_lt : idx < N_cov := by omega
  have hx_eq : 2 * idx + 1 = c.x i₀ := by omega
  have hleaf := hleaves idx hidx_lt (by omega)
  rw [hx_eq, ← hx0_eq] at hleaf
  have hmem := directMacro_sound ha hb hc1 hk1 hk_bl c' hmin_lt hleaf
  rw [hx0_eq] at hmem
  exact ⟨i₀, hi0_all, hmem⟩

/-- Helper isolating exact period when `c.x i₀ = x₀` and `syrStepFast` returns in `p` steps. -/
theorem syrOddCycleAny_period_eq_of_orbit {a k : ℕ} {b : ℤ} (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1)
    (c : SyrOddCycleAny a b k) {i₀ : Fin k}
    (p : ℕ) (hp1 : 1 ≤ p)
    (hstep_ne : ∀ r : ℕ, 1 ≤ r → r < p → (syrStepFast a (decide (b = 1)))^[r] (c.x i₀) ≠ c.x i₀)
    (hstep_eq : (syrStepFast a (decide (b = 1)))^[p] (c.x i₀) = c.x i₀) :
    k = p ∧ ∀ j : Fin k, c.x (shiftIdx c.hk i₀ j.1) = (syrStepFast a (decide (b = 1)))^[j.1] (c.x i₀) := by
  have horb : ∀ r : ℕ, (syrStepFast a (decide (b = 1)))^[r] (c.x i₀) =
      c.x (shiftIdx c.hk i₀ r) := by
    intro r
    induction r with
    | zero => simp [shiftIdx_zero]
    | succ r ih =>
      rw [Function.iterate_succ_apply', ih, syrOddCycleAny_step_syrStepFast ha hb c, ← shiftIdx_succ]
  have hp_mod : p = k := by
    by_cases hlt : k < p
    · have h0 : shiftIdx c.hk i₀ k = i₀ := shiftIdx_m c.hk i₀
      have hcontr : (syrStepFast a (decide (b = 1)))^[k] (c.x i₀) = c.x i₀ := by rw [horb k, h0]
      exact absurd hcontr (hstep_ne k c.hk hlt)
    · by_cases hgt : p < k
      · have heq : c.x (shiftIdx c.hk i₀ p) = c.x i₀ := by rw [← horb p, hstep_eq]
        have hinj := c.hx_inj heq
        have hval := congrArg Fin.val hinj
        dsimp [shiftIdx] at hval
        have hsub : (i₀.1 + p) % k = i₀.1 := hval
        have hlt_add : (i₀.1 + p) % k ≠ i₀.1 := by
          by_cases hsum : i₀.1 + p < k
          · rw [Nat.mod_eq_of_lt hsum]; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        exact absurd hsub hlt_add
      · omega
  exact ⟨hp_mod.symm, fun j => (horb j.1).symm⟩

private theorem syrOddCycleAny_fixed1_eq {a k : ℕ} {b : ℤ} (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1)
    (h1 : syrStepFast a (decide (b = 1)) 1 = 1)
    (c : SyrOddCycleAny a b k) (i₀ : Fin k) (hx : c.x i₀ = 1) :
    k = 1 ∧ c.x i₀ = 1 := by
  have hper := syrOddCycleAny_period_eq_of_orbit ha hb c 1 (le_refl 1)
    (fun r hr1 hr2 => by omega) (by rw [Function.iterate_one, hx]; exact h1)
  exact ⟨hper.1, hx⟩

private lemma syrOddCycleAny_orbit_list {a k : ℕ} {b : ℤ} (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1)
    (x₀ : ℕ) (hk1 : 1 ≤ k)
    (hne : ∀ r : ℕ, 1 ≤ r → r < k → (syrStepFast a (decide (b = 1)))^[r] x₀ ≠ x₀)
    (heq : (syrStepFast a (decide (b = 1)))^[k] x₀ = x₀)
    (c : SyrOddCycleAny a b k) {i₀ : Fin k} (hx : c.x i₀ = x₀) :
    ∀ j : Fin k, c.x (shiftIdx c.hk i₀ j.1) = (syrStepFast a (decide (b = 1)))^[j.1] x₀ := by
  have hper := syrOddCycleAny_period_eq_of_orbit ha hb c k hk1
    (fun r hr1 hr2 => by rw [hx]; exact hne r hr1 hr2)
    (by rw [hx]; exact heq)
  intro j
  rw [hper.2 j, hx]

private lemma syrOddCycleAny_k2_orbit {a : ℕ} {b : ℤ} {x₀ x₁ : ℕ}
    (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1)
    (hs1 : syrStepFast a (decide (b = 1)) x₀ = x₁) (hne : x₁ ≠ x₀)
    (hs2 : (syrStepFast a (decide (b = 1)))^[2] x₀ = x₀)
    (c : SyrOddCycleAny a b 2) {i₀ : Fin 2} (hx : c.x i₀ = x₀) :
    c.x i₀ = x₀ ∧ c.x (nextIdx c.hk i₀) = x₁ := by
  have hper := syrOddCycleAny_period_eq_of_orbit ha hb c 2 (by decide)
    (fun r hr1 hr2 => by
      have hr : r = 1 := by omega
      subst hr; rw [Function.iterate_one, hx, hs1]; exact hne)
    (by rw [hx]; exact hs2)
  refine ⟨hx, ?_⟩
  have hnxt : nextIdx c.hk i₀ = shiftIdx c.hk i₀ 1 := by ext; dsimp [nextIdx, shiftIdx]
  rw [hnxt]
  have hs := hper.2 ⟨1, by decide⟩
  dsimp only at hs
  rwa [Function.iterate_one, hx, hs1] at hs

private lemma k2_pair_eq {x : Fin 2 → ℕ} (hk : 1 ≤ 2) (i₀ : Fin 2)
    {u v : ℕ} (h0 : x i₀ = u) (h1 : x (nextIdx hk i₀) = v) :
    x ⟨0, hk⟩ = u ∨ x ⟨0, hk⟩ = v := by
  fin_cases i₀
  · left; exact h0
  · right; have hn : nextIdx hk ⟨1, by decide⟩ = ⟨0, hk⟩ := by ext; simp [nextIdx]
    rw [hn] at h1; exact h1

private lemma k3_triple_eq {x : Fin 3 → ℕ} (hk : 0 < 3) (i₀ : Fin 3)
    {u v w : ℕ} (h0 : x i₀ = u) (h1 : x (nextIdx hk i₀) = v)
    (h2 : x (nextIdx hk (nextIdx hk i₀)) = w) :
    x ⟨0, hk⟩ = u ∨ x ⟨0, hk⟩ = v ∨ x ⟨0, hk⟩ = w := by
  fin_cases i₀
  · exact Or.inl h0
  · have hn2 : nextIdx hk (nextIdx hk ⟨1, by decide⟩) = ⟨0, hk⟩ := by ext; simp [nextIdx]
    rw [hn2] at h2; exact Or.inr (Or.inr h2)
  · have hn1 : nextIdx hk ⟨2, by decide⟩ = ⟨0, hk⟩ := by ext; simp [nextIdx]
    rw [hn1] at h1; exact Or.inr (Or.inl h1)

/-- **Universal Algebraic `k = 1` Fixed-Point Law (`∀ a ≥ 3, x₀ ∈ ℕ`)**:
EVERY `1`-odd-step cycle `SyrOddCycleAny a b 1` (`b = ±1`, `a ≥ 3`) in `ℕ` MUST have `x₀ = 1`
(forcing `a + b = 2^v`), with ZERO upper bound on `a`! -/
theorem syrOddCycleAny_k1_min_one {a : ℕ} {b : ℤ} (_ha : 3 ≤ a) (hb : b = 1 ∨ b = -1)
    (c : SyrOddCycleAny a b 1) :
    c.x ⟨0, c.hk⟩ = 1 ∧ (a : ℤ) + b = ((2 ^ c.v ⟨0, c.hk⟩ : ℕ) : ℤ) := by
  have hstep := c.hstep ⟨0, c.hk⟩
  have hn : nextIdx c.hk ⟨0, c.hk⟩ = ⟨0, c.hk⟩ := by ext; simp [nextIdx]
  rw [hn] at hstep
  let x : ℕ := c.x ⟨0, c.hk⟩
  let v : ℕ := c.v ⟨0, c.hk⟩
  have hxeq : x = 1 := by
    have hstep' : (a : ℤ) * (x : ℤ) + b = (2 : ℤ) ^ v * (x : ℤ) := by
      change (a : ℤ) * (x : ℤ) + b = ((2 ^ v * x : ℕ) : ℤ) at hstep
      push_cast at hstep
      exact hstep
    rcases hb with rfl | rfl
    · have hdiv : (x : ℤ) ∣ (2 : ℤ) ^ v * x - (a : ℤ) * x :=
        ⟨(2 : ℤ) ^ v - (a : ℤ), by ring⟩
      have h1 : (2 : ℤ) ^ v * x - (a : ℤ) * x = 1 := by linarith
      rw [h1] at hdiv
      exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp (by simpa using hdiv))
    · have hdiv : (x : ℤ) ∣ (a : ℤ) * x - (2 : ℤ) ^ v * x :=
        ⟨(a : ℤ) - (2 : ℤ) ^ v, by ring⟩
      have h1 : (a : ℤ) * x - (2 : ℤ) ^ v * x = 1 := by linarith
      rw [h1] at hdiv
      exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp (by simpa using hdiv))
  refine ⟨hxeq, ?_⟩
  change (a : ℤ) * (x : ℤ) + b = ((2 ^ v * x : ℕ) : ℤ) at hstep
  rw [hxeq, Nat.mul_one, Nat.cast_one, mul_one] at hstep
  exact hstep

theorem compIterPM_pos_of_pos {a n : ℕ} {b : ℤ} (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1)
    (hn : 1 ≤ n) : ∀ t : ℕ, 1 ≤ compIterPM a b t n := by
  intro t
  induction t with
  | zero => simpa [compIterPM_zero] using hn
  | succ t ih =>
    rw [compIterPM_succ]
    unfold compStepPM
    by_cases he : compIterPM a b t n % 2 = 0
    · simp only [he, ↓reduceIte]; omega
    · simp only [he, ↓reduceIte]
      have hax : 3 ≤ a * compIterPM a b t n := by nlinarith
      rcases hb with rfl | rfl <;> norm_num <;> omega

theorem compIterPM_pow2_mul {a : ℕ} {b : ℤ} :
    ∀ d n : ℕ, 1 ≤ n →
      (∀ j < d, compIterPM a b j n % 2 = 0) →
      2 ^ d * compIterPM a b d n = n := by
  intro d
  induction d with
  | zero => intro n _ _; simp [compIterPM_zero]
  | succ d ih =>
    intro n hn heven
    have he0 : n % 2 = 0 := by simpa [compIterPM_zero] using heven 0 (Nat.zero_lt_succ d)
    have hstep : compStepPM a b n = n / 2 := compStepPM_even b he0
    have hge1 : 1 ≤ n / 2 := by omega
    have hshift : ∀ r : ℕ, compIterPM a b r (n / 2) = compIterPM a b (r + 1) n := by
      intro r
      rw [Nat.add_comm r 1, compIterPM_add, compIterPM_succ, compIterPM_zero, hstep]
    have heven' : ∀ j < d, compIterPM a b j (n / 2) % 2 = 0 := by
      intro j hj
      rw [hshift j]
      exact heven (j + 1) (by omega)
    have ih' := ih (n / 2) hge1 heven'
    rw [hshift d] at ih'
    rw [pow_succ', mul_assoc, ih']
    omega

theorem length_filter_range_add (p : ℕ → Bool) (a b : ℕ) :
    ((List.range (a + b)).filter p).length =
      ((List.range a).filter p).length + ((List.range b).filter (fun j => p (a + j))).length := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, List.range_succ, List.filter_append, List.length_append, ih]
    conv_rhs => rw [List.range_succ, List.filter_append, List.length_append]
    rw [Nat.add_assoc]
    congr 1
    by_cases hp : p (a + b) = true <;> simp [hp]

theorem length_filter_range_all_true (p : ℕ → Bool) (N : ℕ)
    (hp : ∀ j < N, p j = true) : ((List.range N).filter p).length = N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.filter_append, List.length_append,
      ih (fun j hj => hp j (Nat.lt_succ_of_lt hj))]
    have hpN : p N = true := hp N (Nat.lt_succ_self N)
    simp [hpN]

theorem length_filter_range_all_false (p : ℕ → Bool) (N : ℕ)
    (hp : ∀ j < N, p j = false) : ((List.range N).filter p).length = 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.filter_append, List.length_append,
      ih (fun j hj => hp j (Nat.lt_succ_of_lt hj))]
    have hpN : p N = false := hp N (Nat.lt_succ_self N)
    simp [hpN]

/-- General minimal-orbit extraction from ANY `AxbMCycle a b m` (even without minimal period!):
extracts `1 ≤ K_min`, `Q ≥ 1` with `C.K = Q * K_min`, `K_min ∣ C.K`, AND
`c_min : SyrOddCycleAny a b K_min` rooted at `c_min.x ⟨0, c_min.hk⟩ = C.t ⟨0, C.hm⟩`. -/
theorem axbMCycle_to_syrOddCycleAny_minOrbit {a m : ℕ} {b : ℤ}
    (ha : 3 ≤ a) (ha_odd : a % 2 = 1) (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle a b m) :
    ∃ K_min Q : ℕ, 1 ≤ K_min ∧ 1 ≤ Q ∧ C.K = Q * K_min ∧ K_min ∣ C.K ∧
      ((∀ t : ℕ, 0 < t → t < C.S → compIterPM a b t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) → Q = 1) ∧
      ∃ c : SyrOddCycleAny a b K_min, c.x ⟨0, c.hk⟩ = C.t ⟨0, C.hm⟩ := by
  classical
  let t₀ : ℕ := C.t ⟨0, C.hm⟩
  let g : ℕ → ℕ := fun t => compIterPM a b t t₀
  have hg_pos : ∀ t : ℕ, 1 ≤ g t := fun t => compIterPM_pos_of_pos ha hb (C.ht_pos _) t
  have hg_S : g C.S = t₀ := C.compIterPM_S ⟨0, C.hm⟩
  have hS_ge1 : 1 ≤ C.S := le_trans C.K_pos (by unfold AxbMCycle.S; omega)
  have hex_per : ∃ t : ℕ, 0 < t ∧ g t = t₀ := ⟨C.S, hS_ge1, hg_S⟩
  let p : ℕ := Nat.find hex_per
  have hp_spec : 0 < p ∧ g p = t₀ := Nat.find_spec hex_per
  have hp1 : 1 ≤ p := hp_spec.1
  have hg_p : g p = t₀ := hp_spec.2
  have hp_min : ∀ t : ℕ, 0 < t → t < p → g t ≠ t₀ := by
    intro t ht1 ht2 hgt
    exact Nat.find_min hex_per ht2 ⟨ht1, hgt⟩
  have hg_per : ∀ q r : ℕ, g (q * p + r) = g r := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      have heq : (q + 1) * p + r = p + (q * p + r) := by ring
      have hgp : compIterPM a b p t₀ = t₀ := hg_p
      dsimp [g]
      rw [heq, compIterPM_add, hgp]
      exact ih r
  have hp_dvd_S : p ∣ C.S := by
    by_contra hnd
    have hrem_pos : 0 < C.S % p := Nat.pos_of_ne_zero (fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0))
    have hrem_lt : C.S % p < p := Nat.mod_lt C.S hp1
    have hdiv_eq : (C.S / p) * p + (C.S % p) = C.S := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod C.S p
    have hg_rem : g (C.S % p) = t₀ := by
      have h1 := hg_per (C.S / p) (C.S % p)
      rw [hdiv_eq, hg_S] at h1
      exact h1.symm
    exact hp_min (C.S % p) hrem_pos hrem_lt hg_rem
  let Q := C.S / p
  have hS_Qp : C.S = Q * p := (Nat.div_mul_cancel hp_dvd_S).symm
  have hQ1 : 1 ≤ Q := by
    rcases eq_or_lt_of_le (Nat.zero_le Q) with h0 | hpos
    · rw [← h0, zero_mul] at hS_Qp; omega
    · exact hpos
  let predOdd : ℕ → Bool := fun t => decide (g t % 2 = 1)
  let bPref : ℕ → ℕ := fun n =>
    ∑ j ∈ Finset.range n, (C.k ⟨j % m, Nat.mod_lt _ C.hm⟩ + C.l ⟨j % m, Nat.mod_lt _ C.hm⟩)
  let kPref : ℕ → ℕ := fun n =>
    ∑ j ∈ Finset.range n, C.k ⟨j % m, Nat.mod_lt _ C.hm⟩
  have hbPref_g : ∀ n : ℕ, g (bPref n) = C.t ⟨n % m, Nat.mod_lt _ C.hm⟩ := by
    intro n
    induction n with
    | zero =>
      simp only [bPref, Finset.range_zero, Finset.sum_empty, Nat.zero_mod, g, compIterPM_zero, t₀]
    | succ n ih =>
      have hsum : bPref (n + 1) =
          bPref n + (C.k ⟨n % m, Nat.mod_lt _ C.hm⟩ + C.l ⟨n % m, Nat.mod_lt _ C.hm⟩) := by
        dsimp [bPref]; exact Finset.sum_range_succ _ n
      rw [hsum]
      dsimp [g] at ih ⊢
      rw [compIterPM_add, ih, C.hclose]
      have hnext : nextIdx C.hm ⟨n % m, Nat.mod_lt _ C.hm⟩ =
          ⟨(n + 1) % m, Nat.mod_lt _ C.hm⟩ := by
        ext; exact Nat.mod_add_mod n m 1
      rw [hnext]
  have hpref_len : ∀ n : ℕ, ((List.range (bPref n)).filter predOdd).length = kPref n := by
    intro n
    induction n with
    | zero => simp [bPref, kPref]
    | succ n ih =>
      let idx : Fin m := ⟨n % m, Nat.mod_lt _ C.hm⟩
      have hsum_b : bPref (n + 1) = bPref n + (C.k idx + C.l idx) := by
        dsimp [bPref, idx]; exact Finset.sum_range_succ _ n
      have hsum_k : kPref (n + 1) = kPref n + C.k idx := by
        dsimp [kPref, idx]; exact Finset.sum_range_succ _ n
      rw [hsum_b, hsum_k, length_filter_range_add, ih]
      congr 1
      have hsplit := length_filter_range_add (fun j => predOdd (bPref n + j)) (C.k idx) (C.l idx)
      have h1 : ((List.range (C.k idx)).filter (fun j => predOdd (bPref n + j))).length = C.k idx := by
        refine length_filter_range_all_true _ (C.k idx) fun j hj => ?_
        have hgj : g (bPref n + j) = compIterPM a b j (C.t idx) := by
          dsimp [g]; rw [compIterPM_add, show compIterPM a b (bPref n) t₀ = C.t idx from hbPref_g n]
        simp only [predOdd, hgj, decide_eq_true_eq]
        exact C.hodd idx j hj
      have h2 : ((List.range (C.l idx)).filter
          (fun r => predOdd (bPref n + (C.k idx + r)))).length = 0 := by
        refine length_filter_range_all_false _ (C.l idx) fun r hr => ?_
        have hgj : g (bPref n + (C.k idx + r)) = compIterPM a b (C.k idx + r) (C.t idx) := by
          dsimp [g]; rw [compIterPM_add, show compIterPM a b (bPref n) t₀ = C.t idx from hbPref_g n]
        have hev : compIterPM a b (C.k idx + r) (C.t idx) % 2 = 0 :=
          C.heven idx (C.k idx + r) (Nat.le_add_right _ _) (by omega)
        simp only [predOdd, hgj, hev, decide_eq_false_iff_not]
        omega
      omega
  have hbPref_m : bPref m = C.S := by
    dsimp [bPref]
    rw [C.S_eq_sum]
    rw [← Fin.sum_univ_eq_sum_range (fun j => C.k ⟨j % m, Nat.mod_lt _ C.hm⟩ + C.l ⟨j % m, Nat.mod_lt _ C.hm⟩) m]
    refine Finset.sum_congr rfl fun j _ => ?_
    have heq : (⟨j.1 % m, Nat.mod_lt _ C.hm⟩ : Fin m) = j := Fin.ext (Nat.mod_eq_of_lt j.2)
    rw [heq]
  have hkPref_m : kPref m = C.K := by
    dsimp [kPref]
    unfold AxbMCycle.K
    rw [← Fin.sum_univ_eq_sum_range (fun j => C.k ⟨j % m, Nat.mod_lt _ C.hm⟩) m]
    refine Finset.sum_congr rfl fun j _ => ?_
    have heq : (⟨j.1 % m, Nat.mod_lt _ C.hm⟩ : Fin m) = j := Fin.ext (Nat.mod_eq_of_lt j.2)
    rw [heq]
  have hS_len : ((List.range C.S).filter predOdd).length = C.K := by
    have h := hpref_len m
    rwa [hbPref_m, hkPref_m] at h
  let oddList : List ℕ := (List.range p).filter predOdd
  let K_min : ℕ := oddList.length
  have hlen_mul : ∀ q : ℕ, ((List.range (q * p)).filter predOdd).length = q * K_min := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, length_filter_range_add, ih]
      have hsh : (fun j => predOdd (q * p + j)) = predOdd := by
        funext j; simp only [predOdd, hg_per]
      rw [hsh]
      change q * K_min + K_min = (q + 1) * K_min
      ring
  have hK_eq : C.K = Q * K_min := by rw [← hS_len, hS_Qp, hlen_mul Q]
  have h0_mem : (0 : ℕ) ∈ oddList := by
    rw [List.mem_filter]
    refine ⟨List.mem_range.mpr hp1, ?_⟩
    simp only [predOdd, g, compIterPM_zero, t₀]
    exact decide_eq_true (C.ht_odd ⟨0, C.hm⟩)
  have hK_pos : 1 ≤ K_min := List.length_pos_of_mem h0_mem
  have hg_inj : ∀ t₁ t₂ : ℕ, t₁ < p → t₂ < p → g t₁ = g t₂ → t₁ = t₂ := by
    intro t₁ t₂ ht₁ ht₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with h12 | h21
    · let d := t₂ - t₁
      have hd1 : 0 < d := by omega
      have hd2 : d < p := by omega
      have hdiff : g d = t₀ := by
        have hcomp : compIterPM a b (p - t₁) (g t₁) = g p := by
          dsimp [g]; rw [← compIterPM_add, show t₁ + (p - t₁) = p by omega]
        have hcomp2 : compIterPM a b (p - t₁) (g t₂) = g (d + p) := by
          dsimp [g]; rw [← compIterPM_add]; congr 1; omega
        rw [heq] at hcomp
        have hp_eq := hcomp.symm.trans hcomp2
        have hp2 : g (d + p) = g d := by
          have h1 := hg_per 1 d
          rwa [one_mul, Nat.add_comm] at h1
        rw [hp2, hg_p] at hp_eq
        exact hp_eq.symm
      exact hp_min d hd1 hd2 hdiff
    · let d := t₁ - t₂
      have hd1 : 0 < d := by omega
      have hd2 : d < p := by omega
      have hdiff : g d = t₀ := by
        have hcomp : compIterPM a b (p - t₂) (g t₂) = g p := by
          dsimp [g]; rw [← compIterPM_add, show t₂ + (p - t₂) = p by omega]
        have hcomp2 : compIterPM a b (p - t₂) (g t₁) = g (d + p) := by
          dsimp [g]; rw [← compIterPM_add]; congr 1; omega
        rw [← heq] at hcomp
        have hp_eq := hcomp.symm.trans hcomp2
        have hp2 : g (d + p) = g d := by
          have h1 := hg_per 1 d
          rwa [one_mul, Nat.add_comm] at h1
        rw [hp2, hg_p] at hp_eq
        exact hp_eq.symm
      exact hp_min d hd1 hd2 hdiff
  have hsorted : oddList.Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
  let pos : Fin K_min → ℕ := fun i => oddList[i.1]
  have hpos_mem : ∀ i : Fin K_min, pos i ∈ oddList := fun i => List.getElem_mem _
  have hpos_lt : ∀ i : Fin K_min, pos i < p := fun i => by
    have hmem := hpos_mem i
    rw [List.mem_filter, List.mem_range] at hmem
    exact hmem.1
  have hpos_odd : ∀ i : Fin K_min, g (pos i) % 2 = 1 := fun i => by
    have hmem := hpos_mem i
    rw [List.mem_filter] at hmem
    simpa [predOdd] using hmem.2
  have hpos_mono : ∀ {i j : Fin K_min}, i < j → pos i < pos j := fun {i j} hij =>
    List.pairwise_iff_getElem.mp hsorted i.1 j.1 i.2 j.2 hij
  have hmem_pos : ∀ t ∈ oddList, ∃ j : Fin K_min, pos j = t := fun t ht => by
    obtain ⟨idx, hidx_lt, rfl⟩ := List.mem_iff_getElem.mp ht
    exact ⟨⟨idx, hidx_lt⟩, rfl⟩
  have hpos0 : pos ⟨0, hK_pos⟩ = 0 := by
    obtain ⟨j₀, hj₀⟩ := hmem_pos 0 h0_mem
    by_cases hj : j₀.1 = 0
    · have hj_eq : j₀ = ⟨0, hK_pos⟩ := Fin.ext hj
      rwa [hj_eq] at hj₀
    · have hlt : pos ⟨0, hK_pos⟩ < pos j₀ := hpos_mono (by change 0 < j₀.1; omega)
      omega
  let nextPos : Fin K_min → ℕ := fun i =>
    if h : i.1 + 1 < K_min then pos ⟨i.1 + 1, h⟩ else p
  have hnextPos_gt : ∀ i : Fin K_min, pos i < nextPos i := by
    intro i; dsimp [nextPos]
    split_ifs with hi
    · exact hpos_mono (by change i.1 < i.1 + 1; omega)
    · exact hpos_lt i
  have hnextPos_le : ∀ i : Fin K_min, nextPos i ≤ p := by
    intro i; dsimp [nextPos]
    split_ifs with hi
    · exact le_of_lt (hpos_lt _)
    · exact le_refl p
  have hmid_even : ∀ i : Fin K_min, ∀ t : ℕ, pos i < t → t < nextPos i → g t % 2 = 0 := by
    intro i t ht1 ht2
    by_contra hne
    have hmod1 : g t % 2 = 1 := by omega
    have ht_mem : t ∈ oddList := by
      rw [List.mem_filter]
      exact ⟨List.mem_range.mpr (lt_of_lt_of_le ht2 (hnextPos_le i)), by simpa [predOdd] using hmod1⟩
    obtain ⟨j, rfl⟩ := hmem_pos t ht_mem
    have hij : i < j := by
      by_contra hle
      have hji : j ≤ i := le_of_not_gt hle
      rcases eq_or_lt_of_le hji with rfl | hlt_ji
      · omega
      · exact absurd (hpos_mono hlt_ji) (by omega)
    dsimp [nextPos] at ht2
    split_ifs at ht2 with hi
    · have hle_nxt : (⟨i.1 + 1, hi⟩ : Fin K_min) ≤ j := by change i.1 + 1 ≤ j.1; exact hij
      rcases eq_or_lt_of_le hle_nxt with heq | hlt
      · rw [heq] at ht2; omega
      · exact absurd (hpos_mono hlt) (by omega)
    · have hj_lt : j.1 < K_min := j.2
      have : i.1 < j.1 := hij
      omega
  have hg_nextPos : ∀ i : Fin K_min, g (nextPos i) = g (pos (nextIdx hK_pos i)) := by
    intro i; dsimp [nextPos]
    split_ifs with hi
    · have heq : nextIdx hK_pos i = ⟨i.1 + 1, hi⟩ := by
        ext; dsimp [nextIdx]; exact Nat.mod_eq_of_lt hi
      rw [heq]
    · have hi_last : i.1 + 1 = K_min := by omega
      have heq : nextIdx hK_pos i = ⟨0, hK_pos⟩ := by
        ext; dsimp [nextIdx]; rw [hi_last, Nat.mod_self]
      rw [heq, hpos0, hg_p]
      simp [g, compIterPM_zero]
  let xFun : Fin K_min → ℕ := fun i => g (pos i)
  let vFun : Fin K_min → ℕ := fun i => nextPos i - pos i
  let c : SyrOddCycleAny a b K_min :=
    { hk := hK_pos
      x := xFun
      v := vFun
      hx_pos := fun i => hg_pos (pos i)
      hx_odd := hpos_odd
      hx_inj := fun {i j} heq => by
        have hpos_eq := hg_inj (pos i) (pos j) (hpos_lt i) (hpos_lt j) heq
        exact Fin.ext (by
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
          · exact absurd hpos_eq (Nat.ne_of_lt (hpos_mono (show i < j from hlt)))
          · exact absurd hpos_eq.symm (Nat.ne_of_lt (hpos_mono (show j < i from hlt))))
      hv_pos := fun i => by dsimp [vFun]; have := hnextPos_gt i; omega
      hstep := fun i => by
        let xi := g (pos i)
        have hodd_xi : xi % 2 = 1 := hpos_odd i
        have hge1_xi : 1 ≤ xi := hg_pos (pos i)
        have hstep1 : compStepPM a b xi = g (pos i + 1) := by
          dsimp [xi, g]; exact (compIterPM_succ a b (pos i) t₀).symm
        let d := nextPos i - (pos i + 1)
        have hd_even : ∀ j < d, compIterPM a b j (g (pos i + 1)) % 2 = 0 := by
          intro j hj
          have hj_eq : compIterPM a b j (g (pos i + 1)) = g (pos i + 1 + j) := by
            dsimp [g]; rw [← compIterPM_add]
          rw [hj_eq]
          exact hmid_even i (pos i + 1 + j) (by omega) (by omega)
        have hmul_eq : 2 ^ d * compIterPM a b d (g (pos i + 1)) = g (pos i + 1) :=
          compIterPM_pow2_mul d (g (pos i + 1)) (hg_pos _) hd_even
        have hg_end : compIterPM a b d (g (pos i + 1)) = g (nextPos i) := by
          dsimp [g]
          rw [← compIterPM_add, show pos i + 1 + d = nextPos i by have := hnextPos_gt i; omega]
        rw [hg_end, hg_nextPos i] at hmul_eq
        have hv_eq : vFun i = d + 1 := by dsimp [vFun, d]; have := hnextPos_gt i; omega
        have hodd_val : ((a : ℤ) * (xi : ℤ) + b) = ((2 * compStepPM a b xi : ℕ) : ℤ) := by
          unfold compStepPM
          have hne_ev : ¬ (xi % 2 = 0) := by omega
          simp only [hne_ev, ↓reduceIte]
          have ha2 : ∃ a2, a = 2 * a2 + 1 := ⟨a / 2, by omega⟩
          have hx2 : ∃ x2, xi = 2 * x2 + 1 := ⟨xi / 2, by omega⟩
          rcases ha2 with ⟨a2, ha2⟩
          rcases hx2 with ⟨x2, hx2⟩
          let m : ℕ := 2 * a2 * x2 + a2 + x2
          have haxi : a * xi = 2 * m + 1 := by dsimp [m]; rw [ha2, hx2]; ring
          have haxiZ : (a : ℤ) * (xi : ℤ) = 2 * (m : ℤ) + 1 := by exact_mod_cast haxi
          rcases hb with rfl | rfl <;> (norm_num; simp only [haxiZ, haxi]; omega)
        rw [hodd_val, hstep1, ← hmul_eq]
        dsimp [xFun]
        rw [hv_eq, pow_succ']
        ring }
  refine ⟨K_min, Q, hK_pos, hQ1, hK_eq, ⟨Q, by rw [hK_eq, mul_comm]⟩, ?_, c, ?_⟩
  · intro hmin_S
    have hp_eq : p = C.S := by
      have hp_le : p ≤ C.S := Nat.find_min' hex_per ⟨hS_ge1, hg_S⟩
      by_contra hne
      exact hmin_S p hp1 (by omega) hg_p
    dsimp [Q]
    rw [hp_eq]
    exact Nat.div_self hS_ge1
  · change g (pos ⟨0, hK_pos⟩) = t₀
    rw [hpos0]
    simp [g, compIterPM_zero]

/-- Exact bridge from any minimal-period `AxbMCycle a b m` to `SyrOddCycleAny a b C.K`. -/
theorem axbMCycle_to_syrOddCycleAny_of_minPeriod {a m : ℕ} {b : ℤ}
    (ha : 3 ≤ a) (ha_odd : a % 2 = 1) (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle a b m)
    (hmin : ∀ t : ℕ, 0 < t → t < C.S → compIterPM a b t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) :
    ∃ c : SyrOddCycleAny a b C.K, c.x ⟨0, c.hk⟩ = C.t ⟨0, C.hm⟩ := by
  obtain ⟨K_min, Q, _, _, hK_eq, _, hQ1, c, hc0⟩ :=
    axbMCycle_to_syrOddCycleAny_minOrbit ha ha_odd hb C
  have hQ_eq : Q = 1 := hQ1 hmin
  have hK_full : K_min = C.K := by rw [hK_eq, hQ_eq, one_mul]
  subst hK_full
  exact ⟨c, hc0⟩

private lemma compIterPM_pow2_mul_drop {a : ℕ} (b : ℤ) (L X : ℕ) :
    ∀ s : ℕ, s ≤ L → compIterPM a b s (2 ^ L * X) = 2 ^ (L - s) * X := by
  intro s
  induction s with
  | zero => intro _; simp [compIterPM_zero]
  | succ s ih =>
    intro hs
    rw [compIterPM_succ, ih (by omega)]
    have hsub : L - s = (L - (s + 1)) + 1 := by omega
    rw [hsub, pow_succ', mul_assoc]
    have hev : (2 * (2 ^ (L - (s + 1)) * X)) % 2 = 0 := by omega
    rw [compStepPM_even b hev]
    omega

private lemma syrOddCycleAny_compStepPM {a k : ℕ} {b : ℤ}
    (_ha : 3 ≤ a) (ha_odd : a % 2 = 1) (hb : b = 1 ∨ b = -1)
    (c : SyrOddCycleAny a b k) (r : Fin k) :
    compStepPM a b (c.x r) = 2 ^ (c.v r - 1) * c.x (nextIdx c.hk r) := by
  have hx_odd := c.hx_odd r
  have hx_pos := c.hx_pos r
  have hv_pos := c.hv_pos r
  have hstep := c.hstep r
  have hodd_val : ((a : ℤ) * (c.x r : ℤ) + b) = ((2 * compStepPM a b (c.x r) : ℕ) : ℤ) := by
    unfold compStepPM
    have hne_ev : ¬ (c.x r % 2 = 0) := by omega
    simp only [hne_ev, ↓reduceIte]
    have ha2 : ∃ a2, a = 2 * a2 + 1 := ⟨a / 2, by omega⟩
    have hx2 : ∃ x2, c.x r = 2 * x2 + 1 := ⟨c.x r / 2, by omega⟩
    rcases ha2 with ⟨a2, ha2⟩
    rcases hx2 with ⟨x2, hx2⟩
    let m : ℕ := 2 * a2 * x2 + a2 + x2
    have hmul : (2 * a2 + 1) * (2 * x2 + 1) = a * c.x r := congrArg₂ (· * ·) ha2.symm hx2.symm
    have haxi : a * c.x r = 2 * m + 1 := by dsimp [m]; rw [← hmul]; ring
    have haxiZ : (a : ℤ) * (c.x r : ℤ) = 2 * (m : ℤ) + 1 := by exact_mod_cast haxi
    rcases hb with rfl | rfl <;> (norm_num; simp only [haxiZ, haxi]; omega)
  have hpow : 2 ^ c.v r = 2 * 2 ^ (c.v r - 1) := by
    conv_lhs => rw [show c.v r = (c.v r - 1) + 1 by omega, pow_succ']
  have heqZ : ((2 * compStepPM a b (c.x r) : ℕ) : ℤ) =
      ((2 * (2 ^ (c.v r - 1) * c.x (nextIdx c.hk r)) : ℕ) : ℤ) := by
    rw [← hodd_val, hstep, hpow, mul_assoc]
  have heqN : 2 * compStepPM a b (c.x r) = 2 * (2 ^ (c.v r - 1) * c.x (nextIdx c.hk r)) := by
    exact_mod_cast heqZ
  omega

/-- Every `SyrOddCycleAny a b k` (`a ≥ 3`, `b ∈ {±1}`) EXCEPT `(3, -1, k = 1)` ({1} with `v = 1`)
MUST possess at least one compressed descent step `2 ≤ c.v i` (`l_i ≥ 1`), so it partitions into
a valid `AxbMCycle a b m` (`m ≥ 1`). -/
theorem syrOddCycleAny_exists_v_ge_two_of_ne_3m_1 {a k : ℕ} {b : ℤ}
    (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1) (hne : ¬ (a = 3 ∧ b = -1 ∧ k = 1))
    (c : SyrOddCycleAny a b k) :
    ∃ i : Fin k, 2 ≤ c.v i := by
  by_contra hnone
  have hv1 : ∀ i : Fin k, c.v i = 1 := by
    intro i
    have hpos := c.hv_pos i
    have hn2 : ¬ (2 ≤ c.v i) := fun h => hnone ⟨i, h⟩
    omega
  have hne_fin : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, c.hk⟩, Finset.mem_univ _⟩
  obtain ⟨i_max, _, himax⟩ := Finset.exists_max_image Finset.univ c.x hne_fin
  let M : ℕ := c.x i_max
  let xN : ℕ := c.x (nextIdx c.hk i_max)
  have hM1 : 1 ≤ M := c.hx_pos i_max
  have hstep := c.hstep i_max
  rw [hv1 i_max, pow_one] at hstep
  have hstep' : (a : ℤ) * (M : ℤ) + b = 2 * (xN : ℤ) := by
    change (a : ℤ) * (M : ℤ) + b = ((2 * xN : ℕ) : ℤ) at hstep
    push_cast at hstep
    exact hstep
  have hxN_le : xN ≤ M := himax _ (Finset.mem_univ _)
  by_cases ha4 : 4 ≤ a
  · have haZ : (4 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha4
    have hMZ : (1 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM1
    have haM : (4 : ℤ) * (M : ℤ) ≤ (a : ℤ) * (M : ℤ) := by nlinarith
    have hnextZ : (xN : ℤ) ≤ (M : ℤ) := by exact_mod_cast hxN_le
    rcases hb with rfl | rfl <;> omega
  · have ha3_eq : a = 3 := by omega
    have ha3Z : (a : ℤ) = 3 := by exact_mod_cast ha3_eq
    rw [ha3Z] at hstep'
    rcases hb with rfl | rfl
    · have hnextZ : (xN : ℤ) ≤ (M : ℤ) := by exact_mod_cast hxN_le
      have hMZ : (1 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM1
      omega
    · have hk2 : 2 ≤ k := by
        by_contra hlt
        have hk1 : k = 1 := by have := c.hk; omega
        exact hne ⟨ha3_eq, rfl, hk1⟩
      have hne_idx : nextIdx c.hk i_max ≠ i_max := by
        intro h
        have hval := congrArg Fin.val h
        dsimp [nextIdx] at hval
        by_cases hsum : i_max.1 + 1 < k
        · rw [Nat.mod_eq_of_lt hsum] at hval; omega
        · have hi_last : i_max.1 + 1 = k := by have := i_max.2; omega
          rw [hi_last, Nat.mod_self] at hval; omega
      have hne_x : xN ≠ M := fun h => hne_idx (c.hx_inj h)
      have hnextZ : (xN : ℤ) ≤ (M : ℤ) - 1 := by omega
      omega

/-- Balanced `dK`-depth barrier checker over `1 ≤ k ≤ K_cap` excluding two outlier lengths `k₁, k₂`. -/
def checkBminRangeExcl2Fast (a : ℕ) (isPlus : Bool) (B K_cap k₁ k₂ dK : ℕ) : Bool :=
  allTree (fun j =>
    let k := j + 1
    if k ≤ K_cap ∧ k ≠ k₁ ∧ k ≠ k₂ then checkBminFast a isPlus B k else true) dK 0

private lemma syrOddCycleAny_min_lt_rangeExcl2 {a B K_cap k₁ k₂ dK k : ℕ} {b : ℤ}
    (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1) (hB : 1 ≤ B) (hk1 : 1 ≤ k) (hk2 : k ≤ K_cap)
    (hne1 : k ≠ k₁) (hne2 : k ≠ k₂)
    (hKd : K_cap ≤ 2 ^ dK) (hk15 : k < 2 ^ 15) (hpa : a ^ k < (2 ^ 256) ^ 2)
    (hchk : checkBminRangeExcl2Fast a (decide (b = 1)) B K_cap k₁ k₂ dK = true)
    (c : SyrOddCycleAny a b k) : ∃ i₀ : Fin k, c.x i₀ < B := by
  have hj := allTree_sound _ dK 0 hchk (k - 1) (by omega)
  dsimp only at hj
  have hk_eq : 0 + (k - 1) + 1 = k := by omega
  rw [hk_eq] at hj
  simp only [hk2, hne1, hne2, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at hj
  exact syrOddCycleAny_min_lt_fast ha hb hB hk1 hk15 hpa hj c

/-- Chunked odd-prefix checker for `lo ≤ 2 * idx + 1 < hi` over `[baseLeaf .. baseLeaf + 2^dChunk)`. -/
def checkOddPrefixRangeChunk (a : ℕ) (isPlus : Bool) (chunkSize blocks lo hi : ℕ)
    (allowed : List ℕ) (dChunk baseLeaf : ℕ) : Bool :=
  allTree (fun i =>
    let x₀ := 2 * i + 1
    if lo ≤ x₀ ∧ x₀ < hi then directMacro a isPlus x₀ allowed chunkSize blocks (syrStepFast a isPlus x₀)
    else true) dChunk baseLeaf

theorem checkOddPrefixRangeChunk_sound {a chunkSize blocks lo hi : ℕ} {isPlus : Bool}
    {allowed : List ℕ} {dChunk baseLeaf : ℕ}
    (hchk : checkOddPrefixRangeChunk a isPlus chunkSize blocks lo hi allowed dChunk baseLeaf = true) :
    ∀ idx : ℕ, baseLeaf ≤ idx → idx < baseLeaf + 2 ^ dChunk → lo ≤ 2 * idx + 1 → 2 * idx + 1 < hi →
      directMacro a isPlus (2 * idx + 1) allowed chunkSize blocks
        (syrStepFast a isPlus (2 * idx + 1)) = true := by
  intro idx h1 h2 hlo hhi
  have h := allTree_sound _ dChunk baseLeaf hchk (idx - baseLeaf) (by omega)
  dsimp only at h
  have hsum : baseLeaf + (idx - baseLeaf) = idx := by omega
  rw [hsum] at h
  simpa [hlo, hhi] using h

/-- Outlier-split direct-return soundness theorem: covers `1 ≤ k ≤ K_cap` via fast `B_in`
for `k ∉ {k₁, k₂}` (plus `[1..B_in)` for all `k ≤ K_cap`) and isolated `B_out` for `k ∈ {k₁, k₂}`. -/
theorem checkDirectSplit2_sound
    {a B_in B_out K_cap k₁ k₂ dK cs_in bl_in cs_out bl_out k N_in N_out : ℕ} {b : ℤ}
    {allowed : List ℕ}
    (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1)
    (hBin1 : 1 ≤ B_in) (hBout1 : 1 ≤ B_out) (hBin_cov : B_in ≤ 2 * N_in) (hBout_cov : B_out ≤ 2 * N_out)
    (hk1 : 1 ≤ k) (hk2 : k ≤ K_cap) (hk1_pos : 1 ≤ k₁) (hk2_pos : 1 ≤ k₂)
    (hk1_15 : k₁ < 2 ^ 15) (hk2_15 : k₂ < 2 ^ 15)
    (hKd : K_cap ≤ 2 ^ dK) (hk15 : k < 2 ^ 15) (hpa : a ^ k < (2 ^ 256) ^ 2)
    (hcs_in : 1 ≤ cs_in) (hk_in : k ≤ cs_in * bl_in)
    (hcs_out : 1 ≤ cs_out) (hk1_out : k₁ ≤ cs_out * bl_out) (hk2_out : k₂ ≤ cs_out * bl_out)
    (hBexcl : checkBminRangeExcl2Fast a (decide (b = 1)) B_in K_cap k₁ k₂ dK = true)
    (hBk1 : checkBminFast a (decide (b = 1)) B_out k₁ = true)
    (hBk2 : checkBminFast a (decide (b = 1)) B_out k₂ = true)
    (hlow : ∀ idx < N_in, 2 * idx + 1 < B_in →
      directMacro a (decide (b = 1)) (2 * idx + 1) allowed cs_in bl_in
        (syrStepFast a (decide (b = 1)) (2 * idx + 1)) = true)
    (hhigh : ∀ idx < N_out, B_in ≤ 2 * idx + 1 → 2 * idx + 1 < B_out →
      directMacro a (decide (b = 1)) (2 * idx + 1) [] cs_out bl_out
        (syrStepFast a (decide (b = 1)) (2 * idx + 1)) = true)
    (c : SyrOddCycleAny a b k) :
    ∃ i₀ : Fin k, (∀ j : Fin k, c.x i₀ ≤ c.x j) ∧ c.x i₀ ∈ allowed := by
  obtain ⟨i₀, c', hx0_eq, hi0_all, hmin_lt⟩ := syrOddCycleAny_rotate_min c
  have hx0_pos : 1 ≤ c.x i₀ := c.hx_pos i₀
  have hx0_odd : c.x i₀ % 2 = 1 := c.hx_odd i₀
  let idx := (c.x i₀ - 1) / 2
  have hx_eq : 2 * idx + 1 = c.x i₀ := by omega
  by_cases hOut : k = k₁ ∨ k = k₂
  · have hBout_lt : ∃ i_lt : Fin k, c.x i_lt < B_out := by
      rcases hOut with rfl | rfl
      · exact syrOddCycleAny_min_lt_fast ha hb hBout1 hk1_pos hk1_15 hpa hBk1 c
      · exact syrOddCycleAny_min_lt_fast ha hb hBout1 hk2_pos hk2_15 hpa hBk2 c
    obtain ⟨i_lt, hi_lt⟩ := hBout_lt
    have hx0_lt_out : c.x i₀ < B_out := lt_of_le_of_lt (hi0_all i_lt) hi_lt
    by_cases hLow : c.x i₀ < B_in
    · have hidx_lt : idx < N_in := by omega
      have hleaf := hlow idx hidx_lt (by omega)
      rw [hx_eq, ← hx0_eq] at hleaf
      have hmem := directMacro_sound ha hb hcs_in hk1 hk_in c' hmin_lt hleaf
      rw [hx0_eq] at hmem
      exact ⟨i₀, hi0_all, hmem⟩
    · have hidx_lt : idx < N_out := by omega
      have hleaf := hhigh idx hidx_lt (by omega) (by omega)
      rw [hx_eq, ← hx0_eq] at hleaf
      have hk_out : k ≤ cs_out * bl_out := by
        rcases hOut with rfl | rfl <;> assumption
      have hmem := directMacro_sound ha hb hcs_out hk1 hk_out c' hmin_lt hleaf
      cases hmem
  · have hne1 : k ≠ k₁ := fun h => hOut (Or.inl h)
    have hne2 : k ≠ k₂ := fun h => hOut (Or.inr h)
    obtain ⟨i_lt, hi_lt⟩ := syrOddCycleAny_min_lt_rangeExcl2 ha hb hBin1 hk1 hk2 hne1 hne2
      hKd hk15 hpa hBexcl c
    have hx0_lt : c.x i₀ < B_in := lt_of_le_of_lt (hi0_all i_lt) hi_lt
    have hidx_lt : idx < N_in := by omega
    have hleaf := hlow idx hidx_lt (by omega)
    rw [hx_eq, ← hx0_eq] at hleaf
    have hmem := directMacro_sound ha hb hcs_in hk1 hk_in c' hmin_lt hleaf
    rw [hx0_eq] at hmem
    exact ⟨i₀, hi0_all, hmem⟩

/-- Exact converse bridge: EVERY `SyrOddCycleAny a b k` (`¬(a = 3 ∧ b = -1 ∧ k = 1)`) converts to
a primitive, minimal-period `C : AxbMCycle a b m` (`1 ≤ m ≤ k`) with `C.K = k` and
`C.S = ∑ i, c.v i`! -/
theorem syrOddCycleAny_to_axbMCycle {a k : ℕ} {b : ℤ}
    (ha : 3 ≤ a) (ha_odd : a % 2 = 1) (hb : b = 1 ∨ b = -1)
    (hne : ¬ (a = 3 ∧ b = -1 ∧ k = 1))
    (c : SyrOddCycleAny a b k) :
    ∃ m : ℕ, ∃ C : AxbMCycle a b m,
      1 ≤ m ∧ m ≤ k ∧ C.K = k ∧ C.S = ∑ i : Fin k, c.v i ∧
      C.IsPrimitive ∧
      (∀ t : ℕ, 0 < t → t < C.S → compIterPM a b t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) ∧
      ∃ i₀ : Fin k, C.t ⟨0, C.hm⟩ = c.x i₀ := by
  obtain ⟨i_end, hi_end⟩ := syrOddCycleAny_exists_v_ge_two_of_ne_3m_1 ha hb hne c
  let i₀ : Fin k := nextIdx c.hk i_end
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
  have hc'_last : 2 ≤ c'.v ⟨k - 1, by have := c.hk; omega⟩ := by
    have hsh : shiftIdx c.hk i₀ (k - 1) = i_end := by
      ext
      dsimp [i₀, shiftIdx, nextIdx]
      rw [Nat.mod_add_mod, show i_end.1 + 1 + (k - 1) = i_end.1 + k by have := c.hk; omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i_end.2]
    change 2 ≤ c.v (shiftIdx c.hk i₀ (k - 1))
    rw [hsh]
    exact hi_end
  let isEnd : ℕ → Bool := fun r => if h : r < k then decide (2 ≤ c'.v ⟨r, h⟩) else false
  let ends : List ℕ := (List.range k).filter isEnd
  let m : ℕ := ends.length
  have hk_last_mem : (k - 1) ∈ ends := by
    rw [List.mem_filter]
    refine ⟨List.mem_range.mpr (by have := c.hk; omega), ?_⟩
    have hk_lt : k - 1 < k := by have := c.hk; omega
    dsimp [isEnd]
    simp only [hk_lt, ↓reduceDIte, decide_eq_true_eq]
    exact hc'_last
  have hm1 : 1 ≤ m := List.length_pos_of_mem hk_last_mem
  have hm_le_k : m ≤ k := by
    calc m = ends.length := rfl
      _ ≤ (List.range k).length := List.length_filter_le _ _
      _ = k := List.length_range
  have hends_sorted : ends.Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
  let endPos : Fin m → ℕ := fun j => ends[j.1]
  have hendPos_mem : ∀ j : Fin m, endPos j ∈ ends := fun j => List.getElem_mem _
  have hendPos_lt : ∀ j : Fin m, endPos j < k := fun j => by
    have hmem := hendPos_mem j
    rw [List.mem_filter, List.mem_range] at hmem
    exact hmem.1
  have hendPos_ge2 : ∀ j : Fin m, 2 ≤ c'.v ⟨endPos j, hendPos_lt j⟩ := fun j => by
    have hmem := hendPos_mem j
    rw [List.mem_filter, List.mem_range] at hmem
    have his := hmem.2
    dsimp [isEnd] at his
    simp only [hmem.1, ↓reduceDIte, decide_eq_true_eq] at his
    exact his
  have hendPos_mono : ∀ {i j : Fin m}, i < j → endPos i < endPos j := fun {i j} hij =>
    List.pairwise_iff_getElem.mp hends_sorted i.1 j.1 i.2 j.2 hij
  have hendPos_le : ∀ {i j : Fin m}, i ≤ j → endPos i ≤ endPos j := fun {i j} hij => by
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_refl _
    · exact le_of_lt (hendPos_mono hlt)
  have hmem_endPos : ∀ r ∈ ends, ∃ j : Fin m, endPos j = r := fun r hr => by
    obtain ⟨idx, hidx_lt, rfl⟩ := List.mem_iff_getElem.mp hr
    exact ⟨⟨idx, hidx_lt⟩, rfl⟩
  have hendPos_last : endPos ⟨m - 1, by omega⟩ = k - 1 := by
    obtain ⟨j_last, hj_last⟩ := hmem_endPos (k - 1) hk_last_mem
    have hj_eq : j_last.1 = m - 1 := by
      by_contra hne_j
      have hj_lt : j_last < ⟨m - 1, by omega⟩ := by change j_last.1 < m - 1; have := j_last.2; omega
      have hlt_pos := hendPos_mono hj_lt
      have hle_pos := hendPos_lt ⟨m - 1, by omega⟩
      omega
    rw [← hj_last]; congr 1; exact Fin.ext hj_eq.symm
  let startPos : Fin m → ℕ := fun j =>
    if h : j.1 = 0 then 0 else endPos ⟨j.1 - 1, by omega⟩ + 1
  have hstart_le_end : ∀ j : Fin m, startPos j ≤ endPos j := by
    intro j
    dsimp [startPos]
    split_ifs with hj
    · omega
    · exact hendPos_mono (by change j.1 - 1 < j.1; omega)
  have hstart_lt_k : ∀ j : Fin m, startPos j < k := fun j =>
    lt_of_le_of_lt (hstart_le_end j) (hendPos_lt j)
  have hstart_mono : ∀ {i j : Fin m}, i < j → startPos i < startPos j := by
    intro i j hij
    have hj0 : j.1 ≠ 0 := by omega
    have hj_prev : i ≤ ⟨j.1 - 1, by omega⟩ := by change i.1 ≤ j.1 - 1; omega
    have h1 : startPos i ≤ endPos ⟨j.1 - 1, by omega⟩ :=
      le_trans (hstart_le_end i) (hendPos_le hj_prev)
    have hsj : startPos j = endPos ⟨j.1 - 1, by omega⟩ + 1 := by
      dsimp [startPos]
      split_ifs with h0
      · exact absurd h0 hj0
      · rfl
    omega
  have hmid_v1 : ∀ j : Fin m, ∀ r : ℕ, ∀ hr : r < k,
      startPos j ≤ r → r < endPos j → c'.v ⟨r, hr⟩ = 1 := by
    intro j r hr hs he
    have hr_not_mem : r ∉ ends := by
      intro hmem
      obtain ⟨j', hj'⟩ := hmem_endPos r hmem
      have hj'_lt : j' < j := by
        by_contra hle
        have hjj : j ≤ j' := le_of_not_gt hle
        have := hendPos_le hjj
        omega
      have hj0 : j.1 ≠ 0 := by have := j'.2; omega
      have hj'_le : j' ≤ ⟨j.1 - 1, by omega⟩ :=
        Fin.le_def.mpr (by change j'.1 ≤ j.1 - 1; exact Nat.le_pred_of_lt hj'_lt)
      have h1 := hendPos_le hj'_le
      dsimp [startPos] at hs
      split_ifs at hs with hj_eq
      · exact absurd hj_eq hj0
      · omega
    have his_false : isEnd r = false := by
      by_contra htr
      have his_true : isEnd r = true := Bool.eq_true_of_not_eq_false htr
      exact hr_not_mem (List.mem_filter.mpr ⟨List.mem_range.mpr hr, his_true⟩)
    dsimp [isEnd] at his_false
    simp only [hr, ↓reduceDIte, decide_eq_false_iff_not] at his_false
    have hpos := c'.hv_pos ⟨r, hr⟩
    omega
  let tFun : Fin m → ℕ := fun j => c'.x ⟨startPos j, hstart_lt_k j⟩
  let kFun : Fin m → ℕ := fun j => endPos j - startPos j + 1
  let lFun : Fin m → ℕ := fun j => c'.v ⟨endPos j, hendPos_lt j⟩ - 1
  have hblock_walk : ∀ j : Fin m, ∀ d : ℕ, ∀ hd : d ≤ endPos j - startPos j,
      compIterPM a b d (tFun j) =
        c'.x ⟨startPos j + d, by have := hstart_le_end j; have := hendPos_lt j; omega⟩ := by
    intro j d hd
    induction d with
    | zero => simp [tFun, compIterPM_zero]
    | succ d ih =>
      have hd' : d ≤ endPos j - startPos j := by omega
      have hprev := ih hd'
      rw [compIterPM_succ, hprev]
      let r : Fin k := ⟨startPos j + d, by have := hstart_le_end j; have := hendPos_lt j; omega⟩
      have hstep_c := syrOddCycleAny_compStepPM ha ha_odd hb c' r
      have hv_r : c'.v r = 1 :=
        hmid_v1 j (startPos j + d) r.2 (by omega) (by have := hstart_le_end j; omega)
      rw [hv_r, Nat.sub_self, pow_zero, one_mul] at hstep_c
      have hnxt : nextIdx c'.hk r =
          ⟨startPos j + (d + 1), by have := hstart_le_end j; have := hendPos_lt j; omega⟩ := by
        ext; dsimp [nextIdx, r]
        rw [Nat.add_assoc, Nat.mod_eq_of_lt (by have := hstart_le_end j; have := hendPos_lt j; omega)]
      rw [← hnxt]
      exact hstep_c
  let C : AxbMCycle a b m :=
    { hm := hm1
      t := tFun
      k := kFun
      l := lFun
      ht_pos := fun j => c'.hx_pos _
      ht_odd := fun j => c'.hx_odd _
      hk_pos := fun j => by dsimp [kFun]; omega
      hl_pos := fun j => by dsimp [lFun]; have := hendPos_ge2 j; omega
      hodd := fun j d hd => by
        dsimp [kFun] at hd
        rw [hblock_walk j d (by omega)]
        exact c'.hx_odd _
      heven := fun j d hd1 hd2 => by
        dsimp [kFun, lFun] at hd1 hd2
        let d_last := endPos j - startPos j
        have h_walk := hblock_walk j d_last (le_refl d_last)
        have hdr_pos : startPos j + d_last = endPos j := by dsimp [d_last]; have := hstart_le_end j; omega
        let r_end : Fin k := ⟨endPos j, hendPos_lt j⟩
        have h_end_eq : compIterPM a b d_last (tFun j) = c'.x r_end := by
          rw [h_walk]; congr 1; ext; exact hdr_pos
        have hstep1 : compIterPM a b (d_last + 1) (tFun j) =
            2 ^ lFun j * c'.x (nextIdx c'.hk r_end) := by
          rw [compIterPM_succ, h_end_eq]
          exact syrOddCycleAny_compStepPM ha ha_odd hb c' r_end
        let s := d - (d_last + 1)
        have hs_lt : s < lFun j := by dsimp [s, d_last, lFun]; omega
        have h_eq : d = (d_last + 1) + s := by dsimp [s, d_last]; omega
        have h_sub : compIterPM a b d (tFun j) =
            compIterPM a b s (compIterPM a b (d_last + 1) (tFun j)) := by
          rw [h_eq, compIterPM_add]
        rw [h_sub, hstep1, compIterPM_pow2_mul_drop b (lFun j) _ s (le_of_lt hs_lt)]
        have hrem : 1 ≤ lFun j - s := by omega
        rw [show lFun j - s = (lFun j - s - 1) + 1 by omega, pow_succ', mul_assoc]
        omega
      hclose := fun j => by
        dsimp [kFun, lFun]
        let d_last := endPos j - startPos j
        have h_walk := hblock_walk j d_last (le_refl d_last)
        have hdr_pos : startPos j + d_last = endPos j := by dsimp [d_last]; have := hstart_le_end j; omega
        let r_end : Fin k := ⟨endPos j, hendPos_lt j⟩
        have h_end_eq : compIterPM a b d_last (tFun j) = c'.x r_end := by
          rw [h_walk]; congr 1; ext; exact hdr_pos
        have hstep1 : compIterPM a b (d_last + 1) (tFun j) =
            2 ^ lFun j * c'.x (nextIdx c'.hk r_end) := by
          rw [compIterPM_succ, h_end_eq]
          exact syrOddCycleAny_compStepPM ha ha_odd hb c' r_end
        have h_eq : endPos j - startPos j + 1 + lFun j = (d_last + 1) + lFun j := rfl
        have h_sub : compIterPM a b (endPos j - startPos j + 1 + lFun j) (tFun j) =
            compIterPM a b (lFun j) (compIterPM a b (d_last + 1) (tFun j)) := by
          rw [h_eq, compIterPM_add]
        rw [h_sub, hstep1, compIterPM_pow2_mul_drop b (lFun j) _ (lFun j) (le_refl _),
          Nat.sub_self, pow_zero, one_mul]
        have hnxt_eq : nextIdx c'.hk r_end =
            ⟨startPos (nextIdx hm1 j), hstart_lt_k (nextIdx hm1 j)⟩ := by
          ext
          dsimp [r_end, nextIdx, startPos]
          by_cases hj_last : j.1 + 1 < m
          · have hj1_mod : (j.1 + 1) % m = j.1 + 1 := Nat.mod_eq_of_lt hj_last
            have hj1_ne0 : (j.1 + 1) % m ≠ 0 := by rw [hj1_mod]; omega
            split_ifs with h0
            · exact absurd h0 hj1_ne0
            · have hj_lt_next : j < ⟨j.1 + 1, hj_last⟩ := Nat.lt_succ_self j.1
              have hend_lt' : endPos j + 1 < k :=
                lt_of_le_of_lt (hendPos_mono hj_lt_next) (hendPos_lt _)
              rw [Nat.mod_eq_of_lt hend_lt',
                show (⟨(j.1 + 1) % m - 1, by omega⟩ : Fin m) = j by ext; simp [hj1_mod]]
          · have hj_eq_m : j.1 + 1 = m := by have := j.2; omega
            have hj1_mod : (j.1 + 1) % m = 0 := by rw [hj_eq_m, Nat.mod_self]
            split_ifs
            have hj_eq_fin : j = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            have hj_end : endPos j = k - 1 := by rw [hj_eq_fin, hendPos_last]
            rw [hj_end]
            have hk_pos' : k - 1 + 1 = k := by have := c.hk; omega
            rw [hk_pos', Nat.mod_self]
        rw [hnxt_eq] }
  have hK_prefix : ∀ (n : ℕ) (hn1 : 1 ≤ n) (hnm : n ≤ m),
      ∑ r ∈ Finset.range n, (if h : r < m then kFun ⟨r, h⟩ else 0) = endPos ⟨n - 1, by omega⟩ + 1 := by
    intro n hn1 hnm
    induction n with
    | zero => omega
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hn_lt : n < m := hnm
      simp only [hn_lt, ↓reduceDIte]
      by_cases hn0 : n = 0
      · subst hn0
        simp only [Finset.range_zero, Finset.sum_empty, zero_add, kFun]
        have hs0 : startPos ⟨0, hm1⟩ = 0 := by simp [startPos]
        rw [hs0]
        change endPos ⟨0, hm1⟩ - 0 + 1 = endPos ⟨0, hm1⟩ + 1
        omega
      · have ih' := ih (by omega) (by omega)
        rw [ih']
        have hsn : startPos ⟨n, hn_lt⟩ = endPos ⟨n - 1, by omega⟩ + 1 := by
          dsimp [startPos]
          split_ifs
          rfl
        have hle := hstart_le_end ⟨n, hn_lt⟩
        dsimp [kFun]
        omega
  have hC_K : C.K = k := by
    unfold AxbMCycle.K
    change ∑ j : Fin m, kFun j = k
    have hsum_eq : ∑ j : Fin m, kFun j =
        ∑ r ∈ Finset.range m, (if h : r < m then kFun ⟨r, h⟩ else 0) := by
      rw [← Fin.sum_univ_eq_sum_range (fun r => if h : r < m then kFun ⟨r, h⟩ else 0) m]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [j.2]
    rw [hsum_eq, hK_prefix m hm1 (le_refl m), hendPos_last]
    have := c.hk; omega
  have hC_L : C.L = ∑ r : Fin k, (c'.v r - 1) := by
    unfold AxbMCycle.L
    change ∑ j : Fin m, (c'.v ⟨endPos j, hendPos_lt j⟩ - 1) = ∑ r : Fin k, (c'.v r - 1)
    let f : Fin m → Fin k := fun j => ⟨endPos j, hendPos_lt j⟩
    have hf_inj : Function.Injective f := by
      intro i j hij
      have hval := congrArg Fin.val hij
      dsimp [f] at hval
      by_contra hne_ij
      rcases lt_or_gt_of_ne hne_ij with hlt | hlt
      · exact absurd hval (Nat.ne_of_lt (hendPos_mono hlt))
      · exact absurd hval.symm (Nat.ne_of_lt (hendPos_mono hlt))
    have hsum_img : ∑ j : Fin m, (c'.v (f j) - 1) =
        ∑ r ∈ Finset.image f Finset.univ, (c'.v r - 1) := by
      rw [Finset.sum_image (fun i _ j _ hij => hf_inj hij)]
    rw [hsum_img]
    refine Finset.sum_subset (Finset.subset_univ _) fun r _ hnot => ?_
    by_contra hne0
    have hge2 : 2 ≤ c'.v r := by omega
    have hr_mem : r.1 ∈ ends := by
      rw [List.mem_filter]
      refine ⟨List.mem_range.mpr r.2, ?_⟩
      dsimp [isEnd]
      simp only [r.2, ↓reduceDIte, decide_eq_true_eq]
      exact hge2
    obtain ⟨j, hj⟩ := hmem_endPos r.1 hr_mem
    exact hnot (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, Fin.ext hj⟩)
  have hC_S : C.S = ∑ i : Fin k, c.v i := by
    unfold AxbMCycle.S
    rw [hC_K, hC_L]
    have h_add : ∑ r : Fin k, (1 + (c'.v r - 1)) = (∑ _ : Fin k, 1) + ∑ r : Fin k, (c'.v r - 1) :=
      Finset.sum_add_distrib
    have hk_sum : ∑ _ : Fin k, 1 = k := by simp
    have hsum_c' : k + ∑ r : Fin k, (c'.v r - 1) = ∑ r : Fin k, c'.v r := by
      calc k + ∑ r : Fin k, (c'.v r - 1)
          = (∑ _ : Fin k, 1) + ∑ r : Fin k, (c'.v r - 1) := by rw [hk_sum]
        _ = ∑ r : Fin k, (1 + (c'.v r - 1)) := h_add.symm
        _ = ∑ r : Fin k, c'.v r := Finset.sum_congr rfl fun r _ => by have := c'.hv_pos r; omega
    rw [hsum_c']
    exact (shiftIdx_bijective c.hk i₀).sum_comp c.v
  have hC_prim : C.IsPrimitive := by
    intro i j hij
    dsimp [C, tFun] at hij
    have hfin := c'.hx_inj hij
    have hval := congrArg Fin.val hfin
    by_contra hne_ij
    rcases lt_or_gt_of_ne hne_ij with hlt | hlt
    · exact absurd hval (Nat.ne_of_lt (hstart_mono hlt))
    · exact absurd hval.symm (Nat.ne_of_lt (hstart_mono hlt))
  have hC_min : ∀ t : ℕ, 0 < t → t < C.S →
      compIterPM a b t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩ := by
    let g : ℕ → ℕ := fun t => compIterPM a b t (C.t ⟨0, C.hm⟩)
    let bPref : ℕ → ℕ := fun n =>
      ∑ j ∈ Finset.range n, (C.k ⟨j % m, Nat.mod_lt _ C.hm⟩ + C.l ⟨j % m, Nat.mod_lt _ C.hm⟩)
    have hbPref_g : ∀ n : ℕ, g (bPref n) = C.t ⟨n % m, Nat.mod_lt _ C.hm⟩ := by
      intro n
      induction n with
      | zero => simp [bPref, g, compIterPM_zero]
      | succ n ih =>
        have hsum : bPref (n + 1) =
            bPref n + (C.k ⟨n % m, Nat.mod_lt _ C.hm⟩ + C.l ⟨n % m, Nat.mod_lt _ C.hm⟩) :=
          Finset.sum_range_succ _ n
        rw [hsum]
        dsimp [g] at ih ⊢
        rw [compIterPM_add, ih, C.hclose]
        have hnext : nextIdx C.hm ⟨n % m, Nat.mod_lt _ C.hm⟩ =
            ⟨(n + 1) % m, Nat.mod_lt _ C.hm⟩ := by
          ext; exact Nat.mod_add_mod n m 1
        rw [hnext]
    have hbPref_m : bPref m = C.S := by
      dsimp [bPref]
      rw [C.S_eq_sum, ← Fin.sum_univ_eq_sum_range (fun j =>
        C.k ⟨j % m, Nat.mod_lt _ C.hm⟩ + C.l ⟨j % m, Nat.mod_lt _ C.hm⟩) m]
      refine Finset.sum_congr rfl fun j _ => ?_
      have heq : (⟨j.1 % m, Nat.mod_lt _ C.hm⟩ : Fin m) = j := Fin.ext (Nat.mod_eq_of_lt j.2)
      rw [heq]
    have hex_block : ∀ n ≤ m, ∀ T < bPref n,
        ∃ (j : Fin m) (d : ℕ), d < C.k j + C.l j ∧ T = bPref j.1 + d ∧
          g T = compIterPM a b d (C.t j) := by
      intro n
      induction n with
      | zero => intro _ T hT; simp [bPref] at hT
      | succ n ih =>
        intro hn T hT
        by_cases hlt : T < bPref n
        · exact ih (by omega) T hlt
        · have hsum : bPref (n + 1) = bPref n + (C.k ⟨n, hn⟩ + C.l ⟨n, hn⟩) := by
            have hmod : (⟨n % m, Nat.mod_lt _ C.hm⟩ : Fin m) = ⟨n, hn⟩ :=
              Fin.ext (Nat.mod_eq_of_lt hn)
            simpa [bPref, hmod] using Finset.sum_range_succ (fun r =>
              C.k ⟨r % m, Nat.mod_lt _ C.hm⟩ + C.l ⟨r % m, Nat.mod_lt _ C.hm⟩) n
          rw [hsum] at hT
          let j : Fin m := ⟨n, hn⟩
          let d : ℕ := T - bPref n
          have hd_lt : d < C.k j + C.l j := by dsimp [j, d]; omega
          have hT_eq : T = bPref j.1 + d := by dsimp [j, d]; omega
          have hgT : g T = compIterPM a b d (C.t j) := by
            dsimp [g]
            rw [hT_eq, compIterPM_add]
            have hg0 := hbPref_g j.1
            dsimp [g] at hg0
            have hmod : (⟨j.1 % m, Nat.mod_lt _ C.hm⟩ : Fin m) = j :=
              Fin.ext (Nat.mod_eq_of_lt j.2)
            rw [hmod] at hg0
            rw [hg0]
          exact ⟨j, d, hd_lt, hT_eq, hgT⟩
    intro t ht0 htS hcontr
    rw [← hbPref_m] at htS
    obtain ⟨j, d, hd_lt, ht_eq, hg_eq⟩ := hex_block m (le_refl m) t htS
    change g t = C.t ⟨0, C.hm⟩ at hcontr
    rw [hg_eq] at hcontr
    by_cases hdk : d < C.k j
    · have hwalk := hblock_walk j d (by dsimp [C, kFun] at hdk; omega)
      change compIterPM a b d (tFun j) = c'.x ⟨startPos j + d, _⟩ at hwalk
      change compIterPM a b d (tFun j) = tFun ⟨0, C.hm⟩ at hcontr
      rw [hwalk] at hcontr
      dsimp [tFun] at hcontr
      have hfin := c'.hx_inj hcontr
      have hs0 : startPos ⟨0, hm1⟩ = 0 := by simp [startPos]
      have hval : startPos j + d = 0 := by
        have := congrArg Fin.val hfin
        simpa [hs0] using this
      have hj0 : j.1 = 0 := by
        by_contra hne0
        have hlt0 : (⟨0, hm1⟩ : Fin m) < j := by change 0 < j.1; omega
        have := hstart_mono hlt0
        omega
      have hd0 : d = 0 := by omega
      rw [hj0, hd0] at ht_eq
      simp [bPref] at ht_eq
      omega
    · have hev : compIterPM a b d (C.t j) % 2 = 0 := C.heven j d (by omega) hd_lt
      rw [hcontr] at hev
      have hodd0 := C.ht_odd ⟨0, C.hm⟩
      omega
  refine ⟨m, C, hm1, hm_le_k, hC_K, hC_S, hC_prim, hC_min, i₀, ?_⟩
  change tFun ⟨0, hm1⟩ = c.x i₀
  have hs0 : startPos ⟨0, hm1⟩ = 0 := by simp [startPos]
  dsimp [tFun, c', x']
  rw [hs0, shiftIdx_zero]

/-- **Bidirectional Pure-`ℕ` Cycle Equivalence (`¬(a = 3 ∧ b = -1 ∧ k = 1)`)**:
For every odd modulus `a ≥ 3`, `b ∈ {±1}`, and odd-step length `k ≥ 1` except `(3, -1, 1)`,
primitive `SyrOddCycleAny a b k` cycles exist IF AND ONLY IF minimal-period `AxbMCycle a b m`
cycles with `C.K = k` exist! -/
theorem syrOddCycleAny_iff_exists_minPeriod_axbMCycle {a k : ℕ} {b : ℤ}
    (ha : 3 ≤ a) (ha_odd : a % 2 = 1) (hb : b = 1 ∨ b = -1)
    (hne : ¬ (a = 3 ∧ b = -1 ∧ k = 1)) :
    Nonempty (SyrOddCycleAny a b k) ↔
      ∃ m : ℕ, ∃ C : AxbMCycle a b m, C.K = k ∧
        (∀ t : ℕ, 0 < t → t < C.S → compIterPM a b t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) := by
  constructor
  · rintro ⟨c⟩
    obtain ⟨m, C, _, _, hK, _, _, hmin, _⟩ := syrOddCycleAny_to_axbMCycle ha ha_odd hb hne c
    exact ⟨m, C, hK, hmin⟩
  · rintro ⟨m, C, rfl, hmin⟩
    obtain ⟨c, _⟩ := axbMCycle_to_syrOddCycleAny_of_minPeriod ha ha_odd hb C hmin
    exact ⟨c⟩

end UnboundedAndDirectTenKEngine
/-!
## §1. Complete Unbounded `C.K = 9..12` Elementary Closures (`[EI2]..[EN4]`, ZERO PNT)
-/

section UnboundedK9To12Closures

/-! ### §1a. `C.K = 9` on `[103..251]` (`150` Signs) & Closed `[5..251]` (`248` Signs, `[EI2]`) -/

/-- Exact `k = 1` fixed-point `{1}` census across `103 ≤ a ≤ 251`: ONLY `127x + 1` and `129x - 1`. -/
theorem unbounded_k1_103_to_251_exact :
    ∀ a : ℕ, 103 ≤ a → a ≤ 251 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ c : SyrOddCycleAny a b 1,
        c.x ⟨0, c.hk⟩ = 1 ∧ ((a = 127 ∧ b = 1) ∨ (a = 129 ∧ b = -1)) := by
  intro a ha103 ha251 _ b hb c
  obtain ⟨hx1, heq⟩ := syrOddCycleAny_k1_min_one (by omega) hb c
  refine ⟨hx1, ?_⟩
  let v := c.v ⟨0, c.hk⟩
  change (a : ℤ) + b = ((2 ^ v : ℕ) : ℤ) at heq
  have hv_lt : v ≤ 7 := by
    by_contra hgt
    have hv8 : 8 ≤ v := by omega
    have hpow : (256 : ℕ) ≤ 2 ^ v := by
      have h8 : (2 : ℕ) ^ 8 = 256 := by decide
      rw [← h8]; exact Nat.pow_le_pow_right (by decide) hv8
    have hpowZ : (256 : ℤ) ≤ ((2 ^ v : ℕ) : ℤ) := by exact_mod_cast hpow
    omega
  rcases hb with rfl | rfl <;> (interval_cases v <;> norm_num at heq <;> omega)

/-- Exact `k = 1` fixed-point `{1}` census across `5 ≤ a ≤ 251`. -/
theorem unbounded_k1_5_to_251_exact :
    ∀ a : ℕ, 5 ≤ a → a ≤ 251 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ c : SyrOddCycleAny a b 1,
        c.x ⟨0, c.hk⟩ = 1 ∧
        ((a = 5 ∧ b = -1) ∨ (a = 7 ∧ b = 1) ∨ (a = 9 ∧ b = -1) ∨
         (a = 15 ∧ b = 1) ∨ (a = 17 ∧ b = -1) ∨ (a = 31 ∧ b = 1) ∨
         (a = 33 ∧ b = -1) ∨ (a = 63 ∧ b = 1) ∨ (a = 65 ∧ b = -1) ∨
         (a = 127 ∧ b = 1) ∨ (a = 129 ∧ b = -1)) := by
  intro a ha5 ha251 _ b hb c
  obtain ⟨hx1, heq⟩ := syrOddCycleAny_k1_min_one (by omega) hb c
  refine ⟨hx1, ?_⟩
  let v := c.v ⟨0, c.hk⟩
  change (a : ℤ) + b = ((2 ^ v : ℕ) : ℤ) at heq
  have hv_lt : v ≤ 7 := by
    by_contra hgt
    have hv8 : 8 ≤ v := by omega
    have hpow : (256 : ℕ) ≤ 2 ^ v := by
      have h8 : (2 : ℕ) ^ 8 = 256 := by decide
      rw [← h8]; exact Nat.pow_le_pow_right (by decide) hv8
    have hpowZ : (256 : ℤ) ≤ ((2 ^ v : ℕ) : ℤ) := by exact_mod_cast hpow
    omega
  rcases hb with rfl | rfl <;> (interval_cases v <;> norm_num at heq <;> omega)

def checkK3_103_251 (j : ℕ) : Bool :=
  let a := 2 * j + 103
  if a ≤ 251 then checkFixedKSign a true 3 2 [] && checkFixedKSign a false 3 2 [] else true

private lemma k3_103_251_ok : allTree checkK3_103_251 7 0 = true := by decide

theorem unbounded_k3_103_to_251_empty :
    ∀ a : ℕ, 103 ≤ a → a ≤ 251 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 3 → False := by
  have hpow : (251 : ℕ) ^ 3 < (2 ^ 256) ^ 2 := by
    calc (251 : ℕ) ^ 3 < (2 ^ 8) ^ 3 := Nat.pow_lt_pow_left (by decide) (by decide)
      _ = 2 ^ 24 := by rw [← pow_mul]
      _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by decide)
      _ ≤ (2 ^ 256) ^ 2 := Nat.le_self_pow (by decide) _
  apply empty_fixedK_of_range 103 251 3 2 (by decide) hpow (by decide) (by decide)
  intro a ha103 ha251 ha_odd
  let j := (a - 103) / 2
  have hj_lt : j < 2 ^ 7 := by omega
  have ha_eq : 2 * j + 103 = a := by omega
  have hpj := allTree_sound checkK3_103_251 7 0 k3_103_251_ok j hj_lt
  rw [Nat.zero_add] at hpj; dsimp [checkK3_103_251] at hpj; rw [ha_eq] at hpj
  simpa [ha251] using hpj

def allowedK3_5_251 (a : ℕ) (isPlus : Bool) : List ℕ :=
  if a == 5 && isPlus then [13, 17] else []

def checkK3_5_251 (j : ℕ) : Bool :=
  let a := 2 * j + 5
  if a ≤ 251 then
    checkFixedKSign a true 3 4 (allowedK3_5_251 a true) &&
    checkFixedKSign a false 3 4 (allowedK3_5_251 a false)
  else true

private lemma k3_5_251_ok : allTree checkK3_5_251 7 0 = true := by decide

/-- Exact `k = 3` census across `5 ≤ a ≤ 251`: ONLY `5x + 1: {13, 33, 83}, {17, 43, 27}`! -/
theorem unbounded_k3_5_to_251_complete :
    ∀ a : ℕ, 5 ≤ a → a ≤ 251 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ c : SyrOddCycleAny a b 3,
        a = 5 ∧ b = 1 ∧
        ((∃ i₀, c.x i₀ = 13 ∧ c.x (nextIdx c.hk i₀) = 33 ∧
            c.x (nextIdx c.hk (nextIdx c.hk i₀)) = 83) ∨
         (∃ i₀, c.x i₀ = 17 ∧ c.x (nextIdx c.hk i₀) = 43 ∧
            c.x (nextIdx c.hk (nextIdx c.hk i₀)) = 27)) := by
  have h5a : (∀ r : ℕ, 1 ≤ r → r < 3 → (syrStepFast 5 true)^[r] 13 ≠ 13) ∧
      (syrStepFast 5 true)^[3] 13 = 13 := by
    refine ⟨?_, by decide⟩; intro r hr1 hr2; interval_cases r <;> decide
  have h5b : (∀ r : ℕ, 1 ≤ r → r < 3 → (syrStepFast 5 true)^[r] 17 ≠ 17) ∧
      (syrStepFast 5 true)^[3] 17 = 17 := by
    refine ⟨?_, by decide⟩; intro r hr1 hr2; interval_cases r <;> decide
  have hd : decide ((-1 : ℤ) = 1) = false := by decide
  intro a ha5 ha251 _ b hb c
  have hpa : a ^ 3 < (2 ^ 256) ^ 2 := by
    have h251 : (251 : ℕ) ^ 3 < (2 ^ 256) ^ 2 := by
      calc (251 : ℕ) ^ 3 < (2 ^ 8) ^ 3 := Nat.pow_lt_pow_left (by decide) (by decide)
        _ = 2 ^ 24 := by rw [← pow_mul]
        _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by decide)
        _ ≤ (2 ^ 256) ^ 2 := Nat.le_self_pow (by decide) _
    exact lt_of_le_of_lt (Nat.pow_le_pow_left ha251 3) h251
  let j := (a - 5) / 2
  have hj_lt : j < 2 ^ 7 := by omega
  have ha_eq : 2 * j + 5 = a := by omega
  have hpj := allTree_sound checkK3_5_251 7 0 k3_5_251_ok j hj_lt
  rw [Nat.zero_add] at hpj; dsimp [checkK3_5_251] at hpj; rw [ha_eq] at hpj
  simp only [ha251, ↓reduceIte, Bool.and_eq_true] at hpj
  have hchk : checkFixedKSign a (decide (b = 1)) 3 4 (allowedK3_5_251 a (decide (b = 1))) = true := by
    rcases hb with rfl | rfl
    · simpa using hpj.1
    · simpa [hd] using hpj.2
  obtain ⟨i₀, _, hmem⟩ := checkFixedKSign_sound (by omega) hb (by decide) (by decide) hpa hchk c
  by_cases h5 : a = 5 ∧ b = 1
  · rcases h5 with ⟨rfl, rfl⟩
    have hal : allowedK3_5_251 5 (decide ((1 : ℤ) = 1)) = [13, 17] := by decide
    rw [hal] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    refine ⟨rfl, rfl, ?_⟩
    have hn1 : nextIdx c.hk i₀ = shiftIdx c.hk i₀ 1 := by ext; dsimp [nextIdx, shiftIdx]
    have hn2 : nextIdx c.hk (nextIdx c.hk i₀) = shiftIdx c.hk i₀ 2 := by
      ext; dsimp [nextIdx, shiftIdx]; simp [Nat.add_assoc]
    rcases hmem with hx13 | hx17
    · left
      have horb := syrOddCycleAny_orbit_list (by decide) (Or.inl rfl) 13 (by decide) h5a.1 h5a.2 c hx13
      have h1 : (syrStepFast 5 true)^[1] 13 = 33 := by decide
      have h2 : (syrStepFast 5 true)^[2] 13 = 83 := by decide
      refine ⟨i₀, hx13, ?_, ?_⟩
      · rw [hn1, horb ⟨1, by decide⟩]; exact h1
      · rw [hn2, horb ⟨2, by decide⟩]; exact h2
    · right
      have horb := syrOddCycleAny_orbit_list (by decide) (Or.inl rfl) 17 (by decide) h5b.1 h5b.2 c hx17
      have h1 : (syrStepFast 5 true)^[1] 17 = 43 := by decide
      have h2 : (syrStepFast 5 true)^[2] 17 = 27 := by decide
      refine ⟨i₀, hx17, ?_, ?_⟩
      · rw [hn1, horb ⟨1, by decide⟩]; exact h1
      · rw [hn2, horb ⟨2, by decide⟩]; exact h2
  · have hal : allowedK3_5_251 a (decide (b = 1)) = [] := by
      dsimp [allowedK3_5_251]
      have hf : (a == 5 && decide (b = 1)) = false := by
        rcases hb with rfl | rfl
        · simp only [decide_true, Bool.and_true, beq_eq_false_iff_ne]
          intro h; exact h5 ⟨h, rfl⟩
        · simp
      rw [hf]; rfl
    rw [hal] at hmem; simp at hmem

def checkK9_5_251 (j : ℕ) : Bool :=
  let a := 2 * j + 5
  if a ≤ 251 then checkFixedKSign a true 9 5 [] && checkFixedKSign a false 9 5 [] else true

private lemma k9_5_251_c0_ok : allTree checkK9_5_251 6 0 = true := by decide
private lemma k9_5_251_c1_ok : allTree checkK9_5_251 6 64 = true := by decide

/-- **Pillar 1a (`Unbounded C.K = 9 Across [5..251]`, `248` Sign-Cases, ZERO PNT, `[EI2]`)**:
ZERO primitive `9`-odd-step cycles (`SyrOddCycleAny a b 9 → False`) across ALL `124` odd moduli
`5 ≤ a ≤ 251` (`[5..101]` + `[103..251]`, `max B_min = 42` at `237x + 1`)! -/
theorem unbounded_nine_odd_step_5_to_251_complete :
    ∀ a : ℕ, 5 ≤ a → a ≤ 251 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 9 → False := by
  have hpow : (251 : ℕ) ^ 9 < (2 ^ 256) ^ 2 := by
    calc (251 : ℕ) ^ 9 < (2 ^ 8) ^ 9 := Nat.pow_lt_pow_left (by decide) (by decide)
      _ = 2 ^ 72 := by rw [← pow_mul]
      _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by decide)
      _ ≤ (2 ^ 256) ^ 2 := Nat.le_self_pow (by decide) _
  apply empty_fixedK_of_range 5 251 9 5 (by decide) hpow (by decide) (by decide)
  intro a ha5 ha251 ha_odd
  let j := (a - 5) / 2
  have ha_eq : 2 * j + 5 = a := by omega
  have hpj : checkK9_5_251 j = true := by
    by_cases hlt : j < 64
    · simpa using allTree_sound checkK9_5_251 6 0 k9_5_251_c0_ok j hlt
    · have := allTree_sound checkK9_5_251 6 64 k9_5_251_c1_ok (j - 64) (by omega)
      rwa [show 64 + (j - 64) = j by omega] at this
  dsimp [checkK9_5_251] at hpj; rw [ha_eq] at hpj; simpa [ha251] using hpj

theorem unbounded_nine_odd_step_103_to_251_complete :
    ∀ a : ℕ, 103 ≤ a → a ≤ 251 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 9 → False :=
  fun a ha => unbounded_nine_odd_step_5_to_251_complete a (by omega)

/-- Complete `AxbMCycle a b m` (`C.K = 9`) characterization on `[103..251]` (`ONLY {1}` at `127+, 129-`)
and closed `[5..251]` (`{1}` or `5+:{13,33,83},{17,43,27}`)! -/
theorem unbounded_nine_odd_step_axbMCycle_103_to_251 :
    (∀ a, 103 ≤ a → a ≤ 251 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 9 →
      (∀ t, 0 < t → t < C.S → compIterPM a b t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) →
      False) ∧
    (∀ a, 103 ≤ a → a ≤ 251 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 9 →
      C.t ⟨0, C.hm⟩ = 1 ∧ ((a = 127 ∧ b = 1) ∨ (a = 129 ∧ b = -1))) := by
  refine ⟨?_, ?_⟩
  · intro a ha103 ha251 ha_odd b hb m C hK hmin
    obtain ⟨c, _⟩ := axbMCycle_to_syrOddCycleAny_of_minPeriod (by omega) ha_odd hb C hmin
    rw [hK] at c
    exact unbounded_nine_odd_step_103_to_251_complete a ha103 ha251 ha_odd b hb c
  · intro a ha103 ha251 ha_odd b hb m C hK
    obtain ⟨K_min, Q, hK1, _, hK_eq, hdvd, _, c, hc0⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by omega) ha_odd hb C
    rw [hK] at hK_eq hdvd
    have hK_le9 : K_min ≤ 9 := Nat.le_of_dvd (by decide) hdvd
    have hK_cases : K_min = 1 ∨ K_min = 3 ∨ K_min = 9 := by
      interval_cases K_min <;> (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | omega)
    rcases hK_cases with rfl | rfl | rfl
    · obtain ⟨hx1, hab⟩ := unbounded_k1_103_to_251_exact a ha103 ha251 ha_odd b hb c
      exact ⟨by rw [← hc0, hx1], hab⟩
    · exact False.elim (unbounded_k3_103_to_251_empty a ha103 ha251 ha_odd b hb c)
    · exact False.elim (unbounded_nine_odd_step_103_to_251_complete a ha103 ha251 ha_odd b hb c)

theorem unbounded_nine_odd_step_axbMCycle_5_to_251 :
    (∀ a, 5 ≤ a → a ≤ 251 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 9 →
      (∀ t, 0 < t → t < C.S → compIterPM a b t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) →
      False) ∧
    (∀ a, 5 ≤ a → a ≤ 251 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 9 →
      C.t ⟨0, C.hm⟩ = 1 ∨
      (a = 5 ∧ b = 1 ∧ C.t ⟨0, C.hm⟩ ∈ [13, 33, 83, 17, 43, 27])) := by
  refine ⟨?_, ?_⟩
  · intro a ha5 ha251 ha_odd b hb m C hK hmin
    obtain ⟨c, _⟩ := axbMCycle_to_syrOddCycleAny_of_minPeriod (by omega) ha_odd hb C hmin
    rw [hK] at c
    exact unbounded_nine_odd_step_5_to_251_complete a ha5 ha251 ha_odd b hb c
  · intro a ha5 ha251 ha_odd b hb m C hK
    obtain ⟨K_min, Q, hK1, _, hK_eq, hdvd, _, c, hc0⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by omega) ha_odd hb C
    rw [hK] at hK_eq hdvd
    have hK_le9 : K_min ≤ 9 := Nat.le_of_dvd (by decide) hdvd
    have hK_cases : K_min = 1 ∨ K_min = 3 ∨ K_min = 9 := by
      interval_cases K_min <;> (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | omega)
    rcases hK_cases with rfl | rfl | rfl
    · left; rw [← hc0]; exact (syrOddCycleAny_k1_min_one (by omega) hb c).1
    · right
      rcases unbounded_k3_5_to_251_complete a ha5 ha251 ha_odd b hb c with
        ⟨rfl, rfl, ⟨i₀, h13, h33, h83⟩ | ⟨i₀, h17, h43, h27⟩⟩
      · refine ⟨rfl, rfl, ?_⟩; rw [← hc0]
        rcases k3_triple_eq c.hk i₀ h13 h33 h83 with h | h | h <;> rw [h] <;> decide
      · refine ⟨rfl, rfl, ?_⟩; rw [← hc0]
        rcases k3_triple_eq c.hk i₀ h17 h43 h27 with h | h | h <;> rw [h] <;> decide
    · exact False.elim (unbounded_nine_odd_step_5_to_251_complete a ha5 ha251 ha_odd b hb c)

/-! ### §1b. `C.K = 10` on `[5..501]` (`249` Moduli = `498` Signs, `[EI2]..[EL2]`) -/

/-- Exact `k = 1` fixed-point `{1}` census across `5 ≤ a ≤ 501` (`13` `2^v ∓ 1` pairs). -/
theorem unbounded_k1_5_to_501_exact :
    ∀ a : ℕ, 5 ≤ a → a ≤ 501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ c : SyrOddCycleAny a b 1,
        c.x ⟨0, c.hk⟩ = 1 ∧
        ((a = 5 ∧ b = -1) ∨ (a = 7 ∧ b = 1) ∨ (a = 9 ∧ b = -1) ∨
         (a = 15 ∧ b = 1) ∨ (a = 17 ∧ b = -1) ∨ (a = 31 ∧ b = 1) ∨
         (a = 33 ∧ b = -1) ∨ (a = 63 ∧ b = 1) ∨ (a = 65 ∧ b = -1) ∨
         (a = 127 ∧ b = 1) ∨ (a = 129 ∧ b = -1) ∨ (a = 255 ∧ b = 1) ∨
         (a = 257 ∧ b = -1)) := by
  intro a ha5 ha501 _ b hb c
  obtain ⟨hx1, heq⟩ := syrOddCycleAny_k1_min_one (by omega) hb c
  refine ⟨hx1, ?_⟩
  let v := c.v ⟨0, c.hk⟩
  change (a : ℤ) + b = ((2 ^ v : ℕ) : ℤ) at heq
  have hv_lt : v ≤ 8 := by
    by_contra hgt
    have hv9 : 9 ≤ v := by omega
    have hpow : (512 : ℕ) ≤ 2 ^ v := by
      have h9 : (2 : ℕ) ^ 9 = 512 := by decide
      rw [← h9]; exact Nat.pow_le_pow_right (by decide) hv9
    have hpowZ : (512 : ℤ) ≤ ((2 ^ v : ℕ) : ℤ) := by exact_mod_cast hpow
    omega
  rcases hb with rfl | rfl <;> (interval_cases v <;> norm_num at heq <;> omega)

def allowedK2_5_501 (a : ℕ) (isPlus : Bool) : List ℕ :=
  if a == 5 && isPlus then [1]
  else if a == 181 && isPlus then [27, 35]
  else []

def checkK2_5_501 (j : ℕ) : Bool :=
  let a := 2 * j + 5
  if a ≤ 501 then
    checkFixedKSign a true 2 5 (allowedK2_5_501 a true) &&
    checkFixedKSign a false 2 5 (allowedK2_5_501 a false)
  else true

private lemma k2_5_501_c0_ok : allTree checkK2_5_501 6 0 = true := by decide
private lemma k2_5_501_c1_ok : allTree checkK2_5_501 6 64 = true := by decide
private lemma k2_5_501_c2_ok : allTree checkK2_5_501 6 128 = true := by decide
private lemma k2_5_501_c3_ok : allTree checkK2_5_501 6 192 = true := by decide

/-- Exact `k = 2` classification across ALL `5 ≤ a ≤ 501` (`498` signs):
ONLY `5x + 1: {1, 3}` and `181x + 1: {27, 611}, {35, 99}`! -/
theorem unbounded_k2_5_to_501_complete :
    ∀ a : ℕ, 5 ≤ a → a ≤ 501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ c : SyrOddCycleAny a b 2,
        (a = 5 ∧ b = 1 ∧ ∃ i₀, c.x i₀ = 1 ∧ c.x (nextIdx c.hk i₀) = 3) ∨
        (a = 181 ∧ b = 1 ∧
          ((∃ i₀, c.x i₀ = 27 ∧ c.x (nextIdx c.hk i₀) = 611) ∨
           (∃ i₀, c.x i₀ = 35 ∧ c.x (nextIdx c.hk i₀) = 99))) := by
  have h5a : syrStepFast 5 true 1 = 3 ∧ (syrStepFast 5 true)^[2] 1 = 1 := by decide
  have h181a : syrStepFast 181 true 27 = 611 ∧ (syrStepFast 181 true)^[2] 27 = 27 := by decide
  have h181b : syrStepFast 181 true 35 = 99 ∧ (syrStepFast 181 true)^[2] 35 = 35 := by decide
  have hd : decide ((-1 : ℤ) = 1) = false := by decide
  intro a ha5 ha501 _ b hb c
  have hpa : a ^ 2 < (2 ^ 256) ^ 2 := by
    have h501 : (501 : ℕ) ^ 2 < (2 ^ 256) ^ 2 := by
      calc (501 : ℕ) ^ 2 < (2 ^ 9) ^ 2 := Nat.pow_lt_pow_left (by decide) (by decide)
        _ = 2 ^ 18 := by rw [← pow_mul]
        _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by decide)
        _ ≤ (2 ^ 256) ^ 2 := Nat.le_self_pow (by decide) _
    exact lt_of_le_of_lt (Nat.pow_le_pow_left ha501 2) h501
  let j := (a - 5) / 2
  have ha_eq : 2 * j + 5 = a := by omega
  have hpj : checkK2_5_501 j = true := by
    have hsp : j < 64 ∨ (64 ≤ j ∧ j < 128) ∨ (128 ≤ j ∧ j < 192) ∨ (192 ≤ j ∧ j < 256) := by omega
    rcases hsp with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simpa using allTree_sound checkK2_5_501 6 0 k2_5_501_c0_ok j h
    · have := allTree_sound checkK2_5_501 6 64 k2_5_501_c1_ok (j - 64) (by omega)
      rwa [show 64 + (j - 64) = j by omega] at this
    · have := allTree_sound checkK2_5_501 6 128 k2_5_501_c2_ok (j - 128) (by omega)
      rwa [show 128 + (j - 128) = j by omega] at this
    · have := allTree_sound checkK2_5_501 6 192 k2_5_501_c3_ok (j - 192) (by omega)
      rwa [show 192 + (j - 192) = j by omega] at this
  dsimp [checkK2_5_501] at hpj; rw [ha_eq] at hpj
  simp only [ha501, ↓reduceIte, Bool.and_eq_true] at hpj
  have hchk : checkFixedKSign a (decide (b = 1)) 2 5 (allowedK2_5_501 a (decide (b = 1))) = true := by
    rcases hb with rfl | rfl
    · simpa using hpj.1
    · simpa [hd] using hpj.2
  obtain ⟨i₀, _, hmem⟩ := checkFixedKSign_sound (by omega) hb (by decide) (by decide) hpa hchk c
  by_cases h5 : a = 5 ∧ b = 1
  · rcases h5 with ⟨rfl, rfl⟩
    have hal : allowedK2_5_501 5 (decide ((1 : ℤ) = 1)) = [1] := by decide
    rw [hal, List.mem_singleton] at hmem
    exact Or.inl ⟨rfl, rfl, i₀, syrOddCycleAny_k2_orbit (by decide) (Or.inl rfl) h5a.1 (by decide) h5a.2 c hmem⟩
  · by_cases h181 : a = 181 ∧ b = 1
    · rcases h181 with ⟨rfl, rfl⟩
      have hal : allowedK2_5_501 181 (decide ((1 : ℤ) = 1)) = [27, 35] := by decide
      rw [hal] at hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      refine Or.inr ⟨rfl, rfl, ?_⟩
      rcases hmem with hx27 | hx35
      · exact Or.inl ⟨i₀, syrOddCycleAny_k2_orbit (by decide) (Or.inl rfl) h181a.1 (by decide) h181a.2 c hx27⟩
      · exact Or.inr ⟨i₀, syrOddCycleAny_k2_orbit (by decide) (Or.inl rfl) h181b.1 (by decide) h181b.2 c hx35⟩
    · have hal : allowedK2_5_501 a (decide (b = 1)) = [] := by
        dsimp [allowedK2_5_501]
        have hf1 : (a == 5 && decide (b = 1)) = false := by
          rcases hb with rfl | rfl
          · simp only [decide_true, Bool.and_true, beq_eq_false_iff_ne]; intro h; exact h5 ⟨h, rfl⟩
          · simp
        have hf2 : (a == 181 && decide (b = 1)) = false := by
          rcases hb with rfl | rfl
          · simp only [decide_true, Bool.and_true, beq_eq_false_iff_ne]; intro h; exact h181 ⟨h, rfl⟩
          · simp
        rw [hf1, hf2]; rfl
      rw [hal] at hmem; simp at hmem

def checkK5_5_501 (j : ℕ) : Bool :=
  let a := 2 * j + 5
  if a ≤ 501 then checkFixedKSign a true 5 7 [] && checkFixedKSign a false 5 7 [] else true

private lemma k5_5_501_c0_ok : allTree checkK5_5_501 6 0 = true := by decide
private lemma k5_5_501_c1_ok : allTree checkK5_5_501 6 64 = true := by decide
private lemma k5_5_501_c2_ok : allTree checkK5_5_501 6 128 = true := by decide
private lemma k5_5_501_c3_ok : allTree checkK5_5_501 6 192 = true := by decide

/-- Empty `k = 5` census across `5 ≤ a ≤ 501` (`498` sign-cases, `max B_min = 171`). -/
theorem unbounded_k5_5_to_501_empty :
    ∀ a : ℕ, 5 ≤ a → a ≤ 501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 5 → False := by
  have hpow : (501 : ℕ) ^ 5 < (2 ^ 256) ^ 2 := by
    calc (501 : ℕ) ^ 5 < (2 ^ 9) ^ 5 := Nat.pow_lt_pow_left (by decide) (by decide)
      _ = 2 ^ 45 := by rw [← pow_mul]
      _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by decide)
      _ ≤ (2 ^ 256) ^ 2 := Nat.le_self_pow (by decide) _
  apply empty_fixedK_of_range 5 501 5 7 (by decide) hpow (by decide) (by decide)
  intro a ha5 ha501 ha_odd
  let j := (a - 5) / 2
  have ha_eq : 2 * j + 5 = a := by omega
  have hpj : checkK5_5_501 j = true := by
    have hsp : j < 64 ∨ (64 ≤ j ∧ j < 128) ∨ (128 ≤ j ∧ j < 192) ∨ (192 ≤ j ∧ j < 256) := by omega
    rcases hsp with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simpa using allTree_sound checkK5_5_501 6 0 k5_5_501_c0_ok j h
    · have := allTree_sound checkK5_5_501 6 64 k5_5_501_c1_ok (j - 64) (by omega)
      rwa [show 64 + (j - 64) = j by omega] at this
    · have := allTree_sound checkK5_5_501 6 128 k5_5_501_c2_ok (j - 128) (by omega)
      rwa [show 128 + (j - 128) = j by omega] at this
    · have := allTree_sound checkK5_5_501 6 192 k5_5_501_c3_ok (j - 192) (by omega)
      rwa [show 192 + (j - 192) = j by omega] at this
  dsimp [checkK5_5_501] at hpj; rw [ha_eq] at hpj; simpa [ha501] using hpj

def checkK10_5_501 (j : ℕ) : Bool :=
  let a := 2 * j + 5
  if a ≤ 501 then checkFixedKSign a true 10 7 [] && checkFixedKSign a false 10 7 [] else true

private lemma k10_5_501_c0_ok : allTree checkK10_5_501 6 0 = true := by decide
private lemma k10_5_501_c1_ok : allTree checkK10_5_501 6 64 = true := by decide
private lemma k10_5_501_c2_ok : allTree checkK10_5_501 6 128 = true := by decide
private lemma k10_5_501_c3_ok : allTree checkK10_5_501 6 192 = true := by decide

/-- **Pillar 1b (`Unbounded C.K = 10 Across [5..501]`, `498` Sign-Cases, ZERO Baker/PNT, `[EI2]..[EL2]`)**:
Across ALL `249` odd moduli `5 ≤ a ≤ 501` and BOTH signs `b ∈ {±1}` (`498` sign-cases,
`max B_min = 253` at `13x - 1`) over ALL `x₀ ∈ ℕ`, ZERO primitive `10`-odd-step cycles exist! -/
theorem unbounded_ten_odd_step_5_to_501_complete :
    ∀ a : ℕ, 5 ≤ a → a ≤ 501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 10 → False := by
  have hpow : (501 : ℕ) ^ 10 < (2 ^ 256) ^ 2 := by
    calc (501 : ℕ) ^ 10 < (2 ^ 9) ^ 10 := Nat.pow_lt_pow_left (by decide) (by decide)
      _ = 2 ^ 90 := by rw [← pow_mul]
      _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by decide)
      _ ≤ (2 ^ 256) ^ 2 := Nat.le_self_pow (by decide) _
  apply empty_fixedK_of_range 5 501 10 7 (by decide) hpow (by decide) (by decide)
  intro a ha5 ha501 ha_odd
  let j := (a - 5) / 2
  have ha_eq : 2 * j + 5 = a := by omega
  have hpj : checkK10_5_501 j = true := by
    have hsp : j < 64 ∨ (64 ≤ j ∧ j < 128) ∨ (128 ≤ j ∧ j < 192) ∨ (192 ≤ j ∧ j < 256) := by omega
    rcases hsp with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simpa using allTree_sound checkK10_5_501 6 0 k10_5_501_c0_ok j h
    · have := allTree_sound checkK10_5_501 6 64 k10_5_501_c1_ok (j - 64) (by omega)
      rwa [show 64 + (j - 64) = j by omega] at this
    · have := allTree_sound checkK10_5_501 6 128 k10_5_501_c2_ok (j - 128) (by omega)
      rwa [show 128 + (j - 128) = j by omega] at this
    · have := allTree_sound checkK10_5_501 6 192 k10_5_501_c3_ok (j - 192) (by omega)
      rwa [show 192 + (j - 192) = j by omega] at this
  dsimp [checkK10_5_501] at hpj; rw [ha_eq] at hpj; simpa [ha501] using hpj

/-- Complete `AxbMCycle a b m` (`C.K = 10`) characterization across `[5..501]`:
(1) Minimal-period `C.K = 10` `AxbMCycle`s vanish across ALL `498` sign-cases;
(2) ANY `C : AxbMCycle a b m` (`C.K = 10`, `5 ≤ a ≤ 501`) collapses strictly to `{1}`, `5+: {1, 3}`, or `181+: {27, 611}, {35, 99}`;
(3) For `a ≠ 181`, ANY `C : AxbMCycle a b m` (`C.K = 10`) collapses strictly to `{1}` or `5+: {1, 3}`! -/
theorem unbounded_ten_odd_step_axbMCycle_5_to_501 :
    (∀ a, 5 ≤ a → a ≤ 501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 10 →
      (∀ t, 0 < t → t < C.S → compIterPM a b t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) →
      False) ∧
    (∀ a, 5 ≤ a → a ≤ 501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 10 →
      C.t ⟨0, C.hm⟩ = 1 ∨
      (a = 5 ∧ b = 1 ∧ C.t ⟨0, C.hm⟩ = 3) ∨
      (a = 181 ∧ b = 1 ∧ C.t ⟨0, C.hm⟩ ∈ [27, 611, 35, 99])) ∧
    (∀ a, 5 ≤ a → a ≤ 501 → a ≠ 181 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 10 →
      C.t ⟨0, C.hm⟩ = 1 ∨ (a = 5 ∧ b = 1 ∧ C.t ⟨0, C.hm⟩ = 3)) := by
  have hmain : ∀ a, 5 ≤ a → a ≤ 501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 10 →
      C.t ⟨0, C.hm⟩ = 1 ∨
      (a = 5 ∧ b = 1 ∧ C.t ⟨0, C.hm⟩ = 3) ∨
      (a = 181 ∧ b = 1 ∧ C.t ⟨0, C.hm⟩ ∈ [27, 611, 35, 99]) := by
    intro a ha5 ha501 ha_odd b hb m C hK
    obtain ⟨K_min, Q, hK1, _, hK_eq, hdvd, _, c, hc0⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by omega) ha_odd hb C
    rw [hK] at hK_eq hdvd
    have hK_le10 : K_min ≤ 10 := Nat.le_of_dvd (by decide) hdvd
    have hK_cases : K_min = 1 ∨ K_min = 2 ∨ K_min = 5 ∨ K_min = 10 := by
      interval_cases K_min <;> (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
        exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl)) | omega)
    rcases hK_cases with rfl | rfl | rfl | rfl
    · left; rw [← hc0]; exact (syrOddCycleAny_k1_min_one (by omega) hb c).1
    · rcases unbounded_k2_5_to_501_complete a ha5 ha501 ha_odd b hb c with
        ⟨rfl, rfl, i₀, h1, h3⟩ | ⟨rfl, rfl, ⟨i₀, h27, h611⟩ | ⟨i₀, h35, h99⟩⟩
      · rcases k2_pair_eq c.hk i₀ h1 h3 with h | h
        · left; rw [← hc0, h]
        · right; left; exact ⟨rfl, rfl, by rw [← hc0, h]⟩
      · right; right; refine ⟨rfl, rfl, ?_⟩; rw [← hc0]
        rcases k2_pair_eq c.hk i₀ h27 h611 with h | h <;> rw [h] <;> decide
      · right; right; refine ⟨rfl, rfl, ?_⟩; rw [← hc0]
        rcases k2_pair_eq c.hk i₀ h35 h99 with h | h <;> rw [h] <;> decide
    · exact False.elim (unbounded_k5_5_to_501_empty a ha5 ha501 ha_odd b hb c)
    · exact False.elim (unbounded_ten_odd_step_5_to_501_complete a ha5 ha501 ha_odd b hb c)
  refine ⟨?_, hmain, ?_⟩
  · intro a ha5 ha501 ha_odd b hb m C hK hmin
    obtain ⟨c, _⟩ := axbMCycle_to_syrOddCycleAny_of_minPeriod (by omega) ha_odd hb C hmin
    rw [hK] at c
    exact unbounded_ten_odd_step_5_to_501_complete a ha5 ha501 ha_odd b hb c
  · intro a ha5 ha501 hne181 ha_odd b hb m C hK
    rcases hmain a ha5 ha501 ha_odd b hb m C hK with h1 | h5 | ⟨rfl, _⟩
    · exact Or.inl h1
    · exact Or.inr h5
    · exact False.elim (hne181 rfl)

/-! ### §1c. `C.K = 11` on `[5..101]` (`49` Moduli = `98` Signs, `[EL2]+[EM2]`) -/

/-- Exact `k = 1` fixed-point `{1}` census across `5 ≤ a ≤ 101` (`9` `2^v ∓ 1` pairs). -/
theorem unbounded_k1_5_to_101_exact :
    ∀ a : ℕ, 5 ≤ a → a ≤ 101 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ c : SyrOddCycleAny a b 1,
        c.x ⟨0, c.hk⟩ = 1 ∧
        ((a = 5 ∧ b = -1) ∨ (a = 7 ∧ b = 1) ∨ (a = 9 ∧ b = -1) ∨
         (a = 15 ∧ b = 1) ∨ (a = 17 ∧ b = -1) ∨ (a = 31 ∧ b = 1) ∨
         (a = 33 ∧ b = -1) ∨ (a = 63 ∧ b = 1) ∨ (a = 65 ∧ b = -1)) := by
  intro a ha5 ha101 _ b hb c
  obtain ⟨hx1, heq⟩ := syrOddCycleAny_k1_min_one (by omega) hb c
  refine ⟨hx1, ?_⟩
  let v := c.v ⟨0, c.hk⟩
  change (a : ℤ) + b = ((2 ^ v : ℕ) : ℤ) at heq
  have hv_lt : v ≤ 6 := by
    by_contra hgt
    have hv7 : 7 ≤ v := by omega
    have hpow : (128 : ℕ) ≤ 2 ^ v := by
      have h7 : (2 : ℕ) ^ 7 = 128 := by decide
      rw [← h7]; exact Nat.pow_le_pow_right (by decide) hv7
    have hpowZ : (128 : ℤ) ≤ ((2 ^ v : ℕ) : ℤ) := by exact_mod_cast hpow
    omega
  rcases hb with rfl | rfl <;> (interval_cases v <;> norm_num at heq <;> omega)

def checkK11_5_101 (j : ℕ) : Bool :=
  let a := 2 * j + 5
  if a ≤ 101 then checkFixedKSign a true 11 5 [] && checkFixedKSign a false 11 5 [] else true

private lemma k11_5_101_ok : allTree checkK11_5_101 6 0 = true := by decide

/-- **Pillar 1c (`Unbounded C.K = 11 Across [5..101]`, `98` Sign-Cases, ZERO PNT, `[EL2]+[EM2]`)**:
Across ALL `49` odd moduli `5 ≤ a ≤ 101` and BOTH signs `b ∈ {±1}` (`98` sign-cases,
`max B_min = 44` at `15x + 1`) over ALL `x₀ ∈ ℕ`, ZERO primitive `11`-odd-step cycles exist! -/
theorem unbounded_eleven_odd_step_5_to_101_complete :
    ∀ a : ℕ, 5 ≤ a → a ≤ 101 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 11 → False := by
  have hpow : (101 : ℕ) ^ 11 < (2 ^ 256) ^ 2 := by
    calc (101 : ℕ) ^ 11 < (2 ^ 7) ^ 11 := Nat.pow_lt_pow_left (by decide) (by decide)
      _ = 2 ^ 77 := by rw [← pow_mul]
      _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by decide)
      _ ≤ (2 ^ 256) ^ 2 := Nat.le_self_pow (by decide) _
  apply empty_fixedK_of_range 5 101 11 5 (by decide) hpow (by decide) (by decide)
  intro a ha5 ha101 ha_odd
  let j := (a - 5) / 2
  have hj_lt : j < 2 ^ 6 := by omega
  have ha_eq : 2 * j + 5 = a := by omega
  have hpj := allTree_sound checkK11_5_101 6 0 k11_5_101_ok j hj_lt
  rw [Nat.zero_add] at hpj; dsimp [checkK11_5_101] at hpj; rw [ha_eq] at hpj
  simpa [ha101] using hpj

/-- Complete `AxbMCycle a b m` (`C.K = 11`) characterization across `[5..101]` (`11` is prime -> ONLY `{1}`!): -/
theorem unbounded_eleven_odd_step_axbMCycle_5_to_101 :
    (∀ a, 5 ≤ a → a ≤ 101 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 11 →
      (∀ t, 0 < t → t < C.S → compIterPM a b t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) →
      False) ∧
    (∀ a, 5 ≤ a → a ≤ 101 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 11 →
      C.t ⟨0, C.hm⟩ = 1 ∧
      ((a = 5 ∧ b = -1) ∨ (a = 7 ∧ b = 1) ∨ (a = 9 ∧ b = -1) ∨
       (a = 15 ∧ b = 1) ∨ (a = 17 ∧ b = -1) ∨ (a = 31 ∧ b = 1) ∨
       (a = 33 ∧ b = -1) ∨ (a = 63 ∧ b = 1) ∨ (a = 65 ∧ b = -1))) := by
  refine ⟨?_, ?_⟩
  · intro a ha5 ha101 ha_odd b hb m C hK hmin
    obtain ⟨c, _⟩ := axbMCycle_to_syrOddCycleAny_of_minPeriod (by omega) ha_odd hb C hmin
    rw [hK] at c
    exact unbounded_eleven_odd_step_5_to_101_complete a ha5 ha101 ha_odd b hb c
  · intro a ha5 ha101 ha_odd b hb m C hK
    obtain ⟨K_min, Q, hK1, _, hK_eq, hdvd, _, c, hc0⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by omega) ha_odd hb C
    rw [hK] at hK_eq hdvd
    have hK_le11 : K_min ≤ 11 := Nat.le_of_dvd (by decide) hdvd
    have hK_cases : K_min = 1 ∨ K_min = 11 := by
      interval_cases K_min <;> (first | exact Or.inl rfl | exact Or.inr rfl | omega)
    rcases hK_cases with rfl | rfl
    · obtain ⟨hx1, hab⟩ := unbounded_k1_5_to_101_exact a ha5 ha101 ha_odd b hb c
      exact ⟨by rw [← hc0, hx1], hab⟩
    · exact False.elim (unbounded_eleven_odd_step_5_to_101_complete a ha5 ha101 ha_odd b hb c)

/-! ### §1d. `C.K = 12` on `[5..61]` (`29` Moduli = `58` Signs, `[EM2]+[EN4]`) -/

def checkK4_5_61 (j : ℕ) : Bool :=
  let a := 2 * j + 5
  if a ≤ 61 then checkFixedKSign a true 4 5 [] && checkFixedKSign a false 4 5 [] else true

def checkK6_5_61 (j : ℕ) : Bool :=
  let a := 2 * j + 5
  if a ≤ 61 then checkFixedKSign a true 6 5 [] && checkFixedKSign a false 6 5 [] else true

def checkK12_5_61 (j : ℕ) : Bool :=
  let a := 2 * j + 5
  if a ≤ 61 then checkFixedKSign a true 12 5 [] && checkFixedKSign a false 12 5 [] else true

private lemma k4_5_61_ok : allTree checkK4_5_61 5 0 = true := by decide
private lemma k6_5_61_ok : allTree checkK6_5_61 5 0 = true := by decide
private lemma k12_5_61_ok : allTree checkK12_5_61 5 0 = true := by decide

theorem unbounded_k4_5_to_61_empty :
    ∀ a : ℕ, 5 ≤ a → a ≤ 61 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 4 → False := by
  have hpow : (61 : ℕ) ^ 4 < (2 ^ 256) ^ 2 := by
    calc (61 : ℕ) ^ 4 < (2 ^ 6) ^ 4 := Nat.pow_lt_pow_left (by decide) (by decide)
      _ = 2 ^ 24 := by rw [← pow_mul]
      _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by decide)
      _ ≤ (2 ^ 256) ^ 2 := Nat.le_self_pow (by decide) _
  apply empty_fixedK_of_range 5 61 4 5 (by decide) hpow (by decide) (by decide)
  intro a ha5 ha61 ha_odd
  let j := (a - 5) / 2
  have hj_lt : j < 2 ^ 5 := by omega
  have ha_eq : 2 * j + 5 = a := by omega
  have hpj := allTree_sound checkK4_5_61 5 0 k4_5_61_ok j hj_lt
  rw [Nat.zero_add] at hpj; dsimp [checkK4_5_61] at hpj; rw [ha_eq] at hpj
  simpa [ha61] using hpj

theorem unbounded_k6_5_to_61_empty :
    ∀ a : ℕ, 5 ≤ a → a ≤ 61 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 6 → False := by
  have hpow : (61 : ℕ) ^ 6 < (2 ^ 256) ^ 2 := by
    calc (61 : ℕ) ^ 6 < (2 ^ 6) ^ 6 := Nat.pow_lt_pow_left (by decide) (by decide)
      _ = 2 ^ 36 := by rw [← pow_mul]
      _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by decide)
      _ ≤ (2 ^ 256) ^ 2 := Nat.le_self_pow (by decide) _
  apply empty_fixedK_of_range 5 61 6 5 (by decide) hpow (by decide) (by decide)
  intro a ha5 ha61 ha_odd
  let j := (a - 5) / 2
  have hj_lt : j < 2 ^ 5 := by omega
  have ha_eq : 2 * j + 5 = a := by omega
  have hpj := allTree_sound checkK6_5_61 5 0 k6_5_61_ok j hj_lt
  rw [Nat.zero_add] at hpj; dsimp [checkK6_5_61] at hpj; rw [ha_eq] at hpj
  simpa [ha61] using hpj

/-- **Pillar 1d (`Unbounded C.K = 12 Across [5..61]`, `58` Sign-Cases, ZERO PNT, `[EM2]+[EN4]`)**:
Across ALL `29` odd moduli `5 ≤ a ≤ 61` and BOTH signs `b ∈ {±1}` (`58` sign-cases,
`max B_min = 58` at `57x + 1`) over ALL `x₀ ∈ ℕ`, ZERO primitive `12`-odd-step cycles exist! -/
theorem unbounded_twelve_odd_step_5_to_61_complete :
    ∀ a : ℕ, 5 ≤ a → a ≤ 61 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 12 → False := by
  have hpow : (61 : ℕ) ^ 12 < (2 ^ 256) ^ 2 := by
    calc (61 : ℕ) ^ 12 < (2 ^ 6) ^ 12 := Nat.pow_lt_pow_left (by decide) (by decide)
      _ = 2 ^ 72 := by rw [← pow_mul]
      _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by decide)
      _ ≤ (2 ^ 256) ^ 2 := Nat.le_self_pow (by decide) _
  apply empty_fixedK_of_range 5 61 12 5 (by decide) hpow (by decide) (by decide)
  intro a ha5 ha61 ha_odd
  let j := (a - 5) / 2
  have hj_lt : j < 2 ^ 5 := by omega
  have ha_eq : 2 * j + 5 = a := by omega
  have hpj := allTree_sound checkK12_5_61 5 0 k12_5_61_ok j hj_lt
  rw [Nat.zero_add] at hpj; dsimp [checkK12_5_61] at hpj; rw [ha_eq] at hpj
  simpa [ha61] using hpj

/-- Complete `AxbMCycle a b m` (`C.K = 12`) characterization across `[5..61]`:
(1) Minimal-period `C.K = 12` `AxbMCycle`s vanish across ALL `58` sign-cases;
(2) ANY `C : AxbMCycle a b m` (`C.K = 12`, `5 ≤ a ≤ 61`) collapses strictly to `{1}` or
`5+:{1,3},{13,33,83},{17,43,27}`! -/
theorem unbounded_twelve_odd_step_axbMCycle_5_to_61 :
    (∀ a, 5 ≤ a → a ≤ 61 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 12 →
      (∀ t, 0 < t → t < C.S → compIterPM a b t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) →
      False) ∧
    (∀ a, 5 ≤ a → a ≤ 61 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 12 →
      C.t ⟨0, C.hm⟩ = 1 ∨
      (a = 5 ∧ b = 1 ∧ C.t ⟨0, C.hm⟩ ∈ [3, 13, 33, 83, 17, 43, 27])) := by
  refine ⟨?_, ?_⟩
  · intro a ha5 ha61 ha_odd b hb m C hK hmin
    obtain ⟨c, _⟩ := axbMCycle_to_syrOddCycleAny_of_minPeriod (by omega) ha_odd hb C hmin
    rw [hK] at c
    exact unbounded_twelve_odd_step_5_to_61_complete a ha5 ha61 ha_odd b hb c
  · intro a ha5 ha61 ha_odd b hb m C hK
    obtain ⟨K_min, Q, hK1, _, hK_eq, hdvd, _, c, hc0⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by omega) ha_odd hb C
    rw [hK] at hK_eq hdvd
    have hK_le12 : K_min ≤ 12 := Nat.le_of_dvd (by decide) hdvd
    have hK_cases : K_min = 1 ∨ K_min = 2 ∨ K_min = 3 ∨ K_min = 4 ∨ K_min = 6 ∨ K_min = 12 := by
      interval_cases K_min <;> (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
        exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr (Or.inl rfl))) |
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) |
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) | omega)
    rcases hK_cases with rfl | rfl | rfl | rfl | rfl | rfl
    · left; rw [← hc0]; exact (syrOddCycleAny_k1_min_one (by omega) hb c).1
    · rcases unbounded_k2_5_to_501_complete a ha5 (by omega) ha_odd b hb c with
        ⟨rfl, rfl, i₀, h1, h3⟩ | ⟨rfl, _⟩
      · rcases k2_pair_eq c.hk i₀ h1 h3 with h | h
        · left; rw [← hc0, h]
        · right; refine ⟨rfl, rfl, ?_⟩; rw [← hc0, h]; decide
      · omega
    · right
      rcases unbounded_k3_5_to_251_complete a ha5 (by omega) ha_odd b hb c with
        ⟨rfl, rfl, ⟨i₀, h13, h33, h83⟩ | ⟨i₀, h17, h43, h27⟩⟩
      · refine ⟨rfl, rfl, ?_⟩; rw [← hc0]
        rcases k3_triple_eq c.hk i₀ h13 h33 h83 with h | h | h <;> rw [h] <;> decide
      · refine ⟨rfl, rfl, ?_⟩; rw [← hc0]
        rcases k3_triple_eq c.hk i₀ h17 h43 h27 with h | h | h <;> rw [h] <;> decide
    · exact False.elim (unbounded_k4_5_to_61_empty a ha5 ha61 ha_odd b hb c)
    · exact False.elim (unbounded_k6_5_to_61_empty a ha5 ha61 ha_odd b hb c)
    · exact False.elim (unbounded_twelve_odd_step_5_to_61_complete a ha5 ha61 ha_odd b hb c)

end UnboundedK9To12Closures


/-!
## §2. Deep Direct-Return Completions (`5x±1 ≤ 200`, `7x±1 ≤ 150`, `9x±1 ≤ 80`, `11x±1 ≤ 100`)
-/

section DirectReturnFiveSevenNineElevenDeep

private lemma d5p_b_ok : checkBminRangeFast 5 true 2728 200 8 = true := by decide
private lemma d5p_c0 : checkOddPrefixRangeChunk 5 true 40 5 0 2728 [1, 13, 17] 8 0 = true := by decide
private lemma d5p_c1 : checkOddPrefixRangeChunk 5 true 40 5 0 2728 [1, 13, 17] 8 256 = true := by decide
private lemma d5p_c2 : checkOddPrefixRangeChunk 5 true 40 5 0 2728 [1, 13, 17] 8 512 = true := by decide
private lemma d5p_c3 : checkOddPrefixRangeChunk 5 true 40 5 0 2728 [1, 13, 17] 8 768 = true := by decide
private lemma d5p_c4 : checkOddPrefixRangeChunk 5 true 40 5 0 2728 [1, 13, 17] 8 1024 = true := by decide
private lemma d5p_c5 : checkOddPrefixRangeChunk 5 true 40 5 0 2728 [1, 13, 17] 8 1280 = true := by decide
private lemma d5p_all (m : ℕ) (hm : m < 6) :
    checkOddPrefixRangeChunk 5 true 40 5 0 2728 [1, 13, 17] 8 (0 + 256 * m) = true := by
  match m with
  | 0 => exact d5p_c0
  | 1 => exact d5p_c1
  | 2 => exact d5p_c2
  | 3 => exact d5p_c3
  | 4 => exact d5p_c4
  | 5 => exact d5p_c5
  | _ + 6 => omega
private lemma d5m_bin_ok : checkBminRangeExcl2Fast 5 false 3242 200 146 146 8 = true := by decide
private lemma d5m_bout_ok : checkBminFast 5 false 28050 146 = true := by decide
private lemma d5m_lo_c0 : checkOddPrefixRangeChunk 5 false 40 5 0 3242 [1] 8 0 = true := by decide
private lemma d5m_lo_c1 : checkOddPrefixRangeChunk 5 false 40 5 0 3242 [1] 8 256 = true := by decide
private lemma d5m_lo_c2 : checkOddPrefixRangeChunk 5 false 40 5 0 3242 [1] 8 512 = true := by decide
private lemma d5m_lo_c3 : checkOddPrefixRangeChunk 5 false 40 5 0 3242 [1] 8 768 = true := by decide
private lemma d5m_lo_c4 : checkOddPrefixRangeChunk 5 false 40 5 0 3242 [1] 8 1024 = true := by decide
private lemma d5m_lo_c5 : checkOddPrefixRangeChunk 5 false 40 5 0 3242 [1] 8 1280 = true := by decide
private lemma d5m_lo_c6 : checkOddPrefixRangeChunk 5 false 40 5 0 3242 [1] 8 1536 = true := by decide
private lemma d5m_lo_all (m : ℕ) (hm : m < 7) :
    checkOddPrefixRangeChunk 5 false 40 5 0 3242 [1] 8 (0 + 256 * m) = true := by
  match m with
  | 0 => exact d5m_lo_c0
  | 1 => exact d5m_lo_c1
  | 2 => exact d5m_lo_c2
  | 3 => exact d5m_lo_c3
  | 4 => exact d5m_lo_c4
  | 5 => exact d5m_lo_c5
  | 6 => exact d5m_lo_c6
  | _ + 7 => omega
private lemma d5m_hi_c0 : checkOddPrefixRangeChunk 5 false 37 4 3242 28050 [] 8 1536 = true := by decide
private lemma d5m_hi_c1 : checkOddPrefixRangeChunk 5 false 37 4 3242 28050 [] 8 1792 = true := by decide
private lemma d5m_hi_c2 : checkOddPrefixRangeChunk 5 false 37 4 3242 28050 [] 8 2048 = true := by decide
private lemma d5m_hi_c3 : checkOddPrefixRangeChunk 5 false 37 4 3242 28050 [] 8 2304 = true := by decide
private lemma d5m_hi_c4 : checkOddPrefixRangeChunk 5 false 37 4 3242 28050 [] 8 2560 = true := by decide
private lemma d5m_hi_c5 : checkOddPrefixRangeChunk 5 false 37 4 3242 28050 [] 8 2816 = true := by decide
private lemma d5m_hi_c6 : checkOddPrefixRangeChunk 5 false 37 4 3242 28050 [] 8 3072 = true := by decide
private lemma d5m_hi_c7 : checkOddPrefixRangeChunk 5 false 37 4 3242 28050 [] 8 3328 = true := by decide
private lemma d5m_hi_c8 : checkOddPrefixRangeChunk 5 false 37 4 3242 28050 [] 8 3584 = true := by decide
private lemma d5m_hi_c9 : checkOddPrefixRangeChunk 5 false 37 4 3242 28050 [] 8 3840 = true := by decide
private lemma d5m_hi_c10 : checkOddPrefixRangeChunk 5 false 37 4 3242 28050 [] 8 4096 = true := by decide
private lemma d5m_hi_c11 : checkOddPrefixRangeChunk 5 false 37 4 3242 28050 [] 8 4352 = true := by decide
private lemma d5m_hi_c12 : checkOddPrefixRangeChunk 5 false 37 4 3242 28050 [] 8 4608 = true := by decide
private lemma d5m_hi_c13 : checkOddPrefixRangeChunk 5 false 37 4 3242 28050 [] 8 4864 = true := by decide
private lemma d5m_hi_c14 : checkOddPrefixRangeChunk 5 false 37 4 3242 28050 [] 8 5120 = true := by decide
private lemma d5m_hi_c15 : checkOddPrefixRangeChunk 5 false 37 4 3242 28050 [] 8 5376 = true := by decide
private lemma d5m_hi_c16 : checkOddPrefixRangeChunk 5 false 37 4 3242 28050 [] 8 5632 = true := by decide
private lemma d5m_hi_c17 : checkOddPrefixRangeChunk 5 false 37 4 3242 28050 [] 8 5888 = true := by decide
private lemma d5m_hi_c18 : checkOddPrefixRangeChunk 5 false 37 4 3242 28050 [] 8 6144 = true := by decide
private lemma d5m_hi_c19 : checkOddPrefixRangeChunk 5 false 37 4 3242 28050 [] 8 6400 = true := by decide
private lemma d5m_hi_c20 : checkOddPrefixRangeChunk 5 false 37 4 3242 28050 [] 8 6656 = true := by decide
private lemma d5m_hi_c21 : checkOddPrefixRangeChunk 5 false 37 4 3242 28050 [] 8 6912 = true := by decide
private lemma d5m_hi_c22 : checkOddPrefixRangeChunk 5 false 37 4 3242 28050 [] 8 7168 = true := by decide
private lemma d5m_hi_c23 : checkOddPrefixRangeChunk 5 false 37 4 3242 28050 [] 8 7424 = true := by decide
private lemma d5m_hi_c24 : checkOddPrefixRangeChunk 5 false 37 4 3242 28050 [] 8 7680 = true := by decide
private lemma d5m_hi_c25 : checkOddPrefixRangeChunk 5 false 37 4 3242 28050 [] 8 7936 = true := by decide
private lemma d5m_hi_c26 : checkOddPrefixRangeChunk 5 false 37 4 3242 28050 [] 8 8192 = true := by decide
private lemma d5m_hi_c27 : checkOddPrefixRangeChunk 5 false 37 4 3242 28050 [] 8 8448 = true := by decide
private lemma d5m_hi_c28 : checkOddPrefixRangeChunk 5 false 37 4 3242 28050 [] 8 8704 = true := by decide
private lemma d5m_hi_c29 : checkOddPrefixRangeChunk 5 false 37 4 3242 28050 [] 8 8960 = true := by decide
private lemma d5m_hi_c30 : checkOddPrefixRangeChunk 5 false 37 4 3242 28050 [] 8 9216 = true := by decide
private lemma d5m_hi_c31 : checkOddPrefixRangeChunk 5 false 37 4 3242 28050 [] 8 9472 = true := by decide
private lemma d5m_hi_c32 : checkOddPrefixRangeChunk 5 false 37 4 3242 28050 [] 8 9728 = true := by decide
private lemma d5m_hi_c33 : checkOddPrefixRangeChunk 5 false 37 4 3242 28050 [] 8 9984 = true := by decide
private lemma d5m_hi_c34 : checkOddPrefixRangeChunk 5 false 37 4 3242 28050 [] 8 10240 = true := by decide
private lemma d5m_hi_c35 : checkOddPrefixRangeChunk 5 false 37 4 3242 28050 [] 8 10496 = true := by decide
private lemma d5m_hi_c36 : checkOddPrefixRangeChunk 5 false 37 4 3242 28050 [] 8 10752 = true := by decide
private lemma d5m_hi_c37 : checkOddPrefixRangeChunk 5 false 37 4 3242 28050 [] 8 11008 = true := by decide
private lemma d5m_hi_c38 : checkOddPrefixRangeChunk 5 false 37 4 3242 28050 [] 8 11264 = true := by decide
private lemma d5m_hi_c39 : checkOddPrefixRangeChunk 5 false 37 4 3242 28050 [] 8 11520 = true := by decide
private lemma d5m_hi_c40 : checkOddPrefixRangeChunk 5 false 37 4 3242 28050 [] 8 11776 = true := by decide
private lemma d5m_hi_c41 : checkOddPrefixRangeChunk 5 false 37 4 3242 28050 [] 8 12032 = true := by decide
private lemma d5m_hi_c42 : checkOddPrefixRangeChunk 5 false 37 4 3242 28050 [] 8 12288 = true := by decide
private lemma d5m_hi_c43 : checkOddPrefixRangeChunk 5 false 37 4 3242 28050 [] 8 12544 = true := by decide
private lemma d5m_hi_c44 : checkOddPrefixRangeChunk 5 false 37 4 3242 28050 [] 8 12800 = true := by decide
private lemma d5m_hi_c45 : checkOddPrefixRangeChunk 5 false 37 4 3242 28050 [] 8 13056 = true := by decide
private lemma d5m_hi_c46 : checkOddPrefixRangeChunk 5 false 37 4 3242 28050 [] 8 13312 = true := by decide
private lemma d5m_hi_c47 : checkOddPrefixRangeChunk 5 false 37 4 3242 28050 [] 8 13568 = true := by decide
private lemma d5m_hi_c48 : checkOddPrefixRangeChunk 5 false 37 4 3242 28050 [] 8 13824 = true := by decide
private lemma d5m_hi_all (m : ℕ) (hm : m < 49) :
    checkOddPrefixRangeChunk 5 false 37 4 3242 28050 [] 8 (1536 + 256 * m) = true := by
  match m with
  | 0 => exact d5m_hi_c0
  | 1 => exact d5m_hi_c1
  | 2 => exact d5m_hi_c2
  | 3 => exact d5m_hi_c3
  | 4 => exact d5m_hi_c4
  | 5 => exact d5m_hi_c5
  | 6 => exact d5m_hi_c6
  | 7 => exact d5m_hi_c7
  | 8 => exact d5m_hi_c8
  | 9 => exact d5m_hi_c9
  | 10 => exact d5m_hi_c10
  | 11 => exact d5m_hi_c11
  | 12 => exact d5m_hi_c12
  | 13 => exact d5m_hi_c13
  | 14 => exact d5m_hi_c14
  | 15 => exact d5m_hi_c15
  | 16 => exact d5m_hi_c16
  | 17 => exact d5m_hi_c17
  | 18 => exact d5m_hi_c18
  | 19 => exact d5m_hi_c19
  | 20 => exact d5m_hi_c20
  | 21 => exact d5m_hi_c21
  | 22 => exact d5m_hi_c22
  | 23 => exact d5m_hi_c23
  | 24 => exact d5m_hi_c24
  | 25 => exact d5m_hi_c25
  | 26 => exact d5m_hi_c26
  | 27 => exact d5m_hi_c27
  | 28 => exact d5m_hi_c28
  | 29 => exact d5m_hi_c29
  | 30 => exact d5m_hi_c30
  | 31 => exact d5m_hi_c31
  | 32 => exact d5m_hi_c32
  | 33 => exact d5m_hi_c33
  | 34 => exact d5m_hi_c34
  | 35 => exact d5m_hi_c35
  | 36 => exact d5m_hi_c36
  | 37 => exact d5m_hi_c37
  | 38 => exact d5m_hi_c38
  | 39 => exact d5m_hi_c39
  | 40 => exact d5m_hi_c40
  | 41 => exact d5m_hi_c41
  | 42 => exact d5m_hi_c42
  | 43 => exact d5m_hi_c43
  | 44 => exact d5m_hi_c44
  | 45 => exact d5m_hi_c45
  | 46 => exact d5m_hi_c46
  | 47 => exact d5m_hi_c47
  | 48 => exact d5m_hi_c48
  | _ + 49 => omega
private lemma d7p_bin_ok : checkBminRangeExcl2Fast 7 true 611 150 135 135 8 = true := by decide
private lemma d7p_bout_ok : checkBminFast 7 true 3927 135 = true := by decide
private lemma d7p_lo_c0 : checkOddPrefixRangeChunk 7 true 30 5 0 611 [1] 8 0 = true := by decide
private lemma d7p_lo_c1 : checkOddPrefixRangeChunk 7 true 30 5 0 611 [1] 8 256 = true := by decide
private lemma d7p_lo_all (m : ℕ) (hm : m < 2) :
    checkOddPrefixRangeChunk 7 true 30 5 0 611 [1] 8 (0 + 256 * m) = true := by
  match m with
  | 0 => exact d7p_lo_c0
  | 1 => exact d7p_lo_c1
  | _ + 2 => omega
private lemma d7p_hi_c0 : checkOddPrefixRangeChunk 7 true 34 4 611 3927 [] 8 256 = true := by decide
private lemma d7p_hi_c1 : checkOddPrefixRangeChunk 7 true 34 4 611 3927 [] 8 512 = true := by decide
private lemma d7p_hi_c2 : checkOddPrefixRangeChunk 7 true 34 4 611 3927 [] 8 768 = true := by decide
private lemma d7p_hi_c3 : checkOddPrefixRangeChunk 7 true 34 4 611 3927 [] 8 1024 = true := by decide
private lemma d7p_hi_c4 : checkOddPrefixRangeChunk 7 true 34 4 611 3927 [] 8 1280 = true := by decide
private lemma d7p_hi_c5 : checkOddPrefixRangeChunk 7 true 34 4 611 3927 [] 8 1536 = true := by decide
private lemma d7p_hi_c6 : checkOddPrefixRangeChunk 7 true 34 4 611 3927 [] 8 1792 = true := by decide
private lemma d7p_hi_all (m : ℕ) (hm : m < 7) :
    checkOddPrefixRangeChunk 7 true 34 4 611 3927 [] 8 (256 + 256 * m) = true := by
  match m with
  | 0 => exact d7p_hi_c0
  | 1 => exact d7p_hi_c1
  | 2 => exact d7p_hi_c2
  | 3 => exact d7p_hi_c3
  | 4 => exact d7p_hi_c4
  | 5 => exact d7p_hi_c5
  | 6 => exact d7p_hi_c6
  | _ + 7 => omega
private lemma d7m_bin_ok : checkBminRangeExcl2Fast 7 false 1636 150 109 109 8 = true := by decide
private lemma d7m_bout_ok : checkBminFast 7 false 13321 109 = true := by decide
private lemma d7m_lo_c0 : checkOddPrefixRangeChunk 7 false 30 5 0 1636 [] 7 0 = true := by decide
private lemma d7m_lo_c1 : checkOddPrefixRangeChunk 7 false 30 5 0 1636 [] 7 128 = true := by decide
private lemma d7m_lo_c2 : checkOddPrefixRangeChunk 7 false 30 5 0 1636 [] 7 256 = true := by decide
private lemma d7m_lo_c3 : checkOddPrefixRangeChunk 7 false 30 5 0 1636 [] 7 384 = true := by decide
private lemma d7m_lo_c4 : checkOddPrefixRangeChunk 7 false 30 5 0 1636 [] 7 512 = true := by decide
private lemma d7m_lo_c5 : checkOddPrefixRangeChunk 7 false 30 5 0 1636 [] 7 640 = true := by decide
private lemma d7m_lo_c6 : checkOddPrefixRangeChunk 7 false 30 5 0 1636 [] 7 768 = true := by decide
private lemma d7m_lo_all (m : ℕ) (hm : m < 7) :
    checkOddPrefixRangeChunk 7 false 30 5 0 1636 [] 7 (0 + 128 * m) = true := by
  match m with
  | 0 => exact d7m_lo_c0
  | 1 => exact d7m_lo_c1
  | 2 => exact d7m_lo_c2
  | 3 => exact d7m_lo_c3
  | 4 => exact d7m_lo_c4
  | 5 => exact d7m_lo_c5
  | 6 => exact d7m_lo_c6
  | _ + 7 => omega
private lemma d7m_hi_c0 : checkOddPrefixRangeChunk 7 false 28 4 1636 13321 [] 7 768 = true := by decide
private lemma d7m_hi_c1 : checkOddPrefixRangeChunk 7 false 28 4 1636 13321 [] 7 896 = true := by decide
private lemma d7m_hi_c2 : checkOddPrefixRangeChunk 7 false 28 4 1636 13321 [] 7 1024 = true := by decide
private lemma d7m_hi_c3 : checkOddPrefixRangeChunk 7 false 28 4 1636 13321 [] 7 1152 = true := by decide
private lemma d7m_hi_c4 : checkOddPrefixRangeChunk 7 false 28 4 1636 13321 [] 7 1280 = true := by decide
private lemma d7m_hi_c5 : checkOddPrefixRangeChunk 7 false 28 4 1636 13321 [] 7 1408 = true := by decide
private lemma d7m_hi_c6 : checkOddPrefixRangeChunk 7 false 28 4 1636 13321 [] 7 1536 = true := by decide
private lemma d7m_hi_c7 : checkOddPrefixRangeChunk 7 false 28 4 1636 13321 [] 7 1664 = true := by decide
private lemma d7m_hi_c8 : checkOddPrefixRangeChunk 7 false 28 4 1636 13321 [] 7 1792 = true := by decide
private lemma d7m_hi_c9 : checkOddPrefixRangeChunk 7 false 28 4 1636 13321 [] 7 1920 = true := by decide
private lemma d7m_hi_c10 : checkOddPrefixRangeChunk 7 false 28 4 1636 13321 [] 7 2048 = true := by decide
private lemma d7m_hi_c11 : checkOddPrefixRangeChunk 7 false 28 4 1636 13321 [] 7 2176 = true := by decide
private lemma d7m_hi_c12 : checkOddPrefixRangeChunk 7 false 28 4 1636 13321 [] 7 2304 = true := by decide
private lemma d7m_hi_c13 : checkOddPrefixRangeChunk 7 false 28 4 1636 13321 [] 7 2432 = true := by decide
private lemma d7m_hi_c14 : checkOddPrefixRangeChunk 7 false 28 4 1636 13321 [] 7 2560 = true := by decide
private lemma d7m_hi_c15 : checkOddPrefixRangeChunk 7 false 28 4 1636 13321 [] 7 2688 = true := by decide
private lemma d7m_hi_c16 : checkOddPrefixRangeChunk 7 false 28 4 1636 13321 [] 7 2816 = true := by decide
private lemma d7m_hi_c17 : checkOddPrefixRangeChunk 7 false 28 4 1636 13321 [] 7 2944 = true := by decide
private lemma d7m_hi_c18 : checkOddPrefixRangeChunk 7 false 28 4 1636 13321 [] 7 3072 = true := by decide
private lemma d7m_hi_c19 : checkOddPrefixRangeChunk 7 false 28 4 1636 13321 [] 7 3200 = true := by decide
private lemma d7m_hi_c20 : checkOddPrefixRangeChunk 7 false 28 4 1636 13321 [] 7 3328 = true := by decide
private lemma d7m_hi_c21 : checkOddPrefixRangeChunk 7 false 28 4 1636 13321 [] 7 3456 = true := by decide
private lemma d7m_hi_c22 : checkOddPrefixRangeChunk 7 false 28 4 1636 13321 [] 7 3584 = true := by decide
private lemma d7m_hi_c23 : checkOddPrefixRangeChunk 7 false 28 4 1636 13321 [] 7 3712 = true := by decide
private lemma d7m_hi_c24 : checkOddPrefixRangeChunk 7 false 28 4 1636 13321 [] 7 3840 = true := by decide
private lemma d7m_hi_c25 : checkOddPrefixRangeChunk 7 false 28 4 1636 13321 [] 7 3968 = true := by decide
private lemma d7m_hi_c26 : checkOddPrefixRangeChunk 7 false 28 4 1636 13321 [] 7 4096 = true := by decide
private lemma d7m_hi_c27 : checkOddPrefixRangeChunk 7 false 28 4 1636 13321 [] 7 4224 = true := by decide
private lemma d7m_hi_c28 : checkOddPrefixRangeChunk 7 false 28 4 1636 13321 [] 7 4352 = true := by decide
private lemma d7m_hi_c29 : checkOddPrefixRangeChunk 7 false 28 4 1636 13321 [] 7 4480 = true := by decide
private lemma d7m_hi_c30 : checkOddPrefixRangeChunk 7 false 28 4 1636 13321 [] 7 4608 = true := by decide
private lemma d7m_hi_c31 : checkOddPrefixRangeChunk 7 false 28 4 1636 13321 [] 7 4736 = true := by decide
private lemma d7m_hi_c32 : checkOddPrefixRangeChunk 7 false 28 4 1636 13321 [] 7 4864 = true := by decide
private lemma d7m_hi_c33 : checkOddPrefixRangeChunk 7 false 28 4 1636 13321 [] 7 4992 = true := by decide
private lemma d7m_hi_c34 : checkOddPrefixRangeChunk 7 false 28 4 1636 13321 [] 7 5120 = true := by decide
private lemma d7m_hi_c35 : checkOddPrefixRangeChunk 7 false 28 4 1636 13321 [] 7 5248 = true := by decide
private lemma d7m_hi_c36 : checkOddPrefixRangeChunk 7 false 28 4 1636 13321 [] 7 5376 = true := by decide
private lemma d7m_hi_c37 : checkOddPrefixRangeChunk 7 false 28 4 1636 13321 [] 7 5504 = true := by decide
private lemma d7m_hi_c38 : checkOddPrefixRangeChunk 7 false 28 4 1636 13321 [] 7 5632 = true := by decide
private lemma d7m_hi_c39 : checkOddPrefixRangeChunk 7 false 28 4 1636 13321 [] 7 5760 = true := by decide
private lemma d7m_hi_c40 : checkOddPrefixRangeChunk 7 false 28 4 1636 13321 [] 7 5888 = true := by decide
private lemma d7m_hi_c41 : checkOddPrefixRangeChunk 7 false 28 4 1636 13321 [] 7 6016 = true := by decide
private lemma d7m_hi_c42 : checkOddPrefixRangeChunk 7 false 28 4 1636 13321 [] 7 6144 = true := by decide
private lemma d7m_hi_c43 : checkOddPrefixRangeChunk 7 false 28 4 1636 13321 [] 7 6272 = true := by decide
private lemma d7m_hi_c44 : checkOddPrefixRangeChunk 7 false 28 4 1636 13321 [] 7 6400 = true := by decide
private lemma d7m_hi_c45 : checkOddPrefixRangeChunk 7 false 28 4 1636 13321 [] 7 6528 = true := by decide
private lemma d7m_hi_c46 : checkOddPrefixRangeChunk 7 false 28 4 1636 13321 [] 7 6656 = true := by decide
private lemma d7m_hi_all (m : ℕ) (hm : m < 47) :
    checkOddPrefixRangeChunk 7 false 28 4 1636 13321 [] 7 (768 + 128 * m) = true := by
  match m with
  | 0 => exact d7m_hi_c0
  | 1 => exact d7m_hi_c1
  | 2 => exact d7m_hi_c2
  | 3 => exact d7m_hi_c3
  | 4 => exact d7m_hi_c4
  | 5 => exact d7m_hi_c5
  | 6 => exact d7m_hi_c6
  | 7 => exact d7m_hi_c7
  | 8 => exact d7m_hi_c8
  | 9 => exact d7m_hi_c9
  | 10 => exact d7m_hi_c10
  | 11 => exact d7m_hi_c11
  | 12 => exact d7m_hi_c12
  | 13 => exact d7m_hi_c13
  | 14 => exact d7m_hi_c14
  | 15 => exact d7m_hi_c15
  | 16 => exact d7m_hi_c16
  | 17 => exact d7m_hi_c17
  | 18 => exact d7m_hi_c18
  | 19 => exact d7m_hi_c19
  | 20 => exact d7m_hi_c20
  | 21 => exact d7m_hi_c21
  | 22 => exact d7m_hi_c22
  | 23 => exact d7m_hi_c23
  | 24 => exact d7m_hi_c24
  | 25 => exact d7m_hi_c25
  | 26 => exact d7m_hi_c26
  | 27 => exact d7m_hi_c27
  | 28 => exact d7m_hi_c28
  | 29 => exact d7m_hi_c29
  | 30 => exact d7m_hi_c30
  | 31 => exact d7m_hi_c31
  | 32 => exact d7m_hi_c32
  | 33 => exact d7m_hi_c33
  | 34 => exact d7m_hi_c34
  | 35 => exact d7m_hi_c35
  | 36 => exact d7m_hi_c36
  | 37 => exact d7m_hi_c37
  | 38 => exact d7m_hi_c38
  | 39 => exact d7m_hi_c39
  | 40 => exact d7m_hi_c40
  | 41 => exact d7m_hi_c41
  | 42 => exact d7m_hi_c42
  | 43 => exact d7m_hi_c43
  | 44 => exact d7m_hi_c44
  | 45 => exact d7m_hi_c45
  | 46 => exact d7m_hi_c46
  | _ + 47 => omega
private lemma d9p80_b_ok : checkBminRangeFast 9 true 557 80 7 = true := by decide
private lemma d9p80_c0 : checkOddPrefixRangeChunk 9 true 20 4 0 557 [] 8 0 = true := by decide
private lemma d9p80_c1 : checkOddPrefixRangeChunk 9 true 20 4 0 557 [] 8 256 = true := by decide
private lemma d9p80_all (m : ℕ) (hm : m < 2) :
    checkOddPrefixRangeChunk 9 true 20 4 0 557 [] 8 (0 + 256 * m) = true := by
  match m with
  | 0 => exact d9p80_c0
  | 1 => exact d9p80_c1
  | _ + 2 => omega
private lemma d9m80_b_ok : checkBminRangeFast 9 false 1411 80 7 = true := by decide
private lemma d9m80_c0 : checkOddPrefixRangeChunk 9 false 20 4 0 1411 [1] 8 0 = true := by decide
private lemma d9m80_c1 : checkOddPrefixRangeChunk 9 false 20 4 0 1411 [1] 8 256 = true := by decide
private lemma d9m80_c2 : checkOddPrefixRangeChunk 9 false 20 4 0 1411 [1] 8 512 = true := by decide
private lemma d9m80_all (m : ℕ) (hm : m < 3) :
    checkOddPrefixRangeChunk 9 false 20 4 0 1411 [1] 8 (0 + 256 * m) = true := by
  match m with
  | 0 => exact d9m80_c0
  | 1 => exact d9m80_c1
  | 2 => exact d9m80_c2
  | _ + 3 => omega
private lemma d11p100_bin_ok : checkBminRangeExcl2Fast 11 true 388 100 37 74 7 = true := by decide
private lemma d11p100_bk1_ok : checkBminFast 11 true 4711 37 = true := by decide
private lemma d11p100_bk2_ok : checkBminFast 11 true 4711 74 = true := by decide
private lemma d11p100_lo_c0 : checkOddPrefixRangeChunk 11 true 25 4 0 388 [] 8 0 = true := by decide
private lemma d11p100_hi_c0 : checkOddPrefixRangeChunk 11 true 25 3 388 4711 [] 8 128 = true := by decide
private lemma d11p100_hi_c1 : checkOddPrefixRangeChunk 11 true 25 3 388 4711 [] 8 384 = true := by decide
private lemma d11p100_hi_c2 : checkOddPrefixRangeChunk 11 true 25 3 388 4711 [] 8 640 = true := by decide
private lemma d11p100_hi_c3 : checkOddPrefixRangeChunk 11 true 25 3 388 4711 [] 8 896 = true := by decide
private lemma d11p100_hi_c4 : checkOddPrefixRangeChunk 11 true 25 3 388 4711 [] 8 1152 = true := by decide
private lemma d11p100_hi_c5 : checkOddPrefixRangeChunk 11 true 25 3 388 4711 [] 8 1408 = true := by decide
private lemma d11p100_hi_c6 : checkOddPrefixRangeChunk 11 true 25 3 388 4711 [] 8 1664 = true := by decide
private lemma d11p100_hi_c7 : checkOddPrefixRangeChunk 11 true 25 3 388 4711 [] 8 1920 = true := by decide
private lemma d11p100_hi_c8 : checkOddPrefixRangeChunk 11 true 25 3 388 4711 [] 8 2176 = true := by decide
private lemma d11p100_hi_all (m : ℕ) (hm : m < 9) :
    checkOddPrefixRangeChunk 11 true 25 3 388 4711 [] 8 (128 + 256 * m) = true := by
  match m with
  | 0 => exact d11p100_hi_c0
  | 1 => exact d11p100_hi_c1
  | 2 => exact d11p100_hi_c2
  | 3 => exact d11p100_hi_c3
  | 4 => exact d11p100_hi_c4
  | 5 => exact d11p100_hi_c5
  | 6 => exact d11p100_hi_c6
  | 7 => exact d11p100_hi_c7
  | 8 => exact d11p100_hi_c8
  | _ + 9 => omega
private lemma d11m100_b_ok : checkBminRangeFast 11 false 530 100 7 = true := by decide
private lemma d11m100_c0 : checkOddPrefixRangeChunk 11 false 25 4 0 530 [] 8 0 = true := by decide
private lemma d11m100_c1 : checkOddPrefixRangeChunk 11 false 25 4 0 530 [] 8 256 = true := by decide
private lemma d11m100_all (m : ℕ) (hm : m < 2) :
    checkOddPrefixRangeChunk 11 false 25 4 0 530 [] 8 (0 + 256 * m) = true := by
  match m with
  | 0 => exact d11m100_c0
  | 1 => exact d11m100_c1
  | _ + 2 => omega
/-- **Pillar 2a (`Deep Direct-Return 5x ± 1 for 1 ≤ C.K ≤ 200`, `[EI2]`)**:
- `5x + 1`: ALL `SyrOddCycleAny 5 1 k` (`1 ≤ k ≤ 200`) are ONLY `{1, 3}` (`k = 2`), `{13, 33, 83}` (`k = 3`),
  or `{17, 43, 27}` (`k = 3`); EVERY `AxbMCycle 5 1 m` (`1 ≤ C.K ≤ 200`) has elements in `{1, 3, 13, 33, 83, 17, 43, 27}`
  and ZERO minimal-period cycles of odd-step length `C.K ∉ {2, 3}` (`4 ≤ C.K ≤ 200` empty!).
- `5x - 1` (`B_max = 28,050` at `k = 146`): ALL `SyrOddCycleAny 5 (-1) k` (`1 ≤ k ≤ 200`) are ONLY `{1}` (`k = 1`);
  EVERY `AxbMCycle 5 (-1) m` (`1 ≤ C.K ≤ 200`) collapses strictly to `{1}` (`2 ≤ C.K ≤ 200` minimal-period empty)! -/
theorem five_x_pm_one_le_200_complete :
    (∀ k : ℕ, 1 ≤ k → k ≤ 200 → ∀ c : SyrOddCycleAny 5 1 k,
      (k = 2 ∧ ∃ i₀, c.x i₀ = 1 ∧ c.x (nextIdx c.hk i₀) = 3) ∨
      (k = 3 ∧
        ((∃ i₀, c.x i₀ = 13 ∧ c.x (nextIdx c.hk i₀) = 33 ∧
            c.x (nextIdx c.hk (nextIdx c.hk i₀)) = 83) ∨
         (∃ i₀, c.x i₀ = 17 ∧ c.x (nextIdx c.hk i₀) = 43 ∧
            c.x (nextIdx c.hk (nextIdx c.hk i₀)) = 27)))) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 5 1 m, 1 ≤ C.K → C.K ≤ 200 →
      C.t ⟨0, C.hm⟩ ∈ [1, 3, 13, 33, 83, 17, 43, 27]) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 5 1 m, 4 ≤ C.K → C.K ≤ 200 →
      (∀ t, 0 < t → t < C.S → compIterPM 5 1 t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) →
      False) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ 200 → ∀ c : SyrOddCycleAny 5 (-1) k,
      k = 1 ∧ c.x ⟨0, c.hk⟩ = 1) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 5 (-1) m, 1 ≤ C.K → C.K ≤ 200 → C.t ⟨0, C.hm⟩ = 1) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 5 (-1) m, 2 ≤ C.K → C.K ≤ 200 →
      (∀ t, 0 < t → t < C.S → compIterPM 5 (-1) t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) →
      False) := by
  have h5_25 : (5 : ℕ) ^ 200 < (2 ^ 256) ^ 2 := by
    have h25 : (5 : ℕ) ^ 2 < 2 ^ 5 := by decide
    have h100 : (5 : ℕ) ^ 100 < 2 ^ 250 := by
      calc (5 : ℕ) ^ 100 = ((5 : ℕ) ^ 2) ^ 50 := by rw [← pow_mul]
        _ < (2 ^ 5) ^ 50 := Nat.pow_lt_pow_left h25 (by decide)
        _ = 2 ^ 250 := by rw [← pow_mul]
    have h250 : (2 : ℕ) ^ 250 ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by decide)
    calc (5 : ℕ) ^ 200 = ((5 : ℕ) ^ 100) ^ 2 := by rw [← pow_mul]
      _ < (2 ^ 250) ^ 2 := Nat.pow_lt_pow_left h100 (by decide)
      _ ≤ (2 ^ 256) ^ 2 := Nat.pow_le_pow_left h250 2
  have hp51 : ∀ {k}, k ≤ 200 → 5 ^ k < (2 ^ 256) ^ 2 := fun hk =>
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hk) h5_25
  have h5p_1 : syrStepFast 5 true 1 = 3 ∧ (syrStepFast 5 true)^[2] 1 = 1 := by decide
  have h5p_13 : (∀ r : ℕ, 1 ≤ r → r < 3 → (syrStepFast 5 true)^[r] 13 ≠ 13) ∧
      (syrStepFast 5 true)^[3] 13 = 13 := by
    refine ⟨?_, by decide⟩; intro r hr1 hr2; interval_cases r <;> decide
  have h5p_17 : (∀ r : ℕ, 1 ≤ r → r < 3 → (syrStepFast 5 true)^[r] 17 ≠ 17) ∧
      (syrStepFast 5 true)^[3] 17 = 17 := by
    refine ⟨?_, by decide⟩; intro r hr1 hr2; interval_cases r <;> decide
  have hsyr_p : ∀ k : ℕ, 1 ≤ k → k ≤ 200 → ∀ c : SyrOddCycleAny 5 1 k,
      (k = 2 ∧ ∃ i₀, c.x i₀ = 1 ∧ c.x (nextIdx c.hk i₀) = 3) ∨
      (k = 3 ∧
        ((∃ i₀, c.x i₀ = 13 ∧ c.x (nextIdx c.hk i₀) = 33 ∧
            c.x (nextIdx c.hk (nextIdx c.hk i₀)) = 83) ∨
         (∃ i₀, c.x i₀ = 17 ∧ c.x (nextIdx c.hk i₀) = 43 ∧
            c.x (nextIdx c.hk (nextIdx c.hk i₀)) = 27))) := by
    intro k hk1 hk200 c
    obtain ⟨i₀, _, hmem⟩ := checkDirectChunked_sound (chunkSize := 40) (blocks := 5) (N_cov := 1536)
      (allowed := [1, 13, 17]) (by decide) (Or.inl rfl) (by decide) (by decide)
      hk1 hk200 (by decide) (by omega) (hp51 hk200) (by decide) (by omega) d5p_b_ok
      (fun idx hidx hlt => by
        let q := idx / 256
        have hq : q < 6 := by omega
        have h := checkOddPrefixRangeChunk_sound (d5p_all q hq) idx (by omega) (by omega) (Nat.zero_le _) hlt
        simpa using h) c
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hx1 | hx13 | hx17
    · have hper := syrOddCycleAny_period_eq_of_orbit (i₀ := i₀) (by decide) (Or.inl rfl) c 2 (by decide)
        (fun r hr1 hr2 => by
          have hr : r = 1 := by omega
          subst hr
          rw [Function.iterate_one, hx1]
          decide)
        (by rw [hx1]; exact h5p_1.2)
      obtain ⟨rfl, _⟩ := hper
      exact Or.inl ⟨rfl, i₀, syrOddCycleAny_k2_orbit (by decide) (Or.inl rfl) h5p_1.1 (by decide) h5p_1.2 c hx1⟩
    · have hper := syrOddCycleAny_period_eq_of_orbit (i₀ := i₀) (by decide) (Or.inl rfl) c 3 (by decide)
        (fun r hr1 hr2 => by rw [hx13]; exact h5p_13.1 r hr1 hr2)
        (by rw [hx13]; exact h5p_13.2)
      obtain ⟨rfl, _⟩ := hper
      have hn1 : nextIdx c.hk i₀ = shiftIdx c.hk i₀ 1 := by ext; dsimp [nextIdx, shiftIdx]
      have hn2 : nextIdx c.hk (nextIdx c.hk i₀) = shiftIdx c.hk i₀ 2 := by
        ext; dsimp [nextIdx, shiftIdx]; simp [Nat.add_assoc]
      have horb := syrOddCycleAny_orbit_list (by decide) (Or.inl rfl) 13 (by decide) h5p_13.1 h5p_13.2 c hx13
      have h1 : (syrStepFast 5 true)^[1] 13 = 33 := by decide
      have h2 : (syrStepFast 5 true)^[2] 13 = 83 := by decide
      refine Or.inr ⟨rfl, Or.inl ⟨i₀, hx13, ?_, ?_⟩⟩
      · rw [hn1, horb ⟨1, by decide⟩]; exact h1
      · rw [hn2, horb ⟨2, by decide⟩]; exact h2
    · have hper := syrOddCycleAny_period_eq_of_orbit (i₀ := i₀) (by decide) (Or.inl rfl) c 3 (by decide)
        (fun r hr1 hr2 => by rw [hx17]; exact h5p_17.1 r hr1 hr2)
        (by rw [hx17]; exact h5p_17.2)
      obtain ⟨rfl, _⟩ := hper
      have hn1 : nextIdx c.hk i₀ = shiftIdx c.hk i₀ 1 := by ext; dsimp [nextIdx, shiftIdx]
      have hn2 : nextIdx c.hk (nextIdx c.hk i₀) = shiftIdx c.hk i₀ 2 := by
        ext; dsimp [nextIdx, shiftIdx]; simp [Nat.add_assoc]
      have horb := syrOddCycleAny_orbit_list (by decide) (Or.inl rfl) 17 (by decide) h5p_17.1 h5p_17.2 c hx17
      have h1 : (syrStepFast 5 true)^[1] 17 = 43 := by decide
      have h2 : (syrStepFast 5 true)^[2] 17 = 27 := by decide
      refine Or.inr ⟨rfl, Or.inr ⟨i₀, hx17, ?_, ?_⟩⟩
      · rw [hn1, horb ⟨1, by decide⟩]; exact h1
      · rw [hn2, horb ⟨2, by decide⟩]; exact h2
  have hsyr_m : ∀ k : ℕ, 1 ≤ k → k ≤ 200 → ∀ c : SyrOddCycleAny 5 (-1) k,
      k = 1 ∧ c.x ⟨0, c.hk⟩ = 1 := by
    intro k hk1 hk200 c
    obtain ⟨i₀, _, hmem⟩ := checkDirectSplit2_sound
      (B_in := 3242) (B_out := 28050) (K_cap := 200) (k₁ := 146) (k₂ := 146)
      (dK := 8) (cs_in := 40) (bl_in := 5) (cs_out := 37) (bl_out := 4)
      (N_in := 1792) (N_out := 14080) (allowed := [1])
      (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
      hk1 hk200 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
      (hp51 hk200) (by decide) (by omega) (by decide) (by decide) (by decide)
      d5m_bin_ok d5m_bout_ok d5m_bout_ok
      (fun idx hidx hlt => by
        let q := idx / 256
        have hq : q < 7 := by omega
        exact checkOddPrefixRangeChunk_sound (d5m_lo_all q hq) idx (by omega) (by omega) (Nat.zero_le _) hlt)
      (fun idx hidx hlo hhi => by
        let q := (idx - 1536) / 256
        have hq : q < 49 := by omega
        exact checkOddPrefixRangeChunk_sound (d5m_hi_all q hq) idx (by omega) (by omega) hlo hhi) c
    rw [List.mem_singleton] at hmem
    have hstep1 : syrStepFast 5 (decide ((-1 : ℤ) = 1)) 1 = 1 := by decide
    have hper := syrOddCycleAny_fixed1_eq (by decide) (Or.inr rfl) hstep1 c i₀ hmem
    have hi0_eq : i₀ = ⟨0, c.hk⟩ := Fin.ext (by omega)
    rw [hi0_eq] at hmem
    exact ⟨hper.1, hmem⟩
  refine ⟨hsyr_p, ?_, ?_, hsyr_m, ?_, ?_⟩
  · intro m C _ hK200
    obtain ⟨K_min, _, hKmin1, _, _, hdvd, _, c, hc0⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by decide) (by decide) (Or.inl rfl) C
    have hKmin_le : K_min ≤ 200 := le_trans (Nat.le_of_dvd (by omega) hdvd) hK200
    rcases hsyr_p K_min hKmin1 hKmin_le c with ⟨rfl, i₀, h1, h3⟩ | ⟨rfl, ⟨i₀, h13, h33, h83⟩ | ⟨i₀, h17, h43, h27⟩⟩
    · rcases k2_pair_eq c.hk i₀ h1 h3 with h | h <;> rw [← hc0, h] <;> decide
    · rcases k3_triple_eq c.hk i₀ h13 h33 h83 with h | h | h <;> rw [← hc0, h] <;> decide
    · rcases k3_triple_eq c.hk i₀ h17 h43 h27 with h | h | h <;> rw [← hc0, h] <;> decide
  · intro m C hK4 hK200 hmin
    obtain ⟨c, _⟩ := axbMCycle_to_syrOddCycleAny_of_minPeriod (by decide) (by decide) (Or.inl rfl) C hmin
    rcases hsyr_p C.K (by omega) hK200 c with ⟨h2, _⟩ | ⟨h3, _⟩ <;> omega
  · intro m C _ hK200
    obtain ⟨K_min, _, hKmin1, _, _, hdvd, _, c, hc0⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by decide) (by decide) (Or.inr rfl) C
    have hKmin_le : K_min ≤ 200 := le_trans (Nat.le_of_dvd (by omega) hdvd) hK200
    obtain ⟨_, hx1⟩ := hsyr_m K_min hKmin1 hKmin_le c
    rw [← hc0, hx1]
  · intro m C hK2 hK200 hmin
    obtain ⟨c, _⟩ := axbMCycle_to_syrOddCycleAny_of_minPeriod (by decide) (by decide) (Or.inr rfl) C hmin
    obtain ⟨h1, _⟩ := hsyr_m C.K (by omega) hK200 c
    omega

/-- **Pillar 2b (`Deep Direct-Return 7x ± 1 for 1 ≤ C.K ≤ 150`, `[EJ2]+[EK3]`)**:
- `7x + 1` (`B_max = 3,927` at `k = 135`, `k ≠ 135` `B_max = 611`): ONLY `{1}` (`k = 1`);
  EVERY `AxbMCycle 7 1 m` (`1 ≤ C.K ≤ 150`) collapses to `{1}` (`2 ≤ C.K ≤ 150` minimal-period empty).
- `7x - 1` (`B_max = 13,321` at `k = 109`, `k ≠ 109` `B_max = 1,636`): **EMPTY (`False`)** for ALL `1 ≤ C.K ≤ 150`! -/
theorem seven_x_pm_one_le_150_complete :
    (∀ k : ℕ, 1 ≤ k → k ≤ 150 → ∀ c : SyrOddCycleAny 7 1 k, k = 1 ∧ c.x ⟨0, c.hk⟩ = 1) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 7 1 m, 1 ≤ C.K → C.K ≤ 150 → C.t ⟨0, C.hm⟩ = 1) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 7 1 m, 2 ≤ C.K → C.K ≤ 150 →
      (∀ t, 0 < t → t < C.S → compIterPM 7 1 t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) → False) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ 150 → SyrOddCycleAny 7 (-1) k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 7 (-1) m, 1 ≤ C.K → C.K ≤ 150 → False) := by
  have h7_150 : (7 : ℕ) ^ 150 < (2 ^ 256) ^ 2 := by
    have h75 : (7 : ℕ) ^ 75 < 2 ^ 225 := by
      calc (7 : ℕ) ^ 75 < (2 ^ 3) ^ 75 := Nat.pow_lt_pow_left (by decide) (by decide)
        _ = 2 ^ 225 := by rw [← pow_mul]
    have h225 : (2 : ℕ) ^ 225 ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by decide)
    calc (7 : ℕ) ^ 150 = ((7 : ℕ) ^ 75) ^ 2 := by rw [← pow_mul]
      _ < (2 ^ 225) ^ 2 := Nat.pow_lt_pow_left h75 (by decide)
      _ ≤ (2 ^ 256) ^ 2 := Nat.pow_le_pow_left h225 2
  have hp71 : ∀ {k}, k ≤ 150 → 7 ^ k < (2 ^ 256) ^ 2 := fun hk =>
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hk) h7_150
  have hsyr_p : ∀ k : ℕ, 1 ≤ k → k ≤ 150 → ∀ c : SyrOddCycleAny 7 1 k,
      k = 1 ∧ c.x ⟨0, c.hk⟩ = 1 := by
    intro k hk1 hk150 c
    obtain ⟨i₀, _, hmem⟩ := checkDirectSplit2_sound
      (B_in := 611) (B_out := 3927) (K_cap := 150) (k₁ := 135) (k₂ := 135)
      (dK := 8) (cs_in := 30) (bl_in := 5) (cs_out := 34) (bl_out := 4)
      (N_in := 512) (N_out := 2048) (allowed := [1])
      (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
      hk1 hk150 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
      (hp71 hk150) (by decide) (by omega) (by decide) (by decide) (by decide)
      d7p_bin_ok d7p_bout_ok d7p_bout_ok
      (fun idx hidx hlt => by
        let q := idx / 256
        have hq : q < 2 := by omega
        exact checkOddPrefixRangeChunk_sound (d7p_lo_all q hq) idx (by omega) (by omega) (Nat.zero_le _) hlt)
      (fun idx hidx hlo hhi => by
        let q := (idx - 256) / 256
        have hq : q < 7 := by omega
        exact checkOddPrefixRangeChunk_sound (d7p_hi_all q hq) idx (by omega) (by omega) hlo hhi) c
    rw [List.mem_singleton] at hmem
    have hstep1 : syrStepFast 7 (decide ((1 : ℤ) = 1)) 1 = 1 := by decide
    have hper := syrOddCycleAny_fixed1_eq (by decide) (Or.inl rfl) hstep1 c i₀ hmem
    have hi0_eq : i₀ = ⟨0, c.hk⟩ := Fin.ext (by omega)
    rw [hi0_eq] at hmem
    exact ⟨hper.1, hmem⟩
  have hsyr_m : ∀ k : ℕ, 1 ≤ k → k ≤ 150 → SyrOddCycleAny 7 (-1) k → False := by
    intro k hk1 hk150 c
    obtain ⟨_, _, hmem⟩ := checkDirectSplit2_sound
      (B_in := 1636) (B_out := 13321) (K_cap := 150) (k₁ := 109) (k₂ := 109)
      (dK := 8) (cs_in := 30) (bl_in := 5) (cs_out := 28) (bl_out := 4)
      (N_in := 896) (N_out := 6784) (allowed := [])
      (by decide) (Or.inr rfl) (by decide) (by decide) (by decide) (by decide)
      hk1 hk150 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
      (hp71 hk150) (by decide) (by omega) (by decide) (by decide) (by decide)
      d7m_bin_ok d7m_bout_ok d7m_bout_ok
      (fun idx hidx hlt => by
        let q := idx / 128
        have hq : q < 7 := by omega
        exact checkOddPrefixRangeChunk_sound (d7m_lo_all q hq) idx (by omega) (by omega) (Nat.zero_le _) hlt)
      (fun idx hidx hlo hhi => by
        let q := (idx - 768) / 128
        have hq : q < 47 := by omega
        exact checkOddPrefixRangeChunk_sound (d7m_hi_all q hq) idx (by omega) (by omega) hlo hhi) c
    cases hmem
  refine ⟨hsyr_p, ?_, ?_, hsyr_m, ?_⟩
  · intro m C _ hK150
    obtain ⟨K_min, _, hKmin1, _, _, hdvd, _, c, hc0⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by decide) (by decide) (Or.inl rfl) C
    have hKmin_le : K_min ≤ 150 := le_trans (Nat.le_of_dvd (by omega) hdvd) hK150
    obtain ⟨_, hx1⟩ := hsyr_p K_min hKmin1 hKmin_le c
    rw [← hc0, hx1]
  · intro m C hK2 hK150 hmin
    obtain ⟨c, _⟩ := axbMCycle_to_syrOddCycleAny_of_minPeriod (by decide) (by decide) (Or.inl rfl) C hmin
    obtain ⟨h1, _⟩ := hsyr_p C.K (by omega) hK150 c
    omega
  · intro m C _ hK150
    obtain ⟨K_min, _, hKmin1, _, _, hdvd, _, c, _⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by decide) (by decide) (Or.inr rfl) C
    have hKmin_le : K_min ≤ 150 := le_trans (Nat.le_of_dvd (by omega) hdvd) hK150
    exact hsyr_m K_min hKmin1 hKmin_le c

/-- **Pillar 2c (`Deep Direct-Return 9x ± 1 for 1 ≤ C.K ≤ 80`, `[EJ2]`)**:
- `9x + 1` (`B_max = 557`): **EMPTY (`False`)** for ALL `1 ≤ C.K ≤ 80`.
- `9x - 1` (`B_max = 1,411`): ONLY `{1}` (`k = 1`); EVERY `AxbMCycle 9 (-1) m` (`1 ≤ C.K ≤ 80`)
  collapses to `{1}` (`2 ≤ C.K ≤ 80` minimal-period empty)! -/
theorem nine_x_pm_one_le_80_complete :
    (∀ k : ℕ, 1 ≤ k → k ≤ 80 → SyrOddCycleAny 9 1 k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 9 1 m, 1 ≤ C.K → C.K ≤ 80 → False) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ 80 → ∀ c : SyrOddCycleAny 9 (-1) k, k = 1 ∧ c.x ⟨0, c.hk⟩ = 1) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 9 (-1) m, 1 ≤ C.K → C.K ≤ 80 → C.t ⟨0, C.hm⟩ = 1) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 9 (-1) m, 2 ≤ C.K → C.K ≤ 80 →
      (∀ t, 0 < t → t < C.S → compIterPM 9 (-1) t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) → False) := by
  have h9_80 : (9 : ℕ) ^ 80 < (2 ^ 256) ^ 2 := by
    have h40 : (9 : ℕ) ^ 40 < 2 ^ 160 := by
      calc (9 : ℕ) ^ 40 < (2 ^ 4) ^ 40 := Nat.pow_lt_pow_left (by decide) (by decide)
        _ = 2 ^ 160 := by rw [← pow_mul]
    have h160 : (2 : ℕ) ^ 160 ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by decide)
    calc (9 : ℕ) ^ 80 = ((9 : ℕ) ^ 40) ^ 2 := by rw [← pow_mul]
      _ < (2 ^ 160) ^ 2 := Nat.pow_lt_pow_left h40 (by decide)
      _ ≤ (2 ^ 256) ^ 2 := Nat.pow_le_pow_left h160 2
  have hp91 : ∀ {k}, k ≤ 80 → 9 ^ k < (2 ^ 256) ^ 2 := fun hk =>
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hk) h9_80
  have hsyr_p : ∀ k : ℕ, 1 ≤ k → k ≤ 80 → SyrOddCycleAny 9 1 k → False := by
    intro k hk1 hk80 c
    obtain ⟨_, _, hmem⟩ := checkDirectChunked_sound (chunkSize := 20) (blocks := 4) (N_cov := 512)
      (allowed := []) (by decide) (Or.inl rfl) (by decide) (by decide)
      hk1 hk80 (by decide) (by omega) (hp91 hk80) (by decide) (by omega) d9p80_b_ok
      (fun idx hidx hlt => by
        let q := idx / 256
        have hq : q < 2 := by omega
        exact checkOddPrefixRangeChunk_sound (d9p80_all q hq) idx (by omega) (by omega) (Nat.zero_le _) hlt) c
    cases hmem
  have hsyr_m : ∀ k : ℕ, 1 ≤ k → k ≤ 80 → ∀ c : SyrOddCycleAny 9 (-1) k,
      k = 1 ∧ c.x ⟨0, c.hk⟩ = 1 := by
    intro k hk1 hk80 c
    obtain ⟨i₀, _, hmem⟩ := checkDirectChunked_sound (chunkSize := 20) (blocks := 4) (N_cov := 768)
      (allowed := [1]) (by decide) (Or.inr rfl) (by decide) (by decide)
      hk1 hk80 (by decide) (by omega) (hp91 hk80) (by decide) (by omega) d9m80_b_ok
      (fun idx hidx hlt => by
        let q := idx / 256
        have hq : q < 3 := by omega
        exact checkOddPrefixRangeChunk_sound (d9m80_all q hq) idx (by omega) (by omega) (Nat.zero_le _) hlt) c
    rw [List.mem_singleton] at hmem
    have hstep1 : syrStepFast 9 (decide ((-1 : ℤ) = 1)) 1 = 1 := by decide
    have hper := syrOddCycleAny_fixed1_eq (by decide) (Or.inr rfl) hstep1 c i₀ hmem
    have hi0_eq : i₀ = ⟨0, c.hk⟩ := Fin.ext (by omega)
    rw [hi0_eq] at hmem
    exact ⟨hper.1, hmem⟩
  refine ⟨hsyr_p, ?_, hsyr_m, ?_, ?_⟩
  · intro m C _ hK80
    obtain ⟨K_min, _, hKmin1, _, _, hdvd, _, c, _⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by decide) (by decide) (Or.inl rfl) C
    have hKmin_le : K_min ≤ 80 := le_trans (Nat.le_of_dvd (by omega) hdvd) hK80
    exact hsyr_p K_min hKmin1 hKmin_le c
  · intro m C _ hK80
    obtain ⟨K_min, _, hKmin1, _, _, hdvd, _, c, hc0⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by decide) (by decide) (Or.inr rfl) C
    have hKmin_le : K_min ≤ 80 := le_trans (Nat.le_of_dvd (by omega) hdvd) hK80
    obtain ⟨_, hx1⟩ := hsyr_m K_min hKmin1 hKmin_le c
    rw [← hc0, hx1]
  · intro m C hK2 hK80 hmin
    obtain ⟨c, _⟩ := axbMCycle_to_syrOddCycleAny_of_minPeriod (by decide) (by decide) (Or.inr rfl) C hmin
    obtain ⟨h1, _⟩ := hsyr_m C.K (by omega) hK80 c
    omega

/-- **Pillar 2d (`Deep Direct-Return 11x ± 1 for 1 ≤ C.K ≤ 100`, `[EL2]`)**:
BOTH `11x + 1` (`B_max = 4,711` at `k ∈ {37, 74}`, `B = 388` otherwise) AND `11x - 1` (`B_max = 530`)
are **COMPLETELY EMPTY (`False`)** for ALL `1 ≤ C.K ≤ 100` (both `SyrOddCycleAny` and `AxbMCycle`)! -/
theorem eleven_x_pm_one_le_100_complete :
    (∀ k : ℕ, 1 ≤ k → k ≤ 100 → SyrOddCycleAny 11 1 k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 11 1 m, 1 ≤ C.K → C.K ≤ 100 → False) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ 100 → SyrOddCycleAny 11 (-1) k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 11 (-1) m, 1 ≤ C.K → C.K ≤ 100 → False) := by
  have h11_100 : (11 : ℕ) ^ 100 < (2 ^ 256) ^ 2 := by
    have h50 : (11 : ℕ) ^ 50 < 2 ^ 200 := by
      calc (11 : ℕ) ^ 50 < (2 ^ 4) ^ 50 := Nat.pow_lt_pow_left (by decide) (by decide)
        _ = 2 ^ 200 := by rw [← pow_mul]
    have h200 : (2 : ℕ) ^ 200 ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by decide)
    calc (11 : ℕ) ^ 100 = ((11 : ℕ) ^ 50) ^ 2 := by rw [← pow_mul]
      _ < (2 ^ 200) ^ 2 := Nat.pow_lt_pow_left h50 (by decide)
      _ ≤ (2 ^ 256) ^ 2 := Nat.pow_le_pow_left h200 2
  have hp11 : ∀ {k}, k ≤ 100 → 11 ^ k < (2 ^ 256) ^ 2 := fun hk =>
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hk) h11_100
  have hsyr_p : ∀ k : ℕ, 1 ≤ k → k ≤ 100 → SyrOddCycleAny 11 1 k → False := by
    intro k hk1 hk100 c
    obtain ⟨_, _, hmem⟩ := checkDirectSplit2_sound
      (B_in := 388) (B_out := 4711) (K_cap := 100) (k₁ := 37) (k₂ := 74)
      (dK := 7) (cs_in := 25) (bl_in := 4) (cs_out := 25) (bl_out := 3)
      (N_in := 256) (N_out := 2432) (allowed := [])
      (by decide) (Or.inl rfl) (by decide) (by decide) (by decide) (by decide)
      hk1 hk100 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
      (hp11 hk100) (by decide) (by omega) (by decide) (by decide) (by decide)
      d11p100_bin_ok d11p100_bk1_ok d11p100_bk2_ok
      (fun idx hidx hlt => checkOddPrefixRangeChunk_sound d11p100_lo_c0 idx (Nat.zero_le _) (by omega) (Nat.zero_le _) hlt)
      (fun idx hidx hlo hhi => by
        let q := (idx - 128) / 256
        have hq : q < 9 := by omega
        exact checkOddPrefixRangeChunk_sound (d11p100_hi_all q hq) idx (by omega) (by omega) hlo hhi) c
    cases hmem
  have hsyr_m : ∀ k : ℕ, 1 ≤ k → k ≤ 100 → SyrOddCycleAny 11 (-1) k → False := by
    intro k hk1 hk100 c
    obtain ⟨_, _, hmem⟩ := checkDirectChunked_sound (chunkSize := 25) (blocks := 4) (N_cov := 512)
      (allowed := []) (by decide) (Or.inr rfl) (by decide) (by decide)
      hk1 hk100 (by decide) (by omega) (hp11 hk100) (by decide) (by omega) d11m100_b_ok
      (fun idx hidx hlt => by
        let q := idx / 256
        have hq : q < 2 := by omega
        exact checkOddPrefixRangeChunk_sound (d11m100_all q hq) idx (by omega) (by omega) (Nat.zero_le _) hlt) c
    cases hmem
  refine ⟨hsyr_p, ?_, hsyr_m, ?_⟩
  · intro m C _ hK100
    obtain ⟨K_min, _, hKmin1, _, _, hdvd, _, c, _⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by decide) (by decide) (Or.inl rfl) C
    have hKmin_le : K_min ≤ 100 := le_trans (Nat.le_of_dvd (by omega) hdvd) hK100
    exact hsyr_p K_min hKmin1 hKmin_le c
  · intro m C _ hK100
    obtain ⟨K_min, _, hKmin1, _, _, hdvd, _, c, _⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by decide) (by decide) (Or.inr rfl) C
    have hKmin_le : K_min ≤ 100 := le_trans (Nat.le_of_dvd (by omega) hdvd) hK100
    exact hsyr_m K_min hKmin1 hKmin_le c

end DirectReturnFiveSevenNineElevenDeep

/-!
## §3. Extended Unbounded `C.K = 3, 4` Across `[10,003..30,001]` (`20,000` Odd Moduli = `40,000` Signs!)
-/

section UnboundedTenToThirtyThousandK3AndK4

/-- Exact `k = 1` fixed-point `{1}` census across `10,003 ≤ a ≤ 30,001`: ONLY `2^{14} ± 1` (`16383+, 16385-`). -/
theorem unbounded_k1_10003_to_30001_exact :
    ∀ a : ℕ, 10003 ≤ a → a ≤ 30001 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ c : SyrOddCycleAny a b 1,
        c.x ⟨0, c.hk⟩ = 1 ∧ ((a = 16383 ∧ b = 1) ∨ (a = 16385 ∧ b = -1)) := by
  intro a ha10003 ha30001 _ b hb c
  obtain ⟨hx1, heq⟩ := syrOddCycleAny_k1_min_one (by omega) hb c
  refine ⟨hx1, ?_⟩
  let v := c.v ⟨0, c.hk⟩
  change (a : ℤ) + b = ((2 ^ v : ℕ) : ℤ) at heq
  have hv_lt : v ≤ 14 := by
    by_contra hgt
    have hv15 : 15 ≤ v := by omega
    have hpow : (32768 : ℕ) ≤ 2 ^ v := by
      have h15 : (2 : ℕ) ^ 15 = 32768 := by decide
      rw [← h15]; exact Nat.pow_le_pow_right (by decide) hv15
    have hpowZ : (32768 : ℤ) ≤ ((2 ^ v : ℕ) : ℤ) := by exact_mod_cast hpow
    omega
  rcases hb with rfl | rfl <;> (interval_cases v <;> norm_num at heq <;> omega)

def checkK2_30k (j : ℕ) : Bool :=
  let a := 2 * j + 10003
  if a ≤ 30001 then checkFixedKSign a true 2 2 [] && checkFixedKSign a false 2 2 [] else true

def checkK3_30k (j : ℕ) : Bool :=
  let a := 2 * j + 10003
  if a ≤ 30001 then checkFixedKSign a true 3 2 [] && checkFixedKSign a false 3 2 [] else true

def checkK4_30k (j : ℕ) : Bool :=
  let a := 2 * j + 10003
  if a ≤ 30001 then checkFixedKSign a true 4 2 [] && checkFixedKSign a false 4 2 [] else true

private lemma k2_30k_c0 : allTree checkK2_30k 11 0 = true := by decide
private lemma k2_30k_c1 : allTree checkK2_30k 11 2048 = true := by decide
private lemma k2_30k_c2 : allTree checkK2_30k 11 4096 = true := by decide
private lemma k2_30k_c3 : allTree checkK2_30k 11 6144 = true := by decide
private lemma k2_30k_c4 : allTree checkK2_30k 11 8192 = true := by decide

private lemma k2_30k_all (m : ℕ) (hm : m < 5) :
    allTree checkK2_30k 11 (2048 * m) = true := by
  match m with
  | 0 => exact k2_30k_c0
  | 1 => exact k2_30k_c1
  | 2 => exact k2_30k_c2
  | 3 => exact k2_30k_c3
  | 4 => exact k2_30k_c4
  | _ + 5 => omega

private lemma k3_30k_c0 : allTree checkK3_30k 11 0 = true := by decide
private lemma k3_30k_c1 : allTree checkK3_30k 11 2048 = true := by decide
private lemma k3_30k_c2 : allTree checkK3_30k 11 4096 = true := by decide
private lemma k3_30k_c3 : allTree checkK3_30k 11 6144 = true := by decide
private lemma k3_30k_c4 : allTree checkK3_30k 11 8192 = true := by decide

private lemma k3_30k_all (m : ℕ) (hm : m < 5) :
    allTree checkK3_30k 11 (2048 * m) = true := by
  match m with
  | 0 => exact k3_30k_c0
  | 1 => exact k3_30k_c1
  | 2 => exact k3_30k_c2
  | 3 => exact k3_30k_c3
  | 4 => exact k3_30k_c4
  | _ + 5 => omega

private lemma k4_30k_c0 : allTree checkK4_30k 11 0 = true := by decide
private lemma k4_30k_c1 : allTree checkK4_30k 11 2048 = true := by decide
private lemma k4_30k_c2 : allTree checkK4_30k 11 4096 = true := by decide
private lemma k4_30k_c3 : allTree checkK4_30k 11 6144 = true := by decide
private lemma k4_30k_c4 : allTree checkK4_30k 11 8192 = true := by decide

private lemma k4_30k_all (m : ℕ) (hm : m < 5) :
    allTree checkK4_30k 11 (2048 * m) = true := by
  match m with
  | 0 => exact k4_30k_c0
  | 1 => exact k4_30k_c1
  | 2 => exact k4_30k_c2
  | 3 => exact k4_30k_c3
  | 4 => exact k4_30k_c4
  | _ + 5 => omega

/-- Empty `k = 2` census across `[10,003..30,001]` (`20,000` sign-cases, `max B_min = 5`):
ZERO `SyrOddCycleAny a b 2` cycles exist anywhere in `ℕ`! -/
theorem unbounded_k2_10003_to_30001_empty :
    ∀ a : ℕ, 10003 ≤ a → a ≤ 30001 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 2 → False := by
  have hpow : (30001 : ℕ) ^ 2 < (2 ^ 256) ^ 2 := by
    calc (30001 : ℕ) ^ 2 < (2 ^ 15) ^ 2 := Nat.pow_lt_pow_left (by decide) (by decide)
      _ = 2 ^ 30 := by rw [← pow_mul]
      _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by decide)
      _ ≤ (2 ^ 256) ^ 2 := Nat.le_self_pow (by decide) _
  apply empty_fixedK_of_range 10003 30001 2 2 (by decide) hpow (by decide) (by decide)
  intro a ha10003 ha30001 ha_odd
  let j := (a - 10003) / 2
  have ha_eq : 2 * j + 10003 = a := by omega
  let q := j / 2048
  have hq : q < 5 := by omega
  have hpj := allTree_sound checkK2_30k 11 (2048 * q) (k2_30k_all q hq) (j - 2048 * q) (by omega)
  rw [show 2048 * q + (j - 2048 * q) = j by omega] at hpj
  dsimp [checkK2_30k] at hpj; rw [ha_eq] at hpj; simpa [ha30001] using hpj

/-- **Pillar 3a (`Unbounded C.K = 3 Across [10,003..30,001]`, `20,000` Sign-Cases, ZERO PNT)**:
Across ALL `10,000` odd moduli `10,003 ≤ a ≤ 30,001` and BOTH signs `b ∈ {±1}` (`20,000` sign-cases!) over
ALL `x₀ ∈ ℕ`, there are **ZERO primitive `3`-odd-step cycles (`SyrOddCycleAny a b 3 → False`)**! -/
theorem unbounded_three_odd_step_10003_to_30001_complete :
    ∀ a : ℕ, 10003 ≤ a → a ≤ 30001 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 3 → False := by
  have hpow : (30001 : ℕ) ^ 3 < (2 ^ 256) ^ 2 := by
    calc (30001 : ℕ) ^ 3 < (2 ^ 15) ^ 3 := Nat.pow_lt_pow_left (by decide) (by decide)
      _ = 2 ^ 45 := by rw [← pow_mul]
      _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by decide)
      _ ≤ (2 ^ 256) ^ 2 := Nat.le_self_pow (by decide) _
  apply empty_fixedK_of_range 10003 30001 3 2 (by decide) hpow (by decide) (by decide)
  intro a ha10003 ha30001 ha_odd
  let j := (a - 10003) / 2
  have ha_eq : 2 * j + 10003 = a := by omega
  let q := j / 2048
  have hq : q < 5 := by omega
  have hpj := allTree_sound checkK3_30k 11 (2048 * q) (k3_30k_all q hq) (j - 2048 * q) (by omega)
  rw [show 2048 * q + (j - 2048 * q) = j by omega] at hpj
  dsimp [checkK3_30k] at hpj; rw [ha_eq] at hpj; simpa [ha30001] using hpj

theorem unbounded_three_odd_step_axbMCycle_10003_to_30001 :
    (∀ a, 10003 ≤ a → a ≤ 30001 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 3 →
      (∀ t, 0 < t → t < C.S → compIterPM a b t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) →
      False) ∧
    (∀ a, 10003 ≤ a → a ≤ 30001 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 3 →
      C.t ⟨0, C.hm⟩ = 1 ∧ ((a = 16383 ∧ b = 1) ∨ (a = 16385 ∧ b = -1))) := by
  refine ⟨?_, ?_⟩
  · intro a ha10003 ha30001 ha_odd b hb m C hK hmin
    obtain ⟨c, _⟩ := axbMCycle_to_syrOddCycleAny_of_minPeriod (by omega) ha_odd hb C hmin
    rw [hK] at c
    exact unbounded_three_odd_step_10003_to_30001_complete a ha10003 ha30001 ha_odd b hb c
  · intro a ha10003 ha30001 ha_odd b hb m C hK
    obtain ⟨K_min, Q, hK1, _, hK_eq, hdvd, _, c, hc0⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by omega) ha_odd hb C
    rw [hK] at hK_eq hdvd
    have hK_le3 : K_min ≤ 3 := Nat.le_of_dvd (by decide) hdvd
    have hK_cases : K_min = 1 ∨ K_min = 3 := by
      interval_cases K_min <;> (first | exact Or.inl rfl | exact Or.inr rfl | omega)
    rcases hK_cases with rfl | rfl
    · obtain ⟨hx1, hab⟩ := unbounded_k1_10003_to_30001_exact a ha10003 ha30001 ha_odd b hb c
      exact ⟨by rw [← hc0, hx1], hab⟩
    · exact False.elim (unbounded_three_odd_step_10003_to_30001_complete a ha10003 ha30001 ha_odd b hb c)

/-- **Pillar 3b (`Unbounded C.K = 4 Across [10,003..30,001]`, `20,000` Sign-Cases, ZERO PNT)**:
Across ALL `10,000` odd moduli `10,003 ≤ a ≤ 30,001` and BOTH signs `b ∈ {±1}` (`20,000` sign-cases!) over
ALL `x₀ ∈ ℕ`, there are **ZERO primitive `4`-odd-step cycles (`SyrOddCycleAny a b 4 → False`)**! -/
theorem unbounded_four_odd_step_10003_to_30001_complete :
    ∀ a : ℕ, 10003 ≤ a → a ≤ 30001 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 4 → False := by
  have hpow : (30001 : ℕ) ^ 4 < (2 ^ 256) ^ 2 := by
    calc (30001 : ℕ) ^ 4 < (2 ^ 15) ^ 4 := Nat.pow_lt_pow_left (by decide) (by decide)
      _ = 2 ^ 60 := by rw [← pow_mul]
      _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by decide)
      _ ≤ (2 ^ 256) ^ 2 := Nat.le_self_pow (by decide) _
  apply empty_fixedK_of_range 10003 30001 4 2 (by decide) hpow (by decide) (by decide)
  intro a ha10003 ha30001 ha_odd
  let j := (a - 10003) / 2
  have ha_eq : 2 * j + 10003 = a := by omega
  let q := j / 2048
  have hq : q < 5 := by omega
  have hpj := allTree_sound checkK4_30k 11 (2048 * q) (k4_30k_all q hq) (j - 2048 * q) (by omega)
  rw [show 2048 * q + (j - 2048 * q) = j by omega] at hpj
  dsimp [checkK4_30k] at hpj; rw [ha_eq] at hpj; simpa [ha30001] using hpj

theorem unbounded_four_odd_step_axbMCycle_10003_to_30001 :
    (∀ a, 10003 ≤ a → a ≤ 30001 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 4 →
      (∀ t, 0 < t → t < C.S → compIterPM a b t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) →
      False) ∧
    (∀ a, 10003 ≤ a → a ≤ 30001 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 4 →
      C.t ⟨0, C.hm⟩ = 1 ∧ ((a = 16383 ∧ b = 1) ∨ (a = 16385 ∧ b = -1))) := by
  refine ⟨?_, ?_⟩
  · intro a ha10003 ha30001 ha_odd b hb m C hK hmin
    obtain ⟨c, _⟩ := axbMCycle_to_syrOddCycleAny_of_minPeriod (by omega) ha_odd hb C hmin
    rw [hK] at c
    exact unbounded_four_odd_step_10003_to_30001_complete a ha10003 ha30001 ha_odd b hb c
  · intro a ha10003 ha30001 ha_odd b hb m C hK
    obtain ⟨K_min, Q, hK1, _, hK_eq, hdvd, _, c, hc0⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by omega) ha_odd hb C
    rw [hK] at hK_eq hdvd
    have hK_le4 : K_min ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    have hK_cases : K_min = 1 ∨ K_min = 2 ∨ K_min = 4 := by
      interval_cases K_min <;> (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | omega)
    rcases hK_cases with rfl | rfl | rfl
    · obtain ⟨hx1, hab⟩ := unbounded_k1_10003_to_30001_exact a ha10003 ha30001 ha_odd b hb c
      exact ⟨by rw [← hc0, hx1], hab⟩
    · exact False.elim (unbounded_k2_10003_to_30001_empty a ha10003 ha30001 ha_odd b hb c)
    · exact False.elim (unbounded_four_odd_step_10003_to_30001_complete a ha10003 ha30001 ha_odd b hb c)

end UnboundedTenToThirtyThousandK3AndK4

/-!
## §4. Master Capstone (`Unbounded C.K = 9..12`, Direct-Return `≤ 200`, & `K = 3, 4 ≤ 30,001`, ZERO PNT)
-/

section UnboundedNineToTwelveAndTwoHundredDirectMaster

/-- **Master Capstone (`Unbounded C.K = 9..12`, `5x±1 ≤ 200` / `7x±1 ≤ 150` / `9x±1 ≤ 80` / `11x±1 ≤ 100`, & `K = 3, 4 [10,003..30,001]`, ZERO PNT)**:
Unifies ALL four pillars:
1. Unbounded `C.K = 9 [103..251]` (`150` signs -> ONLY `{1}` at `127+, 129-`) & full `[5..251]` (`248` signs).
2. Unbounded `C.K = 10 [5..501]` (`498` signs -> ZERO minimal-period `C.K = 10`, collapses strictly to `{1}`, `5+:{1,3}`, `181+:{27,611},{35,99}`).
3. Unbounded `C.K = 11 [5..101]` (`98` signs -> ONLY `{1}`).
4. Unbounded `C.K = 12 [5..61]` (`58` signs -> ZERO minimal-period `C.K = 12`, `{1}` or `5+:{1,3},{13,33,83},{17,43,27}`).
5. Deep direct-return `5x ± 1 (1 ≤ C.K ≤ 200)`, `7x ± 1 (1 ≤ C.K ≤ 150)`, `9x ± 1 (1 ≤ C.K ≤ 80)`, and `11x ± 1 (1 ≤ C.K ≤ 100)`.
6. Extended unbounded `C.K = 3, 4` across `[10,003..30,001]` (`40,000` sign-cases -> ONLY `{1}` at `16383+, 16385-`).
7. Exact bidirectional equivalence `SyrOddCycleAny a b k ↔ ∃ m C : AxbMCycle a b m, C.K = k ∧ minimal period`. -/
theorem unbounded_nine_to_twelve_and_two_hundred_direct_master :
    (∀ a, 103 ≤ a → a ≤ 251 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 9 →
      C.t ⟨0, C.hm⟩ = 1 ∧ ((a = 127 ∧ b = 1) ∨ (a = 129 ∧ b = -1))) ∧
    (∀ a, 5 ≤ a → a ≤ 501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 10 → False) ∧
    (∀ a, 5 ≤ a → a ≤ 501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 10 →
      C.t ⟨0, C.hm⟩ = 1 ∨
      (a = 5 ∧ b = 1 ∧ C.t ⟨0, C.hm⟩ = 3) ∨
      (a = 181 ∧ b = 1 ∧ C.t ⟨0, C.hm⟩ ∈ [27, 611, 35, 99])) ∧
    (∀ a, 5 ≤ a → a ≤ 101 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 11 →
      C.t ⟨0, C.hm⟩ = 1 ∧
      ((a = 5 ∧ b = -1) ∨ (a = 7 ∧ b = 1) ∨ (a = 9 ∧ b = -1) ∨
       (a = 15 ∧ b = 1) ∨ (a = 17 ∧ b = -1) ∨ (a = 31 ∧ b = 1) ∨
       (a = 33 ∧ b = -1) ∨ (a = 63 ∧ b = 1) ∨ (a = 65 ∧ b = -1))) ∧
    (∀ a, 5 ≤ a → a ≤ 61 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 12 →
      C.t ⟨0, C.hm⟩ = 1 ∨
      (a = 5 ∧ b = 1 ∧ C.t ⟨0, C.hm⟩ ∈ [3, 13, 33, 83, 17, 43, 27])) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 5 1 m, 1 ≤ C.K → C.K ≤ 200 →
      C.t ⟨0, C.hm⟩ ∈ [1, 3, 13, 33, 83, 17, 43, 27]) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 5 (-1) m, 1 ≤ C.K → C.K ≤ 200 → C.t ⟨0, C.hm⟩ = 1) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 7 1 m, 1 ≤ C.K → C.K ≤ 150 → C.t ⟨0, C.hm⟩ = 1) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 7 (-1) m, 1 ≤ C.K → C.K ≤ 150 → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 9 1 m, 1 ≤ C.K → C.K ≤ 80 → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 9 (-1) m, 1 ≤ C.K → C.K ≤ 80 → C.t ⟨0, C.hm⟩ = 1) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 11 1 m, 1 ≤ C.K → C.K ≤ 100 → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 11 (-1) m, 1 ≤ C.K → C.K ≤ 100 → False) ∧
    (∀ a, 10003 ≤ a → a ≤ 30001 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 3 →
      C.t ⟨0, C.hm⟩ = 1 ∧ ((a = 16383 ∧ b = 1) ∨ (a = 16385 ∧ b = -1))) ∧
    (∀ a, 10003 ≤ a → a ≤ 30001 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 4 →
      C.t ⟨0, C.hm⟩ = 1 ∧ ((a = 16383 ∧ b = 1) ∨ (a = 16385 ∧ b = -1))) ∧
    (∀ a k : ℕ, 3 ≤ a → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ¬ (a = 3 ∧ b = -1 ∧ k = 1) →
      (Nonempty (SyrOddCycleAny a b k) ↔
        ∃ m : ℕ, ∃ C : AxbMCycle a b m, C.K = k ∧
          (∀ t : ℕ, 0 < t → t < C.S → compIterPM a b t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩))) :=
  ⟨unbounded_nine_odd_step_axbMCycle_103_to_251.2,
   unbounded_ten_odd_step_5_to_501_complete,
   unbounded_ten_odd_step_axbMCycle_5_to_501.2.1,
   unbounded_eleven_odd_step_axbMCycle_5_to_101.2,
   unbounded_twelve_odd_step_axbMCycle_5_to_61.2,
   five_x_pm_one_le_200_complete.2.1,
   five_x_pm_one_le_200_complete.2.2.2.2.1,
   seven_x_pm_one_le_150_complete.2.1,
   seven_x_pm_one_le_150_complete.2.2.2.2,
   nine_x_pm_one_le_80_complete.2.1,
   nine_x_pm_one_le_80_complete.2.2.2.1,
   eleven_x_pm_one_le_100_complete.2.1,
   eleven_x_pm_one_le_100_complete.2.2.2,
   unbounded_three_odd_step_axbMCycle_10003_to_30001.2,
   unbounded_four_odd_step_axbMCycle_10003_to_30001.2,
   fun _ _ ha ha_odd _ hb hne => syrOddCycleAny_iff_exists_minPeriod_axbMCycle ha ha_odd hb hne⟩

end UnboundedNineToTwelveAndTwoHundredDirectMaster

end UnboundedNineToTwelveAndTwoHundredOddStepDirectZeroPNT

end
