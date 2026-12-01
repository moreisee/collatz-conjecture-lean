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
# Unbounded `3`-Odd-Step (`[3..1,001]`), Direct-Return (`5±` to `100`, `[9..201]`), and `mod 8192` Sieve

This standalone module formalizes four unconditional pure-math pillars from Reports `DT–DW`
using strictly standard Lean foundations (`{propext, Classical.choice, Quot.sound}`), zero
extra assumptions, default compiler heartbeats, ZERO Baker / ZERO Rhin / ZERO PNT, and
targeted `Mathlib` imports:

1. **§1 — Unbounded `3`-Odd-Step (`C.K = 3`) Classification Across `1,000` Sign-Cases (`a ∈ [3..1,001]`, `[DW4]`)**:
   - Proves over ALL `x₀ ∈ ℕ`: across ALL `500` odd moduli `3 ≤ a ≤ 1,001` (`1,000` signs),
     the ONLY positive `3`-odd-step primitive cycles are `5x + 1`: `{13, 33, 83}` and `{17, 43, 27}`;
     ALL other `999` sign-cases have ZERO `SyrOddCycleAny a b 3` cycles anywhere in `ℕ`
     (plus exact `AxbMCycle a b m` `C.K = 3` classification including `{1}` windings iff `a ∓ 1 = 2^s`).

2. **§2 — Direct-Return `1 ≤ C.K ≤ 100` (`5x ± 1`), `1 ≤ C.K ≤ 40` (`9x ± 1, 11x ± 1`), & `1 ≤ C.K ≤ 15` (`[21..59]`, `40` signs) (`[DT1]` + `[DU3]`)**:
   - `5x + 1` (`1 ≤ k ≤ 100`): ONLY `{1, 3}`, `{13, 33, 83}`, `{17, 43, 27}`; `5x - 1` (`1 ≤ k ≤ 100`): ONLY `{1}`!
   - `9x - 1` (`1 ≤ k ≤ 40`): ONLY `{1}`; `9x + 1, 11x + 1, 11x - 1` (`1 ≤ k ≤ 40`): EMPTY (`False`)!
   - `[21..59]` (`20` odd moduli, `40` signs, `1 ≤ k ≤ 15`): `31x + 1, 33x - 1` ONLY `{1}`; ALL `38` others EMPTY!

3. **§3 — Direct-Return `1 ≤ C.K ≤ 10` Across `[61..201]` (`71` Moduli, `142` Signs, `[DV4]` + `[DW2]`)**:
   - `[61..101]` (`42` signs, `1 ≤ k ≤ 10`): `63x + 1, 65x - 1` ONLY `{1}`, ALL `40` others EMPTY!
   - `[103..201]` (`100` signs, `1 ≤ k ≤ 10`): `127x + 1, 129x - 1` ONLY `{1}`, `181x + 1` ONLY `{27, 611}` and `{35, 99}`, ALL `96` others EMPTY!

4. **§4 — Sound `mod 4096` (`282/2048 = 13.77%`) & `mod 8192` (`508/4096 = 12.40%`) Drop-Sieves & Master Capstone (`[DT2]` + `[DU2]` + `[DV1]`)**:
   - Soundness theorem for `mod 4096` (`x ≥ 4097`) and `mod 8192` (`x ≥ 8193`) across BOTH `3x + 1` and `3x - 1`,
     exact counts (`1766/2048` drop [`282` survive] at `mod 4096`, `3588/4096` drop [`508` survive] at `mod 8192`),
     and master capstone `unbounded_three_odd_step_thousand_and_direct_hundred_zero_pnt_master`.
-/

@[expose] public section

namespace UnboundedThreeOddStepThousandAndDirectHundredZeroPNT

open FiveAndSevenXOneTwoAndThreeCycles

/-!
## §0. Core Direct-Return Engine, Per-`k` Barriers, Balanced-Tree Checker, & `AxbMCycle` Bridge
-/

section DirectReturnEngine

/-- Positive odd-step `ax + b` cycle of length `k ≥ 1` with pairwise distinct odd elements. -/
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
      calc a ^ (r + 1) * xSeqAny c 0
          = a * (a ^ r * xSeqAny c 0) := by rw [pow_succ']; ring
        _ < a * (2 ^ sSumAny c r * xSeqAny c r) := Nat.mul_lt_mul_of_pos_left ih' ha
        _ = 2 ^ sSumAny c r * (a * xSeqAny c r) := by ring
        _ < 2 ^ sSumAny c r * (a * xSeqAny c r + 1) := by
            have hp : 0 < 2 ^ sSumAny c r := by positivity
            exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) hp
        _ = 2 ^ sSumAny c (r + 1) * xSeqAny c (r + 1) := by
            rw [hstep_nat, hs, pow_add]; ring

private lemma xSeqAny_plus_upper {a k B : ℕ} (c : SyrOddCycleAny a 1 k)
    (hB : ∀ i, B ≤ c.x i) :
    ∀ r : ℕ, 2 ^ sSumAny c r * B ^ r * xSeqAny c r ≤ (a * B + 1) ^ r * xSeqAny c 0 := by
  intro r
  induction r with
  | zero => simp [sSumAny]
  | succ r ih =>
    have hs : sSumAny c (r + 1) = sSumAny c r + vSeqAny c r := Finset.sum_range_succ _ _
    have hstep_nat : a * xSeqAny c r + 1 = 2 ^ vSeqAny c r * xSeqAny c (r + 1) := by
      exact_mod_cast xSeqAny_step c r
    have hBr : B ≤ xSeqAny c r := hB _
    calc 2 ^ sSumAny c (r + 1) * B ^ (r + 1) * xSeqAny c (r + 1)
        = 2 ^ sSumAny c r * B ^ r * (B * (2 ^ vSeqAny c r * xSeqAny c (r + 1))) := by
            rw [hs, pow_add, pow_succ']; ring
      _ = 2 ^ sSumAny c r * B ^ r * (a * B * xSeqAny c r + B) := by
            rw [← hstep_nat]; ring
      _ ≤ 2 ^ sSumAny c r * B ^ r * ((a * B + 1) * xSeqAny c r) := by
            gcongr; nlinarith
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
      have hp : 0 < 2 ^ sSumAny c r := by positivity
      calc 2 ^ sSumAny c (r + 1) * xSeqAny c (r + 1)
          = 2 ^ sSumAny c r * (2 ^ vSeqAny c r * xSeqAny c (r + 1)) := by
              rw [hs, pow_add]; ring
        _ < 2 ^ sSumAny c r * (a * xSeqAny c r) :=
              Nat.mul_lt_mul_of_pos_left (by omega) hp
        _ = a * (2 ^ sSumAny c r * xSeqAny c r) := by ring
        _ < a * (a ^ r * xSeqAny c 0) := Nat.mul_lt_mul_of_pos_left ih' ha
        _ = a ^ (r + 1) * xSeqAny c 0 := by rw [pow_succ']; ring

private lemma xSeqAny_minus_lower {a k B : ℕ} (ha : 1 ≤ a) (hB_pos : 1 ≤ B)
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

/-- Pure-`ℕ` structural `ceil(log₂(N + 1))` returning `(K, 2^K)` with `N < 2^K` and `2^(K-1) ≤ N`. -/
def ceilLog2PairAux (N : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, K, p2 => (K, p2)
  | fuel + 1, K, p2 =>
    if N < p2 then (K, p2)
    else ceilLog2PairAux N fuel (K + 1) (p2 * 2)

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
        right
        rw [Nat.mul_div_left p2 (by decide)]
        omega
      exact ih (K + 1) (p2 * 2) hp2' hlt' hlow'

/-- Single-`k` pure-`ℕ` elementary barrier checker: verifies `(a*B + 1)^k < 2^{K₀} * B^k`
(`isPlus = true`) or `2^{K₁} * B^k < (a*B - 1)^k` (`isPlus = false`). -/
def checkBminAt (a : ℕ) (isPlus : Bool) (B k : ℕ) : Bool :=
  let pa := a ^ k
  let res := ceilLog2PairAux pa (pa + 1) 0 1
  if isPlus then (a * B + 1) ^ k < res.2 * B ^ k
  else (res.2 / 2) * B ^ k < (a * B - 1) ^ k

/-- Single-`k` elementary `x_min < B` barrier theorem (ZERO Baker / ZERO Rhin / ZERO PNT). -/
theorem syrOddCycleAny_min_lt_at {a B k : ℕ} {b : ℤ}
    (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1) (hB : 1 ≤ B) (hk1 : 1 ≤ k)
    (hchk : checkBminAt a (decide (b = 1)) B k = true)
    (c : SyrOddCycleAny a b k) : ∃ i₀ : Fin k, c.x i₀ < B := by
  by_contra hnone
  have hge : ∀ i : Fin k, B ≤ c.x i := fun i => by
    by_contra hc
    exact hnone ⟨i, by omega⟩
  have ha1 : 1 ≤ a := by omega
  have hpa_pos : 1 ≤ a ^ k := Nat.one_le_pow k a ha1
  have hlt_pow : a ^ k < 1 * 2 ^ (a ^ k + 1) := by
    rw [one_mul]
    exact lt_trans (Nat.lt_succ_self (a ^ k)) Nat.lt_two_pow_self
  have hspec := ceilLog2PairAux_spec (a ^ k) hpa_pos (a ^ k + 1) 0 1 (pow_zero 2).symm hlt_pow (Or.inl rfl)
  dsimp only at hspec
  rcases hspec with ⟨hres_pow, hres_lt, hres_1, hres_low⟩
  have hxk : xSeqAny c k = xSeqAny c 0 := by
    dsimp [xSeqAny]; congr 1; ext; exact Nat.mod_self k
  have hx0_pos : 1 ≤ xSeqAny c 0 := c.hx_pos _
  let S := sSumAny c k
  unfold checkBminAt at hchk
  rcases hb with rfl | rfl
  · simp only [decide_true, ↓reduceIte, decide_eq_true_eq] at hchk
    have hlow := xSeqAny_plus_lower ha1 c k hk1
    have hup := xSeqAny_plus_upper c hge k
    rw [hxk] at hlow hup
    have haS : a ^ k < 2 ^ S := Nat.lt_of_mul_lt_mul_right hlow
    have hB_le : 2 ^ S * B ^ k ≤ (a * B + 1) ^ k := Nat.le_of_mul_le_mul_right hup hx0_pos
    have hK_le_S : (ceilLog2PairAux (a ^ k) (a ^ k + 1) 0 1).1 ≤ S := by
      by_contra hlt_SK
      have hS_le : S ≤ (ceilLog2PairAux (a ^ k) (a ^ k + 1) 0 1).1 - 1 := by omega
      have hpow_le : 2 ^ S ≤ 2 ^ ((ceilLog2PairAux (a ^ k) (a ^ k + 1) 0 1).1 - 1) :=
        Nat.pow_le_pow_right (by decide) hS_le
      omega
    have hpow_le2 : (ceilLog2PairAux (a ^ k) (a ^ k + 1) 0 1).2 ≤ 2 ^ S := by
      rw [hres_pow]
      exact Nat.pow_le_pow_right (by decide) hK_le_S
    have hmul_le : (ceilLog2PairAux (a ^ k) (a ^ k + 1) 0 1).2 * B ^ k ≤ (a * B + 1) ^ k :=
      le_trans (Nat.mul_le_mul_right (B ^ k) hpow_le2) hB_le
    omega
  · have hdec : decide ((-1 : ℤ) = 1) = false := by decide
    simp only [hdec, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hchk
    have hup := xSeqAny_minus_upper ha1 c k hk1
    have hlow := xSeqAny_minus_lower ha1 hB c hge k
    rw [hxk] at hup hlow
    have hSa : 2 ^ S < a ^ k := Nat.lt_of_mul_lt_mul_right hup
    have hB_le : (a * B - 1) ^ k ≤ 2 ^ S * B ^ k := Nat.le_of_mul_le_mul_right hlow hx0_pos
    have hS_le : S ≤ (ceilLog2PairAux (a ^ k) (a ^ k + 1) 0 1).1 - 1 := by
      by_contra hgt
      have hK_le : (ceilLog2PairAux (a ^ k) (a ^ k + 1) 0 1).1 ≤ S := by omega
      have hpow_ge : 2 ^ (ceilLog2PairAux (a ^ k) (a ^ k + 1) 0 1).1 ≤ 2 ^ S :=
        Nat.pow_le_pow_right (by decide) hK_le
      rw [← hres_pow] at hpow_ge
      omega
    have hdiv_eq : (ceilLog2PairAux (a ^ k) (a ^ k + 1) 0 1).2 / 2 =
        2 ^ ((ceilLog2PairAux (a ^ k) (a ^ k + 1) 0 1).1 - 1) := by
      obtain ⟨K', hK'⟩ : ∃ K', (ceilLog2PairAux (a ^ k) (a ^ k + 1) 0 1).1 = K' + 1 :=
        ⟨(ceilLog2PairAux (a ^ k) (a ^ k + 1) 0 1).1 - 1, by omega⟩
      rw [hres_pow, hK', pow_succ]
      exact Nat.mul_div_left (2 ^ K') (by decide)
    have hpow_le2 : 2 ^ S ≤ (ceilLog2PairAux (a ^ k) (a ^ k + 1) 0 1).2 / 2 := by
      rw [hdiv_eq]
      exact Nat.pow_le_pow_right (by decide) hS_le
    have hmul_le : (a * B - 1) ^ k ≤ ((ceilLog2PairAux (a ^ k) (a ^ k + 1) 0 1).2 / 2) * B ^ k :=
      le_trans hB_le (Nat.mul_le_mul_right (B ^ k) hpow_le2)
    omega

/-- Incremental range verifier for `1 ≤ k ≤ K_cap` (with optional exclusion list `skipKs`
for peak convergent `k`s checked with tighter per-`k` bounds). -/
def checkBminRangeExceptAux (a : ℕ) (isPlus : Bool) (B : ℕ) (skipKs : List ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => true
  | rem + 1, k, pa, pB, pPlus, pMinus =>
    let ok :=
      if skipKs.contains k then true
      else
        let res := ceilLog2PairAux pa (pa + 1) 0 1
        if isPlus then pPlus < res.2 * pB else (res.2 / 2) * pB < pMinus
    ok && checkBminRangeExceptAux a isPlus B skipKs rem (k + 1)
      (pa * a) (pB * B) (pPlus * (a * B + 1)) (pMinus * (a * B - 1))

def checkBminRangeExcept (a : ℕ) (isPlus : Bool) (B K_cap : ℕ) (skipKs : List ℕ) : Bool :=
  checkBminRangeExceptAux a isPlus B skipKs K_cap 1 a B (a * B + 1) (a * B - 1)

private lemma checkBminRangeExceptAux_sound {a B : ℕ} {isPlus : Bool} {skipKs : List ℕ} :
    ∀ rem k pa pB pPlus pMinus,
      pa = a ^ k → pB = B ^ k → pPlus = (a * B + 1) ^ k → pMinus = (a * B - 1) ^ k →
      checkBminRangeExceptAux a isPlus B skipKs rem k pa pB pPlus pMinus = true →
      ∀ k' : ℕ, k ≤ k' → k' < k + rem → k' ∉ skipKs →
        checkBminAt a isPlus B k' = true := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ _ _ _ _ k' hk1 hk2 _; omega
  | succ rem ih =>
    intro k pa pB pPlus pMinus hpa hpB hpP hpM hchk k' hk1 hk2 hns
    unfold checkBminRangeExceptAux at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases eq_or_lt_of_le hk1 with hik | hgt
    · rw [← hik] at hns ⊢
      have hnotc : skipKs.contains k = false := by
        simpa [List.contains_eq_mem] using hns
      have hok := hchk.1
      rw [hnotc] at hok
      simp only [Bool.false_eq_true, ↓reduceIte] at hok
      unfold checkBminAt
      rwa [← hpa, ← hpB, ← hpP, ← hpM]
    · exact ih (k + 1) (pa * a) (pB * B) (pPlus * (a * B + 1)) (pMinus * (a * B - 1))
        (by rw [hpa, pow_succ]) (by rw [hpB, pow_succ])
        (by rw [hpP, pow_succ]) (by rw [hpM, pow_succ]) hchk.2 k' (by omega) (by omega) hns

theorem syrOddCycleAny_min_lt_except {a B K_cap k : ℕ} {b : ℤ} {skipKs : List ℕ}
    (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1) (hB : 1 ≤ B) (hk1 : 1 ≤ k) (hk2 : k ≤ K_cap)
    (hns : k ∉ skipKs)
    (hchk : checkBminRangeExcept a (decide (b = 1)) B K_cap skipKs = true)
    (c : SyrOddCycleAny a b k) : ∃ i₀ : Fin k, c.x i₀ < B := by
  have hbnd := checkBminRangeExceptAux_sound K_cap 1 a B (a * B + 1) (a * B - 1)
    (pow_one a).symm (pow_one B).symm (pow_one _).symm (pow_one _).symm hchk k hk1 (by omega) hns
  exact syrOddCycleAny_min_lt_at ha hb hB hk1 hbnd c

/-- Bounded `chunkSize`-step direct-return kernel (`0` = passed, `1` = failed, `cur + 2` = continue). -/
def directChunk (a : ℕ) (isPlus : Bool) (x₀ : ℕ) (allowed : List ℕ) : ℕ → ℕ → ℕ
  | 0, cur => cur + 2
  | rem + 1, cur =>
    if cur == x₀ then if allowed.contains x₀ then 0 else 1
    else if cur < x₀ then 0
    else directChunk a isPlus x₀ allowed rem (syrStepFast a isPlus cur)

/-- Macro-blocked direct-return checker executing `blocks` chunks of `chunkSize` steps each,
keeping kernel recursion depth strictly `O(chunkSize + blocks)` even at `K_cap = 100`. -/
def directMacro (a : ℕ) (isPlus : Bool) (x₀ : ℕ) (allowed : List ℕ) (chunkSize : ℕ) :
    ℕ → ℕ → Bool
  | 0, _ => true
  | blocks + 1, cur =>
    match directChunk a isPlus x₀ allowed chunkSize cur with
    | 0 => true
    | 1 => false
    | nxt => directMacro a isPlus x₀ allowed chunkSize blocks (nxt - 2)

/-- Balanced binary-tree conjunction over `2 ^ depth` indices `[base .. base + 2^depth)`. -/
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

/-- Tree-structured checker covering `2 ^ d` consecutive odd numbers starting at `start`. -/
def checkOddTree (a : ℕ) (isPlus : Bool) (chunkSize blocks : ℕ) (allowed : List ℕ)
    (d start : ℕ) : Bool :=
  allTree (fun i =>
    let x₀ := start + 2 * i
    directMacro a isPlus x₀ allowed chunkSize blocks (syrStepFast a isPlus x₀)) d 0

theorem checkOddTree_sound {a chunkSize blocks d start : ℕ} {isPlus : Bool} {allowed : List ℕ}
    (hodd : start % 2 = 1)
    (hchk : checkOddTree a isPlus chunkSize blocks allowed d start = true) :
    ∀ x₀ : ℕ, start ≤ x₀ → x₀ % 2 = 1 → x₀ < start + 2 * 2 ^ d →
      directMacro a isPlus x₀ allowed chunkSize blocks (syrStepFast a isPlus x₀) = true := by
  intro x₀ hge hx_odd hx_lt
  let i := (x₀ - start) / 2
  have hi_lt : i < 2 ^ d := by omega
  have hx_eq : start + 2 * i = x₀ := by omega
  have h := allTree_sound _ d 0 hchk i hi_lt
  simpa [Nat.zero_add, hx_eq] using h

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
    intro idx hidx1 hik
    unfold directChunk
    rcases eq_or_lt_of_le hik with hik_eq | hlt_k
    · have hxk : xSeqAny c idx = x₀ := by
        rw [hik_eq]; dsimp [xSeqAny, x₀]; congr 1; ext; exact Nat.mod_self k
      have hnotc : allowed.contains x₀ = false := by
        simpa [List.contains_eq_mem] using hnot
      have hlt_k1 : k < idx + (steps + 1) := by omega
      simp only [hxk, beq_self_eq_true, ↓reduceIte, hnotc, Bool.false_eq_true, hlt_k1]
    · have hidx0 : idx ≠ 0 := by omega
      have hlt_x : x₀ < xSeqAny c idx := by
        dsimp [xSeqAny, x₀]
        have hmod : idx % k = idx := Nat.mod_eq_of_lt hlt_k
        exact hmin ⟨idx % k, Nat.mod_lt _ c.hk⟩ (by simpa [hmod] using hidx0)
      have hne : (xSeqAny c idx == x₀) = false := by simp [Nat.ne_of_gt hlt_x]
      have hnotlt : ¬ (xSeqAny c idx < x₀) := by omega
      rw [hne]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnotlt)]
      have hstep1 : syrStepFast a (decide (b = 1)) (xSeqAny c idx) = xSeqAny c (idx + 1) := by
        have hiter : (syrStepFast a (decide (b = 1)))^[idx + 1] x₀ =
            syrStepFast a (decide (b = 1)) ((syrStepFast a (decide (b = 1)))^[idx] x₀) :=
          Function.iterate_succ_apply' _ _ _
        rw [← hcur idx, ← hiter, hcur (idx + 1)]
      rw [hstep1, ih (idx + 1) (by omega) (by omega)]
      have hsum : (idx + 1) + steps = idx + (steps + 1) := by omega
      rw [hsum]

private lemma directMacro_sound {a k chunkSize blocks : ℕ} {b : ℤ} {allowed : List ℕ}
    (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1)
    (_hc1 : 1 ≤ chunkSize) (hk1 : 1 ≤ k) (hk2 : k ≤ chunkSize * blocks)
    (c : SyrOddCycleAny a b k)
    (hmin : ∀ r : Fin k, r.1 ≠ 0 → c.x ⟨0, c.hk⟩ < c.x r) :
    directMacro a (decide (b = 1)) (c.x ⟨0, c.hk⟩) allowed chunkSize blocks
      (syrStepFast a (decide (b = 1)) (c.x ⟨0, c.hk⟩)) = true →
    c.x ⟨0, c.hk⟩ ∈ allowed := by
  let x₀ := c.x ⟨0, c.hk⟩
  have hs1 : syrStepFast a (decide (b = 1)) x₀ = xSeqAny c 1 := by
    have hstep := syrOddCycleAny_step_syrStepFast ha hb c ⟨0, c.hk⟩
    have hnx : nextIdx c.hk ⟨0, c.hk⟩ = ⟨1 % k, Nat.mod_lt _ c.hk⟩ := by
      ext; rfl
    dsimp [xSeqAny]; rw [← hnx]; exact hstep
  intro hok
  by_contra hnot
  have hwalk : ∀ bl idx : ℕ, 1 ≤ idx → idx ≤ k → k < idx + chunkSize * bl →
      directMacro a (decide (b = 1)) x₀ allowed chunkSize bl (xSeqAny c idx) = false := by
    intro bl
    induction bl with
    | zero => intro idx _ _ hlt; omega
    | succ bl ih =>
      intro idx hidx1 hik hlt
      unfold directMacro
      have hres := directChunk_of_not_mem ha hb c hmin hnot chunkSize idx hidx1 hik
      rw [hres]
      by_cases hhit : k < idx + chunkSize
      · simp [hhit]
      · simp only [hhit, ↓reduceIte]
        have hidx2 : idx + chunkSize ≤ k := by omega
        have hlt2 : k < (idx + chunkSize) + chunkSize * bl := by
          rw [Nat.mul_succ] at hlt; omega
        have hrec := ih (idx + chunkSize) (by omega) hidx2 hlt2
        simpa [Nat.add_sub_cancel] using hrec
  have hk_lt : k < 1 + chunkSize * blocks := by omega
  have hfalse := hwalk blocks 1 (le_refl 1) hk1 hk_lt
  rw [hs1] at hok
  rw [hok] at hfalse
  exact absurd hfalse (by decide)

/-- Universal band direct-return elimination lemma: for ANY `k` whose `checkBminAt a _ B k = true`
and ANY odd partition covering `[1..B)` via `[1..lo)` (`allowedLo`) and `[lo..B)` (`allowedHi`),
every `c : SyrOddCycleAny a b k` has its unique minimum in `allowedLo` or `allowedHi`. -/
theorem syrOddCycleAny_min_band_complete {a k chunkSize blocksLo blocksHi lo B : ℕ}
    {b : ℤ} {allowedLo allowedHi : List ℕ}
    (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1) (hB : 1 ≤ B) (hk1 : 1 ≤ k)
    (hc1 : 1 ≤ chunkSize) (hk_lo : k ≤ chunkSize * blocksLo) (hk_hi : k ≤ chunkSize * blocksHi)
    (hbmin : checkBminAt a (decide (b = 1)) B k = true)
    (hcov_lo : ∀ x₀ : ℕ, 1 ≤ x₀ → x₀ % 2 = 1 → x₀ < lo →
      directMacro a (decide (b = 1)) x₀ allowedLo chunkSize blocksLo
        (syrStepFast a (decide (b = 1)) x₀) = true)
    (hcov_hi : ∀ x₀ : ℕ, lo ≤ x₀ → x₀ % 2 = 1 → x₀ < B →
      directMacro a (decide (b = 1)) x₀ allowedHi chunkSize blocksHi
        (syrStepFast a (decide (b = 1)) x₀) = true)
    (c : SyrOddCycleAny a b k) :
    ∃ i₀ : Fin k, (∀ j : Fin k, c.x i₀ ≤ c.x j) ∧
      (c.x i₀ ∈ allowedLo ∨ (lo ≤ c.x i₀ ∧ c.x i₀ ∈ allowedHi)) := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, c.hk⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi0_min⟩ := Finset.exists_min_image Finset.univ c.x hne
  have hi0_all : ∀ j : Fin k, c.x i₀ ≤ c.x j := fun j => hi0_min j (Finset.mem_univ j)
  obtain ⟨i_lt, hi_lt⟩ := syrOddCycleAny_min_lt_at ha hb hB hk1 hbmin c
  have hx0_lt_B : c.x i₀ < B := lt_of_le_of_lt (hi0_all i_lt) hi_lt
  have hx0_odd : c.x i₀ % 2 = 1 := c.hx_odd i₀
  have hx0_ge1 : 1 ≤ c.x i₀ := c.hx_pos i₀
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
  have hx0_eq : c'.x ⟨0, c.hk⟩ = c.x i₀ := by
    dsimp [c', x']; rw [shiftIdx_zero]
  have hmin_lt : ∀ r : Fin k, r.1 ≠ 0 → c'.x ⟨0, c.hk⟩ < c'.x r := by
    intro r hr0
    have h0r : (⟨0, c.hk⟩ : Fin k) ≠ r := fun h => hr0 (congrArg Fin.val h).symm
    have hne_x : c'.x ⟨0, c.hk⟩ ≠ c'.x r := fun h => h0r (c'.hx_inj h)
    have hle : c'.x ⟨0, c.hk⟩ ≤ c'.x r := by rw [hx0_eq]; exact hi0_all _
    omega
  by_cases hlt_lo : c.x i₀ < lo
  · have hok := hcov_lo (c.x i₀) hx0_ge1 hx0_odd hlt_lo
    rw [← hx0_eq] at hok
    have hmem := directMacro_sound ha hb hc1 hk1 hk_lo c' hmin_lt hok
    rw [hx0_eq] at hmem
    exact ⟨i₀, hi0_all, Or.inl hmem⟩
  · have hge_lo : lo ≤ c.x i₀ := by omega
    have hok := hcov_hi (c.x i₀) hge_lo hx0_odd hx0_lt_B
    rw [← hx0_eq] at hok
    have hmem := directMacro_sound ha hb hc1 hk1 hk_hi c' hmin_lt hok
    rw [hx0_eq] at hmem
    exact ⟨i₀, hi0_all, Or.inr ⟨hge_lo, hmem⟩⟩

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
      have hcontr : (syrStepFast a (decide (b = 1)))^[k] (c.x i₀) = c.x i₀ := by
        rw [horb k, h0]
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

/-- Exact bridge from any minimal-period `AxbMCycle a b m` to `SyrOddCycleAny a b C.K`. -/
noncomputable def axbMCycle_to_syrOddCycleAny_of_minPeriod {a m : ℕ} {b : ℤ}
    (ha : 3 ≤ a) (ha_odd : a % 2 = 1) (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle a b m)
    (hmin : ∀ t : ℕ, 0 < t → t < C.S → compIterPM a b t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) :
    SyrOddCycleAny a b C.K := by
  let t₀ : ℕ := C.t ⟨0, C.hm⟩
  let g : ℕ → ℕ := fun t => compIterPM a b t t₀
  have hg_pos : ∀ t : ℕ, 1 ≤ g t := compIterPM_pos_of_pos ha hb (C.ht_pos _)
  have hg_S : g C.S = t₀ := C.compIterPM_S ⟨0, C.hm⟩
  have hg_inj : ∀ t₁ t₂ : ℕ, t₁ < C.S → t₂ < C.S → g t₁ = g t₂ → t₁ = t₂ := by
    intro t₁ t₂ ht₁ ht₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with h12 | h21
    · let d := t₂ - t₁
      have hd1 : 0 < d := by omega
      have hd2 : d < C.S := by omega
      have hsub : g (t₁ + d) = g t₁ := by simpa [d, Nat.add_sub_cancel' (le_of_lt h12)] using heq.symm
      have hcs : C.S = t₁ + (C.S - t₁) := by omega
      have hadv : g C.S = compIterPM a b (C.S - t₁) (g t₁) := by
        dsimp [g]; conv_lhs => rw [hcs, compIterPM_add]
      have hadv2 : g (C.S + d) = compIterPM a b (C.S - t₁) (g (t₁ + d)) := by
        have hsum : C.S + d = t₁ + d + (C.S - t₁) := by omega
        dsimp [g]; rw [hsum, compIterPM_add]
      rw [hsub, ← hadv, hg_S] at hadv2
      have hadv3 : g (C.S + d) = g d := by
        dsimp [g]; rw [compIterPM_add, show compIterPM a b C.S t₀ = t₀ from hg_S]
      exact hmin d hd1 hd2 (by change g d = t₀; rw [← hadv3, hadv2])
    · let d := t₁ - t₂
      have hd1 : 0 < d := by omega
      have hd2 : d < C.S := by omega
      have hsub : g (t₂ + d) = g t₂ := by simpa [d, Nat.add_sub_cancel' (le_of_lt h21)] using heq
      have hcs : C.S = t₂ + (C.S - t₂) := by omega
      have hadv : g C.S = compIterPM a b (C.S - t₂) (g t₂) := by
        dsimp [g]; conv_lhs => rw [hcs, compIterPM_add]
      have hadv2 : g (C.S + d) = compIterPM a b (C.S - t₂) (g (t₂ + d)) := by
        have hsum : C.S + d = t₂ + d + (C.S - t₂) := by omega
        dsimp [g]; rw [hsum, compIterPM_add]
      rw [hsub, ← hadv, hg_S] at hadv2
      have hadv3 : g (C.S + d) = g d := by
        dsimp [g]; rw [compIterPM_add, show compIterPM a b C.S t₀ = t₀ from hg_S]
      exact hmin d hd1 hd2 (by change g d = t₀; rw [← hadv3, hadv2])
  let p : ℕ → Bool := fun t => decide (g t % 2 = 1)
  let bPref : ℕ → ℕ := fun n => ∑ j ∈ Finset.range n,
    (C.k ⟨j % m, Nat.mod_lt _ C.hm⟩ + C.l ⟨j % m, Nat.mod_lt _ C.hm⟩)
  let kPref : ℕ → ℕ := fun n => ∑ j ∈ Finset.range n, C.k ⟨j % m, Nat.mod_lt _ C.hm⟩
  have hbPref_g : ∀ n : ℕ, g (bPref n) = C.t ⟨n % m, Nat.mod_lt _ C.hm⟩ := by
    intro n
    have hb_shift : bPref n = ∑ j ∈ Finset.range n,
        (C.k (shiftIdx C.hm ⟨0, C.hm⟩ j) + C.l (shiftIdx C.hm ⟨0, C.hm⟩ j)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsj : shiftIdx C.hm ⟨0, C.hm⟩ j = ⟨j % m, Nat.mod_lt _ C.hm⟩ := by
        apply Fin.ext; dsimp [shiftIdx]; rw [Nat.zero_add]
      rw [hsj]
    have hsn : shiftIdx C.hm ⟨0, C.hm⟩ n = ⟨n % m, Nat.mod_lt _ C.hm⟩ := by
      apply Fin.ext; dsimp [shiftIdx]; rw [Nat.zero_add]
    dsimp [g, t₀]
    rw [hb_shift, C.compIterPM_blocks ⟨0, C.hm⟩ n, hsn]
  have hpref_len : ∀ n : ℕ, ((List.range (bPref n)).filter p).length = kPref n := by
    intro n
    induction n with
    | zero => simp [bPref, kPref]
    | succ n ih =>
      let idx : Fin m := ⟨n % m, Nat.mod_lt _ C.hm⟩
      have hb_succ : bPref (n + 1) = bPref n + (C.k idx + C.l idx) := Finset.sum_range_succ _ _
      have hk_succ : kPref (n + 1) = kPref n + C.k idx := Finset.sum_range_succ _ _
      rw [hb_succ, hk_succ, length_filter_range_add p (bPref n) (C.k idx + C.l idx), ih]
      congr 1
      have hsplit := length_filter_range_add (fun j => p (bPref n + j)) (C.k idx) (C.l idx)
      have h1 : ((List.range (C.k idx)).filter (fun j => p (bPref n + j))).length = C.k idx := by
        refine length_filter_range_all_true _ (C.k idx) fun j hj => ?_
        have hgj : g (bPref n + j) = compIterPM a b j (C.t idx) := by
          dsimp [g]; rw [compIterPM_add, show compIterPM a b (bPref n) t₀ = C.t idx from hbPref_g n]
        simp only [p, hgj, decide_eq_true_eq]
        exact C.hodd idx j hj
      have h2 : ((List.range (C.l idx)).filter (fun r => p (bPref n + (C.k idx + r)))).length = 0 := by
        refine length_filter_range_all_false _ (C.l idx) fun r hr => ?_
        have hgj : g (bPref n + (C.k idx + r)) = compIterPM a b (C.k idx + r) (C.t idx) := by
          dsimp [g]; rw [compIterPM_add, show compIterPM a b (bPref n) t₀ = C.t idx from hbPref_g n]
        have hev : compIterPM a b (C.k idx + r) (C.t idx) % 2 = 0 :=
          C.heven idx (C.k idx + r) (Nat.le_add_right _ _) (by omega)
        simp only [p, hgj, hev, decide_eq_false_iff_not]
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
  let oddList : List ℕ := (List.range C.S).filter p
  have hlen : oddList.length = C.K := by
    have h := hpref_len m
    rwa [hbPref_m, hkPref_m] at h
  have hsorted : oddList.Pairwise (· < ·) := (List.pairwise_lt_range).filter p
  let pos : Fin C.K → ℕ := fun i => oddList[i.1]'(by omega)
  have hpos_mem : ∀ i : Fin C.K, pos i ∈ oddList := fun i => List.getElem_mem _
  have hpos_ltS : ∀ i : Fin C.K, pos i < C.S := fun i =>
    List.mem_range.mp (List.mem_filter.mp (hpos_mem i)).1
  have hpos_odd : ∀ i : Fin C.K, g (pos i) % 2 = 1 := fun i => by
    have hp : p (pos i) = true := (List.mem_filter.mp (hpos_mem i)).2
    simpa [p] using hp
  have hpos_mono : ∀ {i j : Fin C.K}, i < j → pos i < pos j := by
    intro i j hij
    exact (List.pairwise_iff_getElem.mp hsorted) i.1 j.1 (by omega) (by omega) hij
  have hmem_pos : ∀ t : ℕ, t ∈ oddList → ∃ j : Fin C.K, pos j = t := by
    intro t ht
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp ht
    exact ⟨⟨idx, by omega⟩, hget⟩
  have hS_ge1 : 1 ≤ C.S := le_trans C.K_pos (by unfold AxbMCycle.S; omega)
  have h0_mem : (0 : ℕ) ∈ oddList := by
    rw [List.mem_filter]
    refine ⟨List.mem_range.mpr hS_ge1, ?_⟩
    simp only [p, g, compIterPM_zero, t₀]
    exact decide_eq_true (C.ht_odd ⟨0, C.hm⟩)
  have hpos0 : pos ⟨0, C.K_pos⟩ = 0 := by
    obtain ⟨j₀, hj₀⟩ := hmem_pos 0 h0_mem
    by_cases hj : j₀.1 = 0
    · have hj_eq : j₀ = ⟨0, C.K_pos⟩ := Fin.ext hj
      rwa [hj_eq] at hj₀
    · have hlt : pos ⟨0, C.K_pos⟩ < pos j₀ := hpos_mono (by change 0 < j₀.1; omega)
      omega
  let nextPos : Fin C.K → ℕ := fun i =>
    if h : i.1 + 1 < C.K then pos ⟨i.1 + 1, h⟩ else C.S
  have hnextPos_gt : ∀ i : Fin C.K, pos i < nextPos i := by
    intro i; dsimp [nextPos]
    split_ifs with hi
    · exact hpos_mono (by change i.1 < i.1 + 1; omega)
    · exact hpos_ltS i
  have hnextPos_leS : ∀ i : Fin C.K, nextPos i ≤ C.S := by
    intro i; dsimp [nextPos]
    split_ifs with hi
    · exact le_of_lt (hpos_ltS _)
    · exact le_refl C.S
  have hmid_even : ∀ i : Fin C.K, ∀ t : ℕ, pos i < t → t < nextPos i → g t % 2 = 0 := by
    intro i t ht1 ht2
    by_contra hne
    have hmod1 : g t % 2 = 1 := by omega
    have ht_mem : t ∈ oddList := by
      rw [List.mem_filter]
      exact ⟨List.mem_range.mpr (lt_of_lt_of_le ht2 (hnextPos_leS i)), by simpa [p] using hmod1⟩
    obtain ⟨j, rfl⟩ := hmem_pos t ht_mem
    have hij : i < j := by
      by_contra hle
      have hji : j ≤ i := le_of_not_gt hle
      rcases eq_or_lt_of_le hji with rfl | hlt_ji
      · omega
      · exact absurd (hpos_mono hlt_ji) (by omega)
    dsimp [nextPos] at ht2
    split_ifs at ht2 with hi
    · have hle_nxt : (⟨i.1 + 1, hi⟩ : Fin C.K) ≤ j := by change i.1 + 1 ≤ j.1; exact hij
      rcases eq_or_lt_of_le hle_nxt with heq | hlt
      · rw [heq] at ht2; omega
      · exact absurd (hpos_mono hlt) (by omega)
    · have hj_lt : j.1 < C.K := j.2
      have : i.1 < j.1 := hij
      omega
  have hg_nextPos : ∀ i : Fin C.K, g (nextPos i) = g (pos (nextIdx C.K_pos i)) := by
    intro i; dsimp [nextPos]
    split_ifs with hi
    · exact congrArg (fun idx => g (pos idx)) (Fin.ext (Nat.mod_eq_of_lt hi).symm)
    · have hi_eq : i.1 + 1 = C.K := by have := i.2; omega
      have hnxt0 : nextIdx C.K_pos i = ⟨0, C.K_pos⟩ := by
        ext; dsimp [nextIdx]; rw [hi_eq, Nat.mod_self]
      rw [hnxt0, hpos0, hg_S]
      rfl
  exact
    { hk := C.K_pos
      x := fun i => g (pos i)
      v := fun i => nextPos i - pos i
      hx_pos := fun i => hg_pos (pos i)
      hx_odd := hpos_odd
      hx_inj := fun i j heq => by
        have hpeq : pos i = pos j := hg_inj (pos i) (pos j) (hpos_ltS i) (hpos_ltS j) heq
        by_contra hne
        rcases lt_or_gt_of_ne hne with hij | hji
        · exact absurd (hpos_mono hij) (by omega)
        · exact absurd (hpos_mono hji) (by omega)
      hv_pos := fun i => by have := hnextPos_gt i; omega
      hstep := fun i => by
        let d := nextPos i - pos i
        have hd1 : 1 ≤ d := by have := hnextPos_gt i; omega
        have hodd_step := compStepPM_odd_int ha_odd (hpos_odd i) hb
        have hsucc : compStepPM a b (g (pos i)) = g (pos i + 1) := by
          dsimp [g]; rw [compIterPM_succ]
        rw [hsucc] at hodd_step
        have heven_run : ∀ j < d - 1, compIterPM a b j (g (pos i + 1)) % 2 = 0 := by
          intro j hj
          have hsh : compIterPM a b j (g (pos i + 1)) = g (pos i + 1 + j) := by
            dsimp [g]; rw [← compIterPM_add, Nat.add_comm (pos i + 1) j]
          rw [hsh]
          exact hmid_even i (pos i + 1 + j) (by omega) (by omega)
        have hmul := compIterPM_pow2_mul (d - 1) (g (pos i + 1)) (hg_pos _) heven_run
        have hend : compIterPM a b (d - 1) (g (pos i + 1)) = g (nextPos i) := by
          dsimp [g]; rw [← compIterPM_add]; congr 1; omega
        rw [hend, hg_nextPos i] at hmul
        have hv_pow : 2 ^ d * g (pos (nextIdx C.K_pos i)) = 2 * g (pos i + 1) := by
          obtain ⟨d', hd'⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
          have hd_sub : d - 1 = d' := by omega
          rw [hd', pow_succ', mul_assoc, ← hd_sub, hmul]
        have hz : ((2 ^ d * g (pos (nextIdx C.K_pos i)) : ℕ) : ℤ) = 2 * (g (pos i + 1) : ℤ) := by
          exact_mod_cast hv_pow
        change (a : ℤ) * (g (pos i) : ℤ) + b = ((2 ^ d * g (pos (nextIdx C.K_pos i)) : ℕ) : ℤ)
        linarith only [hodd_step, hz] }

/-- Exact bridge from any `IsPrimitiveOneCyclePM a b k S x₀` to `SyrOddCycleAny a b k`. -/
noncomputable def isPrimitiveOneCyclePM_to_syrOddCycleAny {a k S x₀ : ℕ} {b : ℤ}
    (ha : 3 ≤ a) (ha_odd : a % 2 = 1) (hb : b = 1 ∨ b = -1)
    (hc : IsPrimitiveOneCyclePM a b k S x₀) : SyrOddCycleAny a b k := by
  by_cases hlt : k < S
  · let C : AxbMCycle a b 1 :=
      { hm := le_refl 1
        t := fun _ => x₀
        k := fun _ => k
        l := fun _ => S - k
        ht_pos := fun _ => hc.1.2.2.1
        ht_odd := fun _ => by simpa [compIterPM_zero] using hc.1.2.2.2.1 0 hc.1.1
        hk_pos := fun _ => hc.1.1
        hl_pos := fun _ => by omega
        hodd := fun _ j hj => hc.1.2.2.2.1 j hj
        heven := fun _ j h1 h2 => hc.1.2.2.2.2.1 j h1 (by omega)
        hclose := fun _ => by
          rw [show k + (S - k) = S from by omega]; exact hc.1.2.2.2.2.2 }
    have hK : C.K = k := by simp [C, AxbMCycle.K]
    have hS : C.S = S := by simp [C, AxbMCycle.S, AxbMCycle.K, AxbMCycle.L]; omega
    have hmin' : ∀ t, 0 < t → t < C.S → compIterPM a b t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩ := by
      intro t ht1 ht2; rw [hS] at ht2; exact hc.2 t ht1 ht2
    exact hK ▸ axbMCycle_to_syrOddCycleAny_of_minPeriod ha ha_odd hb C hmin'
  · have hk_eq_S : k = S := by have := hc.1.2.1; omega
    let g : ℕ → ℕ := fun i => compIterPM a b i x₀
    have hg_pos : ∀ i : ℕ, 1 ≤ g i := compIterPM_pos_of_pos ha hb hc.1.2.2.1
    exact
      { hk := hc.1.1
        x := fun i => g i.1
        v := fun _ => 1
        hx_pos := fun i => hg_pos i.1
        hx_odd := fun i => hc.1.2.2.2.1 i.1 i.2
        hx_inj := fun i j heq => by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hij | hji
          · let d := j.1 - i.1
            have hd1 : 0 < d := by omega
            have hd2 : d < S := by omega
            have hsub : g (i.1 + d) = g i.1 := by simpa [d, Nat.add_sub_cancel' (le_of_lt hij)] using heq.symm
            have hadv : g S = compIterPM a b (S - i.1) (g i.1) := by
              have hS : S = i.1 + (S - i.1) := by omega
              dsimp [g]; conv_lhs => rw [hS, compIterPM_add]
            have hadv2 : g (S + d) = compIterPM a b (S - i.1) (g (i.1 + d)) := by
              have hsum : S + d = i.1 + d + (S - i.1) := by omega
              dsimp [g]; rw [hsum, compIterPM_add]
            rw [hsub, ← hadv] at hadv2
            dsimp [g] at hadv2
            rw [hc.1.2.2.2.2.2] at hadv2
            have hadv3 : g (S + d) = g d := by
              dsimp [g]; rw [compIterPM_add, hc.1.2.2.2.2.2]
            exact hc.2 d hd1 hd2 (by change g d = x₀; rw [← hadv3]; exact hadv2)
          · let d := i.1 - j.1
            have hd1 : 0 < d := by omega
            have hd2 : d < S := by omega
            have hsub : g (j.1 + d) = g j.1 := by simpa [d, Nat.add_sub_cancel' (le_of_lt hji)] using heq
            have hadv : g S = compIterPM a b (S - j.1) (g j.1) := by
              have hS : S = j.1 + (S - j.1) := by omega
              dsimp [g]; conv_lhs => rw [hS, compIterPM_add]
            have hadv2 : g (S + d) = compIterPM a b (S - j.1) (g (j.1 + d)) := by
              have hsum : S + d = j.1 + d + (S - j.1) := by omega
              dsimp [g]; rw [hsum, compIterPM_add]
            rw [hsub, ← hadv] at hadv2
            dsimp [g] at hadv2
            rw [hc.1.2.2.2.2.2] at hadv2
            have hadv3 : g (S + d) = g d := by
              dsimp [g]; rw [compIterPM_add, hc.1.2.2.2.2.2]
            exact hc.2 d hd1 hd2 (by change g d = x₀; rw [← hadv3]; exact hadv2)
        hv_pos := fun _ => le_refl 1
        hstep := fun i => by
          have hodd_i := hc.1.2.2.2.1 i.1 i.2
          have hstep_i := compStepPM_odd_int ha_odd hodd_i hb
          have hnxt_eq : g ((nextIdx hc.1.1 i).1) = compStepPM a b (g i.1) := by
            dsimp [nextIdx]
            by_cases hi : i.1 + 1 < k
            · rw [Nat.mod_eq_of_lt hi]; dsimp [g]; rw [compIterPM_succ]
            · have hi_eq : i.1 + 1 = S := by omega
              rw [show (i.1 + 1) % k = 0 by rw [hi_eq, hk_eq_S, Nat.mod_self]]
              have hback : compStepPM a b (g i.1) = x₀ := by
                dsimp [g]; rw [← compIterPM_succ, hi_eq]; exact hc.1.2.2.2.2.2
              rw [hback]; dsimp [g]; exact compIterPM_zero a b x₀
          rw [pow_one, hnxt_eq]
          exact hstep_i.symm }

end DirectReturnEngine

/-!
## §1. Unbounded `3`-Odd-Step (`C.K = 3`) Classification Across `1,000` Sign-Cases `a ∈ [3..1,001]` (`[DW4]`)
-/

section UnboundedThreeOddStepThousand

open FiveAndSevenXOneTwoAndThreeCycles

/-- Bounded minimal-`B` search for `k = 3` (`max B_min = 26 ≤ 30` across `3 ≤ a ≤ 1001`). -/
def findBmin3 (a : ℕ) (isPlus : Bool) (p2 : ℕ) : ℕ → ℕ → ℕ
  | 0, b => b
  | fuel + 1, b =>
    let ok := if isPlus then (a * b + 1) ^ 3 < p2 * b ^ 3 else p2 * b ^ 3 < (a * b - 1) ^ 3
    if ok then b else findBmin3 a isPlus p2 fuel (b + 1)

/-- `3`-step direct-return predicate for minimal odd seed `x₀ < B`. -/
def direct3CandidateOk (a : ℕ) (isPlus : Bool) (x₀ : ℕ) : Bool :=
  let s1 := syrStepFast a isPlus x₀
  let s2 := syrStepFast a isPlus s1
  let s3 := syrStepFast a isPlus s2
  if s1 ≤ x₀ then true
  else if s2 ≤ x₀ then true
  else if s3 != x₀ then true
  else (a == 5 && isPlus && (x₀ == 13 || x₀ == 17))

def checkDirect3Odds (a : ℕ) (isPlus : Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | rem + 1, x₀ => direct3CandidateOk a isPlus x₀ && checkDirect3Odds a isPlus rem (x₀ + 2)

private lemma checkDirect3Odds_sound {a : ℕ} {isPlus : Bool} :
    ∀ rem base : ℕ, base % 2 = 1 →
      checkDirect3Odds a isPlus rem base = true →
      ∀ x₀ : ℕ, base ≤ x₀ → x₀ % 2 = 1 → x₀ < base + 2 * rem →
        direct3CandidateOk a isPlus x₀ = true := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ hlt; omega
  | succ rem ih =>
    intro base hbodd hchk x₀ hge hxodd hlt
    unfold checkDirect3Odds at hchk
    simp only [Bool.and_eq_true] at hchk
    by_cases hbase : x₀ = base
    · subst hbase; exact hchk.1
    · exact ih (base + 2) (by omega) hchk.2 x₀ (by omega) hxodd (by omega)

/-- Automated single-sign `k = 3` unbounded `ℕ` verifier. -/
def checkThreeOddSign (a : ℕ) (isPlus : Bool) : Bool :=
  let res := ceilLog2PairAux (a ^ 3) (a ^ 3 + 1) 0 1
  let p2 := if isPlus then res.2 else res.2 / 2
  let B := findBmin3 a isPlus p2 30 1
  checkBminAt a isPlus B 3 && decide (1 ≤ B) && checkDirect3Odds a isPlus (B / 2) 1

theorem checkThreeOddSign_sound {a : ℕ} {b : ℤ}
    (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1)
    (hchk : checkThreeOddSign a (decide (b = 1)) = true)
    (c : SyrOddCycleAny a b 3) :
    a = 5 ∧ b = 1 ∧ ∃ i₀ : Fin 3, (c.x i₀ = 13 ∨ c.x i₀ = 17) := by
  unfold checkThreeOddSign at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hbmin, hB1⟩, hodds⟩
  have hne : (Finset.univ : Finset (Fin 3)).Nonempty := ⟨⟨0, c.hk⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi0_min⟩ := Finset.exists_min_image Finset.univ c.x hne
  have hi0_all : ∀ j : Fin 3, c.x i₀ ≤ c.x j := fun j => hi0_min j (Finset.mem_univ j)
  obtain ⟨i_lt, hi_lt⟩ := syrOddCycleAny_min_lt_at ha hb hB1 (by decide) hbmin c
  have hx0_lt_B : c.x i₀ < findBmin3 a (decide (b = 1)) _ 30 1 := lt_of_le_of_lt (hi0_all i_lt) hi_lt
  have hcand := checkDirect3Odds_sound _ 1 (by decide) hodds (c.x i₀)
    (c.hx_pos i₀) (c.hx_odd i₀) (by omega)
  let i₁ := nextIdx c.hk i₀
  let i₂ := nextIdx c.hk i₁
  have hne1 : i₁ ≠ i₀ := by
    intro h
    have hval := congrArg Fin.val h
    dsimp [i₁, nextIdx] at hval
    have hi0 : i₀.1 < 3 := i₀.2
    omega
  have hne2 : i₂ ≠ i₀ := by
    intro h
    have hval := congrArg Fin.val h
    dsimp [i₂, i₁, nextIdx] at hval
    have hi0 : i₀.1 < 3 := i₀.2
    omega
  have hi3 : nextIdx c.hk i₂ = i₀ := by
    ext; dsimp [i₂, i₁, nextIdx]; have hi0 : i₀.1 < 3 := i₀.2; omega
  have hs1 : syrStepFast a (decide (b = 1)) (c.x i₀) = c.x i₁ :=
    syrOddCycleAny_step_syrStepFast ha hb c i₀
  have hs2 : syrStepFast a (decide (b = 1)) (c.x i₁) = c.x i₂ :=
    syrOddCycleAny_step_syrStepFast ha hb c i₁
  have hs3 : syrStepFast a (decide (b = 1)) (c.x i₂) = c.x i₀ := by
    rw [← hi3]; exact syrOddCycleAny_step_syrStepFast ha hb c i₂
  have hlt1 : c.x i₀ < c.x i₁ := by
    have hneq : c.x i₀ ≠ c.x i₁ := fun he => hne1 (c.hx_inj he).symm
    have hle := hi0_all i₁
    omega
  have hlt2 : c.x i₀ < c.x i₂ := by
    have hneq : c.x i₀ ≠ c.x i₂ := fun he => hne2 (c.hx_inj he).symm
    have hle := hi0_all i₂
    omega
  unfold direct3CandidateOk at hcand
  dsimp only at hcand
  rw [hs1, hs2, hs3] at hcand
  have hnot1 : ¬ (c.x i₁ ≤ c.x i₀) := by omega
  have hnot2 : ¬ (c.x i₂ ≤ c.x i₀) := by omega
  have hne3 : (c.x i₀ != c.x i₀) = false := by simp
  simp only [hnot1, ↓reduceIte, hnot2, hne3, Bool.false_eq_true,
    Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcand
  rcases hcand with ⟨⟨ha5, hbp⟩, hx13_17⟩
  have hb1 : b = 1 := by
    rcases hb with rfl | rfl
    · rfl
    · simp at hbp
  exact ⟨ha5, hb1, i₀, hx13_17⟩

/-- **Certification 1 (`Unbounded 3-Odd-Step [3..1,001]`, `1,000` Sign-Cases, ZERO Baker / Rhin / PNT, `[DW4]`)**:
across ALL `500` odd moduli `3 ≤ a ≤ 1,001` and BOTH signs `b ∈ {1, -1}` (`1,000` sign-cases!):
- if `a = 5 ∧ b = 1`: ONLY `{13, 33, 83}` and `{17, 43, 27}`;
- for ALL OTHER `999` sign-cases: `SyrOddCycleAny a b 3 → False`! -/
theorem unbounded_three_odd_step_3_to_1001_complete :
    (∀ a : ℕ, 3 ≤ a → a ≤ 1001 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ c : SyrOddCycleAny a b 3,
        a = 5 ∧ b = 1 ∧
        ((∃ i₀, c.x i₀ = 13 ∧ c.x (nextIdx c.hk i₀) = 33 ∧
            c.x (nextIdx c.hk (nextIdx c.hk i₀)) = 83) ∨
         (∃ i₀, c.x i₀ = 17 ∧ c.x (nextIdx c.hk i₀) = 43 ∧
            c.x (nextIdx c.hk (nextIdx c.hk i₀)) = 27))) ∧
    (∀ a : ℕ, 3 ≤ a → a ≤ 1001 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ¬ (a = 5 ∧ b = 1) → SyrOddCycleAny a b 3 → False) := by
  let P : ℕ → Bool := fun j =>
    let a := 2 * j + 3
    if a ≤ 1001 then checkThreeOddSign a true && checkThreeOddSign a false else true
  have t0 : allTree P 6 0 = true := by decide
  have t1 : allTree P 6 64 = true := by decide
  have t2 : allTree P 6 128 = true := by decide
  have t3 : allTree P 6 192 = true := by decide
  have t4 : allTree P 6 256 = true := by decide
  have t5 : allTree P 6 320 = true := by decide
  have t6 : allTree P 6 384 = true := by decide
  have t7 : allTree P 6 448 = true := by decide
  have hall : ∀ j < 512, P j = true := by
    intro j hj
    have hsplit : j < 64 ∨ (64 ≤ j ∧ j < 128) ∨ (128 ≤ j ∧ j < 192) ∨ (192 ≤ j ∧ j < 256) ∨
        (256 ≤ j ∧ j < 320) ∨ (320 ≤ j ∧ j < 384) ∨ (384 ≤ j ∧ j < 448) ∨ (448 ≤ j ∧ j < 512) := by
      omega
    rcases hsplit with h | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
    · simpa using allTree_sound P 6 0 t0 j h
    · have := allTree_sound P 6 64 t1 (j - 64) (by omega); rwa [show 64 + (j - 64) = j by omega] at this
    · have := allTree_sound P 6 128 t2 (j - 128) (by omega); rwa [show 128 + (j - 128) = j by omega] at this
    · have := allTree_sound P 6 192 t3 (j - 192) (by omega); rwa [show 192 + (j - 192) = j by omega] at this
    · have := allTree_sound P 6 256 t4 (j - 256) (by omega); rwa [show 256 + (j - 256) = j by omega] at this
    · have := allTree_sound P 6 320 t5 (j - 320) (by omega); rwa [show 320 + (j - 320) = j by omega] at this
    · have := allTree_sound P 6 384 t6 (j - 384) (by omega); rwa [show 384 + (j - 384) = j by omega] at this
    · have := allTree_sound P 6 448 t7 (j - 448) (by omega); rwa [show 448 + (j - 448) = j by omega] at this
  have h13 : syrStepFast 5 true 13 = 33 ∧ (syrStepFast 5 true)^[2] 13 = 83 ∧
      (syrStepFast 5 true)^[3] 13 = 13 := by decide
  have h17 : syrStepFast 5 true 17 = 43 ∧ (syrStepFast 5 true)^[2] 17 = 27 ∧
      (syrStepFast 5 true)^[3] 17 = 17 := by decide
  have hmain : ∀ a : ℕ, 3 ≤ a → a ≤ 1001 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ c : SyrOddCycleAny a b 3,
        a = 5 ∧ b = 1 ∧
        ((∃ i₀, c.x i₀ = 13 ∧ c.x (nextIdx c.hk i₀) = 33 ∧
            c.x (nextIdx c.hk (nextIdx c.hk i₀)) = 83) ∨
         (∃ i₀, c.x i₀ = 17 ∧ c.x (nextIdx c.hk i₀) = 43 ∧
            c.x (nextIdx c.hk (nextIdx c.hk i₀)) = 27)) := by
    intro a ha3 ha1001 ha_odd b hb c
    let j := (a - 3) / 2
    have hj_lt : j < 512 := by omega
    have ha_eq : 2 * j + 3 = a := by omega
    have hpj := hall j hj_lt
    dsimp [P] at hpj
    rw [ha_eq] at hpj
    simp only [ha1001, ↓reduceIte, Bool.and_eq_true] at hpj
    have hsign : checkThreeOddSign a (decide (b = 1)) = true := by
      rcases hb with rfl | rfl
      · simpa using hpj.1
      · simpa [show decide ((-1 : ℤ) = 1) = false by decide] using hpj.2
    obtain ⟨rfl, rfl, i₀, hx_or⟩ := checkThreeOddSign_sound ha3 hb hsign c
    refine ⟨rfl, rfl, ?_⟩
    rcases hx_or with hx13 | hx17
    · left
      have hs1 : c.x (nextIdx c.hk i₀) = 33 := by
        rw [← syrOddCycleAny_step_syrStepFast (by decide) (Or.inl rfl) c i₀, hx13]
        exact h13.1
      have hs2 : c.x (nextIdx c.hk (nextIdx c.hk i₀)) = 83 := by
        rw [← syrOddCycleAny_step_syrStepFast (by decide) (Or.inl rfl) c (nextIdx c.hk i₀), hs1]
        change syrStepFast 5 true 33 = 83
        rw [← h13.1]
        exact h13.2.1
      exact ⟨i₀, hx13, hs1, hs2⟩
    · right
      have hs1 : c.x (nextIdx c.hk i₀) = 43 := by
        rw [← syrOddCycleAny_step_syrStepFast (by decide) (Or.inl rfl) c i₀, hx17]
        exact h17.1
      have hs2 : c.x (nextIdx c.hk (nextIdx c.hk i₀)) = 27 := by
        rw [← syrOddCycleAny_step_syrStepFast (by decide) (Or.inl rfl) c (nextIdx c.hk i₀), hs1]
        change syrStepFast 5 true 43 = 27
        rw [← h17.1]
        exact h17.2.1
      exact ⟨i₀, hx17, hs1, hs2⟩
  refine ⟨hmain, fun a ha3 ha1001 ha_odd b hb hne c => ?_⟩
  obtain ⟨ha5, hb1, _⟩ := hmain a ha3 ha1001 ha_odd b hb c
  exact hne ⟨ha5, hb1⟩

/-- Exact `{1}` fixed-point characterization across all `1,000` sign-cases `3 ≤ a ≤ 1,001`:
`syrStepFast a (decide (b = 1)) 1 = 1` holds for EXACTLY `17` pairs (`3±`, `5-`, `7+`, `9-`,
`15+`, `17-`, `31+`, `33-`, `63+`, `65-`, `127+`, `129-`, `255+`, `257-`, `511+`, `513-`). -/
theorem fixed_point_one_3_to_1001_exact :
    ∀ a : ℕ, 3 ≤ a → a ≤ 1001 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      (syrStepFast a (decide (b = 1)) 1 = 1 ↔
        (a = 3 ∧ (b = 1 ∨ b = -1)) ∨ (a = 5 ∧ b = -1) ∨ (a = 7 ∧ b = 1) ∨
        (a = 9 ∧ b = -1) ∨ (a = 15 ∧ b = 1) ∨ (a = 17 ∧ b = -1) ∨
        (a = 31 ∧ b = 1) ∨ (a = 33 ∧ b = -1) ∨ (a = 63 ∧ b = 1) ∨
        (a = 65 ∧ b = -1) ∨ (a = 127 ∧ b = 1) ∨ (a = 129 ∧ b = -1) ∨
        (a = 255 ∧ b = 1) ∨ (a = 257 ∧ b = -1) ∨ (a = 511 ∧ b = 1) ∨
        (a = 513 ∧ b = -1)) := by
  let fixedList : List (ℕ × Bool) :=
    [(3, true), (3, false), (5, false), (7, true), (9, false), (15, true), (17, false),
     (31, true), (33, false), (63, true), (65, false), (127, true), (129, false),
     (255, true), (257, false), (511, true), (513, false)]
  let Q : ℕ → Bool := fun j =>
    let a := 2 * j + 3
    if a ≤ 1001 then
      ((syrStepFast a true 1 == 1) == fixedList.contains (a, true)) &&
      ((syrStepFast a false 1 == 1) == fixedList.contains (a, false))
    else true
  have t0 : allTree Q 6 0 = true := by decide
  have t1 : allTree Q 6 64 = true := by decide
  have t2 : allTree Q 6 128 = true := by decide
  have t3 : allTree Q 6 192 = true := by decide
  have t4 : allTree Q 6 256 = true := by decide
  have t5 : allTree Q 6 320 = true := by decide
  have t6 : allTree Q 6 384 = true := by decide
  have t7 : allTree Q 6 448 = true := by decide
  have hall : ∀ j < 512, Q j = true := by
    intro j hj
    have hsplit : j < 64 ∨ (64 ≤ j ∧ j < 128) ∨ (128 ≤ j ∧ j < 192) ∨ (192 ≤ j ∧ j < 256) ∨
        (256 ≤ j ∧ j < 320) ∨ (320 ≤ j ∧ j < 384) ∨ (384 ≤ j ∧ j < 448) ∨ (448 ≤ j ∧ j < 512) := by
      omega
    rcases hsplit with h | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
    · simpa using allTree_sound Q 6 0 t0 j h
    · have := allTree_sound Q 6 64 t1 (j - 64) (by omega); rwa [show 64 + (j - 64) = j by omega] at this
    · have := allTree_sound Q 6 128 t2 (j - 128) (by omega); rwa [show 128 + (j - 128) = j by omega] at this
    · have := allTree_sound Q 6 192 t3 (j - 192) (by omega); rwa [show 192 + (j - 192) = j by omega] at this
    · have := allTree_sound Q 6 256 t4 (j - 256) (by omega); rwa [show 256 + (j - 256) = j by omega] at this
    · have := allTree_sound Q 6 320 t5 (j - 320) (by omega); rwa [show 320 + (j - 320) = j by omega] at this
    · have := allTree_sound Q 6 384 t6 (j - 384) (by omega); rwa [show 384 + (j - 384) = j by omega] at this
    · have := allTree_sound Q 6 448 t7 (j - 448) (by omega); rwa [show 448 + (j - 448) = j by omega] at this
  intro a ha3 ha1001 ha_odd b hb
  let j := (a - 3) / 2
  have hj_lt : j < 512 := by omega
  have ha_eq : 2 * j + 3 = a := by omega
  have hqj := hall j hj_lt
  dsimp [Q] at hqj
  rw [ha_eq] at hqj
  simp only [ha1001, ↓reduceIte, Bool.and_eq_true] at hqj
  have heq_mem : (syrStepFast a (decide (b = 1)) 1 == 1) = fixedList.contains (a, decide (b = 1)) := by
    rcases hb with rfl | rfl
    · simpa only [decide_true] using beq_iff_eq.mp hqj.1
    · have hd : decide ((-1 : ℤ) = 1) = false := by decide
      simpa only [hd] using beq_iff_eq.mp hqj.2
  rw [← beq_iff_eq (a := syrStepFast a (decide (b = 1)) 1) (b := 1), heq_mem, List.contains_eq_mem]
  simp only [decide_eq_true_eq, fixedList, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  rcases hb with rfl | rfl
  · simp
  · have hno : (-1 : ℤ) ≠ 1 := by omega
    simp [hno]

/-- Minimal-period `AxbMCycle a b m` (`C.K = 3`) completeness across all `1,000` sign-cases `[3..1,001]`. -/
theorem unbounded_axbMCycle_K3_3_to_1001_complete :
    ∀ a : ℕ, 3 ≤ a → a ≤ 1001 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m : ℕ, ∀ C : AxbMCycle a b m, C.K = 3 →
        (∀ t, 0 < t → t < C.S → compIterPM a b t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) →
        a = 5 ∧ b = 1 := by
  intro a ha3 ha1001 ha_odd b hb m C hK hmin
  have hc := axbMCycle_to_syrOddCycleAny_of_minPeriod ha3 ha_odd hb C hmin
  rw [hK] at hc
  obtain ⟨ha5, hb1, _⟩ := unbounded_three_odd_step_3_to_1001_complete.1 a ha3 ha1001 ha_odd b hb hc
  exact ⟨ha5, hb1⟩

end UnboundedThreeOddStepThousand

/-!
## §2. Direct-Return `1 ≤ C.K ≤ 100` (`5x ± 1`), `1 ≤ C.K ≤ 40` (`9x ± 1, 11x ± 1`), & `1 ≤ C.K ≤ 15` (`[21..59]`) (`[DT1]` + `[DU3]` + `[DW2]`)
-/

section DirectReturnHundred

/-- Verify that a list of `(d, start)` odd-tree tiles covers every odd integer in `[cur, hi)`. -/
def coversOddRange (cur hi : ℕ) : List (ℕ × ℕ) → Bool
  | [] => decide (hi ≤ cur)
  | (d, start) :: rest =>
    decide (start % 2 = 1) && decide (start ≤ cur) &&
      coversOddRange (start + 2 * 2 ^ d) hi rest

private lemma coversOddRange_sound {a chunkSize blocks : ℕ} {isPlus : Bool}
    {allowed : List ℕ} :
    ∀ (tiles : List (ℕ × ℕ)) (cur hi : ℕ),
      coversOddRange cur hi tiles = true →
      (∀ p ∈ tiles, checkOddTree a isPlus chunkSize blocks allowed p.1 p.2 = true) →
      ∀ x₀ : ℕ, cur ≤ x₀ → x₀ % 2 = 1 → x₀ < hi →
        directMacro a isPlus x₀ allowed chunkSize blocks (syrStepFast a isPlus x₀) = true := by
  intro tiles
  induction tiles with
  | nil =>
    intro cur hi hcov _ x₀ hge _ hx_lt
    simp only [coversOddRange, decide_eq_true_eq] at hcov
    omega
  | cons p rest ih =>
    rcases p with ⟨d, start⟩
    intro cur hi hcov htiles x₀ hge hx_odd hx_lt
    simp only [coversOddRange, Bool.and_eq_true, decide_eq_true_eq] at hcov
    rcases hcov with ⟨⟨hodd, hle⟩, hrest⟩
    by_cases hlt : x₀ < start + 2 * 2 ^ d
    · have hchk := htiles (d, start) (List.mem_cons_self ..)
      exact checkOddTree_sound hodd hchk x₀ (by omega) hx_odd hlt
    · have hge2 : start + 2 * 2 ^ d ≤ x₀ := by omega
      have htiles_rest : ∀ q ∈ rest,
          checkOddTree a isPlus chunkSize blocks allowed q.1 q.2 = true :=
        fun q hq => htiles q (List.mem_cons_of_mem _ hq)
      exact ih (start + 2 * 2 ^ d) hi hrest htiles_rest x₀ hge2 hx_odd hx_lt

private lemma syrOddCycleAny_min_is_allowed {a k chunkSize blocks : ℕ} {b : ℤ}
    {allowed : List ℕ} (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1)
    (hc1 : 1 ≤ chunkSize) (hk1 : 1 ≤ k) (hk_bl : k ≤ chunkSize * blocks)
    (c : SyrOddCycleAny a b k) {i₀ : Fin k} (hi0_all : ∀ j : Fin k, c.x i₀ ≤ c.x j)
    (hok : directMacro a (decide (b = 1)) (c.x i₀) allowed chunkSize blocks
      (syrStepFast a (decide (b = 1)) (c.x i₀)) = true) :
    c.x i₀ ∈ allowed := by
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
  have hx0_eq : c'.x ⟨0, c.hk⟩ = c.x i₀ := by dsimp [c', x']; rw [shiftIdx_zero]
  have hmin_lt : ∀ r : Fin k, r.1 ≠ 0 → c'.x ⟨0, c.hk⟩ < c'.x r := by
    intro r hr0
    have h0r : (⟨0, c.hk⟩ : Fin k) ≠ r := fun h => hr0 (congrArg Fin.val h).symm
    have hne_x : c'.x ⟨0, c.hk⟩ ≠ c'.x r := fun h => h0r (c'.hx_inj h)
    have hle : c'.x ⟨0, c.hk⟩ ≤ c'.x r := by rw [hx0_eq]; exact hi0_all _
    omega
  rw [← hx0_eq] at hok
  have hmem := directMacro_sound ha hb hc1 hk1 hk_bl c' hmin_lt hok
  rwa [hx0_eq] at hmem

/-- `O(log₂ N / 16)` kernel `2^16`-step jumper for `ceilLog2`. -/
def ceilLog2Jump16 (N : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, K, p2 => (K, p2)
  | fuel + 1, K, p2 =>
    if N < p2 * 65536 then (K, p2)
    else ceilLog2Jump16 N fuel (K + 16) (p2 * 65536)

/-- Shallow-depth `ceil(log₂(N + 1))` returning `(K, 2^K)` in `O(log₂ N / 16)` kernel frames. -/
def ceilLog2Fast (N : ℕ) : ℕ × ℕ :=
  let mid := ceilLog2Jump16 N 16 0 1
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
      have hk_div : (k' + 1) / 2 < 2 ^ fuel := by
        rw [pow_succ'] at hk; omega
      have ih' := ih ((k' + 1) / 2) hk_div
      simp only [fastPow]
      rw [ih']
      split_ifs with he
      · rw [← pow_add, show (k' + 1) / 2 + (k' + 1) / 2 = k' + 1 by omega]
      · rw [← pow_add, ← pow_succ', show (k' + 1) / 2 + (k' + 1) / 2 + 1 = k' + 1 by omega]

private lemma ceilLog2Jump16_spec (N : ℕ) :
    ∀ fuel K p2 : ℕ, p2 = 2 ^ K → N < p2 * 2 ^ (16 * fuel) → (K = 0 ∨ p2 ≤ N) →
      let mid := ceilLog2Jump16 N fuel K p2
      mid.2 = 2 ^ mid.1 ∧ N < mid.2 * 65536 ∧ (mid.1 = 0 ∨ mid.2 ≤ N) := by
  intro fuel
  induction fuel with
  | zero =>
    intro K p2 hp2 hlt hlow
    unfold ceilLog2Jump16
    simp only [Nat.mul_zero, pow_zero, mul_one] at hlt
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
      have hlt' : N < (p2 * 65536) * 2 ^ (16 * fuel) := by
        calc N < p2 * 2 ^ (16 * (fuel + 1)) := hlt
          _ = p2 * (2 ^ 16 * 2 ^ (16 * fuel)) := by
            rw [Nat.mul_add, mul_one, pow_add]; ring
          _ = (p2 * 65536) * 2 ^ (16 * fuel) := by rw [← h65536]; ring
      exact ih (K + 16) (p2 * 65536) hp2' hlt' (Or.inr (by omega))

private lemma ceilLog2Fast_spec {N : ℕ} (hN1 : 1 ≤ N) (hN2 : N < 2 ^ 256) :
    let res := ceilLog2Fast N
    res.2 = 2 ^ res.1 ∧ N < res.2 ∧ (1 ≤ res.1 ∧ 2 ^ (res.1 - 1) ≤ N) := by
  have hmid := ceilLog2Jump16_spec N 16 0 1 (pow_zero 2).symm
    (by simpa [one_mul] using hN2) (Or.inl rfl)
  dsimp only at hmid
  rcases hmid with ⟨hp2, hlt, hlow⟩
  have hlow2 : (ceilLog2Jump16 N 16 0 1).1 = 0 ∨ (ceilLog2Jump16 N 16 0 1).2 / 2 ≤ N := by
    rcases hlow with h0 | hle
    · exact Or.inl h0
    · exact Or.inr (le_trans (Nat.div_le_self _ 2) hle)
  have hlt17 : N < (ceilLog2Jump16 N 16 0 1).2 * 2 ^ 17 := by
    have hpow : (65536 : ℕ) ≤ 2 ^ 17 := by decide
    exact lt_of_lt_of_le hlt (Nat.mul_le_mul_left _ hpow)
  exact ceilLog2PairAux_spec N hN1 17 _ _ hp2 hlt17 hlow2

private lemma ceilLog2_unique {N K₁ p₁ K₂ p₂ : ℕ}
    (hp1 : p₁ = 2 ^ K₁) (hK1 : 1 ≤ K₁) (hlo1 : 2 ^ (K₁ - 1) ≤ N) (hhi1 : N < p₁)
    (hp2 : p₂ = 2 ^ K₂) (hK2 : 1 ≤ K₂) (hlo2 : 2 ^ (K₂ - 1) ≤ N) (hhi2 : N < p₂) :
    K₁ = K₂ ∧ p₁ = p₂ := by
  have hKe : K₁ = K₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h12 | h21
    · have hle : K₁ ≤ K₂ - 1 := by omega
      have hp : 2 ^ K₁ ≤ 2 ^ (K₂ - 1) := Nat.pow_le_pow_right (by decide) hle
      rw [← hp1] at hp
      omega
    · have hle : K₂ ≤ K₁ - 1 := by omega
      have hp : 2 ^ K₂ ≤ 2 ^ (K₁ - 1) := Nat.pow_le_pow_right (by decide) hle
      rw [← hp2] at hp
      omega
  refine ⟨hKe, ?_⟩
  rw [hp1, hp2, hKe]

/-- Kernel-friendly `O(log k + (log(a^k))/16)` version of `checkBminAt`. -/
def checkBminFast (a : ℕ) (isPlus : Bool) (B k : ℕ) : Bool :=
  let pa := fastPow a 15 k
  let res := ceilLog2Fast pa
  if isPlus then fastPow (a * B + 1) 15 k < res.2 * fastPow B 15 k
  else (res.2 / 2) * fastPow B 15 k < fastPow (a * B - 1) 15 k

private lemma checkBminFast_eq_at {a B k : ℕ} {isPlus : Bool}
    (ha : 1 ≤ a) (hk : k < 2 ^ 15) (hpa_lt : a ^ k < 2 ^ 256) :
    checkBminFast a isPlus B k = checkBminAt a isPlus B k := by
  have hpa1 : 1 ≤ a ^ k := Nat.one_le_pow k a ha
  have hfast : fastPow a 15 k = a ^ k := fastPow_eq a 15 k hk
  have hB : fastPow B 15 k = B ^ k := fastPow_eq B 15 k hk
  have hP : fastPow (a * B + 1) 15 k = (a * B + 1) ^ k := fastPow_eq (a * B + 1) 15 k hk
  have hM : fastPow (a * B - 1) 15 k = (a * B - 1) ^ k := fastPow_eq (a * B - 1) 15 k hk
  have hf := ceilLog2Fast_spec hpa1 hpa_lt
  have hlt_pow : a ^ k < 1 * 2 ^ (a ^ k + 1) := by
    rw [one_mul]; exact lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self
  have ha_spec := ceilLog2PairAux_spec (a ^ k) hpa1 (a ^ k + 1) 0 1 (pow_zero 2).symm hlt_pow (Or.inl rfl)
  have huniq := ceilLog2_unique hf.1 hf.2.2.1 hf.2.2.2 hf.2.1
    ha_spec.1 ha_spec.2.2.1 ha_spec.2.2.2 ha_spec.2.1
  unfold checkBminFast checkBminAt
  dsimp only
  rw [hfast, hB, hP, hM, huniq.2]

/-- Balanced-tree range verifier for `1 ≤ k ≤ K_cap` excluding `skipKs`, depth `d` (`K_cap ≤ 2^d`). -/
def checkBminRangeExceptFast (a : ℕ) (isPlus : Bool) (B K_cap : ℕ) (skipKs : List ℕ)
    (d : ℕ) : Bool :=
  allTree (fun j =>
    let k := j + 1
    if k ≤ K_cap then if skipKs.contains k then true else checkBminFast a isPlus B k
    else true) d 0

private lemma syrOddCycleAny_min_lt_fast_at {a B k : ℕ} {b : ℤ}
    (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1) (hB : 1 ≤ B) (hk1 : 1 ≤ k)
    (hk15 : k < 2 ^ 15) (hpa : a ^ k < 2 ^ 256)
    (hchk : checkBminFast a (decide (b = 1)) B k = true)
    (c : SyrOddCycleAny a b k) : ∃ i₀ : Fin k, c.x i₀ < B := by
  rw [checkBminFast_eq_at (by omega) hk15 hpa] at hchk
  exact syrOddCycleAny_min_lt_at ha hb hB hk1 hchk c

private lemma syrOddCycleAny_min_lt_fast_except {a B K_cap d k : ℕ} {b : ℤ} {skipKs : List ℕ}
    (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1) (hB : 1 ≤ B) (hk1 : 1 ≤ k) (hk2 : k ≤ K_cap)
    (hKd : K_cap ≤ 2 ^ d) (hk15 : k < 2 ^ 15) (hpa : a ^ k < 2 ^ 256)
    (hns : k ∉ skipKs)
    (hchk : checkBminRangeExceptFast a (decide (b = 1)) B K_cap skipKs d = true)
    (c : SyrOddCycleAny a b k) : ∃ i₀ : Fin k, c.x i₀ < B := by
  have hj := allTree_sound _ d 0 hchk (k - 1) (by omega)
  dsimp only at hj
  have hk_eq : 0 + (k - 1) + 1 = k := by omega
  rw [hk_eq] at hj
  have hnc : skipKs.contains k = false := by simpa [List.contains_eq_mem] using hns
  simp only [hk2, ↓reduceIte, hnc, Bool.false_eq_true] at hj
  exact syrOddCycleAny_min_lt_fast_at ha hb hB hk1 hk15 hpa hj c

private lemma syrOddCycleAny_min_of_covers {a k chunkSize blocks B : ℕ} {b : ℤ}
    {allowed : List ℕ} {tiles : List (ℕ × ℕ)}
    (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1) (hB : 1 ≤ B) (hk1 : 1 ≤ k)
    (hc1 : 1 ≤ chunkSize) (hk_bl : k ≤ chunkSize * blocks)
    (hk15 : k < 2 ^ 15) (hpa : a ^ k < 2 ^ 256)
    (hbmin : checkBminFast a (decide (b = 1)) B k = true)
    (hcov : coversOddRange 1 B tiles = true)
    (htiles : ∀ p ∈ tiles,
      checkOddTree a (decide (b = 1)) chunkSize blocks allowed p.1 p.2 = true)
    (c : SyrOddCycleAny a b k) :
    ∃ i₀ : Fin k, (∀ j : Fin k, c.x i₀ ≤ c.x j) ∧ c.x i₀ ∈ allowed := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, c.hk⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi0_min⟩ := Finset.exists_min_image Finset.univ c.x hne
  have hi0_all : ∀ j : Fin k, c.x i₀ ≤ c.x j := fun j => hi0_min j (Finset.mem_univ j)
  obtain ⟨i_lt, hi_lt⟩ := syrOddCycleAny_min_lt_fast_at ha hb hB hk1 hk15 hpa hbmin c
  have hx0_lt : c.x i₀ < B := lt_of_le_of_lt (hi0_all i_lt) hi_lt
  have hok := coversOddRange_sound tiles 1 B hcov htiles (c.x i₀)
    (c.hx_pos i₀) (c.hx_odd i₀) hx0_lt
  exact ⟨i₀, hi0_all, syrOddCycleAny_min_is_allowed ha hb hc1 hk1 hk_bl c hi0_all hok⟩

private lemma syrOddCycleAny_min_twoBand_covers {a k chunkLo blocksLo chunkHi blocksHi lo B : ℕ}
    {b : ℤ} {allowedLo : List ℕ} {tilesLo tilesHi : List (ℕ × ℕ)}
    (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1) (hB : 1 ≤ B) (hk1 : 1 ≤ k)
    (hcLo : 1 ≤ chunkLo) (hkLo : k ≤ chunkLo * blocksLo)
    (hcHi : 1 ≤ chunkHi) (hkHi : k ≤ chunkHi * blocksHi)
    (hk15 : k < 2 ^ 15) (hpa : a ^ k < 2 ^ 256)
    (hbmin : checkBminFast a (decide (b = 1)) B k = true)
    (hcov_lo : coversOddRange 1 lo tilesLo = true)
    (htiles_lo : ∀ p ∈ tilesLo,
      checkOddTree a (decide (b = 1)) chunkLo blocksLo allowedLo p.1 p.2 = true)
    (hcov_hi : coversOddRange lo B tilesHi = true)
    (htiles_hi : ∀ p ∈ tilesHi,
      checkOddTree a (decide (b = 1)) chunkHi blocksHi [] p.1 p.2 = true)
    (c : SyrOddCycleAny a b k) :
    ∃ i₀ : Fin k, (∀ j : Fin k, c.x i₀ ≤ c.x j) ∧ c.x i₀ ∈ allowedLo := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, c.hk⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi0_min⟩ := Finset.exists_min_image Finset.univ c.x hne
  have hi0_all : ∀ j : Fin k, c.x i₀ ≤ c.x j := fun j => hi0_min j (Finset.mem_univ j)
  obtain ⟨i_lt, hi_lt⟩ := syrOddCycleAny_min_lt_fast_at ha hb hB hk1 hk15 hpa hbmin c
  have hx0_lt : c.x i₀ < B := lt_of_le_of_lt (hi0_all i_lt) hi_lt
  by_cases hlt : c.x i₀ < lo
  · have hok := coversOddRange_sound tilesLo 1 lo hcov_lo htiles_lo (c.x i₀)
      (c.hx_pos i₀) (c.hx_odd i₀) hlt
    exact ⟨i₀, hi0_all, syrOddCycleAny_min_is_allowed ha hb hcLo hk1 hkLo c hi0_all hok⟩
  · have hge : lo ≤ c.x i₀ := by omega
    have hok := coversOddRange_sound tilesHi lo B hcov_hi htiles_hi (c.x i₀)
      hge (c.hx_odd i₀) hx0_lt
    have hmem := syrOddCycleAny_min_is_allowed ha hb hcHi hk1 hkHi c hi0_all hok
    simp at hmem

/-- `O(log₂ hi)` binary-search witness finder for the least `B ≥ 1` where `checkBminFast` holds. -/
def findBminBin (a : ℕ) (isPlus : Bool) (k : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, hi => hi
  | fuel + 1, lo, hi =>
    if hi ≤ lo + 1 then hi
    else
      let mid := (lo + hi) / 2
      if checkBminFast a isPlus mid k then findBminBin a isPlus k fuel lo mid
      else findBminBin a isPlus k fuel mid hi

/-- Balanced binary-tree maximum over `2 ^ d` indices `[base .. base + 2^d)`. -/
def maxTree (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, base => f base
  | d + 1, base => max (maxTree f d base) (maxTree f d (base + 2 ^ d))

/-- Balanced `O(log₂ K_cap)` witness-scan computing `Bmax` over `k = 1 .. K_cap`. -/
def maxBminTree (a : ℕ) (isPlus : Bool) (K_cap dK : ℕ) : ℕ :=
  maxTree (fun j =>
    let k := j + 1
    if k ≤ K_cap then findBminBin a isPlus k 10 0 512 else 0) dK 0

/-- Balanced `dOdd`-depth odd-prefix checker over all odd `x₀ < hi` (requiring `hi ≤ 2 * 2 ^ dOdd`). -/
def checkOddPrefixTree (a : ℕ) (isPlus : Bool) (chunkSize blocks : ℕ) (allowed : List ℕ)
    (hi dOdd : ℕ) : Bool :=
  allTree (fun i =>
    let x₀ := 2 * i + 1
    if x₀ < hi then directMacro a isPlus x₀ allowed chunkSize blocks (syrStepFast a isPlus x₀)
    else true) dOdd 0

private lemma checkOddPrefixTree_sound {a chunkSize blocks hi dOdd : ℕ} {isPlus : Bool}
    {allowed : List ℕ}
    (hcov : hi ≤ 2 * 2 ^ dOdd)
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

/-- Self-certifying per-sign direct-return checker for `1 ≤ k ≤ K_cap` via shallow-depth `maxBminTree`. -/
def checkDirectSignAuto (a : ℕ) (isPlus : Bool) (K_cap dK dOdd chunkSize blocks : ℕ)
    (allowed : List ℕ) : Bool :=
  let Bmax := maxBminTree a isPlus K_cap dK
  decide (1 ≤ Bmax) &&
    decide (Bmax ≤ 2 * 2 ^ dOdd) &&
    checkBminRangeExceptFast a isPlus Bmax K_cap [] dK &&
    checkOddPrefixTree a isPlus chunkSize blocks allowed Bmax dOdd

private lemma checkDirectSignAuto_sound {a K_cap dK dOdd chunkSize blocks k : ℕ} {b : ℤ}
    {allowed : List ℕ}
    (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1) (hk1 : 1 ≤ k) (hk2 : k ≤ K_cap)
    (hKd : K_cap ≤ 2 ^ dK) (hk15 : k < 2 ^ 15) (hpa : a ^ k < 2 ^ 256)
    (hc1 : 1 ≤ chunkSize) (hk_bl : k ≤ chunkSize * blocks)
    (hchk : checkDirectSignAuto a (decide (b = 1)) K_cap dK dOdd chunkSize blocks allowed = true)
    (c : SyrOddCycleAny a b k) :
    ∃ i₀ : Fin k, (∀ j : Fin k, c.x i₀ ≤ c.x j) ∧ c.x i₀ ∈ allowed := by
  unfold checkDirectSignAuto at hchk
  dsimp only at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨hB, hcov⟩, hbmin⟩, hrange⟩
  let Bmax := maxBminTree a (decide (b = 1)) K_cap dK
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, c.hk⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi0_min⟩ := Finset.exists_min_image Finset.univ c.x hne
  have hi0_all : ∀ j : Fin k, c.x i₀ ≤ c.x j := fun j => hi0_min j (Finset.mem_univ j)
  obtain ⟨i_lt, hi_lt⟩ := syrOddCycleAny_min_lt_fast_except ha hb hB hk1 hk2 hKd hk15 hpa
    (by simp) hbmin c
  have hx0_lt : c.x i₀ < Bmax := lt_of_le_of_lt (hi0_all i_lt) hi_lt
  have hok := checkOddPrefixTree_sound hcov hrange (c.x i₀) (c.hx_pos i₀) (c.hx_odd i₀) hx0_lt
  exact ⟨i₀, hi0_all, syrOddCycleAny_min_is_allowed ha hb hc1 hk1 hk_bl c hi0_all hok⟩

private theorem syrOddCycleAny_fixed1_eq {a k : ℕ} {b : ℤ} (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1)
    (h1 : syrStepFast a (decide (b = 1)) 1 = 1)
    (c : SyrOddCycleAny a b k) (i₀ : Fin k) (hx : c.x i₀ = 1) :
    k = 1 ∧ c.x i₀ = 1 := by
  have hper := syrOddCycleAny_period_eq_of_orbit ha hb c 1 (le_refl 1)
    (fun r hr1 hr2 => by omega) (by rw [Function.iterate_one, hx]; exact h1)
  exact ⟨hper.1, hx⟩

/-- Evaluate `checkOddTree` across a list of `(d, start)` tiles. -/
def checkOddTiles (a : ℕ) (isPlus : Bool) (chunkSize blocks : ℕ) (allowed : List ℕ) :
    List (ℕ × ℕ) → Bool
  | [] => true
  | (d, start) :: rest =>
    checkOddTree a isPlus chunkSize blocks allowed d start &&
      checkOddTiles a isPlus chunkSize blocks allowed rest

private lemma checkOddTiles_sound {a chunkSize blocks : ℕ} {isPlus : Bool}
    {allowed : List ℕ} :
    ∀ tiles : List (ℕ × ℕ),
      checkOddTiles a isPlus chunkSize blocks allowed tiles = true →
      ∀ p ∈ tiles, checkOddTree a isPlus chunkSize blocks allowed p.1 p.2 = true := by
  intro tiles
  induction tiles with
  | nil => intro _ p hp; simp at hp
  | cons hd rest ih =>
    intro h p hp
    simp only [checkOddTiles, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact h.1
    · exact ih h.2 p hmem

private lemma checkOddTiles_append {a chunkSize blocks : ℕ} {isPlus : Bool}
    {allowed : List ℕ} (t1 t2 : List (ℕ × ℕ)) :
    checkOddTiles a isPlus chunkSize blocks allowed (t1 ++ t2) =
      (checkOddTiles a isPlus chunkSize blocks allowed t1 &&
        checkOddTiles a isPlus chunkSize blocks allowed t2) := by
  induction t1 with
  | nil => simp [checkOddTiles]
  | cons hd rest ih => simp [checkOddTiles, ih, Bool.and_assoc]

private lemma five_plus_tilesLo_ok :
    checkOddTiles 5 true 17 6 [1, 13, 17]
      [(5, 1), (5, 65), (5, 129), (5, 193), (5, 257), (5, 321), (5, 385)] = true := by decide

private lemma five_plus_tiles90_lo_ok :
    checkOddTiles 5 true 17 6 [1, 13, 17]
      [(6, 443), (6, 571), (6, 699), (6, 827), (6, 955)] = true := by decide

private lemma five_plus_tiles90_ok :
    checkOddTiles 5 true 15 6 []
      [(6, 443), (6, 571), (6, 699), (6, 827), (6, 955)] = true := by decide

private lemma five_plus_tiles59a_ok :
    checkOddTiles 5 true 15 4 []
      [(6, 981), (6, 1109), (6, 1237), (6, 1365), (6, 1493)] = true := by decide

private lemma five_plus_tiles59b_ok :
    checkOddTiles 5 true 15 4 []
      [(6, 1621), (6, 1749), (6, 1877), (6, 2005), (6, 2133)] = true := by decide

private lemma five_plus_tiles59c_ok :
    checkOddTiles 5 true 15 4 []
      [(6, 2261), (6, 2389), (6, 2517), (6, 2645)] = true := by decide

/-- **Certification 2 (`5x + 1` Direct-Return `1 ≤ C.K ≤ 100`, ZERO Baker / Rhin / PNT, `[DT1]`)**:
Every primitive odd cycle of `5x + 1` with `1 ≤ k ≤ 100` in ALL of `ℕ` is one of
`{1, 3}` (`k = 2`), `{13, 33, 83}` (`k = 3`), or `{17, 43, 27}` (`k = 3`). -/
theorem five_plus_one_le_100_complete :
    ∀ k : ℕ, 1 ≤ k → k ≤ 100 → ∀ c : SyrOddCycleAny 5 1 k,
      (k = 2 ∧ ∃ i₀, c.x i₀ = 1 ∧ c.x (nextIdx c.hk i₀) = 3) ∨
      (k = 3 ∧ ∃ i₀, c.x i₀ = 13 ∧ c.x (nextIdx c.hk i₀) = 33 ∧
        c.x (nextIdx c.hk (nextIdx c.hk i₀)) = 83) ∨
      (k = 3 ∧ ∃ i₀, c.x i₀ = 17 ∧ c.x (nextIdx c.hk i₀) = 43 ∧
        c.x (nextIdx c.hk (nextIdx c.hk i₀)) = 27) := by
  let tilesLo : List (ℕ × ℕ) :=
    [(5, 1), (5, 65), (5, 129), (5, 193), (5, 257), (5, 321), (5, 385)]
  let tiles90 : List (ℕ × ℕ) := [(6, 443), (6, 571), (6, 699), (6, 827), (6, 955)]
  let tiles59a : List (ℕ × ℕ) := [(6, 981), (6, 1109), (6, 1237), (6, 1365), (6, 1493)]
  let tiles59b : List (ℕ × ℕ) := [(6, 1621), (6, 1749), (6, 1877), (6, 2005), (6, 2133)]
  let tiles59c : List (ℕ × ℕ) := [(6, 2261), (6, 2389), (6, 2517), (6, 2645)]
  let tiles59 : List (ℕ × ℕ) := tiles59a ++ tiles59b ++ tiles59c
  have hb_ex : checkBminRangeExceptFast 5 true 443 100 [59, 90] 7 = true := by decide
  have hb_90 : checkBminFast 5 true 981 90 = true := by decide
  have hb_59 : checkBminFast 5 true 2728 59 = true := by decide
  have hcov_lo : coversOddRange 1 443 tilesLo = true := by decide
  have hcov_90 : coversOddRange 443 981 tiles90 = true := by decide
  have hcov_59 : coversOddRange 981 2728 tiles59 = true := by decide
  have htiles_lo : ∀ p ∈ tilesLo, checkOddTree 5 true 17 6 [1, 13, 17] p.1 p.2 = true :=
    checkOddTiles_sound tilesLo five_plus_tilesLo_ok
  have htiles_90 : ∀ p ∈ tiles90, checkOddTree 5 true 15 6 [] p.1 p.2 = true :=
    checkOddTiles_sound tiles90 five_plus_tiles90_ok
  have htiles_59 : ∀ p ∈ tiles59, checkOddTree 5 true 15 4 [] p.1 p.2 = true := by
    refine checkOddTiles_sound tiles59 ?_
    dsimp only [tiles59]
    rw [checkOddTiles_append, checkOddTiles_append, five_plus_tiles59a_ok,
      five_plus_tiles59b_ok, five_plus_tiles59c_ok]
    rfl
  have hc_1 : syrStepFast 5 true 1 = 3 ∧ (syrStepFast 5 true)^[2] 1 = 1 := by decide
  have hc_13 : syrStepFast 5 true 13 = 33 ∧ (syrStepFast 5 true)^[2] 13 = 83 ∧
      (syrStepFast 5 true)^[3] 13 = 13 := by decide
  have hc_17 : syrStepFast 5 true 17 = 43 ∧ (syrStepFast 5 true)^[2] 17 = 27 ∧
      (syrStepFast 5 true)^[3] 17 = 17 := by decide
  have h5_25 : (5 : ℕ) ^ 4 < 2 ^ 10 := by decide
  intro k hk1 hk100 c
  have hpa : 5 ^ k < 2 ^ 256 := by
    calc 5 ^ k ≤ 5 ^ 100 := Nat.pow_le_pow_right (by decide) hk100
      _ = (5 ^ 4) ^ 25 := by rw [← pow_mul]
      _ < (2 ^ 10) ^ 25 := Nat.pow_lt_pow_left h5_25 (by decide)
      _ = 2 ^ 250 := by rw [← pow_mul]
      _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by decide)
  have hmem : ∃ i₀ : Fin k, (∀ j : Fin k, c.x i₀ ≤ c.x j) ∧ c.x i₀ ∈ ([1, 13, 17] : List ℕ) := by
    by_cases hk59 : k = 59
    · subst hk59
      have hcov1 : coversOddRange 1 981 (tilesLo ++ tiles90) = true := by decide
      have htiles_1 : ∀ p ∈ tilesLo ++ tiles90,
          checkOddTree 5 true 17 6 [1, 13, 17] p.1 p.2 = true := by
        refine checkOddTiles_sound (tilesLo ++ tiles90) ?_
        rw [checkOddTiles_append, five_plus_tilesLo_ok, five_plus_tiles90_lo_ok]
        rfl
      exact syrOddCycleAny_min_twoBand_covers (by decide) (Or.inl rfl) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) hpa hb_59 hcov1 htiles_1
        hcov_59 htiles_59 c
    · by_cases hk90 : k = 90
      · subst hk90
        exact syrOddCycleAny_min_twoBand_covers (by decide) (Or.inl rfl) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) hpa hb_90 hcov_lo htiles_lo
          hcov_90 htiles_90 c
      · have hns : k ∉ ([59, 90] : List ℕ) := by simp [hk59, hk90]
        have hlt_b : ∃ i_lt : Fin k, c.x i_lt < 443 :=
          syrOddCycleAny_min_lt_fast_except (by decide) (Or.inl rfl) (by decide) hk1 hk100
            (by decide) (by omega) hpa hns hb_ex c
        have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, c.hk⟩, Finset.mem_univ _⟩
        obtain ⟨i₀, _, hi0_min⟩ := Finset.exists_min_image Finset.univ c.x hne
        have hi0_all : ∀ j : Fin k, c.x i₀ ≤ c.x j := fun j => hi0_min j (Finset.mem_univ j)
        obtain ⟨i_lt, hi_lt⟩ := hlt_b
        have hx0_lt : c.x i₀ < 443 := lt_of_le_of_lt (hi0_all i_lt) hi_lt
        have hok := coversOddRange_sound tilesLo 1 443 hcov_lo htiles_lo (c.x i₀)
          (c.hx_pos i₀) (c.hx_odd i₀) hx0_lt
        exact ⟨i₀, hi0_all, syrOddCycleAny_min_is_allowed (by decide) (Or.inl rfl) (by decide)
          hk1 (by omega) c hi0_all hok⟩
  obtain ⟨i₀, _, hmem0⟩ := hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem0
  rcases hmem0 with hx1 | hx13 | hx17
  · have hper := syrOddCycleAny_period_eq_of_orbit (by decide) (Or.inl rfl) c 2 (by decide)
      (fun r hr1 hr2 => by
        have hr_eq : r = 1 := by omega
        subst hr_eq; rw [hx1]; simp [hc_1.1])
      (by rw [hx1]; exact hc_1.2)
    left
    have hk_eq : k = 2 := hper.1
    refine ⟨hk_eq, i₀, hx1, ?_⟩
    have hnxt : nextIdx c.hk i₀ = shiftIdx c.hk i₀ 1 := by ext; dsimp [nextIdx, shiftIdx]
    rw [hnxt]
    have hs := hper.2 ⟨1, by omega⟩; dsimp only at hs
    simpa [hx1, hc_1.1] using hs
  · have hper := syrOddCycleAny_period_eq_of_orbit (by decide) (Or.inl rfl) c 3 (by decide)
      (fun r hr1 hr2 => by
        rcases (show r = 1 ∨ r = 2 by omega) with rfl | rfl <;> rw [hx13]
        · simp [hc_13.1]
        · simp [hc_13.2.1])
      (by rw [hx13]; exact hc_13.2.2)
    right; left
    have hk_eq : k = 3 := hper.1
    refine ⟨hk_eq, i₀, hx13, ?_, ?_⟩
    · have hnxt : nextIdx c.hk i₀ = shiftIdx c.hk i₀ 1 := by ext; dsimp [nextIdx, shiftIdx]
      rw [hnxt]
      have hs := hper.2 ⟨1, by omega⟩; dsimp only at hs
      simpa [hx13, hc_13.1] using hs
    · have hnxt : nextIdx c.hk (nextIdx c.hk i₀) = shiftIdx c.hk i₀ 2 := by
        ext; dsimp [nextIdx, shiftIdx]; rw [Nat.mod_add_mod, Nat.add_assoc]
      rw [hnxt]
      have hs := hper.2 ⟨2, by omega⟩; dsimp only at hs
      simpa [hx13, hc_13.2.1] using hs
  · have hper := syrOddCycleAny_period_eq_of_orbit (by decide) (Or.inl rfl) c 3 (by decide)
      (fun r hr1 hr2 => by
        rcases (show r = 1 ∨ r = 2 by omega) with rfl | rfl <;> rw [hx17]
        · simp [hc_17.1]
        · simp [hc_17.2.1])
      (by rw [hx17]; exact hc_17.2.2)
    right; right
    have hk_eq : k = 3 := hper.1
    refine ⟨hk_eq, i₀, hx17, ?_, ?_⟩
    · have hnxt : nextIdx c.hk i₀ = shiftIdx c.hk i₀ 1 := by ext; dsimp [nextIdx, shiftIdx]
      rw [hnxt]
      have hs := hper.2 ⟨1, by omega⟩; dsimp only at hs
      simpa [hx17, hc_17.1] using hs
    · have hnxt : nextIdx c.hk (nextIdx c.hk i₀) = shiftIdx c.hk i₀ 2 := by
        ext; dsimp [nextIdx, shiftIdx]; rw [Nat.mod_add_mod, Nat.add_assoc]
      rw [hnxt]
      have hs := hper.2 ⟨2, by omega⟩; dsimp only at hs
      simpa [hx17, hc_17.2.1] using hs

private lemma five_minus_tilesLo_ok :
    checkOddTiles 5 false 17 6 [1]
      [(5, 1), (5, 65), (5, 129), (5, 193), (5, 257),
       (5, 321), (5, 385), (5, 449), (5, 513), (5, 577)] = true := by decide

private lemma five_minus_tiles87a_ok :
    checkOddTiles 5 false 18 5 []
      [(6, 579), (6, 707), (6, 835), (6, 963), (6, 1091), (6, 1219), (6, 1347)] = true := by decide

private lemma five_minus_tiles87b_ok :
    checkOddTiles 5 false 18 5 []
      [(6, 1475), (6, 1603), (6, 1731), (6, 1859), (6, 1987), (6, 2115), (6, 2243)] = true := by decide

private lemma five_minus_tiles87c_ok :
    checkOddTiles 5 false 18 5 []
      [(6, 2371), (6, 2499), (6, 2627), (6, 2755), (6, 2883), (6, 3011), (6, 3139)] = true := by decide

/-- **Certification 3 (`5x - 1` Direct-Return `1 ≤ C.K ≤ 100`, ZERO Baker / Rhin / PNT, `[DT1]`)**:
Every primitive odd cycle of `5x - 1` with `1 ≤ k ≤ 100` in ALL of `ℕ` is `{1}` (`k = 1`). -/
theorem five_minus_one_le_100_complete :
    ∀ k : ℕ, 1 ≤ k → k ≤ 100 → ∀ c : SyrOddCycleAny 5 (-1) k,
      k = 1 ∧ ∃ i₀, c.x i₀ = 1 := by
  let tilesLo : List (ℕ × ℕ) :=
    [(5, 1), (5, 65), (5, 129), (5, 193), (5, 257), (5, 321), (5, 385), (5, 449), (5, 513), (5, 577)]
  let tiles87a : List (ℕ × ℕ) :=
    [(6, 579), (6, 707), (6, 835), (6, 963), (6, 1091), (6, 1219), (6, 1347)]
  let tiles87b : List (ℕ × ℕ) :=
    [(6, 1475), (6, 1603), (6, 1731), (6, 1859), (6, 1987), (6, 2115), (6, 2243)]
  let tiles87c : List (ℕ × ℕ) :=
    [(6, 2371), (6, 2499), (6, 2627), (6, 2755), (6, 2883), (6, 3011), (6, 3139)]
  let tiles87 : List (ℕ × ℕ) := tiles87a ++ tiles87b ++ tiles87c
  have hb_ex : checkBminRangeExceptFast 5 false 578 100 [87] 7 = true := by decide
  have hb_87 : checkBminFast 5 false 3242 87 = true := by decide
  have hcov_lo : coversOddRange 1 579 tilesLo = true := by decide
  have hcov_87 : coversOddRange 579 3242 tiles87 = true := by decide
  have htiles_lo : ∀ p ∈ tilesLo, checkOddTree 5 false 17 6 [1] p.1 p.2 = true :=
    checkOddTiles_sound tilesLo five_minus_tilesLo_ok
  have htiles_87 : ∀ p ∈ tiles87, checkOddTree 5 false 18 5 [] p.1 p.2 = true := by
    refine checkOddTiles_sound tiles87 ?_
    dsimp only [tiles87]
    rw [checkOddTiles_append, checkOddTiles_append, five_minus_tiles87a_ok,
      five_minus_tiles87b_ok, five_minus_tiles87c_ok]
    rfl
  have hd : decide ((-1 : ℤ) = 1) = false := by decide
  have hc_1 : syrStepFast 5 false 1 = 1 := by decide
  have h5_25 : (5 : ℕ) ^ 4 < 2 ^ 10 := by decide
  intro k hk1 hk100 c
  have hpa : 5 ^ k < 2 ^ 256 := by
    calc 5 ^ k ≤ 5 ^ 100 := Nat.pow_le_pow_right (by decide) hk100
      _ = (5 ^ 4) ^ 25 := by rw [← pow_mul]
      _ < (2 ^ 10) ^ 25 := Nat.pow_lt_pow_left h5_25 (by decide)
      _ = 2 ^ 250 := by rw [← pow_mul]
      _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by decide)
  have hmem : ∃ i₀ : Fin k, c.x i₀ = 1 := by
    by_cases hk87 : k = 87
    · subst hk87
      have hb_87' : checkBminFast 5 (decide ((-1 : ℤ) = 1)) 3242 87 = true := by simpa [hd] using hb_87
      have htiles_lo' : ∀ p ∈ tilesLo,
          checkOddTree 5 (decide ((-1 : ℤ) = 1)) 17 6 [1] p.1 p.2 = true := by
        simpa [hd] using htiles_lo
      have htiles_87' : ∀ p ∈ tiles87,
          checkOddTree 5 (decide ((-1 : ℤ) = 1)) 18 5 [] p.1 p.2 = true := by
        simpa [hd] using htiles_87
      obtain ⟨i₀, _, hm⟩ := syrOddCycleAny_min_twoBand_covers (by decide) (Or.inr rfl) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hpa
        hb_87' hcov_lo htiles_lo' hcov_87 htiles_87' c
      exact ⟨i₀, by simpa using hm⟩
    · have hns : k ∉ ([87] : List ℕ) := by simp [hk87]
      have hb_ex' : checkBminRangeExceptFast 5 (decide ((-1 : ℤ) = 1)) 578 100 [87] 7 = true := by
        simpa [hd] using hb_ex
      have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, c.hk⟩, Finset.mem_univ _⟩
      obtain ⟨i₀, _, hi0_min⟩ := Finset.exists_min_image Finset.univ c.x hne
      have hi0_all : ∀ j : Fin k, c.x i₀ ≤ c.x j := fun j => hi0_min j (Finset.mem_univ j)
      obtain ⟨i_lt, hi_lt⟩ := syrOddCycleAny_min_lt_fast_except (by decide) (Or.inr rfl) (by decide)
        hk1 hk100 (by decide) (by omega) hpa hns hb_ex' c
      have hx0_lt : c.x i₀ < 579 := lt_of_le_of_lt (hi0_all i_lt) (by omega)
      have hok := coversOddRange_sound tilesLo 1 579 hcov_lo htiles_lo (c.x i₀)
        (c.hx_pos i₀) (c.hx_odd i₀) hx0_lt
      have hok' : directMacro 5 (decide ((-1 : ℤ) = 1)) (c.x i₀) [1] 17 6
          (syrStepFast 5 (decide ((-1 : ℤ) = 1)) (c.x i₀)) = true := by simpa [hd] using hok
      have hm := syrOddCycleAny_min_is_allowed (by decide) (Or.inr rfl) (by decide) hk1 (by omega)
        c hi0_all hok'
      exact ⟨i₀, by simpa using hm⟩
  obtain ⟨i₀, hx1⟩ := hmem
  exact ⟨(syrOddCycleAny_fixed1_eq (by decide) (Or.inr rfl) (by simpa [hd] using hc_1) c i₀ hx1).1,
    i₀, hx1⟩

private lemma nine_plus_le_40_ok :
    checkDirectSignAuto 9 true 40 6 7 14 3 [] = true := by decide

private lemma nine_minus_le_40_ok :
    checkDirectSignAuto 9 false 40 6 7 14 3 [1] = true := by decide

private lemma eleven_minus_le_40_ok :
    checkDirectSignAuto 11 false 40 6 7 14 3 [] = true := by decide

private lemma eleven_plus_tilesA_ok :
    checkOddTiles 11 true 19 2 [] [(7, 63), (7, 319), (7, 575), (7, 831)] = true := by decide

private lemma eleven_plus_tilesB_ok :
    checkOddTiles 11 true 19 2 [] [(7, 1087), (7, 1343), (7, 1599), (7, 1855)] = true := by decide

private lemma eleven_plus_tilesC_ok :
    checkOddTiles 11 true 19 2 []
      [(6, 2111), (6, 2239), (6, 2367), (6, 2495), (6, 2623), (6, 2751), (6, 2879)] = true := by decide

private lemma eleven_plus_tilesD_ok :
    checkOddTiles 11 true 19 2 []
      [(6, 3007), (6, 3135), (6, 3263), (6, 3391), (6, 3519), (6, 3647), (6, 3775)] = true := by decide

private lemma eleven_plus_tilesE_ok :
    checkOddTiles 11 true 19 2 []
      [(6, 3903), (6, 4031), (6, 4159), (6, 4287), (6, 4415), (6, 4543), (6, 4671)] = true := by decide

/-- **Certification 4 (`9x ± 1` & `11x ± 1` Direct-Return `1 ≤ C.K ≤ 40`, `[DU3]`)**:
Across ALL `1 ≤ k ≤ 40` in `ℕ`: `9x - 1` has ONLY `{1}`, while `9x + 1, 11x + 1, 11x - 1` have NONE. -/
theorem nine_eleven_le_40_complete :
    (∀ k : ℕ, 1 ≤ k → k ≤ 40 → SyrOddCycleAny 9 1 k → False) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ 40 → ∀ c : SyrOddCycleAny 9 (-1) k, k = 1 ∧ ∃ i₀, c.x i₀ = 1) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ 40 → SyrOddCycleAny 11 1 k → False) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ 40 → SyrOddCycleAny 11 (-1) k → False) := by
  have hd : decide ((-1 : ℤ) = 1) = false := by decide
  let tiles11Lo : List (ℕ × ℕ) := [(5, 1)]
  let tiles11A : List (ℕ × ℕ) := [(7, 63), (7, 319), (7, 575), (7, 831)]
  let tiles11B : List (ℕ × ℕ) := [(7, 1087), (7, 1343), (7, 1599), (7, 1855)]
  let tiles11C : List (ℕ × ℕ) :=
    [(6, 2111), (6, 2239), (6, 2367), (6, 2495), (6, 2623), (6, 2751), (6, 2879)]
  let tiles11D : List (ℕ × ℕ) :=
    [(6, 3007), (6, 3135), (6, 3263), (6, 3391), (6, 3519), (6, 3647), (6, 3775)]
  let tiles11E : List (ℕ × ℕ) :=
    [(6, 3903), (6, 4031), (6, 4159), (6, 4287), (6, 4415), (6, 4543), (6, 4671)]
  let tiles11Hi : List (ℕ × ℕ) := tiles11A ++ tiles11B ++ tiles11C ++ tiles11D ++ tiles11E
  have hb11_ex : checkBminRangeExceptFast 11 true 63 40 [37] 6 = true := by decide
  have hb11_37 : checkBminFast 11 true 4711 37 = true := by decide
  have hcov11_lo : coversOddRange 1 63 tiles11Lo = true := by decide
  have hcov11_hi : coversOddRange 63 4711 tiles11Hi = true := by decide
  have t11_lo0 : checkOddTree 11 true 14 3 [] 5 1 = true := by decide
  have htiles11_lo : ∀ p ∈ tiles11Lo, checkOddTree 11 true 14 3 [] p.1 p.2 = true := by
    intro p hp; simp only [tiles11Lo, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp; exact t11_lo0
  have htiles11_hi : ∀ p ∈ tiles11Hi, checkOddTree 11 true 19 2 [] p.1 p.2 = true := by
    refine checkOddTiles_sound tiles11Hi ?_
    dsimp only [tiles11Hi]
    rw [checkOddTiles_append, checkOddTiles_append, checkOddTiles_append, checkOddTiles_append,
      eleven_plus_tilesA_ok, eleven_plus_tilesB_ok, eleven_plus_tilesC_ok,
      eleven_plus_tilesD_ok, eleven_plus_tilesE_ok]
    rfl
  have h9m_1 : syrStepFast 9 false 1 = 1 := by decide
  have h11_16 : (11 : ℕ) < 2 ^ 4 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk1 hk40 c
    have hpa : 9 ^ k < 2 ^ 256 := by
      calc 9 ^ k ≤ 9 ^ 40 := Nat.pow_le_pow_right (by decide) hk40
        _ < (2 ^ 4) ^ 40 := Nat.pow_lt_pow_left (by decide) (by decide)
        _ = 2 ^ 160 := by rw [← pow_mul]
        _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by decide)
    obtain ⟨i₀, _, hmem⟩ := checkDirectSignAuto_sound (by decide) (Or.inl rfl) hk1 hk40
      (by decide) (by omega) hpa (by decide) (by omega) nine_plus_le_40_ok c
    simp at hmem
  · intro k hk1 hk40 c
    have hpa : 9 ^ k < 2 ^ 256 := by
      calc 9 ^ k ≤ 9 ^ 40 := Nat.pow_le_pow_right (by decide) hk40
        _ < (2 ^ 4) ^ 40 := Nat.pow_lt_pow_left (by decide) (by decide)
        _ = 2 ^ 160 := by rw [← pow_mul]
        _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by decide)
    have h9m' : checkDirectSignAuto 9 (decide ((-1 : ℤ) = 1)) 40 6 7 14 3 [1] = true := by
      simpa [hd] using nine_minus_le_40_ok
    obtain ⟨i₀, _, hmem⟩ := checkDirectSignAuto_sound (by decide) (Or.inr rfl) hk1 hk40
      (by decide) (by omega) hpa (by decide) (by omega) h9m' c
    have hx1 : c.x i₀ = 1 := by simpa using hmem
    exact ⟨(syrOddCycleAny_fixed1_eq (by decide) (Or.inr rfl) (by simpa [hd] using h9m_1) c i₀ hx1).1,
      i₀, hx1⟩
  · intro k hk1 hk40 c
    have hpa : 11 ^ k < 2 ^ 256 := by
      calc 11 ^ k ≤ 11 ^ 40 := Nat.pow_le_pow_right (by decide) hk40
        _ < (2 ^ 4) ^ 40 := Nat.pow_lt_pow_left h11_16 (by decide)
        _ = 2 ^ 160 := by rw [← pow_mul]
        _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by decide)
    by_cases hk37 : k = 37
    · subst hk37
      obtain ⟨i₀, _, hmem⟩ := syrOddCycleAny_min_twoBand_covers (by decide) (Or.inl rfl) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hpa
        hb11_37 hcov11_lo htiles11_lo hcov11_hi htiles11_hi c
      simp at hmem
    · have hns : k ∉ ([37] : List ℕ) := by simp [hk37]
      have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, c.hk⟩, Finset.mem_univ _⟩
      obtain ⟨i₀, _, hi0_min⟩ := Finset.exists_min_image Finset.univ c.x hne
      have hi0_all : ∀ j : Fin k, c.x i₀ ≤ c.x j := fun j => hi0_min j (Finset.mem_univ j)
      obtain ⟨i_lt, hi_lt⟩ := syrOddCycleAny_min_lt_fast_except (by decide) (Or.inl rfl) (by decide)
        hk1 hk40 (by decide) (by omega) hpa hns hb11_ex c
      have hx0_lt : c.x i₀ < 63 := lt_of_le_of_lt (hi0_all i_lt) hi_lt
      have hok := coversOddRange_sound tiles11Lo 1 63 hcov11_lo htiles11_lo (c.x i₀)
        (c.hx_pos i₀) (c.hx_odd i₀) hx0_lt
      have hmem := syrOddCycleAny_min_is_allowed (by decide) (Or.inl rfl) (by decide) hk1 (by omega)
        c hi0_all hok
      simp at hmem
  · intro k hk1 hk40 c
    have hpa : 11 ^ k < 2 ^ 256 := by
      calc 11 ^ k ≤ 11 ^ 40 := Nat.pow_le_pow_right (by decide) hk40
        _ < (2 ^ 4) ^ 40 := Nat.pow_lt_pow_left h11_16 (by decide)
        _ = 2 ^ 160 := by rw [← pow_mul]
        _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by decide)
    have h11m' : checkDirectSignAuto 11 (decide ((-1 : ℤ) = 1)) 40 6 7 14 3 [] = true := by
      simpa [hd] using eleven_minus_le_40_ok
    obtain ⟨i₀, _, hmem⟩ := checkDirectSignAuto_sound (by decide) (Or.inr rfl) hk1 hk40
      (by decide) (by omega) hpa (by decide) (by omega) h11m' c
    simp at hmem

/-- **Certification 5 (`[21..59]` `20` Odd Moduli / `40` Sign-Cases `1 ≤ C.K ≤ 15`, `[DT1] + [DU3]`)**:
Across ALL `40` sign-cases `21 ≤ a ≤ 59` (`a` odd, `b ∈ {±1}`) and ALL `1 ≤ k ≤ 15` over `ℕ`:
- `31x + 1` and `33x - 1` have ONLY `{1}` (`k = 1`),
- ALL OTHER `38` sign-cases have `SyrOddCycleAny a b k → False`! -/
theorem twenty_one_to_fifty_nine_le_15_complete :
    (∀ a : ℕ, 21 ≤ a → a ≤ 59 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ k : ℕ, 1 ≤ k → k ≤ 15 → ∀ c : SyrOddCycleAny a b k,
        ((a = 31 ∧ b = 1) ∨ (a = 33 ∧ b = -1)) ∧ k = 1 ∧ ∃ i₀, c.x i₀ = 1) ∧
    (∀ a : ℕ, 21 ≤ a → a ≤ 59 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ¬ ((a = 31 ∧ b = 1) ∨ (a = 33 ∧ b = -1)) →
      ∀ k : ℕ, 1 ≤ k → k ≤ 15 → SyrOddCycleAny a b k → False) := by
  let allowedOf : ℕ → Bool → List ℕ := fun a isPlus =>
    if (a == 31 && isPlus) || (a == 33 && !isPlus) then [1] else []
  let P : ℕ → Bool := fun j =>
    let a := 2 * j + 21
    if a ≤ 59 then
      checkDirectSignAuto a true 15 4 7 15 1 (allowedOf a true) &&
      checkDirectSignAuto a false 15 4 7 15 1 (allowedOf a false)
    else true
  have t0 : allTree P 2 0 = true := by decide
  have t1 : allTree P 2 4 = true := by decide
  have t2 : allTree P 2 8 = true := by decide
  have t3 : allTree P 2 12 = true := by decide
  have t4 : allTree P 2 16 = true := by decide
  have hall : ∀ j < 20, P j = true := by
    intro j hj
    have hsplit : j < 4 ∨ (4 ≤ j ∧ j < 8) ∨ (8 ≤ j ∧ j < 12) ∨
        (12 ≤ j ∧ j < 16) ∨ (16 ≤ j ∧ j < 20) := by omega
    rcases hsplit with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simpa using allTree_sound P 2 0 t0 j h
    · have := allTree_sound P 2 4 t1 (j - 4) (by omega)
      rwa [show 4 + (j - 4) = j by omega] at this
    · have := allTree_sound P 2 8 t2 (j - 8) (by omega)
      rwa [show 8 + (j - 8) = j by omega] at this
    · have := allTree_sound P 2 12 t3 (j - 12) (by omega)
      rwa [show 12 + (j - 12) = j by omega] at this
    · have := allTree_sound P 2 16 t4 (j - 16) (by omega)
      rwa [show 16 + (j - 16) = j by omega] at this
  have h31 : syrStepFast 31 true 1 = 1 := by decide
  have h33 : syrStepFast 33 false 1 = 1 := by decide
  have hd : decide ((-1 : ℤ) = 1) = false := by decide
  have h59_6 : (59 : ℕ) < 2 ^ 6 := by decide
  have hmain : ∀ a : ℕ, 21 ≤ a → a ≤ 59 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ k : ℕ, 1 ≤ k → k ≤ 15 → ∀ c : SyrOddCycleAny a b k,
        ((a = 31 ∧ b = 1) ∨ (a = 33 ∧ b = -1)) ∧ k = 1 ∧ ∃ i₀, c.x i₀ = 1 := by
    intro a ha21 ha59 ha_odd b hb k hk1 hk15 c
    have hpa : a ^ k < 2 ^ 256 := by
      calc a ^ k ≤ 59 ^ k := Nat.pow_le_pow_left ha59 k
        _ ≤ 59 ^ 15 := Nat.pow_le_pow_right (by decide) hk15
        _ < (2 ^ 6) ^ 15 := Nat.pow_lt_pow_left h59_6 (by decide)
        _ = 2 ^ 90 := by rw [← pow_mul]
        _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by decide)
    let j := (a - 21) / 2
    have hj_lt : j < 20 := by omega
    have ha_eq : 2 * j + 21 = a := by omega
    have hpj := hall j hj_lt
    dsimp [P] at hpj
    rw [ha_eq] at hpj
    simp only [ha59, ↓reduceIte, Bool.and_eq_true] at hpj
    have hchk : checkDirectSignAuto a (decide (b = 1)) 15 4 7 15 1
        (allowedOf a (decide (b = 1))) = true := by
      rcases hb with rfl | rfl
      · simpa using hpj.1
      · simpa [hd] using hpj.2
    obtain ⟨i₀, _, hmem⟩ := checkDirectSignAuto_sound (by omega) hb hk1 hk15
      (by decide) (by omega) hpa (by decide) (by omega) hchk c
    by_cases hhit : (a = 31 ∧ b = 1) ∨ (a = 33 ∧ b = -1)
    · have hal : allowedOf a (decide (b = 1)) = [1] := by
        rcases hhit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [allowedOf]
      rw [hal] at hmem
      have hx1 : c.x i₀ = 1 := by simpa using hmem
      rcases hhit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨Or.inl ⟨rfl, rfl⟩,
          (syrOddCycleAny_fixed1_eq (by decide) (Or.inl rfl) h31 c i₀ hx1).1, i₀, hx1⟩
      · exact ⟨Or.inr ⟨rfl, rfl⟩,
          (syrOddCycleAny_fixed1_eq (by decide) (Or.inr rfl) (by simpa [hd] using h33) c i₀ hx1).1,
          i₀, hx1⟩
    · have hal : allowedOf a (decide (b = 1)) = [] := by
        dsimp [allowedOf]
        have hf : ((a == 31 && decide (b = 1)) || (a == 33 && !decide (b = 1))) = false := by
          rcases hb with rfl | rfl
          · simp only [decide_true, Bool.not_true, Bool.and_false, Bool.or_false,
              Bool.and_true, beq_eq_false_iff_ne]
            intro h; exact hhit (Or.inl ⟨h, rfl⟩)
          · simp only [hd, Bool.and_false, Bool.not_false, Bool.and_true, Bool.false_or,
              beq_eq_false_iff_ne]
            intro h; exact hhit (Or.inr ⟨h, rfl⟩)
        rw [hf]; rfl
      rw [hal] at hmem
      simp at hmem
  refine ⟨hmain, fun a ha21 ha59 ha_odd b hb hnot k hk1 hk15 c => ?_⟩
  exact absurd (hmain a ha21 ha59 ha_odd b hb k hk1 hk15 c).1 hnot

/-- `AxbMCycle` direct-return summary across §2 (`5±` `≤ 100`, `9±/11±` `≤ 40`, `[21..59]` `≤ 15`). -/
theorem direct_return_hundred_axbMCycle_summary :
    (∀ k, 1 ≤ k → k ≤ 100 → ∀ m, ∀ C : AxbMCycle 5 1 m, C.K = k →
      (∀ t, 0 < t → t < C.S → compIterPM 5 1 t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) →
      C.K = 2 ∨ C.K = 3) ∧
    (∀ k, 1 ≤ k → k ≤ 100 → ∀ m, ∀ C : AxbMCycle 5 (-1) m, C.K = k →
      (∀ t, 0 < t → t < C.S → compIterPM 5 (-1) t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) →
      C.K = 1) ∧
    (∀ k, 1 ≤ k → k ≤ 40 → ∀ m, ∀ C : AxbMCycle 9 1 m, C.K = k →
      (∀ t, 0 < t → t < C.S → compIterPM 9 1 t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) →
      False) ∧
    (∀ k, 1 ≤ k → k ≤ 40 → ∀ m, ∀ C : AxbMCycle 11 1 m, C.K = k →
      (∀ t, 0 < t → t < C.S → compIterPM 11 1 t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) →
      False) ∧
    (∀ a, 21 ≤ a → a ≤ 59 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ k, 1 ≤ k → k ≤ 15 → ∀ m, ∀ C : AxbMCycle a b m, C.K = k →
      (∀ t, 0 < t → t < C.S → compIterPM a b t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) →
      ((a = 31 ∧ b = 1) ∨ (a = 33 ∧ b = -1)) ∧ C.K = 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k hk1 hk100 m C hK hmin
    have hc := axbMCycle_to_syrOddCycleAny_of_minPeriod (by decide) (by decide) (Or.inl rfl) C hmin
    rw [hK] at hc
    rcases five_plus_one_le_100_complete k hk1 hk100 hc with ⟨h2, _⟩ | ⟨h3, _⟩ | ⟨h3, _⟩
    · exact Or.inl (hK.trans h2)
    · exact Or.inr (hK.trans h3)
    · exact Or.inr (hK.trans h3)
  · intro k hk1 hk100 m C hK hmin
    have hc := axbMCycle_to_syrOddCycleAny_of_minPeriod (by decide) (by decide) (Or.inr rfl) C hmin
    rw [hK] at hc
    exact hK.trans (five_minus_one_le_100_complete k hk1 hk100 hc).1
  · intro k hk1 hk40 m C hK hmin
    have hc := axbMCycle_to_syrOddCycleAny_of_minPeriod (by decide) (by decide) (Or.inl rfl) C hmin
    rw [hK] at hc
    exact nine_eleven_le_40_complete.1 k hk1 hk40 hc
  · intro k hk1 hk40 m C hK hmin
    have hc := axbMCycle_to_syrOddCycleAny_of_minPeriod (by decide) (by decide) (Or.inl rfl) C hmin
    rw [hK] at hc
    exact nine_eleven_le_40_complete.2.2.1 k hk1 hk40 hc
  · intro a ha21 ha59 ha_odd b hb k hk1 hk15 m C hK hmin
    have hc := axbMCycle_to_syrOddCycleAny_of_minPeriod (by omega) ha_odd hb C hmin
    rw [hK] at hc
    obtain ⟨hhit, hk_eq, _⟩ := twenty_one_to_fifty_nine_le_15_complete.1 a ha21 ha59 ha_odd b hb k hk1 hk15 hc
    exact ⟨hhit, hK.trans hk_eq⟩

end DirectReturnHundred

/-!
## §3. Direct-Return `1 ≤ C.K ≤ 10` Across `[61..201]` (`71` Moduli, `142` Signs, Ramanujan–Nagell `{27,611}, {35,99}`)
-/

section DirectReturnSixtyToTwoHundred

/-- Allowed minimal-element list for `[61..101]`: `63x + 1` and `65x - 1` allow `{1}`. -/
def allowed61To101 (a : ℕ) (isPlus : Bool) : List ℕ :=
  if (a == 63 && isPlus) || (a == 65 && !isPlus) then [1] else []

/-- Per-modulus checker `j ↦ 2 * j + 61` (`0 ≤ j ≤ 20`) at `1 ≤ k ≤ 10`, `B ≤ 512`. -/
def check61ModIdx (j : ℕ) : Bool :=
  let a := 2 * j + 61
  if a ≤ 101 then
    checkDirectSignAuto a true 10 4 8 10 1 (allowed61To101 a true) &&
    checkDirectSignAuto a false 10 4 8 10 1 (allowed61To101 a false)
  else true

private lemma sixty_one_chunk0_ok : allTree check61ModIdx 2 0 = true := by decide
private lemma sixty_one_chunk1_ok : allTree check61ModIdx 2 4 = true := by decide
private lemma sixty_one_chunk2_ok : allTree check61ModIdx 2 8 = true := by decide
private lemma sixty_one_chunk3_ok : allTree check61ModIdx 2 12 = true := by decide
private lemma sixty_one_chunk4_ok : allTree check61ModIdx 2 16 = true := by decide
private lemma sixty_one_chunk5_ok : check61ModIdx 20 = true := by decide

/-- **Certification 6 (`[61..101]` `21` Odd Moduli / `42` Sign-Cases `1 ≤ C.K ≤ 10`, `[DV4]`)**:
Across ALL `42` sign-cases `61 ≤ a ≤ 101` (`a` odd, `b ∈ {±1}`) and ALL `1 ≤ k ≤ 10` over `ℕ`:
- `63x + 1` and `65x - 1` have ONLY `{1}` (`k = 1`),
- ALL OTHER `40` sign-cases have `SyrOddCycleAny a b k → False`! -/
theorem sixty_one_to_one_hundred_one_le_10_complete :
    (∀ a : ℕ, 61 ≤ a → a ≤ 101 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ k : ℕ, 1 ≤ k → k ≤ 10 → ∀ c : SyrOddCycleAny a b k,
        ((a = 63 ∧ b = 1) ∨ (a = 65 ∧ b = -1)) ∧ k = 1 ∧ ∃ i₀, c.x i₀ = 1) ∧
    (∀ a : ℕ, 61 ≤ a → a ≤ 101 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ¬ ((a = 63 ∧ b = 1) ∨ (a = 65 ∧ b = -1)) →
      ∀ k : ℕ, 1 ≤ k → k ≤ 10 → SyrOddCycleAny a b k → False) := by
  have hall : ∀ j < 21, check61ModIdx j = true := by
    intro j hj
    have hsplit : j < 4 ∨ (4 ≤ j ∧ j < 8) ∨ (8 ≤ j ∧ j < 12) ∨
        (12 ≤ j ∧ j < 16) ∨ (16 ≤ j ∧ j < 20) ∨ j = 20 := by omega
    rcases hsplit with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | rfl
    · simpa using allTree_sound check61ModIdx 2 0 sixty_one_chunk0_ok j h
    · have := allTree_sound check61ModIdx 2 4 sixty_one_chunk1_ok (j - 4) (by omega)
      rwa [show 4 + (j - 4) = j by omega] at this
    · have := allTree_sound check61ModIdx 2 8 sixty_one_chunk2_ok (j - 8) (by omega)
      rwa [show 8 + (j - 8) = j by omega] at this
    · have := allTree_sound check61ModIdx 2 12 sixty_one_chunk3_ok (j - 12) (by omega)
      rwa [show 12 + (j - 12) = j by omega] at this
    · have := allTree_sound check61ModIdx 2 16 sixty_one_chunk4_ok (j - 16) (by omega)
      rwa [show 16 + (j - 16) = j by omega] at this
    · exact sixty_one_chunk5_ok
  have h63 : syrStepFast 63 true 1 = 1 := by decide
  have h65 : syrStepFast 65 false 1 = 1 := by decide
  have hd : decide ((-1 : ℤ) = 1) = false := by decide
  have h101_7 : (101 : ℕ) < 2 ^ 7 := by decide
  have hmain : ∀ a : ℕ, 61 ≤ a → a ≤ 101 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ k : ℕ, 1 ≤ k → k ≤ 10 → ∀ c : SyrOddCycleAny a b k,
        ((a = 63 ∧ b = 1) ∨ (a = 65 ∧ b = -1)) ∧ k = 1 ∧ ∃ i₀, c.x i₀ = 1 := by
    intro a ha61 ha101 ha_odd b hb k hk1 hk10 c
    have hpa : a ^ k < 2 ^ 256 := by
      calc a ^ k ≤ 101 ^ k := Nat.pow_le_pow_left ha101 k
        _ ≤ 101 ^ 10 := Nat.pow_le_pow_right (by decide) hk10
        _ < (2 ^ 7) ^ 10 := Nat.pow_lt_pow_left h101_7 (by decide)
        _ = 2 ^ 70 := by rw [← pow_mul]
        _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by decide)
    let j := (a - 61) / 2
    have hj_lt : j < 21 := by omega
    have ha_eq : 2 * j + 61 = a := by omega
    have hpj := hall j hj_lt
    dsimp [check61ModIdx] at hpj
    rw [ha_eq] at hpj
    simp only [ha101, ↓reduceIte, Bool.and_eq_true] at hpj
    have hchk : checkDirectSignAuto a (decide (b = 1)) 10 4 8 10 1
        (allowed61To101 a (decide (b = 1))) = true := by
      rcases hb with rfl | rfl
      · simpa using hpj.1
      · simpa [hd] using hpj.2
    obtain ⟨i₀, _, hmem⟩ := checkDirectSignAuto_sound (by omega) hb hk1 hk10
      (by decide) (by omega) hpa (by decide) (by omega) hchk c
    by_cases hhit : (a = 63 ∧ b = 1) ∨ (a = 65 ∧ b = -1)
    · have hal : allowed61To101 a (decide (b = 1)) = [1] := by
        rcases hhit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [allowed61To101]
      rw [hal] at hmem
      have hx1 : c.x i₀ = 1 := by simpa using hmem
      rcases hhit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨Or.inl ⟨rfl, rfl⟩,
          (syrOddCycleAny_fixed1_eq (by decide) (Or.inl rfl) h63 c i₀ hx1).1, i₀, hx1⟩
      · exact ⟨Or.inr ⟨rfl, rfl⟩,
          (syrOddCycleAny_fixed1_eq (by decide) (Or.inr rfl) (by simpa [hd] using h65) c i₀ hx1).1,
          i₀, hx1⟩
    · have hal : allowed61To101 a (decide (b = 1)) = [] := by
        dsimp [allowed61To101]
        have hf : ((a == 63 && decide (b = 1)) || (a == 65 && !decide (b = 1))) = false := by
          rcases hb with rfl | rfl
          · simp only [decide_true, Bool.not_true, Bool.and_false, Bool.or_false,
              Bool.and_true, beq_eq_false_iff_ne]
            intro h; exact hhit (Or.inl ⟨h, rfl⟩)
          · simp only [hd, Bool.and_false, Bool.not_false, Bool.and_true, Bool.false_or,
              beq_eq_false_iff_ne]
            intro h; exact hhit (Or.inr ⟨h, rfl⟩)
        rw [hf]; rfl
      rw [hal] at hmem
      simp at hmem
  refine ⟨hmain, fun a ha61 ha101 ha_odd b hb hnot k hk1 hk10 c => ?_⟩
  exact absurd (hmain a ha61 ha101 ha_odd b hb k hk1 hk10 c).1 hnot

/-- Allowed minimal-element list for `[103..201]`: `{1}` for `127+, 129-`;
Ramanujan–Nagell `{27, 611}` and `{35, 99}` minimal seeds `[27, 35]` for `181x + 1`. -/
def allowed103To201 (a : ℕ) (isPlus : Bool) : List ℕ :=
  if (a == 127 && isPlus) || (a == 129 && !isPlus) then [1]
  else if a == 181 && isPlus then [27, 35]
  else []

/-- Per-modulus checker `j ↦ 2 * j + 103` (`0 ≤ j ≤ 49`) at `1 ≤ k ≤ 10`, `B ≤ 512`. -/
def check103ModIdx (j : ℕ) : Bool :=
  let a := 2 * j + 103
  if a ≤ 201 then
    checkDirectSignAuto a true 10 4 8 10 1 (allowed103To201 a true) &&
    checkDirectSignAuto a false 10 4 8 10 1 (allowed103To201 a false)
  else true

private lemma hundred_three_chunk0_ok : allTree check103ModIdx 3 0 = true := by decide
private lemma hundred_three_chunk1_ok : allTree check103ModIdx 3 8 = true := by decide
private lemma hundred_three_chunk2_ok : allTree check103ModIdx 3 16 = true := by decide
private lemma hundred_three_chunk3_ok : allTree check103ModIdx 3 24 = true := by decide
private lemma hundred_three_chunk4_ok : allTree check103ModIdx 3 32 = true := by decide
private lemma hundred_three_chunk5_ok : allTree check103ModIdx 3 40 = true := by decide
private lemma hundred_three_chunk6_ok : check103ModIdx 48 = true ∧ check103ModIdx 49 = true := by
  decide

/-- **Certification 7 (`[103..201]` `50` Odd Moduli / `100` Sign-Cases `1 ≤ C.K ≤ 10`, `[DW2]`)**:
Across ALL `100` sign-cases `103 ≤ a ≤ 201` (`a` odd, `b ∈ {±1}`) and ALL `1 ≤ k ≤ 10` over `ℕ`:
- `127x + 1` and `129x - 1` have ONLY `{1}` (`k = 1`),
- `181x + 1` has ONLY the two Ramanujan–Nagell `2`-cycles `{27, 611}` and `{35, 99}` (`k = 2`),
- ALL OTHER `97` sign-cases have `SyrOddCycleAny a b k → False`! -/
theorem one_hundred_three_to_two_hundred_one_le_10_complete :
    (∀ a : ℕ, 103 ≤ a → a ≤ 201 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ k : ℕ, 1 ≤ k → k ≤ 10 → ∀ c : SyrOddCycleAny a b k,
        (((a = 127 ∧ b = 1) ∨ (a = 129 ∧ b = -1)) ∧ k = 1 ∧ ∃ i₀, c.x i₀ = 1) ∨
        (a = 181 ∧ b = 1 ∧ k = 2 ∧
          ((∃ i₀, c.x i₀ = 27 ∧ c.x (nextIdx c.hk i₀) = 611) ∨
           (∃ i₀, c.x i₀ = 35 ∧ c.x (nextIdx c.hk i₀) = 99)))) ∧
    (∀ a : ℕ, 103 ≤ a → a ≤ 201 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ¬ ((a = 127 ∧ b = 1) ∨ (a = 129 ∧ b = -1) ∨ (a = 181 ∧ b = 1)) →
      ∀ k : ℕ, 1 ≤ k → k ≤ 10 → SyrOddCycleAny a b k → False) := by
  have hall : ∀ j < 50, check103ModIdx j = true := by
    intro j hj
    have hsplit : j < 8 ∨ (8 ≤ j ∧ j < 16) ∨ (16 ≤ j ∧ j < 24) ∨ (24 ≤ j ∧ j < 32) ∨
        (32 ≤ j ∧ j < 40) ∨ (40 ≤ j ∧ j < 48) ∨ j = 48 ∨ j = 49 := by omega
    rcases hsplit with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | rfl | rfl
    · simpa using allTree_sound check103ModIdx 3 0 hundred_three_chunk0_ok j h
    · have := allTree_sound check103ModIdx 3 8 hundred_three_chunk1_ok (j - 8) (by omega)
      rwa [show 8 + (j - 8) = j by omega] at this
    · have := allTree_sound check103ModIdx 3 16 hundred_three_chunk2_ok (j - 16) (by omega)
      rwa [show 16 + (j - 16) = j by omega] at this
    · have := allTree_sound check103ModIdx 3 24 hundred_three_chunk3_ok (j - 24) (by omega)
      rwa [show 24 + (j - 24) = j by omega] at this
    · have := allTree_sound check103ModIdx 3 32 hundred_three_chunk4_ok (j - 32) (by omega)
      rwa [show 32 + (j - 32) = j by omega] at this
    · have := allTree_sound check103ModIdx 3 40 hundred_three_chunk5_ok (j - 40) (by omega)
      rwa [show 40 + (j - 40) = j by omega] at this
    · exact hundred_three_chunk6_ok.1
    · exact hundred_three_chunk6_ok.2
  have h127 : syrStepFast 127 true 1 = 1 := by decide
  have h129 : syrStepFast 129 false 1 = 1 := by decide
  have h181_27 : syrStepFast 181 true 27 = 611 ∧ (syrStepFast 181 true)^[2] 27 = 27 := by decide
  have h181_35 : syrStepFast 181 true 35 = 99 ∧ (syrStepFast 181 true)^[2] 35 = 35 := by decide
  have hd : decide ((-1 : ℤ) = 1) = false := by decide
  have h201_8 : (201 : ℕ) < 2 ^ 8 := by decide
  have hmain : ∀ a : ℕ, 103 ≤ a → a ≤ 201 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ k : ℕ, 1 ≤ k → k ≤ 10 → ∀ c : SyrOddCycleAny a b k,
        (((a = 127 ∧ b = 1) ∨ (a = 129 ∧ b = -1)) ∧ k = 1 ∧ ∃ i₀, c.x i₀ = 1) ∨
        (a = 181 ∧ b = 1 ∧ k = 2 ∧
          ((∃ i₀, c.x i₀ = 27 ∧ c.x (nextIdx c.hk i₀) = 611) ∨
           (∃ i₀, c.x i₀ = 35 ∧ c.x (nextIdx c.hk i₀) = 99))) := by
    intro a ha103 ha201 ha_odd b hb k hk1 hk10 c
    have hpa : a ^ k < 2 ^ 256 := by
      calc a ^ k ≤ 201 ^ k := Nat.pow_le_pow_left ha201 k
        _ ≤ 201 ^ 10 := Nat.pow_le_pow_right (by decide) hk10
        _ < (2 ^ 8) ^ 10 := Nat.pow_lt_pow_left h201_8 (by decide)
        _ = 2 ^ 80 := by rw [← pow_mul]
        _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by decide)
    let j := (a - 103) / 2
    have hj_lt : j < 50 := by omega
    have ha_eq : 2 * j + 103 = a := by omega
    have hpj := hall j hj_lt
    dsimp [check103ModIdx] at hpj
    rw [ha_eq] at hpj
    simp only [ha201, ↓reduceIte, Bool.and_eq_true] at hpj
    have hchk : checkDirectSignAuto a (decide (b = 1)) 10 4 8 10 1
        (allowed103To201 a (decide (b = 1))) = true := by
      rcases hb with rfl | rfl
      · simpa using hpj.1
      · simpa [hd] using hpj.2
    obtain ⟨i₀, _, hmem⟩ := checkDirectSignAuto_sound (by omega) hb hk1 hk10
      (by decide) (by omega) hpa (by decide) (by omega) hchk c
    by_cases h1 : (a = 127 ∧ b = 1) ∨ (a = 129 ∧ b = -1)
    · have hal : allowed103To201 a (decide (b = 1)) = [1] := by
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [allowed103To201]
      rw [hal] at hmem
      have hx1 : c.x i₀ = 1 := by simpa using hmem
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨Or.inl ⟨rfl, rfl⟩,
          (syrOddCycleAny_fixed1_eq (by decide) (Or.inl rfl) h127 c i₀ hx1).1, i₀, hx1⟩
      · exact Or.inl ⟨Or.inr ⟨rfl, rfl⟩,
          (syrOddCycleAny_fixed1_eq (by decide) (Or.inr rfl) (by simpa [hd] using h129) c i₀ hx1).1,
          i₀, hx1⟩
    · by_cases h181 : a = 181 ∧ b = 1
      · rcases h181 with ⟨rfl, rfl⟩
        have hal : allowed103To201 181 (decide ((1 : ℤ) = 1)) = [27, 35] := by decide
        rw [hal] at hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with hx27 | hx35
        · have hper := syrOddCycleAny_period_eq_of_orbit (by decide) (Or.inl rfl) c 2 (by decide)
            (fun r hr1 hr2 => by
              have hr_eq : r = 1 := by omega
              subst hr_eq; rw [hx27]; simp [h181_27.1])
            (by rw [hx27]; exact h181_27.2)
          have hk_eq : k = 2 := hper.1
          right
          refine ⟨rfl, rfl, hk_eq, Or.inl ⟨i₀, hx27, ?_⟩⟩
          have hnxt : nextIdx c.hk i₀ = shiftIdx c.hk i₀ 1 := by ext; dsimp [nextIdx, shiftIdx]
          rw [hnxt]
          have hs := hper.2 ⟨1, by omega⟩; dsimp only at hs
          simpa [hx27, h181_27.1] using hs
        · have hper := syrOddCycleAny_period_eq_of_orbit (by decide) (Or.inl rfl) c 2 (by decide)
            (fun r hr1 hr2 => by
              have hr_eq : r = 1 := by omega
              subst hr_eq; rw [hx35]; simp [h181_35.1])
            (by rw [hx35]; exact h181_35.2)
          have hk_eq : k = 2 := hper.1
          right
          refine ⟨rfl, rfl, hk_eq, Or.inr ⟨i₀, hx35, ?_⟩⟩
          have hnxt : nextIdx c.hk i₀ = shiftIdx c.hk i₀ 1 := by ext; dsimp [nextIdx, shiftIdx]
          rw [hnxt]
          have hs := hper.2 ⟨1, by omega⟩; dsimp only at hs
          simpa [hx35, h181_35.1] using hs
      · have hal : allowed103To201 a (decide (b = 1)) = [] := by
          dsimp [allowed103To201]
          have hf1 : ((a == 127 && decide (b = 1)) || (a == 129 && !decide (b = 1))) = false := by
            rcases hb with rfl | rfl
            · simp only [decide_true, Bool.not_true, Bool.and_false, Bool.or_false,
                Bool.and_true, beq_eq_false_iff_ne]
              intro h; exact h1 (Or.inl ⟨h, rfl⟩)
            · simp only [hd, Bool.and_false, Bool.not_false, Bool.and_true, Bool.false_or,
                beq_eq_false_iff_ne]
              intro h; exact h1 (Or.inr ⟨h, rfl⟩)
          have hf2 : (a == 181 && decide (b = 1)) = false := by
            rcases hb with rfl | rfl
            · simp only [decide_true, Bool.and_true, beq_eq_false_iff_ne]
              intro h; exact h181 ⟨h, rfl⟩
            · simp
          rw [hf1, hf2]; rfl
        rw [hal] at hmem
        simp at hmem
  refine ⟨hmain, fun a ha103 ha201 ha_odd b hb hnot k hk1 hk10 c => ?_⟩
  rcases hmain a ha103 ha201 ha_odd b hb k hk1 hk10 c with ⟨h1, _⟩ | ⟨ha, hb1, _⟩
  · rcases h1 with h1 | h1
    · exact hnot (Or.inl h1)
    · exact hnot (Or.inr (Or.inl h1))
  · exact hnot (Or.inr (Or.inr ⟨ha, hb1⟩))

/-- `AxbMCycle` direct-return summary across §3 (`[61..201]` `71` moduli / `142` signs, `1 ≤ C.K ≤ 10`). -/
theorem direct_return_sixty_to_two_hundred_axbMCycle_summary :
    (∀ a, 61 ≤ a → a ≤ 101 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ k, 1 ≤ k → k ≤ 10 → ∀ m, ∀ C : AxbMCycle a b m, C.K = k →
      (∀ t, 0 < t → t < C.S → compIterPM a b t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) →
      ((a = 63 ∧ b = 1) ∨ (a = 65 ∧ b = -1)) ∧ C.K = 1) ∧
    (∀ a, 103 ≤ a → a ≤ 201 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ k, 1 ≤ k → k ≤ 10 → ∀ m, ∀ C : AxbMCycle a b m, C.K = k →
      (∀ t, 0 < t → t < C.S → compIterPM a b t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) →
      (((a = 127 ∧ b = 1) ∨ (a = 129 ∧ b = -1)) ∧ C.K = 1) ∨
      (a = 181 ∧ b = 1 ∧ C.K = 2)) := by
  refine ⟨?_, ?_⟩
  · intro a ha61 ha101 ha_odd b hb k hk1 hk10 m C hK hmin
    have hc := axbMCycle_to_syrOddCycleAny_of_minPeriod (by omega) ha_odd hb C hmin
    rw [hK] at hc
    obtain ⟨hhit, hk_eq, _⟩ :=
      sixty_one_to_one_hundred_one_le_10_complete.1 a ha61 ha101 ha_odd b hb k hk1 hk10 hc
    exact ⟨hhit, hK.trans hk_eq⟩
  · intro a ha103 ha201 ha_odd b hb k hk1 hk10 m C hK hmin
    have hc := axbMCycle_to_syrOddCycleAny_of_minPeriod (by omega) ha_odd hb C hmin
    rw [hK] at hc
    rcases one_hundred_three_to_two_hundred_one_le_10_complete.1
        a ha103 ha201 ha_odd b hb k hk1 hk10 hc with ⟨hhit, hk_eq, _⟩ | ⟨ha, hb1, hk_eq, _⟩
    · exact Or.inl ⟨hhit, hK.trans hk_eq⟩
    · exact Or.inr ⟨ha, hb1, hK.trans hk_eq⟩

end DirectReturnSixtyToTwoHundred

/-!
## §4. Certified `mod 4096` & `mod 8192` Sound Drop-Sieves (`[DT2] + [DU2] + [DV1]`) & Master Capstone
-/

section Mod4096And8192DropSieve

/-- Jointly divide an even affine state `(c, d)` (`c*q + d`) by `2` while both remain even. -/
def halveBothWhileEven : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, c, d => (c, d)
  | fuel + 1, c, d =>
    if c % 2 = 0 ∧ d % 2 = 0 then halveBothWhileEven fuel (c / 2) (d / 2)
    else (c, d)

/-- Soundness of `halveBothWhileEven` preserving exact `compIterPM 3 b` trajectories on `c*q + d`. -/
private lemma halveBothWhileEven_spec {b : ℤ} (_hb : b = 1 ∨ b = -1) (q : ℕ) :
    ∀ fuel c d : ℕ, 1 ≤ c → 1 ≤ d →
      let res := halveBothWhileEven fuel c d
      (∃ s : ℕ, compIterPM 3 b s (c * q + d) = res.1 * q + res.2) ∧
        1 ≤ res.1 ∧ 1 ≤ res.2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro c d hc hd
    exact ⟨⟨0, rfl⟩, hc, hd⟩
  | succ fuel ih =>
    intro c d hc hd
    unfold halveBothWhileEven
    split_ifs with he
    · have hc1 : 1 ≤ c / 2 := by omega
      have hd1 : 1 ≤ d / 2 := by omega
      obtain ⟨⟨s, hs⟩, hr1, hr2⟩ := ih (c / 2) (d / 2) hc1 hd1
      refine ⟨⟨s + 1, ?_⟩, hr1, hr2⟩
      obtain ⟨c2, hc2⟩ : ∃ c2, c = 2 * c2 := ⟨c / 2, by omega⟩
      obtain ⟨d2, hd2⟩ : ∃ d2, d = 2 * d2 := ⟨d / 2, by omega⟩
      have hdiv : (c * q + d) % 2 = 0 := by
        rw [hc2, hd2, show 2 * c2 * q + 2 * d2 = 2 * (c2 * q + d2) by ring]
        exact Nat.mul_mod_right 2 _
      have hstep : compStepPM 3 b (c * q + d) = (c / 2) * q + (d / 2) := by
        rw [compStepPM_even b hdiv, hc2, hd2,
          show 2 * c2 * q + 2 * d2 = 2 * (c2 * q + d2) by ring,
          Nat.mul_div_right _ (by decide), Nat.mul_div_right _ (by decide),
          Nat.mul_div_right _ (by decide)]
      rw [Nat.add_comm s 1, compIterPM_add, compIterPM_succ, compIterPM_zero, hstep]
      exact hs
    · exact ⟨⟨0, rfl⟩, hc, hd⟩

private lemma halveBothWhileEven_step (fuel c d : ℕ) (hc : c % 2 = 0) (hd : d % 2 = 0) :
    halveBothWhileEven (fuel + 1) c d = halveBothWhileEven fuel (c / 2) (d / 2) := by
  simp [halveBothWhileEven, hc, hd]

private lemma compStepPM_3_odd {b : ℤ} (hb : b = 1 ∨ b = -1) {n : ℕ} (_hn1 : 1 ≤ n)
    (hn_odd : n % 2 = 1) :
    compStepPM 3 b n = (if decide (b = 1) then 3 * n + 1 else 3 * n - 1) / 2 := by
  unfold compStepPM
  have he : ¬ (n % 2 = 0) := by omega
  simp only [he, ↓reduceIte]
  rcases hb with rfl | rfl
  · simp
  · simp

/-- Affine `2`-adic fast-drop kernel testing whether `c*q + d < M*q + r` unconditionally
for all `q ≥ 1` within `fuel` compressed affine `3x ± 1` steps. -/
def dropsStrictAffineAux (isPlus : Bool) (M r : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, c, d =>
    if c % 2 = 0 ∧ d % 2 = 1 then
      let yc := 3 * c
      let yd := if isPlus then 3 * d + 1 else 3 * d - 1
      let nxt := halveBothWhileEven yd yc yd
      if nxt.1 % 2 = 0 ∧ nxt.2 % 2 = 1 then
        if nxt.1 < M ∧ nxt.1 + nxt.2 < M + r then true
        else dropsStrictAffineAux isPlus M r fuel nxt.1 nxt.2
      else false
    else false

/-- `mod M` fast-drop residue mask (`r` odd in `[1..M)`). -/
def dropsStrictAffine (isPlus : Bool) (M r : ℕ) : Bool :=
  dropsStrictAffineAux isPlus M r 30 M r

private lemma dropsStrictAffineAux_sound {b : ℤ} (hb : b = 1 ∨ b = -1)
    (M r q : ℕ) (hq : 1 ≤ q) :
    ∀ fuel c d : ℕ, 1 ≤ c → 1 ≤ d →
      dropsStrictAffineAux (decide (b = 1)) M r fuel c d = true →
      ∃ t : ℕ, 1 ≤ t ∧ compIterPM 3 b t (c * q + d) < M * q + r := by
  intro fuel
  induction fuel with
  | zero => intro c d _ _ h; simp [dropsStrictAffineAux] at h
  | succ fuel ih =>
    intro c d hc hd hchk
    unfold dropsStrictAffineAux at hchk
    by_cases hcd : c % 2 = 0 ∧ d % 2 = 1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hcd)] at hchk
      dsimp only at hchk
      obtain ⟨c2, hc2⟩ : ∃ c2, c = 2 * c2 := ⟨c / 2, by omega⟩
      obtain ⟨d2, hd2⟩ : ∃ d2, d = 2 * d2 + 1 := ⟨d / 2, by omega⟩
      let yc := 3 * c
      let yd := if decide (b = 1) then 3 * d + 1 else 3 * d - 1
      have hyc_even : yc % 2 = 0 := by dsimp [yc]; rw [hc2]; omega
      have hyd_even : yd % 2 = 0 := by dsimp [yd]; rw [hd2]; split_ifs <;> omega
      have hyd1 : 1 ≤ yd := by dsimp [yd]; split_ifs <;> omega
      have hyc2 : 1 ≤ yc / 2 := by dsimp [yc]; omega
      have hyd2 : 1 ≤ yd / 2 := by
        obtain ⟨k, hk⟩ : ∃ k, yd = 2 * k := ⟨yd / 2, by omega⟩
        omega
      have hcqd1 : 1 ≤ c * q + d := by nlinarith
      have hodd_cqd : (c * q + d) % 2 = 1 := by
        rw [hc2, hd2, show 2 * c2 * q + (2 * d2 + 1) = 2 * (c2 * q + d2) + 1 by ring]
        omega
      have hstep1 : compStepPM 3 b (c * q + d) = (yc / 2) * q + (yd / 2) := by
        rw [compStepPM_3_odd hb hcqd1 hodd_cqd]
        obtain ⟨k1, hk1⟩ : ∃ k1, yc = 2 * k1 := ⟨yc / 2, by omega⟩
        obtain ⟨k2, hk2⟩ : ∃ k2, yd = 2 * k2 := ⟨yd / 2, by omega⟩
        have hlin : (if decide (b = 1) then 3 * (c * q + d) + 1 else 3 * (c * q + d) - 1) =
            yc * q + yd := by
          dsimp [yc, yd]
          split_ifs
          · ring
          · have hd3 : 1 ≤ 3 * d := by omega
            rw [show 3 * (c * q + d) = 3 * c * q + 3 * d by ring]
            omega
        rw [hlin, hk1, hk2, show 2 * k1 * q + 2 * k2 = 2 * (k1 * q + k2) by ring,
          Nat.mul_div_right _ (by decide), Nat.mul_div_right _ (by decide),
          Nat.mul_div_right _ (by decide)]
      have hnxt_eq : halveBothWhileEven yd yc yd = halveBothWhileEven (yd - 1) (yc / 2) (yd / 2) := by
        obtain ⟨yd', hyd'⟩ : ∃ yd', yd = yd' + 1 := ⟨yd - 1, by omega⟩
        rw [hyd']
        exact halveBothWhileEven_step yd' yc (yd' + 1) hyc_even (by rwa [← hyd'])
      obtain ⟨⟨s, hs⟩, hr1, hr2⟩ := halveBothWhileEven_spec hb q (yd - 1) (yc / 2) (yd / 2) hyc2 hyd2
      rw [← hnxt_eq] at hs
      change (if (halveBothWhileEven yd yc yd).1 % 2 = 0 ∧ (halveBothWhileEven yd yc yd).2 % 2 = 1 then
        if (halveBothWhileEven yd yc yd).1 < M ∧
            (halveBothWhileEven yd yc yd).1 + (halveBothWhileEven yd yc yd).2 < M + r then true
        else dropsStrictAffineAux (decide (b = 1)) M r fuel
          (halveBothWhileEven yd yc yd).1 (halveBothWhileEven yd yc yd).2
        else false) = true at hchk
      by_cases hnxt : (halveBothWhileEven yd yc yd).1 % 2 = 0 ∧
          (halveBothWhileEven yd yc yd).2 % 2 = 1
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hnxt)] at hchk
        by_cases hdrop : (halveBothWhileEven yd yc yd).1 < M ∧
            (halveBothWhileEven yd yc yd).1 + (halveBothWhileEven yd yc yd).2 < M + r
        · have hlt : (halveBothWhileEven yd yc yd).1 * q + (halveBothWhileEven yd yc yd).2 <
              M * q + r := by
            cases q with
            | zero => omega
            | succ q' =>
              have h1 : (halveBothWhileEven yd yc yd).1 * q' ≤ M * q' :=
                Nat.mul_le_mul_right q' (le_of_lt hdrop.1)
              have h2 : (halveBothWhileEven yd yc yd).1 * (q' + 1) + (halveBothWhileEven yd yc yd).2 =
                  (halveBothWhileEven yd yc yd).1 * q' +
                    ((halveBothWhileEven yd yc yd).1 + (halveBothWhileEven yd yc yd).2) := by ring
              have h3 : M * (q' + 1) + r = M * q' + (M + r) := by ring
              omega
          refine ⟨1 + s, by omega, ?_⟩
          rw [compIterPM_add, compIterPM_succ, compIterPM_zero, hstep1, hs]
          exact hlt
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hdrop)] at hchk
          obtain ⟨t', _, htlt⟩ := ih (halveBothWhileEven yd yc yd).1
            (halveBothWhileEven yd yc yd).2 (by rwa [← hnxt_eq] at hr1)
            (by rwa [← hnxt_eq] at hr2) hchk
          refine ⟨1 + s + t', by omega, ?_⟩
          rw [compIterPM_add, compIterPM_add, compIterPM_succ, compIterPM_zero, hstep1, hs]
          exact htlt
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hnxt)] at hchk
        exact absurd hchk (by decide)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hcd)] at hchk
      exact absurd hchk (by decide)

/-- Soundness of `dropsStrictAffine`: EVERY `x ≥ M + 1` whose odd residue `x % M` passes
`dropsStrictAffine (decide (b = 1)) M (x % M) = true` strictly drops below `x` under `3x ± 1`. -/
theorem dropsStrictAffine_sound {b : ℤ} (hb : b = 1 ∨ b = -1)
    (M : ℕ) (hM2 : 2 ≤ M) (x : ℕ) (hx : M + 1 ≤ x) (_hx_odd : x % 2 = 1)
    (hdrop : dropsStrictAffine (decide (b = 1)) M (x % M) = true) :
    ∃ t : ℕ, 1 ≤ t ∧ compIterPM 3 b t x < x := by
  have hM0 : 0 < M := by omega
  let q := x / M
  let r := x % M
  have hq1 : 1 ≤ q := Nat.div_pos (by omega) hM0
  have hqr : M * q + r = x := Nat.div_add_mod x M
  have hr1 : 1 ≤ r := by
    by_contra hr0
    have hxm : x % M = 0 := by omega
    unfold dropsStrictAffine dropsStrictAffineAux at hdrop
    rw [hxm] at hdrop
    have hnot : ¬ (M % 2 = 0 ∧ 0 % 2 = 1) := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)] at hdrop
    exact absurd hdrop (by decide)
  obtain ⟨t, ht1, htlt⟩ := dropsStrictAffineAux_sound hb M r q hq1 30 M r (by omega) hr1 hdrop
  rw [hqr] at htlt
  exact ⟨t, ht1, htlt⟩

/-- Balanced binary-tree sum over `2 ^ d` indices `[base .. base + 2^d)`. -/
def sumTree (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, base => f base
  | d + 1, base => sumTree f d base + sumTree f d (base + 2 ^ d)

theorem sumTree_eq_sum (f : ℕ → ℕ) :
    ∀ d base : ℕ, sumTree f d base = ∑ j ∈ Finset.range (2 ^ d), f (base + j) := by
  intro d
  induction d with
  | zero => intro base; simp [sumTree]
  | succ d ih =>
    intro base
    unfold sumTree
    rw [ih base, ih (base + 2 ^ d), pow_succ', show 2 * 2 ^ d = 2 ^ d + 2 ^ d by ring,
      Finset.sum_range_add]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
    rw [Nat.add_assoc]

private lemma sum_ite_one_zero_eq_card (p : ℕ → Bool) :
    ∀ N : ℕ, (∑ i ∈ Finset.range N, if p i then 1 else 0) =
      ((Finset.range N).filter (fun i => p i = true)).card := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.range_add_one, Finset.filter_insert]
    by_cases hp : p N = true
    · simp [hp, Finset.card_insert_of_notMem, Nat.add_comm]
    · simp [hp]

/-- Odd-residue fast-drop indicator `{0, 1}` on `2 * i + 1` modulo `M`. -/
def dropInd (isPlus : Bool) (M i : ℕ) : ℕ :=
  if dropsStrictAffine isPlus M (2 * i + 1) then 1 else 0

private lemma mod4096_plus_c0 : sumTree (dropInd true 4096) 9 0 = 442 := by decide
private lemma mod4096_plus_c1 : sumTree (dropInd true 4096) 9 512 = 442 := by decide
private lemma mod4096_plus_c2 : sumTree (dropInd true 4096) 9 1024 = 440 := by decide
private lemma mod4096_plus_c3 : sumTree (dropInd true 4096) 9 1536 = 442 := by decide

private lemma mod4096_minus_c0 : sumTree (dropInd false 4096) 9 0 = 442 := by decide
private lemma mod4096_minus_c1 : sumTree (dropInd false 4096) 9 512 = 440 := by decide
private lemma mod4096_minus_c2 : sumTree (dropInd false 4096) 9 1024 = 442 := by decide
private lemma mod4096_minus_c3 : sumTree (dropInd false 4096) 9 1536 = 442 := by decide

private lemma mod8192_plus_c0 : sumTree (dropInd true 8192) 9 0 = 447 := by decide
private lemma mod8192_plus_c1 : sumTree (dropInd true 8192) 9 512 = 450 := by decide
private lemma mod8192_plus_c2 : sumTree (dropInd true 8192) 9 1024 = 447 := by decide
private lemma mod8192_plus_c3 : sumTree (dropInd true 8192) 9 1536 = 449 := by decide
private lemma mod8192_plus_c4 : sumTree (dropInd true 8192) 9 2048 = 450 := by decide
private lemma mod8192_plus_c5 : sumTree (dropInd true 8192) 9 2560 = 449 := by decide
private lemma mod8192_plus_c6 : sumTree (dropInd true 8192) 9 3072 = 448 := by decide
private lemma mod8192_plus_c7 : sumTree (dropInd true 8192) 9 3584 = 448 := by decide

private lemma mod8192_minus_c0 : sumTree (dropInd false 8192) 9 0 = 448 := by decide
private lemma mod8192_minus_c1 : sumTree (dropInd false 8192) 9 512 = 448 := by decide
private lemma mod8192_minus_c2 : sumTree (dropInd false 8192) 9 1024 = 449 := by decide
private lemma mod8192_minus_c3 : sumTree (dropInd false 8192) 9 1536 = 450 := by decide
private lemma mod8192_minus_c4 : sumTree (dropInd false 8192) 9 2048 = 449 := by decide
private lemma mod8192_minus_c5 : sumTree (dropInd false 8192) 9 2560 = 447 := by decide
private lemma mod8192_minus_c6 : sumTree (dropInd false 8192) 9 3072 = 450 := by decide
private lemma mod8192_minus_c7 : sumTree (dropInd false 8192) 9 3584 = 447 := by decide

private lemma sum_range_2048_dropInd (isPlus : Bool) :
    ((Finset.range 2048).filter (fun i => dropsStrictAffine isPlus 4096 (2 * i + 1) = true)).card =
      sumTree (dropInd isPlus 4096) 9 0 + sumTree (dropInd isPlus 4096) 9 512 +
      sumTree (dropInd isPlus 4096) 9 1024 + sumTree (dropInd isPlus 4096) 9 1536 := by
  rw [← sum_ite_one_zero_eq_card]
  have hf : ∀ i, (if dropsStrictAffine isPlus 4096 (2 * i + 1) = true then 1 else 0) =
      dropInd isPlus 4096 i := fun i => rfl
  simp_rw [hf]
  rw [sumTree_eq_sum, sumTree_eq_sum, sumTree_eq_sum, sumTree_eq_sum]
  have h512 : (2 ^ 9 : ℕ) = 512 := by decide
  rw [h512]
  rw [show 2048 = 512 + 512 + 512 + 512 by decide, Finset.sum_range_add,
    Finset.sum_range_add, Finset.sum_range_add]
  have hs2 : ∑ j ∈ Finset.range 512, dropInd isPlus 4096 (512 + 512 + j) =
      ∑ j ∈ Finset.range 512, dropInd isPlus 4096 (1024 + j) :=
    Finset.sum_congr rfl fun j _ => by ring_nf
  have hs3 : ∑ j ∈ Finset.range 512, dropInd isPlus 4096 (512 + 512 + 512 + j) =
      ∑ j ∈ Finset.range 512, dropInd isPlus 4096 (1536 + j) :=
    Finset.sum_congr rfl fun j _ => by ring_nf
  simp only [Nat.zero_add, hs2, hs3]

private lemma sum_range_4096_dropInd (isPlus : Bool) :
    ((Finset.range 4096).filter (fun i => dropsStrictAffine isPlus 8192 (2 * i + 1) = true)).card =
      sumTree (dropInd isPlus 8192) 9 0 + sumTree (dropInd isPlus 8192) 9 512 +
      sumTree (dropInd isPlus 8192) 9 1024 + sumTree (dropInd isPlus 8192) 9 1536 +
      sumTree (dropInd isPlus 8192) 9 2048 + sumTree (dropInd isPlus 8192) 9 2560 +
      sumTree (dropInd isPlus 8192) 9 3072 + sumTree (dropInd isPlus 8192) 9 3584 := by
  rw [← sum_ite_one_zero_eq_card]
  have hf : ∀ i, (if dropsStrictAffine isPlus 8192 (2 * i + 1) = true then 1 else 0) =
      dropInd isPlus 8192 i := fun i => rfl
  simp_rw [hf]
  rw [sumTree_eq_sum, sumTree_eq_sum, sumTree_eq_sum, sumTree_eq_sum,
    sumTree_eq_sum, sumTree_eq_sum, sumTree_eq_sum, sumTree_eq_sum]
  have h512 : (2 ^ 9 : ℕ) = 512 := by decide
  rw [h512]
  rw [show 4096 = 512 + 512 + 512 + 512 + 512 + 512 + 512 + 512 by decide,
    Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add,
    Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add]
  have hs2 : ∑ j ∈ Finset.range 512, dropInd isPlus 8192 (512 + 512 + j) =
      ∑ j ∈ Finset.range 512, dropInd isPlus 8192 (1024 + j) :=
    Finset.sum_congr rfl fun j _ => by ring_nf
  have hs3 : ∑ j ∈ Finset.range 512, dropInd isPlus 8192 (512 + 512 + 512 + j) =
      ∑ j ∈ Finset.range 512, dropInd isPlus 8192 (1536 + j) :=
    Finset.sum_congr rfl fun j _ => by ring_nf
  have hs4 : ∑ j ∈ Finset.range 512, dropInd isPlus 8192 (512 + 512 + 512 + 512 + j) =
      ∑ j ∈ Finset.range 512, dropInd isPlus 8192 (2048 + j) :=
    Finset.sum_congr rfl fun j _ => by ring_nf
  have hs5 : ∑ j ∈ Finset.range 512, dropInd isPlus 8192 (512 + 512 + 512 + 512 + 512 + j) =
      ∑ j ∈ Finset.range 512, dropInd isPlus 8192 (2560 + j) :=
    Finset.sum_congr rfl fun j _ => by ring_nf
  have hs6 : ∑ j ∈ Finset.range 512, dropInd isPlus 8192 (512 + 512 + 512 + 512 + 512 + 512 + j) =
      ∑ j ∈ Finset.range 512, dropInd isPlus 8192 (3072 + j) :=
    Finset.sum_congr rfl fun j _ => by ring_nf
  have hs7 : ∑ j ∈ Finset.range 512, dropInd isPlus 8192 (512 + 512 + 512 + 512 + 512 + 512 + 512 + j) =
      ∑ j ∈ Finset.range 512, dropInd isPlus 8192 (3584 + j) :=
    Finset.sum_congr rfl fun j _ => by ring_nf
  simp only [Nat.zero_add, hs2, hs3, hs4, hs5, hs6, hs7]

/-- **Certification 8 (`mod 4096` & `mod 8192` Sound Drop-Sieves, `[DT2] + [DU2] + [DV1]`)**:
For BOTH `3x + 1` and `3x - 1`:
1. `mod 4096` clears **`1,766 / 2,048`** odd residue classes unconditionally for all `x ≥ 4,097`
   (`282 / 2,048 = 13.77%` surviving);
2. `mod 8192` clears **`3,588 / 4,096`** odd residue classes unconditionally for all `x ≥ 8,193`
   (`508 / 4,096 = 12.40%` surviving). -/
theorem mod4096_and_8192_drop_sieve_sound :
    (((Finset.range 2048).filter (fun i => dropsStrictAffine true 4096 (2 * i + 1) = true)).card = 1766 ∧
     ((Finset.range 2048).filter (fun i => dropsStrictAffine true 4096 (2 * i + 1) = false)).card = 282) ∧
    (((Finset.range 2048).filter (fun i => dropsStrictAffine false 4096 (2 * i + 1) = true)).card = 1766 ∧
     ((Finset.range 2048).filter (fun i => dropsStrictAffine false 4096 (2 * i + 1) = false)).card = 282) ∧
    (((Finset.range 4096).filter (fun i => dropsStrictAffine true 8192 (2 * i + 1) = true)).card = 3588 ∧
     ((Finset.range 4096).filter (fun i => dropsStrictAffine true 8192 (2 * i + 1) = false)).card = 508) ∧
    (((Finset.range 4096).filter (fun i => dropsStrictAffine false 8192 (2 * i + 1) = true)).card = 3588 ∧
     ((Finset.range 4096).filter (fun i => dropsStrictAffine false 8192 (2 * i + 1) = false)).card = 508) ∧
    (∀ b : ℤ, b = 1 ∨ b = -1 → ∀ x : ℕ, 4097 ≤ x → x % 2 = 1 →
      dropsStrictAffine (decide (b = 1)) 4096 (x % 4096) = true →
      ∃ t : ℕ, 1 ≤ t ∧ compIterPM 3 b t x < x) ∧
    (∀ b : ℤ, b = 1 ∨ b = -1 → ∀ x : ℕ, 8193 ≤ x → x % 2 = 1 →
      dropsStrictAffine (decide (b = 1)) 8192 (x % 8192) = true →
      ∃ t : ℕ, 1 ≤ t ∧ compIterPM 3 b t x < x) := by
  have h4p : ((Finset.range 2048).filter (fun i => dropsStrictAffine true 4096 (2 * i + 1) = true)).card = 1766 := by
    rw [sum_range_2048_dropInd true, mod4096_plus_c0, mod4096_plus_c1, mod4096_plus_c2, mod4096_plus_c3]
  have h4m : ((Finset.range 2048).filter (fun i => dropsStrictAffine false 4096 (2 * i + 1) = true)).card = 1766 := by
    rw [sum_range_2048_dropInd false, mod4096_minus_c0, mod4096_minus_c1, mod4096_minus_c2, mod4096_minus_c3]
  have h8p : ((Finset.range 4096).filter (fun i => dropsStrictAffine true 8192 (2 * i + 1) = true)).card = 3588 := by
    rw [sum_range_4096_dropInd true, mod8192_plus_c0, mod8192_plus_c1, mod8192_plus_c2,
      mod8192_plus_c3, mod8192_plus_c4, mod8192_plus_c5, mod8192_plus_c6, mod8192_plus_c7]
  have h8m : ((Finset.range 4096).filter (fun i => dropsStrictAffine false 8192 (2 * i + 1) = true)).card = 3588 := by
    rw [sum_range_4096_dropInd false, mod8192_minus_c0, mod8192_minus_c1, mod8192_minus_c2,
      mod8192_minus_c3, mod8192_minus_c4, mod8192_minus_c5, mod8192_minus_c6, mod8192_minus_c7]
  have hcomp : ∀ (p : ℕ → Bool) (N : ℕ),
      ((Finset.range N).filter (fun i => p i = true)).card +
      ((Finset.range N).filter (fun i => p i = false)).card = N := by
    intro p N
    have hfilt : (Finset.range N).filter (fun i => p i = false) =
        (Finset.range N).filter (fun i => (!p i) = true) := by
      ext i; simp
    rw [hfilt, ← sum_ite_one_zero_eq_card, ← sum_ite_one_zero_eq_card, ← Finset.sum_add_distrib]
    have h1 : ∀ i : ℕ, (if p i = true then 1 else 0) + (if (!p i) = true then 1 else 0) = 1 :=
      fun i => by cases p i <;> decide
    rw [Finset.sum_congr rfl fun i _ => h1 i]
    simp
  refine ⟨⟨h4p, ?_⟩, ⟨h4m, ?_⟩, ⟨h8p, ?_⟩, ⟨h8m, ?_⟩, ?_, ?_⟩
  · have := hcomp (fun i => dropsStrictAffine true 4096 (2 * i + 1)) 2048; omega
  · have := hcomp (fun i => dropsStrictAffine false 4096 (2 * i + 1)) 2048; omega
  · have := hcomp (fun i => dropsStrictAffine true 8192 (2 * i + 1)) 4096; omega
  · have := hcomp (fun i => dropsStrictAffine false 8192 (2 * i + 1)) 4096; omega
  · intro b hb x hx4097 hx_odd hdrop
    exact dropsStrictAffine_sound hb 4096 (by decide) x hx4097 hx_odd hdrop
  · intro b hb x hx8193 hx_odd hdrop
    exact dropsStrictAffine_sound hb 8192 (by decide) x hx8193 hx_odd hdrop

/-- **Master Capstone**: Bundles all 4 unconditional ZERO-Baker / ZERO-Rhin / ZERO-PNT
pure-`ℕ` certifications:
1. Unbounded `3`-odd-step (`C.K = 3`, `x₀ ∈ ℕ`) across `1,000` sign-cases `a ∈ [3..1,001]`,
2. Direct-return `5x ± 1` (`1 ≤ k ≤ 100`), `9x ± 1, 11x ± 1` (`1 ≤ k ≤ 40`), & `[21..59]` (`1 ≤ k ≤ 15`),
3. Direct-return `[61..101]` (`42` signs, `1 ≤ k ≤ 10`) & `[103..201]` (`100` signs, `1 ≤ k ≤ 10`,
   directly detecting Ramanujan–Nagell `{27, 611}` and `{35, 99}` on `181x + 1`),
4. Certified `mod 4096` (`282/2048 = 13.77%`) & `mod 8192` (`508/4096 = 12.40%`) fast-drop sieves
   across BOTH `3x + 1` and `3x - 1`. -/
theorem unbounded_three_odd_step_thousand_and_direct_hundred_zero_pnt_master :
    (∀ a, 3 ≤ a → a ≤ 1001 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ¬ (a = 5 ∧ b = 1) → SyrOddCycleAny a b 3 → False) ∧
    (∀ k, 1 ≤ k → k ≤ 100 → ∀ c : SyrOddCycleAny 5 1 k,
      (k = 2 ∧ ∃ i₀, c.x i₀ = 1 ∧ c.x (nextIdx c.hk i₀) = 3) ∨
      (k = 3 ∧ ∃ i₀, c.x i₀ = 13 ∧ c.x (nextIdx c.hk i₀) = 33 ∧
        c.x (nextIdx c.hk (nextIdx c.hk i₀)) = 83) ∨
      (k = 3 ∧ ∃ i₀, c.x i₀ = 17 ∧ c.x (nextIdx c.hk i₀) = 43 ∧
        c.x (nextIdx c.hk (nextIdx c.hk i₀)) = 27)) ∧
    (∀ k, 1 ≤ k → k ≤ 100 → ∀ c : SyrOddCycleAny 5 (-1) k, k = 1 ∧ ∃ i₀, c.x i₀ = 1) ∧
    (∀ k, 1 ≤ k → k ≤ 40 → SyrOddCycleAny 9 1 k → False) ∧
    (∀ k, 1 ≤ k → k ≤ 40 → ∀ c : SyrOddCycleAny 9 (-1) k, k = 1 ∧ ∃ i₀, c.x i₀ = 1) ∧
    (∀ k, 1 ≤ k → k ≤ 40 → SyrOddCycleAny 11 1 k → False) ∧
    (∀ k, 1 ≤ k → k ≤ 40 → SyrOddCycleAny 11 (-1) k → False) ∧
    (∀ a, 21 ≤ a → a ≤ 59 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ¬ ((a = 31 ∧ b = 1) ∨ (a = 33 ∧ b = -1)) →
      ∀ k, 1 ≤ k → k ≤ 15 → SyrOddCycleAny a b k → False) ∧
    (∀ a, 61 ≤ a → a ≤ 101 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ¬ ((a = 63 ∧ b = 1) ∨ (a = 65 ∧ b = -1)) →
      ∀ k, 1 ≤ k → k ≤ 10 → SyrOddCycleAny a b k → False) ∧
    (∀ a, 103 ≤ a → a ≤ 201 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ¬ ((a = 127 ∧ b = 1) ∨ (a = 129 ∧ b = -1) ∨ (a = 181 ∧ b = 1)) →
      ∀ k, 1 ≤ k → k ≤ 10 → SyrOddCycleAny a b k → False) ∧
    (((Finset.range 2048).filter (fun i => dropsStrictAffine true 4096 (2 * i + 1) = false)).card = 282 ∧
     ((Finset.range 4096).filter (fun i => dropsStrictAffine true 8192 (2 * i + 1) = false)).card = 508 ∧
     (∀ b : ℤ, b = 1 ∨ b = -1 → ∀ x : ℕ, 8193 ≤ x → x % 2 = 1 →
      dropsStrictAffine (decide (b = 1)) 8192 (x % 8192) = true →
      ∃ t : ℕ, 1 ≤ t ∧ compIterPM 3 b t x < x)) :=
  ⟨unbounded_three_odd_step_3_to_1001_complete.2,
   five_plus_one_le_100_complete,
   five_minus_one_le_100_complete,
   nine_eleven_le_40_complete.1,
   nine_eleven_le_40_complete.2.1,
   nine_eleven_le_40_complete.2.2.1,
   nine_eleven_le_40_complete.2.2.2,
   twenty_one_to_fifty_nine_le_15_complete.2,
   sixty_one_to_one_hundred_one_le_10_complete.2,
   one_hundred_three_to_two_hundred_one_le_10_complete.2,
   mod4096_and_8192_drop_sieve_sound.1.2,
   mod4096_and_8192_drop_sieve_sound.2.2.1.2,
   mod4096_and_8192_drop_sieve_sound.2.2.2.2.2⟩

end Mod4096And8192DropSieve

end UnboundedThreeOddStepThousandAndDirectHundredZeroPNT

end