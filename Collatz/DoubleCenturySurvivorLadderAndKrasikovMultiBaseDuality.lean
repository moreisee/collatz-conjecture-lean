module

public import Collatz.Core
public import Collatz.Terras
public import Collatz.Coalescence
public import Collatz.InfiniteBinaryDiamondsAndSurvivorInjectivity
public import Collatz.AnalyticSurvivorInjectivityAndFourZCrossingLadder
public import Collatz.SyracusePrimeModulusSpectralGapAndSingularity
public import Collatz.FourierCosetRotationalSymmetryAndBinaryStepCancellation
public import Collatz.AbsoluteBlockAbsorptionAndFourierSieveContraction
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Double-Century `4ℤ` Crossing Ladder (`K ≤ 200`), `{4..24}` Sextet, `S_8` Lock-In, & `ZMod 13, 17` Mixing

This module advances the survivor-injectivity, residue lock-in, and Syracuse `ZMod p` contraction
theories through double-century horizons (`K = 200`) and higher primes (`p = 13, 17`), building
strictly on standard Lean foundations (`propext`, `Classical.choice`, `Quot.sound`):

1. **§1 Analytic `4ℤ` Crossing Ladder Through `K = 200` (`2^{200}`) & `{4..24}` Sextet (`[GR3] + [GS2]`)**:
   - Extends the balanced binary-tree `⌊log₂(3^m)⌋` envelope (`maxPow2_9`, `envNum9`) to `9`-bit
     indices (`K ≤ 254`), proving unconditionally across ALL `off ≥ 2^K` and `IsCoeffSurv K`:
     * `surv_no_diff_ge_20_le_136`: `b - a ∈ {4, 8, 12, 16}` (`d ≥ 20` impossible) for `2 ≤ K ≤ 136`.
     * `surv_no_diff_ge_24_le_162`: `b - a ∈ {4, 8, 12, 16, 20}` (`d ≥ 24` impossible) for `2 ≤ K ≤ 162`.
     * `surv_no_diff_ge_28_le_188`: `b - a ∈ {4, 8, 12, 16, 20, 24}` (`d ≥ 28` impossible) for `2 ≤ K ≤ 188`.
     * `surv_no_diff_ge_30_le_200`: `b - a ∈ {4, 8, 12, 16, 20, 24, 28}` (`d ≥ 30` impossible) for `2 ≤ K ≤ 200`.
     Plus exact crossing threshold witnesses at `K = 137 (o=87)`, `K = 163 (o=104)`, `K = 189 (o=120)`.
   - Certifies via 3-chunk `O(K)` kernel witnesses (`IsCoeffSurv` + non-dropping `≤ K` + `compOddCount` +
     `2^K * q` lift) the `{20, 24}` witnesses `witness_d20_s151` (`K = 151, o = 96`) and
     `witness_d24_s171` (`K = 171, o = 109`), unified with `{4, 8, 12, 16}` into `four_z_witness_sextet`.

2. **§2 Exhaustive `S_8` Lock-In Classification (`|S_8| = 19` Residues `mod 256`)**:
   - Certifies the exact `19`-residue survivor set `s8Residues` (`s8Finset : Finset (Fin 256)` with
     `card = 19`) characterizing `IsCoeffSurv 8 r ↔ r % 256 ∈ s8Residues`.
   - Proves that for every `K ≥ 8` and `d ∈ {4, 8, 12, 16, 20, 24}`, any survivor pair `r, r + d ∈ S_K`
     locks `r % 128` into the exact singleton sets (`d=4: {27, 123}`, `d=8: {31, 63, 95, 103}`,
     `d=12: {27, 91, 111}`, `d=16: {31, 47, 63, 79, 95, 111}`, `d=20: {27, 71, 91, 103}`,
     `d=24: {39, 47, 79, 103}`).

3. **§3 Higher-Prime `χ²`, `TV`, & `D_KL` Exponential Contraction on `ZMod 13` & `ZMod 17`**:
   - Proves `syrOrder 13 = 12` and `syrOrder 17 = 8`, certifies exact `ℚ` Gram traces
     `Tr(C_p^{k T} C_p^k)` at `k = 1, 2` (`> 1`), minimal contraction step `k = 3` (`< 1`:
     `77987960250964 / 194677061158125 < 41/100` for `p = 13`, `241902392 / 447697125 < 55/100`
     for `p = 17`), and `k = 4` (`< 13/100` for `p = 13`, `< 17/100` for `p = 17`), deducing
     unconditional exponential `chiSqDist`, `tvDist`, and `klUnifDist` convergence to `0` on
     `ZMod 13` and `ZMod 17`.

4. **§4 Master Capstone**: `double_century_survivor_ladder_and_krasikov_multi_base_master`.
-/

@[expose] public section

namespace DoubleCenturySurvivorLadderAndKrasikovMultiBaseDuality

open scoped BigOperators
open AnalyticSurvivorInjectivityAndFourZCrossingLadder

/-!
## §1. Double-Century `4ℤ` Crossing Ladder (`K ≤ 200`) & `{4, 8, 12, 16, 20, 24}` Witness Sextet
-/

section DoubleCenturyCrossingLadder

/-- Fast `9`-bit binary exponentiation matching `b ^ e` for all `e < 512`. -/
def fastPow9Aux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | d + 1, e, cur, acc =>
      let acc' := if e % 2 == 1 then acc * cur else acc
      fastPow9Aux d (e / 2) (cur * cur) acc'

/-- Fast `9`-bit binary power `b ^ e` (`e < 512`). -/
def fastPow9 (b e : ℕ) : ℕ := fastPow9Aux 9 e b 1

private theorem fastPow9Aux_spec (d e cur acc : ℕ) (he : e < 2 ^ d) :
    fastPow9Aux d e cur acc = acc * cur ^ e := by
  induction d generalizing e cur acc with
  | zero =>
      have he0 : e = 0 := by simpa using he
      subst he0; simp [fastPow9Aux]
  | succ d ih =>
      have hdiv : e / 2 < 2 ^ d := by rw [pow_succ'] at he; omega
      dsimp only [fastPow9Aux]
      by_cases hodd : e % 2 = 1
      · have hbo : (e % 2 == 1) = true := beq_iff_eq.mpr hodd
        simp only [hbo, ↓reduceIte]
        rw [ih (e / 2) (cur * cur) (acc * cur) hdiv]
        have heq : e = 2 * (e / 2) + 1 := by omega
        calc acc * cur * (cur * cur) ^ (e / 2)
            = acc * cur * (cur ^ 2) ^ (e / 2) := by ring
          _ = acc * cur * cur ^ (2 * (e / 2)) := by rw [← pow_mul]
          _ = acc * cur ^ (2 * (e / 2) + 1) := by rw [pow_succ']; ring
          _ = acc * cur ^ e := by rw [← heq]
      · have hbo : (e % 2 == 1) = false := beq_false_of_ne hodd
        simp only [hbo, Bool.false_eq_true, ↓reduceIte]
        rw [ih (e / 2) (cur * cur) acc hdiv]
        have heq : e = 2 * (e / 2) := by omega
        calc acc * (cur * cur) ^ (e / 2)
            = acc * (cur ^ 2) ^ (e / 2) := by ring
          _ = acc * cur ^ (2 * (e / 2)) := by rw [← pow_mul]
          _ = acc * cur ^ e := by rw [← heq]

private theorem fastPow9_eq (b e : ℕ) (he : e < 512) : fastPow9 b e = b ^ e := by
  unfold fastPow9
  rw [fastPow9Aux_spec 9 e b 1 he, one_mul]

/-- Binary-search `9`-bit evaluator returning `⌊log₂(3^m)⌋` for `m ≤ 255`. -/
def maxPow2_9Aux (p3 : ℕ) : ℕ → ℕ → ℕ
  | 0, lo => lo
  | d + 1, lo =>
      let mid := lo + 2 ^ d
      if Nat.ble (fastPow9 2 mid) p3 then maxPow2_9Aux p3 d mid else maxPow2_9Aux p3 d lo

/-- Exact integer `⌊log₂(3^m)⌋` (`2^(maxPow2_9 m) ≤ 3^m < 2^(maxPow2_9 m + 1)` for `m ≤ 255`). -/
def maxPow2_9 (m : ℕ) : ℕ := maxPow2_9Aux (fastPow9 3 m) 9 0

private theorem maxPow2_9Aux_spec (p3 d lo : ℕ)
    (hlo : 2 ^ lo ≤ p3) (hhi : p3 < 2 ^ (lo + 2 ^ d)) (hbound : lo + 2 ^ d ≤ 512) :
    2 ^ maxPow2_9Aux p3 d lo ≤ p3 ∧ p3 < 2 ^ (maxPow2_9Aux p3 d lo + 1) := by
  induction d generalizing lo with
  | zero =>
      simpa [maxPow2_9Aux, pow_zero] using ⟨hlo, hhi⟩
  | succ d ih =>
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
      have hmid_lt : lo + 2 ^ d < 512 := by
        have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
        rw [hpow] at hbound; omega
      dsimp only [maxPow2_9Aux]
      rw [fastPow9_eq 2 (lo + 2 ^ d) hmid_lt]
      by_cases hc : 2 ^ (lo + 2 ^ d) ≤ p3
      · have hb : Nat.ble (2 ^ (lo + 2 ^ d)) p3 = true := Nat.ble_eq.mpr hc
        simp only [hb, ↓reduceIte]
        exact ih (lo + 2 ^ d) hc (by rw [Nat.add_assoc, ← hpow]; exact hhi)
          (by rw [Nat.add_assoc, ← hpow]; exact hbound)
      · have hb : Nat.ble (2 ^ (lo + 2 ^ d)) p3 = false :=
          Bool.eq_false_iff.mpr fun ht => hc (Nat.ble_eq.mp ht)
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        exact ih lo hlo (lt_of_not_ge hc) (by omega)

private theorem maxPow2_9_spec {m : ℕ} (hm : m ≤ 255) :
    2 ^ maxPow2_9 m ≤ 3 ^ m ∧ 3 ^ m < 2 ^ (maxPow2_9 m + 1) := by
  unfold maxPow2_9
  rw [fastPow9_eq 3 m (by omega)]
  have h1 : 2 ^ 0 ≤ 3 ^ m := by simp; exact Nat.one_le_pow _ _ (by decide)
  have hhi : 3 ^ m < 2 ^ (0 + 2 ^ 9) := by
    have h3le : 3 ^ m ≤ 3 ^ 255 := Nat.pow_le_pow_right (by decide) hm
    have h34 : (3 : ℕ) ^ 255 ≤ 4 ^ 255 := Nat.pow_le_pow_left (by decide) 255
    have h4lt : (4 : ℕ) ^ 255 < 4 ^ 256 := Nat.pow_lt_pow_right (by decide) (by decide)
    have h42 : (4 : ℕ) ^ 256 = 2 ^ (0 + 2 ^ 9) := by
      have h22 : (4 : ℕ) = 2 ^ 2 := by norm_num
      rw [h22, ← pow_mul, show 2 * 256 = 0 + 2 ^ 9 by decide]
    omega
  exact maxPow2_9Aux_spec (3 ^ m) 9 0 h1 hhi (by norm_num)

private theorem le_maxPow2_9 {m : ℕ} (hm : m ≤ 255) : m ≤ maxPow2_9 m := by
  have h23 : 2 ^ m ≤ 3 ^ m := Nat.pow_le_pow_left (by decide) m
  have hlt : 2 ^ m < 2 ^ (maxPow2_9 m + 1) := lt_of_le_of_lt h23 (maxPow2_9_spec hm).2
  have hmlt : m < maxPow2_9 m + 1 := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt
  omega

/-- Depth-`d` balanced binary-tree summation over `Finset.range (2 ^ d)`. -/
def sumTree9 : ℕ → ℕ → (ℕ → ℕ) → ℕ
  | 0, b, f => f b
  | d + 1, b, f => sumTree9 d b f + sumTree9 d (b + 2 ^ d) f

/-- Depth-`d` balanced binary-tree universal quantifier over `Finset.range (2 ^ d)`. -/
def allTree9 : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, b, p => p b
  | d + 1, b, p => allTree9 d b p && allTree9 d (b + 2 ^ d) p

private theorem sumTree9_eq (d b : ℕ) (f : ℕ → ℕ) :
    sumTree9 d b f = ∑ i ∈ Finset.range (2 ^ d), f (b + i) := by
  induction d generalizing b with
  | zero => simp [sumTree9]
  | succ d ih =>
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
      rw [hpow, Finset.sum_range_add]
      dsimp only [sumTree9]
      rw [ih b, ih (b + 2 ^ d)]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [Nat.add_assoc]

private theorem allTree9_eq (d b : ℕ) (p : ℕ → Bool) :
    allTree9 d b p = true ↔ ∀ i : ℕ, i < 2 ^ d → p (b + i) = true := by
  induction d generalizing b with
  | zero =>
      simp only [allTree9, pow_zero, Nat.lt_one_iff]
      exact ⟨fun h i hi => by subst hi; simpa using h, fun h => by simpa using h 0 rfl⟩
  | succ d ih =>
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
      dsimp only [allTree9]
      rw [Bool.and_eq_true, ih b, ih (b + 2 ^ d)]
      constructor
      · rintro ⟨hl, hr⟩ i hi
        rw [hpow] at hi
        by_cases hlt : i < 2 ^ d
        · exact hl i hlt
        · have hsub := hr (i - 2 ^ d) (by omega)
          rwa [Nat.add_assoc, Nat.add_sub_cancel' (by omega)] at hsub
      · intro hall
        refine ⟨fun i hi => hall i (by rw [hpow]; omega), fun i hi => ?_⟩
        have := hall (2 ^ d + i) (by rw [hpow]; omega)
        rwa [Nat.add_assoc]

/-- Exact analytic upper-bound constant total `∑_{m < o} 3^(o - 1 - m) * 2^min(a_m, K - o + m)` (`K ≤ 255`). -/
def upperBound9 (K o : ℕ) : ℕ :=
  ∑ m ∈ Finset.range o, 3 ^ (o - 1 - m) * 2 ^ min (maxPow2_9 m) (K - o + m)

/-- Exact analytic envelope numerator `∑_{m < o} 3^(o - 1 - m) * (2^min(a_m, K - o + m) - 2^m)` (`K ≤ 255`). -/
def envNum9 (K o : ℕ) : ℕ :=
  ∑ m ∈ Finset.range o, 3 ^ (o - 1 - m) * (2 ^ min (maxPow2_9 m) (K - o + m) - 2 ^ m)

/-- Balanced `9`-bit kernel checker testing `envNum9 K o < D * 3 ^ o` for a single `(K, o)`. -/
def checkEnvOne9 (K o D : ℕ) : Bool :=
  let hi := sumTree9 8 0 (fun m =>
    if Nat.ble (m + 1) o then
      let cap := K - o + m
      let a := maxPow2_9 m
      let idx := if Nat.ble a cap then a else cap
      fastPow9 3 (o - 1 - m) * fastPow9 2 idx
    else 0)
  let lo := fastPow9 3 o - fastPow9 2 o
  Nat.ble (hi - lo + 1) (D * fastPow9 3 o)

/-- Balanced block checker testing `K = Kmax` across `[b, b + 2^d)`. -/
def checkEnvBlock9 (Kmax D d b : ℕ) : Bool :=
  let p2K := fastPow9 2 Kmax
  allTree9 d b (fun o =>
    if Nat.ble o Kmax && Nat.ble p2K (fastPow9 3 o) then
      checkEnvOne9 Kmax o D
    else true)

private theorem ite_ble_eq_min9 (a b : ℕ) : (if Nat.ble a b then a else b) = min a b := by
  by_cases h : a ≤ b
  · have hb : Nat.ble a b = true := Nat.ble_eq.mpr h
    simp [hb, min_eq_left h]
  · have hb : Nat.ble a b = false := Bool.eq_false_iff.mpr fun ht => h (Nat.ble_eq.mp ht)
    simp [hb, min_eq_right (le_of_not_ge h)]

private theorem lowerConst_le_compConst9 (j n : ℕ) :
    3 ^ compOddCount j n - 2 ^ compOddCount j n ≤ compConst j n := by
  induction j with
  | zero => simp [compOddCount, compConst]
  | succ j ih =>
      rw [compOddCount_succ_forward, compConst_succ_forward]
      by_cases he : compIter j n % 2 = 0
      · simp only [he, ↓reduceIte, add_zero]; exact ih
      · simp only [he, ↓reduceIte]
        have ho_le : compOddCount j n ≤ j := compOddCount_le j n
        have h2j : 2 ^ compOddCount j n ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) ho_le
        have h23 : 2 ^ compOddCount j n ≤ 3 ^ compOddCount j n :=
          Nat.pow_le_pow_left (by decide) _
        have hpow3 : 3 ^ (compOddCount j n + 1) = 3 * 3 ^ compOddCount j n := pow_succ' 3 _
        have hpow2 : 2 ^ (compOddCount j n + 1) = 2 * 2 ^ compOddCount j n := pow_succ' 2 _
        omega

private theorem lowerConst_eq_total9 (o : ℕ) :
    ∑ m ∈ Finset.range o, 3 ^ (o - 1 - m) * 2 ^ m = 3 ^ o - 2 ^ o := by
  induction o with
  | zero => simp
  | succ o ih =>
      rw [Finset.sum_range_succ, show o + 1 - 1 - o = 0 by omega, pow_zero, one_mul]
      have hcongr : ∑ m ∈ Finset.range o, 3 ^ (o + 1 - 1 - m) * 2 ^ m =
          3 * ∑ m ∈ Finset.range o, 3 ^ (o - 1 - m) * 2 ^ m := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hmlt : m < o := Finset.mem_range.mp hm
        rw [show o + 1 - 1 - m = (o - 1 - m) + 1 by omega, pow_succ']
        ring
      rw [hcongr, ih]
      have h23 : 2 ^ o ≤ 3 ^ o := Nat.pow_le_pow_left (by decide) o
      have hp3 : 3 ^ (o + 1) = 3 * 3 ^ o := pow_succ' 3 o
      have hp2 : 2 ^ (o + 1) = 2 * 2 ^ o := pow_succ' 2 o
      omega

private theorem upperBound9_sub_eq_envNum9 {K o : ℕ} (hoK : o ≤ K) (hK : K ≤ 255) :
    3 ^ o - 2 ^ o ≤ upperBound9 K o ∧ upperBound9 K o - (3 ^ o - 2 ^ o) = envNum9 K o := by
  have hadd : envNum9 K o + ∑ m ∈ Finset.range o, 3 ^ (o - 1 - m) * 2 ^ m = upperBound9 K o := by
    unfold envNum9 upperBound9
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [← mul_add, Nat.sub_add_cancel (by
      have hmlt : m < o := Finset.mem_range.mp hm
      have hma : m ≤ maxPow2_9 m := le_maxPow2_9 (by omega)
      exact Nat.pow_le_pow_right (by decide) (le_min hma (by omega)))]
  rw [lowerConst_eq_total9 o] at hadd
  omega

private theorem compOddCount_sub_le_sub9 (K j n : ℕ) (hj : j ≤ K) :
    compOddCount K n - compOddCount j n ≤ K - j := by
  have hsplit : K = j + (K - j) := by omega
  conv_lhs => rw [hsplit]
  rw [compOddCount_add_right]
  have hle := compOddCount_le (K - j) (compIter j n)
  omega

private theorem compConst_le_prefixUpper9 {K n : ℕ} (hK : K ≤ 255) (hs : IsCoeffSurv K n)
    {j : ℕ} (hj : j ≤ K) :
    compConst j n ≤
      ∑ m ∈ Finset.range (compOddCount j n),
        3 ^ (compOddCount j n - 1 - m) * 2 ^ min (maxPow2_9 m) (K - compOddCount K n + m) := by
  induction j with
  | zero => simp [compConst, compOddCount]
  | succ j ih =>
      have ihj := ih (by omega)
      rw [compConst_succ_forward, compOddCount_succ_forward]
      by_cases he : compIter j n % 2 = 0
      · simp only [he, ↓reduceIte, add_zero]; exact ihj
      · simp only [he, ↓reduceIte]
        rw [Finset.sum_range_succ, show compOddCount j n + 1 - 1 - compOddCount j n = 0 by omega,
          pow_zero, one_mul]
        have hcongr :
            ∑ m ∈ Finset.range (compOddCount j n),
              3 ^ (compOddCount j n + 1 - 1 - m) *
                2 ^ min (maxPow2_9 m) (K - compOddCount K n + m) =
            3 * ∑ m ∈ Finset.range (compOddCount j n),
              3 ^ (compOddCount j n - 1 - m) *
                2 ^ min (maxPow2_9 m) (K - compOddCount K n + m) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m hm => ?_
          have hmlt : m < compOddCount j n := Finset.mem_range.mp hm
          rw [show compOddCount j n + 1 - 1 - m = (compOddCount j n - 1 - m) + 1 by omega, pow_succ']
          ring
        rw [hcongr]
        have ho_le : compOddCount j n ≤ 255 := le_trans (compOddCount_le j n) (by omega)
        have hj_le_a : j ≤ maxPow2_9 (compOddCount j n) := by
          have h2j : 2 ^ j ≤ 3 ^ compOddCount j n := by
            cases j with
            | zero => simp [compOddCount]
            | succ j' => exact hs (j' + 1) (by omega) (by omega)
          have hlt := lt_of_le_of_lt h2j (maxPow2_9_spec ho_le).2
          have := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt
          omega
        have hj_le_cap : j ≤ K - compOddCount K n + compOddCount j n := by
          have hdiff := compOddCount_sub_le_sub9 K j n (by omega)
          have hjk : compOddCount j n ≤ compOddCount K n := by
            conv_rhs => rw [show K = j + (K - j) by omega]
            rw [compOddCount_add_right]; omega
          omega
        have h2le : 2 ^ j ≤
            2 ^ min (maxPow2_9 (compOddCount j n)) (K - compOddCount K n + compOddCount j n) :=
          Nat.pow_le_pow_right (by decide) (le_min hj_le_a hj_le_cap)
        omega

/-- Every survivor `IsCoeffSurv K n` (`K ≤ 255`) satisfies
`3^o - 2^o ≤ compConst K n ≤ upperBound9 K o` (`o = compOddCount K n`). -/
theorem compConst_bounds_of_coeffSurv9 {K n : ℕ} (hK : K ≤ 255) (hs : IsCoeffSurv K n) :
    3 ^ compOddCount K n - 2 ^ compOddCount K n ≤ compConst K n ∧
      compConst K n ≤ upperBound9 K (compOddCount K n) :=
  ⟨lowerConst_le_compConst9 K n, compConst_le_prefixUpper9 hK hs le_rfl⟩

/-- Every `Δo = 0` collision `a < b` of `IsCoeffSurv K` (`K ≤ 255`) satisfies
`(b - a) * 3 ^ o ≤ envNum9 K o`. -/
theorem collision_diff_mul_pow3_le_envNum9 {K a b : ℕ} (hK : K ≤ 255)
    (hsa : IsCoeffSurv K a) (hsb : IsCoeffSurv K b) (hab : a < b)
    (hiter : compIter K a = compIter K b) (hodd : compOddCount K a = compOddCount K b) :
    (b - a) * 3 ^ compOddCount K a ≤ envNum9 K (compOddCount K a) := by
  set o := compOddCount K a
  have ha := comp_affine K a
  have hb := comp_affine K b
  change 2 ^ K * compIter K a = 3 ^ o * a + compConst K a at ha
  change 2 ^ K * compIter K b = 3 ^ compOddCount K b * b + compConst K b at hb
  rw [hiter] at ha
  rw [← hodd] at hb
  have hdiff : (b - a) * 3 ^ o = compConst K a - compConst K b := by
    have hmul : (b - a) * 3 ^ o + 3 ^ o * a = 3 ^ o * b := by
      have : b = (b - a) + a := (Nat.sub_add_cancel (le_of_lt hab)).symm
      conv_rhs => rw [this]
      ring
    have heq : 3 ^ o * a + compConst K a = 3 ^ o * b + compConst K b := ha.symm.trans hb
    omega
  have hba : compConst K a ≤ upperBound9 K o := (compConst_bounds_of_coeffSurv9 hK hsa).2
  have hbb : 3 ^ o - 2 ^ o ≤ compConst K b := by
    simpa [← hodd] using (compConst_bounds_of_coeffSurv9 hK hsb).1
  have hoK : o ≤ K := compOddCount_le K a
  have hsub := (upperBound9_sub_eq_envNum9 hoK hK).2
  rw [hdiff, ← hsub]
  omega

private theorem sumTree9_upperBound9 {K o : ℕ} (hK : K ≤ 254) (hoK : o ≤ K) :
    sumTree9 8 0 (fun m =>
      if Nat.ble (m + 1) o then
        fastPow9 3 (o - 1 - m) *
          fastPow9 2 (if Nat.ble (maxPow2_9 m) (K - o + m) then maxPow2_9 m else K - o + m)
      else 0) = upperBound9 K o := by
  rw [sumTree9_eq 8 0]
  simp only [Nat.zero_add]
  have hsub : o ≤ 2 ^ 8 := by norm_num; omega
  have heq :
      ∑ i ∈ Finset.range (2 ^ 8),
        (if Nat.ble (i + 1) o then
          fastPow9 3 (o - 1 - i) *
            fastPow9 2 (if Nat.ble (maxPow2_9 i) (K - o + i) then maxPow2_9 i else K - o + i)
        else 0) =
      ∑ i ∈ Finset.range o,
        fastPow9 3 (o - 1 - i) *
          fastPow9 2 (if Nat.ble (maxPow2_9 i) (K - o + i) then maxPow2_9 i else K - o + i) := by
    rw [← Nat.add_sub_cancel' hsub, Finset.sum_range_add]
    have hL :
        ∑ i ∈ Finset.range o,
          (if Nat.ble (i + 1) o then
            fastPow9 3 (o - 1 - i) *
              fastPow9 2 (if Nat.ble (maxPow2_9 i) (K - o + i) then maxPow2_9 i else K - o + i)
          else 0) =
        ∑ i ∈ Finset.range o,
          fastPow9 3 (o - 1 - i) *
            fastPow9 2 (if Nat.ble (maxPow2_9 i) (K - o + i) then maxPow2_9 i else K - o + i) :=
      Finset.sum_congr rfl fun i hi => by simp [Nat.ble_eq.mpr (Finset.mem_range.mp hi)]
    have hR :
        ∑ i ∈ Finset.range (2 ^ 8 - o),
          (if Nat.ble (o + i + 1) o then
            fastPow9 3 (o - 1 - (o + i)) *
              fastPow9 2 (if Nat.ble (maxPow2_9 (o + i)) (K - o + (o + i)) then maxPow2_9 (o + i) else K - o + (o + i))
          else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        have hfalse : Nat.ble (o + i + 1) o = false :=
          Bool.eq_false_iff.mpr fun ht => by have := Nat.ble_eq.mp ht; omega
        simp [hfalse]
    rw [hL, hR, add_zero]
  rw [heq]
  unfold upperBound9
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmlt : m < o := Finset.mem_range.mp hm
  rw [ite_ble_eq_min9]
  have hmin_lt : min (maxPow2_9 m) (K - o + m) < 512 :=
    lt_of_le_of_lt (min_le_right _ _) (by omega)
  rw [fastPow9_eq 3 (o - 1 - m) (by omega), fastPow9_eq 2 _ hmin_lt]

private theorem checkEnvOne9_sound {K o D : ℕ} (hK : K ≤ 254) (hoK : o ≤ K)
    (hchk : checkEnvOne9 K o D = true) : envNum9 K o < D * 3 ^ o := by
  dsimp only [checkEnvOne9] at hchk
  have hhi :
      sumTree9 8 0 (fun m =>
        if Nat.ble (m + 1) o then
          let cap := K - o + m
          let a := maxPow2_9 m
          let idx := if Nat.ble a cap then a else cap
          fastPow9 3 (o - 1 - m) * fastPow9 2 idx
        else 0) = upperBound9 K o := sumTree9_upperBound9 hK hoK
  have hlo : fastPow9 3 o - fastPow9 2 o = 3 ^ o - 2 ^ o := by
    rw [fastPow9_eq 3 o (by omega), fastPow9_eq 2 o (by omega)]
  rw [hhi, hlo, fastPow9_eq 3 o (by omega)] at hchk
  have hble := Nat.ble_eq.mp hchk
  have hsub := (upperBound9_sub_eq_envNum9 hoK (by omega)).2
  omega

private theorem envNum9_mono_top {K Kmax o : ℕ} (hKKmax : K ≤ Kmax) (hoK : o ≤ K) :
    let o' := Kmax - K + o
    o' ≤ Kmax ∧ Kmax - o' = K - o ∧ 3 ^ (o' - o) * envNum9 K o ≤ envNum9 Kmax o' := by
  intro o'
  have ho'le : o' ≤ Kmax := by dsimp only [o']; omega
  have hgap : Kmax - o' = K - o := by dsimp only [o']; omega
  refine ⟨ho'le, hgap, ?_⟩
  unfold envNum9
  rw [Finset.mul_sum]
  have hsplit : o' = o + (o' - o) := by dsimp only [o']; omega
  conv_rhs => rw [hsplit, Finset.sum_range_add]
  refine le_trans ?_ (Nat.le_add_right _ _)
  refine Finset.sum_le_sum fun m hm => ?_
  have hmlt : m < o := Finset.mem_range.mp hm
  have hgap2 : Kmax - (o + (o' - o)) = K - o := by dsimp only [o']; omega
  have hexp : o + (o' - o) - 1 - m = (o' - o) + (o - 1 - m) := by dsimp only [o']; omega
  rw [hgap2, hexp, pow_add]
  ring_nf
  exact le_rfl

private theorem checkEnvBlock9_covers {Kmax D d b o : ℕ} (hKmax : Kmax ≤ 254)
    (hbo : b ≤ o) (holt : o < b + 2 ^ d) (hoK : o ≤ Kmax) (hsurv : 2 ^ Kmax ≤ 3 ^ o)
    (hchk : checkEnvBlock9 Kmax D d b = true) : envNum9 Kmax o < D * 3 ^ o := by
  dsimp only [checkEnvBlock9] at hchk
  rw [fastPow9_eq 2 Kmax (by omega), allTree9_eq d b] at hchk
  have hi := hchk (o - b) (by omega)
  rw [Nat.add_sub_cancel' hbo] at hi
  have hcond : (Nat.ble o Kmax && Nat.ble (2 ^ Kmax) (3 ^ o)) = true := by
    rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]
    exact ⟨hoK, hsurv⟩
  rw [fastPow9_eq 3 o (by omega), hcond] at hi
  simp only [↓reduceIte] at hi
  exact checkEnvOne9_sound hKmax hoK hi

/-- Unified multi-block analytic envelope soundness theorem lifting partitioned `checkEnvBlock9`
certificates at `Kmax ≤ 254` to ALL `2 ≤ K ≤ Kmax` and surviving `o` (`2^K ≤ 3^o`). -/
private theorem checkEnvMultiBlock9_sound {Kmax D lo : ℕ} (_hKmax : Kmax ≤ 254)
    (hlo : 1 ≤ lo → 3 ^ (lo - 1) < 2 ^ Kmax)
    (hcovers : ∀ o' : ℕ, lo ≤ o' → o' ≤ Kmax → envNum9 Kmax o' < D * 3 ^ o') :
    ∀ K o : ℕ, 2 ≤ K → K ≤ Kmax → o ≤ K → 2 ^ K ≤ 3 ^ o → envNum9 K o < D * 3 ^ o := by
  intro K o _ hKKmax hoK hsurv
  set o' := Kmax - K + o
  have ho'le : o' ≤ Kmax := by dsimp only [o']; omega
  have hpow23 : 2 ^ Kmax ≤ 3 ^ o' := by
    have hsplitK : Kmax = (Kmax - K) + K := by omega
    have hsplitO : o' = (Kmax - K) + o := rfl
    conv_lhs => rw [hsplitK, pow_add]
    conv_rhs => rw [hsplitO, pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) hsurv
  have hge_lo : lo ≤ o' := by
    by_contra hlt
    have ho'lt : o' < lo := Nat.lt_of_not_ge hlt
    have hlo1 : 1 ≤ lo := by omega
    have h3le : 3 ^ o' ≤ 3 ^ (lo - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hbad := hlo hlo1
    omega
  have htop_lt : envNum9 Kmax o' < D * 3 ^ o' := hcovers o' hge_lo ho'le
  have hmono := (envNum9_mono_top hKKmax hoK).2.2
  have hsplit3 : 3 ^ o' = 3 ^ (o' - o) * 3 ^ o := by
    conv_lhs => rw [show o' = (o' - o) + o by dsimp only [o']; omega, pow_add]
  have hmul : 3 ^ (o' - o) * envNum9 K o < 3 ^ (o' - o) * (D * 3 ^ o) := by
    have hlt := lt_of_le_of_lt hmono htop_lt
    dsimp only [o'] at hlt hsplit3 ⊢
    rw [hsplit3] at hlt
    linarith
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem env136_ok : checkEnvBlock9 136 20 6 86 = true := rfl
private theorem env162_ok_a : checkEnvBlock9 162 24 5 103 = true := rfl
private theorem env162_ok_b : checkEnvBlock9 162 24 5 135 = true := rfl
private theorem env188_ok_a : checkEnvBlock9 188 28 5 119 = true := rfl
private theorem env188_ok_b : checkEnvBlock9 188 28 5 151 = true := rfl
private theorem env188_ok_c : checkEnvBlock9 188 28 3 183 = true := rfl
private theorem env200_ok_a : checkEnvBlock9 200 30 5 127 = true := rfl
private theorem env200_ok_b : checkEnvBlock9 200 30 5 159 = true := rfl
private theorem env200_ok_c : checkEnvBlock9 200 30 4 191 = true := rfl

private theorem cross137_ok : checkEnvOne9 137 87 20 = false := rfl
private theorem cross163_ok : checkEnvOne9 163 104 24 = false := rfl
private theorem cross189_ok : checkEnvOne9 189 120 28 = false := rfl

private theorem surv136_low : 3 ^ 85 < 2 ^ 136 := by norm_num
private theorem surv162_low : 3 ^ 102 < 2 ^ 162 := by norm_num
private theorem surv188_low : 3 ^ 118 < 2 ^ 188 := by norm_num
private theorem surv200_low : 3 ^ 126 < 2 ^ 200 := by norm_num

private theorem env136_all :
    ∀ K o : ℕ, 2 ≤ K → K ≤ 136 → o ≤ K → 2 ^ K ≤ 3 ^ o → envNum9 K o < 20 * 3 ^ o :=
  checkEnvMultiBlock9_sound (by norm_num) (fun _ => surv136_low) fun o' hlo hoK =>
    checkEnvBlock9_covers (by norm_num) hlo (by norm_num at hlo ⊢; omega) hoK
      (by have : o' = (o' - 86) + 86 := by omega
          calc 2 ^ 136 ≤ 3 ^ 86 := by norm_num
            _ ≤ 3 ^ o' := Nat.pow_le_pow_right (by decide) hlo)
      env136_ok

private theorem env162_all :
    ∀ K o : ℕ, 2 ≤ K → K ≤ 162 → o ≤ K → 2 ^ K ≤ 3 ^ o → envNum9 K o < 24 * 3 ^ o :=
  checkEnvMultiBlock9_sound (by norm_num) (fun _ => surv162_low) fun o' hlo hoK => by
    have hsurv : 2 ^ 162 ≤ 3 ^ o' :=
      le_trans (by norm_num : 2 ^ 162 ≤ 3 ^ 103) (Nat.pow_le_pow_right (by decide) hlo)
    by_cases hsplit : o' < 135
    · exact checkEnvBlock9_covers (by norm_num) hlo (by omega) hoK hsurv env162_ok_a
    · exact checkEnvBlock9_covers (by norm_num) (by omega) (by norm_num; omega) hoK hsurv env162_ok_b

private theorem env188_all :
    ∀ K o : ℕ, 2 ≤ K → K ≤ 188 → o ≤ K → 2 ^ K ≤ 3 ^ o → envNum9 K o < 28 * 3 ^ o :=
  checkEnvMultiBlock9_sound (by norm_num) (fun _ => surv188_low) fun o' hlo hoK => by
    have hsurv : 2 ^ 188 ≤ 3 ^ o' :=
      le_trans (by norm_num : 2 ^ 188 ≤ 3 ^ 119) (Nat.pow_le_pow_right (by decide) hlo)
    by_cases h1 : o' < 151
    · exact checkEnvBlock9_covers (by norm_num) hlo (by omega) hoK hsurv env188_ok_a
    · by_cases h2 : o' < 183
      · exact checkEnvBlock9_covers (by norm_num) (by omega) (by omega) hoK hsurv env188_ok_b
      · exact checkEnvBlock9_covers (by norm_num) (by omega) (by norm_num; omega) hoK hsurv env188_ok_c

private theorem env200_all :
    ∀ K o : ℕ, 2 ≤ K → K ≤ 200 → o ≤ K → 2 ^ K ≤ 3 ^ o → envNum9 K o < 30 * 3 ^ o :=
  checkEnvMultiBlock9_sound (by norm_num) (fun _ => surv200_low) fun o' hlo hoK => by
    have hsurv : 2 ^ 200 ≤ 3 ^ o' :=
      le_trans (by norm_num : 2 ^ 200 ≤ 3 ^ 127) (Nat.pow_le_pow_right (by decide) hlo)
    by_cases h1 : o' < 159
    · exact checkEnvBlock9_covers (by norm_num) hlo (by omega) hoK hsurv env200_ok_a
    · by_cases h2 : o' < 191
      · exact checkEnvBlock9_covers (by norm_num) (by omega) (by omega) hoK hsurv env200_ok_b
      · exact checkEnvBlock9_covers (by norm_num) (by omega) (by norm_num; omega) hoK hsurv env200_ok_c

private theorem surv_collision_diff_lt_of_env9 {Kmax D : ℕ} (hKmax : Kmax ≤ 254)
    (henv : ∀ K o : ℕ, 2 ≤ K → K ≤ Kmax → o ≤ K → 2 ^ K ≤ 3 ^ o → envNum9 K o < D * 3 ^ o)
    {K off r₁ r₂ : ℕ}
    (hK2 : 2 ≤ K) (hKKmax : K ≤ Kmax) (hoff : 2 ^ K ≤ off)
    (hr₁ : r₁ < 2 ^ K) (hr₂ : r₂ < 2 ^ K) (hrlt : r₁ < r₂)
    (hs₁ : IsCoeffSurv K (off + r₁)) (hs₂ : IsCoeffSurv K (off + r₂))
    (heq : compIter K (off + r₁) = compIter K (off + r₂)) :
    r₂ - r₁ < D := by
  have hK1 : 1 ≤ K := by omega
  have hodd : compOddCount K (off + r₁) = compOddCount K (off + r₂) :=
    surv_compIter_eq_forces_deltaO_zero hK1 hoff hr₁ hr₂ hs₁ hs₂ heq
  have hsurvK : 2 ^ K ≤ 3 ^ compOddCount K (off + r₁) := hs₁ K hK1 le_rfl
  have hoK : compOddCount K (off + r₁) ≤ K := compOddCount_le K _
  have hdiff_le := collision_diff_mul_pow3_le_envNum9 (by omega) hs₁ hs₂ (by omega) heq hodd
  have henv_lt := henv K (compOddCount K (off + r₁)) hK2 hKKmax hoK hsurvK
  have hmul : (off + r₂ - (off + r₁)) * 3 ^ compOddCount K (off + r₁) <
      D * 3 ^ compOddCount K (off + r₁) := lt_of_le_of_lt hdiff_le henv_lt
  have hpos : 0 < 3 ^ compOddCount K (off + r₁) := by positivity
  have hlt := Nat.lt_of_mul_lt_mul_right hmul
  omega

/-- **`d ≥ 20` Impossibility Theorem (`2 ≤ K ≤ 136`, `2^{136}` Scale!)**:
For ALL `2 ≤ K ≤ 136` and `off ≥ 2^K`, any distinct colliding `S_K` pair `r₁ < r₂ < 2^K` satisfies
`r₂ - r₁ ∈ {4, 8, 12, 16}`. -/
theorem surv_no_diff_ge_20_le_136 {K off r₁ r₂ : ℕ}
    (hK2 : 2 ≤ K) (hK136 : K ≤ 136) (hoff : 2 ^ K ≤ off)
    (hr₁ : r₁ < 2 ^ K) (hr₂ : r₂ < 2 ^ K) (hrlt : r₁ < r₂)
    (hs₁ : IsCoeffSurv K (off + r₁)) (hs₂ : IsCoeffSurv K (off + r₂))
    (heq : compIter K (off + r₁) = compIter K (off + r₂)) :
    r₂ - r₁ < 20 ∧
      (r₂ - r₁ = 4 ∨ r₂ - r₁ = 8 ∨ r₂ - r₁ = 12 ∨ r₂ - r₁ = 16) := by
  have h4 := coeffSurv_two_diff_four_dvd hK2 hs₁ hs₂ (by omega)
  have hlt20 := surv_collision_diff_lt_of_env9 (by norm_num) env136_all
    hK2 hK136 hoff hr₁ hr₂ hrlt hs₁ hs₂ heq
  omega

/-- **`d ≥ 24` Impossibility Theorem (`2 ≤ K ≤ 162`, `2^{162}` Scale!)**:
For ALL `2 ≤ K ≤ 162` and `off ≥ 2^K`, any distinct colliding `S_K` pair `r₁ < r₂ < 2^K` satisfies
`r₂ - r₁ ∈ {4, 8, 12, 16, 20}`. -/
theorem surv_no_diff_ge_24_le_162 {K off r₁ r₂ : ℕ}
    (hK2 : 2 ≤ K) (hK162 : K ≤ 162) (hoff : 2 ^ K ≤ off)
    (hr₁ : r₁ < 2 ^ K) (hr₂ : r₂ < 2 ^ K) (hrlt : r₁ < r₂)
    (hs₁ : IsCoeffSurv K (off + r₁)) (hs₂ : IsCoeffSurv K (off + r₂))
    (heq : compIter K (off + r₁) = compIter K (off + r₂)) :
    r₂ - r₁ < 24 ∧
      (r₂ - r₁ = 4 ∨ r₂ - r₁ = 8 ∨ r₂ - r₁ = 12 ∨ r₂ - r₁ = 16 ∨ r₂ - r₁ = 20) := by
  have h4 := coeffSurv_two_diff_four_dvd hK2 hs₁ hs₂ (by omega)
  have hlt24 := surv_collision_diff_lt_of_env9 (by norm_num) env162_all
    hK2 hK162 hoff hr₁ hr₂ hrlt hs₁ hs₂ heq
  omega

/-- **`d ≥ 28` Impossibility Theorem (`2 ≤ K ≤ 188`, `2^{188}` Scale!)**:
For ALL `2 ≤ K ≤ 188` and `off ≥ 2^K`, any distinct colliding `S_K` pair `r₁ < r₂ < 2^K` satisfies
`r₂ - r₁ ∈ {4, 8, 12, 16, 20, 24}`. -/
theorem surv_no_diff_ge_28_le_188 {K off r₁ r₂ : ℕ}
    (hK2 : 2 ≤ K) (hK188 : K ≤ 188) (hoff : 2 ^ K ≤ off)
    (hr₁ : r₁ < 2 ^ K) (hr₂ : r₂ < 2 ^ K) (hrlt : r₁ < r₂)
    (hs₁ : IsCoeffSurv K (off + r₁)) (hs₂ : IsCoeffSurv K (off + r₂))
    (heq : compIter K (off + r₁) = compIter K (off + r₂)) :
    r₂ - r₁ < 28 ∧
      (r₂ - r₁ = 4 ∨ r₂ - r₁ = 8 ∨ r₂ - r₁ = 12 ∨ r₂ - r₁ = 16 ∨
        r₂ - r₁ = 20 ∨ r₂ - r₁ = 24) := by
  have h4 := coeffSurv_two_diff_four_dvd hK2 hs₁ hs₂ (by omega)
  have hlt28 := surv_collision_diff_lt_of_env9 (by norm_num) env188_all
    hK2 hK188 hoff hr₁ hr₂ hrlt hs₁ hs₂ heq
  omega

/-- **`d ≥ 30` Double-Century Impossibility Theorem (`2 ≤ K ≤ 200`, `2^{200}` Scale!)**:
For ALL `2 ≤ K ≤ 200` and `off ≥ 2^K`, any distinct colliding `S_K` pair `r₁ < r₂ < 2^K` satisfies
`r₂ - r₁ < 30` (`r₂ - r₁ ∈ {4, 8, 12, 16, 20, 24, 28}`). -/
theorem surv_no_diff_ge_30_le_200 {K off r₁ r₂ : ℕ}
    (hK2 : 2 ≤ K) (hK200 : K ≤ 200) (hoff : 2 ^ K ≤ off)
    (hr₁ : r₁ < 2 ^ K) (hr₂ : r₂ < 2 ^ K) (hrlt : r₁ < r₂)
    (hs₁ : IsCoeffSurv K (off + r₁)) (hs₂ : IsCoeffSurv K (off + r₂))
    (heq : compIter K (off + r₁) = compIter K (off + r₂)) :
    r₂ - r₁ < 30 ∧
      (r₂ - r₁ = 4 ∨ r₂ - r₁ = 8 ∨ r₂ - r₁ = 12 ∨ r₂ - r₁ = 16 ∨
        r₂ - r₁ = 20 ∨ r₂ - r₁ = 24 ∨ r₂ - r₁ = 28) := by
  have h4 := coeffSurv_two_diff_four_dvd hK2 hs₁ hs₂ (by omega)
  have hlt30 := surv_collision_diff_lt_of_env9 (by norm_num) env200_all
    hK2 hK200 hoff hr₁ hr₂ hrlt hs₁ hs₂ heq
  omega

private theorem checkEnvOne9_false_ge {K o D : ℕ} (hK : K ≤ 254) (hoK : o ≤ K)
    (hchk : checkEnvOne9 K o D = false) : D * 3 ^ o ≤ envNum9 K o := by
  dsimp only [checkEnvOne9] at hchk
  have hhi := sumTree9_upperBound9 hK hoK
  have hlo : fastPow9 3 o - fastPow9 2 o = 3 ^ o - 2 ^ o := by
    rw [fastPow9_eq 3 o (by omega), fastPow9_eq 2 o (by omega)]
  rw [hhi, hlo, fastPow9_eq 3 o (by omega)] at hchk
  have hnot : ¬ (upperBound9 K o - (3 ^ o - 2 ^ o) + 1 ≤ D * 3 ^ o) := fun h => by
    have : Nat.ble (upperBound9 K o - (3 ^ o - 2 ^ o) + 1) (D * 3 ^ o) = true := Nat.ble_eq.mpr h
    rw [hchk] at this; contradiction
  have hsub := (upperBound9_sub_eq_envNum9 hoK (by omega)).2
  omega

/-- **Double-Century Crossing Ladder Thresholds (`K = 137, 163, 189`)**:
`envNum9 K o` first reaches `20 * 3^o` at `(K = 137, o = 87)`, `24 * 3^o` at `(K = 163, o = 104)`,
and `28 * 3^o` at `(K = 189, o = 120)`. -/
theorem double_century_crossing_thresholds :
    20 * 3 ^ 87 ≤ envNum9 137 87 ∧
    24 * 3 ^ 104 ≤ envNum9 163 104 ∧
    28 * 3 ^ 120 ≤ envNum9 189 120 :=
  ⟨checkEnvOne9_false_ge (by norm_num) (by norm_num) cross137_ok,
   checkEnvOne9_false_ge (by norm_num) (by norm_num) cross163_ok,
   checkEnvOne9_false_ge (by norm_num) (by norm_num) cross189_ok⟩

/-! ### `O(K)` 3-Chunk Kernel Verifier & `{20, 24}` Witnesses + `{4..24}` Sextet -/

/-- `O(rem)` kernel loop certifying Terras survival (`2^t ≤ 3^o`), non-dropping (`r0 ≤ cur`),
final state `compIter`, and odd count `compOddCount`. -/
def trajCheckLoop : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool × Bool × ℕ × ℕ
  | 0, _, _, _, cur, o => (true, true, cur, o)
  | rem + 1, t, r0, p2t, cur, o =>
      let odd := cur % 2 == 1
      let cur' := if odd then (3 * cur + 1) / 2 else cur / 2
      let o' := if odd then o + 1 else o
      let p2' := 2 * p2t
      let survHere := Nat.ble p2' (3 ^ o')
      let nonDropHere := Nat.ble r0 cur'
      let (sRest, ndRest, vEnd, oEnd) := trajCheckLoop rem (t + 1) r0 p2' cur' o'
      (survHere && sRest, nonDropHere && ndRest, vEnd, oEnd)

private theorem trajCheckLoop_sound (rem t r₀ cur o : ℕ) :
    let res := trajCheckLoop rem t r₀ (2 ^ t) cur o
    res.2.2.1 = compIter rem cur ∧
    res.2.2.2 = o + compOddCount rem cur ∧
    (res.1 = true ↔ ∀ j : ℕ, 1 ≤ j → j ≤ rem → 2 ^ (t + j) ≤ 3 ^ (o + compOddCount j cur)) ∧
    (res.2.1 = true ↔ ∀ j : ℕ, 1 ≤ j → j ≤ rem → r₀ ≤ compIter j cur) := by
  induction rem generalizing t cur o with
  | zero =>
      simp only [trajCheckLoop, compIter_zero, compOddCount, Nat.add_zero, true_iff, true_and]
      exact ⟨fun _ h1 h0 => by omega, fun _ h1 h0 => by omega⟩
  | succ rem ih =>
      have hpow : 2 * 2 ^ t = 2 ^ (t + 1) := by rw [pow_succ']
      have ih_spec := ih (t + 1) (compStep cur)
      by_cases hodd : cur % 2 = 1
      · have hbo : (cur % 2 == 1) = true := beq_iff_eq.mpr hodd
        have hstep : (3 * cur + 1) / 2 = compStep cur := (compStep_odd hodd).symm
        have ih' := ih_spec (o + 1)
        dsimp only at ih'
        simp only [trajCheckLoop, hbo, ↓reduceIte, hstep, hpow]
        rw [ih'.1, ih'.2.1, compIter_succ]
        have hodd_step : o + compOddCount (rem + 1) cur = o + 1 + compOddCount rem (compStep cur) := by
          simp only [compOddCount, show ¬ cur % 2 = 0 by omega, ↓reduceIte]; omega
        refine ⟨rfl, hodd_step.symm, ?_, ?_⟩
        · constructor
          · intro h j hj1 hjle
            simp only [Bool.and_eq_true, Nat.ble_eq] at h
            rcases Nat.eq_or_lt_of_le hj1 with rfl | hjgt
            · simp only [compOddCount, show ¬ cur % 2 = 0 by omega, ↓reduceIte]
              simpa [Nat.add_comm 1 (compOddCount _ _)] using h.1
            · have hsub := ih'.2.2.1.mp h.2 (j - 1) (by omega) (by omega)
              rw [show t + 1 + (j - 1) = t + j by omega] at hsub
              have hjo : compOddCount j cur = 1 + compOddCount (j - 1) (compStep cur) := by
                rw [show j = (j - 1) + 1 by omega]; simp [compOddCount, show ¬ cur % 2 = 0 by omega]
              rwa [hjo, ← Nat.add_assoc]
          · intro h
            simp only [Bool.and_eq_true, Nat.ble_eq]
            refine ⟨?_, ih'.2.2.1.mpr fun j hj1 hjle => ?_⟩
            · have h1 := h 1 le_rfl (by omega)
              simpa [compOddCount, show ¬ cur % 2 = 0 by omega] using h1
            · have h1 := h (j + 1) (by omega) (by omega)
              rw [show t + (j + 1) = t + 1 + j by omega] at h1
              have hjo : compOddCount (j + 1) cur = 1 + compOddCount j (compStep cur) := by
                simp [compOddCount, show ¬ cur % 2 = 0 by omega]
              rwa [hjo, ← Nat.add_assoc] at h1
        · constructor
          · intro h j hj1 hjle
            simp only [Bool.and_eq_true, Nat.ble_eq] at h
            rcases Nat.eq_or_lt_of_le hj1 with rfl | hjgt
            · simpa [compIter_succ] using h.1
            · have hsub := ih'.2.2.2.mp h.2 (j - 1) (by omega) (by omega)
              rwa [← compIter_succ, show j - 1 + 1 = j by omega] at hsub
          · intro h
            simp only [Bool.and_eq_true, Nat.ble_eq]
            refine ⟨by simpa [compIter_succ] using h 1 le_rfl (by omega),
              ih'.2.2.2.mpr fun j hj1 hjle => ?_⟩
            have h1 := h (j + 1) (by omega) (by omega)
            rwa [compIter_succ] at h1
      · have hev : cur % 2 = 0 := by omega
        have hbo : (cur % 2 == 1) = false := beq_false_of_ne hodd
        have hstep : cur / 2 = compStep cur := (compStep_even hev).symm
        have ih' := ih_spec o
        dsimp only at ih'
        simp only [trajCheckLoop, hbo, Bool.false_eq_true, ↓reduceIte, hstep, hpow]
        rw [ih'.1, ih'.2.1, compIter_succ]
        have hev_step : o + compOddCount (rem + 1) cur = o + compOddCount rem (compStep cur) := by
          simp only [compOddCount, hev, ↓reduceIte, zero_add]
        refine ⟨rfl, hev_step.symm, ?_, ?_⟩
        · constructor
          · intro h j hj1 hjle
            simp only [Bool.and_eq_true, Nat.ble_eq] at h
            rcases Nat.eq_or_lt_of_le hj1 with rfl | hjgt
            · simpa [compOddCount, hev] using h.1
            · have hsub := ih'.2.2.1.mp h.2 (j - 1) (by omega) (by omega)
              rw [show t + 1 + (j - 1) = t + j by omega] at hsub
              have hjo : compOddCount j cur = compOddCount (j - 1) (compStep cur) := by
                rw [show j = (j - 1) + 1 by omega]; simp [compOddCount, hev]
              rwa [hjo]
          · intro h
            simp only [Bool.and_eq_true, Nat.ble_eq]
            refine ⟨?_, ih'.2.2.1.mpr fun j hj1 hjle => ?_⟩
            · have h1 := h 1 le_rfl (by omega)
              simpa [compOddCount, hev] using h1
            · have h1 := h (j + 1) (by omega) (by omega)
              rw [show t + (j + 1) = t + 1 + j by omega] at h1
              have hjo : compOddCount (j + 1) cur = compOddCount j (compStep cur) := by
                simp [compOddCount, hev]
              rwa [hjo] at h1
        · constructor
          · intro h j hj1 hjle
            simp only [Bool.and_eq_true, Nat.ble_eq] at h
            rcases Nat.eq_or_lt_of_le hj1 with rfl | hjgt
            · simpa [compIter_succ] using h.1
            · have hsub := ih'.2.2.2.mp h.2 (j - 1) (by omega) (by omega)
              rwa [← compIter_succ, show j - 1 + 1 = j by omega] at hsub
          · intro h
            simp only [Bool.and_eq_true, Nat.ble_eq]
            refine ⟨by simpa [compIter_succ] using h 1 le_rfl (by omega),
              ih'.2.2.2.mpr fun j hj1 hjle => ?_⟩
            have h1 := h (j + 1) (by omega) (by omega)
            rwa [compIter_succ] at h1

private theorem trajCheck3_sound {k₁ k₂ k₃ r mid1 o1 mid2 o2 target oEnd : ℕ}
    (h1 : trajCheckLoop k₁ 0 r (2 ^ 0) r 0 = (true, true, mid1, o1))
    (h2 : trajCheckLoop k₂ k₁ r (2 ^ k₁) mid1 o1 = (true, true, mid2, o2))
    (h3 : trajCheckLoop k₃ (k₁ + k₂) r (2 ^ (k₁ + k₂)) mid2 o2 = (true, true, target, oEnd)) :
    IsCoeffSurv (k₁ + k₂ + k₃) r ∧
      (∀ t ≤ k₁ + k₂ + k₃, r ≤ compIter t r) ∧
      compIter (k₁ + k₂ + k₃) r = target ∧
      compOddCount (k₁ + k₂ + k₃) r = oEnd := by
  have s1 := trajCheckLoop_sound k₁ 0 r r 0
  rw [h1] at s1
  have s2 := trajCheckLoop_sound k₂ k₁ r mid1 o1
  rw [h2] at s2
  have s3 := trajCheckLoop_sound k₃ (k₁ + k₂) r mid2 o2
  rw [h3] at s3
  have hm1 : compIter k₁ r = mid1 := s1.1.symm
  have ho1 : compOddCount k₁ r = o1 := by simpa using s1.2.1.symm
  have hm2 : compIter (k₁ + k₂) r = mid2 := by
    rw [add_comm k₁ k₂, compIter_add, hm1, ← s2.1]
  have ho2 : compOddCount (k₁ + k₂) r = o2 := by
    rw [compOddCount_add_right, ho1, hm1, ← s2.2.1]
  have hend : compIter (k₁ + k₂ + k₃) r = target := by
    rw [add_comm (k₁ + k₂) k₃, compIter_add, hm2, ← s3.1]
  have hoend : compOddCount (k₁ + k₂ + k₃) r = oEnd := by
    rw [compOddCount_add_right, ho2, hm2, ← s3.2.1]
  refine ⟨?_, ?_, hend, hoend⟩
  · intro t ht1 htK
    by_cases ht_a : t ≤ k₁
    · simpa using s1.2.2.1.mp rfl t ht1 ht_a
    · by_cases ht_b : t ≤ k₁ + k₂
      · have hj := s2.2.2.1.mp rfl (t - k₁) (by omega) (by omega)
        rw [show k₁ + (t - k₁) = t by omega, ← ho1, ← hm1, ← compOddCount_add_right,
          show k₁ + (t - k₁) = t by omega] at hj
        exact hj
      · have hj := s3.2.2.1.mp rfl (t - (k₁ + k₂)) (by omega) (by omega)
        rw [show k₁ + k₂ + (t - (k₁ + k₂)) = t by omega, ← ho2, ← hm2, ← compOddCount_add_right,
          show k₁ + k₂ + (t - (k₁ + k₂)) = t by omega] at hj
        exact hj
  · intro t htK
    by_cases ht0 : t = 0
    · subst ht0; simp [compIter_zero]
    · by_cases ht_a : t ≤ k₁
      · exact s1.2.2.2.mp rfl t (by omega) ht_a
      · by_cases ht_b : t ≤ k₁ + k₂
        · have hj := s2.2.2.2.mp rfl (t - k₁) (by omega) (by omega)
          rw [← hm1, ← compIter_add, Nat.sub_add_cancel (by omega)] at hj
          exact hj
        · have hj := s3.2.2.2.mp rfl (t - (k₁ + k₂)) (by omega) (by omega)
          rw [← hm2, ← compIter_add, Nat.sub_add_cancel (by omega)] at hj
          exact hj

private theorem witness_3chunk_of_checks {k₁ k₂ k₃ a b am1 ao1 am2 ao2 bm1 bo1 bm2 bo2 target oEnd : ℕ}
    (ha1 : trajCheckLoop k₁ 0 a (2 ^ 0) a 0 = (true, true, am1, ao1))
    (ha2 : trajCheckLoop k₂ k₁ a (2 ^ k₁) am1 ao1 = (true, true, am2, ao2))
    (ha3 : trajCheckLoop k₃ (k₁ + k₂) a (2 ^ (k₁ + k₂)) am2 ao2 = (true, true, target, oEnd))
    (hb1 : trajCheckLoop k₁ 0 b (2 ^ 0) b 0 = (true, true, bm1, bo1))
    (hb2 : trajCheckLoop k₂ k₁ b (2 ^ k₁) bm1 bo1 = (true, true, bm2, bo2))
    (hb3 : trajCheckLoop k₃ (k₁ + k₂) b (2 ^ (k₁ + k₂)) bm2 bo2 = (true, true, target, oEnd)) :
    IsCoeffSurv (k₁ + k₂ + k₃) a ∧ IsCoeffSurv (k₁ + k₂ + k₃) b ∧
      (∀ t ≤ k₁ + k₂ + k₃, a ≤ compIter t a ∧ b ≤ compIter t b) ∧
      compOddCount (k₁ + k₂ + k₃) a = oEnd ∧ compOddCount (k₁ + k₂ + k₃) b = oEnd ∧
      compIter (k₁ + k₂ + k₃) a = target ∧ compIter (k₁ + k₂ + k₃) b = target ∧
      (∀ q : ℕ, compIter (k₁ + k₂ + k₃) (2 ^ (k₁ + k₂ + k₃) * q + a) =
        compIter (k₁ + k₂ + k₃) (2 ^ (k₁ + k₂ + k₃) * q + b)) := by
  have sa := trajCheck3_sound ha1 ha2 ha3
  have sb := trajCheck3_sound hb1 hb2 hb3
  refine ⟨sa.1, sb.1, fun t ht => ⟨sa.2.1 t ht, sb.2.1 t ht⟩,
    sa.2.2.2, sb.2.2.2, sa.2.2.1, sb.2.2.1, fun q => ?_⟩
  rw [compIter_add_two_pow_mul, compIter_add_two_pow_mul, sa.2.2.2, sb.2.2.2, sa.2.2.1, sb.2.2.1]

/-- Base residue `r₁` of the certified `d = +20` `S_{151}` collision witness (`[GR3]`). -/
def w20R1 : ℕ := 1029488142938036402403062885006569338182248519
private def w20Am1 : ℕ := 1206227675218927703890900559707630554496708315
private def w20Am2 : ℕ := 1413309336726991975257449506100611593816363001
private def w20Bm1 : ℕ := 879339975234598296136466508026862674228100373174
private def w20Bm2 : ℕ := 9272722558265794349664126209526112667029157691113
/-- Common compressed step-`151` target of the `d = +20` `S_{151}` witness pair (`[GR3]`). -/
def w20End : ℕ := 2294734562322186313094502732584610042105728105

private theorem w20_a1 : trajCheckLoop 60 0 w20R1 (2 ^ 0) w20R1 0 = (true, true, w20Am1, 38) := rfl
private theorem w20_a2 : trajCheckLoop 60 60 w20R1 (2 ^ 60) w20Am1 38 = (true, true, w20Am2, 76) := rfl
private theorem w20_a3 : trajCheckLoop 31 120 w20R1 (2 ^ 120) w20Am2 76 = (true, true, w20End, 96) := rfl
private theorem w20_b1 :
    trajCheckLoop 60 0 (w20R1 + 20) (2 ^ 0) (w20R1 + 20) 0 = (true, true, w20Bm1, 44) := rfl
private theorem w20_b2 :
    trajCheckLoop 60 60 (w20R1 + 20) (2 ^ 60) w20Bm1 44 = (true, true, w20Bm2, 84) := rfl
private theorem w20_b3 :
    trajCheckLoop 31 120 (w20R1 + 20) (2 ^ 120) w20Bm2 84 = (true, true, w20End, 96) := rfl

/-- Base residue `r₁` of the certified `d = +24` `S_{171}` collision witness (`[GS2]`). -/
def w24R1 : ℕ := 1486085296486647113427476721970029120899877203716583
private def w24Am1 : ℕ := 1741212101037292883013348701525434070202619402790779
private def w24Am2 : ℕ := 2040138333894043460199308116456827578319212848369657
private def w24Bm1 : ℕ := 11424092594905678605450580830708372934599385901710430042
private def w24Bm2 : ℕ := 13385347608678819142367660552073245741352355498153388366
/-- Common compressed step-`171` target of the `d = +24` `S_{171}` witness pair (`[GS2]`). -/
def w24End : ℕ := 5036527889087888172145561751866432087465090342492049

private theorem w24_a1 : trajCheckLoop 60 0 w24R1 (2 ^ 0) w24R1 0 = (true, true, w24Am1, 38) := rfl
private theorem w24_a2 : trajCheckLoop 60 60 w24R1 (2 ^ 60) w24Am1 38 = (true, true, w24Am2, 76) := rfl
private theorem w24_a3 : trajCheckLoop 51 120 w24R1 (2 ^ 120) w24Am2 76 = (true, true, w24End, 109) := rfl
private theorem w24_b1 :
    trajCheckLoop 60 0 (w24R1 + 24) (2 ^ 0) (w24R1 + 24) 0 = (true, true, w24Bm1, 46) := rfl
private theorem w24_b2 :
    trajCheckLoop 60 60 (w24R1 + 24) (2 ^ 60) w24Bm1 46 = (true, true, w24Bm2, 84) := rfl
private theorem w24_b3 :
    trajCheckLoop 51 120 (w24R1 + 24) (2 ^ 120) w24Bm2 84 = (true, true, w24End, 109) := rfl

/-- **Certified Explicit `d = +20` `S_{151}` Witness (`K = 151, o = 96`, `[GR3]`)**:
`r₁ = 1,029,488,142,938,036,402,403,062,885,006,569,338,182,248,519`, `r₂ = r₁ + 20` both stay
`≥ start` through `t ≤ 151` and merge onto `2,294,734,562,322,186,313,094,502,732,584,610,042,105,728,105`
(lifting cleanly to all `2^{151} * q + r₁, r₂`). -/
theorem witness_d20_s151 :
    let r₁ := 1029488142938036402403062885006569338182248519
    let r₂ := r₁ + 20
    r₁ < 2 ^ 151 ∧ r₁ % 128 = 71 ∧ r₁ % 256 = 71 ∧
      IsCoeffSurv 151 r₁ ∧ IsCoeffSurv 151 r₂ ∧
      (∀ t ≤ 151, r₁ ≤ compIter t r₁ ∧ r₂ ≤ compIter t r₂) ∧
      compOddCount 151 r₁ = 96 ∧ compOddCount 151 r₂ = 96 ∧
      compIter 151 r₁ = w20End ∧ compIter 151 r₂ = w20End ∧
      (∀ q : ℕ, compIter 151 (2 ^ 151 * q + r₁) = compIter 151 (2 ^ 151 * q + r₂)) := by
  refine ⟨by norm_num [w20R1], by norm_num [w20R1], by norm_num [w20R1], ?_⟩
  simpa [show (60 + 60 + 31 : ℕ) = 151 by norm_num, w20R1] using
    witness_3chunk_of_checks w20_a1 w20_a2 w20_a3 w20_b1 w20_b2 w20_b3

/-- **Certified Explicit `d = +24` `S_{171}` Witness (`K = 171, o = 109`, `[GS2]`)**:
`r₁ = 1,486,085,296,486,647,113,427,476,721,970,029,120,899,877,203,716,583`, `r₂ = r₁ + 24` both
stay `≥ start` through `t ≤ 171` and merge onto `w24End` (lifting cleanly to all `2^{171} * q + r₁, r₂`). -/
theorem witness_d24_s171 :
    let r₁ := 1486085296486647113427476721970029120899877203716583
    let r₂ := r₁ + 24
    r₁ < 2 ^ 171 ∧ r₁ % 128 = 103 ∧ r₁ % 256 = 231 ∧
      IsCoeffSurv 171 r₁ ∧ IsCoeffSurv 171 r₂ ∧
      (∀ t ≤ 171, r₁ ≤ compIter t r₁ ∧ r₂ ≤ compIter t r₂) ∧
      compOddCount 171 r₁ = 109 ∧ compOddCount 171 r₂ = 109 ∧
      compIter 171 r₁ = w24End ∧ compIter 171 r₂ = w24End ∧
      (∀ q : ℕ, compIter 171 (2 ^ 171 * q + r₁) = compIter 171 (2 ^ 171 * q + r₂)) := by
  refine ⟨by norm_num [w24R1], by norm_num [w24R1], by norm_num [w24R1], ?_⟩
  simpa [show (60 + 60 + 51 : ℕ) = 171 by norm_num, w24R1] using
    witness_3chunk_of_checks w24_a1 w24_a2 w24_a3 w24_b1 w24_b2 w24_b3

/-- **Complete `{4, 8, 12, 16, 20, 24}` `4ℤ` Collision Witness Sextet (`K = 43, 67, 94, 119, 151, 171`)**:
Unifies the committed `{4, 8, 12, 16}` witnesses (together with minimal `K_min = 34` `s34`) and
the new `{20, 24}` double-century witnesses (`IsCoeffSurv`, non-drop, `compOddCount`, merger, `2^K * q` lift). -/
theorem four_z_witness_sextet :
    (IsCoeffSurv 34 5348744187 ∧ IsCoeffSurv 34 5348744191 ∧
      compIter 34 5348744187 = compIter 34 5348744191) ∧
    (IsCoeffSurv 43 9534459 ∧ IsCoeffSurv 43 9534463 ∧ compIter 43 9534459 = compIter 43 9534463) ∧
    (IsCoeffSurv 67 143295685806159055079 ∧ IsCoeffSurv 67 143295685806159055087 ∧
      compIter 67 143295685806159055079 = compIter 67 143295685806159055087) ∧
    (IsCoeffSurv 94 2395435434099759426724095835 ∧
      IsCoeffSurv 94 2395435434099759426724095847 ∧
      compIter 94 2395435434099759426724095835 = compIter 94 2395435434099759426724095847) ∧
    (IsCoeffSurv 119 28902872408205883882443300800295215 ∧
      IsCoeffSurv 119 28902872408205883882443300800295231 ∧
      compIter 119 28902872408205883882443300800295215 =
        compIter 119 28902872408205883882443300800295231) ∧
    (IsCoeffSurv 151 w20R1 ∧ IsCoeffSurv 151 (w20R1 + 20) ∧
      compIter 151 w20R1 = compIter 151 (w20R1 + 20)) ∧
    (IsCoeffSurv 171 w24R1 ∧ IsCoeffSurv 171 (w24R1 + 24) ∧
      compIter 171 w24R1 = compIter 171 (w24R1 + 24)) := by
  obtain ⟨_, _, hs34a, hs34b, _, _, _, hs34c1, hs34c2, _⟩ :=
    InfiniteBinaryDiamondsAndSurvivorInjectivity.s34_collision_witness_5348744187
  obtain ⟨_, ha1, ha2, _, _, _, ha3, ha4, _⟩ := witness_d4_9534459
  obtain ⟨_, _, _, _, hb1, hb2, _, _, _, hb3, hb4, _⟩ := witness_d8_s67
  obtain ⟨_, _, _, _, hc1, hc2, _, _, _, hc3, hc4, _⟩ := witness_d12_s94
  obtain ⟨_, _, _, hd1, hd2, _, _, _, hd3, _⟩ := witness_d16_s119
  obtain ⟨_, _, _, he1, he2, _, _, _, he3, he4, _⟩ := witness_d20_s151
  obtain ⟨_, _, _, hf1, hf2, _, _, _, hf3, hf4, _⟩ := witness_d24_s171
  exact ⟨⟨hs34a, hs34b, hs34c1.trans hs34c2.symm⟩,
    ⟨ha1, ha2, ha3.trans ha4.symm⟩,
    ⟨hb1, hb2, hb3.trans hb4.symm⟩,
    ⟨hc1, hc2, hc3.trans hc4.symm⟩,
    ⟨hd1, hd2, hd3⟩,
    ⟨he1, he2, he3.trans he4.symm⟩,
    ⟨hf1, hf2, hf3.trans hf4.symm⟩⟩

end DoubleCenturyCrossingLadder

/-!
## §2. Exhaustive `S_8` Lock-In Classification (`|S_8| = 19` Residues `mod 256`)
-/

section S8LockInClassification

/-- Balanced depth-`d` binary-tree filter collecting all `r ∈ [b, b + 2^d)` satisfying `p r`. -/
def collectTree9 : ℕ → ℕ → (ℕ → Bool) → List ℕ
  | 0, b, p => if p b then [b] else []
  | d + 1, b, p => collectTree9 d b p ++ collectTree9 d (b + 2 ^ d) p

private theorem mem_collectTree9 (d b : ℕ) (p : ℕ → Bool) (r : ℕ) :
    r ∈ collectTree9 d b p ↔ b ≤ r ∧ r < b + 2 ^ d ∧ p r = true := by
  induction d generalizing b with
  | zero =>
      dsimp only [collectTree9]
      by_cases hp : p b = true
      · simp only [hp, ↓reduceIte, List.mem_singleton, pow_zero]
        constructor
        · rintro rfl; exact ⟨le_rfl, by omega, hp⟩
        · rintro ⟨h1, h2, _⟩; omega
      · have hpf : p b = false := Bool.eq_false_iff.mpr hp
        simp only [hpf, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, pow_zero, false_iff]
        rintro ⟨h1, h2, hpr⟩
        have hrb : r = b := by omega
        subst hrb; exact hp hpr
  | succ d ih =>
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
      dsimp only [collectTree9]
      rw [List.mem_append, ih b, ih (b + 2 ^ d), hpow]
      constructor
      · rintro (⟨h1, h2, hp⟩ | ⟨h1, h2, hp⟩) <;> exact ⟨by omega, by omega, hp⟩
      · rintro ⟨h1, h2, hp⟩
        by_cases hlt : r < b + 2 ^ d
        · left; exact ⟨h1, hlt, hp⟩
        · right; exact ⟨by omega, by omega, hp⟩

/-- Exact `19`-element Terras survivor list `S_8 ⊂ {0..255}` (`mod 256`). -/
def s8Residues : List ℕ :=
  [27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255]

/-- Kernel predicate testing `IsCoeffSurv 8 r` in `O(8)` arithmetic operations. -/
def isCoeffSurv8Bool (r : ℕ) : Bool := (trajCheckLoop 8 0 r 1 r 0).1

/-- Exact `S_8` survivor subset of `Fin 256`. -/
def s8Finset : Finset (Fin 256) :=
  (Finset.univ : Finset (Fin 256)).filter fun r => isCoeffSurv8Bool r.val

private theorem isCoeffSurv8Bool_iff (r : ℕ) : isCoeffSurv8Bool r = true ↔ IsCoeffSurv 8 r := by
  have hs := (trajCheckLoop_sound 8 0 r r 0).2.2.1
  unfold isCoeffSurv8Bool
  constructor
  · intro h t ht1 ht8
    simpa using hs.mp (by simpa using h) t ht1 ht8
  · intro h
    simpa using hs.mpr fun t ht1 ht8 => by simpa using h t ht1 ht8

private theorem s8Filter_eq : collectTree9 8 0 isCoeffSurv8Bool = s8Residues := rfl

/-- Exact `mod 256` survivor characterization (`[GQ2]`): `IsCoeffSurv 8 r ↔ r % 256 ∈ s8Residues`. -/
theorem coeffSurv_eight_iff_mem_s8Residues (r : ℕ) :
    IsCoeffSurv 8 r ↔ r % 256 ∈ s8Residues := by
  have hper : IsCoeffSurv 8 r ↔ IsCoeffSurv 8 (r % 256) := by
    have hr := Nat.div_add_mod r 256
    conv_lhs => rw [← hr]
    exact isCoeffSurv_add_two_pow_mul 8 (r % 256) (r / 256)
  rw [hper, ← isCoeffSurv8Bool_iff, ← s8Filter_eq, mem_collectTree9]
  have hlt : r % 256 < 256 := Nat.mod_lt r (by decide)
  exact ⟨fun h => ⟨Nat.zero_le _, by simpa using hlt, h⟩, fun h => h.2.2⟩

/-- Exact `S_8` cardinality theorem: `|S_8| = 19` (`19 / 256` residues modulo `256`). -/
theorem s8_card_eq_19 :
    s8Finset.card = 19 ∧
      (∀ r : Fin 256, r ∈ s8Finset ↔ IsCoeffSurv 8 r.val) := by
  refine ⟨?_, fun r => ?_⟩
  · have hnodup : s8Residues.Nodup := by decide
    have hlt256 : ∀ n ∈ s8Residues, n < 256 := by decide
    have hfin : s8Finset =
        (s8Residues.attach.map fun x => (⟨x.1, hlt256 x.1 x.2⟩ : Fin 256)).toFinset := by
      ext r
      simp only [s8Finset, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
        List.mem_map, List.mem_attach, Subtype.exists]
      rw [isCoeffSurv8Bool_iff, coeffSurv_eight_iff_mem_s8Residues]
      constructor
      · intro hr
        rw [Nat.mod_eq_of_lt r.isLt] at hr
        exact ⟨r.val, hr, by ext; rfl⟩
      · rintro ⟨a, ha, rfl⟩
        simpa [Nat.mod_eq_of_lt (hlt256 a ha)] using ha
    rw [hfin, List.toFinset_card_of_nodup]
    · simp [s8Residues]
    · exact (List.nodup_attach.mpr hnodup).map fun _ _ h => Subtype.ext (congrArg Fin.val h)
  · simp [s8Finset, isCoeffSurv8Bool_iff]

private def checkLockInBool (d : ℕ) (allowed : List ℕ) : Bool :=
  allTree9 8 0 fun r =>
    if isCoeffSurv8Bool r && isCoeffSurv8Bool ((r + d) % 256) then
      allowed.contains (r % 128)
    else true

private theorem lockIn_of_check {d : ℕ} {allowed : List ℕ}
    (hchk : checkLockInBool d allowed = true)
    {K r : ℕ} (_hK : 8 ≤ K) (hs1 : IsCoeffSurv K r) (hs2 : IsCoeffSurv K (r + d)) :
    r % 128 ∈ allowed := by
  have h8a : IsCoeffSurv 8 r := fun t ht1 ht8 => hs1 t ht1 (by omega)
  have h8b : IsCoeffSurv 8 (r + d) := fun t ht1 ht8 => hs2 t ht1 (by omega)
  have hb1 : isCoeffSurv8Bool (r % 256) = true := by
    rw [isCoeffSurv8Bool_iff]
    have hper := isCoeffSurv_add_two_pow_mul 8 (r % 256) (r / 256)
    rw [show 2 ^ 8 * (r / 256) + r % 256 = r by omega] at hper
    exact hper.mp h8a
  have hmod : (r % 256 + d) % 256 = (r + d) % 256 := by simp [Nat.add_mod]
  have hb2 : isCoeffSurv8Bool ((r % 256 + d) % 256) = true := by
    rw [hmod, isCoeffSurv8Bool_iff]
    have hper := isCoeffSurv_add_two_pow_mul 8 ((r + d) % 256) ((r + d) / 256)
    rw [show 2 ^ 8 * ((r + d) / 256) + (r + d) % 256 = r + d by omega] at hper
    exact hper.mp h8b
  dsimp only [checkLockInBool] at hchk
  rw [allTree9_eq 8 0] at hchk
  have hmem := hchk (r % 256) (Nat.mod_lt r (by decide))
  simp only [Nat.zero_add, hb1, hb2, Bool.and_self, ↓reduceIte, List.contains_eq_mem,
    decide_eq_true_eq] at hmem
  rwa [show r % 256 % 128 = r % 128 by omega] at hmem

private theorem lock_d4_ok : checkLockInBool 4 [27, 123] = true := rfl
private theorem lock_d8_ok : checkLockInBool 8 [31, 63, 95, 103] = true := rfl
private theorem lock_d12_ok : checkLockInBool 12 [27, 91, 111] = true := rfl
private theorem lock_d16_ok : checkLockInBool 16 [31, 47, 63, 79, 95, 111] = true := rfl
private theorem lock_d20_ok : checkLockInBool 20 [27, 71, 91, 103] = true := rfl
private theorem lock_d24_ok : checkLockInBool 24 [39, 47, 79, 103] = true := rfl

/-- **Exhaustive `S_8` Lock-In Classification (`d ∈ {4, 8, 12, 16, 20, 24}`, `[GQ2]+[GR3]+[GS2]`)**:
For EVERY horizon `K ≥ 8` and ANY survivor pair `r, r + d ∈ S_K` (whether `r ∈ S_8` directly or
`r + d` wraps modulo `256`):
- `d = 4  ⟹ r % 128 ∈ {27, 123}` (`2/128`)
- `d = 8  ⟹ r % 128 ∈ {31, 63, 95, 103}` (`4/128`)
- `d = 12 ⟹ r % 128 ∈ {27, 91, 111}` (`3/128`)
- `d = 16 ⟹ r % 128 ∈ {31, 47, 63, 79, 95, 111}` (`6/128`)
- `d = 20 ⟹ r % 128 ∈ {27, 71, 91, 103}` (`4/128`)
- `d = 24 ⟹ r % 128 ∈ {39, 47, 79, 103}` (`4/128`). -/
theorem s8_lock_in_classification :
    (∀ K r : ℕ, 8 ≤ K → IsCoeffSurv K r → IsCoeffSurv K (r + 4) →
      r % 128 ∈ ([27, 123] : List ℕ)) ∧
    (∀ K r : ℕ, 8 ≤ K → IsCoeffSurv K r → IsCoeffSurv K (r + 8) →
      r % 128 ∈ ([31, 63, 95, 103] : List ℕ)) ∧
    (∀ K r : ℕ, 8 ≤ K → IsCoeffSurv K r → IsCoeffSurv K (r + 12) →
      r % 128 ∈ ([27, 91, 111] : List ℕ)) ∧
    (∀ K r : ℕ, 8 ≤ K → IsCoeffSurv K r → IsCoeffSurv K (r + 16) →
      r % 128 ∈ ([31, 47, 63, 79, 95, 111] : List ℕ)) ∧
    (∀ K r : ℕ, 8 ≤ K → IsCoeffSurv K r → IsCoeffSurv K (r + 20) →
      r % 128 ∈ ([27, 71, 91, 103] : List ℕ)) ∧
    (∀ K r : ℕ, 8 ≤ K → IsCoeffSurv K r → IsCoeffSurv K (r + 24) →
      r % 128 ∈ ([39, 47, 79, 103] : List ℕ)) :=
  ⟨fun _ _ hK h1 h2 => lockIn_of_check lock_d4_ok hK h1 h2,
   fun _ _ hK h1 h2 => lockIn_of_check lock_d8_ok hK h1 h2,
   fun _ _ hK h1 h2 => lockIn_of_check lock_d12_ok hK h1 h2,
   fun _ _ hK h1 h2 => lockIn_of_check lock_d16_ok hK h1 h2,
   fun _ _ hK h1 h2 => lockIn_of_check lock_d20_ok hK h1 h2,
   fun _ _ hK h1 h2 => lockIn_of_check lock_d24_ok hK h1 h2⟩

end S8LockInClassification

/-!
## §3. Higher-Prime `χ²`, `TV`, & `D_KL` Exponential Contraction on `ZMod 13` & `ZMod 17`
-/

section HigherPrimeSyracuseContraction

open Collatz.AbsoluteBlockAbsorptionAndFourierSieveContraction
open Collatz.FourierCosetRotationalSymmetryAndBinaryStepCancellation
open SyracusePrimeModulusSpectralGapAndSingularity

/-- Exact order `ord_13(2) = 12` (`syrOrder 13 = 12`). -/
theorem syrOrder_13_eq_12 : syrOrder 13 = 12 := by
  unfold syrOrder
  rw [orderOf_eq_iff (by decide : 0 < 12)]
  refine ⟨by decide, fun m hm hpos => ?_⟩
  interval_cases m <;> decide

/-- Exact order `ord_17(2) = 8` (`syrOrder 17 = 8`). -/
theorem syrOrder_17_eq_8 : syrOrder 17 = 8 := by
  unfold syrOrder
  rw [orderOf_eq_iff (by decide : 0 < 8)]
  refine ⟨by decide, fun m hm hpos => ?_⟩
  interval_cases m <;> decide

/-! ### Shared List-Matrix Certificate Engine (Zero Duplication Across `p = 13, 17` and `k = 1..4`) -/

private def syrEntryLoop (p inv2 target cur w : ℕ) : ℕ → ℕ
  | 0 => 0
  | rem + 1 =>
      let cur' := (cur * inv2) % p
      (if cur' == target then w else 0) + syrEntryLoop p inv2 target cur' (w / 2) rem

private def syrEntryNat (p L inv2 x y : ℕ) : ℕ :=
  syrEntryLoop p inv2 y ((3 * x + 1) % p) (2 ^ (L - 1)) L

private def centMatList (p L inv2 : ℕ) : List (List ℤ) :=
  (List.range p).map fun x =>
    (List.range p).map fun y =>
      (p : ℤ) * (syrEntryNat p L inv2 x y : ℤ) - ((2 ^ L - 1 : ℕ) : ℤ)

private def dotList : List ℤ → List ℤ → ℤ
  | a :: as, b :: bs => a * b + dotList as bs
  | _, _ => 0

private def rowTotalSqList : List ℤ → ℤ
  | [] => 0
  | a :: as => a * a + rowTotalSqList as

private def colList (j : ℕ) (M : List (List ℤ)) : List ℤ :=
  M.map fun row => row.getD j 0

private def checkLen (p : ℕ) (M : List (List ℤ)) : Bool :=
  M.length == p && M.all fun row => row.length == p

private def checkTrans (p : ℕ) (M MT : List (List ℤ)) : Bool :=
  (List.range p).all fun j => MT.getD j [] == colList j M

private def checkRowMul (p : ℕ) (rowA : List ℤ) (BT : List (List ℤ)) (rowC : List ℤ) : Bool :=
  rowC == (List.range p).map fun j => dotList rowA (BT.getD j [])

private def checkMatMul (p : ℕ) (A BT C : List (List ℤ)) : Bool :=
  (List.range p).all fun i => checkRowMul p (A.getD i []) BT (C.getD i [])

private def checkRowTotalsSq (p : ℕ) (A : List (List ℤ)) (rs : List ℤ) : Bool :=
  (List.range p).all fun i => rowTotalSqList (A.getD i []) == rs.getD i 0

private def MatMatchesList {p : ℕ} [NeZero p] (A : Matrix (ZMod p) (ZMod p) ℝ)
    (M : List (List ℤ)) (D : ℝ) : Prop :=
  ∀ x y : Fin p, A (x.val : ZMod p) (y.val : ZMod p) = ((M.getD x.val []).getD y.val 0 : ℝ) / D

private theorem getD_map_nat {α : Type*} (f : ℕ → α) (n i : ℕ) (d : α) (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

private theorem getD_eq_of_length {p : ℕ} {l : List ℤ} (hl : l.length = p) {k : ℕ} (hk : k < p) :
    l.getD k 0 = l[k]'(hl ▸ hk) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hl ▸ hk)]

private theorem checkLen_spec {p : ℕ} {M : List (List ℤ)} (hM : checkLen p M = true) :
    M.length = p ∧ ∀ i : Fin p, (M.getD i.val []).length = p := by
  dsimp only [checkLen] at hM
  rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hM
  refine ⟨hM.1, fun i => ?_⟩
  have hi : i.val < M.length := hM.1 ▸ i.isLt
  have hmem := hM.2 (M[i.val]) (List.getElem_mem hi)
  simp only [beq_iff_eq] at hmem
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact hmem

private theorem syrEntryLoop_eq {p : ℕ} [NeZero p] (inv2 : ℕ)
    (hinv2 : (2 : ZMod p)⁻¹ = (inv2 : ZMod p))
    (z₀ : ZMod p) (cur₀ target₀ k : ℕ) (hcur : (cur₀ : ZMod p) = z₀) (hk : 1 ≤ k) :
    (syrEntryLoop p inv2 (target₀ % p) (cur₀ % p) (2 ^ (k - 1)) k : ℝ) =
      ∑ v ∈ Finset.Icc 1 k,
        if z₀ * (2 : ZMod p)⁻¹ ^ v = (target₀ : ZMod p) then ((2 ^ (k - v) : ℕ) : ℝ) else 0 := by
  induction k generalizing z₀ cur₀ with
  | zero => omega
  | succ k ih =>
      have hsplit : Finset.Icc 1 (k + 1) = insert 1 (Finset.Icc 2 (k + 1)) := by
        ext v; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : (1 : ℕ) ∉ Finset.Icc 2 (k + 1) := by simp
      rw [hsplit, Finset.sum_insert hnot]
      dsimp only [syrEntryLoop]
      have hcur' : (((cur₀ % p * inv2) % p : ℕ) : ZMod p) = z₀ * (2 : ZMod p)⁻¹ := by
        push_cast [ZMod.natCast_mod]
        rw [hcur, hinv2]
      have ht_eq : ((cur₀ % p * inv2) % p == target₀ % p) = true ↔
          z₀ * (2 : ZMod p)⁻¹ ^ 1 = (target₀ : ZMod p) := by
        rw [pow_one, ← hcur', beq_iff_eq]
        constructor
        · intro he
          have h1 : (((cur₀ % p * inv2) % p : ℕ) : ZMod p) = ((target₀ % p : ℕ) : ZMod p) :=
            congrArg (fun n : ℕ => (n : ZMod p)) he
          simpa [ZMod.natCast_mod] using h1
        · intro hz
          have h1 := congrArg ZMod.val hz
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mod] at h1
          exact h1
      have hterm1 :
          ((if ((cur₀ % p * inv2) % p == target₀ % p) then 2 ^ (k + 1 - 1) else 0 : ℕ) : ℝ) =
            if z₀ * (2 : ZMod p)⁻¹ ^ 1 = (target₀ : ZMod p) then ((2 ^ (k + 1 - 1) : ℕ) : ℝ) else 0 := by
        by_cases hc : z₀ * (2 : ZMod p)⁻¹ ^ 1 = (target₀ : ZMod p)
        · have hb := ht_eq.mpr hc
          simp only [hc, hb, ↓reduceIte]
        · have hb : ((cur₀ % p * inv2) % p == target₀ % p) = false :=
            Bool.eq_false_iff.mpr fun h => hc (ht_eq.mp h)
          simp only [hc, hb, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero]
      cases k with
      | zero =>
          simp only [syrEntryLoop, add_zero]
          have hIccEmpty : Finset.Icc 2 1 = ∅ := by decide
          rw [hIccEmpty, Finset.sum_empty, add_zero]
          exact hterm1
      | succ k' =>
          have hdiv2 : 2 ^ (k' + 1 + 1 - 1) / 2 = 2 ^ (k' + 1 - 1) := by
            rw [show k' + 1 + 1 - 1 = (k' + 1 - 1) + 1 by omega, pow_succ]
            omega
          have hk1 : 1 ≤ k' + 1 := by omega
          have hrec := ih (z₀ * (2 : ZMod p)⁻¹) ((cur₀ % p * inv2) % p) hcur' hk1
          have htail :
              ∑ v ∈ Finset.Icc 2 (k' + 2),
                (if z₀ * (2 : ZMod p)⁻¹ ^ v = (target₀ : ZMod p) then
                  ((2 ^ (k' + 2 - v) : ℕ) : ℝ) else 0) =
              ∑ v ∈ Finset.Icc 1 (k' + 1),
                (if (z₀ * (2 : ZMod p)⁻¹) * (2 : ZMod p)⁻¹ ^ v = (target₀ : ZMod p) then
                  ((2 ^ (k' + 1 - v) : ℕ) : ℝ) else 0) := by
            refine Finset.sum_bij (fun v _ => v - 1) ?_ ?_ ?_ ?_
            · intro v hv
              simp only [Finset.mem_Icc] at hv ⊢; omega
            · intro v₁ hv₁ v₂ hv₂ h
              simp only [Finset.mem_Icc] at hv₁ hv₂; omega
            · intro v hv
              simp only [Finset.mem_Icc] at hv
              refine ⟨v + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
            · intro v hv
              simp only [Finset.mem_Icc] at hv
              have hv1 : v = (v - 1) + 1 := by omega
              have hpowv : z₀ * (2 : ZMod p)⁻¹ ^ v = (z₀ * (2 : ZMod p)⁻¹) * (2 : ZMod p)⁻¹ ^ (v - 1) := by
                conv_lhs => rw [hv1, pow_succ']
                ring
              rw [hpowv, show k' + 2 - v = k' + 1 - (v - 1) by omega]
          rw [Nat.cast_add, hterm1, hdiv2]
          have hmod_idem : ((cur₀ % p * inv2) % p) % p = (cur₀ % p * inv2) % p :=
            Nat.mod_mod _ _
          rw [hmod_idem] at hrec
          rw [hrec, ← htail, show k' + 1 + 1 = k' + 2 by omega]

private theorem centMatList_matches {p L inv2 : ℕ} [Fact p.Prime] (_hp_gt : 1 < p) (hL : 1 ≤ L)
    (h2L : 1 < 2 ^ L) (hinv2 : (2 * inv2) % p = 1) :
    MatMatchesList (syrCenteredR p 3 L) (centMatList p L inv2) ((p * (2 ^ L - 1) : ℕ) : ℝ) := by
  have hinv_z : (2 : ZMod p)⁻¹ = (inv2 : ZMod p) := by
    apply inv_eq_of_mul_eq_one_right
    have hmul : ((2 * inv2 : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [← ZMod.natCast_mod (2 * inv2) p, hinv2]
    simpa using hmul
  intro x y
  unfold centMatList syrEntryNat
  rw [getD_map_nat _ p x.val _ x.isLt, getD_map_nat _ p y.val _ y.isLt]
  have hy_mod : y.val % p = y.val := Nat.mod_eq_of_lt y.isLt
  have hsum := syrEntryLoop_eq (p := p) inv2 hinv_z (((3 : ℕ) : ZMod p) * (x.val : ZMod p) + 1)
    (3 * x.val + 1) y.val L (by push_cast; rfl) hL
  rw [hy_mod] at hsum
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hden0 : ((2 ^ L - 1 : ℕ) : ℝ) ≠ 0 := by
    have hsub : 0 < 2 ^ L - 1 := Nat.sub_pos_of_lt h2L
    exact Nat.cast_ne_zero.mpr hsub.ne'
  dsimp only [syrCenteredR, syrModMatR, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul]
  rw [mul_one]
  have hterm :
      (∑ v ∈ Finset.Icc 1 L,
        if (((3 : ℕ) : ZMod p) * (x.val : ZMod p) + 1) * (2 : ZMod p)⁻¹ ^ v = (y.val : ZMod p) then
          ((2 ^ (L - v) : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ) else 0) =
      (∑ v ∈ Finset.Icc 1 L,
        if (((3 : ℕ) : ZMod p) * (x.val : ZMod p) + 1) * (2 : ZMod p)⁻¹ ^ v = (y.val : ZMod p) then
          ((2 ^ (L - v) : ℕ) : ℝ) else 0) / ((2 ^ L - 1 : ℕ) : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> simp
  rw [hterm, ← hsum]
  push_cast
  field_simp [hp0, hden0]

private theorem dotList_eq_sum {p : ℕ} {a b : List ℤ} (ha : a.length = p) (hb : b.length = p) :
    dotList a b = ∑ k : Fin p, a.getD k.val 0 * b.getD k.val 0 := by
  induction p generalizing a b with
  | zero =>
      have ha0 : a = [] := List.length_eq_zero_iff.mp ha
      have hb0 : b = [] := List.length_eq_zero_iff.mp hb
      subst ha0; subst hb0
      simp [dotList]
  | succ p ih =>
      cases a with
      | nil => simp at ha
      | cons a₀ as =>
          cases b with
          | nil => simp at hb
          | cons b₀ bs =>
              simp only [List.length_cons, Nat.succ.injEq] at ha hb
              rw [Fin.sum_univ_succ]
              dsimp only [dotList]
              have htail := ih ha hb
              simp only [List.getD_cons_zero, Fin.val_zero, Fin.val_succ, List.getD_cons_succ] at htail ⊢
              rw [htail]

private theorem rowTotalSqList_eq_sum {p : ℕ} {a : List ℤ} (ha : a.length = p) :
    rowTotalSqList a = ∑ k : Fin p, (a.getD k.val 0) ^ 2 := by
  induction p generalizing a with
  | zero =>
      have ha0 : a = [] := List.length_eq_zero_iff.mp ha
      subst ha0; simp [rowTotalSqList]
  | succ p ih =>
      cases a with
      | nil => simp at ha
      | cons a₀ as =>
          simp only [List.length_cons, Nat.succ.injEq] at ha
          rw [Fin.sum_univ_succ]
          dsimp only [rowTotalSqList]
          have htail := ih ha
          simp only [List.getD_cons_zero, Fin.val_zero, Fin.val_succ, List.getD_cons_succ] at htail ⊢
          rw [sq, htail]

private def finEquivZMod (p : ℕ) [NeZero p] : Fin p ≃ ZMod p where
  toFun := fun x => (x.val : ZMod p)
  invFun := fun z => ⟨z.val, ZMod.val_lt z⟩
  left_inv := fun x => Fin.ext (ZMod.val_cast_of_lt x.isLt)
  right_inv := fun z => ZMod.natCast_zmod_val z

private theorem matMul_matches_of_check {p : ℕ} [NeZero p]
    {A B : Matrix (ZMod p) (ZMod p) ℝ} {LA LB LBT LC : List (List ℤ)} {DA DB : ℝ}
    (hA : MatMatchesList A LA DA) (hB : MatMatchesList B LB DB)
    (_hDA : DA ≠ 0) (_hDB : DB ≠ 0)
    (hLenA : checkLen p LA = true) (hLenB : checkLen p LB = true)
    (hT : checkTrans p LB LBT = true) (hMul : checkMatMul p LA LBT LC = true) :
    MatMatchesList (A * B) LC (DA * DB) := by
  have ⟨_, hLenA_row⟩ := checkLen_spec hLenA
  have ⟨_, hLenB_row⟩ := checkLen_spec hLenB
  dsimp only [checkTrans] at hT
  rw [List.all_eq_true] at hT
  have hBT_eq : ∀ j : Fin p, LBT.getD j.val [] = colList j.val LB := fun j => by
    have hj := hT j.val (List.mem_range.mpr j.isLt)
    simpa [beq_iff_eq] using hj
  dsimp only [checkMatMul] at hMul
  rw [List.all_eq_true] at hMul
  intro x y
  have hrow := hMul x.val (List.mem_range.mpr x.isLt)
  dsimp only [checkRowMul] at hrow
  simp only [beq_iff_eq] at hrow
  have hy : (LC.getD x.val []).getD y.val 0 = dotList (LA.getD x.val []) (LBT.getD y.val []) := by
    rw [hrow, getD_map_nat _ p y.val _ y.isLt]
  have hBT_len : (LBT.getD y.val []).length = p := by
    rw [hBT_eq y]
    unfold colList
    rw [List.length_map]
    exact (checkLen_spec hLenB).1
  have hBT_entry : ∀ k : Fin p, (LBT.getD y.val []).getD k.val 0 = (LB.getD k.val []).getD y.val 0 := by
    intro k
    rw [hBT_eq y]
    unfold colList
    have hk_len : k.val < LB.length := (checkLen_spec hLenB).1 ▸ k.isLt
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk_len]
  have hdot : (LC.getD x.val []).getD y.val 0 =
      ∑ k : Fin p, (LA.getD x.val []).getD k.val 0 * (LB.getD k.val []).getD y.val 0 := by
    rw [hy, dotList_eq_sum (hLenA_row x) hBT_len]
    refine Finset.sum_congr rfl fun k _ => by rw [hBT_entry k]
  rw [Matrix.mul_apply]
  have hsum_zmod :
      ∑ k : ZMod p, A (x.val : ZMod p) k * B k (y.val : ZMod p) =
        ∑ k : Fin p, A (x.val : ZMod p) (k.val : ZMod p) * B (k.val : ZMod p) (y.val : ZMod p) :=
    (Fintype.sum_equiv (finEquivZMod p)
      (fun k => A (x.val : ZMod p) (k.val : ZMod p) * B (k.val : ZMod p) (y.val : ZMod p))
      (fun k => A (x.val : ZMod p) k * B k (y.val : ZMod p))
      fun _ => rfl).symm
  rw [hsum_zmod]
  simp_rw [hA x _, hB _ y, div_mul_div_comm, ← Finset.sum_div]
  rw [hdot]
  push_cast
  rfl

private theorem trace_gramMat_of_matMatchesList {p : ℕ} [NeZero p]
    {A : Matrix (ZMod p) (ZMod p) ℝ} {LA : List (List ℤ)} {rs : List ℤ} {tot : ℤ} {D : ℝ}
    (hA : MatMatchesList A LA D) (_hD : D ≠ 0) (hLen : checkLen p LA = true)
    (hRS : checkRowTotalsSq p LA rs = true) (hrs_len : rs.length = p)
    (hTot : rs.foldl (· + ·) 0 = tot) :
    (gramMat A).trace = (tot : ℝ) / D ^ 2 := by
  have ⟨_, hLen_row⟩ := checkLen_spec hLen
  dsimp only [checkRowTotalsSq] at hRS
  rw [List.all_eq_true] at hRS
  have htrace : (gramMat A).trace = ∑ x : Fin p, ∑ y : Fin p, (A (x.val : ZMod p) (y.val : ZMod p)) ^ 2 := by
    unfold gramMat Matrix.trace Matrix.diag
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    have hx :
        (∑ y : ZMod p, ∑ x : ZMod p, A x y * A x y) =
          ∑ y : Fin p, ∑ x : Fin p, (A (x.val : ZMod p) (y.val : ZMod p)) ^ 2 := by
      refine (Fintype.sum_equiv (finEquivZMod p)
        (fun y => ∑ x : Fin p, (A (x.val : ZMod p) (y.val : ZMod p)) ^ 2)
        (fun y => ∑ x : ZMod p, A x y * A x y) fun y => ?_).symm
      exact Fintype.sum_equiv (finEquivZMod p)
        (fun x => (A (x.val : ZMod p) (y.val : ZMod p)) ^ 2)
        (fun x => A x (y.val : ZMod p) * A x (y.val : ZMod p))
        fun x => by simp [finEquivZMod, sq]
    rw [hx, Finset.sum_comm]
  rw [htrace]
  have hsq : ∀ x : Fin p,
      ∑ y : Fin p, (A (x.val : ZMod p) (y.val : ZMod p)) ^ 2 = (rs.getD x.val 0 : ℝ) / D ^ 2 := by
    intro x
    simp_rw [hA x _, div_pow, ← Finset.sum_div]
    have hx := hRS x.val (List.mem_range.mpr x.isLt)
    simp only [beq_iff_eq] at hx
    rw [← hx, rowTotalSqList_eq_sum (hLen_row x)]
    push_cast
    rfl
  simp_rw [hsq, ← Finset.sum_div]
  have hsum_rs : (∑ x : Fin p, rs.getD x.val 0) = tot := by
    rw [← hTot, ← List.sum_eq_foldl]
    have hcongr : (∑ x : Fin p, rs.getD x.val 0) = ∑ x : Fin rs.length, rs[x.val] :=
      Fintype.sum_equiv (finCongr hrs_len.symm) _ _ fun x => getD_eq_of_length hrs_len x.isLt
    rw [hcongr, Fin.sum_univ_getElem]
  congr 1
  exact_mod_cast hsum_rs

private theorem syr_prime_contraction_of_trace_le {p L k : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hc3 : Nat.Coprime 3 p) (hc2 : Nat.Coprime 2 p) (hc6 : Nat.Coprime p 6)
    (hL : syrOrder p = L) (hL_pos : 0 < L)
    (r : ℝ) (hr_nonneg : 0 ≤ r) (hr_lt1 : r < 1)
    (htrace : (gramMat (syrCenteredR p 3 L ^ k)).trace ≤ r) :
    ∀ (μ : ZMod p → ℝ), (∀ x : ZMod p, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist p (syrAdjIter p (k * t) μ) ≤ r ^ t * chiSqDist p μ ∧
        tvDist p (syrAdjIter p (k * t) μ) ≤ (1 / 2) * Real.sqrt (r ^ t * chiSqDist p μ) ∧
        klUnifDist p (syrAdjIter p (k * t) μ) ≤ r ^ t * chiSqDist p μ) ∧
      Filter.Tendsto (fun t => chiSqDist p (syrAdjIter p (k * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist p (syrAdjIter p (k * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist p (syrAdjIter p (k * t) μ)) Filter.atTop (nhds 0) := by
  intro μ hnn hsum1
  subst hL
  have hDS := (syrModMatR_doublyStochastic (p := p) (L := syrOrder p) hp5 hL_pos hc3 hc2).1
  have hPnonneg := (syrModMatR_doublyStochastic (p := p) (L := syrOrder p) hp5 hL_pos hc3 hc2).2
  have hadj := syrAdj_eq_vecMul_syrModMatR hc6 μ
  have hchi_nonneg : 0 ≤ chiSqDist p μ := by
    unfold chiSqDist
    positivity
  have hvec_nonneg : ∀ m : ℕ, ∀ y : ZMod p, 0 ≤ Matrix.vecMul μ (syrModMatR p 3 (syrOrder p) ^ m) y := by
    intro m
    induction m with
    | zero => simpa using hnn
    | succ m ih =>
        intro y
        rw [pow_succ, ← Matrix.vecMul_vecMul]
        exact Finset.sum_nonneg fun x _ => mul_nonneg (ih x) (hPnonneg x y)
  have hchi : ∀ t : ℕ, chiSqDist p (syrAdjIter p (k * t) μ) ≤ r ^ t * chiSqDist p μ := by
    intro t
    have h1 := (chiSqDist_vecMul_pow_le_trace_gram hDS μ hsum1 k).2.2 t
    change chiSqDist p (Matrix.vecMul μ (syrModMatR p 3 (syrOrder p) ^ (k * t))) ≤
      (gramMat (syrCenteredR p 3 (syrOrder p) ^ k)).trace ^ t * chiSqDist p μ at h1
    rw [← hadj.2 (k * t)] at h1
    have hpow : (gramMat (syrCenteredR p 3 (syrOrder p) ^ k)).trace ^ t ≤ r ^ t := by
      have htnonneg : 0 ≤ (gramMat (syrCenteredR p 3 (syrOrder p) ^ k)).trace := by
        unfold gramMat Matrix.trace Matrix.diag
        refine Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun x _ => ?_
        simpa [Matrix.transpose_apply] using mul_self_nonneg ((syrCenteredR p 3 (syrOrder p) ^ k) x y)
      exact pow_le_pow_left₀ htnonneg htrace t
    exact h1.trans (mul_le_mul_of_nonneg_right hpow hchi_nonneg)
  have htv : ∀ t : ℕ, tvDist p (syrAdjIter p (k * t) μ) ≤ (1 / 2) * Real.sqrt (r ^ t * chiSqDist p μ) := by
    intro t
    exact (four_mul_tvDist_sq_le_chiSqDist (syrAdjIter p (k * t) μ)).2.trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hchi t)) (by norm_num))
  have hkl : ∀ t : ℕ, klUnifDist p (syrAdjIter p (k * t) μ) ≤ r ^ t * chiSqDist p μ := by
    intro t
    have hstep_nn : ∀ x : ZMod p, 0 ≤ syrAdjIter p (k * t) μ x := by
      rw [hadj.2 (k * t)]; exact hvec_nonneg (k * t)
    have hstep_sum : ∑ x : ZMod p, syrAdjIter p (k * t) μ x = 1 := by
      rw [hadj.2 (k * t)]
      exact (chiSqDist_vecMul_pow_le_trace_gram hDS μ hsum1 k).1 (k * t)
    exact (klUnifDist_nonneg_and_le_chiSqDist _ hstep_nn hstep_sum).2.trans (hchi t)
  have hpow0 : Filter.Tendsto (fun t : ℕ => r ^ t * chiSqDist p μ) Filter.atTop (nhds 0) := by
    have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt1).mul_const (chiSqDist p μ)
    simpa using h0
  have hchi0 : Filter.Tendsto (fun t => chiSqDist p (syrAdjIter p (k * t) μ)) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow0 (fun t => ?_) hchi
    unfold chiSqDist; positivity
  have htv0 : Filter.Tendsto (fun t => tvDist p (syrAdjIter p (k * t) μ)) Filter.atTop (nhds 0) := by
    have hlim : Filter.Tendsto (fun t : ℕ => (1 / 2 : ℝ) * Real.sqrt (r ^ t * chiSqDist p μ))
        Filter.atTop (nhds 0) := by
      have hs := (Filter.Tendsto.sqrt hpow0).const_mul (1 / 2 : ℝ)
      simpa using hs
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun t => ?_) htv
    unfold tvDist; exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hkl0 : Filter.Tendsto (fun t => klUnifDist p (syrAdjIter p (k * t) μ)) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow0 (fun t => ?_) hkl
    have hstep_nn : ∀ x : ZMod p, 0 ≤ syrAdjIter p (k * t) μ x := by
      rw [hadj.2 (k * t)]; exact hvec_nonneg (k * t)
    have hstep_sum : ∑ x : ZMod p, syrAdjIter p (k * t) μ x = 1 := by
      rw [hadj.2 (k * t)]
      exact (chiSqDist_vecMul_pow_le_trace_gram hDS μ hsum1 k).1 (k * t)
    exact (klUnifDist_nonneg_and_le_chiSqDist _ hstep_nn hstep_sum).1
  exact ⟨fun t => ⟨hchi t, htv t, hkl t⟩, hchi0, htv0, hkl0⟩

/-! ### Exact `p = 13` (`L = 12`) & `p = 17` (`L = 8`) Gram Data & Matrix Certificates -/

private def c13Lit : List (List ℤ) :=
  [[-4095, -4082, -4069, -3887, -4043, 2561, -3679, 22529, -3991, -767, 9217, -2431, -3263], [-4095, 9217, 22529, -4043, -4082, -2431, -3991, 2561, -4069, -3263, -767, -3679, -3887], [-4095, -4069, -4043, -3679, -3991, 9217, -3263, -4082, -3887, 2561, 22529, -767, -2431], [-4095, -4043, -3991, -3263, -3887, 22529, -2431, -4069, -3679, 9217, -4082, 2561, -767], [49140, -4095, -4095, -4095, -4095, -4095, -4095, -4095, -4095, -4095, -4095, -4095, -4095], [-4095, -767, 2561, -4082, 9217, -3679, -4069, -2431, 22529, -3887, -3263, -3991, -4043], [-4095, -2431, -767, 22529, 2561, -3887, -4082, -3263, 9217, -3991, -3679, -4043, -4069], [-4095, -3887, -3679, -767, -3263, -4069, 2561, -3991, -2431, -4082, -4043, 22529, 9217], [-4095, -3263, -2431, 9217, -767, -3991, 22529, -3679, 2561, -4043, -3887, -4069, -4082], [-4095, 22529, -4082, -3991, -4069, -767, -3887, 9217, -4043, -2431, 2561, -3263, -3679], [-4095, -3991, -3887, -2431, -3679, -4082, -767, -4043, -3263, 22529, -4069, 9217, 2561], [-4095, 2561, 9217, -4069, 22529, -3263, -4043, -767, -4082, -3679, -2431, -3887, -3991], [-4095, -3679, -3263, 2561, -2431, -4043, 9217, -3887, -767, -4069, -3991, -4082, 22529]]

private def c13TLit : List (List ℤ) := (List.range 13).map fun j => colList j c13Lit

private def c13SqLit : List (List ℤ) :=
  [[-215229105, -87934249, -135037253, -88583209, -52769236, -195856973, 18685147, -152965787, 23875813, 147405011, -184789501, 673368163, 249831179], [-217305270, -7623421, 158458963, -173878861, -173749069, 164015683, -135296837, -112810373, -151646573, 61592219, 543260471, 98963527, -53980459], [-212460885, 31055947, -74222941, -136335173, 68167333, -175100731, -98964541, -93470689, 177165911, 512115292, -154349897, 147405011, 8995363], [-206924445, 274572779, 58478563, -143256061, 332186231, -132896192, -157097837, 28287727, 528037627, -175100731, -92086579, -195856973, -118344109], [-217997325, -217305270, -216613215, -206924445, -215229105, 136334835, -195851565, 1199331315, -212460885, -40831245, 490666995, -129414285, -173705805], [490666995, -143258089, -79591733, 147364451, -118352221, -119725853, 511342117, -180627707, -24243557, -146715829, -22146436, -138065057, -176647081], [136334835, -179243597, -146026309, -13170677, -162638333, 539802731, 190963916, -198620461, -110047561, 171975583, -119725853, -865111, -108739163], [-173705805, -19377709, 178549852, 74047181, 564024149, -99050393, 11759527, -118687517, -71283017, -157139749, -157269541, -184800317, 152933339], [-40831245, -154328941, -93428777, 593080319, -13151749, 166439143, -13170677, -186163133, 190309717, -20242651, -157788709, -108047108, -162676189], [-216613215, 201366373, 532147031, -151906157, -135037253, -162635629, -96887869, -8315476, -96368701, -13150397, -112810373, 238758299, 21453367], [-195851565, 589976803, -19377709, -69206852, 173705467, -69940819, -97582459, 185989739, -143256061, -143277017, -10467353, -179253061, -21459113], [1199331315, -112810373, -29769181, -195938093, -195873197, -26990821, -176647081, -165403849, -184821949, -78202553, 162631573, -59516899, -135988892], [-129414285, -175090253, -133567291, 364707577, -71283017, -24394981, 238748159, -196543789, 74739236, -118427933, -185124797, -162676189, 518327563]]

private def c13SqTLit : List (List ℤ) :=
  [[-215229105, -217305270, -212460885, -206924445, -217997325, 490666995, 136334835, -173705805, -40831245, -216613215, -195851565, 1199331315, -129414285], [-87934249, -7623421, 31055947, 274572779, -217305270, -143258089, -179243597, -19377709, -154328941, 201366373, 589976803, -112810373, -175090253], [-135037253, 158458963, -74222941, 58478563, -216613215, -79591733, -146026309, 178549852, -93428777, 532147031, -19377709, -29769181, -133567291], [-88583209, -173878861, -136335173, -143256061, -206924445, 147364451, -13170677, 74047181, 593080319, -151906157, -69206852, -195938093, 364707577], [-52769236, -173749069, 68167333, 332186231, -215229105, -118352221, -162638333, 564024149, -13151749, -135037253, 173705467, -195873197, -71283017], [-195856973, 164015683, -175100731, -132896192, 136334835, -119725853, 539802731, -99050393, 166439143, -162635629, -69940819, -26990821, -24394981], [18685147, -135296837, -98964541, -157097837, -195851565, 511342117, 190963916, 11759527, -13170677, -96887869, -97582459, -176647081, 238748159], [-152965787, -112810373, -93470689, 28287727, 1199331315, -180627707, -198620461, -118687517, -186163133, -8315476, 185989739, -165403849, -196543789], [23875813, -151646573, 177165911, 528037627, -212460885, -24243557, -110047561, -71283017, 190309717, -96368701, -143256061, -184821949, 74739236], [147405011, 61592219, 512115292, -175100731, -40831245, -146715829, 171975583, -157139749, -20242651, -13150397, -143277017, -78202553, -118427933], [-184789501, 543260471, -154349897, -92086579, 490666995, -22146436, -119725853, -157269541, -157788709, -112810373, -10467353, 162631573, -185124797], [673368163, 98963527, 147405011, -195856973, -129414285, -138065057, -865111, -184800317, -108047108, 238758299, -179253061, -59516899, -162676189], [249831179, -53980459, 8995363, -118344109, -173705805, -176647081, -108739163, 152933339, -162676189, 21453367, -21459113, -135988892, 518327563]]

private def c13C0 : List ℤ := [-2809170278460, 6676993042837, 5506880325089, 1512699225817, 15694940395693, -4752631651651, 2030694651089, -2390364180919, -4456873365919, -7294950368693, -4789536172187, -7719042019819, 2790360397123]
private def c13C1 : List ℤ := [-9249531688215, 2394421725748, 1509981673031, -5564836952207, 3425796162997, -3666057899179, -3927146786719, -4586912161351, 1583268966149, 12627206637253, 1924325366977, 3310873215299, 218611740217]
private def c13C2 : List ℤ := [3628887972255, 14385558424289, 1508659278958, -916503228901, 1364055219371, -4232315631947, 3435370882333, 1537601605657, -5118995321843, -6224566199371, -1206828329239, -5600239164143, -2560685507419]
private def c13C3 : List ℤ := [17683934007285, -2636298259127, 4048890896531, 1851220308418, -6519100097003, -4741331764429, 12065543969531, -6825960544351, -2611754236351, -4821780398747, -1856427121523, -1657941625951, -3978995134283]
private def c13C4 : List ℤ := [-11457721404675, -4681179745515, -7188708163455, -4715727131115, -2809170278460, -10426445957655, 994703800545, -8143133670945, 1271028905055, 7847105760585, -9837269085735, 35846754157305, 13299762814065]
private def c13C5 : List ℤ := [-6300480484935, -6401306667743, -4992196178671, 11641200445537, -2358047989427, 5328125649314, -3938896707421, 9859675405541, 2633797330541, 2074580064427, 2811304749643, -3770567958859, -6587187657947]
private def c13C6 : List ℤ := [-8658051657255, 4107787611161, -939544938683, 2007482019101, 7662943008929, -873301565903, -6151000030058, 5682786276193, 15371940201943, -3623453675179, -1045462141711, -7098506958257, -6443618150281]
private def c13C7 : List ℤ := [30025825572015, -6012243167333, -3659151796651, -198287596403, -6286731254687, 2439792221009, -1022593612651, -7629735848254, -2735617633879, -2966225897063, 937682761483, -4642277932279, 1749564184693]
private def c13C8 : List ℤ := [-700133358015, -2717122637567, -4356627749149, 653170514503, -497554324163, 13931548409441, 2007482019101, -2445386982571, 4756779146054, 2765833242913, -3709533963083, -3572280571171, -6116173746293]
private def c13C9 : List ℤ := [-7188708163455, 3135580112951, 6971221610197, -3871870969759, 3222704353739, 1989371616427, -2585916233303, -4197912193787, -6264889339787, -2008044295114, 12065467500749, -1225359329987, -41644668871]
private def c13C10 : List ℤ := [9247210535745, 2353747849661, 12334847699317, -4142505932149, -6737719709071, -3109057744403, -3090209659433, -4036205106557, -3932902715807, -1833143640679, -2533888722586, 4034010057493, 1445817088469]
private def c13C11 : List ℤ := [-10427309642295, -4586912161351, -5010711413747, -8290229890891, -4015962620839, 1795863521023, -7176652424747, 29629745196337, -4863543123413, 5226777654839, 14022491422901, -1789248123338, -4514308394479]
private def c13C12 : List ℤ := [-3794751409995, -6019026128011, -5733541242767, 10034189188049, -2146152867079, 6316440797953, 7358620131733, -6454197794993, 4367761187257, -1769338885171, -6782326265689, -6116173746293, 10738497035006]
private def c13CubeLit : List (List ℤ) := [c13C0, c13C1, c13C2, c13C3, c13C4, c13C5, c13C6, c13C7, c13C8, c13C9, c13C10, c13C11, c13C12]

private def c13Q0 : List ℤ := [835520151964716855, -172509569343239206, 43327544190893443, -325795188793321, -268794636253640809, 73296996530080063, -108755620128309557, -161027874558528653, -126666070582217153, -90836980798147441, 66065449773792131, -109044008984685203, 19750413378078851]
private def c13Q1 : List ℤ := [182372258737145295, 371646969165251351, 71084592996339247, -98537497280155609, 14702145422483714, -143120060266527773, 11986664630674747, -60375925128437087, -146850044771474837, -20339299677753589, 10003974617684099, -132261784293637037, -60311994151592521]
private def c13Q2 : List ℤ := [72615479603215185, -24957373673506157, 281450034276502871, 9904249816927063, -202915134164019173, 16711654174746011, -163073469287143129, 84113238764744384, -107701536424885741, -23766925966146077, 82213357740036757, 29043647755502159, -53637222615974153]
private def c13Q3 : List ℤ := [-347044293663954705, -175216514123715649, -93745548720134753, 240334802931806141, -47147759615643661, 198933997372785727, -161639627354370503, 383093856377050663, -6034996773785837, 50053549779254411, 299318281626939224, -156663229899635537, -184242517936595521]
private def c13Q4 : List ℤ := [-149546179773818100, 355449724635427695, 293158774106112915, 80528543286367995, 835520151964716855, -253006345975640985, 108104029750722915, -127251037171222965, -237261653634697965, -388346682877371855, -254970958126374945, -410923201925064465, 148544835740842905]
private def c13Q5 : List ℤ := [-125530684717146345, -41711920452249541, -193864110634270427, -70009041606482056, -46954660811242249, 196280012082722893, 69669083006592823, -188558999533882133, 106816863667374367, 172969910214983999, -227159281552716409, 348924865214479567, -872034878164489]
private def c13Q6 : List ℤ := [407936771080335315, -91027629138437693, 10839298121278679, 14270335756075087, -196999477237598477, -28062392198327461, 355989158112287804, -275969504556203809, -16109936552385559, -41858784656156273, -162993089683496657, 130332171378489041, -106346920425859997]
private def c13Q7 : List ℤ := [-334674138343262445, -186241542893211871, -214576050156274937, -71980348633979461, -109090335299577619, 122546253608189983, -89522926298482937, 706091640716503327, 28950995125717327, 86231897707868744, 255648347410893671, -159968545086966473, -33415247857417309]
private def c13Q8 : List ℤ := [-26487304446817305, 63825222170859071, -19588688344755413, 60569320521458411, 105468646921368419, -37276300529586833, 14270335756075087, 13276811428465273, 401107650049025023, -117376670527155169, -109324133398740871, -123778423272161177, -224686466328034516]
private def c13Q9 : List ℤ := [171560666271295665, -22521264386522213, 61855709277349364, -148284945169766483, -43211188758247757, -60932797866357001, -158908639659647761, -202606071734024569, -21190373584637569, 290686182268008007, 84253455342406363, 33605163315878531, 15694104684265423]
private def c13Q10 : List ℤ := [-358682508712394685, -9659467790132693, 78268466131281179, -139049699854549913, 31235165485859023, 114225225804340664, -113592088489184071, 241307892540126191, -152280194438921809, -10333170171262523, 448976754906633343, -112600274509412209, -17816100902382497]
private def c13Q11 : List ℤ := [-213789770120364165, 61222182706380163, -155803143042593839, -174789615552531317, -67422017175667193, -349085955411145849, 32469860726343911, -246937823050597081, -39593410505435956, 198700687743494443, -256841522580709313, 888020086635247319, 323850439627578877]
private def c13Q12 : List ℤ := [-114250447878950565, -128298816876903257, -162406878201728329, 297369690973623463, -4390900478791073, 149489712674720561, 203003239234440671, -165156204093993541, 316812708426325709, -105783713039616677, -235190636076347393, -224686466328034516, 173488711665254947]
private def c13QLit : List (List ℤ) := [c13Q0, c13Q1, c13Q2, c13Q3, c13Q4, c13Q5, c13Q6, c13Q7, c13Q8, c13Q9, c13Q10, c13Q11, c13Q12]

private def c13RowTotals1 : List ℤ := [727119120, 727119120, 727119120, 727119120, 2615967900, 727119120, 727119120, 727119120, 727119120, 727119120, 727119120, 727119120, 727119120]
private def c13RowTotals2 : List ℤ := [717316009589180820, 525373989307396320, 463321102077249780, 665968215617288220, 2060630300512602000, 684636663025972020, 533813425144561380, 522119112231318420, 548325499407378420, 527519270070008580, 544527695807839380, 1676816222711300580, 648572344044823380]
private def c13RowTotals3 : List ℤ := [527233285609913115048777780, 362838640478283177805030980, 361493845184360893681742520, 648740426992321408212402480, 2032848626511504980116984500, 464542200715558007099300880, 568788687821770340441036520, 1097633189896419376519999680, 325831475523101179321096680, 354111381689836315424454120, 384875664767974646418308520, 1443566823250611131846712120, 545427364859781111681584520]
private def c13RowTotals4 : List ℤ := [886052594450773099405269370711420320, 253841623865093946444544051116057120, 182973927750216412132915049864422380, 582997418229949237513591887017434620, 1494160796880986683319660407272700500, 355800350568167730804495133872602220, 474377888932120564204262566695139380, 831751480058735096581586383163247420, 274142171924409950180591593195230420, 221057757201587352161732639902113780, 477235312278457021104467549460124380, 1293195514225723765027840115529207780, 482629282231648721908284845129665380]

private def c17Lit : List (List ℤ) :=
  [[-255, -238, -221, -255, -187, -255, -255, -255, -119, 1921, -255, -255, -255, 833, -255, 289, 17], [-255, 833, 1921, -255, -238, -255, -255, -255, -221, 289, -255, -255, -255, 17, -255, -119, -187], [-255, -255, -255, 289, -255, -119, 833, -238, -255, -255, 17, -187, 1921, -255, -221, -255, -255], [-255, -255, -255, -221, -255, 1921, -187, 17, -255, -255, -238, 833, -119, -255, 289, -255, -255], [-255, -187, -119, -255, 17, -255, -255, -255, 289, -221, -255, -255, -255, -238, -255, 1921, 833], [-255, 17, 289, -255, 833, -255, -255, -255, 1921, -119, -255, -255, -255, -187, -255, -221, -238], [-255, 1921, -238, -255, -221, -255, -255, -255, -187, 833, -255, -255, -255, 289, -255, 17, -119], [-255, -255, -255, -187, -255, -238, -119, 289, -255, -255, -221, 1921, 17, -255, 833, -255, -255], [-255, 289, 833, -255, 1921, -255, -255, -255, -238, 17, -255, -255, -255, -119, -255, -187, -221], [-255, -255, -255, -119, -255, -221, 17, 833, -255, -255, -187, -238, 289, -255, 1921, -255, -255], [-255, -255, -255, 17, -255, -187, 289, 1921, -255, -255, -119, -221, 833, -255, -238, -255, -255], [4080, -255, -255, -255, -255, -255, -255, -255, -255, -255, -255, -255, -255, -255, -255, -255, -255], [-255, -255, -255, -238, -255, 833, -221, -119, -255, -255, 1921, 289, -187, -255, 17, -255, -255], [-255, -255, -255, 1921, -255, 289, -238, -187, -255, -255, 833, 17, -221, -255, -119, -255, -255], [-255, -221, -187, -255, -119, -255, -255, -255, 17, -238, -255, -255, -255, 1921, -255, 833, 289], [-255, -255, -255, 833, -255, 17, 1921, -221, -255, -255, 289, -119, -238, -255, -187, -255, -255], [-255, -119, 17, -255, 289, -255, -255, -255, 833, -187, -255, -255, -255, -221, -255, -238, 1921]]

private def c17TLit : List (List ℤ) := (List.range 17).map fun j => colList j c17Lit

private def c17SqLit : List (List ℤ) :=
  [[-1105425, -971329, -837233, 2168367, -642736, -286977, 725679, 1355121, -769607, -1038377, 531471, -696201, 198543, -1071901, 3815667, -941273, -433789], [-1105425, 107219, 1319863, 892143, -971329, -606033, 1710591, -453441, -984623, -499103, -106641, -855729, 3937047, -802264, 198543, -916997, -863821], [-810645, 1300211, -1010633, -974797, -915841, 2464592, -844169, -60401, -726257, 97393, 3676369, 716431, -582913, -430321, -194497, -767873, -936649], [3611055, -347089, 116467, -1078837, 1338359, -877693, -1052249, -892721, 3782143, -726257, -797351, -401999, -999073, 263279, -753712, -421073, -763249], [-1105425, -569041, -32657, 1377663, 745331, -484653, 3787056, -990981, 237847, -837233, 136119, -795039, -753423, -971329, -876537, -448817, 1581119], [-1105425, 450551, 2006527, -606033, 3939359, -980577, -401421, -942429, -448817, -327437, -855729, -1043001, 155193, -716431, -779433, 1447312, 207791], [-1105425, 1319863, 3745151, 531471, -837233, -696201, -189873, 124848, -863821, 107219, -286977, -900813, -453441, -499103, 1355121, -728569, -622217], [8327535, -767873, -1019881, -1052249, -934337, -649961, -999073, -680017, -763249, -936649, -489277, 301427, -892721, 1337203, -401999, 115889, -494768], [-1105425, -351713, 401999, -106641, -448817, -855729, 302583, -779433, 134096, -728569, -606033, -980577, 1415811, -916997, -453441, 3705269, 1373617], [-1031730, -430321, -934337, -999073, -763249, -194497, -892721, -254609, -421073, -767873, 126871, 1708279, -680017, 3779831, 301427, 1337203, 115889], [-958035, 97393, -1058029, -892721, -1010633, 716431, -680017, 596207, -915841, -504016, 1359167, 4521983, -254609, -767873, 1708279, -936649, -1021037], [-1105425, -1031730, -958035, -1105425, -810645, -1105425, -1105425, -1105425, -515865, 8327535, -1105425, -1105425, -1105425, 3611055, -1105425, 1252815, 73695], [1252815, -726257, -494479, -502571, 116467, -844169, 100283, 3717407, 1338359, -915841, -656608, -680017, 1305991, -421073, -892721, -763249, -934337], [73695, -915841, -799952, -730303, -494479, 3741683, -355181, 1895551, 116467, -1010633, -844169, 1465519, 395063, -763249, 180047, -934337, -1019881], [-1105425, -837233, -569041, 4852599, -180047, 384081, 1377663, -900813, -433789, -971329, 1873587, -360672, -855729, -1038377, -696201, -777121, 237847], [-515865, 3705847, -915841, -917864, -726257, 1318129, -730303, 395063, -347089, 1300211, -974797, 180047, -355181, 244783, -462689, -430321, -767873], [-1105425, -32657, 1040111, -855729, 2596087, -1043001, -753423, -1023927, 1581119, -569041, -980577, -1074213, -475116, -837233, -942429, 207791, 4267663]]

private def c17SqTLit : List (List ℤ) :=
  [[-1105425, -1105425, -810645, 3611055, -1105425, -1105425, -1105425, 8327535, -1105425, -1031730, -958035, -1105425, 1252815, 73695, -1105425, -515865, -1105425], [-971329, 107219, 1300211, -347089, -569041, 450551, 1319863, -767873, -351713, -430321, 97393, -1031730, -726257, -915841, -837233, 3705847, -32657], [-837233, 1319863, -1010633, 116467, -32657, 2006527, 3745151, -1019881, 401999, -934337, -1058029, -958035, -494479, -799952, -569041, -915841, 1040111], [2168367, 892143, -974797, -1078837, 1377663, -606033, 531471, -1052249, -106641, -999073, -892721, -1105425, -502571, -730303, 4852599, -917864, -855729], [-642736, -971329, -915841, 1338359, 745331, 3939359, -837233, -934337, -448817, -763249, -1010633, -810645, 116467, -494479, -180047, -726257, 2596087], [-286977, -606033, 2464592, -877693, -484653, -980577, -696201, -649961, -855729, -194497, 716431, -1105425, -844169, 3741683, 384081, 1318129, -1043001], [725679, 1710591, -844169, -1052249, 3787056, -401421, -189873, -999073, 302583, -892721, -680017, -1105425, 100283, -355181, 1377663, -730303, -753423], [1355121, -453441, -60401, -892721, -990981, -942429, 124848, -680017, -779433, -254609, 596207, -1105425, 3717407, 1895551, -900813, 395063, -1023927], [-769607, -984623, -726257, 3782143, 237847, -448817, -863821, -763249, 134096, -421073, -915841, -515865, 1338359, 116467, -433789, -347089, 1581119], [-1038377, -499103, 97393, -726257, -837233, -327437, 107219, -936649, -728569, -767873, -504016, 8327535, -915841, -1010633, -971329, 1300211, -569041], [531471, -106641, 3676369, -797351, 136119, -855729, -286977, -489277, -606033, 126871, 1359167, -1105425, -656608, -844169, 1873587, -974797, -980577], [-696201, -855729, 716431, -401999, -795039, -1043001, -900813, 301427, -980577, 1708279, 4521983, -1105425, -680017, 1465519, -360672, 180047, -1074213], [198543, 3937047, -582913, -999073, -753423, 155193, -453441, -892721, 1415811, -680017, -254609, -1105425, 1305991, 395063, -855729, -355181, -475116], [-1071901, -802264, -430321, 263279, -971329, -716431, -499103, 1337203, -916997, 3779831, -767873, 3611055, -421073, -763249, -1038377, 244783, -837233], [3815667, 198543, -194497, -753712, -876537, -779433, 1355121, -401999, -453441, 301427, 1708279, -1105425, -892721, 180047, -696201, -462689, -942429], [-941273, -916997, -767873, -421073, -448817, 1447312, -728569, 115889, 3705269, 1337203, -936649, 1252815, -763249, -934337, -777121, -430321, 207791], [-433789, -863821, -936649, -763249, 1581119, 207791, -622217, -494768, 1373617, 115889, -1021037, 73695, -934337, -1019881, 237847, -767873, 4267663]]

private def c17C0 : List ℤ := [-3018031335, 33786701, -3078245063, -3639427575, -1945778911, 4005249555, -2632164315, 1261584705, -555311477, -2379115337, -1389371835, 4939849545, -1183910175, 7080900554, 219242625, 2147319997, 133422341]
private def c17C1 : List ℤ := [-3709585215, 2942852609, -1529706767, -2055869415, -3524207899, 5686527285, -633924390, -306939675, -2780075093, -924582383, 7505614665, 1860430275, 2707333215, -31949239, -151590615, -2121330227, -2932997131]
private def c17C2 : List ℤ := [3105728385, -357052275, 2945368065, -1355550743, 254321445, -3083492147, -845659951, 7655913161, 3656966985, -1935599175, -1941239299, -1672665241, 1637409553, -1389371835, -625233293, -2679771285, -3370072350]
private def c17C3 : List ℤ := [-1742665665, -825605085, 2910289245, -251894423, 7325209305, -3484098167, -1645103311, -3434594779, -1745171295, 7414159170, -2291437939, -3677021851, -1464855167, 2073408825, -3412672973, 3937597545, 314456565]
private def c17C4 : List ℤ := [-3446494065, 7836200609, -744486542, -2729883885, 977819651, 1487091405, -1249056555, -963414735, 924572557, 1522091617, -2997986295, -1404405615, -552491415, -1138848139, -2516905335, 1046080873, 3950115869]
private def c17C5 : List ℤ := [-4521409335, -643322959, 453514117, 747930555, -1046110351, -958403475, 4601589495, -2840131605, -146599007, -2717670167, 710346105, -2521916595, 2929081470, -3048256111, -1970677995, 7014432577, 3957603281]
private def c17C6 : List ℤ := [-3905024355, 249290533, 1321680521, 114006165, -3078245063, 689048250, 2391623835, -352041015, -2411826091, -2271363421, -925830285, 615132165, 7941594285, 1801543057, 539963265, -913930999, -1805620847]
private def c17C7 : List ℤ := [1306686045, -3604348755, -2877716055, 2123364209, -2426702655, -2717395039, -1550046587, -2783759843, -1544720895, 16247757735, -873290663, -2832634367, -3602471989, 7252546035, -3446503891, 1601097570, -271860855]
private def c17C8 : List ℤ := [-4250801295, 238029937, -835637431, 1958149845, -146599007, 1792778265, 7891481685, -2301421155, -874504174, -2276993719, 4047845265, -793031895, -279377745, -2121330227, -1975689255, -2033475961, 1960576867]
private def c17C9 : List ℤ := [7405389465, -2736147960, -1602350385, 9038745793, -1339259235, -642772703, 1691924201, -775502311, -853167015, -3604348755, 3045436049, -873251359, -2412926603, -1148831355, -2100990407, -2228757885, -863189535]
private def c17C10 : List ℤ := [19602796305, -1842890865, -737908035, -2958525079, -1898014725, -2950536541, -2588320703, 2354019733, 174141285, -2997986295, -2031127547, -182989598, -1116267991, 2203701585, -1183949479, -1088696235, -2757445815]
private def c17C11 : List ℤ := [-4792017375, -4210711215, -3629405055, 9399870945, -2786260560, -1244045295, 3145818465, 5874449535, -3336246345, -4501364295, 2303926785, -3018031335, 860683905, -4646690835, 16540916445, -4080418455, -1880475315]
private def c17C12 : List ℤ := [-2947873695, -201703215, -838133235, -2060919979, 1472057625, -189184891, -2296488503, -425018717, -2857671015, 2614624905, 1800275503, 7962887227, -1284292591, -627660315, 1996358246, -61387935, -2055869415]
private def c17C13 : List ℤ := [6353024865, -853167015, -166624395, -3368839187, 3636921945, -1996992023, -3428993959, -2147482126, 6768959445, -266849595, -828120541, 3110110781, -2807637023, 256827075, -635491637, -943369695, -2682276915]
private def c17C14 : List ℤ := [-1563513120, 1933014937, -2106139231, -2947873695, -582873407, 8853643605, -1394383095, 3626899425, 714728501, -1429501219, -3328729455, 2474309625, 580053345, -2223766277, -868200795, -1502135011, -235534133]
private def c17C15 : List ℤ := [780503745, 2434219545, 8034302595, -532456201, 3758445, -2507511679, -2126046707, -803133023, 1512147705, 98972385, -1036082918, -397456787, -2386651879, -953392215, 2619478949, -2050858155, -2689793805]
private def c17C16 : List ℤ := [-4656713355, -392445527, 2481197651, -1480827330, 5103963397, -2739906405, 667750395, -3639427575, 3353775929, -2592231451, -1770227595, -3589314975, 434726805, -3338830583, -3028053855, 3957603281, 11228961193]
private def c17CubeLit : List (List ℤ) := [c17C0, c17C1, c17C2, c17C3, c17C4, c17C5, c17C6, c17C7, c17C8, c17C9, c17C10, c17C11, c17C12, c17C13, c17C14, c17C15, c17C16]

private def c17Q0 : List ℤ := [21414247777575, -5061510994297, 1287410316931, 15310210372431, 2428355285027, -5343969327861, -75283156728, -5574204652797, 7263985822849, -9072338415761, 5088979881903, 62500184157, -9459198500451, -4060960818193, -5125482400869, -6247956198689, -2834785175227]
private def c17Q1 : List ℤ := [8064965242125, 1150027960367, 5048118151384, -1338652120851, -2661029757247, -1856687615469, -2538804290637, 14867994740487, 6729566013661, -7465511973329, 5198818683087, -1593635553297, 4118357952771, -4061328644677, -2800850091801, -9669384943421, -11191963753153]
private def c17Q2 : List ℤ := [-7251003819735, -1487445283477, 691045320631, -4625493288721, 2929912253387, -2319986954569, -3228059672717, -2446792211693, -9993127373201, 5987943632749, 1236338561767, 15434198299183, 5160689175041, 1638778653797, 3521687937779, 1370631058936, -6619316289157]
private def c17Q3 : List ℤ := [-15939889724085, -5979826894927, -4828130936669, 10497076215959, -6077263829863, 490751104901, 12005925175543, 1268626109947, -4589210095901, -6767141276351, 2073464533507, -7199108631032, 6942364993511, -10780539307153, 12470635685459, 10487121515011, 5925145362143]
private def c17Q4 : List ℤ := [-6088098341025, 7174837846037, 19764335857999, -2521166659941, 5558742075983, -7146077556729, -105426637317, -6263878558608, 7109462117371, -3882856962869, -2458108471983, -5661240216477, -4745613859089, -7396820795047, 468513471609, -1578986303981, 7772382994067]
private def c17Q5 : List ℤ := [-10932508439325, 9295919288543, -1356051883739, 951115098456, 76701259787, 5033310295689, 15116420438097, -2315432387397, 788909214919, -5152195089341, 6824341635453, -3639330105993, -174724345101, -6847542098833, -7710215139969, -5691215235209, 5732497493963]
private def c17Q6 : List ℤ := [2666597935275, 3847877532859, -2671934259007, 3199008229203, -6424542978569, 9653563226307, -1411672693689, -3452394071961, -2393819852653, -6540201523033, 18812909727339, 4063732713141, 1138545493287, -2099730384629, -2891313858447, -7721961366367, -7774663869056]
private def c17Q7 : List ℤ := [-12279469980945, -9170848762589, -11622245570533, 17751873475993, -7619639288141, 5136181273927, 4063959890261, 14849222727569, -8542913496457, -1753182378757, 1067578701839, -3465708822739, 1187161814572, -8346888373121, 33484160479243, -9433322191273, -5305919498849]
private def c17Q8 : List ℤ := [-3437793264825, 17559978800191, 910384495907, -6586349381163, 788909214919, 2294926812603, -3976732228281, 5345795932131, 5368794024128, -433622406817, -3898725952869, -3840866947161, 861653834373, -4499117663621, -6855817359513, -2567312179483, 2965894269481]
private def c17Q9 : List ℤ := [-3785544641265, -88264408153, -7511020227641, -5244693594589, -3160839048682, 15665298901679, -5509203265253, 4232706720913, -2623199087339, 16007049461311, -7852365209297, 6151748191747, -1356741099031, 3449628023483, -4736551830589, -1178030380121, -2459978507173]
private def c17Q10 : List ℤ := [-793259907330, -8556148568201, -5891926888897, 2289645278647, -3794921878019, -7049947224317, -4973755813681, -7257195565549, -8344746226513, 38210986706987, -1274688231169, 1577364159119, -5228013448637, 16539282857761, -5709453214853, 4155694512443, -3898916547791]
private def c17Q11 : List ℤ := [-13083165837225, 146465348835, -13344192348105, -15776918537625, -8434951579185, 17362756820925, -11410432305525, 5468969696175, -2407275252795, -10313464985895, -6022926904725, 21414247777575, -5132250608625, 30695703901590, 950416779375, 9308632186995, 578385848235]
private def c17Q12 : List ℤ := [34519116129045, -6984379397351, -4013481134197, -1164065000753, -7152578831369, -6149912400167, 392777464019, 5736650826251, -1917153812713, -9881705932588, -3365736691369, -3996184269181, 1051671626263, -613746468089, 3669107346997, 2883811668143, -3014191122941]
private def c17Q13 : List ℤ := [13482330235635, -5281688720413, 4301311371439, -1128013662229, 12301101752903, -10626738977056, -3369372694583, -4576158770357, -4741235688269, 11129337034681, -6649560078467, -9968036996633, -2649237761341, 4187240394143, -5562414995479, 9976648512859, -825510956833]
private def c17Q14 : List ℤ := [10726132224375, 1738179418006, 9521009552837, -8562542267793, 10662399353779, -7901518988217, -7485057724791, -7786606787409, 18226450655723, -2519824978597, -3024005508609, 3910545009579, -8458360176897, -3141737712461, -1143171387393, -2834246965903, -1927643716229]
private def c17Q15 : List ℤ := [-1722975171645, -2100507129929, 5015398214987, -316898468477, -521545297601, -3819857406653, 3499158315071, -3051128285191, -7598250896377, 641488302323, -5331517181971, -3650719530679, 15888786732067, 5998464773119, -1610837120852, 3007378816097, -4326438664289]
private def c17Q16 : List ℤ := [-15559680416625, 3797333964499, 4699969966673, -2734135688547, 11101191292891, -3422091984993, 9005559200211, -9046175462511, 7663763933567, -8194759214713, -424797494436, -9599505261309, 854908177287, -10660686338069, -10418414300697, 5732497493963, 27205022132809]
private def c17QLit : List (List ℤ) := [c17Q0, c17Q1, c17Q2, c17Q3, c17Q4, c17Q5, c17Q6, c17Q7, c17Q8, c17Q9, c17Q10, c17Q11, c17Q12, c17Q13, c17Q14, c17Q15, c17Q16]

private def c17RowTotals1 : List ℤ := [5207780, 5207780, 5207780, 5207780, 5207780, 5207780, 5207780, 5207780, 5207780, 5207780, 5207780, 17686800, 5207780, 5207780, 5207780, 5207780, 5207780]
private def c17RowTotals2 : List ℤ := [29686199773160, 27946590976760, 28544180390920, 36828194071720, 25948000263560, 28759317123560, 23370448660040, 79635860324680, 23695879884440, 24946120767220, 34077192737080, 97865773510500, 24808366241080, 26560924133320, 36411551233640, 22603612291480, 37490926525040]
private def c17RowTotals3 : List ℤ := [148697321162811448220, 163076001886113832220, 136413609598182867020, 203033454827585350220, 125713379051520773420, 153767660224862715620, 115778495587228796780, 406169055827307959180, 132889915172392579580, 193288653851664143720, 450982256872195460780, 557869745532171681000, 113248037523812681780, 158736302099145947420, 141236567300242990280, 111256434564425474780, 273679482271445400980]
private def c17RowTotals4 : List ℤ := [1126067020435339089325480640, 722318277529399257763787840, 569911813952116787575227280, 1194265245067150976294010880, 850811236691276743260761840, 726486934089000159436133840, 740750712859896288700298960, 2405165032980680817875075320, 556999736303625365147542160, 808145298661476066687028780, 2155078947556247978442485020, 2794353516188814367526089500, 1540826282936334222217656520, 971608502518567177178129680, 1032276002616434353249103660, 487742301390820800157363720, 1798086689124524007139647560]

private theorem c13_cent : centMatList 13 12 7 = c13Lit := rfl
private theorem c13_len1 : checkLen 13 c13Lit = true := rfl
private theorem c13_len2 : checkLen 13 c13SqLit = true := rfl
private theorem c13_len3 : checkLen 13 c13CubeLit = true := rfl
private theorem c13_len4 : checkLen 13 c13QLit = true := rfl
private theorem c13_trans1 : checkTrans 13 c13Lit c13TLit = true := rfl
private theorem c13_trans2 : checkTrans 13 c13SqLit c13SqTLit = true := rfl
private theorem c13_mul12 : checkMatMul 13 c13Lit c13TLit c13SqLit = true := rfl
private theorem c13_mul13 : checkMatMul 13 c13Lit c13SqTLit c13CubeLit = true := rfl
private theorem c13_mul24 : checkMatMul 13 c13SqLit c13SqTLit c13QLit = true := rfl
private theorem c13_rs1 : checkRowTotalsSq 13 c13Lit c13RowTotals1 = true := rfl
private theorem c13_rs2 : checkRowTotalsSq 13 c13SqLit c13RowTotals2 = true := rfl
private theorem c13_rs3 : checkRowTotalsSq 13 c13CubeLit c13RowTotals3 = true := rfl
private theorem c13_rs4 : checkRowTotalsSq 13 c13QLit c13RowTotals4 = true := rfl
private theorem c13_tot1 : c13RowTotals1.foldl (· + ·) 0 = 11341397340 := rfl
private theorem c13_tot2 : c13RowTotals2.foldl (· + ·) 0 = 10118939849546919300 := rfl
private theorem c13_tot3 : c13RowTotals3.foldl (· + ·) 0 = 9117931613301435683617431300 := rfl
private theorem c13_tot4 : c13RowTotals4.foldl (· + ·) 0 = 7810216118597869580789241592929365700 := rfl

private theorem c17_cent : centMatList 17 8 9 = c17Lit := rfl
private theorem c17_len1 : checkLen 17 c17Lit = true := rfl
private theorem c17_len2 : checkLen 17 c17SqLit = true := rfl
private theorem c17_len3 : checkLen 17 c17CubeLit = true := rfl
private theorem c17_len4 : checkLen 17 c17QLit = true := rfl
private theorem c17_trans1 : checkTrans 17 c17Lit c17TLit = true := rfl
private theorem c17_trans2 : checkTrans 17 c17SqLit c17SqTLit = true := rfl
private theorem c17_mul12 : checkMatMul 17 c17Lit c17TLit c17SqLit = true := rfl
private theorem c17_mul13 : checkMatMul 17 c17Lit c17SqTLit c17CubeLit = true := rfl
private theorem c17_mul24 : checkMatMul 17 c17SqLit c17SqTLit c17QLit = true := rfl
private theorem c17_rs1 : checkRowTotalsSq 17 c17Lit c17RowTotals1 = true := rfl
private theorem c17_rs2 : checkRowTotalsSq 17 c17SqLit c17RowTotals2 = true := rfl
private theorem c17_rs3 : checkRowTotalsSq 17 c17CubeLit c17RowTotals3 = true := rfl
private theorem c17_rs4 : checkRowTotalsSq 17 c17QLit c17RowTotals4 = true := rfl
private theorem c17_tot1 : c17RowTotals1.foldl (· + ·) 0 = 101011280 := rfl
private theorem c17_tot2 : c17RowTotals2.foldl (· + ·) 0 = 609179138908200 := rfl
private theorem c17_tot3 : c17RowTotals3.foldl (· + ·) 0 = 3585836373353110103000 := rfl
private theorem c17_tot4 : c17RowTotals4.foldl (· + ·) 0 = 20480893550901704457975823200 := rfl

private theorem c13_matches1 :
    MatMatchesList (syrCenteredR 13 3 12) c13Lit ((13 * (2 ^ 12 - 1) : ℕ) : ℝ) := by
  rw [← c13_cent]
  exact @centMatList_matches 13 12 7 ⟨by decide⟩ (by decide) (by decide) (by decide) (by decide)

private theorem c13_matches2 :
    MatMatchesList (syrCenteredR 13 3 12 ^ 2) c13SqLit (((13 * (2 ^ 12 - 1) : ℕ) : ℝ) ^ 2) := by
  rw [pow_two, sq]
  exact matMul_matches_of_check c13_matches1 c13_matches1 (by positivity) (by positivity)
    c13_len1 c13_len1 c13_trans1 c13_mul12

private theorem c13_matches3 :
    MatMatchesList (syrCenteredR 13 3 12 ^ 3) c13CubeLit (((13 * (2 ^ 12 - 1) : ℕ) : ℝ) ^ 3) := by
  rw [show (3 : ℕ) = 1 + 2 by decide, pow_add, pow_one,
    show (((13 * (2 ^ 12 - 1) : ℕ) : ℝ) ^ (1 + 2)) =
      ((13 * (2 ^ 12 - 1) : ℕ) : ℝ) * ((13 * (2 ^ 12 - 1) : ℕ) : ℝ) ^ 2 by ring]
  exact matMul_matches_of_check c13_matches1 c13_matches2 (by positivity) (by positivity)
    c13_len1 c13_len2 c13_trans2 c13_mul13

private theorem c13_matches4 :
    MatMatchesList (syrCenteredR 13 3 12 ^ 4) c13QLit (((13 * (2 ^ 12 - 1) : ℕ) : ℝ) ^ 4) := by
  rw [show (4 : ℕ) = 2 + 2 by decide, pow_add,
    show (((13 * (2 ^ 12 - 1) : ℕ) : ℝ) ^ (2 + 2)) =
      ((13 * (2 ^ 12 - 1) : ℕ) : ℝ) ^ 2 * ((13 * (2 ^ 12 - 1) : ℕ) : ℝ) ^ 2 by ring]
  exact matMul_matches_of_check c13_matches2 c13_matches2 (by positivity) (by positivity)
    c13_len2 c13_len2 c13_trans2 c13_mul24

private theorem c17_matches1 :
    MatMatchesList (syrCenteredR 17 3 8) c17Lit ((17 * (2 ^ 8 - 1) : ℕ) : ℝ) := by
  rw [← c17_cent]
  exact @centMatList_matches 17 8 9 ⟨by decide⟩ (by decide) (by decide) (by decide) (by decide)

private theorem c17_matches2 :
    MatMatchesList (syrCenteredR 17 3 8 ^ 2) c17SqLit (((17 * (2 ^ 8 - 1) : ℕ) : ℝ) ^ 2) := by
  rw [pow_two, sq]
  exact matMul_matches_of_check c17_matches1 c17_matches1 (by positivity) (by positivity)
    c17_len1 c17_len1 c17_trans1 c17_mul12

private theorem c17_matches3 :
    MatMatchesList (syrCenteredR 17 3 8 ^ 3) c17CubeLit (((17 * (2 ^ 8 - 1) : ℕ) : ℝ) ^ 3) := by
  rw [show (3 : ℕ) = 1 + 2 by decide, pow_add, pow_one,
    show (((17 * (2 ^ 8 - 1) : ℕ) : ℝ) ^ (1 + 2)) =
      ((17 * (2 ^ 8 - 1) : ℕ) : ℝ) * ((17 * (2 ^ 8 - 1) : ℕ) : ℝ) ^ 2 by ring]
  exact matMul_matches_of_check c17_matches1 c17_matches2 (by positivity) (by positivity)
    c17_len1 c17_len2 c17_trans2 c17_mul13

private theorem c17_matches4 :
    MatMatchesList (syrCenteredR 17 3 8 ^ 4) c17QLit (((17 * (2 ^ 8 - 1) : ℕ) : ℝ) ^ 4) := by
  rw [show (4 : ℕ) = 2 + 2 by decide, pow_add,
    show (((17 * (2 ^ 8 - 1) : ℕ) : ℝ) ^ (2 + 2)) =
      ((17 * (2 ^ 8 - 1) : ℕ) : ℝ) ^ 2 * ((17 * (2 ^ 8 - 1) : ℕ) : ℝ) ^ 2 by ring]
  exact matMul_matches_of_check c17_matches2 c17_matches2 (by positivity) (by positivity)
    c17_len2 c17_len2 c17_trans2 c17_mul24

/-- **Exact `ℚ` Gram Traces for `p = 13` (`L = 12`) and `p = 17` (`L = 8`) (`k = 1, 2, 3, 4`, `[GT2]`)**:
- `p = 13`: `k = 1` (`16388 / 4095 > 1`), `k = 2` (`3880612 / 3080025 > 1`),
  minimal contraction **`k = 3`** (`77987960250964 / 194677061158125 < 41 / 100`),
  and `k = 4` (`395282491247277604084 / 3264544505487127078125 < 13 / 100`).
- `p = 17`: `k = 1` (`4112 / 765 > 1`), `k = 2` (`112168 / 65025 > 1`),
  minimal contraction **`k = 3`** (`241902392 / 447697125 < 55 / 100`),
  and `k = 4` (`2656001078624 / 16173058640625 < 17 / 100`). -/
theorem syrCent_exact_gram_traces_13_17 :
    ((gramMat (syrCenteredR 13 3 12 ^ 1)).trace = (16388 : ℝ) / 4095 ∧
     (1 : ℝ) < (gramMat (syrCenteredR 13 3 12 ^ 1)).trace ∧
     (gramMat (syrCenteredR 13 3 12 ^ 2)).trace = (3880612 : ℝ) / 3080025 ∧
     (1 : ℝ) < (gramMat (syrCenteredR 13 3 12 ^ 2)).trace ∧
     (gramMat (syrCenteredR 13 3 12 ^ 3)).trace = (77987960250964 : ℝ) / 194677061158125 ∧
     (gramMat (syrCenteredR 13 3 12 ^ 3)).trace < (41 : ℝ) / 100 ∧
     (gramMat (syrCenteredR 13 3 12 ^ 4)).trace =
       (395282491247277604084 : ℝ) / 3264544505487127078125 ∧
     (gramMat (syrCenteredR 13 3 12 ^ 4)).trace < (13 : ℝ) / 100) ∧
    ((gramMat (syrCenteredR 17 3 8 ^ 1)).trace = (4112 : ℝ) / 765 ∧
     (1 : ℝ) < (gramMat (syrCenteredR 17 3 8 ^ 1)).trace ∧
     (gramMat (syrCenteredR 17 3 8 ^ 2)).trace = (112168 : ℝ) / 65025 ∧
     (1 : ℝ) < (gramMat (syrCenteredR 17 3 8 ^ 2)).trace ∧
     (gramMat (syrCenteredR 17 3 8 ^ 3)).trace = (241902392 : ℝ) / 447697125 ∧
     (gramMat (syrCenteredR 17 3 8 ^ 3)).trace < (55 : ℝ) / 100 ∧
     (gramMat (syrCenteredR 17 3 8 ^ 4)).trace = (2656001078624 : ℝ) / 16173058640625 ∧
     (gramMat (syrCenteredR 17 3 8 ^ 4)).trace < (17 : ℝ) / 100) := by
  have h13_1 : (gramMat (syrCenteredR 13 3 12 ^ 1)).trace = (16388 : ℝ) / 4095 := by
    have ht := trace_gramMat_of_matMatchesList (by simpa using c13_matches1) (by positivity)
      c13_len1 c13_rs1 (by decide) c13_tot1
    simpa [pow_one] using ht.trans (by norm_num)
  have h13_2 : (gramMat (syrCenteredR 13 3 12 ^ 2)).trace = (3880612 : ℝ) / 3080025 := by
    have ht := trace_gramMat_of_matMatchesList c13_matches2 (by positivity)
      c13_len2 c13_rs2 (by decide) c13_tot2
    exact ht.trans (by norm_num)
  have h13_3 : (gramMat (syrCenteredR 13 3 12 ^ 3)).trace =
      (77987960250964 : ℝ) / 194677061158125 := by
    have ht := trace_gramMat_of_matMatchesList c13_matches3 (by positivity)
      c13_len3 c13_rs3 (by decide) c13_tot3
    exact ht.trans (by norm_num)
  have h13_4 : (gramMat (syrCenteredR 13 3 12 ^ 4)).trace =
      (395282491247277604084 : ℝ) / 3264544505487127078125 := by
    have ht := trace_gramMat_of_matMatchesList c13_matches4 (by positivity)
      c13_len4 c13_rs4 (by decide) c13_tot4
    exact ht.trans (by norm_num)
  have h17_1 : (gramMat (syrCenteredR 17 3 8 ^ 1)).trace = (4112 : ℝ) / 765 := by
    have ht := trace_gramMat_of_matMatchesList (by simpa using c17_matches1) (by positivity)
      c17_len1 c17_rs1 (by decide) c17_tot1
    simpa [pow_one] using ht.trans (by norm_num)
  have h17_2 : (gramMat (syrCenteredR 17 3 8 ^ 2)).trace = (112168 : ℝ) / 65025 := by
    have ht := trace_gramMat_of_matMatchesList c17_matches2 (by positivity)
      c17_len2 c17_rs2 (by decide) c17_tot2
    exact ht.trans (by norm_num)
  have h17_3 : (gramMat (syrCenteredR 17 3 8 ^ 3)).trace = (241902392 : ℝ) / 447697125 := by
    have ht := trace_gramMat_of_matMatchesList c17_matches3 (by positivity)
      c17_len3 c17_rs3 (by decide) c17_tot3
    exact ht.trans (by norm_num)
  have h17_4 : (gramMat (syrCenteredR 17 3 8 ^ 4)).trace = (2656001078624 : ℝ) / 16173058640625 := by
    have ht := trace_gramMat_of_matMatchesList c17_matches4 (by positivity)
      c17_len4 c17_rs4 (by decide) c17_tot4
    exact ht.trans (by norm_num)
  refine ⟨⟨h13_1, ?_, h13_2, ?_, h13_3, ?_, h13_4, ?_⟩,
    ⟨h17_1, ?_, h17_2, ?_, h17_3, ?_, h17_4, ?_⟩⟩
  · rw [h13_1]; norm_num
  · rw [h13_2]; norm_num
  · rw [h13_3]; norm_num
  · rw [h13_4]; norm_num
  · rw [h17_1]; norm_num
  · rw [h17_2]; norm_num
  · rw [h17_3]; norm_num
  · rw [h17_4]; norm_num

/-- **Unconditional Exponential `χ²`, `TV`, & `D_KL` Mixing on `ZMod 13` and `ZMod 17` (`k = 3` Minimal & `k = 4` Sharp)**:
For EVERY initial probability distribution `μ` on `ZMod 13` (`k = 3` rate `41 / 100` & `k = 4` rate
`13 / 100`) and on `ZMod 17` (`k = 3` rate `55 / 100` & `k = 4` rate `17 / 100`), `(K_p^*)^{k t} μ`
contracts exponentially to uniform in `chiSqDist`, `tvDist`, and `klUnifDist`. -/
theorem syr_prime_chiSq_tv_kl_contraction_13_17 :
    (∀ (μ : ZMod 13 → ℝ), (∀ x : ZMod 13, 0 ≤ μ x) → (∑ x, μ x = 1) →
      ((∀ t : ℕ,
        chiSqDist 13 (syrAdjIter 13 (3 * t) μ) ≤ ((41 : ℝ) / 100) ^ t * chiSqDist 13 μ ∧
        tvDist 13 (syrAdjIter 13 (3 * t) μ) ≤ (1 / 2) * Real.sqrt (((41 : ℝ) / 100) ^ t * chiSqDist 13 μ) ∧
        klUnifDist 13 (syrAdjIter 13 (3 * t) μ) ≤ ((41 : ℝ) / 100) ^ t * chiSqDist 13 μ) ∧
       Filter.Tendsto (fun t => chiSqDist 13 (syrAdjIter 13 (3 * t) μ)) Filter.atTop (nhds 0) ∧
       Filter.Tendsto (fun t => tvDist 13 (syrAdjIter 13 (3 * t) μ)) Filter.atTop (nhds 0) ∧
       Filter.Tendsto (fun t => klUnifDist 13 (syrAdjIter 13 (3 * t) μ)) Filter.atTop (nhds 0)) ∧
      ((∀ t : ℕ,
        chiSqDist 13 (syrAdjIter 13 (4 * t) μ) ≤ ((13 : ℝ) / 100) ^ t * chiSqDist 13 μ ∧
        tvDist 13 (syrAdjIter 13 (4 * t) μ) ≤ (1 / 2) * Real.sqrt (((13 : ℝ) / 100) ^ t * chiSqDist 13 μ) ∧
        klUnifDist 13 (syrAdjIter 13 (4 * t) μ) ≤ ((13 : ℝ) / 100) ^ t * chiSqDist 13 μ) ∧
       Filter.Tendsto (fun t => chiSqDist 13 (syrAdjIter 13 (4 * t) μ)) Filter.atTop (nhds 0) ∧
       Filter.Tendsto (fun t => tvDist 13 (syrAdjIter 13 (4 * t) μ)) Filter.atTop (nhds 0) ∧
       Filter.Tendsto (fun t => klUnifDist 13 (syrAdjIter 13 (4 * t) μ)) Filter.atTop (nhds 0))) ∧
    (∀ (μ : ZMod 17 → ℝ), (∀ x : ZMod 17, 0 ≤ μ x) → (∑ x, μ x = 1) →
      ((∀ t : ℕ,
        chiSqDist 17 (syrAdjIter 17 (3 * t) μ) ≤ ((55 : ℝ) / 100) ^ t * chiSqDist 17 μ ∧
        tvDist 17 (syrAdjIter 17 (3 * t) μ) ≤ (1 / 2) * Real.sqrt (((55 : ℝ) / 100) ^ t * chiSqDist 17 μ) ∧
        klUnifDist 17 (syrAdjIter 17 (3 * t) μ) ≤ ((55 : ℝ) / 100) ^ t * chiSqDist 17 μ) ∧
       Filter.Tendsto (fun t => chiSqDist 17 (syrAdjIter 17 (3 * t) μ)) Filter.atTop (nhds 0) ∧
       Filter.Tendsto (fun t => tvDist 17 (syrAdjIter 17 (3 * t) μ)) Filter.atTop (nhds 0) ∧
       Filter.Tendsto (fun t => klUnifDist 17 (syrAdjIter 17 (3 * t) μ)) Filter.atTop (nhds 0)) ∧
      ((∀ t : ℕ,
        chiSqDist 17 (syrAdjIter 17 (4 * t) μ) ≤ ((17 : ℝ) / 100) ^ t * chiSqDist 17 μ ∧
        tvDist 17 (syrAdjIter 17 (4 * t) μ) ≤ (1 / 2) * Real.sqrt (((17 : ℝ) / 100) ^ t * chiSqDist 17 μ) ∧
        klUnifDist 17 (syrAdjIter 17 (4 * t) μ) ≤ ((17 : ℝ) / 100) ^ t * chiSqDist 17 μ) ∧
       Filter.Tendsto (fun t => chiSqDist 17 (syrAdjIter 17 (4 * t) μ)) Filter.atTop (nhds 0) ∧
       Filter.Tendsto (fun t => tvDist 17 (syrAdjIter 17 (4 * t) μ)) Filter.atTop (nhds 0) ∧
       Filter.Tendsto (fun t => klUnifDist 17 (syrAdjIter 17 (4 * t) μ)) Filter.atTop (nhds 0))) := by
  have hG := syrCent_exact_gram_traces_13_17
  refine ⟨fun μ hnn hsum1 => ⟨?_, ?_⟩, fun μ hnn hsum1 => ⟨?_, ?_⟩⟩
  · exact @syr_prime_contraction_of_trace_le 13 12 3 ⟨by decide⟩ (by decide) (by decide)
      (by decide) (by decide) syrOrder_13_eq_12 (by decide) (41 / 100) (by norm_num) (by norm_num)
      hG.1.2.2.2.2.2.1.le μ hnn hsum1
  · exact @syr_prime_contraction_of_trace_le 13 12 4 ⟨by decide⟩ (by decide) (by decide)
      (by decide) (by decide) syrOrder_13_eq_12 (by decide) (13 / 100) (by norm_num) (by norm_num)
      hG.1.2.2.2.2.2.2.2.le μ hnn hsum1
  · exact @syr_prime_contraction_of_trace_le 17 8 3 ⟨by decide⟩ (by decide) (by decide)
      (by decide) (by decide) syrOrder_17_eq_8 (by decide) (55 / 100) (by norm_num) (by norm_num)
      hG.2.2.2.2.2.2.1.le μ hnn hsum1
  · exact @syr_prime_contraction_of_trace_le 17 8 4 ⟨by decide⟩ (by decide) (by decide)
      (by decide) (by decide) syrOrder_17_eq_8 (by decide) (17 / 100) (by norm_num) (by norm_num)
      hG.2.2.2.2.2.2.2.2.le μ hnn hsum1

end HigherPrimeSyracuseContraction

/-!
## §4. Master Capstone Theorem
-/

/-- **Master Capstone (`double_century_survivor_ladder_and_krasikov_multi_base_master`)**:
Combines all three Phase 21 pillars:
1. Unconditional `4ℤ` crossing ladder through `K = 200` (`2^{200}`: `d < 20` for `K ≤ 136`,
   `d < 24` for `K ≤ 162`, `d < 28` for `K ≤ 188`, `d < 30` for `K ≤ 200`) plus exact
   thresholds (`137, 163, 189`) and the complete `{4, 8, 12, 16, 20, 24}` collision sextet;
2. Exhaustive `|S_8| = 19` (`mod 256`) survivor classification and `{4, 8, 12, 16, 20, 24}`
   `mod 128` lock-in characterization;
3. Exact `ℚ` Gram traces (`k = 1, 2, 3, 4`) and unconditional exponential `χ²`, `TV`, & `D_KL`
   contraction on `ZMod 13` (`41/100` at `k = 3`, `13/100` at `k = 4`) and `ZMod 17`
   (`55/100` at `k = 3`, `17/100` at `k = 4`). -/
theorem double_century_survivor_ladder_and_krasikov_multi_base_master :
    (∀ K off r₁ r₂ : ℕ, 2 ≤ K → K ≤ 136 → 2 ^ K ≤ off → r₁ < 2 ^ K → r₂ < 2 ^ K → r₁ < r₂ →
      IsCoeffSurv K (off + r₁) → IsCoeffSurv K (off + r₂) →
      compIter K (off + r₁) = compIter K (off + r₂) → r₂ - r₁ < 20) ∧
    (∀ K off r₁ r₂ : ℕ, 2 ≤ K → K ≤ 162 → 2 ^ K ≤ off → r₁ < 2 ^ K → r₂ < 2 ^ K → r₁ < r₂ →
      IsCoeffSurv K (off + r₁) → IsCoeffSurv K (off + r₂) →
      compIter K (off + r₁) = compIter K (off + r₂) → r₂ - r₁ < 24) ∧
    (∀ K off r₁ r₂ : ℕ, 2 ≤ K → K ≤ 188 → 2 ^ K ≤ off → r₁ < 2 ^ K → r₂ < 2 ^ K → r₁ < r₂ →
      IsCoeffSurv K (off + r₁) → IsCoeffSurv K (off + r₂) →
      compIter K (off + r₁) = compIter K (off + r₂) → r₂ - r₁ < 28) ∧
    (∀ K off r₁ r₂ : ℕ, 2 ≤ K → K ≤ 200 → 2 ^ K ≤ off → r₁ < 2 ^ K → r₂ < 2 ^ K → r₁ < r₂ →
      IsCoeffSurv K (off + r₁) → IsCoeffSurv K (off + r₂) →
      compIter K (off + r₁) = compIter K (off + r₂) → r₂ - r₁ < 30) ∧
    (20 * 3 ^ 87 ≤ envNum9 137 87 ∧ 24 * 3 ^ 104 ≤ envNum9 163 104 ∧
      28 * 3 ^ 120 ≤ envNum9 189 120) ∧
    (IsCoeffSurv 43 9534459 ∧ IsCoeffSurv 43 9534463 ∧ compIter 43 9534459 = compIter 43 9534463 ∧
      IsCoeffSurv 67 143295685806159055079 ∧ IsCoeffSurv 67 143295685806159055087 ∧
      compIter 67 143295685806159055079 = compIter 67 143295685806159055087 ∧
      IsCoeffSurv 94 2395435434099759426724095835 ∧
      IsCoeffSurv 94 2395435434099759426724095847 ∧
      compIter 94 2395435434099759426724095835 = compIter 94 2395435434099759426724095847 ∧
      IsCoeffSurv 119 28902872408205883882443300800295215 ∧
      IsCoeffSurv 119 28902872408205883882443300800295231 ∧
      compIter 119 28902872408205883882443300800295215 =
        compIter 119 28902872408205883882443300800295231 ∧
      IsCoeffSurv 151 1029488142938036402403062885006569338182248519 ∧
      IsCoeffSurv 151 (1029488142938036402403062885006569338182248519 + 20) ∧
      compIter 151 1029488142938036402403062885006569338182248519 =
        compIter 151 (1029488142938036402403062885006569338182248519 + 20) ∧
      IsCoeffSurv 171 1486085296486647113427476721970029120899877203716583 ∧
      IsCoeffSurv 171 (1486085296486647113427476721970029120899877203716583 + 24) ∧
      compIter 171 1486085296486647113427476721970029120899877203716583 =
        compIter 171 (1486085296486647113427476721970029120899877203716583 + 24)) ∧
    (s8Finset.card = 19 ∧ (∀ r : ℕ, IsCoeffSurv 8 r ↔ r % 256 ∈ s8Residues)) ∧
    ((∀ K r : ℕ, 8 ≤ K → IsCoeffSurv K r → IsCoeffSurv K (r + 4) →
        r % 128 ∈ ([27, 123] : List ℕ)) ∧
      (∀ K r : ℕ, 8 ≤ K → IsCoeffSurv K r → IsCoeffSurv K (r + 8) →
        r % 128 ∈ ([31, 63, 95, 103] : List ℕ)) ∧
      (∀ K r : ℕ, 8 ≤ K → IsCoeffSurv K r → IsCoeffSurv K (r + 12) →
        r % 128 ∈ ([27, 91, 111] : List ℕ)) ∧
      (∀ K r : ℕ, 8 ≤ K → IsCoeffSurv K r → IsCoeffSurv K (r + 16) →
        r % 128 ∈ ([31, 47, 63, 79, 95, 111] : List ℕ)) ∧
      (∀ K r : ℕ, 8 ≤ K → IsCoeffSurv K r → IsCoeffSurv K (r + 20) →
        r % 128 ∈ ([27, 71, 91, 103] : List ℕ)) ∧
      (∀ K r : ℕ, 8 ≤ K → IsCoeffSurv K r → IsCoeffSurv K (r + 24) →
        r % 128 ∈ ([39, 47, 79, 103] : List ℕ))) ∧
    ((SyracusePrimeModulusSpectralGapAndSingularity.syrOrder 13 = 12 ∧
        SyracusePrimeModulusSpectralGapAndSingularity.syrOrder 17 = 8) ∧
      (∀ (μ : ZMod 13 → ℝ), (∀ x : ZMod 13, 0 ≤ μ x) → (∑ x, μ x = 1) →
        (∀ t : ℕ, Collatz.AbsoluteBlockAbsorptionAndFourierSieveContraction.chiSqDist 13
          (SyracusePrimeModulusSpectralGapAndSingularity.syrAdjIter 13 (3 * t) μ) ≤
          ((41 : ℝ) / 100) ^ t *
            Collatz.AbsoluteBlockAbsorptionAndFourierSieveContraction.chiSqDist 13 μ) ∧
        (∀ t : ℕ, Collatz.AbsoluteBlockAbsorptionAndFourierSieveContraction.tvDist 13
          (SyracusePrimeModulusSpectralGapAndSingularity.syrAdjIter 13 (3 * t) μ) ≤
          (1 / 2) * Real.sqrt (((41 : ℝ) / 100) ^ t *
            Collatz.AbsoluteBlockAbsorptionAndFourierSieveContraction.chiSqDist 13 μ)) ∧
        (∀ t : ℕ, Collatz.AbsoluteBlockAbsorptionAndFourierSieveContraction.klUnifDist 13
          (SyracusePrimeModulusSpectralGapAndSingularity.syrAdjIter 13 (3 * t) μ) ≤
          ((41 : ℝ) / 100) ^ t *
            Collatz.AbsoluteBlockAbsorptionAndFourierSieveContraction.chiSqDist 13 μ)) ∧
      (∀ (μ : ZMod 17 → ℝ), (∀ x : ZMod 17, 0 ≤ μ x) → (∑ x, μ x = 1) →
        (∀ t : ℕ, Collatz.AbsoluteBlockAbsorptionAndFourierSieveContraction.chiSqDist 17
          (SyracusePrimeModulusSpectralGapAndSingularity.syrAdjIter 17 (3 * t) μ) ≤
          ((55 : ℝ) / 100) ^ t *
            Collatz.AbsoluteBlockAbsorptionAndFourierSieveContraction.chiSqDist 17 μ) ∧
        (∀ t : ℕ, Collatz.AbsoluteBlockAbsorptionAndFourierSieveContraction.tvDist 17
          (SyracusePrimeModulusSpectralGapAndSingularity.syrAdjIter 17 (3 * t) μ) ≤
          (1 / 2) * Real.sqrt (((55 : ℝ) / 100) ^ t *
            Collatz.AbsoluteBlockAbsorptionAndFourierSieveContraction.chiSqDist 17 μ)) ∧
        (∀ t : ℕ, Collatz.AbsoluteBlockAbsorptionAndFourierSieveContraction.klUnifDist 17
          (SyracusePrimeModulusSpectralGapAndSingularity.syrAdjIter 17 (3 * t) μ) ≤
          ((55 : ℝ) / 100) ^ t *
            Collatz.AbsoluteBlockAbsorptionAndFourierSieveContraction.chiSqDist 17 μ))) := by
  refine ⟨fun K off r₁ r₂ hK2 hK136 hoff hr₁ hr₂ hrlt hs₁ hs₂ heq =>
      (surv_no_diff_ge_20_le_136 hK2 hK136 hoff hr₁ hr₂ hrlt hs₁ hs₂ heq).1,
    fun K off r₁ r₂ hK2 hK162 hoff hr₁ hr₂ hrlt hs₁ hs₂ heq =>
      (surv_no_diff_ge_24_le_162 hK2 hK162 hoff hr₁ hr₂ hrlt hs₁ hs₂ heq).1,
    fun K off r₁ r₂ hK2 hK188 hoff hr₁ hr₂ hrlt hs₁ hs₂ heq =>
      (surv_no_diff_ge_28_le_188 hK2 hK188 hoff hr₁ hr₂ hrlt hs₁ hs₂ heq).1,
    fun K off r₁ r₂ hK2 hK200 hoff hr₁ hr₂ hrlt hs₁ hs₂ heq =>
      (surv_no_diff_ge_30_le_200 hK2 hK200 hoff hr₁ hr₂ hrlt hs₁ hs₂ heq).1,
    double_century_crossing_thresholds, ?_, ⟨s8_card_eq_19.1, coeffSurv_eight_iff_mem_s8Residues⟩,
    s8_lock_in_classification, ⟨⟨syrOrder_13_eq_12, syrOrder_17_eq_8⟩,
      fun μ hnn hsum1 => ⟨fun t => (syr_prime_chiSq_tv_kl_contraction_13_17.1 μ hnn hsum1).1.1 t |>.1,
        fun t => (syr_prime_chiSq_tv_kl_contraction_13_17.1 μ hnn hsum1).1.1 t |>.2.1,
        fun t => (syr_prime_chiSq_tv_kl_contraction_13_17.1 μ hnn hsum1).1.1 t |>.2.2⟩,
      fun μ hnn hsum1 => ⟨fun t => (syr_prime_chiSq_tv_kl_contraction_13_17.2 μ hnn hsum1).1.1 t |>.1,
        fun t => (syr_prime_chiSq_tv_kl_contraction_13_17.2 μ hnn hsum1).1.1 t |>.2.1,
        fun t => (syr_prime_chiSq_tv_kl_contraction_13_17.2 μ hnn hsum1).1.1 t |>.2.2⟩⟩⟩
  obtain ⟨_, hw4, hw8, hw12, hw16, hw20, hw24⟩ := four_z_witness_sextet
  exact ⟨hw4.1, hw4.2.1, hw4.2.2, hw8.1, hw8.2.1, hw8.2.2, hw12.1, hw12.2.1, hw12.2.2,
    hw16.1, hw16.2.1, hw16.2.2, hw20.1, hw20.2.1, hw20.2.2, hw24.1, hw24.2.1, hw24.2.2⟩

end DoubleCenturySurvivorLadderAndKrasikovMultiBaseDuality

end
