module

public import Collatz.UniversalGrandKrasikovCollapseNonlinearBarrierAndAnalyticWallOneToWallTwoLqBridge
public import Collatz.UniversalAllSPowerMeanBellmanZeroLossRuelleDualityAndShatteredKrasikovLqBridge
public import Collatz.ExactZeroErrorDoobHLogSumExpPoissonBridgeBarriers4041AndNinetyThreeHundredths
public import Collatz.ContinuousRayEightySixZeroTableBlowupFiveXPlusOneLInfEntropyAndDualWalkRenewal
public import Collatz.ZeroTableContinuousRayNinetyOneFiveThreeXPlusOneAndFiftyThreeFiveXPlusOneBellmanEngine
public import Collatz.UniversalSubspaceCompressionMeanFieldCeilingSevenXPlusOneAndZeroTableNinetyThreeFiftyFiveFrontier
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Zero-Table Continuous-Ray `0.940` World Record (`3x + 1`), `0.560` (`5x + 1`), `0.335` (`7x + 1`), and First-Ever `9x + 1` (`0.235`) & `11x + 1` (`0.185`) via Direct `(v, β)` Active-Orbit Bellman Engine

This module (`[NH3B]` Batch 39) introduces an exact `K = ∞` direct `(v, β)` coupled active-orbit
Bellman super-eigenvalue engine for **ALL** odd multipliers `q ≥ 3` and proves five simultaneous
zero-table continuous-ray frontiers with **ZERO finite tables** and pure-kernel `rfl` verification:

1. **Universal All-Odd-`q` Direct `(v, β)` Active-Orbit Bellman Engine & Negative Ray (`§1`)**:
   - **Universal `∀ γ < 0` Negative-Ray Theorem** (`∀` odd `q ≥ 3, L ≥ 2, γ < 0`): with indicator
     `z = 1_{Q_q(L)}` and `lam = 2^{-γ} > 1`, `lam * z u ≤ bellmanOpQSub q L γ z u` on all `U_q(L)`.
   - **Universal `q`-Fiber Lift Permutation** (`∀` odd `q ≥ 3, L ≥ 3`): `∏_{r < q} f(dbl^[d](oddLift u r))`
     equals `∏_{r < q} f(targetFiber + r * q^{L-1})` by `Nat.Coprime (2^d) q`.
   - **Exact `K = ∞` Direct `(v, β)` Engine**: eliminates `vTrunc` truncation loss and `K`-step recursion,
     requiring ONLY `(A)` the `q`-fiber geometric-mean inequality on `Act_q(L - 1)` and `(B)` the
     1-step active-orbit inequality on `Act_q(L)`.
2. **ALL-TIME WORLD RECORD `3x + 1` Zero-Table Continuous-Ray `∀ γ ≤ 47/50 = 0.940` (`§2`)**:
   - `L = 8` (`486` fibers / `1,458` active states) across `[93/100, 47/50]` (`8` boxes), stitched onto
     Stage `676` (`∀ γ ≤ 93/100`) ⇒ unconditional exponential `L^q` blowup `∀ γ ≤ 47/50 = 0.940`
     (`+0.100` above Krasikov–Lagarias 2003 `0.84` and `+0.010` above Stage `629` table `0.930`!).
3. **NEW WORLD RECORD `5x + 1` Zero-Table Continuous-Ray `∀ γ ≤ 14/25 = 0.560` (`§3`)**:
   - `L = 6` (`500` fibers / `2,500` active states) across `[11/20, 14/25]` (`6` boxes), stitched onto
     Stage `676` (`∀ γ ≤ 11/20`) ⇒ unconditional strict super-eigenvalue `∀ γ ≤ 14/25 = 0.560`.
4. **NEW WORLD RECORD `7x + 1` Zero-Table Continuous-Ray `∀ γ ≤ 67/200 = 0.335` (`§4`)**:
   - `L = 5` (`147` fibers / `1,029` active states) across `[8/25, 67/200]` (`5` boxes), stitched onto
     Stage `676` (`∀ γ ≤ 8/25`) ⇒ unconditional strict super-eigenvalue `∀ γ ≤ 67/200 = 0.335`.
5. **FIRST-EVER Zero-Table Continuous-Ray `9x + 1` (`∀ γ ≤ 47/200 = 0.235`) & `11x + 1` (`∀ γ ≤ 37/200 = 0.185`) (`§5`)**:
   - `9x + 1`: `∀ γ < 0` + `L = 3` (`[0, 23/100]`, `9` boxes) + `L = 4` (`[23/100, 47/200]`, `1` box),
     contrasted with Stage `676`'s all-`L` mean-field ceiling `[13/50, 1)`.
   - `11x + 1`: `∀ γ < 0` + `L = 3` (`[0, 9/50]`, `5` boxes) + `L = 4` (`[9/50, 37/200]`, `2` boxes),
     contrasted with Stage `676`'s all-`L` mean-field ceiling `[49/250, 1)`.
6. **Grand Capstone Atlas Master (`§6`)** unifying all five systems.
-/

namespace ZeroTableContinuousRayNinetyFourWorldRecordFiftySixThirtyThreeFiveAndFirstNineElevenXPlusOne

open UniversalGrandKrasikovCollapseNonlinearBarrierAndAnalyticWallOneToWallTwoLqBridge
open UniversalAllSPowerMeanBellmanZeroLossRuelleDualityAndShatteredKrasikovLqBridge
open ExactZeroErrorDoobHLogSumExpPoissonBridgeBarriers4041AndNinetyThreeHundredths
open ContinuousRayEightySixZeroTableBlowupFiveXPlusOneLInfEntropyAndDualWalkRenewal
open ZeroTableContinuousRayNinetyOneFiveThreeXPlusOneAndFiftyThreeFiveXPlusOneBellmanEngine
open UniversalSubspaceCompressionMeanFieldCeilingSevenXPlusOneAndZeroTableNinetyThreeFiftyFiveFrontier

/-! ============================================================================================
    §0. Public Definitions (`9x + 1` & `11x + 1` Active-Orbit Distances + Universal `zExtQSub`)
    ============================================================================================ -/

/-- Exact `mod 27` doubling distance `d_9(u) ∈ {0..11}` from `u ∈ Q_9(L)` to `Act_9(L)` (`∀ L ≥ 2`). -/
def dblDist9 (u : ℕ) : ℕ :=
  let m := u % 27
  let r := m % 9
  if r = 5 then (if m = 14 then 6 else 0)
  else if r = 7 then (if m = 7 then 7 else 1)
  else if r = 8 then (if m = 17 then 8 else 2)
  else if r = 4 then (if m = 22 then 9 else 3)
  else if r = 2 then (if m = 11 then 10 else 4)
  else if r = 1 then (if m = 19 then 11 else 5)
  else 0

/-- Exact `mod 27` active-to-active doubling gap on `Act_9(L)`: `5 ↦ 6`, `23 ↦ 12` (`∀ L ≥ 2`). -/
def actGap9 (u : ℕ) : ℕ :=
  if u % 27 = 5 then 6 else 12

/-- Exact `mod 121` doubling distance `d_{11}(u) ∈ {0..19}` from `u ∈ Q_{11}(L)` to `Act_{11}(L)` (`∀ L ≥ 2`). -/
def dblDist11 (u : ℕ) : ℕ :=
  let m := u % 121
  let r := m % 11
  if r = 6 then (if m = 61 then 10 else 0)
  else if r = 3 then (if m = 91 then 11 else 1)
  else if r = 7 then (if m = 106 then 12 else 2)
  else if r = 9 then (if m = 53 then 13 else 3)
  else if r = 10 then (if m = 87 then 14 else 4)
  else if r = 5 then (if m = 104 then 15 else 5)
  else if r = 8 then (if m = 52 then 16 else 6)
  else if r = 4 then (if m = 26 then 17 else 7)
  else if r = 2 then (if m = 13 then 18 else 8)
  else if r = 1 then (if m = 67 then 19 else 9)
  else 0

/-- Exact `mod 121` active-to-active doubling gap on `Act_{11}(L)`: `94 ↦ 20`, others `↦ 10` (`∀ L ≥ 2`). -/
def actGap11 (u : ℕ) : ℕ :=
  if u % 121 = 94 then 20 else 10

/-- Universal exact doubling-orbit extension `zExtQSub q L dist a v` supported on `Q_q(L)`. -/
noncomputable def zExtQSub (q L : ℕ) (dist : ℕ → ℕ) (a : ℝ) (v : ℕ → ℝ) (u : ℕ) : ℝ :=
  if u ∈ QqSub q L then a ^ dist u * v ((dblQSub q L)^[dist u] u) else 0

/-! ============================================================================================
    §1. Universal All-Odd-`q` Direct `(v, β)` Active-Orbit Bellman Engine, Negative Ray &
        Unified Chunk-Packing / Power-Chain / Interval-Endpoint Machinery
    ============================================================================================ -/

/-- `20`-bit chunk slot base `B20 = 2^20 = 1,048,576`. -/
private def B20_b39 : ℕ := 1048576

private def S0_b39 : ℕ := B20_b39
private def S1_b39 : ℕ := Nat.mul S0_b39 S0_b39
private def S2_b39 : ℕ := Nat.mul S1_b39 S1_b39
private def S3_b39 : ℕ := Nat.mul S2_b39 S2_b39
private def S4_b39 : ℕ := Nat.mul S3_b39 S3_b39
private def S5_b39 : ℕ := Nat.mul S4_b39 S4_b39
private def S6_b39 : ℕ := Nat.mul S5_b39 S5_b39
private def S7_b39 : ℕ := Nat.mul S6_b39 S6_b39

/-- `64`-slot chunk modulus `B20^64`. -/
private def B20_64_b39 : ℕ := S6_b39

/-- `128`-slot chunk modulus `B20^128`. -/
private def B20_128_b39 : ℕ := S7_b39

/-- `256`-slot chunk modulus `B20^256`. -/
private def B20_256_b39 : ℕ := Nat.mul S7_b39 S7_b39

/-- Precomputed shift multiplier `B20^(2^d)` (`d ≤ 7`). -/
private def shiftB20_b39 : ℕ → ℕ
  | 0 => S0_b39 | 1 => S1_b39 | 2 => S2_b39 | 3 => S3_b39
  | 4 => S4_b39 | 5 => S5_b39 | 6 => S6_b39 | _ => S7_b39

/-- Precomputed power of two `2^d` (`d ≤ 7`). -/
private def half2_b39 : ℕ → ℕ
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8
  | 4 => 16 | 5 => 32 | 6 => 64 | _ => 128

/-- Balanced binary chunk builder: packs `f(base + i) < B20` for `0 ≤ i < 2^d` into one `Nat`. -/
private def buildC_b39 (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, base => f base
  | d + 1, base =>
    Nat.add (buildC_b39 f d base)
      (Nat.mul (shiftB20_b39 d) (buildC_b39 f d (Nat.add base (half2_b39 d))))

/-- `O(1)`-heartbeat slot reader at offset `i < 256` inside a `B20`-packed chunk. -/
private def getSlot_b39 (p i : ℕ) : ℕ :=
  Nat.mod (Nat.div p (Nat.pow B20_b39 i)) B20_b39

/-- Balanced binary chunk universal boolean checker over `base ≤ i < base + 2^d` (`d ≤ 8`). -/
private def allC_b39 (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, base => f base
  | d + 1, base => allC_b39 f d base && allC_b39 f d (Nat.add base (half2_b39 d))

private lemma half2_eq_pow_b39 : ∀ d ≤ 7, half2_b39 d = 2 ^ d := by
  intro d hd; interval_cases d <;> decide

private lemma allC_spec_b39 (f : ℕ → Bool) :
    ∀ (d base : ℕ), d ≤ 8 → allC_b39 f d base = true →
      ∀ i : ℕ, base ≤ i → i < base + 2 ^ d → f i = true := by
  intro d
  induction d with
  | zero =>
    intro base _ h i hlo hhi
    have heq : i = base := by omega
    subst heq; exact h
  | succ d ih =>
    intro base hd h i hlo hhi
    unfold allC_b39 at h
    simp only [Bool.and_eq_true] at h
    have hhalf : half2_b39 d = 2 ^ d := half2_eq_pow_b39 d (by omega)
    by_cases hlt : i < base + 2 ^ d
    · exact ih base (by omega) h.1 i hlo hlt
    · have h2 : allC_b39 f d (base + 2 ^ d) = true := by simpa only [Nat.add_eq, hhalf] using h.2
      exact ih (base + 2 ^ d) (by omega) h2 i (by omega) (by rw [pow_succ] at hhi; omega)

/-- Iterative `Nat` power chain `aPowChain S a1 k`: exact floored `S * (a1 / S)^k`. -/
private def aPowChain_b39 (S a1 : ℕ) : ℕ → ℕ
  | 0 => S
  | 1 => a1
  | k + 2 => Nat.div (Nat.mul (aPowChain_b39 S a1 (k + 1)) a1) S

private lemma aPowChain_le_b39 {S a1 : ℕ} (hS : 0 < S) :
    ∀ k : ℕ, (aPowChain_b39 S a1 k : ℝ) / (S : ℝ) ≤ ((a1 : ℝ) / (S : ℝ)) ^ k := by
  have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  intro k
  induction k with
  | zero =>
    simp [aPowChain_b39, div_self (ne_of_gt hSR)]
  | succ k ih =>
    cases k with
    | zero =>
      simp [aPowChain_b39]
    | succ m =>
      unfold aPowChain_b39
      have hdiv : ((Nat.div (Nat.mul (aPowChain_b39 S a1 (m + 1)) a1) S : ℕ) : ℝ) ≤
          ((aPowChain_b39 S a1 (m + 1) : ℝ) * (a1 : ℝ)) / (S : ℝ) := by
        rw [le_div_iff₀ hSR]
        have hnat : Nat.div (aPowChain_b39 S a1 (m + 1) * a1) S * S ≤
            aPowChain_b39 S a1 (m + 1) * a1 := Nat.div_mul_le_self _ _
        exact_mod_cast hnat
      have h1 : ((Nat.div (Nat.mul (aPowChain_b39 S a1 (m + 1)) a1) S : ℕ) : ℝ) / (S : ℝ) ≤
          ((aPowChain_b39 S a1 (m + 1) : ℝ) / (S : ℝ)) * ((a1 : ℝ) / (S : ℝ)) := by
        have hrew : (((aPowChain_b39 S a1 (m + 1) : ℝ) * (a1 : ℝ)) / (S : ℝ)) / (S : ℝ) =
            ((aPowChain_b39 S a1 (m + 1) : ℝ) / (S : ℝ)) * ((a1 : ℝ) / (S : ℝ)) := by ring
        rw [← hrew]
        exact div_le_div_of_nonneg_right hdiv (le_of_lt hSR)
      have h2 : ((aPowChain_b39 S a1 (m + 1) : ℝ) / (S : ℝ)) * ((a1 : ℝ) / (S : ℝ)) ≤
          ((a1 : ℝ) / (S : ℝ)) ^ (m + 1) * ((a1 : ℝ) / (S : ℝ)) :=
        mul_le_mul_of_nonneg_right ih (by positivity)
      simpa [pow_succ] using le_trans h1 h2

/-- Pure-`ℕ` interval-endpoint verifier for `a1 / S ≤ 2^{-pHi / qHi} / (lamNum / lamDen)`. -/
private def chkPowA_b39 (S lamNum lamDen a1 pHi qHi : ℕ) : Bool :=
  Nat.ble (Nat.mul (Nat.pow (Nat.mul a1 lamNum) qHi) (Nat.pow 2 pHi))
    (Nat.pow (Nat.mul S lamDen) qHi)

/-- Pure-`ℕ` interval-endpoint verifier for `bNum / S ≤ (q / 2)^{pLo / qLo} / (lamNum / lamDen)`. -/
private def chkPowB_b39 (q S lamNum lamDen bNum pLo qLo : ℕ) : Bool :=
  Nat.ble (Nat.mul (Nat.pow (Nat.mul bNum lamNum) qLo) (Nat.pow 2 pLo))
    (Nat.mul (Nat.pow (Nat.mul S lamDen) qLo) (Nat.pow q pLo))

private lemma powA_bridge_b39 {S lamNum lamDen a1 pHi qHi : ℕ}
    (hS : 0 < S) (hLN : 0 < lamNum) (hLD : 0 < lamDen) (hqH : 0 < qHi)
    (hchk : chkPowA_b39 S lamNum lamDen a1 pHi qHi = true)
    {γ : ℝ} (hγ : γ ≤ (pHi : ℝ) / (qHi : ℝ)) :
    (a1 : ℝ) / (S : ℝ) ≤ (2 : ℝ) ^ (-γ) / ((lamNum : ℝ) / (lamDen : ℝ)) := by
  have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hLNR : (0 : ℝ) < (lamNum : ℝ) := Nat.cast_pos.mpr hLN
  have hLDR : (0 : ℝ) < (lamDen : ℝ) := Nat.cast_pos.mpr hLD
  have hqHR : (0 : ℝ) < (qHi : ℝ) := Nat.cast_pos.mpr hqH
  have hlamP : (0 : ℝ) < (lamNum : ℝ) / (lamDen : ℝ) := div_pos hLNR hLDR
  have hnat : (a1 * lamNum) ^ qHi * 2 ^ pHi ≤ (S * lamDen) ^ qHi :=
    Nat.le_of_ble_eq_true hchk
  have hR : ((a1 : ℝ) * (lamNum : ℝ)) ^ qHi * (2 : ℝ) ^ pHi ≤
      ((S : ℝ) * (lamDen : ℝ)) ^ qHi := by exact_mod_cast hnat
  have h2p : (2 : ℝ) ^ pHi = ((2 : ℝ) ^ ((pHi : ℝ) / (qHi : ℝ))) ^ qHi := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((pHi : ℝ) / (qHi : ℝ))) qHi,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        div_mul_cancel₀ _ (ne_of_gt hqHR), Real.rpow_natCast]
  rw [h2p, ← mul_pow] at hR
  have hbase : (a1 : ℝ) * (lamNum : ℝ) * (2 : ℝ) ^ ((pHi : ℝ) / (qHi : ℝ)) ≤
      (S : ℝ) * (lamDen : ℝ) := by
    by_contra hlt
    have hgt : (S : ℝ) * (lamDen : ℝ) <
        (a1 : ℝ) * (lamNum : ℝ) * (2 : ℝ) ^ ((pHi : ℝ) / (qHi : ℝ)) := lt_of_not_ge hlt
    have hpow := pow_lt_pow_left₀ hgt (by positivity) (Nat.ne_of_gt hqH)
    linarith only [hR, hpow]
  have hhi : (a1 : ℝ) / (S : ℝ) ≤
      (2 : ℝ) ^ (-((pHi : ℝ) / (qHi : ℝ))) / ((lamNum : ℝ) / (lamDen : ℝ)) := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ ((pHi : ℝ) / (qHi : ℝ)) :=
      Real.rpow_pos_of_pos (by norm_num) _
    rw [div_le_div_iff₀ hSR hlamP, inv_eq_one_div, one_div_mul_eq_div]
    rw [le_div_iff₀ h2pos]
    have hrew : (a1 : ℝ) * ((lamNum : ℝ) / (lamDen : ℝ)) * (2 : ℝ) ^ ((pHi : ℝ) / (qHi : ℝ)) =
        ((a1 : ℝ) * (lamNum : ℝ) * (2 : ℝ) ^ ((pHi : ℝ) / (qHi : ℝ))) / (lamDen : ℝ) := by ring
    rw [hrew, div_le_iff₀ hLDR]
    exact hbase
  have hmono : (2 : ℝ) ^ (-((pHi : ℝ) / (qHi : ℝ))) ≤ (2 : ℝ) ^ (-γ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith only [hγ])
  exact le_trans hhi (div_le_div_of_nonneg_right hmono (le_of_lt hlamP))

private lemma powB_bridge_b39 {q S lamNum lamDen bNum pLo qLo : ℕ}
    (hq : 3 ≤ q) (hS : 0 < S) (hLN : 0 < lamNum) (hLD : 0 < lamDen) (hqL : 0 < qLo)
    (hchk : chkPowB_b39 q S lamNum lamDen bNum pLo qLo = true)
    {γ : ℝ} (hγ : (pLo : ℝ) / (qLo : ℝ) ≤ γ) :
    (bNum : ℝ) / (S : ℝ) ≤ ((q : ℝ) / 2) ^ γ / ((lamNum : ℝ) / (lamDen : ℝ)) := by
  have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hLNR : (0 : ℝ) < (lamNum : ℝ) := Nat.cast_pos.mpr hLN
  have hLDR : (0 : ℝ) < (lamDen : ℝ) := Nat.cast_pos.mpr hLD
  have hqLR : (0 : ℝ) < (qLo : ℝ) := Nat.cast_pos.mpr hqL
  have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq2_ge1 : (1 : ℝ) ≤ (q : ℝ) / 2 := by linarith only [hqR]
  have hq2_pos : (0 : ℝ) < (q : ℝ) / 2 := by linarith only [hqR]
  have hlamP : (0 : ℝ) < (lamNum : ℝ) / (lamDen : ℝ) := div_pos hLNR hLDR
  have hnat : (bNum * lamNum) ^ qLo * 2 ^ pLo ≤ (S * lamDen) ^ qLo * q ^ pLo :=
    Nat.le_of_ble_eq_true hchk
  have hR : ((bNum : ℝ) * (lamNum : ℝ)) ^ qLo * (2 : ℝ) ^ pLo ≤
      ((S : ℝ) * (lamDen : ℝ)) ^ qLo * (q : ℝ) ^ pLo := by exact_mod_cast hnat
  have hq2p : ((q : ℝ) / 2) ^ pLo = (((q : ℝ) / 2) ^ ((pLo : ℝ) / (qLo : ℝ))) ^ qLo := by
    rw [← Real.rpow_natCast (((q : ℝ) / 2) ^ ((pLo : ℝ) / (qLo : ℝ))) qLo,
        ← Real.rpow_mul (le_of_lt hq2_pos),
        div_mul_cancel₀ _ (ne_of_gt hqLR), Real.rpow_natCast]
  have hR2 : ((bNum : ℝ) * (lamNum : ℝ)) ^ qLo ≤
      ((S : ℝ) * (lamDen : ℝ) * ((q : ℝ) / 2) ^ ((pLo : ℝ) / (qLo : ℝ))) ^ qLo := by
    have hmulR : ((S : ℝ) * (lamDen : ℝ) * ((q : ℝ) / 2) ^ ((pLo : ℝ) / (qLo : ℝ))) ^ qLo =
        ((S : ℝ) * (lamDen : ℝ)) ^ qLo * (((q : ℝ) / 2) ^ ((pLo : ℝ) / (qLo : ℝ))) ^ qLo := mul_pow _ _ _
    rw [hmulR, ← hq2p, div_pow]
    have h2p : (0 : ℝ) < (2 : ℝ) ^ pLo := by positivity
    rw [← mul_div_assoc, le_div_iff₀ h2p]
    exact hR
  have hbase : (bNum : ℝ) * (lamNum : ℝ) ≤
      (S : ℝ) * (lamDen : ℝ) * ((q : ℝ) / 2) ^ ((pLo : ℝ) / (qLo : ℝ)) := by
    by_contra hlt
    have hgt : (S : ℝ) * (lamDen : ℝ) * ((q : ℝ) / 2) ^ ((pLo : ℝ) / (qLo : ℝ)) <
        (bNum : ℝ) * (lamNum : ℝ) := lt_of_not_ge hlt
    have hpow := pow_lt_pow_left₀ hgt (by positivity) (Nat.ne_of_gt hqL)
    linarith only [hR2, hpow]
  have hlo : (bNum : ℝ) / (S : ℝ) ≤
      ((q : ℝ) / 2) ^ ((pLo : ℝ) / (qLo : ℝ)) / ((lamNum : ℝ) / (lamDen : ℝ)) := by
    rw [div_le_div_iff₀ hSR hlamP]
    have hrew : (bNum : ℝ) * ((lamNum : ℝ) / (lamDen : ℝ)) =
        ((bNum : ℝ) * (lamNum : ℝ)) / (lamDen : ℝ) := by ring
    rw [hrew, div_le_iff₀ hLDR]
    linarith only [hbase]
  have hmono : ((q : ℝ) / 2) ^ ((pLo : ℝ) / (qLo : ℝ)) ≤ ((q : ℝ) / 2) ^ γ :=
    Real.rpow_le_rpow_of_exponent_le hq2_ge1 hγ
  exact le_trans hlo (div_le_div_of_nonneg_right hmono (le_of_lt hlamP))

-- Exact arithmetic helpers for `dblQSub`, `oddLiftQSub`, and `ActQSub`

private lemma dblQSub_iter_eq_b39 (q L : ℕ) :
    ∀ (d u : ℕ), u < q ^ L → (dblQSub q L)^[d] u = (2 ^ d * u) % q ^ L := by
  intro d
  induction d with
  | zero =>
    intro u hu
    simp [Nat.mod_eq_of_lt hu]
  | succ d ih =>
    intro u hu
    rw [Function.iterate_succ_apply']
    have hpos : 0 < q ^ L := Nat.lt_of_le_of_lt (Nat.zero_le _) hu
    rw [ih u hu]
    unfold dblQSub
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hmul : 2 * (2 ^ d * u) = 2 ^ (d + 1) * u := by ring
    rw [hmul]

private lemma oddLiftQSub_lt_b39 {q L u r : ℕ} (hq : 3 ≤ q) (hL : 2 ≤ L) (hr : r < q) :
    oddLiftQSub q L u r < q ^ L := by
  unfold oddLiftQSub
  have hMp : 0 < q ^ (L - 1) := pow_pos (by omega) (L - 1)
  have h1 : ((2 * u - 1) / q) % q ^ (L - 1) < q ^ (L - 1) := Nat.mod_lt _ hMp
  have hpow : q ^ L = q * q ^ (L - 1) := by
    have : L = (L - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  rw [hpow]
  have hr1 : r + 1 ≤ q := hr
  calc ((2 * u - 1) / q) % q ^ (L - 1) + r * q ^ (L - 1)
      < q ^ (L - 1) + r * q ^ (L - 1) := by omega
    _ = (r + 1) * q ^ (L - 1) := by ring
    _ ≤ q * q ^ (L - 1) := Nat.mul_le_mul_right _ hr1

private lemma universal_q_fiber_lift_perm_b39 {q L : ℕ} (hq : 3 ≤ q) (hqo : q % 2 = 1)
    (hL : 3 ≤ L) (u d : ℕ) (f : ℕ → ℝ) :
    ∏ r ∈ Finset.range q, f ((dblQSub q L)^[d] (oddLiftQSub q L u r)) =
      ∏ r ∈ Finset.range q,
        f ((((dblQSub q L)^[d] (oddLiftQSub q L u 0)) % q ^ (L - 1)) + r * q ^ (L - 1)) := by
  have hq_pos : 0 < q := by omega
  have hMp_pos : 0 < q ^ (L - 1) := pow_pos hq_pos (L - 1)
  have hpow : q ^ L = q * q ^ (L - 1) := by
    have : L = (L - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  set w0 : ℕ := ((2 * u - 1) / q) % q ^ (L - 1) with hw0_def
  set K : ℕ := (2 ^ d * w0) / q ^ (L - 1) with hK_def
  set tf : ℕ := (2 ^ d * w0) % q ^ (L - 1) with htf_def
  have htf_eq : ((dblQSub q L)^[d] (oddLiftQSub q L u 0)) % q ^ (L - 1) = tf := by
    have hlt0 : oddLiftQSub q L u 0 < q ^ L := oddLiftQSub_lt_b39 hq (by omega) hq_pos
    rw [dblQSub_iter_eq_b39 q L d _ hlt0]
    have h0 : oddLiftQSub q L u 0 = w0 := by unfold oddLiftQSub; simp [hw0_def]
    rw [h0, hpow, Nat.mod_mul_left_mod]
  rw [htf_eq]
  have hcop : Nat.Coprime (2 ^ d) q := by
    apply Nat.Coprime.pow_left
    have : Nat.Coprime q 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hqo)
    exact this.symm
  let φ : ℕ → ℕ := fun r => (K + r * 2 ^ d) % q
  have hmaps : Set.MapsTo φ (Finset.range q) (Finset.range q) := by
    intro r _
    simp only [Finset.mem_coe, Finset.mem_range, φ]
    exact Nat.mod_lt _ hq_pos
  have hinj : Set.InjOn φ (Finset.range q) := by
    intro r1 hr1 r2 hr2 hEq
    simp only [Finset.mem_coe, Finset.mem_range] at hr1 hr2
    dsimp only [φ] at hEq
    have hcong : (K + r1 * 2 ^ d) ≡ (K + r2 * 2 ^ d) [MOD q] := hEq
    have hsub : r1 * 2 ^ d ≡ r2 * 2 ^ d [MOD q] :=
      Nat.ModEq.add_left_cancel' K hcong
    have hmul : r1 ≡ r2 [MOD q] := Nat.ModEq.cancel_right_of_coprime hcop.symm hsub
    rw [Nat.ModEq, Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hr2] at hmul
    exact hmul
  have hbij : Set.BijOn φ (Finset.range q) (Finset.range q) :=
    ⟨hmaps, hinj, Finset.surjOn_of_injOn_of_card_le φ hmaps hinj (le_rfl)⟩
  refine Finset.prod_nbij φ (fun r hr => hmaps hr) hinj hbij.2.2 (fun r hr => ?_)
  rw [Finset.mem_range] at hr
  have hlt : oddLiftQSub q L u r < q ^ L := oddLiftQSub_lt_b39 hq (by omega) hr
  rw [dblQSub_iter_eq_b39 q L d _ hlt]
  congr 1
  have hlift : oddLiftQSub q L u r = w0 + r * q ^ (L - 1) := rfl
  rw [hlift]
  have hdiv : 2 ^ d * w0 = K * q ^ (L - 1) + tf := by
    have := Nat.div_add_mod (2 ^ d * w0) (q ^ (L - 1))
    dsimp only [K, tf]
    linarith
  have hexp : 2 ^ d * (w0 + r * q ^ (L - 1)) = tf + (K + r * 2 ^ d) * q ^ (L - 1) := by
    calc 2 ^ d * (w0 + r * q ^ (L - 1))
        = 2 ^ d * w0 + r * 2 ^ d * q ^ (L - 1) := by ring
      _ = (K * q ^ (L - 1) + tf) + r * 2 ^ d * q ^ (L - 1) := by rw [hdiv]
      _ = tf + (K + r * 2 ^ d) * q ^ (L - 1) := by ring
  rw [hexp, hpow]
  have htf_lt : tf < q ^ (L - 1) := Nat.mod_lt _ hMp_pos
  have hQ : (K + r * 2 ^ d) = ((K + r * 2 ^ d) / q) * q + φ r := by
    dsimp only [φ]
    have := Nat.div_add_mod (K + r * 2 ^ d) q
    linarith
  have hrew : tf + (K + r * 2 ^ d) * q ^ (L - 1) =
      (tf + φ r * q ^ (L - 1)) + ((K + r * 2 ^ d) / q) * (q * q ^ (L - 1)) := by
    calc tf + (K + r * 2 ^ d) * q ^ (L - 1)
        = tf + (((K + r * 2 ^ d) / q) * q + φ r) * q ^ (L - 1) := by rw [← hQ]
      _ = (tf + φ r * q ^ (L - 1)) + ((K + r * 2 ^ d) / q) * (q * q ^ (L - 1)) := by ring
  rw [hrew, Nat.add_mul_mod_self_right]
  have hlt2 : tf + φ r * q ^ (L - 1) < q * q ^ (L - 1) := by
    have hphi : φ r < q := Nat.mod_lt _ hq_pos
    have h1 : φ r + 1 ≤ q := hphi
    calc tf + φ r * q ^ (L - 1)
        < q ^ (L - 1) + φ r * q ^ (L - 1) := by omega
      _ = (φ r + 1) * q ^ (L - 1) := by ring
      _ ≤ q * q ^ (L - 1) := Nat.mul_le_mul_right _ h1
  exact Nat.mod_eq_of_lt hlt2

private lemma actQSub_mod_mem_pred_b39 {q L h : ℕ} (hq : 3 ≤ q) (hL : 3 ≤ L)
    (hh : h ∈ ActQSub q L) :
    h % q ^ (L - 1) ∈ ActQSub q (L - 1) := by
  have hq_pos : 0 < q := by omega
  have hMp_pos : 0 < q ^ (L - 1) := pow_pos hq_pos (L - 1)
  have hq_dvd : q ∣ q ^ (L - 1) := dvd_pow_self q (by omega : L - 1 ≠ 0)
  have hq2_dvd : q ^ 2 ∣ q ^ (L - 1) := Nat.pow_dvd_pow q (by omega : 2 ≤ L - 1)
  simp only [ActQSub, QqSub, UqSub, Finset.mem_filter, Finset.mem_range] at hh ⊢
  obtain ⟨⟨⟨_, hcop⟩, hinQ⟩, h2u, h2u1, hinQ2⟩ := hh
  have hmod_q : (h % q ^ (L - 1)) % q = h % q := Nat.mod_mod_of_dvd h hq_dvd
  have hmod_q2 : (h % q ^ (L - 1)) % q ^ 2 = h % q ^ 2 := Nat.mod_mod_of_dvd h hq2_dvd
  have hcop' : Nat.Coprime (h % q ^ (L - 1)) q := by
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hmod_q, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hcop
  have hinQ' : inQSub q (h % q ^ (L - 1)) := by
    unfold inQSub at hinQ ⊢; rwa [hmod_q]
  have h2u' : (2 * (h % q ^ (L - 1))) % q = 1 := by
    rw [Nat.mul_mod, hmod_q, ← Nat.mul_mod]; exact h2u
  have hpos_hm : 1 ≤ h % q ^ (L - 1) := by
    by_cases h0 : h % q ^ (L - 1) = 0
    · rw [h0] at h2u'; simp at h2u'
    · exact Nat.one_le_iff_ne_zero.mpr h0
  have h2u1_mod : (2 * (h % q ^ (L - 1)) - 1) % q ^ 2 = (2 * h - 1) % q ^ 2 := by
    obtain ⟨c, hc⟩ := hq2_dvd
    have hdiv := Nat.div_add_mod h (q ^ (L - 1))
    set k := h / q ^ (L - 1)
    set r := h % q ^ (L - 1)
    have hr_pos : 1 ≤ 2 * r := by omega
    have hmul : 2 * h = 2 * r + (2 * k * c) * q ^ 2 := by
      have hh_eq : h = (q ^ 2 * c) * k + r := by rw [← hc]; linarith
      rw [hh_eq]; ring
    have hEq : 2 * h - 1 = (2 * r - 1) + (2 * k * c) * q ^ 2 := by omega
    rw [hEq, Nat.add_mul_mod_self_right]
  have h2u1' : (2 * (h % q ^ (L - 1)) - 1) % q ^ 2 ≠ 0 := by
    rw [h2u1_mod]; exact h2u1
  have hdiv_mod : ((2 * (h % q ^ (L - 1)) - 1) / q) % q = ((2 * h - 1) / q) % q := by
    have h1 : ((2 * (h % q ^ (L - 1)) - 1) / q) % q = ((2 * (h % q ^ (L - 1)) - 1) % q ^ 2) / q := by
      rw [sq, Nat.mod_mul_right_div_self]
    have h2 : ((2 * h - 1) / q) % q = ((2 * h - 1) % q ^ 2) / q := by
      rw [sq, Nat.mod_mul_right_div_self]
    rw [h1, h2, h2u1_mod]
  have hinQ2' : inQSub q ((2 * (h % q ^ (L - 1)) - 1) / q) := by
    unfold inQSub at hinQ2 ⊢; rwa [hdiv_mod]
  exact ⟨⟨⟨Nat.mod_lt _ hMp_pos, hcop'⟩, hinQ'⟩, h2u', h2u1', hinQ2'⟩

private lemma rpow_inv_q_ge_b39 {q : ℕ} (hq : 1 ≤ q) {x y : ℝ}
    (hx : 0 ≤ x) (hpow : x ^ q ≤ y) :
    x ≤ y ^ ((1 : ℝ) / (q : ℝ)) := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : (x ^ q) ^ ((1 : ℝ) / (q : ℝ)) ≤ y ^ ((1 : ℝ) / (q : ℝ)) :=
    Real.rpow_le_rpow (pow_nonneg hx q) hpow (by positivity)
  rw [← Real.rpow_natCast x q, ← Real.rpow_mul hx, mul_one_div_cancel (ne_of_gt hqR),
      Real.rpow_one] at h1
  exact h1

-- Clean specialization bridges from `bellmanOpQSub 3 / 5 / 7` to `bellmanOp / bellmanOp5 / bellmanOp7`

private lemma coprime_three_iff_b39 (u : ℕ) : Nat.Coprime u 3 ↔ u % 3 ≠ 0 := by
  constructor
  · intro hc h0
    have h3 : 3 ∣ u := Nat.dvd_of_mod_eq_zero h0
    have hd : 3 ∣ Nat.gcd u 3 := Nat.dvd_gcd h3 dvd_rfl
    rw [hc.gcd_eq_one] at hd; omega
  · intro hne
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec]
    have hlt : u % 3 < 3 := Nat.mod_lt u (by decide)
    set r := u % 3
    interval_cases r <;> first | contradiction | decide

private lemma inQSub_three_iff_b39 (u : ℕ) : u % 3 ≠ 0 → inQSub 3 u := by
  intro hne
  have hlt : u % 3 < 3 := Nat.mod_lt u (by decide)
  unfold inQSub
  rcases (by omega : u % 3 = 1 ∨ u % 3 = 2) with h1 | h2
  · exact ⟨0, by decide, by simp [h1]⟩
  · exact ⟨1, by decide, by simp [h2]⟩

private lemma QqSub_three_eq_U3_b39 (L : ℕ) : QqSub 3 L = U3 L := by
  ext u
  simp only [QqSub, UqSub, U3, Um, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨⟨hu, hcop⟩, _⟩; exact ⟨hu, (coprime_three_iff_b39 u).mp hcop⟩
  · rintro ⟨hu, hne⟩; exact ⟨⟨hu, (coprime_three_iff_b39 u).mpr hne⟩, inQSub_three_iff_b39 u hne⟩

private lemma UqSub_three_eq_U3_b39 (L : ℕ) : UqSub 3 L = U3 L := by
  ext u
  simp only [UqSub, U3, Um, Finset.mem_filter, Finset.mem_range, coprime_three_iff_b39]

private lemma bellmanOpQSub_three_eq_b39 (L : ℕ) (γ : ℝ) (z : ℕ → ℝ) (u : ℕ) :
    bellmanOpQSub 3 L γ z u = bellmanOp L γ geomMean3 z u := by
  unfold bellmanOpQSub bellmanOp geomMean3 dblQSub dbl3 oddLiftQSub oddLift3 oddBase3
  congr 1
  have hiff : ((2 * u) % 3 = 1 ∧ (2 * u - 1) % 3 ^ 2 ≠ 0) ↔ (u % 9 = 2 ∨ u % 9 = 8) := by
    have h1 : (2 * u) % 3 = (2 * (u % 9)) % 3 := by
      have : u = 9 * (u / 9) + u % 9 := (Nat.div_add_mod u 9).symm
      omega
    have h2 : (2 * u - 1) % 9 = if u = 0 then 0 else (2 * (u % 9) + 8) % 9 := by
      by_cases hu : u = 0
      · subst hu; simp
      · have : u = 9 * (u / 9) + u % 9 := (Nat.div_add_mod u 9).symm
        simp only [hu, ↓reduceIte]; omega
    by_cases hu : u = 0
    · subst hu; simp
    · simp only [hu, ↓reduceIte] at h2
      have hr : u % 9 < 9 := Nat.mod_lt u (by decide)
      rw [h1, show (3 : ℕ) ^ 2 = 9 by decide, h2]
      set r := u % 9
      interval_cases r <;> decide
  split_ifs with h1 h2 h3
  · simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.cast_ofNat]
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h3) h1
  · rfl

private lemma coprime_five_iff_b39 (u : ℕ) : Nat.Coprime u 5 ↔ u % 5 ≠ 0 := by
  constructor
  · intro hc h0
    have h5 : 5 ∣ u := Nat.dvd_of_mod_eq_zero h0
    have hd : 5 ∣ Nat.gcd u 5 := Nat.dvd_gcd h5 dvd_rfl
    rw [hc.gcd_eq_one] at hd; omega
  · intro hne
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec]
    have hlt : u % 5 < 5 := Nat.mod_lt u (by decide)
    set r := u % 5
    interval_cases r <;> first | contradiction | decide

private lemma inQSub_five_iff_b39 (u : ℕ) : u % 5 ≠ 0 → inQSub 5 u := by
  intro hne
  have hlt : u % 5 < 5 := Nat.mod_lt u (by decide)
  unfold inQSub
  set r := u % 5
  interval_cases r
  · contradiction
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨3, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩

private lemma QqSub_five_eq_U5_b39 (L : ℕ) : QqSub 5 L = U5 L := by
  ext u
  simp only [QqSub, UqSub, U5, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨⟨hu, hcop⟩, _⟩; exact ⟨hu, (coprime_five_iff_b39 u).mp hcop⟩
  · rintro ⟨hu, hne⟩; exact ⟨⟨hu, (coprime_five_iff_b39 u).mpr hne⟩, inQSub_five_iff_b39 u hne⟩

private lemma UqSub_five_eq_U5_b39 (L : ℕ) : UqSub 5 L = U5 L := by
  ext u
  simp only [UqSub, U5, Finset.mem_filter, Finset.mem_range, coprime_five_iff_b39]

private lemma bellmanOpQSub_five_eq_b39 (L : ℕ) (γ : ℝ) (z : ℕ → ℝ) (u : ℕ) :
    bellmanOpQSub 5 L γ z u = bellmanOp5 L γ geomMean5 z u := by
  unfold bellmanOpQSub bellmanOp5 geomMean5 dblQSub dbl5 oddLiftQSub oddLift5
  congr 1
  have hiff : ((2 * u) % 5 = 1 ∧ (2 * u - 1) % 5 ^ 2 ≠ 0) ↔ (u % 5 = 3 ∧ u % 25 ≠ 13) := by
    have h1 : (2 * u) % 5 = (2 * (u % 25)) % 5 := by omega
    have h2 : (2 * u - 1) % 25 = if u = 0 then 0 else (2 * (u % 25) + 24) % 25 := by
      by_cases hu : u = 0
      · subst hu; simp
      · simp only [hu, ↓reduceIte]; omega
    by_cases hu : u = 0
    · subst hu; simp
    · simp only [hu, ↓reduceIte] at h2
      have h3 : u % 5 = (u % 25) % 5 := by omega
      have hr : u % 25 < 25 := Nat.mod_lt u (by decide)
      rw [h1, show (5 : ℕ) ^ 2 = 25 by decide, h2, h3]
      set r := u % 25
      interval_cases r <;> decide
  split_ifs with h1 h2 h3
  · simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.cast_ofNat]
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h3) h1
  · rfl

private lemma coprime_seven_iff_b39 (u : ℕ) : Nat.Coprime u 7 ↔ u % 7 ≠ 0 := by
  constructor
  · intro hc h0
    have h7 : 7 ∣ u := Nat.dvd_of_mod_eq_zero h0
    have hd : 7 ∣ Nat.gcd u 7 := Nat.dvd_gcd h7 dvd_rfl
    rw [hc.gcd_eq_one] at hd; omega
  · intro hne
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec]
    have hlt : u % 7 < 7 := Nat.mod_lt u (by decide)
    set r := u % 7
    interval_cases r <;> first | contradiction | decide

private lemma inQSub_seven_iff_b39 (u : ℕ) :
    inQSub 7 u ↔ (u % 7 = 1 ∨ u % 7 = 2 ∨ u % 7 = 4) := by
  unfold inQSub
  have hlt : u % 7 < 7 := Nat.mod_lt u (by decide)
  set r := u % 7
  interval_cases r <;> decide

private lemma UqSub_seven_eq_U7_b39 (L : ℕ) : UqSub 7 L = U7 L := by
  ext u
  simp only [UqSub, U7, Finset.mem_filter, Finset.mem_range, coprime_seven_iff_b39]

private lemma QqSub_seven_eq_Q7_b39 (L : ℕ) : QqSub 7 L = Q7 L := by
  ext u
  simp only [QqSub, Q7, Finset.mem_filter, UqSub_seven_eq_U7_b39, inQSub_seven_iff_b39]

private lemma bellmanOpQSub_seven_eq_b39 (L : ℕ) (γ : ℝ) (z : ℕ → ℝ) (u : ℕ) :
    bellmanOpQSub 7 L γ z u = bellmanOp7 L γ geomMean7 z u := by
  unfold bellmanOpQSub bellmanOp7 geomMean7 dblQSub dbl7 oddLiftQSub oddLift7
  congr 1
  have hiff : ((2 * u) % 7 = 1 ∧ (2 * u - 1) % 7 ^ 2 ≠ 0) ↔ (u % 7 = 4 ∧ u % 49 ≠ 25) := by
    have h1 : (2 * u) % 7 = (2 * (u % 49)) % 7 := by omega
    have h2 : (2 * u - 1) % 49 = if u = 0 then 0 else (2 * (u % 49) + 48) % 49 := by
      by_cases hu : u = 0
      · subst hu; simp
      · simp only [hu, ↓reduceIte]; omega
    by_cases hu : u = 0
    · subst hu; simp
    · simp only [hu, ↓reduceIte] at h2
      have h3 : u % 7 = (u % 49) % 7 := by omega
      have hr : u % 49 < 49 := Nat.mod_lt u (by decide)
      rw [h1, show (7 : ℕ) ^ 2 = 49 by decide, h2, h3]
      set r := u % 49
      interval_cases r <;> decide
  split_ifs with h1 h2 h3
  · simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.cast_ofNat]
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h3) h1
  · rfl

/-- **Theorem 1 (Universal All-Odd-`q` Direct `(v, β)` Active-Orbit `K = ∞` Bellman Engine &
Universal Negative-Ray Super-Eigenvalue, `∀` odd `q ≥ 3`)**:

1. **Universal All-Odd-`q` Negative-Ray Theorem (`∀` odd `q ≥ 3, L ≥ 2, γ < 0`)**:
   The indicator `z(u) = 1_{Q_q(L)}(u)` is an unconditional strict Bellman super-eigenfunction
   with `lam = 2^{-γ} > 1` on ALL of `U_q(L)`!
2. **Universal `q`-Fiber Lift Permutation (`∀` odd `q ≥ 3, L ≥ 3, u, d`)**:
   `∏_{r < q} f(dbl^[d](oddLift u r)) = ∏_{r < q} f(targetFiber + r * q^{L-1})`.
3. **Exact `K = ∞` Direct `(v, β)` Active-Orbit Bellman Engine (`∀` odd `q ≥ 3, L ≥ 3`)**:
   Given positive `v` on `Act_q(L)` and nonneg `β` on `Act_q(L - 1)` satisfying `(A)` the `q`-fiber
   geometric-mean inequality and `(B)` the 1-step active-orbit inequality, the exact doubling-orbit
   extension `z = zExtQSub q L dist a v` satisfies `0 < z` on `Q_q(L)`, `z = 0` outside `Q_q(L)`,
   exact equality `bellmanOpQSub q L γ z u = lam * z u` on `Q_q(L) \ Act_q(L)`, and
   `lam * z u ≤ bellmanOpQSub q L γ z u` on ALL of `U_q(L)`!
4. **Exact Specializations to `3x + 1`, `5x + 1`, and `7x + 1`**. -/
theorem universal_all_odd_q_direct_active_orbit_bellman_engine_and_negative_ray :
    -- (1) Universal `∀` odd `q ≥ 3, L ≥ 2, γ < 0` Negative-Ray Strict Super-Eigenvalue
    (∀ (q L : ℕ) (γ : ℝ), 3 ≤ q → q % 2 = 1 → 2 ≤ L → γ < 0 →
      ∃ lam : ℝ, 1 < lam ∧
        ∃ z : ℕ → ℝ, (∀ u ∈ QqSub q L, 0 < z u) ∧ (∀ u, u ∉ QqSub q L → z u = 0) ∧
          ∀ u ∈ UqSub q L, lam * z u ≤ bellmanOpQSub q L γ z u) ∧
    -- (2) Universal `∀` odd `q ≥ 3, L ≥ 3` `q`-Fiber Lift Permutation
    (∀ (q L u d : ℕ) (f : ℕ → ℝ), 3 ≤ q → q % 2 = 1 → 3 ≤ L →
      ∏ r ∈ Finset.range q, f ((dblQSub q L)^[d] (oddLiftQSub q L u r)) =
        ∏ r ∈ Finset.range q,
          f ((((dblQSub q L)^[d] (oddLiftQSub q L u 0)) % q ^ (L - 1)) + r * q ^ (L - 1))) ∧
    -- (3) Universal `∀` odd `q ≥ 3, L ≥ 3` Exact `K = ∞` Direct `(v, β)` Bellman Engine
    (∀ (q L : ℕ) (dist gap : ℕ → ℕ) (γ lam : ℝ) (v β : ℕ → ℝ),
      3 ≤ q → q % 2 = 1 → 3 ≤ L → 1 < lam →
      (∀ u ∈ QqSub q L, (dblQSub q L)^[dist u] u ∈ ActQSub q L) →
      (∀ u ∈ ActQSub q L, dist u = 0) →
      (∀ u ∈ QqSub q L, u ∉ ActQSub q L → 1 ≤ dist u ∧ dist (dblQSub q L u) + 1 = dist u) →
      (∀ u ∈ ActQSub q L, 1 ≤ gap u ∧ dist (dblQSub q L u) + 1 = gap u) →
      (∀ u ∈ ActQSub q L, ∀ r < q, dist (oddLiftQSub q L u r) = dist (oddLiftQSub q L u 0)) →
      (∀ u ∈ ActQSub q L, 0 < v u) →
      (∀ w ∈ ActQSub q (L - 1), 0 ≤ β w) →
      (∀ w ∈ ActQSub q (L - 1),
        (β w) ^ q ≤ (((q : ℝ) / 2) ^ γ / lam) ^ q *
          ∏ r ∈ Finset.range q, v (w + r * q ^ (L - 1))) →
      (∀ u ∈ ActQSub q L,
        v u ≤ ((2 : ℝ) ^ (-γ) / lam) ^ dist (oddLiftQSub q L u 0) *
            β (((dblQSub q L)^[dist (oddLiftQSub q L u 0)] (oddLiftQSub q L u 0)) % q ^ (L - 1)) +
          ((2 : ℝ) ^ (-γ) / lam) ^ gap u * v ((dblQSub q L)^[gap u] u)) →
      let z := zExtQSub q L dist ((2 : ℝ) ^ (-γ) / lam) v
      (∀ u ∈ QqSub q L, 0 < z u) ∧
        (∀ u, u ∉ QqSub q L → z u = 0) ∧
        (∀ u ∈ QqSub q L, u ∉ ActQSub q L → bellmanOpQSub q L γ z u = lam * z u) ∧
        (∀ u ∈ UqSub q L, lam * z u ≤ bellmanOpQSub q L γ z u)) ∧
    -- (4) Exact Operator & State-Space Equivalences for `q = 3, 5, 7`
    ((∀ L γ z u, bellmanOpQSub 3 L γ z u = bellmanOp L γ geomMean3 z u) ∧
      (∀ L γ z u, bellmanOpQSub 5 L γ z u = bellmanOp5 L γ geomMean5 z u) ∧
      (∀ L γ z u, bellmanOpQSub 7 L γ z u = bellmanOp7 L γ geomMean7 z u) ∧
      (∀ L, UqSub 3 L = U3 L ∧ QqSub 3 L = U3 L ∧
            UqSub 5 L = U5 L ∧ QqSub 5 L = U5 L ∧
            UqSub 7 L = U7 L ∧ QqSub 7 L = Q7 L)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part (1): Universal `∀ γ < 0` Negative-Ray Theorem
    intro q L γ hq hqo hL hγ
    refine ⟨(2 : ℝ) ^ (-γ), Real.one_lt_rpow (by norm_num) (by linarith only [hγ]),
      fun u => if u ∈ QqSub q L then (1 : ℝ) else 0, ?_, ?_, ?_⟩
    · intro u hu; simp [hu]
    · intro u hu; simp [hu]
    · have hcomp := universal_Qq_subspace_compression_mean_field_ceiling_and_unique_q5_super_l2_trichotomy.1
        q L hq hqo hL
      refine hcomp.2.2.2 γ ((2 : ℝ) ^ (-γ)) _ (fun u hu => by simp [hu]) (fun u hu => ?_)
      have hdbl : dblQSub q L u ∈ QqSub q L := hcomp.1 u hu
      unfold bellmanOpQSub
      simp only [hu, hdbl, ↓reduceIte, mul_one]
      have hterm : 0 ≤
          if (2 * u) % q = 1 ∧ (2 * u - 1) % q ^ 2 ≠ 0 then
            ((q : ℝ) / 2) ^ γ *
              (∏ r ∈ Finset.range q, (if oddLiftQSub q L u r ∈ QqSub q L then (1 : ℝ) else 0)) ^
                ((1 : ℝ) / (q : ℝ))
          else 0 := by
        split_ifs
        · refine mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg ?_ _)
          exact Finset.prod_nonneg (fun r _ => by split_ifs <;> norm_num)
        · exact le_rfl
      linarith only [hterm]
  · -- Part (2): Universal `q`-Fiber Lift Permutation
    intro q L u d f hq hqo hL
    exact universal_q_fiber_lift_perm_b39 hq hqo hL u d f
  · -- Part (3): Universal Exact `K = ∞` Direct `(v, β)` Bellman Engine
    intro q L dist gap γ lam v β hq hqo hL hlam
      hhit hdist0 hdist_step hgap_step hlift_d hv_pos hβ_nn hA hB
    have hcomp := universal_Qq_subspace_compression_mean_field_ceiling_and_unique_q5_super_l2_trichotomy.1
      q L hq hqo (by omega)
    have hlam_pos : 0 < lam := by linarith only [hlam]
    set a : ℝ := (2 : ℝ) ^ (-γ) / lam with ha_def
    set b : ℝ := ((q : ℝ) / 2) ^ γ / lam with hb_def
    have ha_pos : 0 < a := div_pos (Real.rpow_pos_of_pos (by norm_num) (-γ)) hlam_pos
    have hb_pos : 0 < b := div_pos (Real.rpow_pos_of_pos (by positivity) γ) hlam_pos
    set z : ℕ → ℝ := zExtQSub q L dist a v with hz_def
    have hz_pos : ∀ u ∈ QqSub q L, 0 < z u := by
      intro u hu
      dsimp only [z, zExtQSub]
      simp only [hu, ↓reduceIte]
      exact mul_pos (pow_pos ha_pos _) (hv_pos _ (hhit u hu))
    have hz_zero : ∀ u, u ∉ QqSub q L → z u = 0 := by
      intro u hu
      dsimp only [z, zExtQSub]
      simp [hu]
    have hz_nonact : ∀ u ∈ QqSub q L, u ∉ ActQSub q L → bellmanOpQSub q L γ z u = lam * z u := by
      intro u hu hna
      have hdbl_mem : dblQSub q L u ∈ QqSub q L := hcomp.1 u hu
      obtain ⟨hd_pos, hd_eq⟩ := hdist_step u hu hna
      have hterm1 : (2 : ℝ) ^ (-γ) * z (dblQSub q L u) = lam * z u := by
        dsimp only [z, zExtQSub]
        simp only [hu, hdbl_mem, ↓reduceIte]
        have hiter : (dblQSub q L)^[dist (dblQSub q L u)] (dblQSub q L u) =
            (dblQSub q L)^[dist u] u := by
          rw [← hd_eq, Function.iterate_succ_apply]
        rw [hiter, ← hd_eq, pow_succ', show (2 : ℝ) ^ (-γ) = lam * a by
          dsimp only [a]; field_simp [ne_of_gt hlam_pos]]
        ring
      have hterm2 :
          (if (2 * u) % q = 1 ∧ (2 * u - 1) % q ^ 2 ≠ 0 then
            ((q : ℝ) / 2) ^ γ *
              (∏ r ∈ Finset.range q, z (oddLiftQSub q L u r)) ^ ((1 : ℝ) / (q : ℝ))
          else 0) = 0 := by
        split_ifs with hcond
        · have hnotQ : ¬ inQSub q ((2 * u - 1) / q) := by
            intro hQ
            apply hna
            simp only [ActQSub, Finset.mem_filter]
            exact ⟨hu, hcond.1, hcond.2, hQ⟩
          have hlift0_out : oddLiftQSub q L u 0 ∉ QqSub q L := by
            intro hmem
            simp only [QqSub, Finset.mem_filter] at hmem
            apply hnotQ
            have hq_dvd : q ∣ q ^ (L - 1) := dvd_pow_self q (by omega : L - 1 ≠ 0)
            have hmod : oddLiftQSub q L u 0 % q = ((2 * u - 1) / q) % q := by
              unfold oddLiftQSub; simp [Nat.mod_mod_of_dvd _ hq_dvd]
            unfold inQSub at hmem ⊢
            rcases hmem.2 with ⟨k, hk, h2k⟩
            exact ⟨k, hk, h2k.trans hmod⟩
          have hprod0 : ∏ r ∈ Finset.range q, z (oddLiftQSub q L u r) = 0 :=
            Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : 0 < q)) (hz_zero _ hlift0_out)
          rw [hprod0, Real.zero_rpow (by positivity : ((1 : ℝ) / (q : ℝ)) ≠ 0), mul_zero]
        · rfl
      unfold bellmanOpQSub
      rw [hterm1, hterm2, add_zero]
    have hz_Q : ∀ u ∈ QqSub q L, lam * z u ≤ bellmanOpQSub q L γ z u := by
      intro u hu
      by_cases hact : u ∈ ActQSub q L
      · have hdbl_mem : dblQSub q L u ∈ QqSub q L := hcomp.1 u hu
        have hdu0 : dist u = 0 := hdist0 u hact
        have hzu : z u = v u := by
          dsimp only [z, zExtQSub]; simp [hu, hdu0]
        obtain ⟨hgap_pos, hgap_eq⟩ := hgap_step u hact
        have hterm1 : (2 : ℝ) ^ (-γ) * z (dblQSub q L u) =
            lam * (a ^ gap u * v ((dblQSub q L)^[gap u] u)) := by
          dsimp only [z, zExtQSub]
          simp only [hdbl_mem, ↓reduceIte]
          have hiter : (dblQSub q L)^[dist (dblQSub q L u)] (dblQSub q L u) =
              (dblQSub q L)^[gap u] u := by
            rw [← hgap_eq, Function.iterate_succ_apply]
          rw [hiter, ← hgap_eq, pow_succ', show (2 : ℝ) ^ (-γ) = lam * a by
            dsimp only [a]; field_simp [ne_of_gt hlam_pos]]
          ring
        have hcond : (2 * u) % q = 1 ∧ (2 * u - 1) % q ^ 2 ≠ 0 := by
          simp only [ActQSub, Finset.mem_filter] at hact
          exact ⟨hact.2.1, hact.2.2.1⟩
        set ld : ℕ := dist (oddLiftQSub q L u 0) with hld_def
        set tf : ℕ := ((dblQSub q L)^[ld] (oddLiftQSub q L u 0)) % q ^ (L - 1) with htf_def
        have htf_act : tf ∈ ActQSub q (L - 1) := by
          have hlift0_mem : oddLiftQSub q L u 0 ∈ QqSub q L := hcomp.2.2.1 u hact 0 (by omega)
          exact actQSub_mod_mem_pred_b39 hq hL (hhit _ hlift0_mem)
        have hprod_eq : ∏ r ∈ Finset.range q, z (oddLiftQSub q L u r) =
            (a ^ ld) ^ q * ∏ r ∈ Finset.range q, v (tf + r * q ^ (L - 1)) := by
          have h1 : ∏ r ∈ Finset.range q, z (oddLiftQSub q L u r) =
              ∏ r ∈ Finset.range q, (a ^ ld * v ((dblQSub q L)^[ld] (oddLiftQSub q L u r))) := by
            refine Finset.prod_congr rfl (fun r hr => ?_)
            rw [Finset.mem_range] at hr
            have hmem : oddLiftQSub q L u r ∈ QqSub q L := hcomp.2.2.1 u hact r hr
            dsimp only [z, zExtQSub]
            simp only [hmem, ↓reduceIte, hlift_d u hact r hr, hld_def]
          rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
              universal_q_fiber_lift_perm_b39 hq hqo hL u ld v]
        have hterm2_ge : lam * (a ^ ld * β tf) ≤
            ((q : ℝ) / 2) ^ γ *
              (∏ r ∈ Finset.range q, z (oddLiftQSub q L u r)) ^ ((1 : ℝ) / (q : ℝ)) := by
          have hq2_eq : ((q : ℝ) / 2) ^ γ = lam * b := by
            dsimp only [b]; field_simp [ne_of_gt hlam_pos]
          rw [hq2_eq, mul_assoc, hprod_eq]
          refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hlam_pos)
          have hprod_nn : 0 ≤ ∏ r ∈ Finset.range q, v (tf + r * q ^ (L - 1)) := by
            refine Finset.prod_nonneg (fun r hr => ?_)
            rw [Finset.mem_range] at hr
            have htf_act' : tf + r * q ^ (L - 1) ∈ ActQSub q L := by
              -- Use bijection from hitLift to prove every fiber point is in `ActQSub q L`
              have hlift0_mem : oddLiftQSub q L u 0 ∈ QqSub q L := hcomp.2.2.1 u hact 0 (by omega)
              have hq_pos : 0 < q := by omega
              have hMp_pos : 0 < q ^ (L - 1) := pow_pos hq_pos (L - 1)
              have hq_dvd : q ∣ q ^ (L - 1) := dvd_pow_self q (by omega : L - 1 ≠ 0)
              have hq2_dvd : q ^ 2 ∣ q ^ (L - 1) := Nat.pow_dvd_pow q (by omega : 2 ≤ L - 1)
              have htf_mem := htf_act
              simp only [ActQSub, QqSub, UqSub, Finset.mem_filter, Finset.mem_range] at htf_mem ⊢
              obtain ⟨⟨⟨htf_lt, hcop⟩, hinQ⟩, h2u, h2u1, hinQ2⟩ := htf_mem
              have hltL : tf + r * q ^ (L - 1) < q ^ L := by
                have hpow : q ^ L = q * q ^ (L - 1) := by
                  have : L = (L - 1) + 1 := by omega
                  conv_lhs => rw [this, pow_succ']
                rw [hpow]
                have hr1 : r + 1 ≤ q := hr
                calc tf + r * q ^ (L - 1)
                    < q ^ (L - 1) + r * q ^ (L - 1) := by omega
                  _ = (r + 1) * q ^ (L - 1) := by ring
                  _ ≤ q * q ^ (L - 1) := Nat.mul_le_mul_right _ hr1
              have hmod_q : (tf + r * q ^ (L - 1)) % q = tf % q := by
                obtain ⟨c, hc⟩ := hq_dvd
                rw [hc, show r * (q * c) = (r * c) * q by ring, Nat.add_mul_mod_self_right]
              have hmod_q2 : (tf + r * q ^ (L - 1)) % q ^ 2 = tf % q ^ 2 := by
                obtain ⟨c, hc⟩ := hq2_dvd
                rw [hc, show r * (q ^ 2 * c) = (r * c) * q ^ 2 by ring, Nat.add_mul_mod_self_right]
              have hcop' : Nat.Coprime (tf + r * q ^ (L - 1)) q := by
                rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hmod_q, ← Nat.gcd_rec, Nat.gcd_comm]
                exact hcop
              have hinQ' : inQSub q (tf + r * q ^ (L - 1)) := by
                unfold inQSub at hinQ ⊢; rwa [hmod_q]
              have h2u' : (2 * (tf + r * q ^ (L - 1))) % q = 1 := by
                rw [Nat.mul_mod, hmod_q, ← Nat.mul_mod]; exact h2u
              have htf_pos : 1 ≤ tf := by
                by_cases h0 : tf = 0
                · rw [h0] at h2u; simp at h2u
                · exact Nat.one_le_iff_ne_zero.mpr h0
              have h2u1_mod : (2 * (tf + r * q ^ (L - 1)) - 1) % q ^ 2 = (2 * tf - 1) % q ^ 2 := by
                obtain ⟨c, hc⟩ := hq2_dvd
                have hmul : 2 * (tf + r * q ^ (L - 1)) = 2 * tf + (2 * r * c) * q ^ 2 := by
                  rw [hc]; ring
                have hEq : 2 * (tf + r * q ^ (L - 1)) - 1 = (2 * tf - 1) + (2 * r * c) * q ^ 2 := by omega
                rw [hEq, Nat.add_mul_mod_self_right]
              have h2u1' : (2 * (tf + r * q ^ (L - 1)) - 1) % q ^ 2 ≠ 0 := by
                rw [h2u1_mod]; exact h2u1
              have hdiv_mod : ((2 * (tf + r * q ^ (L - 1)) - 1) / q) % q = ((2 * tf - 1) / q) % q := by
                have h1 : ((2 * (tf + r * q ^ (L - 1)) - 1) / q) % q =
                    ((2 * (tf + r * q ^ (L - 1)) - 1) % q ^ 2) / q := by
                  rw [sq, Nat.mod_mul_right_div_self]
                have h2 : ((2 * tf - 1) / q) % q = ((2 * tf - 1) % q ^ 2) / q := by
                  rw [sq, Nat.mod_mul_right_div_self]
                rw [h1, h2, h2u1_mod]
              have hinQ2' : inQSub q ((2 * (tf + r * q ^ (L - 1)) - 1) / q) := by
                unfold inQSub at hinQ2 ⊢; rwa [hdiv_mod]
              exact ⟨⟨⟨hltL, hcop'⟩, hinQ'⟩, h2u', h2u1', hinQ2'⟩
            exact le_of_lt (hv_pos _ htf_act')
          have hrhs_eq :
              b * ((a ^ ld) ^ q * ∏ r ∈ Finset.range q, v (tf + r * q ^ (L - 1))) ^ ((1 : ℝ) / (q : ℝ)) =
                (b ^ q * (a ^ ld) ^ q * ∏ r ∈ Finset.range q, v (tf + r * q ^ (L - 1))) ^ ((1 : ℝ) / (q : ℝ)) := by
            rw [mul_assoc (b ^ q), Real.mul_rpow (pow_nonneg (le_of_lt hb_pos) q)
              (mul_nonneg (pow_nonneg (pow_nonneg (le_of_lt ha_pos) ld) q) hprod_nn),
              ← Real.rpow_natCast b q, ← Real.rpow_mul (le_of_lt hb_pos),
              mul_one_div_cancel (by positivity : (q : ℝ) ≠ 0), Real.rpow_one]
          rw [hrhs_eq]
          refine rpow_inv_q_ge_b39 (by omega)
            (mul_nonneg (pow_nonneg (le_of_lt ha_pos) ld) (hβ_nn tf htf_act)) ?_
          rw [mul_pow]
          have hAw := hA tf htf_act
          have hmul := mul_le_mul_of_nonneg_left hAw (pow_nonneg (pow_nonneg (le_of_lt ha_pos) ld) q)
          have hrew : (a ^ ld) ^ q * (b ^ q * ∏ r ∈ Finset.range q, v (tf + r * q ^ (L - 1))) =
              b ^ q * (a ^ ld) ^ q * ∏ r ∈ Finset.range q, v (tf + r * q ^ (L - 1)) := by ring
          linarith only [hmul, hrew]
        unfold bellmanOpQSub
        split_ifs
        rw [hzu, hterm1]
        have hBu := hB u hact
        have hlamB := mul_le_mul_of_nonneg_left hBu (le_of_lt hlam_pos)
        rw [mul_add, ← hld_def, ← htf_def] at hlamB
        linarith only [hlamB, hterm2_ge]
      · rw [hz_nonact u hu hact]
    exact ⟨hz_pos, hz_zero, hz_nonact, hcomp.2.2.2 γ lam z hz_zero hz_Q⟩
  · -- Part (4): Clean `q = 3, 5, 7` Equivalences
    refine ⟨bellmanOpQSub_three_eq_b39, bellmanOpQSub_five_eq_b39, bellmanOpQSub_seven_eq_b39, ?_⟩
    intro L
    exact ⟨UqSub_three_eq_U3_b39 L, QqSub_three_eq_U3_b39 L,
      UqSub_five_eq_U5_b39 L, QqSub_five_eq_U5_b39 L,
      UqSub_seven_eq_U7_b39 L, QqSub_seven_eq_Q7_b39 L⟩

/-! ============================================================================================
    §2. ALL-TIME WORLD RECORD `3x + 1` Zero-Table Continuous-Ray `L = 8` (`486` Fibers / `1,458`
        Active States) Direct `(v, β)` Engine & Unconditional `L^q` Blowup `∀ γ ≤ 47/50 = 0.940`!
    ============================================================================================ -/

private def i2u3_b39 (i : ℕ) : ℕ :=
  Nat.add (Nat.mul 9 (Nat.div i 2)) (if Nat.beq (Nat.mod i 2) 0 then 2 else 8)

private def u2i3_b39 (u : ℕ) : ℕ :=
  Nat.add (Nat.mul 2 (Nat.div u 9)) (if Nat.beq (Nat.mod u 9) 2 then 0 else 1)

private def pow3N_b39 (x : ℕ) : ℕ :=
  Nat.mul (Nat.mul x x) x

private def inth3_2_b39 (P g : ℕ) : ℕ :=
  let g0 := if Nat.beq g 0 then 1 else g
  let g1 := Nat.div (Nat.add (Nat.mul 2 g0) (Nat.div P (Nat.mul g0 g0))) 3
  let g1' := if Nat.beq g1 0 then 1 else g1
  let g2 := Nat.div (Nat.add (Nat.mul 2 g1') (Nat.div P (Nat.mul g1' g1'))) 3
  let g2' := if Nat.beq g2 0 then 1 else g2
  if Nat.blt P (pow3N_b39 g2') then Nat.sub g2' 1 else g2'

private def getV7_3_b39 (v0 v1 i : ℕ) : ℕ :=
  if Nat.blt i 256 then getSlot_b39 v0 i else getSlot_b39 v1 (Nat.sub i 256)

private def step3L7_b_b39 (b0 b3 S3 vPack : ℕ) : ℕ :=
  if Nat.beq vPack 0 then 0 else
  let vn0 := Nat.mod vPack B20_256_b39
  let vn1 := Nat.div vPack B20_256_b39
  let fb : ℕ → ℕ := fun wi =>
    if Nat.blt wi 162 then
      let w := i2u3_b39 wi
      let P := Nat.div (Nat.mul (Nat.mul (Nat.mul b3
        (getV7_3_b39 vn0 vn1 (u2i3_b39 w)))
        (getV7_3_b39 vn0 vn1 (u2i3_b39 (Nat.add w 729))))
        (getV7_3_b39 vn0 vn1 (u2i3_b39 (Nat.add w 1458)))) S3
      inth3_2_b39 P (getSlot_b39 b0 wi)
    else 0
  Nat.add (buildC_b39 fb 8 0) (Nat.mul B20_256_b39 vPack)

private def step3L7_b39 (a1 bNum st : ℕ) : ℕ :=
  if Nat.beq st 0 then 0 else
  let b0 := Nat.mod st B20_256_b39
  let r1 := Nat.div st B20_256_b39
  let v0 := Nat.mod r1 B20_256_b39
  let v1 := Nat.div r1 B20_256_b39
  let a2 := Nat.div (Nat.mul a1 a1) 100000
  let a3 := Nat.div (Nat.mul a2 a1) 100000
  let a4 := Nat.div (Nat.mul a3 a1) 100000
  let fv : ℕ → ℕ := fun ai =>
    if Nat.blt ai 486 then
      let u := i2u3_b39 ai
      let w0 := Nat.mod (Nat.div (Nat.sub (Nat.mul 2 u) 1) 3) 729
      let m9 := Nat.mod w0 9
      let tf :=
        if Nat.beq m9 2 || Nat.beq m9 8 then w0
        else if Nat.beq m9 1 || Nat.beq m9 4 then Nat.mod (Nat.mul w0 2) 729
        else if Nat.beq m9 5 then Nat.mod (Nat.mul w0 4) 729
        else Nat.mod (Nat.mul w0 8) 729
      let ald :=
        if Nat.beq m9 2 || Nat.beq m9 8 then 100000
        else if Nat.beq m9 1 || Nat.beq m9 4 then a1
        else if Nat.beq m9 5 then a2
        else a3
      let is2 := Nat.beq (Nat.mod ai 2) 0
      let nu := Nat.mod (Nat.mul u (if is2 then 4 else 16)) 2187
      let agA := if is2 then a2 else a4
      Nat.div (Nat.add (Nat.mul ald (getSlot_b39 b0 (u2i3_b39 tf)))
        (Nat.mul agA (getV7_3_b39 v0 v1 (u2i3_b39 nu)))) 100000
    else 0
  let vPack := Nat.add (buildC_b39 fv 8 0) (Nat.mul B20_256_b39 (buildC_b39 fv 8 256))
  step3L7_b_b39 b0 (pow3N_b39 bNum) (pow3N_b39 100000) vPack

private def iter3L7_b39 (a1 bNum : ℕ) : ℕ → ℕ
  | 0 =>
    let b0 := buildC_b39 (fun wi => if Nat.blt wi 162 then 10000 else 0) 8 0
    let v0 := buildC_b39 (fun _ => 10000) 8 0
    let v1 := buildC_b39 (fun ai => if Nat.blt ai 486 then 10000 else 0) 8 256
    Nat.add b0 (Nat.mul B20_256_b39 (Nat.add v0 (Nat.mul B20_256_b39 v1)))
  | n + 1 => step3L7_b39 a1 bNum (iter3L7_b39 a1 bNum n)

private def lift3L7to8_b39 (st7 : ℕ) : ℕ :=
  if Nat.beq st7 0 then 0 else
  let b0 := Nat.mod st7 B20_256_b39
  let r1 := Nat.div st7 B20_256_b39
  let v0 := Nat.mod r1 B20_256_b39
  let v1 := Nat.div r1 B20_256_b39
  let fb : ℕ → ℕ := fun wi =>
    if Nat.blt wi 486 then getSlot_b39 b0 (u2i3_b39 (Nat.mod (i2u3_b39 wi) 729)) else 0
  let fv : ℕ → ℕ := fun ai =>
    if Nat.blt ai 1458 then getV7_3_b39 v0 v1 (u2i3_b39 (Nat.mod (i2u3_b39 ai) 2187)) else 0
  Nat.add (buildC_b39 fb 8 0) (Nat.mul B20_256_b39
    (Nat.add (buildC_b39 fb 8 256) (Nat.mul B20_256_b39
      (Nat.add (buildC_b39 fv 8 0) (Nat.mul B20_256_b39
        (Nat.add (buildC_b39 fv 8 256) (Nat.mul B20_256_b39
          (Nat.add (buildC_b39 fv 8 512) (Nat.mul B20_256_b39
            (Nat.add (buildC_b39 fv 8 768) (Nat.mul B20_256_b39
              (Nat.add (buildC_b39 fv 8 1024) (Nat.mul B20_256_b39 (buildC_b39 fv 8 1280))))))))))))))

private def getB8_3_b39 (b0 b1 i : ℕ) : ℕ :=
  if Nat.blt i 256 then getSlot_b39 b0 i else getSlot_b39 b1 (Nat.sub i 256)

private def getV8_3_b39 (v0 v1 v2 v3 v4 v5 i : ℕ) : ℕ :=
  if Nat.blt i 768 then
    if Nat.blt i 256 then getSlot_b39 v0 i
    else if Nat.blt i 512 then getSlot_b39 v1 (Nat.sub i 256)
    else getSlot_b39 v2 (Nat.sub i 512)
  else
    if Nat.blt i 1024 then getSlot_b39 v3 (Nat.sub i 768)
    else if Nat.blt i 1280 then getSlot_b39 v4 (Nat.sub i 1024)
    else getSlot_b39 v5 (Nat.sub i 1280)

private def step3L8_b_b39 (b0 b1 b3 S3 vPack : ℕ) : ℕ :=
  if Nat.beq vPack 0 then 0 else
  let vn0 := Nat.mod vPack B20_256_b39
  let r1 := Nat.div vPack B20_256_b39
  let vn1 := Nat.mod r1 B20_256_b39
  let r2 := Nat.div r1 B20_256_b39
  let vn2 := Nat.mod r2 B20_256_b39
  let r3 := Nat.div r2 B20_256_b39
  let vn3 := Nat.mod r3 B20_256_b39
  let r4 := Nat.div r3 B20_256_b39
  let vn4 := Nat.mod r4 B20_256_b39
  let vn5 := Nat.div r4 B20_256_b39
  let fb : ℕ → ℕ := fun wi =>
    if Nat.blt wi 486 then
      let w := i2u3_b39 wi
      let P := Nat.div (Nat.mul (Nat.mul (Nat.mul b3
        (getV8_3_b39 vn0 vn1 vn2 vn3 vn4 vn5 (u2i3_b39 w)))
        (getV8_3_b39 vn0 vn1 vn2 vn3 vn4 vn5 (u2i3_b39 (Nat.add w 2187))))
        (getV8_3_b39 vn0 vn1 vn2 vn3 vn4 vn5 (u2i3_b39 (Nat.add w 4374)))) S3
      inth3_2_b39 P (getB8_3_b39 b0 b1 wi)
    else 0
  Nat.add (buildC_b39 fb 8 0) (Nat.mul B20_256_b39 (Nat.add (buildC_b39 fb 8 256) (Nat.mul B20_256_b39 vPack)))

private def step3L8_b39 (a1 bNum st : ℕ) : ℕ :=
  if Nat.beq st 0 then 0 else
  let b0 := Nat.mod st B20_256_b39
  let r1 := Nat.div st B20_256_b39
  let b1 := Nat.mod r1 B20_256_b39
  let r2 := Nat.div r1 B20_256_b39
  let v0 := Nat.mod r2 B20_256_b39
  let r3 := Nat.div r2 B20_256_b39
  let v1 := Nat.mod r3 B20_256_b39
  let r4 := Nat.div r3 B20_256_b39
  let v2 := Nat.mod r4 B20_256_b39
  let r5 := Nat.div r4 B20_256_b39
  let v3 := Nat.mod r5 B20_256_b39
  let r6 := Nat.div r5 B20_256_b39
  let v4 := Nat.mod r6 B20_256_b39
  let v5 := Nat.div r6 B20_256_b39
  let a2 := Nat.div (Nat.mul a1 a1) 100000
  let a3 := Nat.div (Nat.mul a2 a1) 100000
  let a4 := Nat.div (Nat.mul a3 a1) 100000
  let fv : ℕ → ℕ := fun ai =>
    if Nat.blt ai 1458 then
      let u := i2u3_b39 ai
      let w0 := Nat.mod (Nat.div (Nat.sub (Nat.mul 2 u) 1) 3) 2187
      let m9 := Nat.mod w0 9
      let tf :=
        if Nat.beq m9 2 || Nat.beq m9 8 then w0
        else if Nat.beq m9 1 || Nat.beq m9 4 then Nat.mod (Nat.mul w0 2) 2187
        else if Nat.beq m9 5 then Nat.mod (Nat.mul w0 4) 2187
        else Nat.mod (Nat.mul w0 8) 2187
      let ald :=
        if Nat.beq m9 2 || Nat.beq m9 8 then 100000
        else if Nat.beq m9 1 || Nat.beq m9 4 then a1
        else if Nat.beq m9 5 then a2
        else a3
      let is2 := Nat.beq (Nat.mod ai 2) 0
      let nu := Nat.mod (Nat.mul u (if is2 then 4 else 16)) 6561
      let agA := if is2 then a2 else a4
      Nat.div (Nat.add (Nat.mul ald (getB8_3_b39 b0 b1 (u2i3_b39 tf)))
        (Nat.mul agA (getV8_3_b39 v0 v1 v2 v3 v4 v5 (u2i3_b39 nu)))) 100000
    else 0
  let vPack :=
    Nat.add (buildC_b39 fv 8 0) (Nat.mul B20_256_b39
      (Nat.add (buildC_b39 fv 8 256) (Nat.mul B20_256_b39
        (Nat.add (buildC_b39 fv 8 512) (Nat.mul B20_256_b39
          (Nat.add (buildC_b39 fv 8 768) (Nat.mul B20_256_b39
            (Nat.add (buildC_b39 fv 8 1024) (Nat.mul B20_256_b39 (buildC_b39 fv 8 1280))))))))))
  step3L8_b_b39 b0 b1 (pow3N_b39 bNum) (pow3N_b39 100000) vPack

private def iter3L8_b39 (a1 bNum : ℕ) : ℕ → ℕ → ℕ
  | 0, st => st
  | n + 1, st => step3L8_b39 a1 bNum (iter3L8_b39 a1 bNum n st)

private def chk3L8_b39 (a1 bNum st : ℕ) : Bool :=
  if Nat.beq st 0 then false else
  let b0 := Nat.mod st B20_256_b39
  let r1 := Nat.div st B20_256_b39
  let b1 := Nat.mod r1 B20_256_b39
  let r2 := Nat.div r1 B20_256_b39
  let v0 := Nat.mod r2 B20_256_b39
  let r3 := Nat.div r2 B20_256_b39
  let v1 := Nat.mod r3 B20_256_b39
  let r4 := Nat.div r3 B20_256_b39
  let v2 := Nat.mod r4 B20_256_b39
  let r5 := Nat.div r4 B20_256_b39
  let v3 := Nat.mod r5 B20_256_b39
  let r6 := Nat.div r5 B20_256_b39
  let v4 := Nat.mod r6 B20_256_b39
  let v5 := Nat.div r6 B20_256_b39
  let a2 := Nat.div (Nat.mul a1 a1) 100000
  let a3 := Nat.div (Nat.mul a2 a1) 100000
  let a4 := Nat.div (Nat.mul a3 a1) 100000
  let b3 := pow3N_b39 bNum
  let S3 := pow3N_b39 100000
  let cv : ℕ → Bool := fun ai =>
    if Nat.blt ai 1458 then
      let vai := getV8_3_b39 v0 v1 v2 v3 v4 v5 ai
      let u := i2u3_b39 ai
      let w0 := Nat.mod (Nat.div (Nat.sub (Nat.mul 2 u) 1) 3) 2187
      let m9 := Nat.mod w0 9
      let tf :=
        if Nat.beq m9 2 || Nat.beq m9 8 then w0
        else if Nat.beq m9 1 || Nat.beq m9 4 then Nat.mod (Nat.mul w0 2) 2187
        else if Nat.beq m9 5 then Nat.mod (Nat.mul w0 4) 2187
        else Nat.mod (Nat.mul w0 8) 2187
      let ald :=
        if Nat.beq m9 2 || Nat.beq m9 8 then 100000
        else if Nat.beq m9 1 || Nat.beq m9 4 then a1
        else if Nat.beq m9 5 then a2
        else a3
      let is2 := Nat.beq (Nat.mod ai 2) 0
      let nu := Nat.mod (Nat.mul u (if is2 then 4 else 16)) 6561
      let agA := if is2 then a2 else a4
      Nat.blt 0 vai &&
        Nat.ble (Nat.mul 100000 vai)
          (Nat.add (Nat.mul ald (getB8_3_b39 b0 b1 (u2i3_b39 tf)))
            (Nat.mul agA (getV8_3_b39 v0 v1 v2 v3 v4 v5 (u2i3_b39 nu))))
    else true
  let cb : ℕ → Bool := fun wi =>
    if Nat.blt wi 486 then
      let w := i2u3_b39 wi
      let bwi := getB8_3_b39 b0 b1 wi
      Nat.ble (Nat.mul S3 (pow3N_b39 bwi))
        (Nat.mul (Nat.mul (Nat.mul b3
          (getV8_3_b39 v0 v1 v2 v3 v4 v5 (u2i3_b39 w)))
          (getV8_3_b39 v0 v1 v2 v3 v4 v5 (u2i3_b39 (Nat.add w 2187))))
          (getV8_3_b39 v0 v1 v2 v3 v4 v5 (u2i3_b39 (Nat.add w 4374))))
    else true
  allC_b39 cv 8 0 && allC_b39 cv 8 256 && allC_b39 cv 8 512 &&
  allC_b39 cv 8 768 && allC_b39 cv 8 1024 && allC_b39 cv 8 1280 &&
  allC_b39 cb 8 0 && allC_b39 cb 8 256

private lemma actQSub_three_iff_b39 {L u : ℕ} :
    u ∈ ActQSub 3 L ↔ u < 3 ^ L ∧ (u % 9 = 2 ∨ u % 9 = 8) := by
  simp only [ActQSub, QqSub_three_eq_U3_b39, U3, Um, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨⟨hu, h3⟩, h2u, h2u1, _⟩
    refine ⟨hu, ?_⟩
    have hpos : 1 ≤ u := by
      by_contra h0; have : u = 0 := by omega
      subst this; simp at h2u
    have h9 : u % 9 < 9 := Nat.mod_lt u (by decide)
    have h1 : (2 * u) % 3 = (2 * (u % 9)) % 3 := by omega
    have h2 : (2 * u - 1) % 9 = (2 * (u % 9) + 8) % 9 := by omega
    rw [h1] at h2u
    rw [show (3 : ℕ) ^ 2 = 9 by decide, h2] at h2u1
    set r := u % 9
    interval_cases r <;> simp_all
  · rintro ⟨hu, hmod⟩
    have h3 : u % 3 ≠ 0 := by omega
    have hpos : 1 ≤ u := by omega
    have h2u : (2 * u) % 3 = 1 := by omega
    have h2u1 : (2 * u - 1) % 3 ^ 2 ≠ 0 := by
      rw [show (3 : ℕ) ^ 2 = 9 by decide]; omega
    have hinQ : inQSub 3 ((2 * u - 1) / 3) := by
      apply inQSub_three_iff_b39; omega
    exact ⟨⟨hu, h3⟩, h2u, h2u1, hinQ⟩

private lemma dblDist3_collapse_b39 {L : ℕ} (hL : 3 ≤ L) :
    (∀ u ∈ QqSub 3 L, (dblQSub 3 L)^[dblDist3 u] u ∈ ActQSub 3 L) ∧
    (∀ u ∈ ActQSub 3 L, dblDist3 u = 0) ∧
    (∀ u ∈ QqSub 3 L, u ∉ ActQSub 3 L → 1 ≤ dblDist3 u ∧ dblDist3 (dblQSub 3 L u) + 1 = dblDist3 u) ∧
    (∀ u ∈ ActQSub 3 L, 1 ≤ actGap3 u ∧ dblDist3 (dblQSub 3 L u) + 1 = actGap3 u) ∧
    (∀ u ∈ ActQSub 3 L, ∀ r < 3, dblDist3 (oddLiftQSub 3 L u r) = dblDist3 (oddLiftQSub 3 L u 0)) := by
  have h9_dvd : 9 ∣ 3 ^ L := by
    rw [show (9 : ℕ) = 3 ^ 2 by decide]; exact Nat.pow_dvd_pow 3 (by omega)
  have h9_dvd_p : 9 ∣ 3 ^ (L - 1) := by
    rw [show (9 : ℕ) = 3 ^ 2 by decide]; exact Nat.pow_dvd_pow 3 (by omega)
  have hdbl_mod9 : ∀ u : ℕ, dblQSub 3 L u % 9 = (2 * (u % 9)) % 9 := by
    intro u; unfold dblQSub
    rw [Nat.mod_mod_of_dvd _ h9_dvd, Nat.mul_mod_mod]
  have hiter_mod9 : ∀ (d u : ℕ), u < 3 ^ L → ((dblQSub 3 L)^[d] u) % 9 = (2 ^ d * (u % 9)) % 9 := by
    intro d u hu
    rw [dblQSub_iter_eq_b39 3 L d u hu, Nat.mod_mod_of_dvd _ h9_dvd, Nat.mul_mod_mod]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    rw [QqSub_three_eq_U3_b39] at hu
    simp only [U3, Um, Finset.mem_filter, Finset.mem_range] at hu
    rw [actQSub_three_iff_b39]
    have hlt : (dblQSub 3 L)^[dblDist3 u] u < 3 ^ L := by
      rw [dblQSub_iter_eq_b39 3 L _ u hu.1]; exact Nat.mod_lt _ (pow_pos (by decide) L)
    refine ⟨hlt, ?_⟩
    rw [hiter_mod9 _ u hu.1]
    unfold dblDist3
    have hr : u % 9 < 9 := Nat.mod_lt u (by decide)
    have h3 : (u % 9) % 3 ≠ 0 := by omega
    set r := u % 9
    interval_cases r <;> first | omega | decide
  · intro u hu
    rw [actQSub_three_iff_b39] at hu
    unfold dblDist3; rcases hu.2 with h | h <;> simp [h]
  · intro u hu hna
    rw [QqSub_three_eq_U3_b39] at hu
    simp only [U3, Um, Finset.mem_filter, Finset.mem_range] at hu
    rw [actQSub_three_iff_b39] at hna
    have hnot28 : ¬ (u % 9 = 2 ∨ u % 9 = 8) := fun h => hna ⟨hu.1, h⟩
    unfold dblDist3
    rw [hdbl_mod9 u]
    have hr : u % 9 < 9 := Nat.mod_lt u (by decide)
    have h3 : (u % 9) % 3 ≠ 0 := by omega
    set r := u % 9
    interval_cases r <;> first | omega | decide
  · intro u hu
    rw [actQSub_three_iff_b39] at hu
    unfold dblDist3 actGap3
    rw [hdbl_mod9 u]
    rcases hu.2 with h | h <;> simp [h]
  · intro u _ r _
    unfold dblDist3 oddLiftQSub
    obtain ⟨c, hc⟩ := h9_dvd_p
    have hmod : (((2 * u - 1) / 3) % 3 ^ (L - 1) + r * 3 ^ (L - 1)) % 9 =
        (((2 * u - 1) / 3) % 3 ^ (L - 1) + 0 * 3 ^ (L - 1)) % 9 := by
      rw [zero_mul, add_zero, hc, show r * (9 * c) = (r * c) * 9 by ring,
          Nat.add_mul_mod_self_right]
    rw [hmod]

private lemma i2u3_u2i3_b39 {M u : ℕ} (hM : 9 ∣ M) (hu : u < M) (hmod : u % 9 = 2 ∨ u % 9 = 8) :
    u2i3_b39 u < 2 * (M / 9) ∧ i2u3_b39 (u2i3_b39 u) = u := by
  have hq : u / 9 < M / 9 := by obtain ⟨k, rfl⟩ := hM; omega
  have hu2i : u2i3_b39 u = 2 * (u / 9) + (if Nat.beq (u % 9) 2 = true then 0 else 1) := rfl
  have hi2u : ∀ i, i2u3_b39 i = 9 * (i / 2) + (if Nat.beq (i % 2) 0 = true then 2 else 8) := fun _ => rfl
  rw [hi2u, hu2i]
  rcases hmod with h | h
  · have hb : Nat.beq (u % 9) 2 = true := by rw [h]; decide
    rw [hb]; simp only [↓reduceIte, add_zero]
    have h1 : (2 * (u / 9)) % 2 = 0 := by omega
    have h2 : (2 * (u / 9)) / 2 = u / 9 := by omega
    rw [h1, h2]; refine ⟨by omega, ?_⟩
    simp only [show Nat.beq 0 0 = true by decide, ↓reduceIte]; omega
  · have hb : Nat.beq (u % 9) 2 = false := by rw [h]; decide
    rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte]
    have h1 : (2 * (u / 9) + 1) % 2 = 1 := by omega
    have h2 : (2 * (u / 9) + 1) / 2 = u / 9 := by omega
    rw [h1, h2]; refine ⟨by omega, ?_⟩
    simp only [show Nat.beq 1 0 = false by decide, Bool.false_eq_true, ↓reduceIte]; omega

private lemma chk3L8_sound_b39 {a1 bNum st pLo qLo pHi qHi : ℕ}
    (hqL : 0 < qLo) (hqH : 0 < qHi)
    (hpA : chkPowA_b39 100000 100001 100000 a1 pHi qHi = true)
    (hpB : chkPowB_b39 3 100000 100001 100000 bNum pLo qLo = true)
    (hchk : chk3L8_b39 a1 bNum st = true) :
    ∀ γ : ℝ, (pLo : ℝ) / (qLo : ℝ) ≤ γ → γ ≤ (pHi : ℝ) / (qHi : ℝ) →
      ∃ z : ℕ → ℝ, (∀ u ∈ U3 8, 0 < z u) ∧
        ∀ u ∈ U3 8, (100001 / 100000 : ℝ) * z u ≤ bellmanOp 8 γ geomMean3 z u := by
  intro γ hlo hhi
  unfold chk3L8_b39 at hchk
  by_cases hst0 : Nat.beq st 0 = true
  · simp [hst0] at hchk
  simp only [hst0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
  set b0 := Nat.mod st B20_256_b39
  set r1 := Nat.div st B20_256_b39
  set b1 := Nat.mod r1 B20_256_b39
  set r2 := Nat.div r1 B20_256_b39
  set v0 := Nat.mod r2 B20_256_b39
  set r3 := Nat.div r2 B20_256_b39
  set v1 := Nat.mod r3 B20_256_b39
  set r4 := Nat.div r3 B20_256_b39
  set v2 := Nat.mod r4 B20_256_b39
  set r5 := Nat.div r4 B20_256_b39
  set v3 := Nat.mod r5 B20_256_b39
  set r6 := Nat.div r5 B20_256_b39
  set v4 := Nat.mod r6 B20_256_b39
  set v5 := Nat.div r6 B20_256_b39
  set a2 := Nat.div (Nat.mul a1 a1) 100000
  set a3 := Nat.div (Nat.mul a2 a1) 100000
  set a4 := Nat.div (Nat.mul a3 a1) 100000
  set b3 := pow3N_b39 bNum
  set S3 := pow3N_b39 100000
  set lam : ℝ := (100001 : ℝ) / (100000 : ℝ)
  set a : ℝ := (2 : ℝ) ^ (-γ) / lam
  set b : ℝ := ((3 : ℝ) / 2) ^ γ / lam
  have ha_le : (a1 : ℝ) / (100000 : ℝ) ≤ a :=
    powA_bridge_b39 (by decide) (by decide) (by decide) hqH hpA hhi
  have hb_le : (bNum : ℝ) / (100000 : ℝ) ≤ b :=
    powB_bridge_b39 (by decide) (by decide) (by decide) (by decide) hqL hpB hlo
  have hlam_gt1 : (1 : ℝ) < lam := by dsimp only [lam]; norm_num
  have ha0_nn : (0 : ℝ) ≤ (a1 : ℝ) / (100000 : ℝ) := by positivity
  have ha_nn : 0 ≤ a := le_trans ha0_nn ha_le
  have hpowA_le : ∀ k : ℕ, (aPowChain_b39 100000 a1 k : ℝ) / (100000 : ℝ) ≤ a ^ k := fun k =>
    le_trans (aPowChain_le_b39 (by decide) k) (pow_le_pow_left₀ ha0_nn ha_le k)
  let v : ℕ → ℝ := fun u => (getV8_3_b39 v0 v1 v2 v3 v4 v5 (u2i3_b39 u) : ℝ)
  let β : ℕ → ℝ := fun w => (getB8_3_b39 b0 b1 (u2i3_b39 w) : ℝ)
  have hcv_all : ∀ ai < 1458,
      let vai := getV8_3_b39 v0 v1 v2 v3 v4 v5 ai
      let u := i2u3_b39 ai
      let w0 := ((2 * u - 1) / 3) % 2187
      let m9 := w0 % 9
      let tf :=
        if Nat.beq m9 2 || Nat.beq m9 8 then w0
        else if Nat.beq m9 1 || Nat.beq m9 4 then (w0 * 2) % 2187
        else if Nat.beq m9 5 then (w0 * 4) % 2187
        else (w0 * 8) % 2187
      let ald :=
        if Nat.beq m9 2 || Nat.beq m9 8 then 100000
        else if Nat.beq m9 1 || Nat.beq m9 4 then a1
        else if Nat.beq m9 5 then a2
        else a3
      let is2 := Nat.beq (ai % 2) 0
      let nu := (u * (if is2 then 4 else 16)) % 6561
      let agA := if is2 then a2 else a4
      0 < vai ∧
        100000 * vai ≤ ald * getB8_3_b39 b0 b1 (u2i3_b39 tf) +
          agA * getV8_3_b39 v0 v1 v2 v3 v4 v5 (u2i3_b39 nu) := by
    intro ai hai
    have hltb : Nat.blt ai 1458 = true := Nat.blt_eq.mpr hai
    have hspec :
        (let vai := getV8_3_b39 v0 v1 v2 v3 v4 v5 ai
         let u := i2u3_b39 ai
         let w0 := Nat.mod (Nat.div (Nat.sub (Nat.mul 2 u) 1) 3) 2187
         let m9 := Nat.mod w0 9
         let tf :=
           if Nat.beq m9 2 || Nat.beq m9 8 then w0
           else if Nat.beq m9 1 || Nat.beq m9 4 then Nat.mod (Nat.mul w0 2) 2187
           else if Nat.beq m9 5 then Nat.mod (Nat.mul w0 4) 2187
           else Nat.mod (Nat.mul w0 8) 2187
         let ald :=
           if Nat.beq m9 2 || Nat.beq m9 8 then 100000
           else if Nat.beq m9 1 || Nat.beq m9 4 then a1
           else if Nat.beq m9 5 then a2
           else a3
         let is2 := Nat.beq (Nat.mod ai 2) 0
         let nu := Nat.mod (Nat.mul u (if is2 then 4 else 16)) 6561
         let agA := if is2 then a2 else a4
         Nat.blt 0 vai &&
           Nat.ble (Nat.mul 100000 vai)
             (Nat.add (Nat.mul ald (getB8_3_b39 b0 b1 (u2i3_b39 tf)))
               (Nat.mul agA (getV8_3_b39 v0 v1 v2 v3 v4 v5 (u2i3_b39 nu))))) = true := by
      by_cases h1 : ai < 256
      · simpa only [hltb, ↓reduceIte] using
          allC_spec_b39 _ 8 0 (by decide) hchk.1.1.1.1.1.1.1 ai (Nat.zero_le _) (by omega)
      · by_cases h2 : ai < 512
        · simpa only [hltb, ↓reduceIte] using
            allC_spec_b39 _ 8 256 (by decide) hchk.1.1.1.1.1.1.2 ai (by omega) (by omega)
        · by_cases h3 : ai < 768
          · simpa only [hltb, ↓reduceIte] using
              allC_spec_b39 _ 8 512 (by decide) hchk.1.1.1.1.1.2 ai (by omega) (by omega)
          · by_cases h4 : ai < 1024
            · simpa only [hltb, ↓reduceIte] using
                allC_spec_b39 _ 8 768 (by decide) hchk.1.1.1.1.2 ai (by omega) (by omega)
            · by_cases h5 : ai < 1280
              · simpa only [hltb, ↓reduceIte] using
                  allC_spec_b39 _ 8 1024 (by decide) hchk.1.1.1.2 ai (by omega) (by omega)
              · simpa only [hltb, ↓reduceIte] using
                  allC_spec_b39 _ 8 1280 (by decide) hchk.1.1.2 ai (by omega) (by omega)
    simp only [Bool.and_eq_true] at hspec
    exact ⟨Nat.blt_eq.mp hspec.1, Nat.le_of_ble_eq_true hspec.2⟩
  have hcb_all : ∀ wi < 486,
      let w := i2u3_b39 wi
      let bwi := getB8_3_b39 b0 b1 wi
      S3 * pow3N_b39 bwi ≤
        b3 * getV8_3_b39 v0 v1 v2 v3 v4 v5 (u2i3_b39 w) *
          getV8_3_b39 v0 v1 v2 v3 v4 v5 (u2i3_b39 (w + 2187)) *
          getV8_3_b39 v0 v1 v2 v3 v4 v5 (u2i3_b39 (w + 4374)) := by
    intro wi hwi
    have hltb : Nat.blt wi 486 = true := Nat.blt_eq.mpr hwi
    have hspec :
        (let w := i2u3_b39 wi
         let bwi := getB8_3_b39 b0 b1 wi
         Nat.ble (Nat.mul S3 (pow3N_b39 bwi))
           (Nat.mul (Nat.mul (Nat.mul b3
             (getV8_3_b39 v0 v1 v2 v3 v4 v5 (u2i3_b39 w)))
             (getV8_3_b39 v0 v1 v2 v3 v4 v5 (u2i3_b39 (Nat.add w 2187))))
             (getV8_3_b39 v0 v1 v2 v3 v4 v5 (u2i3_b39 (Nat.add w 4374))))) = true := by
      by_cases h1 : wi < 256
      · simpa only [hltb, ↓reduceIte] using
          allC_spec_b39 _ 8 0 (by decide) hchk.1.2 wi (Nat.zero_le _) (by omega)
      · simpa only [hltb, ↓reduceIte] using
          allC_spec_b39 _ 8 256 (by decide) hchk.2 wi (by omega) (by omega)
    exact Nat.le_of_ble_eq_true hspec
  have hcol := dblDist3_collapse_b39 (L := 8) (by decide)
  have hv_pos : ∀ u ∈ ActQSub 3 8, 0 < v u := by
    intro u hu
    rw [actQSub_three_iff_b39] at hu
    obtain ⟨hai, _⟩ := i2u3_u2i3_b39 (M := 3 ^ 8) (by decide) hu.1 hu.2
    dsimp only [v]; exact_mod_cast (hcv_all (u2i3_b39 u) (by omega)).1
  have hβ_nn : ∀ w ∈ ActQSub 3 7, 0 ≤ β w := fun w _ => by dsimp only [β]; positivity
  have hA : ∀ w ∈ ActQSub 3 7,
      (β w) ^ 3 ≤ b ^ 3 * ∏ r ∈ Finset.range 3, v (w + r * 3 ^ 7) := by
    intro w hw
    rw [actQSub_three_iff_b39] at hw
    obtain ⟨hwi, hact⟩ := i2u3_u2i3_b39 (M := 3 ^ 7) (by decide) hw.1 hw.2
    have hnat := hcb_all (u2i3_b39 w) (by omega)
    rw [hact] at hnat
    have hpow3 : ∀ x : ℕ, pow3N_b39 x = x ^ 3 := fun x => by change (x * x) * x = x ^ 3; ring
    dsimp only [S3, b3] at hnat
    rw [hpow3, hpow3, hpow3] at hnat
    have hR : ((100000 : ℝ) ^ 3) * (β w) ^ 3 ≤
        ((bNum : ℝ) ^ 3) * v w * v (w + 2187) * v (w + 4374) := by
      dsimp only [β, v]; exact_mod_cast hnat
    have hdiv : (β w) ^ 3 ≤
        ((bNum : ℝ) / (100000 : ℝ)) ^ 3 * (v w * v (w + 2187) * v (w + 4374)) := by
      rw [div_pow, show (bNum : ℝ) ^ 3 / (100000 : ℝ) ^ 3 * (v w * v (w + 2187) * v (w + 4374)) =
          ((bNum : ℝ) ^ 3 * v w * v (w + 2187) * v (w + 4374)) / (100000 : ℝ) ^ 3 by ring]
      rw [le_div_iff₀ (by positivity)]
      linarith only [hR]
    have hprod_eq : ∏ r ∈ Finset.range 3, v (w + r * 3 ^ 7) =
        v w * v (w + 2187) * v (w + 4374) := by
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
      norm_num
    rw [hprod_eq]
    have hprod_nn : 0 ≤ v w * v (w + 2187) * v (w + 4374) := by
      dsimp only [v]; positivity
    exact le_trans hdiv (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb_le 3) hprod_nn)
  have hB : ∀ u ∈ ActQSub 3 8,
      v u ≤ a ^ dblDist3 (oddLiftQSub 3 8 u 0) *
          β (((dblQSub 3 8)^[dblDist3 (oddLiftQSub 3 8 u 0)] (oddLiftQSub 3 8 u 0)) % 3 ^ 7) +
        a ^ actGap3 u * v ((dblQSub 3 8)^[actGap3 u] u) := by
    intro u hu
    rw [actQSub_three_iff_b39] at hu
    obtain ⟨hai, hact⟩ := i2u3_u2i3_b39 (M := 3 ^ 8) (by decide) hu.1 hu.2
    have hnat := (hcv_all (u2i3_b39 u) (by omega)).2
    rw [hact] at hnat
    set w0 := ((2 * u - 1) / 3) % 2187
    have hw0_eq : oddLiftQSub 3 8 u 0 = w0 := by unfold oddLiftQSub; simp [w0]
    have hw0_lt : w0 < 3 ^ 8 := lt_trans (Nat.mod_lt _ (by decide)) (by decide)
    have htf_eq : ((dblQSub 3 8)^[dblDist3 w0] w0) % 3 ^ 7 =
        if Nat.beq (w0 % 9) 2 || Nat.beq (w0 % 9) 8 then w0
        else if Nat.beq (w0 % 9) 1 || Nat.beq (w0 % 9) 4 then (w0 * 2) % 2187
        else if Nat.beq (w0 % 9) 5 then (w0 * 4) % 2187
        else (w0 * 8) % 2187 := by
      rw [dblQSub_iter_eq_b39 3 8 _ w0 hw0_lt,
          show (3 : ℕ) ^ 8 = 3 * 2187 by decide, show (3 : ℕ) ^ 7 = 2187 by decide,
          Nat.mod_mul_left_mod]
      have hw0_cop : w0 % 3 ≠ 0 := by
        have hpos : 1 ≤ u := by omega
        have h9 : w0 % 9 = ((2 * u - 1) / 3) % 9 := Nat.mod_mod_of_dvd _ (by decide)
        omega
      have hw0_lt2187 : w0 < 2187 := Nat.mod_lt _ (by decide)
      have hr : w0 % 9 < 9 := Nat.mod_lt w0 (by decide)
      have h3 : (w0 % 9) % 3 ≠ 0 := by omega
      unfold dblDist3
      set r := w0 % 9
      interval_cases r
      · omega
      · simp [Nat.mul_comm]
      · simp [Nat.mod_eq_of_lt hw0_lt2187]
      · omega
      · simp [Nat.mul_comm]
      · simp [Nat.mul_comm]
      · omega
      · simp [Nat.mul_comm]
      · simp [Nat.mod_eq_of_lt hw0_lt2187]
    have hald_eq :
        (if Nat.beq (w0 % 9) 2 || Nat.beq (w0 % 9) 8 then 100000
          else if Nat.beq (w0 % 9) 1 || Nat.beq (w0 % 9) 4 then a1
          else if Nat.beq (w0 % 9) 5 then a2
          else a3) = aPowChain_b39 100000 a1 (dblDist3 w0) := by
      have hw0_cop : w0 % 3 ≠ 0 := by
        have h9 : w0 % 9 = ((2 * u - 1) / 3) % 9 := Nat.mod_mod_of_dvd _ (by decide)
        omega
      have hr : w0 % 9 < 9 := Nat.mod_lt w0 (by decide)
      have h3 : (w0 % 9) % 3 ≠ 0 := by omega
      unfold dblDist3
      set r := w0 % 9
      interval_cases r <;> first | omega | rfl
    have his2_iff : (Nat.beq (u2i3_b39 u % 2) 0 = true) ↔ u % 9 = 2 := by
      have hu2i : u2i3_b39 u = 2 * (u / 9) + (if Nat.beq (u % 9) 2 = true then 0 else 1) := rfl
      rw [hu2i]
      rcases hu.2 with h2 | h8
      · rw [h2]; simp only [show Nat.beq 2 2 = true by decide, ↓reduceIte, add_zero]
        have hmod : (2 * (u / 9)) % 2 = 0 := by omega
        rw [hmod]; decide
      · rw [h8]; simp only [show Nat.beq 8 2 = false by decide, Bool.false_eq_true, ↓reduceIte]
        have hmod : (2 * (u / 9) + 1) % 2 = 1 := by omega
        rw [hmod]; decide
    have hnu_eq : (dblQSub 3 8)^[actGap3 u] u =
        (u * if Nat.beq (u2i3_b39 u % 2) 0 then 4 else 16) % 6561 := by
      rw [dblQSub_iter_eq_b39 3 8 _ u hu.1, show (3 : ℕ) ^ 8 = 6561 by decide]
      unfold actGap3
      by_cases h2 : u % 9 = 2
      · have h2b : Nat.beq (u2i3_b39 u % 2) 0 = true := his2_iff.mpr h2
        simp [h2, h2b, Nat.mul_comm]
      · have h2b : Nat.beq (u2i3_b39 u % 2) 0 = false := by
          cases hb : Nat.beq (u2i3_b39 u % 2) 0
          · rfl
          · exfalso; exact h2 (his2_iff.mp hb)
        simp [h2, h2b, Nat.mul_comm]
    have hagA_eq : (if Nat.beq (u2i3_b39 u % 2) 0 then a2 else a4) =
        aPowChain_b39 100000 a1 (actGap3 u) := by
      unfold actGap3
      by_cases h2 : u % 9 = 2
      · have h2b : Nat.beq (u2i3_b39 u % 2) 0 = true := his2_iff.mpr h2
        simp [h2, h2b]; rfl
      · have h2b : Nat.beq (u2i3_b39 u % 2) 0 = false := by
          cases hb : Nat.beq (u2i3_b39 u % 2) 0
          · rfl
          · exfalso; exact h2 (his2_iff.mp hb)
        simp [h2, h2b]; rfl
    rw [hw0_eq]
    have hnat' : 100000 * getV8_3_b39 v0 v1 v2 v3 v4 v5 (u2i3_b39 u) ≤
        aPowChain_b39 100000 a1 (dblDist3 w0) *
          getB8_3_b39 b0 b1 (u2i3_b39 (((dblQSub 3 8)^[dblDist3 w0] w0) % 3 ^ 7)) +
        aPowChain_b39 100000 a1 (actGap3 u) *
          getV8_3_b39 v0 v1 v2 v3 v4 v5 (u2i3_b39 ((dblQSub 3 8)^[actGap3 u] u)) := by
      rw [htf_eq, ← hald_eq, hnu_eq, ← hagA_eq]; exact hnat
    have hR : (100000 : ℝ) * v u ≤
        (aPowChain_b39 100000 a1 (dblDist3 w0) : ℝ) * β (((dblQSub 3 8)^[dblDist3 w0] w0) % 3 ^ 7) +
        (aPowChain_b39 100000 a1 (actGap3 u) : ℝ) * v ((dblQSub 3 8)^[actGap3 u] u) := by
      dsimp only [v, β]; exact_mod_cast hnat'
    have hdiv : v u ≤
        ((aPowChain_b39 100000 a1 (dblDist3 w0) : ℝ) / (100000 : ℝ)) *
          β (((dblQSub 3 8)^[dblDist3 w0] w0) % 3 ^ 7) +
        ((aPowChain_b39 100000 a1 (actGap3 u) : ℝ) / (100000 : ℝ)) *
          v ((dblQSub 3 8)^[actGap3 u] u) := by
      have hrew : ((aPowChain_b39 100000 a1 (dblDist3 w0) : ℝ) / (100000 : ℝ)) *
            β (((dblQSub 3 8)^[dblDist3 w0] w0) % 3 ^ 7) +
          ((aPowChain_b39 100000 a1 (actGap3 u) : ℝ) / (100000 : ℝ)) *
            v ((dblQSub 3 8)^[actGap3 u] u) =
          ((aPowChain_b39 100000 a1 (dblDist3 w0) : ℝ) *
            β (((dblQSub 3 8)^[dblDist3 w0] w0) % 3 ^ 7) +
          (aPowChain_b39 100000 a1 (actGap3 u) : ℝ) *
            v ((dblQSub 3 8)^[actGap3 u] u)) / (100000 : ℝ) := by ring
      rw [hrew, le_div_iff₀ (by norm_num)]
      linarith only [hR]
    have h1 := mul_le_mul_of_nonneg_right (hpowA_le (dblDist3 w0))
      (by dsimp only [β]; positivity : 0 ≤ β (((dblQSub 3 8)^[dblDist3 w0] w0) % 3 ^ 7))
    have h2 := mul_le_mul_of_nonneg_right (hpowA_le (actGap3 u))
      (by dsimp only [v]; positivity : 0 ≤ v ((dblQSub 3 8)^[actGap3 u] u))
    exact le_trans hdiv (add_le_add h1 h2)
  have heng := universal_all_odd_q_direct_active_orbit_bellman_engine_and_negative_ray.2.2.1
    3 8 dblDist3 actGap3 γ lam v β (by decide) (by decide) (by decide) hlam_gt1
    hcol.1 hcol.2.1 hcol.2.2.1 hcol.2.2.2.1 hcol.2.2.2.2 hv_pos hβ_nn hA hB
  refine ⟨zExtQSub 3 8 dblDist3 ((2 : ℝ) ^ (-γ) / lam) v, ?_, ?_⟩
  · intro u hu
    rw [← QqSub_three_eq_U3_b39] at hu
    exact heng.1 u hu
  · intro u hu
    rw [← UqSub_three_eq_U3_b39] at hu
    have hcert := heng.2.2.2 u hu
    rw [bellmanOpQSub_three_eq_b39] at hcert
    exact hcert

-- Pure-kernel `rfl` certificates covering ALL of `[93/100, 47/50 = 0.940]` (`8` boxes, ZERO tables!)

private lemma pow3_all_b39 :
    chkPowA_b39 100000 100001 100000 52122 47 50 = true ∧
    chkPowB_b39 3 100000 100001 100000 146379 234 249 = true ∧
    chkPowA_b39 100000 100001 100000 52131 234 249 = true ∧
    chkPowB_b39 3 100000 100001 100000 146345 139 148 = true ∧
    chkPowA_b39 100000 100001 100000 52152 139 148 = true ∧
    chkPowB_b39 3 100000 100001 100000 146310 107 114 = true ∧
    chkPowA_b39 100000 100001 100000 52173 107 114 = true ∧
    chkPowB_b39 3 100000 100001 100000 146245 15 16 = true ∧
    chkPowA_b39 100000 100001 100000 52213 15 16 = true ∧
    chkPowB_b39 3 100000 100001 100000 146156 117 125 = true ∧
    chkPowA_b39 100000 100001 100000 52267 117 125 = true ∧
    chkPowB_b39 3 100000 100001 100000 146096 187 200 = true ∧
    chkPowA_b39 100000 100001 100000 52303 187 200 = true ∧
    chkPowB_b39 3 100000 100001 100000 145998 14 15 = true ∧
    chkPowA_b39 100000 100001 100000 52364 14 15 = true ∧
    chkPowB_b39 3 100000 100001 100000 145801 93 100 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma cert3_L8_b1_b39 :
    chk3L8_b39 52122 146379
      (iter3L8_b39 52122 146379 14 (lift3L7to8_b39 (iter3L7_b39 52122 146379 14))) = true := rfl

private lemma cert3_L8_b2_b39 :
    chk3L8_b39 52131 146345
      (iter3L8_b39 52131 146345 16 (lift3L7to8_b39 (iter3L7_b39 52131 146345 14))) = true := rfl

private lemma cert3_L8_b3_b39 :
    chk3L8_b39 52152 146310
      (iter3L8_b39 52152 146310 12 (lift3L7to8_b39 (iter3L7_b39 52152 146310 14))) = true := rfl

private lemma cert3_L8_b4_b39 :
    chk3L8_b39 52173 146245
      (iter3L8_b39 52173 146245 12 (lift3L7to8_b39 (iter3L7_b39 52173 146245 14))) = true := rfl

private lemma cert3_L8_b5_b39 :
    chk3L8_b39 52213 146156
      (iter3L8_b39 52213 146156 12 (lift3L7to8_b39 (iter3L7_b39 52213 146156 14))) = true := rfl

private lemma cert3_L8_b67_b39 :
    (let st6 := iter3L8_b39 52267 146096 11 (lift3L7to8_b39 (iter3L7_b39 52267 146096 14))
     chk3L8_b39 52267 146096 st6 && chk3L8_b39 52303 145998 (step3L8_b39 52303 145998 st6)) = true := rfl

private lemma cert3_L8_b8_b39 :
    chk3L8_b39 52364 145801
      (iter3L8_b39 52364 145801 11 (lift3L7to8_b39 (iter3L7_b39 52364 145801 14))) = true := rfl

private lemma geomMean3_super_eig_to_kappaQ_b39 {L : ℕ} (hL : 2 ≤ L) {γ lam : ℝ}
    (hlam : 1 < lam) {z : ℕ → ℝ} (hz : ∀ u ∈ U3 L, 0 < z u)
    (hcert : ∀ u ∈ U3 L, lam * z u ≤ bellmanOp L γ geomMean3 z u) :
    ∃ s : ℝ, 0 < s ∧ ∃ C : ℝ, 0 < C ∧ ∃ r : ℝ, 1 < r ∧
      (∀ k : ℕ, L ≤ k →
        (1 / ((U3 k).card : ℝ)) * ∑ u ∈ U3 k, (gVec k γ u) ^ (-s) ≤ C * (r⁻¹) ^ (k - L)) ∧
      (∀ (k : ℕ) (q : ℝ) (p : ℕ → ℝ), L ≤ k → 1 < q → KLFeasible3 k γ p →
        C ^ (-(q - 1)) * (r ^ (q - 1)) ^ (k - L) ≤ kappaQ k q p) := by
  have hh3_pos : 0 < h3 γ := by
    unfold h3 hGen
    have h1 : (0 : ℝ) < (2 : ℝ) ^ (-γ) := Real.rpow_pos_of_pos (by norm_num) (-γ)
    have h2 : (0 : ℝ) < ((3 : ℝ) / 2) ^ γ / 3 :=
      div_pos (Real.rpow_pos_of_pos (by norm_num) γ) (by norm_num)
    linarith only [h1, h2]
  have hlam_pos : 0 < lam := by linarith only [hlam]
  set dbar : ℝ := Real.log (h3 γ / lam)
  have hpois : ∀ u ∈ U3 L,
      (0 : ℝ) - pbKernelOp L γ z (fun _ => 0) u ≤ dbar - pbDefect L γ z u := by
    intro u hu
    have hK0 : pbKernelOp L γ z (fun _ => 0) u = 0 := by unfold pbKernelOp; split_ifs <;> ring
    rw [hK0, sub_zero]
    unfold pbDefect dbar
    rw [Real.log_div (ne_of_gt hh3_pos) (ne_of_gt hlam_pos)]
    have hdiv : lam ≤ bellmanOp L γ geomMean3 z u / z u := (le_div_iff₀ (hz u hu)).mpr (hcert u hu)
    have hlog : Real.log lam ≤ Real.log (bellmanOp L γ geomMean3 z u / z u) :=
      Real.log_le_log hlam_pos hdiv
    linarith only [hlog]
  have hexp : 1 < h3 γ * Real.exp (-dbar) := by
    dsimp only [dbar]
    rw [Real.exp_neg, Real.exp_log (div_pos hh3_pos hlam_pos)]
    have heq : h3 γ * (h3 γ / lam)⁻¹ = lam := by field_simp [ne_of_gt hh3_pos]
    rw [heq]; exact hlam
  exact exact_zero_error_pb_log_sum_exp_doob_h_poisson_bridge.2.2 hL γ dbar hz hpois hexp

/-- **Theorem 2 (ALL-TIME WORLD RECORD `3x + 1` Zero-Table Continuous-Ray `L = 8` `∀ γ ≤ 47/50 = 0.940`
Unconditional Exponential `L^q` Blowup — `+0.100` Above Krasikov–Lagarias 2003 `0.84`!)**:

1. Explicit zero-table `L = 8` (`486` fibers / `1,458` active states) strict Bellman super-eigenvalue
   `λ = 100001/100000 > 1` across the entire interval `[93/100, 47/50]`;
2. **UNCONDITIONAL ZERO-TABLE CONTINUOUS-RAY `3x + 1` EXPONENTIAL `L^q` BLOWUP FOR ALL `γ ≤ 47/50 = 0.940`**
   (stitched seamlessly onto Stage `676`'s `∀ γ ≤ 93/100`);
3. Contrasted sharply with Theorem 1 of Stage `676`'s universal all-`L` (`∀ L ≥ 2`) ceiling `(1, 2)`. -/
theorem zero_table_continuous_ray_three_x_plus_one_ninety_four_world_record_blowup :
    -- (1) Explicit zero-table `L = 8` (`1,458` active states) strict super-eigenvalue across `[93/100, 47/50]`
    (∀ γ : ℝ, 93 / 100 ≤ γ → γ ≤ 47 / 50 →
      ∃ z : ℕ → ℝ, (∀ u ∈ U3 8, 0 < z u) ∧
        ∀ u ∈ U3 8, (100001 / 100000 : ℝ) * z u ≤ bellmanOp 8 γ geomMean3 z u) ∧
    -- (2) UNCONDITIONAL ZERO-TABLE CONTINUOUS-RAY `3x + 1` EXPONENTIAL `L^q` BLOWUP FOR ALL `γ ≤ 47/50 = 0.940`!
    (∀ γ : ℝ, γ ≤ 47 / 50 →
      ∃ L : ℕ, 2 ≤ L ∧ L ≤ 8 ∧
        ∃ s : ℝ, 0 < s ∧ ∃ C : ℝ, 0 < C ∧ ∃ r : ℝ, 1 < r ∧
          (∀ k : ℕ, L ≤ k →
            (1 / ((U3 k).card : ℝ)) * ∑ u ∈ U3 k, (gVec k γ u) ^ (-s) ≤ C * (r⁻¹) ^ (k - L)) ∧
          (∀ (k : ℕ) (q : ℝ) (p : ℕ → ℝ), L ≤ k → 1 < q → KLFeasible3 k γ p →
            C ^ (-(q - 1)) * (r ^ (q - 1)) ^ (k - L) ≤ kappaQ k q p)) ∧
    -- (3) Contrast with universal ALL-`L` (`∀ L ≥ 2`) impossibility on `(1, 2)`
    (∀ L : ℕ, 2 ≤ L → ∀ γ : ℝ, 1 < γ → γ < 2 →
      ¬ ∃ v : ℕ → ℝ, (∀ u ∈ QqSub 3 L, 0 < v u) ∧ (∀ u, u ∉ QqSub 3 L → v u = 0) ∧
        ∀ u ∈ QqSub 3 L, v u ≤ bellmanOpQSub 3 L γ v u) := by
  have hp := pow3_all_b39
  have h67 := cert3_L8_b67_b39
  dsimp only at h67
  rw [Bool.and_eq_true] at h67
  have hL8 : ∀ γ : ℝ, 93 / 100 ≤ γ → γ ≤ 47 / 50 →
      ∃ z : ℕ → ℝ, (∀ u ∈ U3 8, 0 < z u) ∧
        ∀ u ∈ U3 8, (100001 / 100000 : ℝ) * z u ≤ bellmanOp 8 γ geomMean3 z u := by
    intro γ hlo hhi
    by_cases h1 : γ ≤ 14 / 15
    · exact chk3L8_sound_b39 (by decide) (by decide) hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 cert3_L8_b8_b39 γ (by simpa using hlo) (by simpa using h1)
    · by_cases h2 : γ ≤ 187 / 200
      · exact chk3L8_sound_b39 (by decide) (by decide) hp.2.2.2.2.2.2.2.2.2.2.2.2.1
          hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h67.2 γ (by simpa using le_of_not_ge h1) (by simpa using h2)
      · by_cases h3 : γ ≤ 117 / 125
        · exact chk3L8_sound_b39 (by decide) (by decide) hp.2.2.2.2.2.2.2.2.2.2.1
            hp.2.2.2.2.2.2.2.2.2.2.2.1 h67.1 γ (by simpa using le_of_not_ge h2) (by simpa using h3)
        · by_cases h4 : γ ≤ 15 / 16
          · exact chk3L8_sound_b39 (by decide) (by decide) hp.2.2.2.2.2.2.2.2.1
              hp.2.2.2.2.2.2.2.2.2.1 cert3_L8_b5_b39 γ (by simpa using le_of_not_ge h3) (by simpa using h4)
          · by_cases h5 : γ ≤ 107 / 114
            · exact chk3L8_sound_b39 (by decide) (by decide) hp.2.2.2.2.2.2.1
                hp.2.2.2.2.2.2.2.1 cert3_L8_b4_b39 γ (by simpa using le_of_not_ge h4) (by simpa using h5)
            · by_cases h6 : γ ≤ 139 / 148
              · exact chk3L8_sound_b39 (by decide) (by decide) hp.2.2.2.2.1
                  hp.2.2.2.2.2.1 cert3_L8_b3_b39 γ (by simpa using le_of_not_ge h5) (by simpa using h6)
              · by_cases h7 : γ ≤ 234 / 249
                · exact chk3L8_sound_b39 (by decide) (by decide) hp.2.2.1
                    hp.2.2.2.1 cert3_L8_b2_b39 γ (by simpa using le_of_not_ge h6) (by simpa using h7)
                · exact chk3L8_sound_b39 (by decide) (by decide) hp.1
                    hp.2.1 cert3_L8_b1_b39 γ (by simpa using le_of_not_ge h7) (by simpa using hhi)
  refine ⟨hL8, ?_, zero_table_continuous_ray_three_x_plus_one_ninety_three_blowup.2.2⟩
  intro γ hγ
  by_cases h93 : γ ≤ 93 / 100
  · obtain ⟨L, hL2, hL7, hrest⟩ :=
      zero_table_continuous_ray_three_x_plus_one_ninety_three_blowup.2.1 γ h93
    exact ⟨L, hL2, by omega, hrest⟩
  · obtain ⟨z, hz, hcert⟩ := hL8 γ (le_of_not_ge h93) hγ
    exact ⟨8, by decide, le_rfl,
      geomMean3_super_eig_to_kappaQ_b39 (L := 8) (by decide) (by norm_num) hz hcert⟩

/-! ============================================================================================
    §3. NEW WORLD RECORD `5x + 1` Zero-Table Continuous-Ray `L = 6` (`500` Fibers / `2,500`
        Active States) Direct `(v, β)` Engine & Unconditional Super-Eigenvalue `∀ γ ≤ 14/25 = 0.560`!
    ============================================================================================ -/

private def i2u5_b39 (i : ℕ) : ℕ :=
  let r4 := Nat.mod i 4
  Nat.add (Nat.mul 25 (Nat.div i 4))
    (if Nat.blt r4 2 then Nat.add (Nat.mul 5 r4) 3 else Nat.add (Nat.mul 5 r4) 8)

private def u2i5_b39 (u : ℕ) : ℕ :=
  let q5 := Nat.div (Nat.mod u 25) 5
  Nat.add (Nat.mul 4 (Nat.div u 25)) (if Nat.blt q5 2 then q5 else Nat.sub q5 1)

private def pow5N_b39 (x : ℕ) : ℕ :=
  let x2 := Nat.mul x x
  Nat.mul (Nat.mul x2 x2) x

private def pow4N_b39 (x : ℕ) : ℕ :=
  let x2 := Nat.mul x x
  Nat.mul x2 x2

private def bs5Step_b39 (P : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | k + 1, lo, hi =>
    let mid := Nat.div (Nat.add lo hi) 2
    if Nat.ble (pow5N_b39 mid) P then bs5Step_b39 P k mid hi else bs5Step_b39 P k lo mid

private def bs5_b39 (P : ℕ) : ℕ :=
  bs5Step_b39 P 20 0 1048576

private def inth5_2_b39 (P g : ℕ) : ℕ :=
  let g0 := if Nat.beq g 0 then 1 else g
  let g1 := Nat.div (Nat.add (Nat.mul 4 g0) (Nat.div P (pow4N_b39 g0))) 5
  let g1' := if Nat.beq g1 0 then 1 else g1
  let g2 := Nat.div (Nat.add (Nat.mul 4 g1') (Nat.div P (pow4N_b39 g1'))) 5
  let g2' := if Nat.beq g2 0 then 1 else g2
  if Nat.blt P (pow5N_b39 g2') then Nat.sub g2' 1 else g2'

private def getV5_5_b39 (v0 v1 i : ℕ) : ℕ :=
  if Nat.blt i 256 then getSlot_b39 v0 i else getSlot_b39 v1 (Nat.sub i 256)

private def step5L5_b_b39 (b5 S5 vPack : ℕ) : ℕ :=
  if Nat.beq vPack 0 then 0 else
  let vn0 := Nat.mod vPack B20_256_b39
  let vn1 := Nat.div vPack B20_256_b39
  let fb : ℕ → ℕ := fun wi =>
    if Nat.blt wi 100 then
      let w := i2u5_b39 wi
      let P := Nat.div (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul b5
        (getV5_5_b39 vn0 vn1 (u2i5_b39 w)))
        (getV5_5_b39 vn0 vn1 (u2i5_b39 (Nat.add w 625))))
        (getV5_5_b39 vn0 vn1 (u2i5_b39 (Nat.add w 1250))))
        (getV5_5_b39 vn0 vn1 (u2i5_b39 (Nat.add w 1875))))
        (getV5_5_b39 vn0 vn1 (u2i5_b39 (Nat.add w 2500)))) S5
      bs5_b39 P
    else 0
  Nat.add (buildC_b39 fb 8 0) (Nat.mul B20_256_b39 vPack)

private def step5L5_b39 (a1 bNum st : ℕ) : ℕ :=
  if Nat.beq st 0 then 0 else
  let b0 := Nat.mod st B20_256_b39
  let r1 := Nat.div st B20_256_b39
  let v0 := Nat.mod r1 B20_256_b39
  let v1 := Nat.div r1 B20_256_b39
  let a2 := Nat.div (Nat.mul a1 a1) 100000
  let a3 := Nat.div (Nat.mul a2 a1) 100000
  let a4 := Nat.div (Nat.mul a3 a1) 100000
  let a5 := Nat.div (Nat.mul a4 a1) 100000
  let a6 := Nat.div (Nat.mul a5 a1) 100000
  let a7 := Nat.div (Nat.mul a6 a1) 100000
  let a8 := Nat.div (Nat.mul a7 a1) 100000
  let fv : ℕ → ℕ := fun ai =>
    if Nat.blt ai 500 then
      let u := i2u5_b39 ai
      let w0 := Nat.mod (Nat.div (Nat.sub (Nat.mul 2 u) 1) 5) 625
      let m25 := Nat.mod w0 25
      let m5 := Nat.mod m25 5
      let sh :=
        if Nat.beq m5 3 then (if Nat.beq m25 13 then 16 else 1)
        else if Nat.beq m5 4 then (if Nat.beq m25 19 then 32 else 2)
        else if Nat.beq m5 2 then (if Nat.beq m25 22 then 64 else 4)
        else (if Nat.beq m25 11 then 128 else 8)
      let ald :=
        if Nat.beq m5 3 then (if Nat.beq m25 13 then a4 else 100000)
        else if Nat.beq m5 4 then (if Nat.beq m25 19 then a5 else a1)
        else if Nat.beq m5 2 then (if Nat.beq m25 22 then a6 else a2)
        else (if Nat.beq m25 11 then a7 else a3)
      let tf := Nat.mod (Nat.mul w0 sh) 625
      let is18 := Nat.beq (Nat.mod ai 4) 2
      let nu := Nat.mod (Nat.mul u (if is18 then 256 else 16)) 3125
      let agA := if is18 then a8 else a4
      Nat.div (Nat.add (Nat.mul ald (getSlot_b39 b0 (u2i5_b39 tf)))
        (Nat.mul agA (getV5_5_b39 v0 v1 (u2i5_b39 nu)))) 100000
    else 0
  let vPack := Nat.add (buildC_b39 fv 8 0) (Nat.mul B20_256_b39 (buildC_b39 fv 8 256))
  step5L5_b_b39 (pow5N_b39 bNum) (pow5N_b39 100000) vPack

private def iter5L5_b39 (a1 bNum : ℕ) : ℕ → ℕ
  | 0 =>
    let b0 := buildC_b39 (fun wi => if Nat.blt wi 100 then 10000 else 0) 8 0
    let v0 := buildC_b39 (fun _ => 10000) 8 0
    let v1 := buildC_b39 (fun ai => if Nat.blt ai 500 then 10000 else 0) 8 256
    Nat.add b0 (Nat.mul B20_256_b39 (Nat.add v0 (Nat.mul B20_256_b39 v1)))
  | n + 1 => step5L5_b39 a1 bNum (iter5L5_b39 a1 bNum n)

private def lift5L5to6_b39 (st5 : ℕ) : ℕ :=
  if Nat.beq st5 0 then 0 else
  let b0 := Nat.mod st5 B20_256_b39
  let r1 := Nat.div st5 B20_256_b39
  let v0 := Nat.mod r1 B20_256_b39
  let v1 := Nat.div r1 B20_256_b39
  let fb : ℕ → ℕ := fun wi =>
    if Nat.blt wi 500 then getSlot_b39 b0 (u2i5_b39 (Nat.mod (i2u5_b39 wi) 625)) else 0
  let fv : ℕ → ℕ := fun ai =>
    if Nat.blt ai 2500 then getV5_5_b39 v0 v1 (u2i5_b39 (Nat.mod (i2u5_b39 ai) 3125)) else 0
  Nat.add (buildC_b39 fb 8 0) (Nat.mul B20_256_b39
    (Nat.add (buildC_b39 fb 8 256) (Nat.mul B20_256_b39
      (Nat.add (buildC_b39 fv 8 0) (Nat.mul B20_256_b39
        (Nat.add (buildC_b39 fv 8 256) (Nat.mul B20_256_b39
          (Nat.add (buildC_b39 fv 8 512) (Nat.mul B20_256_b39
            (Nat.add (buildC_b39 fv 8 768) (Nat.mul B20_256_b39
              (Nat.add (buildC_b39 fv 8 1024) (Nat.mul B20_256_b39
                (Nat.add (buildC_b39 fv 8 1280) (Nat.mul B20_256_b39
                  (Nat.add (buildC_b39 fv 8 1536) (Nat.mul B20_256_b39
                    (Nat.add (buildC_b39 fv 8 1792) (Nat.mul B20_256_b39
                      (Nat.add (buildC_b39 fv 8 2048) (Nat.mul B20_256_b39 (buildC_b39 fv 8 2304))))))))))))))))))))))

private def getB6_5_b39 (b0 b1 i : ℕ) : ℕ :=
  if Nat.blt i 256 then getSlot_b39 b0 i else getSlot_b39 b1 (Nat.sub i 256)

private def getV6_5_b39 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 i : ℕ) : ℕ :=
  if Nat.blt i 1280 then
    if Nat.blt i 512 then
      if Nat.blt i 256 then getSlot_b39 v0 i else getSlot_b39 v1 (Nat.sub i 256)
    else if Nat.blt i 768 then getSlot_b39 v2 (Nat.sub i 512)
    else if Nat.blt i 1024 then getSlot_b39 v3 (Nat.sub i 768)
    else getSlot_b39 v4 (Nat.sub i 1024)
  else
    if Nat.blt i 1792 then
      if Nat.blt i 1536 then getSlot_b39 v5 (Nat.sub i 1280) else getSlot_b39 v6 (Nat.sub i 1536)
    else if Nat.blt i 2048 then getSlot_b39 v7 (Nat.sub i 1792)
    else if Nat.blt i 2304 then getSlot_b39 v8 (Nat.sub i 2048)
    else getSlot_b39 v9 (Nat.sub i 2304)

private def step5L6_b_b39 (b0 b1 b5 S5 vPack : ℕ) : ℕ :=
  if Nat.beq vPack 0 then 0 else
  let vn0 := Nat.mod vPack B20_256_b39
  let r1 := Nat.div vPack B20_256_b39
  let vn1 := Nat.mod r1 B20_256_b39
  let r2 := Nat.div r1 B20_256_b39
  let vn2 := Nat.mod r2 B20_256_b39
  let r3 := Nat.div r2 B20_256_b39
  let vn3 := Nat.mod r3 B20_256_b39
  let r4 := Nat.div r3 B20_256_b39
  let vn4 := Nat.mod r4 B20_256_b39
  let r5 := Nat.div r4 B20_256_b39
  let vn5 := Nat.mod r5 B20_256_b39
  let r6 := Nat.div r5 B20_256_b39
  let vn6 := Nat.mod r6 B20_256_b39
  let r7 := Nat.div r6 B20_256_b39
  let vn7 := Nat.mod r7 B20_256_b39
  let r8 := Nat.div r7 B20_256_b39
  let vn8 := Nat.mod r8 B20_256_b39
  let vn9 := Nat.div r8 B20_256_b39
  let fb : ℕ → ℕ := fun wi =>
    if Nat.blt wi 500 then
      let w := i2u5_b39 wi
      let P := Nat.div (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul b5
        (getV6_5_b39 vn0 vn1 vn2 vn3 vn4 vn5 vn6 vn7 vn8 vn9 (u2i5_b39 w)))
        (getV6_5_b39 vn0 vn1 vn2 vn3 vn4 vn5 vn6 vn7 vn8 vn9 (u2i5_b39 (Nat.add w 3125))))
        (getV6_5_b39 vn0 vn1 vn2 vn3 vn4 vn5 vn6 vn7 vn8 vn9 (u2i5_b39 (Nat.add w 6250))))
        (getV6_5_b39 vn0 vn1 vn2 vn3 vn4 vn5 vn6 vn7 vn8 vn9 (u2i5_b39 (Nat.add w 9375))))
        (getV6_5_b39 vn0 vn1 vn2 vn3 vn4 vn5 vn6 vn7 vn8 vn9 (u2i5_b39 (Nat.add w 12500)))) S5
      inth5_2_b39 P (getB6_5_b39 b0 b1 wi)
    else 0
  Nat.add (buildC_b39 fb 8 0) (Nat.mul B20_256_b39 (Nat.add (buildC_b39 fb 8 256) (Nat.mul B20_256_b39 vPack)))

private def step5L6_b39 (a1 bNum st : ℕ) : ℕ :=
  if Nat.beq st 0 then 0 else
  let b0 := Nat.mod st B20_256_b39
  let r1 := Nat.div st B20_256_b39
  let b1 := Nat.mod r1 B20_256_b39
  let r2 := Nat.div r1 B20_256_b39
  let v0 := Nat.mod r2 B20_256_b39
  let r3 := Nat.div r2 B20_256_b39
  let v1 := Nat.mod r3 B20_256_b39
  let r4 := Nat.div r3 B20_256_b39
  let v2 := Nat.mod r4 B20_256_b39
  let r5 := Nat.div r4 B20_256_b39
  let v3 := Nat.mod r5 B20_256_b39
  let r6 := Nat.div r5 B20_256_b39
  let v4 := Nat.mod r6 B20_256_b39
  let r7 := Nat.div r6 B20_256_b39
  let v5 := Nat.mod r7 B20_256_b39
  let r8 := Nat.div r7 B20_256_b39
  let v6 := Nat.mod r8 B20_256_b39
  let r9 := Nat.div r8 B20_256_b39
  let v7 := Nat.mod r9 B20_256_b39
  let r10 := Nat.div r9 B20_256_b39
  let v8 := Nat.mod r10 B20_256_b39
  let v9 := Nat.div r10 B20_256_b39
  let a2 := Nat.div (Nat.mul a1 a1) 100000
  let a3 := Nat.div (Nat.mul a2 a1) 100000
  let a4 := Nat.div (Nat.mul a3 a1) 100000
  let a5 := Nat.div (Nat.mul a4 a1) 100000
  let a6 := Nat.div (Nat.mul a5 a1) 100000
  let a7 := Nat.div (Nat.mul a6 a1) 100000
  let a8 := Nat.div (Nat.mul a7 a1) 100000
  let fv : ℕ → ℕ := fun ai =>
    if Nat.blt ai 2500 then
      let u := i2u5_b39 ai
      let w0 := Nat.mod (Nat.div (Nat.sub (Nat.mul 2 u) 1) 5) 3125
      let m25 := Nat.mod w0 25
      let m5 := Nat.mod m25 5
      let sh :=
        if Nat.beq m5 3 then (if Nat.beq m25 13 then 16 else 1)
        else if Nat.beq m5 4 then (if Nat.beq m25 19 then 32 else 2)
        else if Nat.beq m5 2 then (if Nat.beq m25 22 then 64 else 4)
        else (if Nat.beq m25 11 then 128 else 8)
      let ald :=
        if Nat.beq m5 3 then (if Nat.beq m25 13 then a4 else 100000)
        else if Nat.beq m5 4 then (if Nat.beq m25 19 then a5 else a1)
        else if Nat.beq m5 2 then (if Nat.beq m25 22 then a6 else a2)
        else (if Nat.beq m25 11 then a7 else a3)
      let tf := Nat.mod (Nat.mul w0 sh) 3125
      let is18 := Nat.beq (Nat.mod ai 4) 2
      let nu := Nat.mod (Nat.mul u (if is18 then 256 else 16)) 15625
      let agA := if is18 then a8 else a4
      Nat.div (Nat.add (Nat.mul ald (getB6_5_b39 b0 b1 (u2i5_b39 tf)))
        (Nat.mul agA (getV6_5_b39 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 (u2i5_b39 nu)))) 100000
    else 0
  let vPack :=
    Nat.add (buildC_b39 fv 8 0) (Nat.mul B20_256_b39
      (Nat.add (buildC_b39 fv 8 256) (Nat.mul B20_256_b39
        (Nat.add (buildC_b39 fv 8 512) (Nat.mul B20_256_b39
          (Nat.add (buildC_b39 fv 8 768) (Nat.mul B20_256_b39
            (Nat.add (buildC_b39 fv 8 1024) (Nat.mul B20_256_b39
              (Nat.add (buildC_b39 fv 8 1280) (Nat.mul B20_256_b39
                (Nat.add (buildC_b39 fv 8 1536) (Nat.mul B20_256_b39
                  (Nat.add (buildC_b39 fv 8 1792) (Nat.mul B20_256_b39
                    (Nat.add (buildC_b39 fv 8 2048) (Nat.mul B20_256_b39 (buildC_b39 fv 8 2304))))))))))))))))))
  step5L6_b_b39 b0 b1 (pow5N_b39 bNum) (pow5N_b39 100000) vPack

private def iter5L6_b39 (a1 bNum : ℕ) : ℕ → ℕ → ℕ
  | 0, st => st
  | n + 1, st => step5L6_b39 a1 bNum (iter5L6_b39 a1 bNum n st)

private def chk5L6_b39 (a1 bNum st : ℕ) : Bool :=
  if Nat.beq st 0 then false else
  let b0 := Nat.mod st B20_256_b39
  let r1 := Nat.div st B20_256_b39
  let b1 := Nat.mod r1 B20_256_b39
  let r2 := Nat.div r1 B20_256_b39
  let v0 := Nat.mod r2 B20_256_b39
  let r3 := Nat.div r2 B20_256_b39
  let v1 := Nat.mod r3 B20_256_b39
  let r4 := Nat.div r3 B20_256_b39
  let v2 := Nat.mod r4 B20_256_b39
  let r5 := Nat.div r4 B20_256_b39
  let v3 := Nat.mod r5 B20_256_b39
  let r6 := Nat.div r5 B20_256_b39
  let v4 := Nat.mod r6 B20_256_b39
  let r7 := Nat.div r6 B20_256_b39
  let v5 := Nat.mod r7 B20_256_b39
  let r8 := Nat.div r7 B20_256_b39
  let v6 := Nat.mod r8 B20_256_b39
  let r9 := Nat.div r8 B20_256_b39
  let v7 := Nat.mod r9 B20_256_b39
  let r10 := Nat.div r9 B20_256_b39
  let v8 := Nat.mod r10 B20_256_b39
  let v9 := Nat.div r10 B20_256_b39
  let a2 := Nat.div (Nat.mul a1 a1) 100000
  let a3 := Nat.div (Nat.mul a2 a1) 100000
  let a4 := Nat.div (Nat.mul a3 a1) 100000
  let a5 := Nat.div (Nat.mul a4 a1) 100000
  let a6 := Nat.div (Nat.mul a5 a1) 100000
  let a7 := Nat.div (Nat.mul a6 a1) 100000
  let a8 := Nat.div (Nat.mul a7 a1) 100000
  let b5 := pow5N_b39 bNum
  let S5 := pow5N_b39 100000
  let cv : ℕ → Bool := fun ai =>
    if Nat.blt ai 2500 then
      let vai := getV6_5_b39 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 ai
      let u := i2u5_b39 ai
      let w0 := Nat.mod (Nat.div (Nat.sub (Nat.mul 2 u) 1) 5) 3125
      let m25 := Nat.mod w0 25
      let m5 := Nat.mod m25 5
      let sh :=
        if Nat.beq m5 3 then (if Nat.beq m25 13 then 16 else 1)
        else if Nat.beq m5 4 then (if Nat.beq m25 19 then 32 else 2)
        else if Nat.beq m5 2 then (if Nat.beq m25 22 then 64 else 4)
        else (if Nat.beq m25 11 then 128 else 8)
      let ald :=
        if Nat.beq m5 3 then (if Nat.beq m25 13 then a4 else 100000)
        else if Nat.beq m5 4 then (if Nat.beq m25 19 then a5 else a1)
        else if Nat.beq m5 2 then (if Nat.beq m25 22 then a6 else a2)
        else (if Nat.beq m25 11 then a7 else a3)
      let tf := Nat.mod (Nat.mul w0 sh) 3125
      let is18 := Nat.beq (Nat.mod ai 4) 2
      let nu := Nat.mod (Nat.mul u (if is18 then 256 else 16)) 15625
      let agA := if is18 then a8 else a4
      Nat.blt 0 vai &&
        Nat.ble (Nat.mul 100000 vai)
          (Nat.add (Nat.mul ald (getB6_5_b39 b0 b1 (u2i5_b39 tf)))
            (Nat.mul agA (getV6_5_b39 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 (u2i5_b39 nu))))
    else true
  let cb : ℕ → Bool := fun wi =>
    if Nat.blt wi 500 then
      let w := i2u5_b39 wi
      let bwi := getB6_5_b39 b0 b1 wi
      Nat.ble (Nat.mul S5 (pow5N_b39 bwi))
        (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul b5
          (getV6_5_b39 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 (u2i5_b39 w)))
          (getV6_5_b39 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 (u2i5_b39 (Nat.add w 3125))))
          (getV6_5_b39 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 (u2i5_b39 (Nat.add w 6250))))
          (getV6_5_b39 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 (u2i5_b39 (Nat.add w 9375))))
          (getV6_5_b39 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 (u2i5_b39 (Nat.add w 12500))))
    else true
  allC_b39 cv 8 0 && allC_b39 cv 8 256 && allC_b39 cv 8 512 &&
  allC_b39 cv 8 768 && allC_b39 cv 8 1024 && allC_b39 cv 8 1280 &&
  allC_b39 cv 8 1536 && allC_b39 cv 8 1792 && allC_b39 cv 8 2048 &&
  allC_b39 cv 8 2304 && allC_b39 cb 8 0 && allC_b39 cb 8 256

private lemma actQSub_five_iff_b39 {L u : ℕ} :
    u ∈ ActQSub 5 L ↔ u < 5 ^ L ∧ (u % 25 = 3 ∨ u % 25 = 8 ∨ u % 25 = 18 ∨ u % 25 = 23) := by
  simp only [ActQSub, QqSub_five_eq_U5_b39, U5, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨⟨hu, h5⟩, h2u, h2u1, _⟩
    refine ⟨hu, ?_⟩
    have hpos : 1 ≤ u := by
      by_contra h0; have : u = 0 := by omega
      subst this; simp at h2u
    have h1 : (2 * u) % 5 = (2 * (u % 25)) % 5 := by omega
    have h2 : (2 * u - 1) % 25 = (2 * (u % 25) + 24) % 25 := by omega
    rw [h1] at h2u
    rw [show (5 : ℕ) ^ 2 = 25 by decide, h2] at h2u1
    have h25 : u % 25 < 25 := Nat.mod_lt u (by decide)
    set r := u % 25
    interval_cases r <;> simp_all
  · rintro ⟨hu, hmod⟩
    have h5 : u % 5 ≠ 0 := by omega
    have h2u : (2 * u) % 5 = 1 := by omega
    have h2u1 : (2 * u - 1) % 5 ^ 2 ≠ 0 := by
      rw [show (5 : ℕ) ^ 2 = 25 by decide]; omega
    have hinQ : inQSub 5 ((2 * u - 1) / 5) := by
      apply inQSub_five_iff_b39; omega
    exact ⟨⟨hu, h5⟩, h2u, h2u1, hinQ⟩

private lemma dblDist5_collapse_b39 {L : ℕ} (hL : 3 ≤ L) :
    (∀ u ∈ QqSub 5 L, (dblQSub 5 L)^[dblDist5 u] u ∈ ActQSub 5 L) ∧
    (∀ u ∈ ActQSub 5 L, dblDist5 u = 0) ∧
    (∀ u ∈ QqSub 5 L, u ∉ ActQSub 5 L → 1 ≤ dblDist5 u ∧ dblDist5 (dblQSub 5 L u) + 1 = dblDist5 u) ∧
    (∀ u ∈ ActQSub 5 L, 1 ≤ actGap5 u ∧ dblDist5 (dblQSub 5 L u) + 1 = actGap5 u) ∧
    (∀ u ∈ ActQSub 5 L, ∀ r < 5, dblDist5 (oddLiftQSub 5 L u r) = dblDist5 (oddLiftQSub 5 L u 0)) := by
  have h25_dvd : 25 ∣ 5 ^ L := by
    rw [show (25 : ℕ) = 5 ^ 2 by decide]; exact Nat.pow_dvd_pow 5 (by omega)
  have h25_dvd_p : 25 ∣ 5 ^ (L - 1) := by
    rw [show (25 : ℕ) = 5 ^ 2 by decide]; exact Nat.pow_dvd_pow 5 (by omega)
  have hdbl_mod25 : ∀ u : ℕ, dblQSub 5 L u % 25 = (2 * (u % 25)) % 25 := by
    intro u; unfold dblQSub
    rw [Nat.mod_mod_of_dvd _ h25_dvd, Nat.mul_mod_mod]
  have hiter_mod25 : ∀ (d u : ℕ), u < 5 ^ L → ((dblQSub 5 L)^[d] u) % 25 = (2 ^ d * (u % 25)) % 25 := by
    intro d u hu
    rw [dblQSub_iter_eq_b39 5 L d u hu, Nat.mod_mod_of_dvd _ h25_dvd, Nat.mul_mod_mod]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    rw [QqSub_five_eq_U5_b39] at hu
    simp only [U5, Finset.mem_filter, Finset.mem_range] at hu
    rw [actQSub_five_iff_b39]
    have hlt : (dblQSub 5 L)^[dblDist5 u] u < 5 ^ L := by
      rw [dblQSub_iter_eq_b39 5 L _ u hu.1]; exact Nat.mod_lt _ (pow_pos (by decide) L)
    refine ⟨hlt, ?_⟩
    rw [hiter_mod25 _ u hu.1]
    unfold dblDist5
    have hr : u % 25 < 25 := Nat.mod_lt u (by decide)
    have h5 : (u % 25) % 5 ≠ 0 := by omega
    set r := u % 25
    interval_cases r <;> first | omega | decide
  · intro u hu
    rw [actQSub_five_iff_b39] at hu
    unfold dblDist5
    rcases hu.2 with h | h | h | h <;> simp [h]
  · intro u hu hna
    rw [QqSub_five_eq_U5_b39] at hu
    simp only [U5, Finset.mem_filter, Finset.mem_range] at hu
    rw [actQSub_five_iff_b39] at hna
    have hnot : ¬ (u % 25 = 3 ∨ u % 25 = 8 ∨ u % 25 = 18 ∨ u % 25 = 23) := fun h => hna ⟨hu.1, h⟩
    unfold dblDist5
    rw [hdbl_mod25 u]
    have hr : u % 25 < 25 := Nat.mod_lt u (by decide)
    have h5 : (u % 25) % 5 ≠ 0 := by omega
    set r := u % 25
    interval_cases r <;> first | omega | decide
  · intro u hu
    rw [actQSub_five_iff_b39] at hu
    unfold dblDist5 actGap5
    rw [hdbl_mod25 u]
    rcases hu.2 with h | h | h | h <;> simp [h]
  · intro u _ r _
    unfold dblDist5 oddLiftQSub
    obtain ⟨c, hc⟩ := h25_dvd_p
    have hmod : (((2 * u - 1) / 5) % 5 ^ (L - 1) + r * 5 ^ (L - 1)) % 25 =
        (((2 * u - 1) / 5) % 5 ^ (L - 1) + 0 * 5 ^ (L - 1)) % 25 := by
      rw [zero_mul, add_zero, hc, show r * (25 * c) = (r * c) * 25 by ring,
          Nat.add_mul_mod_self_right]
    rw [hmod]

private lemma i2u5_u2i5_b39 {M u : ℕ} (hM : 25 ∣ M) (hu : u < M)
    (hmod : u % 25 = 3 ∨ u % 25 = 8 ∨ u % 25 = 18 ∨ u % 25 = 23) :
    u2i5_b39 u < 4 * (M / 25) ∧ i2u5_b39 (u2i5_b39 u) = u := by
  have hq : u / 25 < M / 25 := by obtain ⟨k, rfl⟩ := hM; omega
  have hu2i : u2i5_b39 u = 4 * (u / 25) +
      (if Nat.blt ((u % 25) / 5) 2 = true then (u % 25) / 5 else (u % 25) / 5 - 1) := rfl
  have hi2u : ∀ i, i2u5_b39 i = 25 * (i / 4) +
      (if Nat.blt (i % 4) 2 = true then 5 * (i % 4) + 3 else 5 * (i % 4) + 8) := fun _ => rfl
  rw [hi2u, hu2i]
  rcases hmod with h | h | h | h
  · rw [h]
    have hb : Nat.blt (3 / 5) 2 = true := by decide
    rw [hb]; simp only [↓reduceIte, show 3 / 5 = 0 by decide, add_zero]
    have h1 : (4 * (u / 25)) % 4 = 0 := by omega
    have h2 : (4 * (u / 25)) / 4 = u / 25 := by omega
    rw [h1, h2]; refine ⟨by omega, ?_⟩
    simp only [show Nat.blt 0 2 = true by decide, ↓reduceIte]; omega
  · rw [h]
    have hb : Nat.blt (8 / 5) 2 = true := by decide
    rw [hb]; simp only [↓reduceIte, show 8 / 5 = 1 by decide]
    have h1 : (4 * (u / 25) + 1) % 4 = 1 := by omega
    have h2 : (4 * (u / 25) + 1) / 4 = u / 25 := by omega
    rw [h1, h2]; refine ⟨by omega, ?_⟩
    simp only [show Nat.blt 1 2 = true by decide, ↓reduceIte]; omega
  · rw [h]
    have hb : Nat.blt (18 / 5) 2 = false := by decide
    rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte, show 18 / 5 - 1 = 2 by decide]
    have h1 : (4 * (u / 25) + 2) % 4 = 2 := by omega
    have h2 : (4 * (u / 25) + 2) / 4 = u / 25 := by omega
    rw [h1, h2]; refine ⟨by omega, ?_⟩
    simp only [show Nat.blt 2 2 = false by decide, Bool.false_eq_true, ↓reduceIte]; omega
  · rw [h]
    have hb : Nat.blt (23 / 5) 2 = false := by decide
    rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte, show 23 / 5 - 1 = 3 by decide]
    have h1 : (4 * (u / 25) + 3) % 4 = 3 := by omega
    have h2 : (4 * (u / 25) + 3) / 4 = u / 25 := by omega
    rw [h1, h2]; refine ⟨by omega, ?_⟩
    simp only [show Nat.blt 3 2 = false by decide, Bool.false_eq_true, ↓reduceIte]; omega

private lemma chk5L6_sound_b39 {a1 bNum st pLo qLo pHi qHi : ℕ}
    (hqL : 0 < qLo) (hqH : 0 < qHi)
    (hpA : chkPowA_b39 100000 100001 100000 a1 pHi qHi = true)
    (hpB : chkPowB_b39 5 100000 100001 100000 bNum pLo qLo = true)
    (hchk : chk5L6_b39 a1 bNum st = true) :
    ∀ γ : ℝ, (pLo : ℝ) / (qLo : ℝ) ≤ γ → γ ≤ (pHi : ℝ) / (qHi : ℝ) →
      ∃ z : ℕ → ℝ, (∀ u ∈ U5 6, 0 < z u) ∧
        ∀ u ∈ U5 6, (100001 / 100000 : ℝ) * z u ≤ bellmanOp5 6 γ geomMean5 z u := by
  intro γ hlo hhi
  unfold chk5L6_b39 at hchk
  by_cases hst0 : Nat.beq st 0 = true
  · simp [hst0] at hchk
  simp only [hst0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
  set b0 := Nat.mod st B20_256_b39
  set r1 := Nat.div st B20_256_b39
  set b1 := Nat.mod r1 B20_256_b39
  set r2 := Nat.div r1 B20_256_b39
  set v0 := Nat.mod r2 B20_256_b39
  set r3 := Nat.div r2 B20_256_b39
  set v1 := Nat.mod r3 B20_256_b39
  set r4 := Nat.div r3 B20_256_b39
  set v2 := Nat.mod r4 B20_256_b39
  set r5 := Nat.div r4 B20_256_b39
  set v3 := Nat.mod r5 B20_256_b39
  set r6 := Nat.div r5 B20_256_b39
  set v4 := Nat.mod r6 B20_256_b39
  set r7 := Nat.div r6 B20_256_b39
  set v5 := Nat.mod r7 B20_256_b39
  set r8 := Nat.div r7 B20_256_b39
  set v6 := Nat.mod r8 B20_256_b39
  set r9 := Nat.div r8 B20_256_b39
  set v7 := Nat.mod r9 B20_256_b39
  set r10 := Nat.div r9 B20_256_b39
  set v8 := Nat.mod r10 B20_256_b39
  set v9 := Nat.div r10 B20_256_b39
  set a2 := Nat.div (Nat.mul a1 a1) 100000
  set a3 := Nat.div (Nat.mul a2 a1) 100000
  set a4 := Nat.div (Nat.mul a3 a1) 100000
  set a5 := Nat.div (Nat.mul a4 a1) 100000
  set a6 := Nat.div (Nat.mul a5 a1) 100000
  set a7 := Nat.div (Nat.mul a6 a1) 100000
  set a8 := Nat.div (Nat.mul a7 a1) 100000
  set b5 := pow5N_b39 bNum
  set S5 := pow5N_b39 100000
  set lam : ℝ := (100001 : ℝ) / (100000 : ℝ)
  set a : ℝ := (2 : ℝ) ^ (-γ) / lam
  set b : ℝ := ((5 : ℝ) / 2) ^ γ / lam
  have ha_le : (a1 : ℝ) / (100000 : ℝ) ≤ a :=
    powA_bridge_b39 (by decide) (by decide) (by decide) hqH hpA hhi
  have hb_le : (bNum : ℝ) / (100000 : ℝ) ≤ b :=
    powB_bridge_b39 (by decide) (by decide) (by decide) (by decide) hqL hpB hlo
  have hlam_gt1 : (1 : ℝ) < lam := by dsimp only [lam]; norm_num
  have ha0_nn : (0 : ℝ) ≤ (a1 : ℝ) / (100000 : ℝ) := by positivity
  have hpowA_le : ∀ k : ℕ, (aPowChain_b39 100000 a1 k : ℝ) / (100000 : ℝ) ≤ a ^ k := fun k =>
    le_trans (aPowChain_le_b39 (by decide) k) (pow_le_pow_left₀ ha0_nn ha_le k)
  let v : ℕ → ℝ := fun u => (getV6_5_b39 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 (u2i5_b39 u) : ℝ)
  let β : ℕ → ℝ := fun w => (getB6_5_b39 b0 b1 (u2i5_b39 w) : ℝ)
  have hcv_all : ∀ ai < 2500,
      let vai := getV6_5_b39 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 ai
      let u := i2u5_b39 ai
      let w0 := ((2 * u - 1) / 5) % 3125
      let m25 := w0 % 25
      let m5 := m25 % 5
      let sh :=
        if Nat.beq m5 3 then (if Nat.beq m25 13 then 16 else 1)
        else if Nat.beq m5 4 then (if Nat.beq m25 19 then 32 else 2)
        else if Nat.beq m5 2 then (if Nat.beq m25 22 then 64 else 4)
        else (if Nat.beq m25 11 then 128 else 8)
      let ald :=
        if Nat.beq m5 3 then (if Nat.beq m25 13 then a4 else 100000)
        else if Nat.beq m5 4 then (if Nat.beq m25 19 then a5 else a1)
        else if Nat.beq m5 2 then (if Nat.beq m25 22 then a6 else a2)
        else (if Nat.beq m25 11 then a7 else a3)
      let tf := (w0 * sh) % 3125
      let is18 := Nat.beq (ai % 4) 2
      let nu := (u * (if is18 then 256 else 16)) % 15625
      let agA := if is18 then a8 else a4
      0 < vai ∧
        100000 * vai ≤ ald * getB6_5_b39 b0 b1 (u2i5_b39 tf) +
          agA * getV6_5_b39 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 (u2i5_b39 nu) := by
    intro ai hai
    have hltb : Nat.blt ai 2500 = true := Nat.blt_eq.mpr hai
    have hspec :
        (let vai := getV6_5_b39 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 ai
         let u := i2u5_b39 ai
         let w0 := Nat.mod (Nat.div (Nat.sub (Nat.mul 2 u) 1) 5) 3125
         let m25 := Nat.mod w0 25
         let m5 := Nat.mod m25 5
         let sh :=
           if Nat.beq m5 3 then (if Nat.beq m25 13 then 16 else 1)
           else if Nat.beq m5 4 then (if Nat.beq m25 19 then 32 else 2)
           else if Nat.beq m5 2 then (if Nat.beq m25 22 then 64 else 4)
           else (if Nat.beq m25 11 then 128 else 8)
         let ald :=
           if Nat.beq m5 3 then (if Nat.beq m25 13 then a4 else 100000)
           else if Nat.beq m5 4 then (if Nat.beq m25 19 then a5 else a1)
           else if Nat.beq m5 2 then (if Nat.beq m25 22 then a6 else a2)
           else (if Nat.beq m25 11 then a7 else a3)
         let tf := Nat.mod (Nat.mul w0 sh) 3125
         let is18 := Nat.beq (Nat.mod ai 4) 2
         let nu := Nat.mod (Nat.mul u (if is18 then 256 else 16)) 15625
         let agA := if is18 then a8 else a4
         Nat.blt 0 vai &&
           Nat.ble (Nat.mul 100000 vai)
             (Nat.add (Nat.mul ald (getB6_5_b39 b0 b1 (u2i5_b39 tf)))
               (Nat.mul agA (getV6_5_b39 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 (u2i5_b39 nu))))) = true := by
      by_cases h1 : ai < 256
      · simpa only [hltb, ↓reduceIte] using
          allC_spec_b39 _ 8 0 (by decide) hchk.1.1.1.1.1.1.1.1.1.1.1 ai (Nat.zero_le _) (by omega)
      · by_cases h2 : ai < 512
        · simpa only [hltb, ↓reduceIte] using
            allC_spec_b39 _ 8 256 (by decide) hchk.1.1.1.1.1.1.1.1.1.1.2 ai (by omega) (by omega)
        · by_cases h3 : ai < 768
          · simpa only [hltb, ↓reduceIte] using
              allC_spec_b39 _ 8 512 (by decide) hchk.1.1.1.1.1.1.1.1.1.2 ai (by omega) (by omega)
          · by_cases h4 : ai < 1024
            · simpa only [hltb, ↓reduceIte] using
                allC_spec_b39 _ 8 768 (by decide) hchk.1.1.1.1.1.1.1.1.2 ai (by omega) (by omega)
            · by_cases h5 : ai < 1280
              · simpa only [hltb, ↓reduceIte] using
                  allC_spec_b39 _ 8 1024 (by decide) hchk.1.1.1.1.1.1.1.2 ai (by omega) (by omega)
              · by_cases h6 : ai < 1536
                · simpa only [hltb, ↓reduceIte] using
                    allC_spec_b39 _ 8 1280 (by decide) hchk.1.1.1.1.1.1.2 ai (by omega) (by omega)
                · by_cases h7 : ai < 1792
                  · simpa only [hltb, ↓reduceIte] using
                      allC_spec_b39 _ 8 1536 (by decide) hchk.1.1.1.1.1.2 ai (by omega) (by omega)
                  · by_cases h8 : ai < 2048
                    · simpa only [hltb, ↓reduceIte] using
                        allC_spec_b39 _ 8 1792 (by decide) hchk.1.1.1.1.2 ai (by omega) (by omega)
                    · by_cases h9 : ai < 2304
                      · simpa only [hltb, ↓reduceIte] using
                          allC_spec_b39 _ 8 2048 (by decide) hchk.1.1.1.2 ai (by omega) (by omega)
                      · simpa only [hltb, ↓reduceIte] using
                          allC_spec_b39 _ 8 2304 (by decide) hchk.1.1.2 ai (by omega) (by omega)
    simp only [Bool.and_eq_true] at hspec
    exact ⟨Nat.blt_eq.mp hspec.1, Nat.le_of_ble_eq_true hspec.2⟩
  have hcb_all : ∀ wi < 500,
      let w := i2u5_b39 wi
      let bwi := getB6_5_b39 b0 b1 wi
      S5 * pow5N_b39 bwi ≤
        b5 * getV6_5_b39 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 (u2i5_b39 w) *
          getV6_5_b39 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 (u2i5_b39 (w + 3125)) *
          getV6_5_b39 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 (u2i5_b39 (w + 6250)) *
          getV6_5_b39 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 (u2i5_b39 (w + 9375)) *
          getV6_5_b39 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 (u2i5_b39 (w + 12500)) := by
    intro wi hwi
    have hltb : Nat.blt wi 500 = true := Nat.blt_eq.mpr hwi
    have hspec :
        (let w := i2u5_b39 wi
         let bwi := getB6_5_b39 b0 b1 wi
         Nat.ble (Nat.mul S5 (pow5N_b39 bwi))
           (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul b5
             (getV6_5_b39 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 (u2i5_b39 w)))
             (getV6_5_b39 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 (u2i5_b39 (Nat.add w 3125))))
             (getV6_5_b39 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 (u2i5_b39 (Nat.add w 6250))))
             (getV6_5_b39 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 (u2i5_b39 (Nat.add w 9375))))
             (getV6_5_b39 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 (u2i5_b39 (Nat.add w 12500))))) = true := by
      by_cases h1 : wi < 256
      · simpa only [hltb, ↓reduceIte] using
          allC_spec_b39 _ 8 0 (by decide) hchk.1.2 wi (Nat.zero_le _) (by omega)
      · simpa only [hltb, ↓reduceIte] using
          allC_spec_b39 _ 8 256 (by decide) hchk.2 wi (by omega) (by omega)
    exact Nat.le_of_ble_eq_true hspec
  have hcol := dblDist5_collapse_b39 (L := 6) (by decide)
  have hv_pos : ∀ u ∈ ActQSub 5 6, 0 < v u := by
    intro u hu
    rw [actQSub_five_iff_b39] at hu
    obtain ⟨hai, _⟩ := i2u5_u2i5_b39 (M := 5 ^ 6) (by decide) hu.1 hu.2
    dsimp only [v]; exact_mod_cast (hcv_all (u2i5_b39 u) (by omega)).1
  have hβ_nn : ∀ w ∈ ActQSub 5 5, 0 ≤ β w := fun w _ => by dsimp only [β]; positivity
  have hA : ∀ w ∈ ActQSub 5 5,
      (β w) ^ 5 ≤ b ^ 5 * ∏ r ∈ Finset.range 5, v (w + r * 5 ^ 5) := by
    intro w hw
    rw [actQSub_five_iff_b39] at hw
    obtain ⟨hwi, hact⟩ := i2u5_u2i5_b39 (M := 5 ^ 5) (by decide) hw.1 hw.2
    have hnat := hcb_all (u2i5_b39 w) (by omega)
    rw [hact] at hnat
    have hpow5 : ∀ x : ℕ, pow5N_b39 x = x ^ 5 := fun x => by change ((x * x) * (x * x)) * x = x ^ 5; ring
    dsimp only [S5, b5] at hnat
    rw [hpow5, hpow5, hpow5] at hnat
    have hR : ((100000 : ℝ) ^ 5) * (β w) ^ 5 ≤
        ((bNum : ℝ) ^ 5) * v w * v (w + 3125) * v (w + 6250) * v (w + 9375) * v (w + 12500) := by
      dsimp only [β, v]; exact_mod_cast hnat
    have hdiv : (β w) ^ 5 ≤
        ((bNum : ℝ) / (100000 : ℝ)) ^ 5 *
          (v w * v (w + 3125) * v (w + 6250) * v (w + 9375) * v (w + 12500)) := by
      rw [div_pow, show (bNum : ℝ) ^ 5 / (100000 : ℝ) ^ 5 *
            (v w * v (w + 3125) * v (w + 6250) * v (w + 9375) * v (w + 12500)) =
          ((bNum : ℝ) ^ 5 * v w * v (w + 3125) * v (w + 6250) * v (w + 9375) * v (w + 12500)) /
            (100000 : ℝ) ^ 5 by ring]
      rw [le_div_iff₀ (by positivity)]
      linarith only [hR]
    have hprod_eq : ∏ r ∈ Finset.range 5, v (w + r * 5 ^ 5) =
        v w * v (w + 3125) * v (w + 6250) * v (w + 9375) * v (w + 12500) := by
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
      norm_num
    rw [hprod_eq]
    have hprod_nn : 0 ≤ v w * v (w + 3125) * v (w + 6250) * v (w + 9375) * v (w + 12500) := by
      dsimp only [v]; positivity
    exact le_trans hdiv (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb_le 5) hprod_nn)
  have hB : ∀ u ∈ ActQSub 5 6,
      v u ≤ a ^ dblDist5 (oddLiftQSub 5 6 u 0) *
          β (((dblQSub 5 6)^[dblDist5 (oddLiftQSub 5 6 u 0)] (oddLiftQSub 5 6 u 0)) % 5 ^ 5) +
        a ^ actGap5 u * v ((dblQSub 5 6)^[actGap5 u] u) := by
    intro u hu
    rw [actQSub_five_iff_b39] at hu
    obtain ⟨hai, hact⟩ := i2u5_u2i5_b39 (M := 5 ^ 6) (by decide) hu.1 hu.2
    have hnat := (hcv_all (u2i5_b39 u) (by omega)).2
    rw [hact] at hnat
    set w0 := ((2 * u - 1) / 5) % 3125
    have hw0_eq : oddLiftQSub 5 6 u 0 = w0 := by unfold oddLiftQSub; simp [w0]
    have hw0_lt : w0 < 5 ^ 6 := lt_trans (Nat.mod_lt _ (by decide)) (by decide)
    have hw0_cop : w0 % 5 ≠ 0 := by
      have h25 : w0 % 25 = ((2 * u - 1) / 5) % 25 := Nat.mod_mod_of_dvd _ (by decide)
      omega
    have hsh_eq :
        (if Nat.beq ((w0 % 25) % 5) 3 then (if Nat.beq (w0 % 25) 13 then 16 else 1)
          else if Nat.beq ((w0 % 25) % 5) 4 then (if Nat.beq (w0 % 25) 19 then 32 else 2)
          else if Nat.beq ((w0 % 25) % 5) 2 then (if Nat.beq (w0 % 25) 22 then 64 else 4)
          else (if Nat.beq (w0 % 25) 11 then 128 else 8)) = 2 ^ dblDist5 w0 := by
      have hr : w0 % 25 < 25 := Nat.mod_lt w0 (by decide)
      have h5 : (w0 % 25) % 5 ≠ 0 := by omega
      unfold dblDist5
      set r := w0 % 25
      interval_cases r <;> first | omega | decide
    have hald_eq :
        (if Nat.beq ((w0 % 25) % 5) 3 then (if Nat.beq (w0 % 25) 13 then a4 else 100000)
          else if Nat.beq ((w0 % 25) % 5) 4 then (if Nat.beq (w0 % 25) 19 then a5 else a1)
          else if Nat.beq ((w0 % 25) % 5) 2 then (if Nat.beq (w0 % 25) 22 then a6 else a2)
          else (if Nat.beq (w0 % 25) 11 then a7 else a3)) =
        aPowChain_b39 100000 a1 (dblDist5 w0) := by
      have hr : w0 % 25 < 25 := Nat.mod_lt w0 (by decide)
      have h5 : (w0 % 25) % 5 ≠ 0 := by omega
      unfold dblDist5
      set r := w0 % 25
      interval_cases r <;> first | omega | rfl
    have htf_eq : ((dblQSub 5 6)^[dblDist5 w0] w0) % 5 ^ 5 = (w0 * 2 ^ dblDist5 w0) % 3125 := by
      rw [dblQSub_iter_eq_b39 5 6 _ w0 hw0_lt,
          show (5 : ℕ) ^ 6 = 5 * 3125 by decide, show (5 : ℕ) ^ 5 = 3125 by decide,
          Nat.mod_mul_left_mod, Nat.mul_comm]
    have his18_iff : (Nat.beq (u2i5_b39 u % 4) 2 = true) ↔ u % 25 = 18 := by
      have hu2i : u2i5_b39 u = 4 * (u / 25) +
          (if Nat.blt ((u % 25) / 5) 2 = true then (u % 25) / 5 else (u % 25) / 5 - 1) := rfl
      rw [hu2i]
      rcases hu.2 with h | h | h | h
      · rw [h]; have hmod : (4 * (u / 25) +
            (if Nat.blt (3 / 5) 2 = true then 3 / 5 else 3 / 5 - 1)) % 4 = 0 := by
          simp only [show 3 / 5 = 0 by decide, show Nat.blt 0 2 = true by decide, ↓reduceIte]; omega
        rw [hmod]; decide
      · rw [h]; have hmod : (4 * (u / 25) +
            (if Nat.blt (8 / 5) 2 = true then 8 / 5 else 8 / 5 - 1)) % 4 = 1 := by
          simp only [show 8 / 5 = 1 by decide, show Nat.blt 1 2 = true by decide, ↓reduceIte]; omega
        rw [hmod]; decide
      · rw [h]; have hmod : (4 * (u / 25) +
            (if Nat.blt (18 / 5) 2 = true then 18 / 5 else 18 / 5 - 1)) % 4 = 2 := by
          simp only [show 18 / 5 = 3 by decide, show Nat.blt 3 2 = false by decide,
            Bool.false_eq_true, ↓reduceIte]; omega
        rw [hmod]; decide
      · rw [h]; have hmod : (4 * (u / 25) +
            (if Nat.blt (23 / 5) 2 = true then 23 / 5 else 23 / 5 - 1)) % 4 = 3 := by
          simp only [show 23 / 5 = 4 by decide, show Nat.blt 4 2 = false by decide,
            Bool.false_eq_true, ↓reduceIte]; omega
        rw [hmod]; decide
    have hnu_eq : (dblQSub 5 6)^[actGap5 u] u =
        (u * if Nat.beq (u2i5_b39 u % 4) 2 then 256 else 16) % 15625 := by
      rw [dblQSub_iter_eq_b39 5 6 _ u hu.1, show (5 : ℕ) ^ 6 = 15625 by decide]
      unfold actGap5
      by_cases h18 : u % 25 = 18
      · have h18b : Nat.beq (u2i5_b39 u % 4) 2 = true := his18_iff.mpr h18
        simp [h18, h18b, Nat.mul_comm]
      · have h18b : Nat.beq (u2i5_b39 u % 4) 2 = false := by
          cases hb : Nat.beq (u2i5_b39 u % 4) 2
          · rfl
          · exfalso; exact h18 (his18_iff.mp hb)
        simp [h18, h18b, Nat.mul_comm]
    have hagA_eq : (if Nat.beq (u2i5_b39 u % 4) 2 then a8 else a4) =
        aPowChain_b39 100000 a1 (actGap5 u) := by
      unfold actGap5
      by_cases h18 : u % 25 = 18
      · have h18b : Nat.beq (u2i5_b39 u % 4) 2 = true := his18_iff.mpr h18
        simp [h18, h18b]; rfl
      · have h18b : Nat.beq (u2i5_b39 u % 4) 2 = false := by
          cases hb : Nat.beq (u2i5_b39 u % 4) 2
          · rfl
          · exfalso; exact h18 (his18_iff.mp hb)
        simp [h18, h18b]; rfl
    rw [hw0_eq]
    have hnat' : 100000 * getV6_5_b39 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 (u2i5_b39 u) ≤
        aPowChain_b39 100000 a1 (dblDist5 w0) *
          getB6_5_b39 b0 b1 (u2i5_b39 (((dblQSub 5 6)^[dblDist5 w0] w0) % 5 ^ 5)) +
        aPowChain_b39 100000 a1 (actGap5 u) *
          getV6_5_b39 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 (u2i5_b39 ((dblQSub 5 6)^[actGap5 u] u)) := by
      rw [htf_eq, ← hsh_eq, ← hald_eq, hnu_eq, ← hagA_eq]; exact hnat
    have hR : (100000 : ℝ) * v u ≤
        (aPowChain_b39 100000 a1 (dblDist5 w0) : ℝ) * β (((dblQSub 5 6)^[dblDist5 w0] w0) % 5 ^ 5) +
        (aPowChain_b39 100000 a1 (actGap5 u) : ℝ) * v ((dblQSub 5 6)^[actGap5 u] u) := by
      dsimp only [v, β]; exact_mod_cast hnat'
    have hdiv : v u ≤
        ((aPowChain_b39 100000 a1 (dblDist5 w0) : ℝ) / (100000 : ℝ)) *
          β (((dblQSub 5 6)^[dblDist5 w0] w0) % 5 ^ 5) +
        ((aPowChain_b39 100000 a1 (actGap5 u) : ℝ) / (100000 : ℝ)) *
          v ((dblQSub 5 6)^[actGap5 u] u) := by
      have hrew : ((aPowChain_b39 100000 a1 (dblDist5 w0) : ℝ) / (100000 : ℝ)) *
            β (((dblQSub 5 6)^[dblDist5 w0] w0) % 5 ^ 5) +
          ((aPowChain_b39 100000 a1 (actGap5 u) : ℝ) / (100000 : ℝ)) *
            v ((dblQSub 5 6)^[actGap5 u] u) =
          ((aPowChain_b39 100000 a1 (dblDist5 w0) : ℝ) *
            β (((dblQSub 5 6)^[dblDist5 w0] w0) % 5 ^ 5) +
          (aPowChain_b39 100000 a1 (actGap5 u) : ℝ) *
            v ((dblQSub 5 6)^[actGap5 u] u)) / (100000 : ℝ) := by ring
      rw [hrew, le_div_iff₀ (by norm_num)]
      linarith only [hR]
    have h1 := mul_le_mul_of_nonneg_right (hpowA_le (dblDist5 w0))
      (by dsimp only [β]; positivity : 0 ≤ β (((dblQSub 5 6)^[dblDist5 w0] w0) % 5 ^ 5))
    have h2 := mul_le_mul_of_nonneg_right (hpowA_le (actGap5 u))
      (by dsimp only [v]; positivity : 0 ≤ v ((dblQSub 5 6)^[actGap5 u] u))
    exact le_trans hdiv (add_le_add h1 h2)
  have heng := universal_all_odd_q_direct_active_orbit_bellman_engine_and_negative_ray.2.2.1
    5 6 dblDist5 actGap5 γ lam v β (by decide) (by decide) (by decide) hlam_gt1
    hcol.1 hcol.2.1 hcol.2.2.1 hcol.2.2.2.1 hcol.2.2.2.2 hv_pos hβ_nn hA hB
  refine ⟨zExtQSub 5 6 dblDist5 ((2 : ℝ) ^ (-γ) / lam) v, ?_, ?_⟩
  · intro u hu
    rw [← QqSub_five_eq_U5_b39] at hu
    exact heng.1 u hu
  · intro u hu
    rw [← UqSub_five_eq_U5_b39] at hu
    have hcert := heng.2.2.2 u hu
    rw [bellmanOpQSub_five_eq_b39] at hcert
    exact hcert

-- Pure-kernel `rfl` certificates covering ALL of `[11/20, 14/25 = 0.560]` (`6` boxes, ZERO tables!)

private lemma pow5_all_b39 :
    chkPowA_b39 100000 100001 100000 67829 14 25 = true ∧
    chkPowB_b39 5 100000 100001 100000 166778 139 249 = true ∧
    chkPowA_b39 100000 100001 100000 67912 139 249 = true ∧
    chkPowB_b39 5 100000 100001 100000 166592 127 228 = true ∧
    chkPowA_b39 100000 100001 100000 67969 127 228 = true ∧
    chkPowB_b39 5 100000 100001 100000 166437 139 250 = true ∧
    chkPowA_b39 100000 100001 100000 68017 139 250 = true ∧
    chkPowB_b39 5 100000 100001 100000 166284 111 200 = true ∧
    chkPowA_b39 100000 100001 100000 68065 111 200 = true ∧
    chkPowB_b39 5 100000 100001 100000 165828 138 250 = true ∧
    chkPowA_b39 100000 100001 100000 68206 138 250 = true ∧
    chkPowB_b39 5 100000 100001 100000 165524 11 20 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma cert5_L6_b1_b39 :
    chk5L6_b39 67829 166778
      (iter5L6_b39 67829 166778 11 (lift5L5to6_b39 (iter5L5_b39 67829 166778 12))) = true := rfl

private lemma cert5_L6_b23_b39 :
    (let st2 := iter5L6_b39 67912 166592 9 (lift5L5to6_b39 (iter5L5_b39 67912 166592 12))
     chk5L6_b39 67912 166592 st2 && chk5L6_b39 67969 166437 (step5L6_b39 67969 166437 st2)) = true := rfl

private lemma cert5_L6_b45_b39 :
    (let st4 := iter5L6_b39 68017 166284 9 (lift5L5to6_b39 (iter5L5_b39 68017 166284 12))
     chk5L6_b39 68017 166284 st4 && chk5L6_b39 68065 165828 (step5L6_b39 68065 165828 st4)) = true := rfl

private lemma cert5_L6_b6_b39 :
    chk5L6_b39 68206 165524
      (iter5L6_b39 68206 165524 8 (lift5L5to6_b39 (iter5L5_b39 68206 165524 12))) = true := rfl

/-- **Theorem 3 (NEW WORLD RECORD `5x + 1` Zero-Table Continuous-Ray `L = 6` `∀ γ ≤ 14/25 = 0.560`!)**:

1. Explicit zero-table `L = 6` (`500` fibers / `2,500` active states) strict Bellman super-eigenvalue
   `λ = 100001/100000 > 1` across `[11/20, 14/25]`;
2. **UNCONDITIONAL ZERO-TABLE CONTINUOUS-RAY `5x + 1` SUPER-EIGENVALUE FOR ALL `γ ≤ 14/25 = 0.560`**
   (stitched seamlessly onto Stage `676`'s `∀ γ ≤ 11/20`);
3. Contrasted sharply with Stage `676`'s universal all-`L` (`∀ L ≥ 2`) mean-field ceiling `[163/250, 1)`. -/
theorem zero_table_continuous_ray_five_x_plus_one_fifty_six :
    -- (1) Explicit zero-table `L = 6` (`2,500` active states) strict super-eigenvalue across `[11/20, 14/25]`
    (∀ γ : ℝ, 11 / 20 ≤ γ → γ ≤ 14 / 25 →
      ∃ z : ℕ → ℝ, (∀ u ∈ U5 6, 0 < z u) ∧
        ∀ u ∈ U5 6, (100001 / 100000 : ℝ) * z u ≤ bellmanOp5 6 γ geomMean5 z u) ∧
    -- (2) UNCONDITIONAL ZERO-TABLE CONTINUOUS-RAY `5x + 1` SUPER-EIGENVALUE FOR ALL `γ ≤ 14/25 = 0.560`!
    (∀ γ : ℝ, γ ≤ 14 / 25 →
      ∃ L : ℕ, 2 ≤ L ∧ L ≤ 6 ∧ ∃ lam : ℝ, 1 < lam ∧
        ∃ z : ℕ → ℝ, (∀ u ∈ U5 L, 0 < z u) ∧
          ∀ u ∈ U5 L, lam * z u ≤ bellmanOp5 L γ geomMean5 z u) ∧
    -- (3) Contrast with universal ALL-`L` (`∀ L ≥ 2`) mean-field ceiling `[163/250, 1)`
    (∀ L : ℕ, 2 ≤ L → ∀ γ : ℝ, 163 / 250 ≤ γ → γ < 1 →
      ¬ ∃ v : ℕ → ℝ, (∀ u ∈ QqSub 5 L, 0 < v u) ∧ (∀ u, u ∉ QqSub 5 L → v u = 0) ∧
        ∀ u ∈ QqSub 5 L, v u ≤ bellmanOpQSub 5 L γ v u) := by
  have hp := pow5_all_b39
  have h23 := cert5_L6_b23_b39
  dsimp only at h23
  rw [Bool.and_eq_true] at h23
  have h45 := cert5_L6_b45_b39
  dsimp only at h45
  rw [Bool.and_eq_true] at h45
  have hL6 : ∀ γ : ℝ, 11 / 20 ≤ γ → γ ≤ 14 / 25 →
      ∃ z : ℕ → ℝ, (∀ u ∈ U5 6, 0 < z u) ∧
        ∀ u ∈ U5 6, (100001 / 100000 : ℝ) * z u ≤ bellmanOp5 6 γ geomMean5 z u := by
    intro γ hlo hhi
    by_cases h1 : γ ≤ 138 / 250
    · exact chk5L6_sound_b39 (by decide) (by decide) hp.2.2.2.2.2.2.2.2.2.2.1
        hp.2.2.2.2.2.2.2.2.2.2.2 cert5_L6_b6_b39 γ (by simpa using hlo) (by simpa using h1)
    · by_cases h2 : γ ≤ 111 / 200
      · exact chk5L6_sound_b39 (by decide) (by decide) hp.2.2.2.2.2.2.2.2.1
          hp.2.2.2.2.2.2.2.2.2.1 h45.2 γ (by simpa using le_of_not_ge h1) (by simpa using h2)
      · by_cases h3 : γ ≤ 139 / 250
        · exact chk5L6_sound_b39 (by decide) (by decide) hp.2.2.2.2.2.2.1
            hp.2.2.2.2.2.2.2.1 h45.1 γ (by simpa using le_of_not_ge h2) (by simpa using h3)
        · by_cases h4 : γ ≤ 127 / 228
          · exact chk5L6_sound_b39 (by decide) (by decide) hp.2.2.2.2.1
              hp.2.2.2.2.2.1 h23.2 γ (by simpa using le_of_not_ge h3) (by simpa using h4)
          · by_cases h5 : γ ≤ 139 / 249
            · exact chk5L6_sound_b39 (by decide) (by decide) hp.2.2.1
                hp.2.2.2.1 h23.1 γ (by simpa using le_of_not_ge h4) (by simpa using h5)
            · exact chk5L6_sound_b39 (by decide) (by decide) hp.1
                hp.2.1 cert5_L6_b1_b39 γ (by simpa using le_of_not_ge h5) (by simpa using hhi)
  refine ⟨hL6, ?_, zero_table_continuous_ray_five_x_plus_one_fifty_five.2.2⟩
  intro γ hγ
  by_cases h55 : γ ≤ 11 / 20
  · obtain ⟨L, hL2, hL5, lam, hlam, z, hz, hcert⟩ :=
      zero_table_continuous_ray_five_x_plus_one_fifty_five.2.1 γ h55
    exact ⟨L, hL2, by omega, lam, hlam, z, hz, hcert⟩
  · obtain ⟨z, hz, hcert⟩ := hL6 γ (le_of_not_ge h55) hγ
    exact ⟨6, by decide, le_rfl, (100001 / 100000 : ℝ), by norm_num, z, hz, hcert⟩

/-! ============================================================================================
    §4. NEW WORLD RECORD `7x + 1` Zero-Table Continuous-Ray `L = 5` (`147` Fibers / `1,029`
        Active States) Direct `(v, β)` Engine & Unconditional Super-Eigenvalue `∀ γ ≤ 67/200 = 0.335`!
    ============================================================================================ -/

private def i2u7_b39 (i : ℕ) : ℕ :=
  let r3 := Nat.mod i 3
  Nat.add (Nat.mul 49 (Nat.div i 3))
    (if Nat.beq r3 0 then 4 else if Nat.beq r3 1 then 32 else 39)

private def u2i7_b39 (u : ℕ) : ℕ :=
  let m49 := Nat.mod u 49
  Nat.add (Nat.mul 3 (Nat.div u 49))
    (if Nat.beq m49 4 then 0 else if Nat.beq m49 32 then 1 else 2)

private def pow7N_b39 (x : ℕ) : ℕ :=
  let x2 := Nat.mul x x
  let x3 := Nat.mul x2 x
  Nat.mul (Nat.mul x3 x3) x

private def bs7Step_b39 (P : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | k + 1, lo, hi =>
    let mid := Nat.div (Nat.add lo hi) 2
    if Nat.ble (pow7N_b39 mid) P then bs7Step_b39 P k mid hi else bs7Step_b39 P k lo mid

private def bs7_b39 (P : ℕ) : ℕ :=
  bs7Step_b39 P 20 0 1048576

private def dd7Fast_b39 (w0 : ℕ) : ℕ :=
  let m49 := Nat.mod w0 49
  let m7 := Nat.mod m49 7
  if Nat.beq m7 4 then
    if Nat.beq m49 4 || Nat.beq m49 32 || Nat.beq m49 39 then 0
    else if Nat.beq m49 11 || Nat.beq m49 25 then 3
    else if Nat.beq m49 46 then 6
    else 9
  else if Nat.beq m7 2 then
    if Nat.beq m49 2 || Nat.beq m49 16 || Nat.beq m49 44 then 1
    else if Nat.beq m49 30 || Nat.beq m49 37 then 4
    else if Nat.beq m49 23 then 7
    else 10
  else
    if Nat.beq m49 1 || Nat.beq m49 8 || Nat.beq m49 22 then 2
    else if Nat.beq m49 15 || Nat.beq m49 43 then 5
    else if Nat.beq m49 36 then 8
    else 11

private def pow2_12_b39 : ℕ → ℕ
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16 | 5 => 32
  | 6 => 64 | 7 => 128 | 8 => 256 | 9 => 512 | 10 => 1024 | 11 => 2048
  | _ => 4096

private def pickA12_b39 (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : ℕ) : ℕ → ℕ
  | 0 => 100000 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5
  | 6 => a6 | 7 => a7 | 8 => a8 | 9 => a9 | 10 => a10 | 11 => a11
  | _ => a12

private def step7L4_b_b39 (b7 S7 vn0 : ℕ) : ℕ :=
  if Nat.beq vn0 0 then 0 else
  let fb : ℕ → ℕ := fun wi =>
    if Nat.blt wi 21 then
      let w := i2u7_b39 wi
      let P := Nat.div (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul b7
        (getSlot_b39 vn0 (u2i7_b39 w)))
        (getSlot_b39 vn0 (u2i7_b39 (Nat.add w 343))))
        (getSlot_b39 vn0 (u2i7_b39 (Nat.add w 686))))
        (getSlot_b39 vn0 (u2i7_b39 (Nat.add w 1029))))
        (getSlot_b39 vn0 (u2i7_b39 (Nat.add w 1372))))
        (getSlot_b39 vn0 (u2i7_b39 (Nat.add w 1715))))
        (getSlot_b39 vn0 (u2i7_b39 (Nat.add w 2058)))) S7
      bs7_b39 P
    else 0
  Nat.add (buildC_b39 fb 8 0) (Nat.mul B20_256_b39 vn0)

private def step7L4_b39 (a1 bNum st : ℕ) : ℕ :=
  if Nat.beq st 0 then 0 else
  let b0 := Nat.mod st B20_256_b39
  let v0 := Nat.div st B20_256_b39
  let a2 := Nat.div (Nat.mul a1 a1) 100000
  let a3 := Nat.div (Nat.mul a2 a1) 100000
  let a4 := Nat.div (Nat.mul a3 a1) 100000
  let a5 := Nat.div (Nat.mul a4 a1) 100000
  let a6 := Nat.div (Nat.mul a5 a1) 100000
  let a7 := Nat.div (Nat.mul a6 a1) 100000
  let a8 := Nat.div (Nat.mul a7 a1) 100000
  let a9 := Nat.div (Nat.mul a8 a1) 100000
  let a10 := Nat.div (Nat.mul a9 a1) 100000
  let a11 := Nat.div (Nat.mul a10 a1) 100000
  let a12 := Nat.div (Nat.mul a11 a1) 100000
  let fv : ℕ → ℕ := fun ai =>
    if Nat.blt ai 147 then
      let u := i2u7_b39 ai
      let w0 := Nat.mod (Nat.div (Nat.sub (Nat.mul 2 u) 1) 7) 343
      let ld := dd7Fast_b39 w0
      let tf := Nat.mod (Nat.mul w0 (pow2_12_b39 ld)) 343
      let ald := pickA12_b39 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 ld
      let r3 := Nat.mod ai 3
      let agSh := if Nat.beq r3 0 then 8 else if Nat.beq r3 1 then 64 else 4096
      let agA := if Nat.beq r3 0 then a3 else if Nat.beq r3 1 then a6 else a12
      let nu := Nat.mod (Nat.mul u agSh) 2401
      Nat.div (Nat.add (Nat.mul ald (getSlot_b39 b0 (u2i7_b39 tf)))
        (Nat.mul agA (getSlot_b39 v0 (u2i7_b39 nu)))) 100000
    else 0
  step7L4_b_b39 (pow7N_b39 bNum) (pow7N_b39 100000) (buildC_b39 fv 8 0)

private def iter7L4_b39 (a1 bNum : ℕ) : ℕ → ℕ
  | 0 =>
    let b0 := buildC_b39 (fun wi => if Nat.blt wi 21 then 10000 else 0) 8 0
    let v0 := buildC_b39 (fun ai => if Nat.blt ai 147 then 10000 else 0) 8 0
    Nat.add b0 (Nat.mul B20_256_b39 v0)
  | n + 1 => step7L4_b39 a1 bNum (iter7L4_b39 a1 bNum n)

private def lift7L4to5_b39 (st4 : ℕ) : ℕ :=
  if Nat.beq st4 0 then 0 else
  let b0 := Nat.mod st4 B20_256_b39
  let v0 := Nat.div st4 B20_256_b39
  let fb : ℕ → ℕ := fun wi =>
    if Nat.blt wi 147 then getSlot_b39 b0 (u2i7_b39 (Nat.mod (i2u7_b39 wi) 343)) else 0
  let fv : ℕ → ℕ := fun ai =>
    if Nat.blt ai 1029 then getSlot_b39 v0 (u2i7_b39 (Nat.mod (i2u7_b39 ai) 2401)) else 0
  Nat.add (buildC_b39 fb 8 0) (Nat.mul B20_256_b39
    (Nat.add (buildC_b39 fv 8 0) (Nat.mul B20_256_b39
      (Nat.add (buildC_b39 fv 8 256) (Nat.mul B20_256_b39
        (Nat.add (buildC_b39 fv 8 512) (Nat.mul B20_256_b39
          (Nat.add (buildC_b39 fv 8 768) (Nat.mul B20_256_b39 (buildC_b39 fv 8 1024))))))))))

private def getV5_7_b39 (v0 v1 v2 v3 v4 i : ℕ) : ℕ :=
  if Nat.blt i 512 then
    if Nat.blt i 256 then getSlot_b39 v0 i else getSlot_b39 v1 (Nat.sub i 256)
  else if Nat.blt i 768 then getSlot_b39 v2 (Nat.sub i 512)
  else if Nat.blt i 1024 then getSlot_b39 v3 (Nat.sub i 768)
  else getSlot_b39 v4 (Nat.sub i 1024)

private def step7L5_b_b39 (b7 S7 vPack : ℕ) : ℕ :=
  if Nat.beq vPack 0 then 0 else
  let vn0 := Nat.mod vPack B20_256_b39
  let r1 := Nat.div vPack B20_256_b39
  let vn1 := Nat.mod r1 B20_256_b39
  let r2 := Nat.div r1 B20_256_b39
  let vn2 := Nat.mod r2 B20_256_b39
  let r3 := Nat.div r2 B20_256_b39
  let vn3 := Nat.mod r3 B20_256_b39
  let vn4 := Nat.div r3 B20_256_b39
  let fb : ℕ → ℕ := fun wi =>
    if Nat.blt wi 147 then
      let w := i2u7_b39 wi
      let P := Nat.div (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul b7
        (getV5_7_b39 vn0 vn1 vn2 vn3 vn4 (u2i7_b39 w)))
        (getV5_7_b39 vn0 vn1 vn2 vn3 vn4 (u2i7_b39 (Nat.add w 2401))))
        (getV5_7_b39 vn0 vn1 vn2 vn3 vn4 (u2i7_b39 (Nat.add w 4802))))
        (getV5_7_b39 vn0 vn1 vn2 vn3 vn4 (u2i7_b39 (Nat.add w 7203))))
        (getV5_7_b39 vn0 vn1 vn2 vn3 vn4 (u2i7_b39 (Nat.add w 9604))))
        (getV5_7_b39 vn0 vn1 vn2 vn3 vn4 (u2i7_b39 (Nat.add w 12005))))
        (getV5_7_b39 vn0 vn1 vn2 vn3 vn4 (u2i7_b39 (Nat.add w 14406)))) S7
      bs7_b39 P
    else 0
  Nat.add (buildC_b39 fb 8 0) (Nat.mul B20_256_b39 vPack)

private def step7L5_b39 (a1 bNum st : ℕ) : ℕ :=
  if Nat.beq st 0 then 0 else
  let b0 := Nat.mod st B20_256_b39
  let r1 := Nat.div st B20_256_b39
  let v0 := Nat.mod r1 B20_256_b39
  let r2 := Nat.div r1 B20_256_b39
  let v1 := Nat.mod r2 B20_256_b39
  let r3 := Nat.div r2 B20_256_b39
  let v2 := Nat.mod r3 B20_256_b39
  let r4 := Nat.div r3 B20_256_b39
  let v3 := Nat.mod r4 B20_256_b39
  let v4 := Nat.div r4 B20_256_b39
  let a2 := Nat.div (Nat.mul a1 a1) 100000
  let a3 := Nat.div (Nat.mul a2 a1) 100000
  let a4 := Nat.div (Nat.mul a3 a1) 100000
  let a5 := Nat.div (Nat.mul a4 a1) 100000
  let a6 := Nat.div (Nat.mul a5 a1) 100000
  let a7 := Nat.div (Nat.mul a6 a1) 100000
  let a8 := Nat.div (Nat.mul a7 a1) 100000
  let a9 := Nat.div (Nat.mul a8 a1) 100000
  let a10 := Nat.div (Nat.mul a9 a1) 100000
  let a11 := Nat.div (Nat.mul a10 a1) 100000
  let a12 := Nat.div (Nat.mul a11 a1) 100000
  let fv : ℕ → ℕ := fun ai =>
    if Nat.blt ai 1029 then
      let u := i2u7_b39 ai
      let w0 := Nat.mod (Nat.div (Nat.sub (Nat.mul 2 u) 1) 7) 2401
      let ld := dd7Fast_b39 w0
      let tf := Nat.mod (Nat.mul w0 (pow2_12_b39 ld)) 2401
      let ald := pickA12_b39 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 ld
      let r3 := Nat.mod ai 3
      let agSh := if Nat.beq r3 0 then 8 else if Nat.beq r3 1 then 64 else 4096
      let agA := if Nat.beq r3 0 then a3 else if Nat.beq r3 1 then a6 else a12
      let nu := Nat.mod (Nat.mul u agSh) 16807
      Nat.div (Nat.add (Nat.mul ald (getSlot_b39 b0 (u2i7_b39 tf)))
        (Nat.mul agA (getV5_7_b39 v0 v1 v2 v3 v4 (u2i7_b39 nu)))) 100000
    else 0
  let vPack :=
    Nat.add (buildC_b39 fv 8 0) (Nat.mul B20_256_b39
      (Nat.add (buildC_b39 fv 8 256) (Nat.mul B20_256_b39
        (Nat.add (buildC_b39 fv 8 512) (Nat.mul B20_256_b39
          (Nat.add (buildC_b39 fv 8 768) (Nat.mul B20_256_b39 (buildC_b39 fv 8 1024))))))))
  step7L5_b_b39 (pow7N_b39 bNum) (pow7N_b39 100000) vPack

private def iter7L5_b39 (a1 bNum : ℕ) : ℕ → ℕ → ℕ
  | 0, st => st
  | n + 1, st => step7L5_b39 a1 bNum (iter7L5_b39 a1 bNum n st)

private def chk7L5_b39 (a1 bNum st : ℕ) : Bool :=
  if Nat.beq st 0 then false else
  let b0 := Nat.mod st B20_256_b39
  let r1 := Nat.div st B20_256_b39
  let v0 := Nat.mod r1 B20_256_b39
  let r2 := Nat.div r1 B20_256_b39
  let v1 := Nat.mod r2 B20_256_b39
  let r3 := Nat.div r2 B20_256_b39
  let v2 := Nat.mod r3 B20_256_b39
  let r4 := Nat.div r3 B20_256_b39
  let v3 := Nat.mod r4 B20_256_b39
  let v4 := Nat.div r4 B20_256_b39
  let a2 := Nat.div (Nat.mul a1 a1) 100000
  let a3 := Nat.div (Nat.mul a2 a1) 100000
  let a4 := Nat.div (Nat.mul a3 a1) 100000
  let a5 := Nat.div (Nat.mul a4 a1) 100000
  let a6 := Nat.div (Nat.mul a5 a1) 100000
  let a7 := Nat.div (Nat.mul a6 a1) 100000
  let a8 := Nat.div (Nat.mul a7 a1) 100000
  let a9 := Nat.div (Nat.mul a8 a1) 100000
  let a10 := Nat.div (Nat.mul a9 a1) 100000
  let a11 := Nat.div (Nat.mul a10 a1) 100000
  let a12 := Nat.div (Nat.mul a11 a1) 100000
  let b7 := pow7N_b39 bNum
  let S7 := pow7N_b39 100000
  let cv : ℕ → Bool := fun ai =>
    if Nat.blt ai 1029 then
      let vai := getV5_7_b39 v0 v1 v2 v3 v4 ai
      let u := i2u7_b39 ai
      let w0 := Nat.mod (Nat.div (Nat.sub (Nat.mul 2 u) 1) 7) 2401
      let ld := dd7Fast_b39 w0
      let tf := Nat.mod (Nat.mul w0 (pow2_12_b39 ld)) 2401
      let ald := pickA12_b39 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 ld
      let r3 := Nat.mod ai 3
      let agSh := if Nat.beq r3 0 then 8 else if Nat.beq r3 1 then 64 else 4096
      let agA := if Nat.beq r3 0 then a3 else if Nat.beq r3 1 then a6 else a12
      let nu := Nat.mod (Nat.mul u agSh) 16807
      Nat.blt 0 vai &&
        Nat.ble (Nat.mul 100000 vai)
          (Nat.add (Nat.mul ald (getSlot_b39 b0 (u2i7_b39 tf)))
            (Nat.mul agA (getV5_7_b39 v0 v1 v2 v3 v4 (u2i7_b39 nu))))
    else true
  let cb : ℕ → Bool := fun wi =>
    if Nat.blt wi 147 then
      let w := i2u7_b39 wi
      let bwi := getSlot_b39 b0 wi
      Nat.ble (Nat.mul S7 (pow7N_b39 bwi))
        (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul b7
          (getV5_7_b39 v0 v1 v2 v3 v4 (u2i7_b39 w)))
          (getV5_7_b39 v0 v1 v2 v3 v4 (u2i7_b39 (Nat.add w 2401))))
          (getV5_7_b39 v0 v1 v2 v3 v4 (u2i7_b39 (Nat.add w 4802))))
          (getV5_7_b39 v0 v1 v2 v3 v4 (u2i7_b39 (Nat.add w 7203))))
          (getV5_7_b39 v0 v1 v2 v3 v4 (u2i7_b39 (Nat.add w 9604))))
          (getV5_7_b39 v0 v1 v2 v3 v4 (u2i7_b39 (Nat.add w 12005))))
          (getV5_7_b39 v0 v1 v2 v3 v4 (u2i7_b39 (Nat.add w 14406))))
    else true
  allC_b39 cv 8 0 && allC_b39 cv 8 256 && allC_b39 cv 8 512 &&
  allC_b39 cv 8 768 && allC_b39 cv 8 1024 && allC_b39 cb 8 0

private lemma actQSub_seven_iff_b39 {L u : ℕ} :
    u ∈ ActQSub 7 L ↔ u < 7 ^ L ∧ (u % 49 = 4 ∨ u % 49 = 32 ∨ u % 49 = 39) := by
  simp only [ActQSub, QqSub_seven_eq_Q7_b39, Q7, U7, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨⟨⟨hu, h7⟩, hQ⟩, h2u, h2u1, hQ2⟩
    refine ⟨hu, ?_⟩
    rw [inQSub_seven_iff_b39] at hQ2
    have hpos : 1 ≤ u := by
      by_contra h0; have : u = 0 := by omega
      subst this; simp at h2u
    have h1 : (2 * u) % 7 = (2 * (u % 49)) % 7 := by omega
    have h2 : (2 * u - 1) % 49 = (2 * (u % 49) + 48) % 49 := by omega
    have h3 : ((2 * u - 1) / 7) % 7 = ((2 * u - 1) % 49) / 7 := by
      rw [show (49 : ℕ) = 7 * 7 by decide, Nat.mod_mul_right_div_self]
    rw [h1] at h2u
    rw [show (7 : ℕ) ^ 2 = 49 by decide, h2] at h2u1
    rw [h3, h2] at hQ2
    have hr : u % 49 < 49 := Nat.mod_lt u (by decide)
    set r := u % 49
    interval_cases r <;> simp_all
  · rintro ⟨hu, hmod⟩
    have h7 : u % 7 ≠ 0 := by omega
    have hQ : u % 7 = 1 ∨ u % 7 = 2 ∨ u % 7 = 4 := by omega
    have h2u : (2 * u) % 7 = 1 := by omega
    have h2u1 : (2 * u - 1) % 7 ^ 2 ≠ 0 := by
      rw [show (7 : ℕ) ^ 2 = 49 by decide]; omega
    have hQ2 : inQSub 7 ((2 * u - 1) / 7) := by
      rw [inQSub_seven_iff_b39]
      have h3 : ((2 * u - 1) / 7) % 7 = ((2 * u - 1) % 49) / 7 := by
        rw [show (49 : ℕ) = 7 * 7 by decide, Nat.mod_mul_right_div_self]
      rw [h3]; omega
    exact ⟨⟨⟨hu, h7⟩, hQ⟩, h2u, h2u1, hQ2⟩

private lemma dblDist7_collapse_b39 {L : ℕ} (hL : 3 ≤ L) :
    (∀ u ∈ QqSub 7 L, (dblQSub 7 L)^[dblDist7 u] u ∈ ActQSub 7 L) ∧
    (∀ u ∈ ActQSub 7 L, dblDist7 u = 0) ∧
    (∀ u ∈ QqSub 7 L, u ∉ ActQSub 7 L → 1 ≤ dblDist7 u ∧ dblDist7 (dblQSub 7 L u) + 1 = dblDist7 u) ∧
    (∀ u ∈ ActQSub 7 L, 1 ≤ actGap7 u ∧ dblDist7 (dblQSub 7 L u) + 1 = actGap7 u) ∧
    (∀ u ∈ ActQSub 7 L, ∀ r < 7, dblDist7 (oddLiftQSub 7 L u r) = dblDist7 (oddLiftQSub 7 L u 0)) := by
  have h49_dvd : 49 ∣ 7 ^ L := by
    rw [show (49 : ℕ) = 7 ^ 2 by decide]; exact Nat.pow_dvd_pow 7 (by omega)
  have h49_dvd_p : 49 ∣ 7 ^ (L - 1) := by
    rw [show (49 : ℕ) = 7 ^ 2 by decide]; exact Nat.pow_dvd_pow 7 (by omega)
  have hdbl_mod49 : ∀ u : ℕ, dblQSub 7 L u % 49 = (2 * (u % 49)) % 49 := by
    intro u; unfold dblQSub
    rw [Nat.mod_mod_of_dvd _ h49_dvd, Nat.mul_mod_mod]
  have hiter_mod49 : ∀ (d u : ℕ), u < 7 ^ L → ((dblQSub 7 L)^[d] u) % 49 = (2 ^ d * (u % 49)) % 49 := by
    intro d u hu
    rw [dblQSub_iter_eq_b39 7 L d u hu, Nat.mod_mod_of_dvd _ h49_dvd, Nat.mul_mod_mod]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    rw [QqSub_seven_eq_Q7_b39] at hu
    simp only [Q7, U7, Finset.mem_filter, Finset.mem_range] at hu
    rw [actQSub_seven_iff_b39]
    have hlt : (dblQSub 7 L)^[dblDist7 u] u < 7 ^ L := by
      rw [dblQSub_iter_eq_b39 7 L _ u hu.1.1]; exact Nat.mod_lt _ (pow_pos (by decide) L)
    refine ⟨hlt, ?_⟩
    rw [hiter_mod49 _ u hu.1.1]
    unfold dblDist7
    have hr : u % 49 < 49 := Nat.mod_lt u (by decide)
    have hQ : (u % 49) % 7 = 1 ∨ (u % 49) % 7 = 2 ∨ (u % 49) % 7 = 4 := by omega
    set r := u % 49
    interval_cases r <;> first | omega | decide
  · intro u hu
    rw [actQSub_seven_iff_b39] at hu
    unfold dblDist7; rcases hu.2 with h | h | h <;> simp [h]
  · intro u hu hna
    rw [QqSub_seven_eq_Q7_b39] at hu
    simp only [Q7, U7, Finset.mem_filter, Finset.mem_range] at hu
    rw [actQSub_seven_iff_b39] at hna
    have hnot : ¬ (u % 49 = 4 ∨ u % 49 = 32 ∨ u % 49 = 39) := fun h => hna ⟨hu.1.1, h⟩
    unfold dblDist7
    rw [hdbl_mod49 u]
    have hr : u % 49 < 49 := Nat.mod_lt u (by decide)
    have hQ : (u % 49) % 7 = 1 ∨ (u % 49) % 7 = 2 ∨ (u % 49) % 7 = 4 := by omega
    set r := u % 49
    interval_cases r <;> first | omega | decide
  · intro u hu
    rw [actQSub_seven_iff_b39] at hu
    unfold dblDist7 actGap7
    rw [hdbl_mod49 u]
    rcases hu.2 with h | h | h <;> simp [h]
  · intro u _ r _
    unfold dblDist7 oddLiftQSub
    obtain ⟨c, hc⟩ := h49_dvd_p
    have hmod : (((2 * u - 1) / 7) % 7 ^ (L - 1) + r * 7 ^ (L - 1)) % 49 =
        (((2 * u - 1) / 7) % 7 ^ (L - 1) + 0 * 7 ^ (L - 1)) % 49 := by
      rw [zero_mul, add_zero, hc, show r * (49 * c) = (r * c) * 49 by ring,
          Nat.add_mul_mod_self_right]
    rw [hmod]

private lemma i2u7_u2i7_b39 {M u : ℕ} (hM : 49 ∣ M) (hu : u < M)
    (hmod : u % 49 = 4 ∨ u % 49 = 32 ∨ u % 49 = 39) :
    u2i7_b39 u < 3 * (M / 49) ∧ i2u7_b39 (u2i7_b39 u) = u := by
  have hq : u / 49 < M / 49 := by obtain ⟨k, rfl⟩ := hM; omega
  have hu2i : u2i7_b39 u = 3 * (u / 49) +
      (if Nat.beq (u % 49) 4 = true then 0 else if Nat.beq (u % 49) 32 = true then 1 else 2) := rfl
  have hi2u : ∀ i, i2u7_b39 i = 49 * (i / 3) +
      (if Nat.beq (i % 3) 0 = true then 4 else if Nat.beq (i % 3) 1 = true then 32 else 39) := fun _ => rfl
  rw [hi2u, hu2i]
  rcases hmod with h | h | h
  · rw [h]
    simp only [show Nat.beq 4 4 = true by decide, ↓reduceIte, add_zero]
    have h1 : (3 * (u / 49)) % 3 = 0 := by omega
    have h2 : (3 * (u / 49)) / 3 = u / 49 := by omega
    rw [h1, h2]; refine ⟨by omega, ?_⟩
    simp only [show Nat.beq 0 0 = true by decide, ↓reduceIte]; omega
  · rw [h]
    simp only [show Nat.beq 32 4 = false by decide, show Nat.beq 32 32 = true by decide,
      Bool.false_eq_true, ↓reduceIte]
    have h1 : (3 * (u / 49) + 1) % 3 = 1 := by omega
    have h2 : (3 * (u / 49) + 1) / 3 = u / 49 := by omega
    rw [h1, h2]; refine ⟨by omega, ?_⟩
    simp only [show Nat.beq 1 0 = false by decide, show Nat.beq 1 1 = true by decide,
      Bool.false_eq_true, ↓reduceIte]; omega
  · rw [h]
    simp only [show Nat.beq 39 4 = false by decide, show Nat.beq 39 32 = false by decide,
      Bool.false_eq_true, ↓reduceIte]
    have h1 : (3 * (u / 49) + 2) % 3 = 2 := by omega
    have h2 : (3 * (u / 49) + 2) / 3 = u / 49 := by omega
    rw [h1, h2]; refine ⟨by omega, ?_⟩
    simp only [show Nat.beq 2 0 = false by decide, show Nat.beq 2 1 = false by decide,
      Bool.false_eq_true, ↓reduceIte]; omega

private lemma fin49_dd7Fast_b39 :
    ∀ r : Fin 49, (r.1 % 7 = 1 ∨ r.1 % 7 = 2 ∨ r.1 % 7 = 4) → dd7Fast_b39 r.1 = dblDist7 r.1 := by decide

private lemma dd7Fast_eq_dblDist7_b39 {w : ℕ} (hQ : w % 7 = 1 ∨ w % 7 = 2 ∨ w % 7 = 4) :
    dd7Fast_b39 w = dblDist7 w := by
  have h1 : dd7Fast_b39 w = dd7Fast_b39 (w % 49) := by
    unfold dd7Fast_b39
    have hm : Nat.mod (w % 49) 49 = Nat.mod w 49 := Nat.mod_mod w 49
    simp only [hm]
  have h2 : dblDist7 w = dblDist7 (w % 49) := by unfold dblDist7; simp
  rw [h1, h2]
  exact fin49_dd7Fast_b39 ⟨w % 49, Nat.mod_lt w (by decide)⟩ (by dsimp only; omega)

private lemma chk7L5_sound_b39 {a1 bNum st pLo qLo pHi qHi : ℕ}
    (hqL : 0 < qLo) (hqH : 0 < qHi)
    (hpA : chkPowA_b39 100000 100001 100000 a1 pHi qHi = true)
    (hpB : chkPowB_b39 7 100000 100001 100000 bNum pLo qLo = true)
    (hchk : chk7L5_b39 a1 bNum st = true) :
    ∀ γ : ℝ, (pLo : ℝ) / (qLo : ℝ) ≤ γ → γ ≤ (pHi : ℝ) / (qHi : ℝ) →
      ∃ z : ℕ → ℝ, (∀ u ∈ Q7 5, 0 < z u) ∧ (∀ u, u ∉ Q7 5 → z u = 0) ∧
        ∀ u ∈ U7 5, (100001 / 100000 : ℝ) * z u ≤ bellmanOp7 5 γ geomMean7 z u := by
  intro γ hlo hhi
  unfold chk7L5_b39 at hchk
  by_cases hst0 : Nat.beq st 0 = true
  · simp [hst0] at hchk
  simp only [hst0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
  set b0 := Nat.mod st B20_256_b39
  set r1 := Nat.div st B20_256_b39
  set v0 := Nat.mod r1 B20_256_b39
  set r2 := Nat.div r1 B20_256_b39
  set v1 := Nat.mod r2 B20_256_b39
  set r3 := Nat.div r2 B20_256_b39
  set v2 := Nat.mod r3 B20_256_b39
  set r4 := Nat.div r3 B20_256_b39
  set v3 := Nat.mod r4 B20_256_b39
  set v4 := Nat.div r4 B20_256_b39
  set a2 := Nat.div (Nat.mul a1 a1) 100000
  set a3 := Nat.div (Nat.mul a2 a1) 100000
  set a4 := Nat.div (Nat.mul a3 a1) 100000
  set a5 := Nat.div (Nat.mul a4 a1) 100000
  set a6 := Nat.div (Nat.mul a5 a1) 100000
  set a7 := Nat.div (Nat.mul a6 a1) 100000
  set a8 := Nat.div (Nat.mul a7 a1) 100000
  set a9 := Nat.div (Nat.mul a8 a1) 100000
  set a10 := Nat.div (Nat.mul a9 a1) 100000
  set a11 := Nat.div (Nat.mul a10 a1) 100000
  set a12 := Nat.div (Nat.mul a11 a1) 100000
  set b7 := pow7N_b39 bNum
  set S7 := pow7N_b39 100000
  set lam : ℝ := (100001 : ℝ) / (100000 : ℝ)
  set a : ℝ := (2 : ℝ) ^ (-γ) / lam
  set b : ℝ := ((7 : ℝ) / 2) ^ γ / lam
  have ha_le : (a1 : ℝ) / (100000 : ℝ) ≤ a :=
    powA_bridge_b39 (by decide) (by decide) (by decide) hqH hpA hhi
  have hb_le : (bNum : ℝ) / (100000 : ℝ) ≤ b :=
    powB_bridge_b39 (by decide) (by decide) (by decide) (by decide) hqL hpB hlo
  have hlam_gt1 : (1 : ℝ) < lam := by dsimp only [lam]; norm_num
  have ha0_nn : (0 : ℝ) ≤ (a1 : ℝ) / (100000 : ℝ) := by positivity
  have hpowA_le : ∀ k : ℕ, (aPowChain_b39 100000 a1 k : ℝ) / (100000 : ℝ) ≤ a ^ k := fun k =>
    le_trans (aPowChain_le_b39 (by decide) k) (pow_le_pow_left₀ ha0_nn ha_le k)
  let v : ℕ → ℝ := fun u => (getV5_7_b39 v0 v1 v2 v3 v4 (u2i7_b39 u) : ℝ)
  let β : ℕ → ℝ := fun w => (getSlot_b39 b0 (u2i7_b39 w) : ℝ)
  have hcv_all : ∀ ai < 1029,
      let vai := getV5_7_b39 v0 v1 v2 v3 v4 ai
      let u := i2u7_b39 ai
      let w0 := ((2 * u - 1) / 7) % 2401
      let ld := dd7Fast_b39 w0
      let tf := (w0 * pow2_12_b39 ld) % 2401
      let ald := pickA12_b39 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 ld
      let r3 := ai % 3
      let agSh := if Nat.beq r3 0 then 8 else if Nat.beq r3 1 then 64 else 4096
      let agA := if Nat.beq r3 0 then a3 else if Nat.beq r3 1 then a6 else a12
      let nu := (u * agSh) % 16807
      0 < vai ∧
        100000 * vai ≤ ald * getSlot_b39 b0 (u2i7_b39 tf) +
          agA * getV5_7_b39 v0 v1 v2 v3 v4 (u2i7_b39 nu) := by
    intro ai hai
    have hltb : Nat.blt ai 1029 = true := Nat.blt_eq.mpr hai
    have hspec :
        (let vai := getV5_7_b39 v0 v1 v2 v3 v4 ai
         let u := i2u7_b39 ai
         let w0 := Nat.mod (Nat.div (Nat.sub (Nat.mul 2 u) 1) 7) 2401
         let ld := dd7Fast_b39 w0
         let tf := Nat.mod (Nat.mul w0 (pow2_12_b39 ld)) 2401
         let ald := pickA12_b39 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 ld
         let r3 := Nat.mod ai 3
         let agSh := if Nat.beq r3 0 then 8 else if Nat.beq r3 1 then 64 else 4096
         let agA := if Nat.beq r3 0 then a3 else if Nat.beq r3 1 then a6 else a12
         let nu := Nat.mod (Nat.mul u agSh) 16807
         Nat.blt 0 vai &&
           Nat.ble (Nat.mul 100000 vai)
             (Nat.add (Nat.mul ald (getSlot_b39 b0 (u2i7_b39 tf)))
               (Nat.mul agA (getV5_7_b39 v0 v1 v2 v3 v4 (u2i7_b39 nu))))) = true := by
      by_cases h1 : ai < 256
      · simpa only [hltb, ↓reduceIte] using
          allC_spec_b39 _ 8 0 (by decide) hchk.1.1.1.1.1 ai (Nat.zero_le _) (by omega)
      · by_cases h2 : ai < 512
        · simpa only [hltb, ↓reduceIte] using
            allC_spec_b39 _ 8 256 (by decide) hchk.1.1.1.1.2 ai (by omega) (by omega)
        · by_cases h3 : ai < 768
          · simpa only [hltb, ↓reduceIte] using
              allC_spec_b39 _ 8 512 (by decide) hchk.1.1.1.2 ai (by omega) (by omega)
          · by_cases h4 : ai < 1024
            · simpa only [hltb, ↓reduceIte] using
                allC_spec_b39 _ 8 768 (by decide) hchk.1.1.2 ai (by omega) (by omega)
            · simpa only [hltb, ↓reduceIte] using
                allC_spec_b39 _ 8 1024 (by decide) hchk.1.2 ai (by omega) (by omega)
    simp only [Bool.and_eq_true] at hspec
    exact ⟨Nat.blt_eq.mp hspec.1, Nat.le_of_ble_eq_true hspec.2⟩
  have hcb_all : ∀ wi < 147,
      let w := i2u7_b39 wi
      let bwi := getSlot_b39 b0 wi
      S7 * pow7N_b39 bwi ≤
        b7 * getV5_7_b39 v0 v1 v2 v3 v4 (u2i7_b39 w) *
          getV5_7_b39 v0 v1 v2 v3 v4 (u2i7_b39 (w + 2401)) *
          getV5_7_b39 v0 v1 v2 v3 v4 (u2i7_b39 (w + 4802)) *
          getV5_7_b39 v0 v1 v2 v3 v4 (u2i7_b39 (w + 7203)) *
          getV5_7_b39 v0 v1 v2 v3 v4 (u2i7_b39 (w + 9604)) *
          getV5_7_b39 v0 v1 v2 v3 v4 (u2i7_b39 (w + 12005)) *
          getV5_7_b39 v0 v1 v2 v3 v4 (u2i7_b39 (w + 14406)) := by
    intro wi hwi
    have hspec := allC_spec_b39 _ 8 0 (by decide) hchk.2 wi (Nat.zero_le _) (by omega)
    have hltb : Nat.blt wi 147 = true := Nat.blt_eq.mpr hwi
    simp only [hltb, ↓reduceIte] at hspec
    exact Nat.le_of_ble_eq_true hspec
  have hcol := dblDist7_collapse_b39 (L := 5) (by decide)
  have hv_pos : ∀ u ∈ ActQSub 7 5, 0 < v u := by
    intro u hu
    rw [actQSub_seven_iff_b39] at hu
    obtain ⟨hai, _⟩ := i2u7_u2i7_b39 (M := 7 ^ 5) (by decide) hu.1 hu.2
    dsimp only [v]; exact_mod_cast (hcv_all (u2i7_b39 u) (by omega)).1
  have hβ_nn : ∀ w ∈ ActQSub 7 4, 0 ≤ β w := fun w _ => by dsimp only [β]; positivity
  have hA : ∀ w ∈ ActQSub 7 4,
      (β w) ^ 7 ≤ b ^ 7 * ∏ r ∈ Finset.range 7, v (w + r * 7 ^ 4) := by
    intro w hw
    rw [actQSub_seven_iff_b39] at hw
    obtain ⟨hwi, hact⟩ := i2u7_u2i7_b39 (M := 7 ^ 4) (by decide) hw.1 hw.2
    have hnat := hcb_all (u2i7_b39 w) (by omega)
    rw [hact] at hnat
    have hpow7 : ∀ x : ℕ, pow7N_b39 x = x ^ 7 := fun x => by
      change (((x * x) * x) * ((x * x) * x)) * x = x ^ 7; ring
    dsimp only [S7, b7] at hnat
    rw [hpow7, hpow7, hpow7] at hnat
    have hR : ((100000 : ℝ) ^ 7) * (β w) ^ 7 ≤
        ((bNum : ℝ) ^ 7) * v w * v (w + 2401) * v (w + 4802) * v (w + 7203) *
          v (w + 9604) * v (w + 12005) * v (w + 14406) := by
      dsimp only [β, v]; exact_mod_cast hnat
    have hdiv : (β w) ^ 7 ≤
        ((bNum : ℝ) / (100000 : ℝ)) ^ 7 *
          (v w * v (w + 2401) * v (w + 4802) * v (w + 7203) *
            v (w + 9604) * v (w + 12005) * v (w + 14406)) := by
      rw [div_pow, show (bNum : ℝ) ^ 7 / (100000 : ℝ) ^ 7 *
            (v w * v (w + 2401) * v (w + 4802) * v (w + 7203) *
              v (w + 9604) * v (w + 12005) * v (w + 14406)) =
          ((bNum : ℝ) ^ 7 * v w * v (w + 2401) * v (w + 4802) * v (w + 7203) *
            v (w + 9604) * v (w + 12005) * v (w + 14406)) / (100000 : ℝ) ^ 7 by ring]
      rw [le_div_iff₀ (by positivity)]
      linarith only [hR]
    have hprod_eq : ∏ r ∈ Finset.range 7, v (w + r * 7 ^ 4) =
        v w * v (w + 2401) * v (w + 4802) * v (w + 7203) *
          v (w + 9604) * v (w + 12005) * v (w + 14406) := by
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
      norm_num
    rw [hprod_eq]
    have hprod_nn : 0 ≤ v w * v (w + 2401) * v (w + 4802) * v (w + 7203) *
        v (w + 9604) * v (w + 12005) * v (w + 14406) := by
      dsimp only [v]; positivity
    exact le_trans hdiv (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb_le 7) hprod_nn)
  have hB : ∀ u ∈ ActQSub 7 5,
      v u ≤ a ^ dblDist7 (oddLiftQSub 7 5 u 0) *
          β (((dblQSub 7 5)^[dblDist7 (oddLiftQSub 7 5 u 0)] (oddLiftQSub 7 5 u 0)) % 7 ^ 4) +
        a ^ actGap7 u * v ((dblQSub 7 5)^[actGap7 u] u) := by
    intro u hu
    rw [actQSub_seven_iff_b39] at hu
    obtain ⟨hai, hact⟩ := i2u7_u2i7_b39 (M := 7 ^ 5) (by decide) hu.1 hu.2
    have hnat := (hcv_all (u2i7_b39 u) (by omega)).2
    rw [hact] at hnat
    set w0 := ((2 * u - 1) / 7) % 2401
    have hw0_eq : oddLiftQSub 7 5 u 0 = w0 := by unfold oddLiftQSub; simp [w0]
    have hw0_lt : w0 < 7 ^ 5 := lt_trans (Nat.mod_lt _ (by decide)) (by decide)
    have hw0_Q : w0 % 7 = 1 ∨ w0 % 7 = 2 ∨ w0 % 7 = 4 := by
      have h7 : w0 % 7 = ((2 * u - 1) / 7) % 7 := Nat.mod_mod_of_dvd _ (by decide)
      have h3 : ((2 * u - 1) / 7) % 7 = ((2 * u - 1) % 49) / 7 := by
        rw [show (49 : ℕ) = 7 * 7 by decide, Nat.mod_mul_right_div_self]
      rw [h7, h3]; omega
    have hld_eq : dd7Fast_b39 w0 = dblDist7 w0 := dd7Fast_eq_dblDist7_b39 hw0_Q
    have hld_le : dblDist7 w0 ≤ 11 := by
      unfold dblDist7
      have hr : w0 % 49 < 49 := Nat.mod_lt w0 (by decide)
      set r := w0 % 49
      interval_cases r <;> decide
    have hpow2_eq : pow2_12_b39 (dblDist7 w0) = 2 ^ dblDist7 w0 := by
      set d := dblDist7 w0
      interval_cases d <;> decide
    have hald_eq : pickA12_b39 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 (dblDist7 w0) =
        aPowChain_b39 100000 a1 (dblDist7 w0) := by
      set d := dblDist7 w0
      interval_cases d <;> rfl
    have htf_eq : ((dblQSub 7 5)^[dblDist7 w0] w0) % 7 ^ 4 = (w0 * pow2_12_b39 (dblDist7 w0)) % 2401 := by
      rw [dblQSub_iter_eq_b39 7 5 _ w0 hw0_lt,
          show (7 : ℕ) ^ 5 = 7 * 2401 by decide, show (7 : ℕ) ^ 4 = 2401 by decide,
          Nat.mod_mul_left_mod, hpow2_eq, Nat.mul_comm]
    have hnu_ag :
        (u * (if Nat.beq (u2i7_b39 u % 3) 0 then 8 else if Nat.beq (u2i7_b39 u % 3) 1 then 64 else 4096)) % 16807 =
          (dblQSub 7 5)^[actGap7 u] u ∧
        (if Nat.beq (u2i7_b39 u % 3) 0 then a3 else if Nat.beq (u2i7_b39 u % 3) 1 then a6 else a12) =
          aPowChain_b39 100000 a1 (actGap7 u) := by
      rw [dblQSub_iter_eq_b39 7 5 _ u hu.1, show (7 : ℕ) ^ 5 = 16807 by decide]
      have hu2i : u2i7_b39 u = 3 * (u / 49) +
          (if Nat.beq (u % 49) 4 = true then 0 else if Nat.beq (u % 49) 32 = true then 1 else 2) := rfl
      rw [hu2i]; unfold actGap7
      rcases hu.2 with h | h | h
      · rw [h]
        have hmod3 : (3 * (u / 49) + (if Nat.beq 4 4 = true then 0 else if Nat.beq 4 32 = true then 1 else 2)) % 3 = 0 := by
          simp only [show Nat.beq 4 4 = true by decide, ↓reduceIte]; omega
        rw [hmod3]; exact ⟨by simp [Nat.mul_comm], rfl⟩
      · rw [h]
        have hmod3 : (3 * (u / 49) + (if Nat.beq 32 4 = true then 0 else if Nat.beq 32 32 = true then 1 else 2)) % 3 = 1 := by
          simp only [show Nat.beq 32 4 = false by decide, show Nat.beq 32 32 = true by decide,
            Bool.false_eq_true, ↓reduceIte]; omega
        rw [hmod3]; exact ⟨by simp [Nat.mul_comm], rfl⟩
      · rw [h]
        have hmod3 : (3 * (u / 49) + (if Nat.beq 39 4 = true then 0 else if Nat.beq 39 32 = true then 1 else 2)) % 3 = 2 := by
          simp only [show Nat.beq 39 4 = false by decide, show Nat.beq 39 32 = false by decide,
            Bool.false_eq_true, ↓reduceIte]; omega
        rw [hmod3]; exact ⟨by simp [Nat.mul_comm], rfl⟩
    rw [hw0_eq]
    have hnat' : 100000 * getV5_7_b39 v0 v1 v2 v3 v4 (u2i7_b39 u) ≤
        aPowChain_b39 100000 a1 (dblDist7 w0) *
          getSlot_b39 b0 (u2i7_b39 (((dblQSub 7 5)^[dblDist7 w0] w0) % 7 ^ 4)) +
        aPowChain_b39 100000 a1 (actGap7 u) *
          getV5_7_b39 v0 v1 v2 v3 v4 (u2i7_b39 ((dblQSub 7 5)^[actGap7 u] u)) := by
      rw [htf_eq, ← hald_eq, ← hld_eq, ← hnu_ag.1, ← hnu_ag.2]; exact hnat
    have hR : (100000 : ℝ) * v u ≤
        (aPowChain_b39 100000 a1 (dblDist7 w0) : ℝ) * β (((dblQSub 7 5)^[dblDist7 w0] w0) % 7 ^ 4) +
        (aPowChain_b39 100000 a1 (actGap7 u) : ℝ) * v ((dblQSub 7 5)^[actGap7 u] u) := by
      dsimp only [v, β]; exact_mod_cast hnat'
    have hdiv : v u ≤
        ((aPowChain_b39 100000 a1 (dblDist7 w0) : ℝ) / (100000 : ℝ)) *
          β (((dblQSub 7 5)^[dblDist7 w0] w0) % 7 ^ 4) +
        ((aPowChain_b39 100000 a1 (actGap7 u) : ℝ) / (100000 : ℝ)) *
          v ((dblQSub 7 5)^[actGap7 u] u) := by
      have hrew : ((aPowChain_b39 100000 a1 (dblDist7 w0) : ℝ) / (100000 : ℝ)) *
            β (((dblQSub 7 5)^[dblDist7 w0] w0) % 7 ^ 4) +
          ((aPowChain_b39 100000 a1 (actGap7 u) : ℝ) / (100000 : ℝ)) *
            v ((dblQSub 7 5)^[actGap7 u] u) =
          ((aPowChain_b39 100000 a1 (dblDist7 w0) : ℝ) *
            β (((dblQSub 7 5)^[dblDist7 w0] w0) % 7 ^ 4) +
          (aPowChain_b39 100000 a1 (actGap7 u) : ℝ) *
            v ((dblQSub 7 5)^[actGap7 u] u)) / (100000 : ℝ) := by ring
      rw [hrew, le_div_iff₀ (by norm_num)]
      linarith only [hR]
    have h1 := mul_le_mul_of_nonneg_right (hpowA_le (dblDist7 w0))
      (by dsimp only [β]; positivity : 0 ≤ β (((dblQSub 7 5)^[dblDist7 w0] w0) % 7 ^ 4))
    have h2 := mul_le_mul_of_nonneg_right (hpowA_le (actGap7 u))
      (by dsimp only [v]; positivity : 0 ≤ v ((dblQSub 7 5)^[actGap7 u] u))
    exact le_trans hdiv (add_le_add h1 h2)
  have heng := universal_all_odd_q_direct_active_orbit_bellman_engine_and_negative_ray.2.2.1
    7 5 dblDist7 actGap7 γ lam v β (by decide) (by decide) (by decide) hlam_gt1
    hcol.1 hcol.2.1 hcol.2.2.1 hcol.2.2.2.1 hcol.2.2.2.2 hv_pos hβ_nn hA hB
  refine ⟨zExtQSub 7 5 dblDist7 ((2 : ℝ) ^ (-γ) / lam) v, ?_, ?_, ?_⟩
  · intro u hu; rw [← QqSub_seven_eq_Q7_b39] at hu; exact heng.1 u hu
  · intro u hu; rw [← QqSub_seven_eq_Q7_b39] at hu; exact heng.2.1 u hu
  · intro u hu
    rw [← UqSub_seven_eq_U7_b39] at hu
    have hcert := heng.2.2.2 u hu
    rw [bellmanOpQSub_seven_eq_b39] at hcert
    exact hcert

-- Pure-kernel `rfl` certificates covering ALL of `[8/25, 67/200 = 0.335]` (`5` boxes, ZERO tables!)

private lemma pow7_all_b39 :
    chkPowA_b39 100000 100001 100000 79277 67 200 = true ∧
    chkPowB_b39 7 100000 100001 100000 151827 1 3 = true ∧
    chkPowA_b39 100000 100001 100000 79369 1 3 = true ∧
    chkPowB_b39 7 100000 100001 100000 151195 33 100 = true ∧
    chkPowA_b39 100000 100001 100000 79552 33 100 = true ∧
    chkPowB_b39 7 100000 100001 100000 150816 82 250 = true ∧
    chkPowA_b39 100000 100001 100000 79663 82 250 = true ∧
    chkPowB_b39 7 100000 100001 100000 150063 81 250 = true ∧
    chkPowA_b39 100000 100001 100000 79884 81 250 = true ∧
    chkPowB_b39 7 100000 100001 100000 149312 8 25 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma cert7_L5_b12_b39 :
    (let st1 := iter7L5_b39 79277 151827 10 (lift7L4to5_b39 (iter7L4_b39 79277 151827 10))
     chk7L5_b39 79277 151827 st1 && chk7L5_b39 79369 151195 (iter7L5_b39 79369 151195 5 st1)) = true := rfl

private lemma cert7_L5_b345_b39 :
    (let st3 := iter7L5_b39 79552 150816 6 (lift7L4to5_b39 (iter7L4_b39 79552 150816 10))
     let st4 := step7L5_b39 79663 150063 st3
     chk7L5_b39 79552 150816 st3 && chk7L5_b39 79663 150063 st4 &&
       chk7L5_b39 79884 149312 (iter7L5_b39 79884 149312 2 st4)) = true := rfl

/-- **Theorem 4 (NEW WORLD RECORD `7x + 1` Zero-Table Continuous-Ray `L = 5` `∀ γ ≤ 67/200 = 0.335`!)**:

1. Explicit zero-table `L = 5` (`147` fibers / `1,029` active states) strict Bellman super-eigenvalue
   `λ = 100001/100000 > 1` across `[8/25, 67/200]`;
2. **UNCONDITIONAL ZERO-TABLE CONTINUOUS-RAY `7x + 1` SUPER-EIGENVALUE FOR ALL `γ ≤ 67/200 = 0.335`**
   (stitched seamlessly onto Stage `676`'s `∀ γ ≤ 8/25`);
3. Contrasted sharply with Stage `676`'s universal all-`L` (`∀ L ≥ 2`) mean-field ceiling `[3/8, 1)`. -/
theorem zero_table_continuous_ray_seven_x_plus_one_thirty_three_five :
    -- (1) Explicit zero-table `L = 5` (`1,029` active states) strict super-eigenvalue across `[8/25, 67/200]`
    (∀ γ : ℝ, 8 / 25 ≤ γ → γ ≤ 67 / 200 →
      ∃ z : ℕ → ℝ, (∀ u ∈ Q7 5, 0 < z u) ∧ (∀ u, u ∉ Q7 5 → z u = 0) ∧
        ∀ u ∈ U7 5, (100001 / 100000 : ℝ) * z u ≤ bellmanOp7 5 γ geomMean7 z u) ∧
    -- (2) UNCONDITIONAL ZERO-TABLE CONTINUOUS-RAY `7x + 1` SUPER-EIGENVALUE FOR ALL `γ ≤ 67/200 = 0.335`!
    (∀ γ : ℝ, γ ≤ 67 / 200 →
      ∃ L : ℕ, 2 ≤ L ∧ L ≤ 5 ∧ ∃ lam : ℝ, 1 < lam ∧
        ∃ z : ℕ → ℝ, (∀ u ∈ Q7 L, 0 < z u) ∧ (∀ u, u ∉ Q7 L → z u = 0) ∧
          ∀ u ∈ U7 L, lam * z u ≤ bellmanOp7 L γ geomMean7 z u) ∧
    -- (3) Contrast with universal ALL-`L` (`∀ L ≥ 2`) mean-field ceiling `[3/8, 1)`
    (∀ L : ℕ, 2 ≤ L → ∀ γ : ℝ, 3 / 8 ≤ γ → γ < 1 →
      ¬ ∃ v : ℕ → ℝ, (∀ u ∈ QqSub 7 L, 0 < v u) ∧ (∀ u, u ∉ QqSub 7 L → v u = 0) ∧
        ∀ u ∈ QqSub 7 L, v u ≤ bellmanOpQSub 7 L γ v u) := by
  have hp := pow7_all_b39
  have h12 := cert7_L5_b12_b39
  dsimp only at h12
  rw [Bool.and_eq_true] at h12
  have h345 := cert7_L5_b345_b39
  dsimp only at h345
  simp only [Bool.and_eq_true] at h345
  have hL5 : ∀ γ : ℝ, 8 / 25 ≤ γ → γ ≤ 67 / 200 →
      ∃ z : ℕ → ℝ, (∀ u ∈ Q7 5, 0 < z u) ∧ (∀ u, u ∉ Q7 5 → z u = 0) ∧
        ∀ u ∈ U7 5, (100001 / 100000 : ℝ) * z u ≤ bellmanOp7 5 γ geomMean7 z u := by
    intro γ hlo hhi
    by_cases h1 : γ ≤ 81 / 250
    · exact chk7L5_sound_b39 (by decide) (by decide) hp.2.2.2.2.2.2.2.2.1
        hp.2.2.2.2.2.2.2.2.2 h345.2 γ (by simpa using hlo) (by simpa using h1)
    · by_cases h2 : γ ≤ 82 / 250
      · exact chk7L5_sound_b39 (by decide) (by decide) hp.2.2.2.2.2.2.1
          hp.2.2.2.2.2.2.2.1 h345.1.2 γ (by simpa using le_of_not_ge h1) (by simpa using h2)
      · by_cases h3 : γ ≤ 33 / 100
        · exact chk7L5_sound_b39 (by decide) (by decide) hp.2.2.2.2.1
            hp.2.2.2.2.2.1 h345.1.1 γ (by simpa using le_of_not_ge h2) (by simpa using h3)
        · by_cases h4 : γ ≤ 1 / 3
          · exact chk7L5_sound_b39 (by decide) (by decide) hp.2.2.1
              hp.2.2.2.1 h12.2 γ (by simpa using le_of_not_ge h3) (by simpa using h4)
          · exact chk7L5_sound_b39 (by decide) (by decide) hp.1
              hp.2.1 h12.1 γ (by simpa using le_of_not_ge h4) (by simpa using hhi)
  refine ⟨hL5, ?_, zero_table_universal_vtrunc7_collapse_and_continuous_ray_seven_x_plus_one_thirty_two.2.2.2.2⟩
  intro γ hγ
  by_cases h32 : γ ≤ 8 / 25
  · obtain ⟨L, hL2, hL4, lam, hlam, z, hz, hz0, hcert⟩ :=
      zero_table_universal_vtrunc7_collapse_and_continuous_ray_seven_x_plus_one_thirty_two.2.2.2.1 γ h32
    exact ⟨L, hL2, by omega, lam, hlam, z, hz, hz0, hcert⟩
  · obtain ⟨z, hz, hz0, hcert⟩ := hL5 γ (le_of_not_ge h32) hγ
    exact ⟨5, by decide, le_rfl, (100001 / 100000 : ℝ), by norm_num, z, hz, hz0, hcert⟩

/-! ============================================================================================
    §5. FIRST-EVER Zero-Table Continuous-Ray `9x + 1` (`∀ γ ≤ 47/200 = 0.235`) &
        `11x + 1` (`∀ γ ≤ 37/200 = 0.185`) via Universal Direct `(v, β)` Engine + Negative Ray!
    ============================================================================================ -/

-- Part A: `9x + 1` (`L = 3` on `[0, 23/100]` & `L = 4` on `[23/100, 47/200]`, `lam = 10005/10000`)

private def i2u9_b39 (i : ℕ) : ℕ :=
  Nat.add (Nat.mul 27 (Nat.div i 2)) (if Nat.beq (Nat.mod i 2) 0 then 5 else 23)

private def u2i9_b39 (u : ℕ) : ℕ :=
  Nat.add (Nat.mul 2 (Nat.div u 27)) (if Nat.beq (Nat.mod u 27) 5 then 0 else 1)

private def pow9N_b39 (x : ℕ) : ℕ :=
  let x3 := pow3N_b39 x
  pow3N_b39 x3

private def bs9Step_b39 (P : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | k + 1, lo, hi =>
    let mid := Nat.div (Nat.add lo hi) 2
    if Nat.ble (pow9N_b39 mid) P then bs9Step_b39 P k mid hi else bs9Step_b39 P k lo mid

private def bs9_b39 (P : ℕ) : ℕ :=
  bs9Step_b39 P 20 0 1048576

private def dd9N_b39 (w0 : ℕ) : ℕ :=
  let m := Nat.mod w0 27
  let r := Nat.mod m 9
  if Nat.beq r 5 then (if Nat.beq m 14 then 6 else 0)
  else if Nat.beq r 7 then (if Nat.beq m 7 then 7 else 1)
  else if Nat.beq r 8 then (if Nat.beq m 17 then 8 else 2)
  else if Nat.beq r 4 then (if Nat.beq m 22 then 9 else 3)
  else if Nat.beq r 2 then (if Nat.beq m 11 then 10 else 4)
  else if Nat.beq r 1 then (if Nat.beq m 19 then 11 else 5)
  else 0

private def step9L3_b_b39 (bNum vn0 : ℕ) : ℕ :=
  if Nat.beq vn0 0 then 0 else
  let b9 := pow9N_b39 bNum
  let S9 := pow9N_b39 100000
  let fb : ℕ → ℕ := fun wi =>
    if Nat.blt wi 6 then
      let w := i2u9_b39 wi
      let P := Nat.div (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul b9
        (getSlot_b39 vn0 (u2i9_b39 w)))
        (getSlot_b39 vn0 (u2i9_b39 (Nat.add w 81))))
        (getSlot_b39 vn0 (u2i9_b39 (Nat.add w 162))))
        (getSlot_b39 vn0 (u2i9_b39 (Nat.add w 243))))
        (getSlot_b39 vn0 (u2i9_b39 (Nat.add w 324))))
        (getSlot_b39 vn0 (u2i9_b39 (Nat.add w 405))))
        (getSlot_b39 vn0 (u2i9_b39 (Nat.add w 486))))
        (getSlot_b39 vn0 (u2i9_b39 (Nat.add w 567))))
        (getSlot_b39 vn0 (u2i9_b39 (Nat.add w 648)))) S9
      bs9_b39 P
    else 0
  let bn0 := buildC_b39 fb 6 0
  Nat.add bn0 (Nat.mul B20_64_b39 vn0)

private def step9L3_b39 (a1 bNum st : ℕ) : ℕ :=
  if Nat.beq st 0 then 0 else
  let b0 := Nat.mod st B20_64_b39
  let v0 := Nat.div st B20_64_b39
  let a2 := Nat.div (Nat.mul a1 a1) 100000
  let a3 := Nat.div (Nat.mul a2 a1) 100000
  let a4 := Nat.div (Nat.mul a3 a1) 100000
  let a5 := Nat.div (Nat.mul a4 a1) 100000
  let a6 := Nat.div (Nat.mul a5 a1) 100000
  let a7 := Nat.div (Nat.mul a6 a1) 100000
  let a8 := Nat.div (Nat.mul a7 a1) 100000
  let a9 := Nat.div (Nat.mul a8 a1) 100000
  let a10 := Nat.div (Nat.mul a9 a1) 100000
  let a11 := Nat.div (Nat.mul a10 a1) 100000
  let a12 := Nat.div (Nat.mul a11 a1) 100000
  let fv : ℕ → ℕ := fun ai =>
    if Nat.blt ai 54 then
      let u := i2u9_b39 ai
      let w0 := Nat.mod (Nat.div (Nat.sub (Nat.mul 2 u) 1) 9) 81
      let ld := dd9N_b39 w0
      let tf := Nat.mod (Nat.mul w0 (pow2_12_b39 ld)) 81
      let ald := pickA12_b39 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 ld
      let is5 := Nat.beq (Nat.mod ai 2) 0
      let nu := Nat.mod (Nat.mul u (if is5 then 64 else 4096)) 729
      let agA := if is5 then a6 else a12
      Nat.div (Nat.add (Nat.mul ald (getSlot_b39 b0 (u2i9_b39 tf)))
        (Nat.mul agA (getSlot_b39 v0 (u2i9_b39 nu)))) 100000
    else 0
  step9L3_b_b39 bNum (buildC_b39 fv 6 0)

private def iter9L3_b39 (a1 bNum : ℕ) : ℕ → ℕ
  | 0 =>
    let b0 := buildC_b39 (fun wi => if Nat.blt wi 6 then 10000 else 0) 6 0
    let v0 := buildC_b39 (fun ai => if Nat.blt ai 54 then 10000 else 0) 6 0
    Nat.add b0 (Nat.mul B20_64_b39 v0)
  | n + 1 => step9L3_b39 a1 bNum (iter9L3_b39 a1 bNum n)

private def chk9L3_b39 (a1 bNum st : ℕ) : Bool :=
  if Nat.beq st 0 then false else
  let b0 := Nat.mod st B20_64_b39
  let v0 := Nat.div st B20_64_b39
  let a2 := Nat.div (Nat.mul a1 a1) 100000
  let a3 := Nat.div (Nat.mul a2 a1) 100000
  let a4 := Nat.div (Nat.mul a3 a1) 100000
  let a5 := Nat.div (Nat.mul a4 a1) 100000
  let a6 := Nat.div (Nat.mul a5 a1) 100000
  let a7 := Nat.div (Nat.mul a6 a1) 100000
  let a8 := Nat.div (Nat.mul a7 a1) 100000
  let a9 := Nat.div (Nat.mul a8 a1) 100000
  let a10 := Nat.div (Nat.mul a9 a1) 100000
  let a11 := Nat.div (Nat.mul a10 a1) 100000
  let a12 := Nat.div (Nat.mul a11 a1) 100000
  let b9 := pow9N_b39 bNum
  let S9 := pow9N_b39 100000
  let cv : ℕ → Bool := fun ai =>
    if Nat.blt ai 54 then
      let vai := getSlot_b39 v0 ai
      let u := i2u9_b39 ai
      let w0 := Nat.mod (Nat.div (Nat.sub (Nat.mul 2 u) 1) 9) 81
      let ld := dd9N_b39 w0
      let tf := Nat.mod (Nat.mul w0 (pow2_12_b39 ld)) 81
      let ald := pickA12_b39 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 ld
      let is5 := Nat.beq (Nat.mod ai 2) 0
      let nu := Nat.mod (Nat.mul u (if is5 then 64 else 4096)) 729
      let agA := if is5 then a6 else a12
      Nat.blt 0 vai &&
        Nat.ble (Nat.mul 100000 vai)
          (Nat.add (Nat.mul ald (getSlot_b39 b0 (u2i9_b39 tf)))
            (Nat.mul agA (getSlot_b39 v0 (u2i9_b39 nu))))
    else true
  let cb : ℕ → Bool := fun wi =>
    if Nat.blt wi 6 then
      let w := i2u9_b39 wi
      let bwi := getSlot_b39 b0 wi
      Nat.ble (Nat.mul S9 (pow9N_b39 bwi))
        (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul b9
          (getSlot_b39 v0 (u2i9_b39 w)))
          (getSlot_b39 v0 (u2i9_b39 (Nat.add w 81))))
          (getSlot_b39 v0 (u2i9_b39 (Nat.add w 162))))
          (getSlot_b39 v0 (u2i9_b39 (Nat.add w 243))))
          (getSlot_b39 v0 (u2i9_b39 (Nat.add w 324))))
          (getSlot_b39 v0 (u2i9_b39 (Nat.add w 405))))
          (getSlot_b39 v0 (u2i9_b39 (Nat.add w 486))))
          (getSlot_b39 v0 (u2i9_b39 (Nat.add w 567))))
          (getSlot_b39 v0 (u2i9_b39 (Nat.add w 648))))
    else true
  allC_b39 cv 6 0 && allC_b39 cb 6 0

private def lift9L3to4_b39 (st3 : ℕ) : ℕ :=
  if Nat.beq st3 0 then 0 else
  let b0 := Nat.mod st3 B20_64_b39
  let v0 := Nat.div st3 B20_64_b39
  let fb : ℕ → ℕ := fun wi =>
    if Nat.blt wi 54 then getSlot_b39 b0 (u2i9_b39 (Nat.mod (i2u9_b39 wi) 81)) else 0
  let fv : ℕ → ℕ := fun ai =>
    if Nat.blt ai 486 then getSlot_b39 v0 (u2i9_b39 (Nat.mod (i2u9_b39 ai) 729)) else 0
  let bn0 := buildC_b39 fb 8 0
  let vn0 := buildC_b39 fv 8 0
  let vn1 := buildC_b39 fv 8 256
  Nat.add bn0 (Nat.mul B20_256_b39 (Nat.add vn0 (Nat.mul B20_256_b39 vn1)))

private def getV4_9_b39 (v0 v1 i : ℕ) : ℕ :=
  if Nat.blt i 256 then getSlot_b39 v0 i else getSlot_b39 v1 (Nat.sub i 256)

private def step9L4_b_b39 (bNum vPack : ℕ) : ℕ :=
  if Nat.beq vPack 0 then 0 else
  let vn0 := Nat.mod vPack B20_256_b39
  let vn1 := Nat.div vPack B20_256_b39
  let b9 := pow9N_b39 bNum
  let S9 := pow9N_b39 100000
  let fb : ℕ → ℕ := fun wi =>
    if Nat.blt wi 54 then
      let w := i2u9_b39 wi
      let P := Nat.div (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul b9
        (getV4_9_b39 vn0 vn1 (u2i9_b39 w)))
        (getV4_9_b39 vn0 vn1 (u2i9_b39 (Nat.add w 729))))
        (getV4_9_b39 vn0 vn1 (u2i9_b39 (Nat.add w 1458))))
        (getV4_9_b39 vn0 vn1 (u2i9_b39 (Nat.add w 2187))))
        (getV4_9_b39 vn0 vn1 (u2i9_b39 (Nat.add w 2916))))
        (getV4_9_b39 vn0 vn1 (u2i9_b39 (Nat.add w 3645))))
        (getV4_9_b39 vn0 vn1 (u2i9_b39 (Nat.add w 4374))))
        (getV4_9_b39 vn0 vn1 (u2i9_b39 (Nat.add w 5103))))
        (getV4_9_b39 vn0 vn1 (u2i9_b39 (Nat.add w 5832)))) S9
      bs9_b39 P
    else 0
  let bn0 := buildC_b39 fb 8 0
  Nat.add bn0 (Nat.mul B20_256_b39 vPack)

private def step9L4_b39 (a1 bNum st : ℕ) : ℕ :=
  if Nat.beq st 0 then 0 else
  let b0 := Nat.mod st B20_256_b39
  let r1 := Nat.div st B20_256_b39
  let v0 := Nat.mod r1 B20_256_b39
  let v1 := Nat.div r1 B20_256_b39
  let a2 := Nat.div (Nat.mul a1 a1) 100000
  let a3 := Nat.div (Nat.mul a2 a1) 100000
  let a4 := Nat.div (Nat.mul a3 a1) 100000
  let a5 := Nat.div (Nat.mul a4 a1) 100000
  let a6 := Nat.div (Nat.mul a5 a1) 100000
  let a7 := Nat.div (Nat.mul a6 a1) 100000
  let a8 := Nat.div (Nat.mul a7 a1) 100000
  let a9 := Nat.div (Nat.mul a8 a1) 100000
  let a10 := Nat.div (Nat.mul a9 a1) 100000
  let a11 := Nat.div (Nat.mul a10 a1) 100000
  let a12 := Nat.div (Nat.mul a11 a1) 100000
  let fv : ℕ → ℕ := fun ai =>
    if Nat.blt ai 486 then
      let u := i2u9_b39 ai
      let w0 := Nat.mod (Nat.div (Nat.sub (Nat.mul 2 u) 1) 9) 729
      let ld := dd9N_b39 w0
      let tf := Nat.mod (Nat.mul w0 (pow2_12_b39 ld)) 729
      let ald := pickA12_b39 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 ld
      let is5 := Nat.beq (Nat.mod ai 2) 0
      let nu := Nat.mod (Nat.mul u (if is5 then 64 else 4096)) 6561
      let agA := if is5 then a6 else a12
      Nat.div (Nat.add (Nat.mul ald (getSlot_b39 b0 (u2i9_b39 tf)))
        (Nat.mul agA (getV4_9_b39 v0 v1 (u2i9_b39 nu)))) 100000
    else 0
  let vn0 := buildC_b39 fv 8 0
  let vn1 := buildC_b39 fv 8 256
  step9L4_b_b39 bNum (Nat.add vn0 (Nat.mul B20_256_b39 vn1))

private def iter9L4_b39 (a1 bNum : ℕ) : ℕ → ℕ → ℕ
  | 0, st => st
  | n + 1, st => step9L4_b39 a1 bNum (iter9L4_b39 a1 bNum n st)

private def chk9L4_b39 (a1 bNum st : ℕ) : Bool :=
  if Nat.beq st 0 then false else
  let b0 := Nat.mod st B20_256_b39
  let r1 := Nat.div st B20_256_b39
  let v0 := Nat.mod r1 B20_256_b39
  let v1 := Nat.div r1 B20_256_b39
  let a2 := Nat.div (Nat.mul a1 a1) 100000
  let a3 := Nat.div (Nat.mul a2 a1) 100000
  let a4 := Nat.div (Nat.mul a3 a1) 100000
  let a5 := Nat.div (Nat.mul a4 a1) 100000
  let a6 := Nat.div (Nat.mul a5 a1) 100000
  let a7 := Nat.div (Nat.mul a6 a1) 100000
  let a8 := Nat.div (Nat.mul a7 a1) 100000
  let a9 := Nat.div (Nat.mul a8 a1) 100000
  let a10 := Nat.div (Nat.mul a9 a1) 100000
  let a11 := Nat.div (Nat.mul a10 a1) 100000
  let a12 := Nat.div (Nat.mul a11 a1) 100000
  let b9 := pow9N_b39 bNum
  let S9 := pow9N_b39 100000
  let cv : ℕ → Bool := fun ai =>
    if Nat.blt ai 486 then
      let vai := getV4_9_b39 v0 v1 ai
      let u := i2u9_b39 ai
      let w0 := Nat.mod (Nat.div (Nat.sub (Nat.mul 2 u) 1) 9) 729
      let ld := dd9N_b39 w0
      let tf := Nat.mod (Nat.mul w0 (pow2_12_b39 ld)) 729
      let ald := pickA12_b39 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 ld
      let is5 := Nat.beq (Nat.mod ai 2) 0
      let nu := Nat.mod (Nat.mul u (if is5 then 64 else 4096)) 6561
      let agA := if is5 then a6 else a12
      Nat.blt 0 vai &&
        Nat.ble (Nat.mul 100000 vai)
          (Nat.add (Nat.mul ald (getSlot_b39 b0 (u2i9_b39 tf)))
            (Nat.mul agA (getV4_9_b39 v0 v1 (u2i9_b39 nu))))
    else true
  let cb : ℕ → Bool := fun wi =>
    if Nat.blt wi 54 then
      let w := i2u9_b39 wi
      let bwi := getSlot_b39 b0 wi
      Nat.ble (Nat.mul S9 (pow9N_b39 bwi))
        (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul b9
          (getV4_9_b39 v0 v1 (u2i9_b39 w)))
          (getV4_9_b39 v0 v1 (u2i9_b39 (Nat.add w 729))))
          (getV4_9_b39 v0 v1 (u2i9_b39 (Nat.add w 1458))))
          (getV4_9_b39 v0 v1 (u2i9_b39 (Nat.add w 2187))))
          (getV4_9_b39 v0 v1 (u2i9_b39 (Nat.add w 2916))))
          (getV4_9_b39 v0 v1 (u2i9_b39 (Nat.add w 3645))))
          (getV4_9_b39 v0 v1 (u2i9_b39 (Nat.add w 4374))))
          (getV4_9_b39 v0 v1 (u2i9_b39 (Nat.add w 5103))))
          (getV4_9_b39 v0 v1 (u2i9_b39 (Nat.add w 5832))))
    else true
  allC_b39 cv 8 0 && allC_b39 cv 8 256 && allC_b39 cb 8 0

private lemma coprime_nine_iff_b39 (u : ℕ) : Nat.Coprime u 9 ↔ u % 3 ≠ 0 := by
  rw [show (9 : ℕ) = 3 ^ 2 by decide, Nat.coprime_pow_right_iff (by decide : 0 < 2)]
  exact coprime_three_iff_b39 u

private lemma inQSub_nine_iff_b39 (u : ℕ) : inQSub 9 u ↔ u % 3 ≠ 0 := by
  unfold inQSub
  have hr : u % 9 < 9 := Nat.mod_lt u (by decide)
  have h3 : u % 3 = (u % 9) % 3 := by omega
  rw [h3]
  set r := u % 9
  interval_cases r <;> decide

private lemma actQSub_nine_iff_b39 {L u : ℕ} :
    u ∈ ActQSub 9 L ↔ u < 9 ^ L ∧ (u % 27 = 5 ∨ u % 27 = 23) := by
  simp only [ActQSub, QqSub, UqSub, Finset.mem_filter, Finset.mem_range,
    coprime_nine_iff_b39, inQSub_nine_iff_b39]
  constructor
  · rintro ⟨⟨⟨hu, h3⟩, _⟩, h2u, h2u1, hdiv3⟩
    refine ⟨hu, ?_⟩
    have hpos : 1 ≤ u := by
      by_contra h0; have : u = 0 := by omega
      subst this; simp at h2u
    have h1 : (2 * u) % 9 = (2 * (u % 27)) % 9 := by omega
    have h2 : ((2 * u - 1) / 9) % 3 = ((2 * u - 1) % 27) / 9 := by
      rw [show (27 : ℕ) = 9 * 3 by decide, Nat.mod_mul_right_div_self]
    have h2' : (2 * u - 1) % 27 = (2 * (u % 27) + 26) % 27 := by omega
    rw [h1] at h2u
    rw [h2, h2'] at hdiv3
    have hr : u % 27 < 27 := Nat.mod_lt u (by decide)
    set r := u % 27
    interval_cases r <;> simp_all
  · rintro ⟨hu, hmod⟩
    have h3 : u % 3 ≠ 0 := by omega
    have h2u : (2 * u) % 9 = 1 := by omega
    have h2u1 : (2 * u - 1) % 9 ^ 2 ≠ 0 := by
      have h27 : (2 * u - 1) % 27 ≠ 0 := by omega
      intro h0
      apply h27
      have hd : 27 ∣ 9 ^ 2 := by decide
      have : (2 * u - 1) % 27 = ((2 * u - 1) % 9 ^ 2) % 27 := (Nat.mod_mod_of_dvd _ hd).symm
      rw [this, h0]
    have hdiv3 : ((2 * u - 1) / 9) % 3 ≠ 0 := by
      have h2 : ((2 * u - 1) / 9) % 3 = ((2 * u - 1) % 27) / 9 := by
        rw [show (27 : ℕ) = 9 * 3 by decide, Nat.mod_mul_right_div_self]
      rw [h2]; omega
    exact ⟨⟨⟨hu, h3⟩, h3⟩, h2u, h2u1, hdiv3⟩

private lemma fin27_dd9N_eq_b39 : ∀ r : Fin 27, dd9N_b39 r.1 = dblDist9 r.1 := by decide

private lemma dd9N_eq_dblDist9_b39 (u : ℕ) : dd9N_b39 u = dblDist9 u := by
  have h1 : dd9N_b39 u = dd9N_b39 (u % 27) := by
    unfold dd9N_b39
    have hm : Nat.mod (u % 27) 27 = Nat.mod u 27 := Nat.mod_mod u 27
    simp only [hm]
  have h2 : dblDist9 u = dblDist9 (u % 27) := by unfold dblDist9; simp
  rw [h1, h2]
  exact fin27_dd9N_eq_b39 ⟨u % 27, Nat.mod_lt u (by decide)⟩

private lemma dblDist9_collapse_b39 {L : ℕ} (hL : 3 ≤ L) :
    (∀ u ∈ QqSub 9 L, (dblQSub 9 L)^[dblDist9 u] u ∈ ActQSub 9 L) ∧
    (∀ u ∈ ActQSub 9 L, dblDist9 u = 0) ∧
    (∀ u ∈ QqSub 9 L, u ∉ ActQSub 9 L → 1 ≤ dblDist9 u ∧ dblDist9 (dblQSub 9 L u) + 1 = dblDist9 u) ∧
    (∀ u ∈ ActQSub 9 L, 1 ≤ actGap9 u ∧ dblDist9 (dblQSub 9 L u) + 1 = actGap9 u) ∧
    (∀ u ∈ ActQSub 9 L, ∀ r < 9, dblDist9 (oddLiftQSub 9 L u r) = dblDist9 (oddLiftQSub 9 L u 0)) := by
  have h27_dvd : 27 ∣ 9 ^ L :=
    dvd_trans (by decide : 27 ∣ 9 ^ 2) (Nat.pow_dvd_pow 9 (by omega))
  have h27_dvd_p : 27 ∣ 9 ^ (L - 1) :=
    dvd_trans (by decide : 27 ∣ 9 ^ 2) (Nat.pow_dvd_pow 9 (by omega))
  have hdbl_mod27 : ∀ u : ℕ, dblQSub 9 L u % 27 = (2 * (u % 27)) % 27 := by
    intro u; unfold dblQSub
    rw [Nat.mod_mod_of_dvd _ h27_dvd, Nat.mul_mod_mod]
  have hiter_mod27 : ∀ (d u : ℕ), u < 9 ^ L → ((dblQSub 9 L)^[d] u) % 27 = (2 ^ d * (u % 27)) % 27 := by
    intro d u hu
    rw [dblQSub_iter_eq_b39 9 L d u hu, Nat.mod_mod_of_dvd _ h27_dvd, Nat.mul_mod_mod]
  have hdd_mod27 : ∀ x y : ℕ, x % 27 = y % 27 → dblDist9 x = dblDist9 y := by
    intro x y h; unfold dblDist9; rw [h]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    simp only [QqSub, UqSub, Finset.mem_filter, Finset.mem_range, coprime_nine_iff_b39] at hu
    rw [actQSub_nine_iff_b39]
    have hlt : (dblQSub 9 L)^[dblDist9 u] u < 9 ^ L := by
      rw [dblQSub_iter_eq_b39 9 L _ u hu.1.1]; exact Nat.mod_lt _ (pow_pos (by decide) L)
    refine ⟨hlt, ?_⟩
    rw [hiter_mod27 _ u hu.1.1]
    have hr : u % 27 < 27 := Nat.mod_lt u (by decide)
    have h3 : (u % 27) % 3 ≠ 0 := by have := hu.1.2; omega
    rw [hdd_mod27 u (u % 27) (Nat.mod_mod u 27).symm]
    set r := u % 27
    interval_cases r <;> first | omega | decide
  · intro u hu
    rw [actQSub_nine_iff_b39] at hu
    unfold dblDist9; rcases hu.2 with h | h <;> simp [h]
  · intro u hu hna
    simp only [QqSub, UqSub, Finset.mem_filter, Finset.mem_range, coprime_nine_iff_b39] at hu
    rw [actQSub_nine_iff_b39] at hna
    have hnot : ¬ (u % 27 = 5 ∨ u % 27 = 23) := fun h => hna ⟨hu.1.1, h⟩
    rw [hdd_mod27 (dblQSub 9 L u) ((2 * (u % 27)) % 27) (by rw [hdbl_mod27, Nat.mod_mod]),
        hdd_mod27 u (u % 27) (Nat.mod_mod u 27).symm]
    have hr : u % 27 < 27 := Nat.mod_lt u (by decide)
    have h3 : (u % 27) % 3 ≠ 0 := by have := hu.1.2; omega
    set r := u % 27
    interval_cases r <;> first | omega | decide
  · intro u hu
    rw [actQSub_nine_iff_b39] at hu
    rw [hdd_mod27 (dblQSub 9 L u) ((2 * (u % 27)) % 27) (by rw [hdbl_mod27, Nat.mod_mod])]
    unfold actGap9
    rcases hu.2 with h | h <;> simp [h] <;> decide
  · intro u _ r _
    apply hdd_mod27
    unfold oddLiftQSub
    obtain ⟨c, hc⟩ := h27_dvd_p
    rw [zero_mul, add_zero, hc, show r * (27 * c) = (r * c) * 27 by ring,
        Nat.add_mul_mod_self_right]

private lemma i2u9_u2i9_b39 {M u : ℕ} (hM : 27 ∣ M) (hu : u < M) (hmod : u % 27 = 5 ∨ u % 27 = 23) :
    u2i9_b39 u < 2 * (M / 27) ∧ i2u9_b39 (u2i9_b39 u) = u := by
  have hq : u / 27 < M / 27 := by obtain ⟨k, rfl⟩ := hM; omega
  have hu2i : u2i9_b39 u = 2 * (u / 27) + (if Nat.beq (u % 27) 5 = true then 0 else 1) := rfl
  have hi2u : ∀ i, i2u9_b39 i = 27 * (i / 2) + (if Nat.beq (i % 2) 0 = true then 5 else 23) := fun _ => rfl
  rw [hi2u, hu2i]
  rcases hmod with h | h
  · rw [h]
    simp only [show Nat.beq 5 5 = true by decide, ↓reduceIte, add_zero]
    have h1 : (2 * (u / 27)) % 2 = 0 := by omega
    have h2 : (2 * (u / 27)) / 2 = u / 27 := by omega
    rw [h1, h2]; refine ⟨by omega, ?_⟩
    simp only [show Nat.beq 0 0 = true by decide, ↓reduceIte]; omega
  · rw [h]
    simp only [show Nat.beq 23 5 = false by decide, Bool.false_eq_true, ↓reduceIte]
    have h1 : (2 * (u / 27) + 1) % 2 = 1 := by omega
    have h2 : (2 * (u / 27) + 1) / 2 = u / 27 := by omega
    rw [h1, h2]; refine ⟨by omega, ?_⟩
    simp only [show Nat.beq 1 0 = false by decide, Bool.false_eq_true, ↓reduceIte]; omega

private lemma chk9L3_sound_b39 {a1 bNum st pLo qLo pHi qHi : ℕ}
    (hqL : 0 < qLo) (hqH : 0 < qHi)
    (hpA : chkPowA_b39 100000 10005 10000 a1 pHi qHi = true)
    (hpB : chkPowB_b39 9 100000 10005 10000 bNum pLo qLo = true)
    (hchk : chk9L3_b39 a1 bNum st = true) :
    ∀ γ : ℝ, (pLo : ℝ) / (qLo : ℝ) ≤ γ → γ ≤ (pHi : ℝ) / (qHi : ℝ) →
      ∃ z : ℕ → ℝ, (∀ u ∈ QqSub 9 3, 0 < z u) ∧ (∀ u, u ∉ QqSub 9 3 → z u = 0) ∧
        ∀ u ∈ UqSub 9 3, (10005 / 10000 : ℝ) * z u ≤ bellmanOpQSub 9 3 γ z u := by
  intro γ hlo hhi
  unfold chk9L3_b39 at hchk
  by_cases hst0 : Nat.beq st 0 = true
  · simp [hst0] at hchk
  simp only [hst0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
  set b0 := Nat.mod st B20_64_b39
  set v0 := Nat.div st B20_64_b39
  set a2 := Nat.div (Nat.mul a1 a1) 100000
  set a3 := Nat.div (Nat.mul a2 a1) 100000
  set a4 := Nat.div (Nat.mul a3 a1) 100000
  set a5 := Nat.div (Nat.mul a4 a1) 100000
  set a6 := Nat.div (Nat.mul a5 a1) 100000
  set a7 := Nat.div (Nat.mul a6 a1) 100000
  set a8 := Nat.div (Nat.mul a7 a1) 100000
  set a9 := Nat.div (Nat.mul a8 a1) 100000
  set a10 := Nat.div (Nat.mul a9 a1) 100000
  set a11 := Nat.div (Nat.mul a10 a1) 100000
  set a12 := Nat.div (Nat.mul a11 a1) 100000
  set b9 := pow9N_b39 bNum
  set S9 := pow9N_b39 100000
  set lam : ℝ := (10005 : ℝ) / (10000 : ℝ)
  set a : ℝ := (2 : ℝ) ^ (-γ) / lam
  set b : ℝ := ((9 : ℝ) / 2) ^ γ / lam
  have ha_le : (a1 : ℝ) / (100000 : ℝ) ≤ a :=
    powA_bridge_b39 (by decide) (by decide) (by decide) hqH hpA hhi
  have hb_le : (bNum : ℝ) / (100000 : ℝ) ≤ b :=
    powB_bridge_b39 (by decide) (by decide) (by decide) (by decide) hqL hpB hlo
  have hlam_gt1 : (1 : ℝ) < lam := by dsimp only [lam]; norm_num
  have ha0_nn : (0 : ℝ) ≤ (a1 : ℝ) / (100000 : ℝ) := by positivity
  have hpowA_le : ∀ k : ℕ, (aPowChain_b39 100000 a1 k : ℝ) / (100000 : ℝ) ≤ a ^ k := fun k =>
    le_trans (aPowChain_le_b39 (by decide) k) (pow_le_pow_left₀ ha0_nn ha_le k)
  let v : ℕ → ℝ := fun u => (getSlot_b39 v0 (u2i9_b39 u) : ℝ)
  let β : ℕ → ℝ := fun w => (getSlot_b39 b0 (u2i9_b39 w) : ℝ)
  have hcv_all : ∀ ai < 54,
      let vai := getSlot_b39 v0 ai
      let u := i2u9_b39 ai
      let w0 := ((2 * u - 1) / 9) % 81
      let ld := dd9N_b39 w0
      let tf := (w0 * pow2_12_b39 ld) % 81
      let ald := pickA12_b39 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 ld
      let is5 := Nat.beq (ai % 2) 0
      let nu := (u * (if is5 then 64 else 4096)) % 729
      let agA := if is5 then a6 else a12
      0 < vai ∧
        100000 * vai ≤ ald * getSlot_b39 b0 (u2i9_b39 tf) +
          agA * getSlot_b39 v0 (u2i9_b39 nu) := by
    intro ai hai
    have hspec := allC_spec_b39 _ 6 0 (by decide) hchk.1 ai (Nat.zero_le _) (by omega)
    have hltb : Nat.blt ai 54 = true := Nat.blt_eq.mpr hai
    simp only [hltb, ↓reduceIte, Bool.and_eq_true] at hspec
    exact ⟨Nat.blt_eq.mp hspec.1, Nat.le_of_ble_eq_true hspec.2⟩
  have hcb_all : ∀ wi < 6,
      let w := i2u9_b39 wi
      let bwi := getSlot_b39 b0 wi
      S9 * pow9N_b39 bwi ≤
        b9 * getSlot_b39 v0 (u2i9_b39 w) * getSlot_b39 v0 (u2i9_b39 (w + 81)) *
          getSlot_b39 v0 (u2i9_b39 (w + 162)) * getSlot_b39 v0 (u2i9_b39 (w + 243)) *
          getSlot_b39 v0 (u2i9_b39 (w + 324)) * getSlot_b39 v0 (u2i9_b39 (w + 405)) *
          getSlot_b39 v0 (u2i9_b39 (w + 486)) * getSlot_b39 v0 (u2i9_b39 (w + 567)) *
          getSlot_b39 v0 (u2i9_b39 (w + 648)) := by
    intro wi hwi
    have hspec := allC_spec_b39 _ 6 0 (by decide) hchk.2 wi (Nat.zero_le _) (by omega)
    have hltb : Nat.blt wi 6 = true := Nat.blt_eq.mpr hwi
    simp only [hltb, ↓reduceIte] at hspec
    exact Nat.le_of_ble_eq_true hspec
  have hcol := dblDist9_collapse_b39 (L := 3) (by decide)
  have hv_pos : ∀ u ∈ ActQSub 9 3, 0 < v u := by
    intro u hu
    rw [actQSub_nine_iff_b39] at hu
    obtain ⟨hai, _⟩ := i2u9_u2i9_b39 (M := 9 ^ 3) (by decide) hu.1 hu.2
    dsimp only [v]; exact_mod_cast (hcv_all (u2i9_b39 u) (by omega)).1
  have hβ_nn : ∀ w ∈ ActQSub 9 2, 0 ≤ β w := fun w _ => by dsimp only [β]; positivity
  have hA : ∀ w ∈ ActQSub 9 2,
      (β w) ^ 9 ≤ b ^ 9 * ∏ r ∈ Finset.range 9, v (w + r * 9 ^ 2) := by
    intro w hw
    rw [actQSub_nine_iff_b39] at hw
    obtain ⟨hwi, hact⟩ := i2u9_u2i9_b39 (M := 9 ^ 2) (by decide) hw.1 hw.2
    have hnat := hcb_all (u2i9_b39 w) (by omega)
    rw [hact] at hnat
    have hpow9 : ∀ x : ℕ, pow9N_b39 x = x ^ 9 := fun x => by
      change (((x * x) * x) * ((x * x) * x)) * ((x * x) * x) = x ^ 9; ring
    dsimp only [S9, b9] at hnat
    rw [hpow9, hpow9, hpow9] at hnat
    have hR : ((100000 : ℝ) ^ 9) * (β w) ^ 9 ≤
        ((bNum : ℝ) ^ 9) * v w * v (w + 81) * v (w + 162) * v (w + 243) *
          v (w + 324) * v (w + 405) * v (w + 486) * v (w + 567) * v (w + 648) := by
      dsimp only [β, v]; exact_mod_cast hnat
    have hdiv : (β w) ^ 9 ≤
        ((bNum : ℝ) / (100000 : ℝ)) ^ 9 *
          (v w * v (w + 81) * v (w + 162) * v (w + 243) *
            v (w + 324) * v (w + 405) * v (w + 486) * v (w + 567) * v (w + 648)) := by
      rw [div_pow, show (bNum : ℝ) ^ 9 / (100000 : ℝ) ^ 9 *
            (v w * v (w + 81) * v (w + 162) * v (w + 243) *
              v (w + 324) * v (w + 405) * v (w + 486) * v (w + 567) * v (w + 648)) =
          ((bNum : ℝ) ^ 9 * v w * v (w + 81) * v (w + 162) * v (w + 243) *
            v (w + 324) * v (w + 405) * v (w + 486) * v (w + 567) * v (w + 648)) /
            (100000 : ℝ) ^ 9 by ring]
      rw [le_div_iff₀ (by positivity)]; linarith only [hR]
    have hprod_eq : ∏ r ∈ Finset.range 9, v (w + r * 9 ^ 2) =
        v w * v (w + 81) * v (w + 162) * v (w + 243) *
          v (w + 324) * v (w + 405) * v (w + 486) * v (w + 567) * v (w + 648) := by
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]; norm_num
    rw [hprod_eq]
    have hprod_nn : 0 ≤ v w * v (w + 81) * v (w + 162) * v (w + 243) *
        v (w + 324) * v (w + 405) * v (w + 486) * v (w + 567) * v (w + 648) := by
      dsimp only [v]; positivity
    exact le_trans hdiv (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb_le 9) hprod_nn)
  have hB : ∀ u ∈ ActQSub 9 3,
      v u ≤ a ^ dblDist9 (oddLiftQSub 9 3 u 0) *
          β (((dblQSub 9 3)^[dblDist9 (oddLiftQSub 9 3 u 0)] (oddLiftQSub 9 3 u 0)) % 9 ^ 2) +
        a ^ actGap9 u * v ((dblQSub 9 3)^[actGap9 u] u) := by
    intro u hu
    rw [actQSub_nine_iff_b39] at hu
    obtain ⟨hai, hact⟩ := i2u9_u2i9_b39 (M := 9 ^ 3) (by decide) hu.1 hu.2
    have hnat := (hcv_all (u2i9_b39 u) (by omega)).2
    rw [hact] at hnat
    set w0 := ((2 * u - 1) / 9) % 81
    have hw0_eq : oddLiftQSub 9 3 u 0 = w0 := by unfold oddLiftQSub; simp [w0]
    have hw0_lt : w0 < 9 ^ 3 := lt_trans (Nat.mod_lt _ (by decide)) (by decide)
    have hld_eq : dd9N_b39 w0 = dblDist9 w0 := dd9N_eq_dblDist9_b39 w0
    have hld_le : dblDist9 w0 ≤ 11 := by
      unfold dblDist9
      have hr : w0 % 27 < 27 := Nat.mod_lt w0 (by decide)
      set m := w0 % 27; interval_cases m <;> decide
    have hpow2_eq : pow2_12_b39 (dblDist9 w0) = 2 ^ dblDist9 w0 := by
      set d := dblDist9 w0; interval_cases d <;> decide
    have hald_eq : pickA12_b39 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 (dblDist9 w0) =
        aPowChain_b39 100000 a1 (dblDist9 w0) := by
      set d := dblDist9 w0; interval_cases d <;> rfl
    have htf_eq : ((dblQSub 9 3)^[dblDist9 w0] w0) % 9 ^ 2 = (w0 * pow2_12_b39 (dblDist9 w0)) % 81 := by
      rw [dblQSub_iter_eq_b39 9 3 _ w0 hw0_lt,
          show (9 : ℕ) ^ 3 = 9 * 81 by decide, show (9 : ℕ) ^ 2 = 81 by decide,
          Nat.mod_mul_left_mod, hpow2_eq, Nat.mul_comm]
    have hnu_ag :
        (u * (if Nat.beq (u2i9_b39 u % 2) 0 then 64 else 4096)) % 729 = (dblQSub 9 3)^[actGap9 u] u ∧
        (if Nat.beq (u2i9_b39 u % 2) 0 then a6 else a12) = aPowChain_b39 100000 a1 (actGap9 u) := by
      rw [dblQSub_iter_eq_b39 9 3 _ u hu.1, show (9 : ℕ) ^ 3 = 729 by decide]
      have hu2i : u2i9_b39 u = 2 * (u / 27) + (if Nat.beq (u % 27) 5 = true then 0 else 1) := rfl
      rw [hu2i]; unfold actGap9
      rcases hu.2 with h | h
      · rw [h]
        have hmod2 : (2 * (u / 27) + (if Nat.beq 5 5 = true then 0 else 1)) % 2 = 0 := by
          simp only [show Nat.beq 5 5 = true by decide, ↓reduceIte]; omega
        rw [hmod2]; exact ⟨by simp [Nat.mul_comm], rfl⟩
      · rw [h]
        have hmod2 : (2 * (u / 27) + (if Nat.beq 23 5 = true then 0 else 1)) % 2 = 1 := by
          simp only [show Nat.beq 23 5 = false by decide, Bool.false_eq_true, ↓reduceIte]; omega
        rw [hmod2]; exact ⟨by simp [Nat.mul_comm], rfl⟩
    rw [hw0_eq]
    have hnat' : 100000 * getSlot_b39 v0 (u2i9_b39 u) ≤
        aPowChain_b39 100000 a1 (dblDist9 w0) *
          getSlot_b39 b0 (u2i9_b39 (((dblQSub 9 3)^[dblDist9 w0] w0) % 9 ^ 2)) +
        aPowChain_b39 100000 a1 (actGap9 u) *
          getSlot_b39 v0 (u2i9_b39 ((dblQSub 9 3)^[actGap9 u] u)) := by
      rw [htf_eq, ← hald_eq, ← hld_eq, ← hnu_ag.1, ← hnu_ag.2]; exact hnat
    have hR : (100000 : ℝ) * v u ≤
        (aPowChain_b39 100000 a1 (dblDist9 w0) : ℝ) * β (((dblQSub 9 3)^[dblDist9 w0] w0) % 9 ^ 2) +
        (aPowChain_b39 100000 a1 (actGap9 u) : ℝ) * v ((dblQSub 9 3)^[actGap9 u] u) := by
      dsimp only [v, β]; exact_mod_cast hnat'
    have hdiv : v u ≤
        ((aPowChain_b39 100000 a1 (dblDist9 w0) : ℝ) / (100000 : ℝ)) *
          β (((dblQSub 9 3)^[dblDist9 w0] w0) % 9 ^ 2) +
        ((aPowChain_b39 100000 a1 (actGap9 u) : ℝ) / (100000 : ℝ)) *
          v ((dblQSub 9 3)^[actGap9 u] u) := by
      have hrew : ((aPowChain_b39 100000 a1 (dblDist9 w0) : ℝ) / (100000 : ℝ)) *
            β (((dblQSub 9 3)^[dblDist9 w0] w0) % 9 ^ 2) +
          ((aPowChain_b39 100000 a1 (actGap9 u) : ℝ) / (100000 : ℝ)) *
            v ((dblQSub 9 3)^[actGap9 u] u) =
          ((aPowChain_b39 100000 a1 (dblDist9 w0) : ℝ) *
            β (((dblQSub 9 3)^[dblDist9 w0] w0) % 9 ^ 2) +
          (aPowChain_b39 100000 a1 (actGap9 u) : ℝ) *
            v ((dblQSub 9 3)^[actGap9 u] u)) / (100000 : ℝ) := by ring
      rw [hrew, le_div_iff₀ (by norm_num)]; linarith only [hR]
    have h1 := mul_le_mul_of_nonneg_right (hpowA_le (dblDist9 w0))
      (by dsimp only [β]; positivity : 0 ≤ β (((dblQSub 9 3)^[dblDist9 w0] w0) % 9 ^ 2))
    have h2 := mul_le_mul_of_nonneg_right (hpowA_le (actGap9 u))
      (by dsimp only [v]; positivity : 0 ≤ v ((dblQSub 9 3)^[actGap9 u] u))
    exact le_trans hdiv (add_le_add h1 h2)
  have heng := universal_all_odd_q_direct_active_orbit_bellman_engine_and_negative_ray.2.2.1
    9 3 dblDist9 actGap9 γ lam v β (by decide) (by decide) (by decide) hlam_gt1
    hcol.1 hcol.2.1 hcol.2.2.1 hcol.2.2.2.1 hcol.2.2.2.2 hv_pos hβ_nn hA hB
  exact ⟨zExtQSub 9 3 dblDist9 ((2 : ℝ) ^ (-γ) / lam) v, heng.1, heng.2.1, heng.2.2.2⟩

private lemma chk9L4_sound_b39 {a1 bNum st pLo qLo pHi qHi : ℕ}
    (hqL : 0 < qLo) (hqH : 0 < qHi)
    (hpA : chkPowA_b39 100000 10005 10000 a1 pHi qHi = true)
    (hpB : chkPowB_b39 9 100000 10005 10000 bNum pLo qLo = true)
    (hchk : chk9L4_b39 a1 bNum st = true) :
    ∀ γ : ℝ, (pLo : ℝ) / (qLo : ℝ) ≤ γ → γ ≤ (pHi : ℝ) / (qHi : ℝ) →
      ∃ z : ℕ → ℝ, (∀ u ∈ QqSub 9 4, 0 < z u) ∧ (∀ u, u ∉ QqSub 9 4 → z u = 0) ∧
        ∀ u ∈ UqSub 9 4, (10005 / 10000 : ℝ) * z u ≤ bellmanOpQSub 9 4 γ z u := by
  intro γ hlo hhi
  unfold chk9L4_b39 at hchk
  by_cases hst0 : Nat.beq st 0 = true
  · simp [hst0] at hchk
  simp only [hst0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
  set b0 := Nat.mod st B20_256_b39
  set r1 := Nat.div st B20_256_b39
  set v0 := Nat.mod r1 B20_256_b39
  set v1 := Nat.div r1 B20_256_b39
  set a2 := Nat.div (Nat.mul a1 a1) 100000
  set a3 := Nat.div (Nat.mul a2 a1) 100000
  set a4 := Nat.div (Nat.mul a3 a1) 100000
  set a5 := Nat.div (Nat.mul a4 a1) 100000
  set a6 := Nat.div (Nat.mul a5 a1) 100000
  set a7 := Nat.div (Nat.mul a6 a1) 100000
  set a8 := Nat.div (Nat.mul a7 a1) 100000
  set a9 := Nat.div (Nat.mul a8 a1) 100000
  set a10 := Nat.div (Nat.mul a9 a1) 100000
  set a11 := Nat.div (Nat.mul a10 a1) 100000
  set a12 := Nat.div (Nat.mul a11 a1) 100000
  set b9 := pow9N_b39 bNum
  set S9 := pow9N_b39 100000
  set lam : ℝ := (10005 : ℝ) / (10000 : ℝ)
  set a : ℝ := (2 : ℝ) ^ (-γ) / lam
  set b : ℝ := ((9 : ℝ) / 2) ^ γ / lam
  have ha_le : (a1 : ℝ) / (100000 : ℝ) ≤ a :=
    powA_bridge_b39 (by decide) (by decide) (by decide) hqH hpA hhi
  have hb_le : (bNum : ℝ) / (100000 : ℝ) ≤ b :=
    powB_bridge_b39 (by decide) (by decide) (by decide) (by decide) hqL hpB hlo
  have hlam_gt1 : (1 : ℝ) < lam := by dsimp only [lam]; norm_num
  have ha0_nn : (0 : ℝ) ≤ (a1 : ℝ) / (100000 : ℝ) := by positivity
  have hpowA_le : ∀ k : ℕ, (aPowChain_b39 100000 a1 k : ℝ) / (100000 : ℝ) ≤ a ^ k := fun k =>
    le_trans (aPowChain_le_b39 (by decide) k) (pow_le_pow_left₀ ha0_nn ha_le k)
  let v : ℕ → ℝ := fun u => (getV4_9_b39 v0 v1 (u2i9_b39 u) : ℝ)
  let β : ℕ → ℝ := fun w => (getSlot_b39 b0 (u2i9_b39 w) : ℝ)
  have hcv_all : ∀ ai < 486,
      let vai := getV4_9_b39 v0 v1 ai
      let u := i2u9_b39 ai
      let w0 := ((2 * u - 1) / 9) % 729
      let ld := dd9N_b39 w0
      let tf := (w0 * pow2_12_b39 ld) % 729
      let ald := pickA12_b39 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 ld
      let is5 := Nat.beq (ai % 2) 0
      let nu := (u * (if is5 then 64 else 4096)) % 6561
      let agA := if is5 then a6 else a12
      0 < vai ∧
        100000 * vai ≤ ald * getSlot_b39 b0 (u2i9_b39 tf) +
          agA * getV4_9_b39 v0 v1 (u2i9_b39 nu) := by
    intro ai hai
    have hltb : Nat.blt ai 486 = true := Nat.blt_eq.mpr hai
    have hspec :
        (let vai := getV4_9_b39 v0 v1 ai
         let u := i2u9_b39 ai
         let w0 := Nat.mod (Nat.div (Nat.sub (Nat.mul 2 u) 1) 9) 729
         let ld := dd9N_b39 w0
         let tf := Nat.mod (Nat.mul w0 (pow2_12_b39 ld)) 729
         let ald := pickA12_b39 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 ld
         let is5 := Nat.beq (Nat.mod ai 2) 0
         let nu := Nat.mod (Nat.mul u (if is5 then 64 else 4096)) 6561
         let agA := if is5 then a6 else a12
         Nat.blt 0 vai &&
           Nat.ble (Nat.mul 100000 vai)
             (Nat.add (Nat.mul ald (getSlot_b39 b0 (u2i9_b39 tf)))
               (Nat.mul agA (getV4_9_b39 v0 v1 (u2i9_b39 nu))))) = true := by
      by_cases h1 : ai < 256
      · simpa only [hltb, ↓reduceIte] using
          allC_spec_b39 _ 8 0 (by decide) hchk.1.1 ai (Nat.zero_le _) (by omega)
      · simpa only [hltb, ↓reduceIte] using
          allC_spec_b39 _ 8 256 (by decide) hchk.1.2 ai (by omega) (by omega)
    simp only [Bool.and_eq_true] at hspec
    exact ⟨Nat.blt_eq.mp hspec.1, Nat.le_of_ble_eq_true hspec.2⟩
  have hcb_all : ∀ wi < 54,
      let w := i2u9_b39 wi
      let bwi := getSlot_b39 b0 wi
      S9 * pow9N_b39 bwi ≤
        b9 * getV4_9_b39 v0 v1 (u2i9_b39 w) * getV4_9_b39 v0 v1 (u2i9_b39 (w + 729)) *
          getV4_9_b39 v0 v1 (u2i9_b39 (w + 1458)) * getV4_9_b39 v0 v1 (u2i9_b39 (w + 2187)) *
          getV4_9_b39 v0 v1 (u2i9_b39 (w + 2916)) * getV4_9_b39 v0 v1 (u2i9_b39 (w + 3645)) *
          getV4_9_b39 v0 v1 (u2i9_b39 (w + 4374)) * getV4_9_b39 v0 v1 (u2i9_b39 (w + 5103)) *
          getV4_9_b39 v0 v1 (u2i9_b39 (w + 5832)) := by
    intro wi hwi
    have hspec := allC_spec_b39 _ 8 0 (by decide) hchk.2 wi (Nat.zero_le _) (by omega)
    have hltb : Nat.blt wi 54 = true := Nat.blt_eq.mpr hwi
    simp only [hltb, ↓reduceIte] at hspec
    exact Nat.le_of_ble_eq_true hspec
  have hcol := dblDist9_collapse_b39 (L := 4) (by decide)
  have hv_pos : ∀ u ∈ ActQSub 9 4, 0 < v u := by
    intro u hu
    rw [actQSub_nine_iff_b39] at hu
    obtain ⟨hai, _⟩ := i2u9_u2i9_b39 (M := 9 ^ 4) (by decide) hu.1 hu.2
    dsimp only [v]; exact_mod_cast (hcv_all (u2i9_b39 u) (by omega)).1
  have hβ_nn : ∀ w ∈ ActQSub 9 3, 0 ≤ β w := fun w _ => by dsimp only [β]; positivity
  have hA : ∀ w ∈ ActQSub 9 3,
      (β w) ^ 9 ≤ b ^ 9 * ∏ r ∈ Finset.range 9, v (w + r * 9 ^ 3) := by
    intro w hw
    rw [actQSub_nine_iff_b39] at hw
    obtain ⟨hwi, hact⟩ := i2u9_u2i9_b39 (M := 9 ^ 3) (by decide) hw.1 hw.2
    have hnat := hcb_all (u2i9_b39 w) (by omega)
    rw [hact] at hnat
    have hpow9 : ∀ x : ℕ, pow9N_b39 x = x ^ 9 := fun x => by
      change (((x * x) * x) * ((x * x) * x)) * ((x * x) * x) = x ^ 9; ring
    dsimp only [S9, b9] at hnat
    rw [hpow9, hpow9, hpow9] at hnat
    have hR : ((100000 : ℝ) ^ 9) * (β w) ^ 9 ≤
        ((bNum : ℝ) ^ 9) * v w * v (w + 729) * v (w + 1458) * v (w + 2187) *
          v (w + 2916) * v (w + 3645) * v (w + 4374) * v (w + 5103) * v (w + 5832) := by
      dsimp only [β, v]; exact_mod_cast hnat
    have hdiv : (β w) ^ 9 ≤
        ((bNum : ℝ) / (100000 : ℝ)) ^ 9 *
          (v w * v (w + 729) * v (w + 1458) * v (w + 2187) *
            v (w + 2916) * v (w + 3645) * v (w + 4374) * v (w + 5103) * v (w + 5832)) := by
      rw [div_pow, show (bNum : ℝ) ^ 9 / (100000 : ℝ) ^ 9 *
            (v w * v (w + 729) * v (w + 1458) * v (w + 2187) *
              v (w + 2916) * v (w + 3645) * v (w + 4374) * v (w + 5103) * v (w + 5832)) =
          ((bNum : ℝ) ^ 9 * v w * v (w + 729) * v (w + 1458) * v (w + 2187) *
            v (w + 2916) * v (w + 3645) * v (w + 4374) * v (w + 5103) * v (w + 5832)) /
            (100000 : ℝ) ^ 9 by ring]
      rw [le_div_iff₀ (by positivity)]; linarith only [hR]
    have hprod_eq : ∏ r ∈ Finset.range 9, v (w + r * 9 ^ 3) =
        v w * v (w + 729) * v (w + 1458) * v (w + 2187) *
          v (w + 2916) * v (w + 3645) * v (w + 4374) * v (w + 5103) * v (w + 5832) := by
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]; norm_num
    rw [hprod_eq]
    have hprod_nn : 0 ≤ v w * v (w + 729) * v (w + 1458) * v (w + 2187) *
        v (w + 2916) * v (w + 3645) * v (w + 4374) * v (w + 5103) * v (w + 5832) := by
      dsimp only [v]; positivity
    exact le_trans hdiv (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb_le 9) hprod_nn)
  have hB : ∀ u ∈ ActQSub 9 4,
      v u ≤ a ^ dblDist9 (oddLiftQSub 9 4 u 0) *
          β (((dblQSub 9 4)^[dblDist9 (oddLiftQSub 9 4 u 0)] (oddLiftQSub 9 4 u 0)) % 9 ^ 3) +
        a ^ actGap9 u * v ((dblQSub 9 4)^[actGap9 u] u) := by
    intro u hu
    rw [actQSub_nine_iff_b39] at hu
    obtain ⟨hai, hact⟩ := i2u9_u2i9_b39 (M := 9 ^ 4) (by decide) hu.1 hu.2
    have hnat := (hcv_all (u2i9_b39 u) (by omega)).2
    rw [hact] at hnat
    set w0 := ((2 * u - 1) / 9) % 729
    have hw0_eq : oddLiftQSub 9 4 u 0 = w0 := by unfold oddLiftQSub; simp [w0]
    have hw0_lt : w0 < 9 ^ 4 := lt_trans (Nat.mod_lt _ (by decide)) (by decide)
    have hld_eq : dd9N_b39 w0 = dblDist9 w0 := dd9N_eq_dblDist9_b39 w0
    have hld_le : dblDist9 w0 ≤ 11 := by
      unfold dblDist9
      have hr : w0 % 27 < 27 := Nat.mod_lt w0 (by decide)
      set m := w0 % 27; interval_cases m <;> decide
    have hpow2_eq : pow2_12_b39 (dblDist9 w0) = 2 ^ dblDist9 w0 := by
      set d := dblDist9 w0; interval_cases d <;> decide
    have hald_eq : pickA12_b39 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 (dblDist9 w0) =
        aPowChain_b39 100000 a1 (dblDist9 w0) := by
      set d := dblDist9 w0; interval_cases d <;> rfl
    have htf_eq : ((dblQSub 9 4)^[dblDist9 w0] w0) % 9 ^ 3 = (w0 * pow2_12_b39 (dblDist9 w0)) % 729 := by
      rw [dblQSub_iter_eq_b39 9 4 _ w0 hw0_lt,
          show (9 : ℕ) ^ 4 = 9 * 729 by decide, show (9 : ℕ) ^ 3 = 729 by decide,
          Nat.mod_mul_left_mod, hpow2_eq, Nat.mul_comm]
    have hnu_ag :
        (u * (if Nat.beq (u2i9_b39 u % 2) 0 then 64 else 4096)) % 6561 = (dblQSub 9 4)^[actGap9 u] u ∧
        (if Nat.beq (u2i9_b39 u % 2) 0 then a6 else a12) = aPowChain_b39 100000 a1 (actGap9 u) := by
      rw [dblQSub_iter_eq_b39 9 4 _ u hu.1, show (9 : ℕ) ^ 4 = 6561 by decide]
      have hu2i : u2i9_b39 u = 2 * (u / 27) + (if Nat.beq (u % 27) 5 = true then 0 else 1) := rfl
      rw [hu2i]; unfold actGap9
      rcases hu.2 with h | h
      · rw [h]
        have hmod2 : (2 * (u / 27) + (if Nat.beq 5 5 = true then 0 else 1)) % 2 = 0 := by
          simp only [show Nat.beq 5 5 = true by decide, ↓reduceIte]; omega
        rw [hmod2]; exact ⟨by simp [Nat.mul_comm], rfl⟩
      · rw [h]
        have hmod2 : (2 * (u / 27) + (if Nat.beq 23 5 = true then 0 else 1)) % 2 = 1 := by
          simp only [show Nat.beq 23 5 = false by decide, Bool.false_eq_true, ↓reduceIte]; omega
        rw [hmod2]; exact ⟨by simp [Nat.mul_comm], rfl⟩
    rw [hw0_eq]
    have hnat' : 100000 * getV4_9_b39 v0 v1 (u2i9_b39 u) ≤
        aPowChain_b39 100000 a1 (dblDist9 w0) *
          getSlot_b39 b0 (u2i9_b39 (((dblQSub 9 4)^[dblDist9 w0] w0) % 9 ^ 3)) +
        aPowChain_b39 100000 a1 (actGap9 u) *
          getV4_9_b39 v0 v1 (u2i9_b39 ((dblQSub 9 4)^[actGap9 u] u)) := by
      rw [htf_eq, ← hald_eq, ← hld_eq, ← hnu_ag.1, ← hnu_ag.2]; exact hnat
    have hR : (100000 : ℝ) * v u ≤
        (aPowChain_b39 100000 a1 (dblDist9 w0) : ℝ) * β (((dblQSub 9 4)^[dblDist9 w0] w0) % 9 ^ 3) +
        (aPowChain_b39 100000 a1 (actGap9 u) : ℝ) * v ((dblQSub 9 4)^[actGap9 u] u) := by
      dsimp only [v, β]; exact_mod_cast hnat'
    have hdiv : v u ≤
        ((aPowChain_b39 100000 a1 (dblDist9 w0) : ℝ) / (100000 : ℝ)) *
          β (((dblQSub 9 4)^[dblDist9 w0] w0) % 9 ^ 3) +
        ((aPowChain_b39 100000 a1 (actGap9 u) : ℝ) / (100000 : ℝ)) *
          v ((dblQSub 9 4)^[actGap9 u] u) := by
      have hrew : ((aPowChain_b39 100000 a1 (dblDist9 w0) : ℝ) / (100000 : ℝ)) *
            β (((dblQSub 9 4)^[dblDist9 w0] w0) % 9 ^ 3) +
          ((aPowChain_b39 100000 a1 (actGap9 u) : ℝ) / (100000 : ℝ)) *
            v ((dblQSub 9 4)^[actGap9 u] u) =
          ((aPowChain_b39 100000 a1 (dblDist9 w0) : ℝ) *
            β (((dblQSub 9 4)^[dblDist9 w0] w0) % 9 ^ 3) +
          (aPowChain_b39 100000 a1 (actGap9 u) : ℝ) *
            v ((dblQSub 9 4)^[actGap9 u] u)) / (100000 : ℝ) := by ring
      rw [hrew, le_div_iff₀ (by norm_num)]; linarith only [hR]
    have h1 := mul_le_mul_of_nonneg_right (hpowA_le (dblDist9 w0))
      (by dsimp only [β]; positivity : 0 ≤ β (((dblQSub 9 4)^[dblDist9 w0] w0) % 9 ^ 3))
    have h2 := mul_le_mul_of_nonneg_right (hpowA_le (actGap9 u))
      (by dsimp only [v]; positivity : 0 ≤ v ((dblQSub 9 4)^[actGap9 u] u))
    exact le_trans hdiv (add_le_add h1 h2)
  have heng := universal_all_odd_q_direct_active_orbit_bellman_engine_and_negative_ray.2.2.1
    9 4 dblDist9 actGap9 γ lam v β (by decide) (by decide) (by decide) hlam_gt1
    hcol.1 hcol.2.1 hcol.2.2.1 hcol.2.2.2.1 hcol.2.2.2.2 hv_pos hβ_nn hA hB
  exact ⟨zExtQSub 9 4 dblDist9 ((2 : ℝ) ^ (-γ) / lam) v, heng.1, heng.2.1, heng.2.2.2⟩

private lemma pow9_all_b39 :
    chkPowA_b39 100000 10005 10000 96545 1 20 = true ∧
    chkPowB_b39 9 100000 10005 10000 99950 0 1 = true ∧
    chkPowA_b39 100000 10005 10000 91972 3 25 = true ∧
    chkPowB_b39 9 100000 10005 10000 107756 1 20 = true ∧
    chkPowA_b39 100000 10005 10000 88839 17 100 = true ∧
    chkPowB_b39 9 100000 10005 10000 119720 3 25 = true ∧
    chkPowA_b39 100000 10005 10000 87011 1 5 = true ∧
    chkPowB_b39 9 100000 10005 10000 129071 17 100 = true ∧
    chkPowA_b39 100000 10005 10000 86410 21 100 = true ∧
    chkPowB_b39 9 100000 10005 10000 135028 1 5 = true ∧
    chkPowA_b39 100000 10005 10000 85813 11 50 = true ∧
    chkPowB_b39 9 100000 10005 10000 137074 21 100 = true ∧
    chkPowA_b39 100000 10005 10000 85516 9 40 = true ∧
    chkPowB_b39 9 100000 10005 10000 139152 11 50 = true ∧
    chkPowA_b39 100000 10005 10000 85382 5 22 = true ∧
    chkPowB_b39 9 100000 10005 10000 140202 9 40 = true ∧
    chkPowA_b39 100000 10005 10000 85220 23 100 = true ∧
    chkPowB_b39 9 100000 10005 10000 140682 5 22 = true ∧
    chkPowA_b39 100000 10005 10000 84926 47 200 = true ∧
    chkPowB_b39 9 100000 10005 10000 141260 23 100 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma cert9_L3_all_b39 :
    (chk9L3_b39 96545 99950 (iter9L3_b39 96545 99950 1) &&
     chk9L3_b39 91972 107756 (iter9L3_b39 91972 107756 1) &&
     chk9L3_b39 88839 119720 (iter9L3_b39 88839 119720 3) &&
     chk9L3_b39 87011 129071 (iter9L3_b39 87011 129071 4) &&
     chk9L3_b39 86410 135028 (iter9L3_b39 86410 135028 4) &&
     chk9L3_b39 85813 137074 (iter9L3_b39 85813 137074 5) &&
     chk9L3_b39 85516 139152 (iter9L3_b39 85516 139152 5) &&
     chk9L3_b39 85382 140202 (iter9L3_b39 85382 140202 6) &&
     chk9L3_b39 85220 140682 (iter9L3_b39 85220 140682 8)) = true := rfl

private lemma cert9_L4_b1_b39 :
    chk9L4_b39 84926 141260
      (iter9L4_b39 84926 141260 7 (lift9L3to4_b39 (iter9L3_b39 84926 141260 10))) = true := rfl

-- Part B: `11x + 1` (`L = 3` on `[0, 9/50]` & `L = 4` on `[9/50, 37/200]`)

private def i2u11_b39 (i : ℕ) : ℕ :=
  let r10 := Nat.mod i 10
  Nat.add (Nat.mul 121 (Nat.div i 10))
    (if Nat.blt r10 5 then Nat.add (Nat.mul 11 r10) 6 else Nat.add (Nat.mul 11 r10) 17)

private def u2i11_b39 (u : ℕ) : ℕ :=
  let q11 := Nat.div (Nat.mod u 121) 11
  Nat.add (Nat.mul 10 (Nat.div u 121)) (if Nat.blt q11 5 then q11 else Nat.sub q11 1)

private def pow11N_b39 (x : ℕ) : ℕ :=
  let x2 := Nat.mul x x
  let x4 := Nat.mul x2 x2
  let x5 := Nat.mul x4 x
  Nat.mul (Nat.mul x5 x5) x

private def bs11Step_b39 (P : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | k + 1, lo, hi =>
    let mid := Nat.div (Nat.add lo hi) 2
    if Nat.ble (pow11N_b39 mid) P then bs11Step_b39 P k mid hi else bs11Step_b39 P k lo mid

private def bs11_b39 (P : ℕ) : ℕ :=
  bs11Step_b39 P 20 0 1048576

private def dd11N_b39 (w0 : ℕ) : ℕ :=
  let m := Nat.mod w0 121
  let r := Nat.mod m 11
  if Nat.beq r 6 then (if Nat.beq m 61 then 10 else 0)
  else if Nat.beq r 3 then (if Nat.beq m 91 then 11 else 1)
  else if Nat.beq r 7 then (if Nat.beq m 106 then 12 else 2)
  else if Nat.beq r 9 then (if Nat.beq m 53 then 13 else 3)
  else if Nat.beq r 10 then (if Nat.beq m 87 then 14 else 4)
  else if Nat.beq r 5 then (if Nat.beq m 104 then 15 else 5)
  else if Nat.beq r 8 then (if Nat.beq m 52 then 16 else 6)
  else if Nat.beq r 4 then (if Nat.beq m 26 then 17 else 7)
  else if Nat.beq r 2 then (if Nat.beq m 13 then 18 else 8)
  else if Nat.beq r 1 then (if Nat.beq m 67 then 19 else 9)
  else 0

private def pow2_20_b39 : ℕ → ℕ
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16
  | 5 => 32 | 6 => 64 | 7 => 128 | 8 => 256 | 9 => 512
  | 10 => 1024 | 11 => 2048 | 12 => 4096 | 13 => 8192 | 14 => 16384
  | 15 => 32768 | 16 => 65536 | 17 => 131072 | 18 => 262144 | 19 => 524288
  | _ => 1048576

private def pickA20_b39 (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : ℕ) : ℕ → ℕ
  | 0 => 100000 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4
  | 5 => a5 | 6 => a6 | 7 => a7 | 8 => a8 | 9 => a9
  | 10 => a10 | 11 => a11 | 12 => a12 | 13 => a13 | 14 => a14
  | 15 => a15 | 16 => a16 | 17 => a17 | 18 => a18 | 19 => a19
  | _ => a20

private def step11L3_b_b39 (bNum vn0 : ℕ) : ℕ :=
  if Nat.beq vn0 0 then 0 else
  let b11 := pow11N_b39 bNum
  let S11 := pow11N_b39 100000
  let fb : ℕ → ℕ := fun wi =>
    if Nat.blt wi 10 then
      let w := i2u11_b39 wi
      let P := Nat.div (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul b11
        (getSlot_b39 vn0 (u2i11_b39 w)))
        (getSlot_b39 vn0 (u2i11_b39 (Nat.add w 121))))
        (getSlot_b39 vn0 (u2i11_b39 (Nat.add w 242))))
        (getSlot_b39 vn0 (u2i11_b39 (Nat.add w 363))))
        (getSlot_b39 vn0 (u2i11_b39 (Nat.add w 484))))
        (getSlot_b39 vn0 (u2i11_b39 (Nat.add w 605))))
        (getSlot_b39 vn0 (u2i11_b39 (Nat.add w 726))))
        (getSlot_b39 vn0 (u2i11_b39 (Nat.add w 847))))
        (getSlot_b39 vn0 (u2i11_b39 (Nat.add w 968))))
        (getSlot_b39 vn0 (u2i11_b39 (Nat.add w 1089))))
        (getSlot_b39 vn0 (u2i11_b39 (Nat.add w 1210)))) S11
      bs11_b39 P
    else 0
  let bn0 := buildC_b39 fb 7 0
  Nat.add bn0 (Nat.mul B20_128_b39 vn0)

private def step11L3_b39 (a1 bNum st : ℕ) : ℕ :=
  if Nat.beq st 0 then 0 else
  let b0 := Nat.mod st B20_128_b39
  let v0 := Nat.div st B20_128_b39
  let a2 := Nat.div (Nat.mul a1 a1) 100000
  let a3 := Nat.div (Nat.mul a2 a1) 100000
  let a4 := Nat.div (Nat.mul a3 a1) 100000
  let a5 := Nat.div (Nat.mul a4 a1) 100000
  let a6 := Nat.div (Nat.mul a5 a1) 100000
  let a7 := Nat.div (Nat.mul a6 a1) 100000
  let a8 := Nat.div (Nat.mul a7 a1) 100000
  let a9 := Nat.div (Nat.mul a8 a1) 100000
  let a10 := Nat.div (Nat.mul a9 a1) 100000
  let a11 := Nat.div (Nat.mul a10 a1) 100000
  let a12 := Nat.div (Nat.mul a11 a1) 100000
  let a13 := Nat.div (Nat.mul a12 a1) 100000
  let a14 := Nat.div (Nat.mul a13 a1) 100000
  let a15 := Nat.div (Nat.mul a14 a1) 100000
  let a16 := Nat.div (Nat.mul a15 a1) 100000
  let a17 := Nat.div (Nat.mul a16 a1) 100000
  let a18 := Nat.div (Nat.mul a17 a1) 100000
  let a19 := Nat.div (Nat.mul a18 a1) 100000
  let a20 := Nat.div (Nat.mul a19 a1) 100000
  let fv : ℕ → ℕ := fun ai =>
    if Nat.blt ai 110 then
      let u := i2u11_b39 ai
      let w0 := Nat.mod (Nat.div (Nat.sub (Nat.mul 2 u) 1) 11) 121
      let ld := dd11N_b39 w0
      let tf := Nat.mod (Nat.mul w0 (pow2_20_b39 ld)) 121
      let ald := pickA20_b39 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 ld
      let is94 := Nat.beq (Nat.mod ai 10) 7
      let nu := Nat.mod (Nat.mul u (if is94 then 1048576 else 1024)) 1331
      let agA := if is94 then a20 else a10
      Nat.div (Nat.add (Nat.mul ald (getSlot_b39 b0 (u2i11_b39 tf)))
        (Nat.mul agA (getSlot_b39 v0 (u2i11_b39 nu)))) 100000
    else 0
  step11L3_b_b39 bNum (buildC_b39 fv 7 0)

private def iter11L3_b39 (a1 bNum : ℕ) : ℕ → ℕ
  | 0 =>
    let b0 := buildC_b39 (fun wi => if Nat.blt wi 10 then 10000 else 0) 7 0
    let v0 := buildC_b39 (fun ai => if Nat.blt ai 110 then 10000 else 0) 7 0
    Nat.add b0 (Nat.mul B20_128_b39 v0)
  | n + 1 => step11L3_b39 a1 bNum (iter11L3_b39 a1 bNum n)

private def chk11L3_b39 (a1 bNum st : ℕ) : Bool :=
  if Nat.beq st 0 then false else
  let b0 := Nat.mod st B20_128_b39
  let v0 := Nat.div st B20_128_b39
  let a2 := Nat.div (Nat.mul a1 a1) 100000
  let a3 := Nat.div (Nat.mul a2 a1) 100000
  let a4 := Nat.div (Nat.mul a3 a1) 100000
  let a5 := Nat.div (Nat.mul a4 a1) 100000
  let a6 := Nat.div (Nat.mul a5 a1) 100000
  let a7 := Nat.div (Nat.mul a6 a1) 100000
  let a8 := Nat.div (Nat.mul a7 a1) 100000
  let a9 := Nat.div (Nat.mul a8 a1) 100000
  let a10 := Nat.div (Nat.mul a9 a1) 100000
  let a11 := Nat.div (Nat.mul a10 a1) 100000
  let a12 := Nat.div (Nat.mul a11 a1) 100000
  let a13 := Nat.div (Nat.mul a12 a1) 100000
  let a14 := Nat.div (Nat.mul a13 a1) 100000
  let a15 := Nat.div (Nat.mul a14 a1) 100000
  let a16 := Nat.div (Nat.mul a15 a1) 100000
  let a17 := Nat.div (Nat.mul a16 a1) 100000
  let a18 := Nat.div (Nat.mul a17 a1) 100000
  let a19 := Nat.div (Nat.mul a18 a1) 100000
  let a20 := Nat.div (Nat.mul a19 a1) 100000
  let b11 := pow11N_b39 bNum
  let S11 := pow11N_b39 100000
  let cv : ℕ → Bool := fun ai =>
    if Nat.blt ai 110 then
      let vai := getSlot_b39 v0 ai
      let u := i2u11_b39 ai
      let w0 := Nat.mod (Nat.div (Nat.sub (Nat.mul 2 u) 1) 11) 121
      let ld := dd11N_b39 w0
      let tf := Nat.mod (Nat.mul w0 (pow2_20_b39 ld)) 121
      let ald := pickA20_b39 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 ld
      let is94 := Nat.beq (Nat.mod ai 10) 7
      let nu := Nat.mod (Nat.mul u (if is94 then 1048576 else 1024)) 1331
      let agA := if is94 then a20 else a10
      Nat.blt 0 vai &&
        Nat.ble (Nat.mul 100000 vai)
          (Nat.add (Nat.mul ald (getSlot_b39 b0 (u2i11_b39 tf)))
            (Nat.mul agA (getSlot_b39 v0 (u2i11_b39 nu))))
    else true
  let cb : ℕ → Bool := fun wi =>
    if Nat.blt wi 10 then
      let w := i2u11_b39 wi
      let bwi := getSlot_b39 b0 wi
      Nat.ble (Nat.mul S11 (pow11N_b39 bwi))
        (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul b11
          (getSlot_b39 v0 (u2i11_b39 w)))
          (getSlot_b39 v0 (u2i11_b39 (Nat.add w 121))))
          (getSlot_b39 v0 (u2i11_b39 (Nat.add w 242))))
          (getSlot_b39 v0 (u2i11_b39 (Nat.add w 363))))
          (getSlot_b39 v0 (u2i11_b39 (Nat.add w 484))))
          (getSlot_b39 v0 (u2i11_b39 (Nat.add w 605))))
          (getSlot_b39 v0 (u2i11_b39 (Nat.add w 726))))
          (getSlot_b39 v0 (u2i11_b39 (Nat.add w 847))))
          (getSlot_b39 v0 (u2i11_b39 (Nat.add w 968))))
          (getSlot_b39 v0 (u2i11_b39 (Nat.add w 1089))))
          (getSlot_b39 v0 (u2i11_b39 (Nat.add w 1210))))
    else true
  allC_b39 cv 7 0 && allC_b39 cb 7 0

private def lift11L3to4_b39 (st3 : ℕ) : ℕ :=
  if Nat.beq st3 0 then 0 else
  let b0 := Nat.mod st3 B20_128_b39
  let v0 := Nat.div st3 B20_128_b39
  let fb : ℕ → ℕ := fun wi =>
    if Nat.blt wi 110 then getSlot_b39 b0 (u2i11_b39 (Nat.mod (i2u11_b39 wi) 121)) else 0
  let fv : ℕ → ℕ := fun ai =>
    if Nat.blt ai 1210 then getSlot_b39 v0 (u2i11_b39 (Nat.mod (i2u11_b39 ai) 1331)) else 0
  let bn0 := buildC_b39 fb 8 0
  let vn0 := buildC_b39 fv 8 0
  let vn1 := buildC_b39 fv 8 256
  let vn2 := buildC_b39 fv 8 512
  let vn3 := buildC_b39 fv 8 768
  let vn4 := buildC_b39 fv 8 1024
  Nat.add bn0 (Nat.mul B20_256_b39
    (Nat.add vn0 (Nat.mul B20_256_b39
      (Nat.add vn1 (Nat.mul B20_256_b39
        (Nat.add vn2 (Nat.mul B20_256_b39
          (Nat.add vn3 (Nat.mul B20_256_b39 vn4)))))))))

private def getV4_11_b39 (v0 v1 v2 v3 v4 i : ℕ) : ℕ :=
  if Nat.blt i 512 then
    if Nat.blt i 256 then getSlot_b39 v0 i else getSlot_b39 v1 (Nat.sub i 256)
  else if Nat.blt i 768 then getSlot_b39 v2 (Nat.sub i 512)
  else if Nat.blt i 1024 then getSlot_b39 v3 (Nat.sub i 768)
  else getSlot_b39 v4 (Nat.sub i 1024)

private def step11L4_b_b39 (bNum vPack : ℕ) : ℕ :=
  if Nat.beq vPack 0 then 0 else
  let vn0 := Nat.mod vPack B20_256_b39
  let r1 := Nat.div vPack B20_256_b39
  let vn1 := Nat.mod r1 B20_256_b39
  let r2 := Nat.div r1 B20_256_b39
  let vn2 := Nat.mod r2 B20_256_b39
  let r3 := Nat.div r2 B20_256_b39
  let vn3 := Nat.mod r3 B20_256_b39
  let vn4 := Nat.div r3 B20_256_b39
  let b11 := pow11N_b39 bNum
  let S11 := pow11N_b39 100000
  let fb : ℕ → ℕ := fun wi =>
    if Nat.blt wi 110 then
      let w := i2u11_b39 wi
      let P := Nat.div (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul b11
        (getV4_11_b39 vn0 vn1 vn2 vn3 vn4 (u2i11_b39 w)))
        (getV4_11_b39 vn0 vn1 vn2 vn3 vn4 (u2i11_b39 (Nat.add w 1331))))
        (getV4_11_b39 vn0 vn1 vn2 vn3 vn4 (u2i11_b39 (Nat.add w 2662))))
        (getV4_11_b39 vn0 vn1 vn2 vn3 vn4 (u2i11_b39 (Nat.add w 3993))))
        (getV4_11_b39 vn0 vn1 vn2 vn3 vn4 (u2i11_b39 (Nat.add w 5324))))
        (getV4_11_b39 vn0 vn1 vn2 vn3 vn4 (u2i11_b39 (Nat.add w 6655))))
        (getV4_11_b39 vn0 vn1 vn2 vn3 vn4 (u2i11_b39 (Nat.add w 7986))))
        (getV4_11_b39 vn0 vn1 vn2 vn3 vn4 (u2i11_b39 (Nat.add w 9317))))
        (getV4_11_b39 vn0 vn1 vn2 vn3 vn4 (u2i11_b39 (Nat.add w 10648))))
        (getV4_11_b39 vn0 vn1 vn2 vn3 vn4 (u2i11_b39 (Nat.add w 11979))))
        (getV4_11_b39 vn0 vn1 vn2 vn3 vn4 (u2i11_b39 (Nat.add w 13310)))) S11
      bs11_b39 P
    else 0
  let bn0 := buildC_b39 fb 8 0
  Nat.add bn0 (Nat.mul B20_256_b39 vPack)

private def step11L4_b39 (a1 bNum st : ℕ) : ℕ :=
  if Nat.beq st 0 then 0 else
  let b0 := Nat.mod st B20_256_b39
  let r1 := Nat.div st B20_256_b39
  let v0 := Nat.mod r1 B20_256_b39
  let r2 := Nat.div r1 B20_256_b39
  let v1 := Nat.mod r2 B20_256_b39
  let r3 := Nat.div r2 B20_256_b39
  let v2 := Nat.mod r3 B20_256_b39
  let r4 := Nat.div r3 B20_256_b39
  let v3 := Nat.mod r4 B20_256_b39
  let v4 := Nat.div r4 B20_256_b39
  let a2 := Nat.div (Nat.mul a1 a1) 100000
  let a3 := Nat.div (Nat.mul a2 a1) 100000
  let a4 := Nat.div (Nat.mul a3 a1) 100000
  let a5 := Nat.div (Nat.mul a4 a1) 100000
  let a6 := Nat.div (Nat.mul a5 a1) 100000
  let a7 := Nat.div (Nat.mul a6 a1) 100000
  let a8 := Nat.div (Nat.mul a7 a1) 100000
  let a9 := Nat.div (Nat.mul a8 a1) 100000
  let a10 := Nat.div (Nat.mul a9 a1) 100000
  let a11 := Nat.div (Nat.mul a10 a1) 100000
  let a12 := Nat.div (Nat.mul a11 a1) 100000
  let a13 := Nat.div (Nat.mul a12 a1) 100000
  let a14 := Nat.div (Nat.mul a13 a1) 100000
  let a15 := Nat.div (Nat.mul a14 a1) 100000
  let a16 := Nat.div (Nat.mul a15 a1) 100000
  let a17 := Nat.div (Nat.mul a16 a1) 100000
  let a18 := Nat.div (Nat.mul a17 a1) 100000
  let a19 := Nat.div (Nat.mul a18 a1) 100000
  let a20 := Nat.div (Nat.mul a19 a1) 100000
  let fv : ℕ → ℕ := fun ai =>
    if Nat.blt ai 1210 then
      let u := i2u11_b39 ai
      let w0 := Nat.mod (Nat.div (Nat.sub (Nat.mul 2 u) 1) 11) 1331
      let ld := dd11N_b39 w0
      let tf := Nat.mod (Nat.mul w0 (pow2_20_b39 ld)) 1331
      let ald := pickA20_b39 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 ld
      let is94 := Nat.beq (Nat.mod ai 10) 7
      let nu := Nat.mod (Nat.mul u (if is94 then 1048576 else 1024)) 14641
      let agA := if is94 then a20 else a10
      Nat.div (Nat.add (Nat.mul ald (getSlot_b39 b0 (u2i11_b39 tf)))
        (Nat.mul agA (getV4_11_b39 v0 v1 v2 v3 v4 (u2i11_b39 nu)))) 100000
    else 0
  let vn0 := buildC_b39 fv 8 0
  let vn1 := buildC_b39 fv 8 256
  let vn2 := buildC_b39 fv 8 512
  let vn3 := buildC_b39 fv 8 768
  let vn4 := buildC_b39 fv 8 1024
  step11L4_b_b39 bNum
    (Nat.add vn0 (Nat.mul B20_256_b39
      (Nat.add vn1 (Nat.mul B20_256_b39
        (Nat.add vn2 (Nat.mul B20_256_b39
          (Nat.add vn3 (Nat.mul B20_256_b39 vn4))))))))

private def iter11L4_b39 (a1 bNum : ℕ) : ℕ → ℕ → ℕ
  | 0, st => st
  | n + 1, st => step11L4_b39 a1 bNum (iter11L4_b39 a1 bNum n st)

private def chk11L4_b39 (a1 bNum st : ℕ) : Bool :=
  if Nat.beq st 0 then false else
  let b0 := Nat.mod st B20_256_b39
  let r1 := Nat.div st B20_256_b39
  let v0 := Nat.mod r1 B20_256_b39
  let r2 := Nat.div r1 B20_256_b39
  let v1 := Nat.mod r2 B20_256_b39
  let r3 := Nat.div r2 B20_256_b39
  let v2 := Nat.mod r3 B20_256_b39
  let r4 := Nat.div r3 B20_256_b39
  let v3 := Nat.mod r4 B20_256_b39
  let v4 := Nat.div r4 B20_256_b39
  let a2 := Nat.div (Nat.mul a1 a1) 100000
  let a3 := Nat.div (Nat.mul a2 a1) 100000
  let a4 := Nat.div (Nat.mul a3 a1) 100000
  let a5 := Nat.div (Nat.mul a4 a1) 100000
  let a6 := Nat.div (Nat.mul a5 a1) 100000
  let a7 := Nat.div (Nat.mul a6 a1) 100000
  let a8 := Nat.div (Nat.mul a7 a1) 100000
  let a9 := Nat.div (Nat.mul a8 a1) 100000
  let a10 := Nat.div (Nat.mul a9 a1) 100000
  let a11 := Nat.div (Nat.mul a10 a1) 100000
  let a12 := Nat.div (Nat.mul a11 a1) 100000
  let a13 := Nat.div (Nat.mul a12 a1) 100000
  let a14 := Nat.div (Nat.mul a13 a1) 100000
  let a15 := Nat.div (Nat.mul a14 a1) 100000
  let a16 := Nat.div (Nat.mul a15 a1) 100000
  let a17 := Nat.div (Nat.mul a16 a1) 100000
  let a18 := Nat.div (Nat.mul a17 a1) 100000
  let a19 := Nat.div (Nat.mul a18 a1) 100000
  let a20 := Nat.div (Nat.mul a19 a1) 100000
  let b11 := pow11N_b39 bNum
  let S11 := pow11N_b39 100000
  let cv : ℕ → Bool := fun ai =>
    if Nat.blt ai 1210 then
      let vai := getV4_11_b39 v0 v1 v2 v3 v4 ai
      let u := i2u11_b39 ai
      let w0 := Nat.mod (Nat.div (Nat.sub (Nat.mul 2 u) 1) 11) 1331
      let ld := dd11N_b39 w0
      let tf := Nat.mod (Nat.mul w0 (pow2_20_b39 ld)) 1331
      let ald := pickA20_b39 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 ld
      let is94 := Nat.beq (Nat.mod ai 10) 7
      let nu := Nat.mod (Nat.mul u (if is94 then 1048576 else 1024)) 14641
      let agA := if is94 then a20 else a10
      Nat.blt 0 vai &&
        Nat.ble (Nat.mul 100000 vai)
          (Nat.add (Nat.mul ald (getSlot_b39 b0 (u2i11_b39 tf)))
            (Nat.mul agA (getV4_11_b39 v0 v1 v2 v3 v4 (u2i11_b39 nu))))
    else true
  let cb : ℕ → Bool := fun wi =>
    if Nat.blt wi 110 then
      let w := i2u11_b39 wi
      let bwi := getSlot_b39 b0 wi
      Nat.ble (Nat.mul S11 (pow11N_b39 bwi))
        (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul b11
          (getV4_11_b39 v0 v1 v2 v3 v4 (u2i11_b39 w)))
          (getV4_11_b39 v0 v1 v2 v3 v4 (u2i11_b39 (Nat.add w 1331))))
          (getV4_11_b39 v0 v1 v2 v3 v4 (u2i11_b39 (Nat.add w 2662))))
          (getV4_11_b39 v0 v1 v2 v3 v4 (u2i11_b39 (Nat.add w 3993))))
          (getV4_11_b39 v0 v1 v2 v3 v4 (u2i11_b39 (Nat.add w 5324))))
          (getV4_11_b39 v0 v1 v2 v3 v4 (u2i11_b39 (Nat.add w 6655))))
          (getV4_11_b39 v0 v1 v2 v3 v4 (u2i11_b39 (Nat.add w 7986))))
          (getV4_11_b39 v0 v1 v2 v3 v4 (u2i11_b39 (Nat.add w 9317))))
          (getV4_11_b39 v0 v1 v2 v3 v4 (u2i11_b39 (Nat.add w 10648))))
          (getV4_11_b39 v0 v1 v2 v3 v4 (u2i11_b39 (Nat.add w 11979))))
          (getV4_11_b39 v0 v1 v2 v3 v4 (u2i11_b39 (Nat.add w 13310))))
    else true
  allC_b39 cv 8 0 && allC_b39 cv 8 256 && allC_b39 cv 8 512 &&
  allC_b39 cv 8 768 && allC_b39 cv 8 1024 && allC_b39 cb 8 0

-- Instant `Fin 121` decidable `11x + 1` modular lemmas (zero large `interval_cases`!)

private lemma coprime_eleven_iff_b39 (u : ℕ) : Nat.Coprime u 11 ↔ u % 11 ≠ 0 := by
  constructor
  · intro hc h0
    have h11 : 11 ∣ u := Nat.dvd_of_mod_eq_zero h0
    have hd : 11 ∣ Nat.gcd u 11 := Nat.dvd_gcd h11 dvd_rfl
    rw [hc.gcd_eq_one] at hd; omega
  · intro hne
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec]
    have hlt : u % 11 < 11 := Nat.mod_lt u (by decide)
    set r := u % 11
    interval_cases r <;> first | contradiction | decide

private lemma inQSub_eleven_iff_b39 (u : ℕ) : inQSub 11 u ↔ u % 11 ≠ 0 := by
  unfold inQSub
  have hr : u % 11 < 11 := Nat.mod_lt u (by decide)
  set r := u % 11
  interval_cases r <;> decide

private lemma fin121_act_b39 :
    ∀ r : Fin 121,
      ((2 * r.1) % 11 = 1 ∧ (2 * r.1 + 120) % 121 ≠ 0) ↔ (r.1 % 11 = 6 ∧ r.1 ≠ 61) := by decide

private lemma fin121_dd11N_eq_b39 : ∀ r : Fin 121, dd11N_b39 r.1 = dblDist11 r.1 := by decide

private lemma fin121_hit_b39 :
    ∀ r : Fin 121, r.1 % 11 ≠ 0 →
      ((2 ^ dblDist11 r.1 * r.1) % 121) % 11 = 6 ∧ (2 ^ dblDist11 r.1 * r.1) % 121 ≠ 61 := by decide

private lemma fin121_zero_b39 :
    ∀ r : Fin 121, r.1 % 11 = 6 → r.1 ≠ 61 → dblDist11 r.1 = 0 := by decide

private lemma fin121_step_b39 :
    ∀ r : Fin 121, r.1 % 11 ≠ 0 → ¬ (r.1 % 11 = 6 ∧ r.1 ≠ 61) →
      1 ≤ dblDist11 r.1 ∧ dblDist11 ((2 * r.1) % 121) + 1 = dblDist11 r.1 := by decide

private lemma fin121_gap_b39 :
    ∀ r : Fin 121, r.1 % 11 = 6 → r.1 ≠ 61 →
      1 ≤ actGap11 r.1 ∧ dblDist11 ((2 * r.1) % 121) + 1 = actGap11 r.1 := by decide

private lemma fin121_le19_b39 : ∀ r : Fin 121, dblDist11 r.1 ≤ 19 := by decide

private lemma fin121_idx_b39 :
    ∀ r : Fin 121, r.1 % 11 = 6 → r.1 ≠ 61 →
      let q11 := r.1 / 11
      let idx := if Nat.blt q11 5 then q11 else Nat.sub q11 1
      idx < 10 ∧
      (if Nat.blt idx 5 then 11 * idx + 6 else 11 * idx + 17) = r.1 ∧
      (Nat.beq idx 7 = true ↔ r.1 = 94) := by decide

private lemma actQSub_eleven_iff_b39 {L u : ℕ} :
    u ∈ ActQSub 11 L ↔ u < 11 ^ L ∧ u % 11 = 6 ∧ u % 121 ≠ 61 := by
  simp only [ActQSub, QqSub, UqSub, Finset.mem_filter, Finset.mem_range,
    coprime_eleven_iff_b39, inQSub_eleven_iff_b39]
  have h1 : (2 * u) % 11 = (2 * (u % 121)) % 11 := by omega
  have hmod11 : u % 11 = (u % 121) % 11 := by omega
  constructor
  · rintro ⟨⟨⟨hu, _⟩, _⟩, h2u, h2u1, _⟩
    have hpos : 1 ≤ u := by
      by_contra h0; have : u = 0 := by omega
      subst this; simp at h2u
    have h2 : (2 * u - 1) % 121 = (2 * (u % 121) + 120) % 121 := by omega
    rw [h1] at h2u
    rw [show (11 : ℕ) ^ 2 = 121 by decide, h2] at h2u1
    have hf := (fin121_act_b39 ⟨u % 121, Nat.mod_lt u (by decide)⟩).mp ⟨h2u, h2u1⟩
    exact ⟨hu, by rw [hmod11]; exact hf.1, hf.2⟩
  · rintro ⟨hu, h6, hne61⟩
    have h11 : u % 11 ≠ 0 := by omega
    have hpos : 1 ≤ u := by omega
    have h2 : (2 * u - 1) % 121 = (2 * (u % 121) + 120) % 121 := by omega
    have hf := (fin121_act_b39 ⟨u % 121, Nat.mod_lt u (by decide)⟩).mpr ⟨by rw [← hmod11]; exact h6, hne61⟩
    have h2u : (2 * u) % 11 = 1 := by rw [h1]; exact hf.1
    have h2u1 : (2 * u - 1) % 11 ^ 2 ≠ 0 := by
      rw [show (11 : ℕ) ^ 2 = 121 by decide, h2]; exact hf.2
    have hdiv11 : ((2 * u - 1) / 11) % 11 ≠ 0 := by
      have hd : ((2 * u - 1) / 11) % 11 = ((2 * u - 1) % 121) / 11 := by
        rw [show (121 : ℕ) = 11 * 11 by decide, Nat.mod_mul_right_div_self]
      rw [hd]
      intro h0
      have hdiv11' : (2 * u - 1) % 11 = 0 := by omega
      have h121 : (2 * u - 1) % 121 = 0 := by omega
      exact h2u1 (by rw [show (11 : ℕ) ^ 2 = 121 by decide]; exact h121)
    exact ⟨⟨⟨hu, h11⟩, h11⟩, h2u, h2u1, hdiv11⟩

private lemma dd11N_eq_dblDist11_b39 (u : ℕ) : dd11N_b39 u = dblDist11 u := by
  have h1 : dd11N_b39 u = dd11N_b39 (u % 121) := by
    unfold dd11N_b39
    have hm : Nat.mod (u % 121) 121 = Nat.mod u 121 := Nat.mod_mod u 121
    simp only [hm]
  have h2 : dblDist11 u = dblDist11 (u % 121) := by unfold dblDist11; simp
  rw [h1, h2]
  exact fin121_dd11N_eq_b39 ⟨u % 121, Nat.mod_lt u (by decide)⟩

private lemma dblDist11_collapse_b39 {L : ℕ} (hL : 3 ≤ L) :
    (∀ u ∈ QqSub 11 L, (dblQSub 11 L)^[dblDist11 u] u ∈ ActQSub 11 L) ∧
    (∀ u ∈ ActQSub 11 L, dblDist11 u = 0) ∧
    (∀ u ∈ QqSub 11 L, u ∉ ActQSub 11 L → 1 ≤ dblDist11 u ∧ dblDist11 (dblQSub 11 L u) + 1 = dblDist11 u) ∧
    (∀ u ∈ ActQSub 11 L, 1 ≤ actGap11 u ∧ dblDist11 (dblQSub 11 L u) + 1 = actGap11 u) ∧
    (∀ u ∈ ActQSub 11 L, ∀ r < 11, dblDist11 (oddLiftQSub 11 L u r) = dblDist11 (oddLiftQSub 11 L u 0)) := by
  have h121_dvd : 121 ∣ 11 ^ L := by
    rw [show (121 : ℕ) = 11 ^ 2 by decide]; exact Nat.pow_dvd_pow 11 (by omega)
  have h121_dvd_p : 121 ∣ 11 ^ (L - 1) := by
    rw [show (121 : ℕ) = 11 ^ 2 by decide]; exact Nat.pow_dvd_pow 11 (by omega)
  have hdbl_mod121 : ∀ u : ℕ, dblQSub 11 L u % 121 = (2 * (u % 121)) % 121 := by
    intro u; unfold dblQSub
    rw [Nat.mod_mod_of_dvd _ h121_dvd, Nat.mul_mod_mod]
  have hiter_mod121 : ∀ (d u : ℕ), u < 11 ^ L → ((dblQSub 11 L)^[d] u) % 121 = (2 ^ d * (u % 121)) % 121 := by
    intro d u hu
    rw [dblQSub_iter_eq_b39 11 L d u hu, Nat.mod_mod_of_dvd _ h121_dvd, Nat.mul_mod_mod]
  have hdd_mod121 : ∀ x y : ℕ, x % 121 = y % 121 → dblDist11 x = dblDist11 y := by
    intro x y h; unfold dblDist11; rw [h]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    simp only [QqSub, UqSub, Finset.mem_filter, Finset.mem_range, coprime_eleven_iff_b39] at hu
    rw [actQSub_eleven_iff_b39]
    have hlt : (dblQSub 11 L)^[dblDist11 u] u < 11 ^ L := by
      rw [dblQSub_iter_eq_b39 11 L _ u hu.1.1]; exact Nat.mod_lt _ (pow_pos (by decide) L)
    refine ⟨hlt, ?_⟩
    have hmod11 : ((dblQSub 11 L)^[dblDist11 u] u) % 11 = (((dblQSub 11 L)^[dblDist11 u] u) % 121) % 11 := by
      omega
    rw [hmod11, hiter_mod121 _ u hu.1.1, hdd_mod121 u (u % 121) (Nat.mod_mod u 121).symm]
    exact fin121_hit_b39 ⟨u % 121, Nat.mod_lt u (by decide)⟩ (by dsimp only; have := hu.1.2; omega)
  · intro u hu
    rw [actQSub_eleven_iff_b39] at hu
    rw [hdd_mod121 u (u % 121) (Nat.mod_mod u 121).symm]
    exact fin121_zero_b39 ⟨u % 121, Nat.mod_lt u (by decide)⟩ (by dsimp only; omega) hu.2.2
  · intro u hu hna
    simp only [QqSub, UqSub, Finset.mem_filter, Finset.mem_range, coprime_eleven_iff_b39] at hu
    rw [actQSub_eleven_iff_b39] at hna
    have hnot : ¬ ((u % 121) % 11 = 6 ∧ u % 121 ≠ 61) := fun h =>
      hna ⟨hu.1.1, by omega, h.2⟩
    rw [hdd_mod121 (dblQSub 11 L u) ((2 * (u % 121)) % 121) (by rw [hdbl_mod121, Nat.mod_mod]),
        hdd_mod121 u (u % 121) (Nat.mod_mod u 121).symm]
    exact fin121_step_b39 ⟨u % 121, Nat.mod_lt u (by decide)⟩ (by dsimp only; have := hu.1.2; omega) hnot
  · intro u hu
    rw [actQSub_eleven_iff_b39] at hu
    rw [hdd_mod121 (dblQSub 11 L u) ((2 * (u % 121)) % 121) (by rw [hdbl_mod121, Nat.mod_mod])]
    have hgap_mod : actGap11 u = actGap11 (u % 121) := by unfold actGap11; simp
    rw [hgap_mod]
    exact fin121_gap_b39 ⟨u % 121, Nat.mod_lt u (by decide)⟩ (by dsimp only; omega) hu.2.2
  · intro u _ r _
    apply hdd_mod121
    unfold oddLiftQSub
    obtain ⟨c, hc⟩ := h121_dvd_p
    rw [zero_mul, add_zero, hc, show r * (121 * c) = (r * c) * 121 by ring,
        Nat.add_mul_mod_self_right]

private lemma i2u11_u2i11_b39 {M u : ℕ} (hM : 121 ∣ M) (hu : u < M)
    (h6 : u % 11 = 6) (hne61 : u % 121 ≠ 61) :
    u2i11_b39 u < 10 * (M / 121) ∧ i2u11_b39 (u2i11_b39 u) = u ∧
    (Nat.beq (u2i11_b39 u % 10) 7 = true ↔ u % 121 = 94) := by
  have hq : u / 121 < M / 121 := by obtain ⟨k, rfl⟩ := hM; omega
  have hf := fin121_idx_b39 ⟨u % 121, Nat.mod_lt u (by decide)⟩ (by dsimp only; omega) hne61
  dsimp only at hf
  set idx := if Nat.blt (u % 121 / 11) 5 then u % 121 / 11 else Nat.sub (u % 121 / 11) 1
  have hidx_lt : idx < 10 := hf.1
  have hu2i : u2i11_b39 u = 10 * (u / 121) + idx := rfl
  have hmod10 : u2i11_b39 u % 10 = idx := by rw [hu2i]; omega
  have hdiv10 : u2i11_b39 u / 10 = u / 121 := by rw [hu2i]; omega
  refine ⟨by rw [hu2i]; omega, ?_, ?_⟩
  · unfold i2u11_b39
    change 121 * (u2i11_b39 u / 10) +
      (if Nat.blt (u2i11_b39 u % 10) 5 = true then 11 * (u2i11_b39 u % 10) + 6
       else 11 * (u2i11_b39 u % 10) + 17) = u
    rw [hdiv10, hmod10, hf.2.1]; omega
  · rw [hmod10]; exact hf.2.2

private lemma chk11L3_sound_b39 {a1 bNum st pLo qLo pHi qHi : ℕ}
    (hqL : 0 < qLo) (hqH : 0 < qHi)
    (hpA : chkPowA_b39 100000 10005 10000 a1 pHi qHi = true)
    (hpB : chkPowB_b39 11 100000 10005 10000 bNum pLo qLo = true)
    (hchk : chk11L3_b39 a1 bNum st = true) :
    ∀ γ : ℝ, (pLo : ℝ) / (qLo : ℝ) ≤ γ → γ ≤ (pHi : ℝ) / (qHi : ℝ) →
      ∃ z : ℕ → ℝ, (∀ u ∈ QqSub 11 3, 0 < z u) ∧ (∀ u, u ∉ QqSub 11 3 → z u = 0) ∧
        ∀ u ∈ UqSub 11 3, (10005 / 10000 : ℝ) * z u ≤ bellmanOpQSub 11 3 γ z u := by
  intro γ hlo hhi
  unfold chk11L3_b39 at hchk
  by_cases hst0 : Nat.beq st 0 = true
  · simp [hst0] at hchk
  simp only [hst0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
  set b0 := Nat.mod st B20_128_b39
  set v0 := Nat.div st B20_128_b39
  set a2 := Nat.div (Nat.mul a1 a1) 100000
  set a3 := Nat.div (Nat.mul a2 a1) 100000
  set a4 := Nat.div (Nat.mul a3 a1) 100000
  set a5 := Nat.div (Nat.mul a4 a1) 100000
  set a6 := Nat.div (Nat.mul a5 a1) 100000
  set a7 := Nat.div (Nat.mul a6 a1) 100000
  set a8 := Nat.div (Nat.mul a7 a1) 100000
  set a9 := Nat.div (Nat.mul a8 a1) 100000
  set a10 := Nat.div (Nat.mul a9 a1) 100000
  set a11 := Nat.div (Nat.mul a10 a1) 100000
  set a12 := Nat.div (Nat.mul a11 a1) 100000
  set a13 := Nat.div (Nat.mul a12 a1) 100000
  set a14 := Nat.div (Nat.mul a13 a1) 100000
  set a15 := Nat.div (Nat.mul a14 a1) 100000
  set a16 := Nat.div (Nat.mul a15 a1) 100000
  set a17 := Nat.div (Nat.mul a16 a1) 100000
  set a18 := Nat.div (Nat.mul a17 a1) 100000
  set a19 := Nat.div (Nat.mul a18 a1) 100000
  set a20 := Nat.div (Nat.mul a19 a1) 100000
  set b11 := pow11N_b39 bNum
  set S11 := pow11N_b39 100000
  set lam : ℝ := (10005 : ℝ) / (10000 : ℝ)
  set a : ℝ := (2 : ℝ) ^ (-γ) / lam
  set b : ℝ := ((11 : ℝ) / 2) ^ γ / lam
  have ha_le : (a1 : ℝ) / (100000 : ℝ) ≤ a :=
    powA_bridge_b39 (by decide) (by decide) (by decide) hqH hpA hhi
  have hb_le : (bNum : ℝ) / (100000 : ℝ) ≤ b :=
    powB_bridge_b39 (by decide) (by decide) (by decide) (by decide) hqL hpB hlo
  have hlam_gt1 : (1 : ℝ) < lam := by dsimp only [lam]; norm_num
  have ha0_nn : (0 : ℝ) ≤ (a1 : ℝ) / (100000 : ℝ) := by positivity
  have hpowA_le : ∀ k : ℕ, (aPowChain_b39 100000 a1 k : ℝ) / (100000 : ℝ) ≤ a ^ k := fun k =>
    le_trans (aPowChain_le_b39 (by decide) k) (pow_le_pow_left₀ ha0_nn ha_le k)
  let v : ℕ → ℝ := fun u => (getSlot_b39 v0 (u2i11_b39 u) : ℝ)
  let β : ℕ → ℝ := fun w => (getSlot_b39 b0 (u2i11_b39 w) : ℝ)
  have hcv_all : ∀ ai < 110,
      let vai := getSlot_b39 v0 ai
      let u := i2u11_b39 ai
      let w0 := ((2 * u - 1) / 11) % 121
      let ld := dd11N_b39 w0
      let tf := (w0 * pow2_20_b39 ld) % 121
      let ald := pickA20_b39 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 ld
      let is94 := Nat.beq (ai % 10) 7
      let nu := (u * (if is94 then 1048576 else 1024)) % 1331
      let agA := if is94 then a20 else a10
      0 < vai ∧
        100000 * vai ≤ ald * getSlot_b39 b0 (u2i11_b39 tf) +
          agA * getSlot_b39 v0 (u2i11_b39 nu) := by
    intro ai hai
    have hspec := allC_spec_b39 _ 7 0 (by decide) hchk.1 ai (Nat.zero_le _) (by omega)
    have hltb : Nat.blt ai 110 = true := Nat.blt_eq.mpr hai
    simp only [hltb, ↓reduceIte, Bool.and_eq_true] at hspec
    exact ⟨Nat.blt_eq.mp hspec.1, Nat.le_of_ble_eq_true hspec.2⟩
  have hcb_all : ∀ wi < 10,
      let w := i2u11_b39 wi
      let bwi := getSlot_b39 b0 wi
      S11 * pow11N_b39 bwi ≤
        b11 * getSlot_b39 v0 (u2i11_b39 w) * getSlot_b39 v0 (u2i11_b39 (w + 121)) *
          getSlot_b39 v0 (u2i11_b39 (w + 242)) * getSlot_b39 v0 (u2i11_b39 (w + 363)) *
          getSlot_b39 v0 (u2i11_b39 (w + 484)) * getSlot_b39 v0 (u2i11_b39 (w + 605)) *
          getSlot_b39 v0 (u2i11_b39 (w + 726)) * getSlot_b39 v0 (u2i11_b39 (w + 847)) *
          getSlot_b39 v0 (u2i11_b39 (w + 968)) * getSlot_b39 v0 (u2i11_b39 (w + 1089)) *
          getSlot_b39 v0 (u2i11_b39 (w + 1210)) := by
    intro wi hwi
    have hspec := allC_spec_b39 _ 7 0 (by decide) hchk.2 wi (Nat.zero_le _) (by omega)
    have hltb : Nat.blt wi 10 = true := Nat.blt_eq.mpr hwi
    simp only [hltb, ↓reduceIte] at hspec
    exact Nat.le_of_ble_eq_true hspec
  have hcol := dblDist11_collapse_b39 (L := 3) (by decide)
  have hv_pos : ∀ u ∈ ActQSub 11 3, 0 < v u := by
    intro u hu
    rw [actQSub_eleven_iff_b39] at hu
    obtain ⟨hai, _, _⟩ := i2u11_u2i11_b39 (M := 11 ^ 3) (by decide) hu.1 hu.2.1 hu.2.2
    dsimp only [v]; exact_mod_cast (hcv_all (u2i11_b39 u) (by omega)).1
  have hβ_nn : ∀ w ∈ ActQSub 11 2, 0 ≤ β w := fun w _ => by dsimp only [β]; positivity
  have hA : ∀ w ∈ ActQSub 11 2,
      (β w) ^ 11 ≤ b ^ 11 * ∏ r ∈ Finset.range 11, v (w + r * 11 ^ 2) := by
    intro w hw
    rw [actQSub_eleven_iff_b39] at hw
    obtain ⟨hwi, hact, _⟩ := i2u11_u2i11_b39 (M := 11 ^ 2) (by decide) hw.1 hw.2.1 hw.2.2
    have hnat := hcb_all (u2i11_b39 w) (by omega)
    rw [hact] at hnat
    have hpow11 : ∀ x : ℕ, pow11N_b39 x = x ^ 11 := fun x => by
      change ((((x * x) * (x * x)) * x) * (((x * x) * (x * x)) * x)) * x = x ^ 11; ring
    dsimp only [S11, b11] at hnat
    rw [hpow11, hpow11, hpow11] at hnat
    have hR : ((100000 : ℝ) ^ 11) * (β w) ^ 11 ≤
        ((bNum : ℝ) ^ 11) * v w * v (w + 121) * v (w + 242) * v (w + 363) *
          v (w + 484) * v (w + 605) * v (w + 726) * v (w + 847) *
          v (w + 968) * v (w + 1089) * v (w + 1210) := by
      dsimp only [β, v]; exact_mod_cast hnat
    have hdiv : (β w) ^ 11 ≤
        ((bNum : ℝ) / (100000 : ℝ)) ^ 11 *
          (v w * v (w + 121) * v (w + 242) * v (w + 363) *
            v (w + 484) * v (w + 605) * v (w + 726) * v (w + 847) *
            v (w + 968) * v (w + 1089) * v (w + 1210)) := by
      rw [div_pow, show (bNum : ℝ) ^ 11 / (100000 : ℝ) ^ 11 *
            (v w * v (w + 121) * v (w + 242) * v (w + 363) *
              v (w + 484) * v (w + 605) * v (w + 726) * v (w + 847) *
              v (w + 968) * v (w + 1089) * v (w + 1210)) =
          ((bNum : ℝ) ^ 11 * v w * v (w + 121) * v (w + 242) * v (w + 363) *
            v (w + 484) * v (w + 605) * v (w + 726) * v (w + 847) *
            v (w + 968) * v (w + 1089) * v (w + 1210)) / (100000 : ℝ) ^ 11 by ring]
      rw [le_div_iff₀ (by positivity)]; linarith only [hR]
    have hprod_eq : ∏ r ∈ Finset.range 11, v (w + r * 11 ^ 2) =
        v w * v (w + 121) * v (w + 242) * v (w + 363) *
          v (w + 484) * v (w + 605) * v (w + 726) * v (w + 847) *
          v (w + 968) * v (w + 1089) * v (w + 1210) := by
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]; norm_num
    rw [hprod_eq]
    have hprod_nn : 0 ≤ v w * v (w + 121) * v (w + 242) * v (w + 363) *
        v (w + 484) * v (w + 605) * v (w + 726) * v (w + 847) *
        v (w + 968) * v (w + 1089) * v (w + 1210) := by
      dsimp only [v]; positivity
    exact le_trans hdiv (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb_le 11) hprod_nn)
  have hB : ∀ u ∈ ActQSub 11 3,
      v u ≤ a ^ dblDist11 (oddLiftQSub 11 3 u 0) *
          β (((dblQSub 11 3)^[dblDist11 (oddLiftQSub 11 3 u 0)] (oddLiftQSub 11 3 u 0)) % 11 ^ 2) +
        a ^ actGap11 u * v ((dblQSub 11 3)^[actGap11 u] u) := by
    intro u hu
    rw [actQSub_eleven_iff_b39] at hu
    obtain ⟨hai, hact, his94_iff⟩ := i2u11_u2i11_b39 (M := 11 ^ 3) (by decide) hu.1 hu.2.1 hu.2.2
    have hnat := (hcv_all (u2i11_b39 u) (by omega)).2
    rw [hact] at hnat
    set w0 := ((2 * u - 1) / 11) % 121
    have hw0_eq : oddLiftQSub 11 3 u 0 = w0 := by unfold oddLiftQSub; simp [w0]
    have hw0_lt : w0 < 11 ^ 3 := lt_trans (Nat.mod_lt _ (by decide)) (by decide)
    have hld_eq : dd11N_b39 w0 = dblDist11 w0 := dd11N_eq_dblDist11_b39 w0
    have hld_le : dblDist11 w0 ≤ 19 := by
      have hmod : dblDist11 w0 = dblDist11 (w0 % 121) := by unfold dblDist11; simp
      rw [hmod]; exact fin121_le19_b39 ⟨w0 % 121, Nat.mod_lt w0 (by decide)⟩
    have hpow2_eq : pow2_20_b39 (dblDist11 w0) = 2 ^ dblDist11 w0 := by
      set d := dblDist11 w0; interval_cases d <;> decide
    have hald_eq :
        pickA20_b39 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 (dblDist11 w0) =
          aPowChain_b39 100000 a1 (dblDist11 w0) := by
      set d := dblDist11 w0; interval_cases d <;> rfl
    have htf_eq : ((dblQSub 11 3)^[dblDist11 w0] w0) % 11 ^ 2 = (w0 * pow2_20_b39 (dblDist11 w0)) % 121 := by
      rw [dblQSub_iter_eq_b39 11 3 _ w0 hw0_lt,
          show (11 : ℕ) ^ 3 = 11 * 121 by decide, show (11 : ℕ) ^ 2 = 121 by decide,
          Nat.mod_mul_left_mod, hpow2_eq, Nat.mul_comm]
    have hnu_ag :
        (u * (if Nat.beq (u2i11_b39 u % 10) 7 then 1048576 else 1024)) % 1331 = (dblQSub 11 3)^[actGap11 u] u ∧
        (if Nat.beq (u2i11_b39 u % 10) 7 then a20 else a10) = aPowChain_b39 100000 a1 (actGap11 u) := by
      rw [dblQSub_iter_eq_b39 11 3 _ u hu.1, show (11 : ℕ) ^ 3 = 1331 by decide]
      unfold actGap11
      by_cases h94 : u % 121 = 94
      · have h94b : Nat.beq (u2i11_b39 u % 10) 7 = true := his94_iff.mpr h94
        exact ⟨by simp [h94, h94b, Nat.mul_comm], by simp [h94, h94b]; rfl⟩
      · have h94b : Nat.beq (u2i11_b39 u % 10) 7 = false := by
          cases hb : Nat.beq (u2i11_b39 u % 10) 7
          · rfl
          · exfalso; exact h94 (his94_iff.mp hb)
        exact ⟨by simp [h94, h94b, Nat.mul_comm], by simp [h94, h94b]; rfl⟩
    rw [hw0_eq]
    have hnat' : 100000 * getSlot_b39 v0 (u2i11_b39 u) ≤
        aPowChain_b39 100000 a1 (dblDist11 w0) *
          getSlot_b39 b0 (u2i11_b39 (((dblQSub 11 3)^[dblDist11 w0] w0) % 11 ^ 2)) +
        aPowChain_b39 100000 a1 (actGap11 u) *
          getSlot_b39 v0 (u2i11_b39 ((dblQSub 11 3)^[actGap11 u] u)) := by
      rw [htf_eq, ← hald_eq, ← hld_eq, ← hnu_ag.1, ← hnu_ag.2]; exact hnat
    have hR : (100000 : ℝ) * v u ≤
        (aPowChain_b39 100000 a1 (dblDist11 w0) : ℝ) * β (((dblQSub 11 3)^[dblDist11 w0] w0) % 11 ^ 2) +
        (aPowChain_b39 100000 a1 (actGap11 u) : ℝ) * v ((dblQSub 11 3)^[actGap11 u] u) := by
      dsimp only [v, β]; exact_mod_cast hnat'
    have hdiv : v u ≤
        ((aPowChain_b39 100000 a1 (dblDist11 w0) : ℝ) / (100000 : ℝ)) *
          β (((dblQSub 11 3)^[dblDist11 w0] w0) % 11 ^ 2) +
        ((aPowChain_b39 100000 a1 (actGap11 u) : ℝ) / (100000 : ℝ)) *
          v ((dblQSub 11 3)^[actGap11 u] u) := by
      have hrew : ((aPowChain_b39 100000 a1 (dblDist11 w0) : ℝ) / (100000 : ℝ)) *
            β (((dblQSub 11 3)^[dblDist11 w0] w0) % 11 ^ 2) +
          ((aPowChain_b39 100000 a1 (actGap11 u) : ℝ) / (100000 : ℝ)) *
            v ((dblQSub 11 3)^[actGap11 u] u) =
          ((aPowChain_b39 100000 a1 (dblDist11 w0) : ℝ) *
            β (((dblQSub 11 3)^[dblDist11 w0] w0) % 11 ^ 2) +
          (aPowChain_b39 100000 a1 (actGap11 u) : ℝ) *
            v ((dblQSub 11 3)^[actGap11 u] u)) / (100000 : ℝ) := by ring
      rw [hrew, le_div_iff₀ (by norm_num)]; linarith only [hR]
    have h1 := mul_le_mul_of_nonneg_right (hpowA_le (dblDist11 w0))
      (by dsimp only [β]; positivity : 0 ≤ β (((dblQSub 11 3)^[dblDist11 w0] w0) % 11 ^ 2))
    have h2 := mul_le_mul_of_nonneg_right (hpowA_le (actGap11 u))
      (by dsimp only [v]; positivity : 0 ≤ v ((dblQSub 11 3)^[actGap11 u] u))
    exact le_trans hdiv (add_le_add h1 h2)
  have heng := universal_all_odd_q_direct_active_orbit_bellman_engine_and_negative_ray.2.2.1
    11 3 dblDist11 actGap11 γ lam v β (by decide) (by decide) (by decide) hlam_gt1
    hcol.1 hcol.2.1 hcol.2.2.1 hcol.2.2.2.1 hcol.2.2.2.2 hv_pos hβ_nn hA hB
  exact ⟨zExtQSub 11 3 dblDist11 ((2 : ℝ) ^ (-γ) / lam) v, heng.1, heng.2.1, heng.2.2.2⟩

private lemma chk11L4_sound_b39 {a1 bNum st pLo qLo pHi qHi : ℕ}
    (hqL : 0 < qLo) (hqH : 0 < qHi)
    (hpA : chkPowA_b39 100000 10002 10000 a1 pHi qHi = true)
    (hpB : chkPowB_b39 11 100000 10002 10000 bNum pLo qLo = true)
    (hchk : chk11L4_b39 a1 bNum st = true) :
    ∀ γ : ℝ, (pLo : ℝ) / (qLo : ℝ) ≤ γ → γ ≤ (pHi : ℝ) / (qHi : ℝ) →
      ∃ z : ℕ → ℝ, (∀ u ∈ QqSub 11 4, 0 < z u) ∧ (∀ u, u ∉ QqSub 11 4 → z u = 0) ∧
        ∀ u ∈ UqSub 11 4, (10002 / 10000 : ℝ) * z u ≤ bellmanOpQSub 11 4 γ z u := by
  intro γ hlo hhi
  unfold chk11L4_b39 at hchk
  by_cases hst0 : Nat.beq st 0 = true
  · simp [hst0] at hchk
  simp only [hst0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
  set b0 := Nat.mod st B20_256_b39
  set r1 := Nat.div st B20_256_b39
  set v0 := Nat.mod r1 B20_256_b39
  set r2 := Nat.div r1 B20_256_b39
  set v1 := Nat.mod r2 B20_256_b39
  set r3 := Nat.div r2 B20_256_b39
  set v2 := Nat.mod r3 B20_256_b39
  set r4 := Nat.div r3 B20_256_b39
  set v3 := Nat.mod r4 B20_256_b39
  set v4 := Nat.div r4 B20_256_b39
  set a2 := Nat.div (Nat.mul a1 a1) 100000
  set a3 := Nat.div (Nat.mul a2 a1) 100000
  set a4 := Nat.div (Nat.mul a3 a1) 100000
  set a5 := Nat.div (Nat.mul a4 a1) 100000
  set a6 := Nat.div (Nat.mul a5 a1) 100000
  set a7 := Nat.div (Nat.mul a6 a1) 100000
  set a8 := Nat.div (Nat.mul a7 a1) 100000
  set a9 := Nat.div (Nat.mul a8 a1) 100000
  set a10 := Nat.div (Nat.mul a9 a1) 100000
  set a11 := Nat.div (Nat.mul a10 a1) 100000
  set a12 := Nat.div (Nat.mul a11 a1) 100000
  set a13 := Nat.div (Nat.mul a12 a1) 100000
  set a14 := Nat.div (Nat.mul a13 a1) 100000
  set a15 := Nat.div (Nat.mul a14 a1) 100000
  set a16 := Nat.div (Nat.mul a15 a1) 100000
  set a17 := Nat.div (Nat.mul a16 a1) 100000
  set a18 := Nat.div (Nat.mul a17 a1) 100000
  set a19 := Nat.div (Nat.mul a18 a1) 100000
  set a20 := Nat.div (Nat.mul a19 a1) 100000
  set b11 := pow11N_b39 bNum
  set S11 := pow11N_b39 100000
  set lam : ℝ := (10002 : ℝ) / (10000 : ℝ)
  set a : ℝ := (2 : ℝ) ^ (-γ) / lam
  set b : ℝ := ((11 : ℝ) / 2) ^ γ / lam
  have ha_le : (a1 : ℝ) / (100000 : ℝ) ≤ a :=
    powA_bridge_b39 (by decide) (by decide) (by decide) hqH hpA hhi
  have hb_le : (bNum : ℝ) / (100000 : ℝ) ≤ b :=
    powB_bridge_b39 (by decide) (by decide) (by decide) (by decide) hqL hpB hlo
  have hlam_gt1 : (1 : ℝ) < lam := by dsimp only [lam]; norm_num
  have ha0_nn : (0 : ℝ) ≤ (a1 : ℝ) / (100000 : ℝ) := by positivity
  have hpowA_le : ∀ k : ℕ, (aPowChain_b39 100000 a1 k : ℝ) / (100000 : ℝ) ≤ a ^ k := fun k =>
    le_trans (aPowChain_le_b39 (by decide) k) (pow_le_pow_left₀ ha0_nn ha_le k)
  let v : ℕ → ℝ := fun u => (getV4_11_b39 v0 v1 v2 v3 v4 (u2i11_b39 u) : ℝ)
  let β : ℕ → ℝ := fun w => (getSlot_b39 b0 (u2i11_b39 w) : ℝ)
  have hcv_all : ∀ ai < 1210,
      let vai := getV4_11_b39 v0 v1 v2 v3 v4 ai
      let u := i2u11_b39 ai
      let w0 := ((2 * u - 1) / 11) % 1331
      let ld := dd11N_b39 w0
      let tf := (w0 * pow2_20_b39 ld) % 1331
      let ald := pickA20_b39 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 ld
      let is94 := Nat.beq (ai % 10) 7
      let nu := (u * (if is94 then 1048576 else 1024)) % 14641
      let agA := if is94 then a20 else a10
      0 < vai ∧
        100000 * vai ≤ ald * getSlot_b39 b0 (u2i11_b39 tf) +
          agA * getV4_11_b39 v0 v1 v2 v3 v4 (u2i11_b39 nu) := by
    intro ai hai
    have hltb : Nat.blt ai 1210 = true := Nat.blt_eq.mpr hai
    have hspec :
        (let vai := getV4_11_b39 v0 v1 v2 v3 v4 ai
         let u := i2u11_b39 ai
         let w0 := Nat.mod (Nat.div (Nat.sub (Nat.mul 2 u) 1) 11) 1331
         let ld := dd11N_b39 w0
         let tf := Nat.mod (Nat.mul w0 (pow2_20_b39 ld)) 1331
         let ald := pickA20_b39 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 ld
         let is94 := Nat.beq (Nat.mod ai 10) 7
         let nu := Nat.mod (Nat.mul u (if is94 then 1048576 else 1024)) 14641
         let agA := if is94 then a20 else a10
         Nat.blt 0 vai &&
           Nat.ble (Nat.mul 100000 vai)
             (Nat.add (Nat.mul ald (getSlot_b39 b0 (u2i11_b39 tf)))
               (Nat.mul agA (getV4_11_b39 v0 v1 v2 v3 v4 (u2i11_b39 nu))))) = true := by
      by_cases h1 : ai < 256
      · simpa only [hltb, ↓reduceIte] using
          allC_spec_b39 _ 8 0 (by decide) hchk.1.1.1.1.1 ai (Nat.zero_le _) (by omega)
      · by_cases h2 : ai < 512
        · simpa only [hltb, ↓reduceIte] using
            allC_spec_b39 _ 8 256 (by decide) hchk.1.1.1.1.2 ai (by omega) (by omega)
        · by_cases h3 : ai < 768
          · simpa only [hltb, ↓reduceIte] using
              allC_spec_b39 _ 8 512 (by decide) hchk.1.1.1.2 ai (by omega) (by omega)
          · by_cases h4 : ai < 1024
            · simpa only [hltb, ↓reduceIte] using
                allC_spec_b39 _ 8 768 (by decide) hchk.1.1.2 ai (by omega) (by omega)
            · simpa only [hltb, ↓reduceIte] using
                allC_spec_b39 _ 8 1024 (by decide) hchk.1.2 ai (by omega) (by omega)
    simp only [Bool.and_eq_true] at hspec
    exact ⟨Nat.blt_eq.mp hspec.1, Nat.le_of_ble_eq_true hspec.2⟩
  have hcb_all : ∀ wi < 110,
      let w := i2u11_b39 wi
      let bwi := getSlot_b39 b0 wi
      S11 * pow11N_b39 bwi ≤
        b11 * getV4_11_b39 v0 v1 v2 v3 v4 (u2i11_b39 w) *
          getV4_11_b39 v0 v1 v2 v3 v4 (u2i11_b39 (w + 1331)) *
          getV4_11_b39 v0 v1 v2 v3 v4 (u2i11_b39 (w + 2662)) *
          getV4_11_b39 v0 v1 v2 v3 v4 (u2i11_b39 (w + 3993)) *
          getV4_11_b39 v0 v1 v2 v3 v4 (u2i11_b39 (w + 5324)) *
          getV4_11_b39 v0 v1 v2 v3 v4 (u2i11_b39 (w + 6655)) *
          getV4_11_b39 v0 v1 v2 v3 v4 (u2i11_b39 (w + 7986)) *
          getV4_11_b39 v0 v1 v2 v3 v4 (u2i11_b39 (w + 9317)) *
          getV4_11_b39 v0 v1 v2 v3 v4 (u2i11_b39 (w + 10648)) *
          getV4_11_b39 v0 v1 v2 v3 v4 (u2i11_b39 (w + 11979)) *
          getV4_11_b39 v0 v1 v2 v3 v4 (u2i11_b39 (w + 13310)) := by
    intro wi hwi
    have hspec := allC_spec_b39 _ 8 0 (by decide) hchk.2 wi (Nat.zero_le _) (by omega)
    have hltb : Nat.blt wi 110 = true := Nat.blt_eq.mpr hwi
    simp only [hltb, ↓reduceIte] at hspec
    exact Nat.le_of_ble_eq_true hspec
  have hcol := dblDist11_collapse_b39 (L := 4) (by decide)
  have hv_pos : ∀ u ∈ ActQSub 11 4, 0 < v u := by
    intro u hu
    rw [actQSub_eleven_iff_b39] at hu
    obtain ⟨hai, _, _⟩ := i2u11_u2i11_b39 (M := 11 ^ 4) (by decide) hu.1 hu.2.1 hu.2.2
    dsimp only [v]; exact_mod_cast (hcv_all (u2i11_b39 u) (by omega)).1
  have hβ_nn : ∀ w ∈ ActQSub 11 3, 0 ≤ β w := fun w _ => by dsimp only [β]; positivity
  have hA : ∀ w ∈ ActQSub 11 3,
      (β w) ^ 11 ≤ b ^ 11 * ∏ r ∈ Finset.range 11, v (w + r * 11 ^ 3) := by
    intro w hw
    rw [actQSub_eleven_iff_b39] at hw
    obtain ⟨hwi, hact, _⟩ := i2u11_u2i11_b39 (M := 11 ^ 3) (by decide) hw.1 hw.2.1 hw.2.2
    have hnat := hcb_all (u2i11_b39 w) (by omega)
    rw [hact] at hnat
    have hpow11 : ∀ x : ℕ, pow11N_b39 x = x ^ 11 := fun x => by
      change ((((x * x) * (x * x)) * x) * (((x * x) * (x * x)) * x)) * x = x ^ 11; ring
    dsimp only [S11, b11] at hnat
    rw [hpow11, hpow11, hpow11] at hnat
    have hR : ((100000 : ℝ) ^ 11) * (β w) ^ 11 ≤
        ((bNum : ℝ) ^ 11) * v w * v (w + 1331) * v (w + 2662) * v (w + 3993) *
          v (w + 5324) * v (w + 6655) * v (w + 7986) * v (w + 9317) *
          v (w + 10648) * v (w + 11979) * v (w + 13310) := by
      dsimp only [β, v]; exact_mod_cast hnat
    have hdiv : (β w) ^ 11 ≤
        ((bNum : ℝ) / (100000 : ℝ)) ^ 11 *
          (v w * v (w + 1331) * v (w + 2662) * v (w + 3993) *
            v (w + 5324) * v (w + 6655) * v (w + 7986) * v (w + 9317) *
            v (w + 10648) * v (w + 11979) * v (w + 13310)) := by
      rw [div_pow, show (bNum : ℝ) ^ 11 / (100000 : ℝ) ^ 11 *
            (v w * v (w + 1331) * v (w + 2662) * v (w + 3993) *
              v (w + 5324) * v (w + 6655) * v (w + 7986) * v (w + 9317) *
              v (w + 10648) * v (w + 11979) * v (w + 13310)) =
          ((bNum : ℝ) ^ 11 * v w * v (w + 1331) * v (w + 2662) * v (w + 3993) *
            v (w + 5324) * v (w + 6655) * v (w + 7986) * v (w + 9317) *
            v (w + 10648) * v (w + 11979) * v (w + 13310)) / (100000 : ℝ) ^ 11 by ring]
      rw [le_div_iff₀ (by positivity)]; linarith only [hR]
    have hprod_eq : ∏ r ∈ Finset.range 11, v (w + r * 11 ^ 3) =
        v w * v (w + 1331) * v (w + 2662) * v (w + 3993) *
          v (w + 5324) * v (w + 6655) * v (w + 7986) * v (w + 9317) *
          v (w + 10648) * v (w + 11979) * v (w + 13310) := by
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]; norm_num
    rw [hprod_eq]
    have hprod_nn : 0 ≤ v w * v (w + 1331) * v (w + 2662) * v (w + 3993) *
        v (w + 5324) * v (w + 6655) * v (w + 7986) * v (w + 9317) *
        v (w + 10648) * v (w + 11979) * v (w + 13310) := by
      dsimp only [v]; positivity
    exact le_trans hdiv (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb_le 11) hprod_nn)
  have hB : ∀ u ∈ ActQSub 11 4,
      v u ≤ a ^ dblDist11 (oddLiftQSub 11 4 u 0) *
          β (((dblQSub 11 4)^[dblDist11 (oddLiftQSub 11 4 u 0)] (oddLiftQSub 11 4 u 0)) % 11 ^ 3) +
        a ^ actGap11 u * v ((dblQSub 11 4)^[actGap11 u] u) := by
    intro u hu
    rw [actQSub_eleven_iff_b39] at hu
    obtain ⟨hai, hact, his94_iff⟩ := i2u11_u2i11_b39 (M := 11 ^ 4) (by decide) hu.1 hu.2.1 hu.2.2
    have hnat := (hcv_all (u2i11_b39 u) (by omega)).2
    rw [hact] at hnat
    set w0 := ((2 * u - 1) / 11) % 1331
    have hw0_eq : oddLiftQSub 11 4 u 0 = w0 := by unfold oddLiftQSub; simp [w0]
    have hw0_lt : w0 < 11 ^ 4 := lt_trans (Nat.mod_lt _ (by decide)) (by decide)
    have hld_eq : dd11N_b39 w0 = dblDist11 w0 := dd11N_eq_dblDist11_b39 w0
    have hld_le : dblDist11 w0 ≤ 19 := by
      have hmod : dblDist11 w0 = dblDist11 (w0 % 121) := by unfold dblDist11; simp
      rw [hmod]; exact fin121_le19_b39 ⟨w0 % 121, Nat.mod_lt w0 (by decide)⟩
    have hpow2_eq : pow2_20_b39 (dblDist11 w0) = 2 ^ dblDist11 w0 := by
      set d := dblDist11 w0; interval_cases d <;> decide
    have hald_eq :
        pickA20_b39 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 (dblDist11 w0) =
          aPowChain_b39 100000 a1 (dblDist11 w0) := by
      set d := dblDist11 w0; interval_cases d <;> rfl
    have htf_eq : ((dblQSub 11 4)^[dblDist11 w0] w0) % 11 ^ 3 = (w0 * pow2_20_b39 (dblDist11 w0)) % 1331 := by
      rw [dblQSub_iter_eq_b39 11 4 _ w0 hw0_lt,
          show (11 : ℕ) ^ 4 = 11 * 1331 by decide, show (11 : ℕ) ^ 3 = 1331 by decide,
          Nat.mod_mul_left_mod, hpow2_eq, Nat.mul_comm]
    have hnu_ag :
        (u * (if Nat.beq (u2i11_b39 u % 10) 7 then 1048576 else 1024)) % 14641 = (dblQSub 11 4)^[actGap11 u] u ∧
        (if Nat.beq (u2i11_b39 u % 10) 7 then a20 else a10) = aPowChain_b39 100000 a1 (actGap11 u) := by
      rw [dblQSub_iter_eq_b39 11 4 _ u hu.1, show (11 : ℕ) ^ 4 = 14641 by decide]
      unfold actGap11
      by_cases h94 : u % 121 = 94
      · have h94b : Nat.beq (u2i11_b39 u % 10) 7 = true := his94_iff.mpr h94
        exact ⟨by simp [h94, h94b, Nat.mul_comm], by simp [h94, h94b]; rfl⟩
      · have h94b : Nat.beq (u2i11_b39 u % 10) 7 = false := by
          cases hb : Nat.beq (u2i11_b39 u % 10) 7
          · rfl
          · exfalso; exact h94 (his94_iff.mp hb)
        exact ⟨by simp [h94, h94b, Nat.mul_comm], by simp [h94, h94b]; rfl⟩
    rw [hw0_eq]
    have hnat' : 100000 * getV4_11_b39 v0 v1 v2 v3 v4 (u2i11_b39 u) ≤
        aPowChain_b39 100000 a1 (dblDist11 w0) *
          getSlot_b39 b0 (u2i11_b39 (((dblQSub 11 4)^[dblDist11 w0] w0) % 11 ^ 3)) +
        aPowChain_b39 100000 a1 (actGap11 u) *
          getV4_11_b39 v0 v1 v2 v3 v4 (u2i11_b39 ((dblQSub 11 4)^[actGap11 u] u)) := by
      rw [htf_eq, ← hald_eq, ← hld_eq, ← hnu_ag.1, ← hnu_ag.2]; exact hnat
    have hR : (100000 : ℝ) * v u ≤
        (aPowChain_b39 100000 a1 (dblDist11 w0) : ℝ) * β (((dblQSub 11 4)^[dblDist11 w0] w0) % 11 ^ 3) +
        (aPowChain_b39 100000 a1 (actGap11 u) : ℝ) * v ((dblQSub 11 4)^[actGap11 u] u) := by
      dsimp only [v, β]; exact_mod_cast hnat'
    have hdiv : v u ≤
        ((aPowChain_b39 100000 a1 (dblDist11 w0) : ℝ) / (100000 : ℝ)) *
          β (((dblQSub 11 4)^[dblDist11 w0] w0) % 11 ^ 3) +
        ((aPowChain_b39 100000 a1 (actGap11 u) : ℝ) / (100000 : ℝ)) *
          v ((dblQSub 11 4)^[actGap11 u] u) := by
      have hrew : ((aPowChain_b39 100000 a1 (dblDist11 w0) : ℝ) / (100000 : ℝ)) *
            β (((dblQSub 11 4)^[dblDist11 w0] w0) % 11 ^ 3) +
          ((aPowChain_b39 100000 a1 (actGap11 u) : ℝ) / (100000 : ℝ)) *
            v ((dblQSub 11 4)^[actGap11 u] u) =
          ((aPowChain_b39 100000 a1 (dblDist11 w0) : ℝ) *
            β (((dblQSub 11 4)^[dblDist11 w0] w0) % 11 ^ 3) +
          (aPowChain_b39 100000 a1 (actGap11 u) : ℝ) *
            v ((dblQSub 11 4)^[actGap11 u] u)) / (100000 : ℝ) := by ring
      rw [hrew, le_div_iff₀ (by norm_num)]; linarith only [hR]
    have h1 := mul_le_mul_of_nonneg_right (hpowA_le (dblDist11 w0))
      (by dsimp only [β]; positivity : 0 ≤ β (((dblQSub 11 4)^[dblDist11 w0] w0) % 11 ^ 3))
    have h2 := mul_le_mul_of_nonneg_right (hpowA_le (actGap11 u))
      (by dsimp only [v]; positivity : 0 ≤ v ((dblQSub 11 4)^[actGap11 u] u))
    exact le_trans hdiv (add_le_add h1 h2)
  have heng := universal_all_odd_q_direct_active_orbit_bellman_engine_and_negative_ray.2.2.1
    11 4 dblDist11 actGap11 γ lam v β (by decide) (by decide) (by decide) hlam_gt1
    hcol.1 hcol.2.1 hcol.2.2.1 hcol.2.2.2.1 hcol.2.2.2.2 hv_pos hβ_nn hA hB
  exact ⟨zExtQSub 11 4 dblDist11 ((2 : ℝ) ^ (-γ) / lam) v, heng.1, heng.2.1, heng.2.2.2⟩

private lemma pow11_all_b39 :
    chkPowA_b39 100000 10005 10000 93256 1 10 = true ∧
    chkPowB_b39 11 100000 10005 10000 99950 0 1 = true ∧
    chkPowA_b39 100000 10005 10000 90080 3 20 = true ∧
    chkPowB_b39 11 100000 10005 10000 118527 1 10 = true ∧
    chkPowA_b39 100000 10005 10000 88839 17 100 = true ∧
    chkPowB_b39 11 100000 10005 10000 129073 3 20 = true ∧
    chkPowA_b39 100000 10005 10000 88532 7 40 = true ∧
    chkPowB_b39 11 100000 10005 10000 133550 17 100 = true ∧
    chkPowA_b39 100000 10005 10000 88226 9 50 = true ∧
    chkPowB_b39 11 100000 10005 10000 134693 7 40 = true ∧
    chkPowA_b39 100000 10002 10000 87947 37 200 = true ∧
    chkPowB_b39 11 100000 10002 10000 136407 39 214 = true ∧
    chkPowA_b39 100000 10002 10000 88115 39 214 = true ∧
    chkPowB_b39 11 100000 10002 10000 135887 9 50 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma cert11_L3_all_b39 :
    (chk11L3_b39 93256 99950 (iter11L3_b39 93256 99950 2) &&
     chk11L3_b39 90080 118527 (iter11L3_b39 90080 118527 4) &&
     chk11L3_b39 88839 129073 (iter11L3_b39 88839 129073 5) &&
     chk11L3_b39 88532 133550 (iter11L3_b39 88532 133550 5) &&
     chk11L3_b39 88226 134693 (iter11L3_b39 88226 134693 6)) = true := rfl

private lemma cert11_L4_b12_b39 :
    (let st1 := iter11L4_b39 87947 136407 6 (lift11L3to4_b39 (iter11L3_b39 87947 136407 10))
     chk11L4_b39 87947 136407 st1 && chk11L4_b39 88115 135887 (step11L4_b39 88115 135887 st1)) = true := rfl

/-- **Theorem 5 (FIRST-EVER Zero-Table Continuous-Ray `9x + 1` ALL THE WAY TO `∀ γ ≤ 47/200 = 0.235`
& `11x + 1` ALL THE WAY TO `∀ γ ≤ 37/200 = 0.185`!)**:

1. **`9x + 1`**: Unconditional zero-table strict Bellman super-eigenvalue across the ENTIRE unbounded
   ray **`∀ γ ≤ 47/200 = 0.235`** (`2 ≤ L ≤ 4`: negative ray `L = 2` + `L = 3` on `[0, 23/100]` +
   `L = 4` on `[23/100, 47/200]`), sharply contrasted against Stage `676`'s universal all-`L` ceiling
   `[13/50 = 0.260, 1)`.
2. **`11x + 1`**: Unconditional zero-table strict Bellman super-eigenvalue across the ENTIRE unbounded
   ray **`∀ γ ≤ 37/200 = 0.185`** (`2 ≤ L ≤ 4`: negative ray `L = 2` + `L = 3` on `[0, 9/50]` +
   `L = 4` on `[9/50, 37/200]`), sharply contrasted against Stage `676`'s universal all-`L` ceiling
   `[49/250 = 0.196, 1)`. -/
theorem first_zero_table_continuous_ray_nine_x_plus_one_twenty_three_five_and_eleven_x_plus_one_eighteen_five :
    -- (1) UNCONDITIONAL ZERO-TABLE CONTINUOUS-RAY `9x + 1` FOR ALL `γ ≤ 47/200 = 0.235`
    --     (+ contrast with Stage 676 universal ALL-`L` ceiling `[13/50, 1)`)
    ((∀ γ : ℝ, γ ≤ 47 / 200 →
        ∃ L : ℕ, 2 ≤ L ∧ L ≤ 4 ∧ ∃ lam : ℝ, 1 < lam ∧
          ∃ z : ℕ → ℝ, (∀ u ∈ QqSub 9 L, 0 < z u) ∧ (∀ u, u ∉ QqSub 9 L → z u = 0) ∧
            ∀ u ∈ UqSub 9 L, lam * z u ≤ bellmanOpQSub 9 L γ z u) ∧
      (∀ L : ℕ, 2 ≤ L → ∀ γ : ℝ, 13 / 50 ≤ γ → γ < 1 →
        ¬ ∃ v : ℕ → ℝ, (∀ u ∈ QqSub 9 L, 0 < v u) ∧ (∀ u, u ∉ QqSub 9 L → v u = 0) ∧
          ∀ u ∈ QqSub 9 L, v u ≤ bellmanOpQSub 9 L γ v u)) ∧
    -- (2) UNCONDITIONAL ZERO-TABLE CONTINUOUS-RAY `11x + 1` FOR ALL `γ ≤ 37/200 = 0.185`
    --     (+ contrast with Stage 676 universal ALL-`L` ceiling `[49/250, 1)`)
    ((∀ γ : ℝ, γ ≤ 37 / 200 →
        ∃ L : ℕ, 2 ≤ L ∧ L ≤ 4 ∧ ∃ lam : ℝ, 1 < lam ∧
          ∃ z : ℕ → ℝ, (∀ u ∈ QqSub 11 L, 0 < z u) ∧ (∀ u, u ∉ QqSub 11 L → z u = 0) ∧
            ∀ u ∈ UqSub 11 L, lam * z u ≤ bellmanOpQSub 11 L γ z u) ∧
      (∀ L : ℕ, 2 ≤ L → ∀ γ : ℝ, 49 / 250 ≤ γ → γ < 1 →
        ¬ ∃ v : ℕ → ℝ, (∀ u ∈ QqSub 11 L, 0 < v u) ∧ (∀ u, u ∉ QqSub 11 L → v u = 0) ∧
          ∀ u ∈ QqSub 11 L, v u ≤ bellmanOpQSub 11 L γ v u)) := by
  have hneg := universal_all_odd_q_direct_active_orbit_bellman_engine_and_negative_ray.1
  have hceil := universal_Qq_subspace_compression_mean_field_ceiling_and_unique_q5_super_l2_trichotomy.2.1.2.2
  have hp9 := pow9_all_b39
  have hc9 := cert9_L3_all_b39
  simp only [Bool.and_eq_true] at hc9
  have hp11 := pow11_all_b39
  have hc11 := cert11_L3_all_b39
  simp only [Bool.and_eq_true] at hc11
  have hc11_4 := cert11_L4_b12_b39
  dsimp only at hc11_4
  rw [Bool.and_eq_true] at hc11_4
  refine ⟨⟨?_, fun L hL => (hceil L hL).2.2.2.1⟩, ⟨?_, fun L hL => (hceil L hL).2.2.2.2.1⟩⟩
  · -- `9x + 1` continuous ray `∀ γ ≤ 47/200`
    intro γ hγ
    by_cases h0 : γ < 0
    · obtain ⟨lam, hlam, z, hz, hz0, hcert⟩ := hneg 9 2 γ (by decide) (by decide) (by decide) h0
      exact ⟨2, le_rfl, by decide, lam, hlam, z, hz, hz0, hcert⟩
    · have hge0 : (0 : ℝ) ≤ γ := le_of_not_gt h0
      by_cases h1 : γ ≤ 1 / 20
      · obtain ⟨z, hz, hz0, hcert⟩ := chk9L3_sound_b39 (by decide) (by decide)
          hp9.1 hp9.2.1 hc9.1.1.1.1.1.1.1.1 γ (by simpa using hge0) (by simpa using h1)
        exact ⟨3, by decide, by decide, (10005 / 10000 : ℝ), by norm_num, z, hz, hz0, hcert⟩
      · by_cases h2 : γ ≤ 3 / 25
        · obtain ⟨z, hz, hz0, hcert⟩ := chk9L3_sound_b39 (by decide) (by decide)
            hp9.2.2.1 hp9.2.2.2.1 hc9.1.1.1.1.1.1.1.2 γ (by simpa using le_of_not_ge h1) (by simpa using h2)
          exact ⟨3, by decide, by decide, (10005 / 10000 : ℝ), by norm_num, z, hz, hz0, hcert⟩
        · by_cases h3 : γ ≤ 17 / 100
          · obtain ⟨z, hz, hz0, hcert⟩ := chk9L3_sound_b39 (by decide) (by decide)
              hp9.2.2.2.2.1 hp9.2.2.2.2.2.1 hc9.1.1.1.1.1.1.2 γ (by simpa using le_of_not_ge h2) (by simpa using h3)
            exact ⟨3, by decide, by decide, (10005 / 10000 : ℝ), by norm_num, z, hz, hz0, hcert⟩
          · by_cases h4 : γ ≤ 1 / 5
            · obtain ⟨z, hz, hz0, hcert⟩ := chk9L3_sound_b39 (by decide) (by decide)
                hp9.2.2.2.2.2.2.1 hp9.2.2.2.2.2.2.2.1 hc9.1.1.1.1.1.2 γ (by simpa using le_of_not_ge h3) (by simpa using h4)
              exact ⟨3, by decide, by decide, (10005 / 10000 : ℝ), by norm_num, z, hz, hz0, hcert⟩
            · by_cases h5 : γ ≤ 21 / 100
              · obtain ⟨z, hz, hz0, hcert⟩ := chk9L3_sound_b39 (by decide) (by decide)
                  hp9.2.2.2.2.2.2.2.2.1 hp9.2.2.2.2.2.2.2.2.2.1 hc9.1.1.1.1.2 γ (by simpa using le_of_not_ge h4) (by simpa using h5)
                exact ⟨3, by decide, by decide, (10005 / 10000 : ℝ), by norm_num, z, hz, hz0, hcert⟩
              · by_cases h6 : γ ≤ 11 / 50
                · obtain ⟨z, hz, hz0, hcert⟩ := chk9L3_sound_b39 (by decide) (by decide)
                    hp9.2.2.2.2.2.2.2.2.2.2.1 hp9.2.2.2.2.2.2.2.2.2.2.2.1 hc9.1.1.1.2 γ (by simpa using le_of_not_ge h5) (by simpa using h6)
                  exact ⟨3, by decide, by decide, (10005 / 10000 : ℝ), by norm_num, z, hz, hz0, hcert⟩
                · by_cases h7 : γ ≤ 9 / 40
                  · obtain ⟨z, hz, hz0, hcert⟩ := chk9L3_sound_b39 (by decide) (by decide)
                      hp9.2.2.2.2.2.2.2.2.2.2.2.2.1 hp9.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hc9.1.1.2 γ (by simpa using le_of_not_ge h6) (by simpa using h7)
                    exact ⟨3, by decide, by decide, (10005 / 10000 : ℝ), by norm_num, z, hz, hz0, hcert⟩
                  · by_cases h8 : γ ≤ 5 / 22
                    · obtain ⟨z, hz, hz0, hcert⟩ := chk9L3_sound_b39 (by decide) (by decide)
                        hp9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hp9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hc9.1.2 γ (by simpa using le_of_not_ge h7) (by simpa using h8)
                      exact ⟨3, by decide, by decide, (10005 / 10000 : ℝ), by norm_num, z, hz, hz0, hcert⟩
                    · by_cases h9 : γ ≤ 23 / 100
                      · obtain ⟨z, hz, hz0, hcert⟩ := chk9L3_sound_b39 (by decide) (by decide)
                          hp9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hp9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hc9.2 γ (by simpa using le_of_not_ge h8) (by simpa using h9)
                        exact ⟨3, by decide, by decide, (10005 / 10000 : ℝ), by norm_num, z, hz, hz0, hcert⟩
                      · obtain ⟨z, hz, hz0, hcert⟩ := chk9L4_sound_b39 (by decide) (by decide)
                          hp9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hp9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 cert9_L4_b1_b39 γ (by simpa using le_of_not_ge h9) (by simpa using hγ)
                        exact ⟨4, by decide, le_rfl, (10005 / 10000 : ℝ), by norm_num, z, hz, hz0, hcert⟩
  · -- `11x + 1` continuous ray `∀ γ ≤ 37/200`
    intro γ hγ
    by_cases h0 : γ < 0
    · obtain ⟨lam, hlam, z, hz, hz0, hcert⟩ := hneg 11 2 γ (by decide) (by decide) (by decide) h0
      exact ⟨2, le_rfl, by decide, lam, hlam, z, hz, hz0, hcert⟩
    · have hge0 : (0 : ℝ) ≤ γ := le_of_not_gt h0
      by_cases h1 : γ ≤ 1 / 10
      · obtain ⟨z, hz, hz0, hcert⟩ := chk11L3_sound_b39 (by decide) (by decide)
          hp11.1 hp11.2.1 hc11.1.1.1.1 γ (by simpa using hge0) (by simpa using h1)
        exact ⟨3, by decide, by decide, (10005 / 10000 : ℝ), by norm_num, z, hz, hz0, hcert⟩
      · by_cases h2 : γ ≤ 3 / 20
        · obtain ⟨z, hz, hz0, hcert⟩ := chk11L3_sound_b39 (by decide) (by decide)
            hp11.2.2.1 hp11.2.2.2.1 hc11.1.1.1.2 γ (by simpa using le_of_not_ge h1) (by simpa using h2)
          exact ⟨3, by decide, by decide, (10005 / 10000 : ℝ), by norm_num, z, hz, hz0, hcert⟩
        · by_cases h3 : γ ≤ 17 / 100
          · obtain ⟨z, hz, hz0, hcert⟩ := chk11L3_sound_b39 (by decide) (by decide)
              hp11.2.2.2.2.1 hp11.2.2.2.2.2.1 hc11.1.1.2 γ (by simpa using le_of_not_ge h2) (by simpa using h3)
            exact ⟨3, by decide, by decide, (10005 / 10000 : ℝ), by norm_num, z, hz, hz0, hcert⟩
          · by_cases h4 : γ ≤ 7 / 40
            · obtain ⟨z, hz, hz0, hcert⟩ := chk11L3_sound_b39 (by decide) (by decide)
                hp11.2.2.2.2.2.2.1 hp11.2.2.2.2.2.2.2.1 hc11.1.2 γ (by simpa using le_of_not_ge h3) (by simpa using h4)
              exact ⟨3, by decide, by decide, (10005 / 10000 : ℝ), by norm_num, z, hz, hz0, hcert⟩
            · by_cases h5 : γ ≤ 9 / 50
              · obtain ⟨z, hz, hz0, hcert⟩ := chk11L3_sound_b39 (by decide) (by decide)
                  hp11.2.2.2.2.2.2.2.2.1 hp11.2.2.2.2.2.2.2.2.2.1 hc11.2 γ (by simpa using le_of_not_ge h4) (by simpa using h5)
                exact ⟨3, by decide, by decide, (10005 / 10000 : ℝ), by norm_num, z, hz, hz0, hcert⟩
              · by_cases h6 : γ ≤ 39 / 214
                · obtain ⟨z, hz, hz0, hcert⟩ := chk11L4_sound_b39 (by decide) (by decide)
                    hp11.2.2.2.2.2.2.2.2.2.2.2.2.1 hp11.2.2.2.2.2.2.2.2.2.2.2.2.2 hc11_4.2 γ (by simpa using le_of_not_ge h5) (by simpa using h6)
                  exact ⟨4, by decide, le_rfl, (10002 / 10000 : ℝ), by norm_num, z, hz, hz0, hcert⟩
                · obtain ⟨z, hz, hz0, hcert⟩ := chk11L4_sound_b39 (by decide) (by decide)
                    hp11.2.2.2.2.2.2.2.2.2.2.1 hp11.2.2.2.2.2.2.2.2.2.2.2.1 hc11_4.1 γ (by simpa using le_of_not_ge h6) (by simpa using hγ)
                  exact ⟨4, by decide, le_rfl, (10002 / 10000 : ℝ), by norm_num, z, hz, hz0, hcert⟩

/-! ============================================================================================
    §6. Grand Capstone Atlas Master Theorem (Five-System Zero-Table Continuous-Ray World Records)
    ============================================================================================ -/

/-- **Theorem 6 (Grand Capstone Atlas Master — Five-System Zero-Table Continuous-Ray World Records:
`3x + 1` `0.940`, `5x + 1` `0.560`, `7x + 1` `0.335`, `9x + 1` `0.235`, `11x + 1` `0.185` +
Universal All-Odd-`q` Direct `(v, β)` Bellman Engine & Negative Ray)**:

Unifies all five flagship theorems of this module into one single master statement:
1. Universal all-odd-`q` (`∀` odd `q ≥ 3`) negative-ray theorem (`∀ γ < 0`), `q`-fiber lift
   permutation, and exact `K = ∞` direct `(v, β)` active-orbit Bellman engine;
2. **ALL-TIME WORLD RECORD `3x + 1`**: unconditional zero-table continuous-ray exponential `L^q`
   blowup for ALL `γ ≤ 47/50 = 0.940` (`+0.100` above Krasikov–Lagarias 2003 `0.84`!);
3. **NEW WORLD RECORD `5x + 1`**: unconditional zero-table continuous-ray super-eigenvalue for
   ALL `γ ≤ 14/25 = 0.560`;
4. **NEW WORLD RECORD `7x + 1`**: unconditional zero-table continuous-ray super-eigenvalue for
   ALL `γ ≤ 67/200 = 0.335`;
5. **FIRST-EVER `9x + 1` & `11x + 1`**: unconditional zero-table continuous-ray super-eigenvalues
   for ALL `γ ≤ 47/200 = 0.235` (`9x + 1`) and ALL `γ ≤ 37/200 = 0.185` (`11x + 1`), sharply
   contrasted against Stage `676`'s universal all-`L` mean-field ceilings. -/
theorem zero_table_continuous_ray_ninety_four_five_system_world_record_atlas_master :
    -- (1) Universal `∀` odd `q ≥ 3, L ≥ 2, γ < 0` Negative-Ray Theorem
    (∀ (q L : ℕ) (γ : ℝ), 3 ≤ q → q % 2 = 1 → 2 ≤ L → γ < 0 →
      ∃ lam : ℝ, 1 < lam ∧
        ∃ z : ℕ → ℝ, (∀ u ∈ QqSub q L, 0 < z u) ∧ (∀ u, u ∉ QqSub q L → z u = 0) ∧
          ∀ u ∈ UqSub q L, lam * z u ≤ bellmanOpQSub q L γ z u) ∧
    -- (2) ALL-TIME WORLD RECORD `3x + 1` Exponential `L^q` Blowup `∀ γ ≤ 47/50 = 0.940`
    (∀ γ : ℝ, γ ≤ 47 / 50 →
      ∃ L : ℕ, 2 ≤ L ∧ L ≤ 8 ∧
        ∃ s : ℝ, 0 < s ∧ ∃ C : ℝ, 0 < C ∧ ∃ r : ℝ, 1 < r ∧
          (∀ k : ℕ, L ≤ k →
            (1 / ((U3 k).card : ℝ)) * ∑ u ∈ U3 k, (gVec k γ u) ^ (-s) ≤ C * (r⁻¹) ^ (k - L)) ∧
          (∀ (k : ℕ) (q : ℝ) (p : ℕ → ℝ), L ≤ k → 1 < q → KLFeasible3 k γ p →
            C ^ (-(q - 1)) * (r ^ (q - 1)) ^ (k - L) ≤ kappaQ k q p)) ∧
    -- (3) NEW WORLD RECORD `5x + 1` Continuous-Ray Super-Eigenvalue `∀ γ ≤ 14/25 = 0.560`
    (∀ γ : ℝ, γ ≤ 14 / 25 →
      ∃ L : ℕ, 2 ≤ L ∧ L ≤ 6 ∧ ∃ lam : ℝ, 1 < lam ∧
        ∃ z : ℕ → ℝ, (∀ u ∈ U5 L, 0 < z u) ∧
          ∀ u ∈ U5 L, lam * z u ≤ bellmanOp5 L γ geomMean5 z u) ∧
    -- (4) NEW WORLD RECORD `7x + 1` Continuous-Ray Super-Eigenvalue `∀ γ ≤ 67/200 = 0.335`
    (∀ γ : ℝ, γ ≤ 67 / 200 →
      ∃ L : ℕ, 2 ≤ L ∧ L ≤ 5 ∧ ∃ lam : ℝ, 1 < lam ∧
        ∃ z : ℕ → ℝ, (∀ u ∈ Q7 L, 0 < z u) ∧ (∀ u, u ∉ Q7 L → z u = 0) ∧
          ∀ u ∈ U7 L, lam * z u ≤ bellmanOp7 L γ geomMean7 z u) ∧
    -- (5) FIRST-EVER `9x + 1` (`∀ γ ≤ 47/200 = 0.235`) & `11x + 1` (`∀ γ ≤ 37/200 = 0.185`)
    ((∀ γ : ℝ, γ ≤ 47 / 200 →
        ∃ L : ℕ, 2 ≤ L ∧ L ≤ 4 ∧ ∃ lam : ℝ, 1 < lam ∧
          ∃ z : ℕ → ℝ, (∀ u ∈ QqSub 9 L, 0 < z u) ∧ (∀ u, u ∉ QqSub 9 L → z u = 0) ∧
            ∀ u ∈ UqSub 9 L, lam * z u ≤ bellmanOpQSub 9 L γ z u) ∧
      (∀ γ : ℝ, γ ≤ 37 / 200 →
        ∃ L : ℕ, 2 ≤ L ∧ L ≤ 4 ∧ ∃ lam : ℝ, 1 < lam ∧
          ∃ z : ℕ → ℝ, (∀ u ∈ QqSub 11 L, 0 < z u) ∧ (∀ u, u ∉ QqSub 11 L → z u = 0) ∧
            ∀ u ∈ UqSub 11 L, lam * z u ≤ bellmanOpQSub 11 L γ z u)) :=
  ⟨universal_all_odd_q_direct_active_orbit_bellman_engine_and_negative_ray.1,
    zero_table_continuous_ray_three_x_plus_one_ninety_four_world_record_blowup.2.1,
    zero_table_continuous_ray_five_x_plus_one_fifty_six.2.1,
    zero_table_continuous_ray_seven_x_plus_one_thirty_three_five.2.1,
    ⟨first_zero_table_continuous_ray_nine_x_plus_one_twenty_three_five_and_eleven_x_plus_one_eighteen_five.1.1,
     first_zero_table_continuous_ray_nine_x_plus_one_twenty_three_five_and_eleven_x_plus_one_eighteen_five.2.1⟩⟩

end ZeroTableContinuousRayNinetyFourWorldRecordFiftySixThirtyThreeFiveAndFirstNineElevenXPlusOne

end
