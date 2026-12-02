module

public import Collatz.FiveAndSevenXOneTwoAndThreeCycles
public import Collatz.UnboundedFourToEightCyclesAndTwoHundredToThreeFiftyZeroPNT
public import Collatz.UnboundedNineToTwelveAndTwoHundredOddStepDirectZeroPNT
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Range
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Unbounded `C.K = 16..20`, Extended `C.K = 6, 7` Censuses, and High-Base Direct-Return (`ZERO` PNT)

Pure-`ℕ` kernel `decide` formalization extending Phase 19 (`b746911`) cleanly across three fronts
using **ZERO** Baker/Rhin/PNT/analytic hypotheses:
1. **§1 Extended Complete Unbounded `C.K = 6` (`[3..10,001]`, `10,000` Signs) & `C.K = 7` (`[3..5,001]`, `5,000` Signs) Censuses** (`[FL3] + [FM4]`):
   - Extends `unbounded_six_odd_step_3_to_501_complete` / `...axbMCycle_3_to_501` (`k = 2, 3, 6`) across `[503..10,001]`: ZERO primitive `6`-cycles in all `10,000` signs; every `C.K = 6` `AxbMCycle` collapses to `{1}`, `3-:{5,7}`, `5+:{1,3},{13,33,83},{17,43,27}`, or `181+:{27,611},{35,99}`.
   - Extends `unbounded_seven_odd_step_3_to_501_complete` / `...axbMCycle_3_to_501` across `[503..5,001]`: ONLY `3x - 1: {17, 25, 37, 55, 41, 61, 91}` across all `5,000` signs (`0` for `3x+1` or any `a ≥ 5`).
2. **§2 High-Base Exact Finite-Orbit Direct-Return (`gcd(x, a) == 1`) Extensions** (`[FL2] + [FM3]`):
   - `7x ± 1` (`1 ≤ C.K ≤ 500`): extending committed `[1..150]` across `[151..500]` (`7x+1` `B_max = 46,998` ONLY `{1}`; `7x-1` `B_max = 13,321` EMPTY) via verified 2-adic `mod 256` multi-step cascade (`checkMacTable` + `advanceBlocks`).
   - `[21, 23, 25, 27, 29]x ± 1` (`1 ≤ C.K ≤ 250`): ALL `10/10` sign-cases EMPTY (`B_max ≤ 35,913` at `23x - 1, k = 191`).
3. **§3 Unbounded `C.K = 16..20` Across `[5..31]` (`140` Sign-Cases Total, ZERO PNT)**:
   - Complete `SyrOddCycleAny a b k → False` AND `AxbMCycle` divisor characterizations for `C.K ∈ {16, 17, 18, 19, 20}` across all `28` signs `[5..31]`.
4. **§4 Master Capstone**: `unbounded_sixteen_to_twenty_and_high_base_direct_master`.
-/

@[expose] public section

namespace UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT

open FiveAndSevenXOneTwoAndThreeCycles
open UnboundedNineToTwelveAndTwoHundredOddStepDirectZeroPNT

section HighBaseMultiStepEngine


/-- Type-preserving `allTree` binary node recombination helper. -/
theorem allTree_succ_intro {p : ℕ → Bool} {d base : ℕ}
    (h1 : allTree p d base = true) (h2 : allTree p d (base + 2 ^ d) = true) :
    allTree p (d + 1) base = true := by
  unfold allTree; simp [h1, h2]

/-- Bounded 2-adic tail stripping (`strip2Tail (2^s * x) f = x` for `s ≤ f`, odd `x`). -/
def strip2Tail : ℕ → ℕ → ℕ
  | n, 0 => n
  | n, f + 1 => if n % 2 == 0 then strip2Tail (n / 2) f else n

theorem strip2Tail_pow_two_mul :
    ∀ s fuel x : ℕ, s ≤ fuel → x % 2 = 1 → strip2Tail (2 ^ s * x) fuel = x := by
  intro s; induction s with
  | zero =>
    intro fuel x _ hx; cases fuel with
    | zero => simp [strip2Tail]
    | succ f =>
      unfold strip2Tail; rw [pow_zero, one_mul]
      have hnot : ¬ (x % 2 = 0) := by omega
      simp [hnot]
  | succ s ih =>
    intro fuel x hsf hx; cases fuel with
    | zero => omega
    | succ f =>
      unfold strip2Tail
      have hmod : (2 ^ (s + 1) * x) % 2 = 0 := by
        rw [pow_succ', mul_assoc]; exact Nat.mul_mod_right 2 _
      have hdiv : (2 ^ (s + 1) * x) / 2 = 2 ^ s * x := by
        rw [pow_succ', mul_assoc]; exact Nat.mul_div_right _ (by decide)
      simp only [hmod, beq_self_eq_true, ↓reduceIte, hdiv]; exact ih f x (by omega) hx

/-- Inline `v = 1, 2` fast-path pure-`ℕ` Syracuse step. -/
@[inline] def syrStep2 (a : ℕ) (isPlus : Bool) (x : ℕ) : ℕ :=
  let y := if isPlus then a * x + 1 else a * x - 1
  if y % 4 == 2 then y / 2
  else
    let y2 := y / 4
    if y2 % 2 == 1 then y2
    else strip2Tail (y2 / 2) (a * x + 1)

theorem syrStep2_pow_two_mul {a x0 x1 v : ℕ} {isPlus : Bool}
    (hv1 : 1 ≤ v) (hx1_odd : x1 % 2 = 1)
    (hy : (if isPlus then a * x0 + 1 else a * x0 - 1) = 2 ^ v * x1)
    (hv : v ≤ a * x0 + 1) :
    syrStep2 a isPlus x0 = x1 := by
  unfold syrStep2; dsimp only; rw [hy]
  rcases v with _ | _ | _ | v
  · omega
  · have hm : (2 ^ 1 * x1) % 4 = 2 := by rw [pow_one]; omega
    simp only [hm, beq_self_eq_true, ↓reduceIte]; rw [pow_one]; exact Nat.mul_div_right x1 (by decide)
  · have hp : (2 : ℕ) ^ 2 = 4 := by decide
    have hm : (2 ^ 2 * x1) % 4 ≠ 2 := by rw [hp]; omega
    have hbeq : ((2 ^ 2 * x1) % 4 == 2) = false := beq_false_of_ne hm
    have hd : (2 ^ 2 * x1) / 4 = x1 := by rw [hp]; exact Nat.mul_div_right x1 (by decide)
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hd, hx1_odd, beq_self_eq_true]
  · have hp4 : 2 ^ (v + 3) = 4 * 2 ^ (v + 1) := by rw [pow_add]; ring
    have hm : (2 ^ (v + 3) * x1) % 4 ≠ 2 := by rw [hp4, mul_assoc]; omega
    have hbeq : ((2 ^ (v + 3) * x1) % 4 == 2) = false := beq_false_of_ne hm
    have hd4 : (2 ^ (v + 3) * x1) / 4 = 2 ^ (v + 1) * x1 := by
      rw [hp4, mul_assoc]; exact Nat.mul_div_right _ (by decide)
    have hp2 : 2 ^ (v + 1) = 2 * 2 ^ v := by rw [pow_succ']
    have hm2 : (2 ^ (v + 1) * x1) % 2 ≠ 1 := by rw [hp2, mul_assoc]; omega
    have hbeq2 : ((2 ^ (v + 1) * x1) % 2 == 1) = false := beq_false_of_ne hm2
    have hd2 : (2 ^ (v + 1) * x1) / 2 = 2 ^ v * x1 := by
      rw [hp2, mul_assoc]; exact Nat.mul_div_right _ (by decide)
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hd4, hbeq2, hd2]
    exact strip2Tail_pow_two_mul v (a * x0 + 1) x1 (by omega) hx1_odd

theorem syrOddCycleAny_step_syrStep2 {a k : ℕ} {b : ℤ} (_ha : 3 ≤ a) (hb : b = 1 ∨ b = -1)
    (c : SyrOddCycleAny a b k) (i : Fin k) :
    syrStep2 a (decide (b = 1)) (c.x i) = c.x (nextIdx c.hk i) := by
  have hcyc := c.hstep i; have hxpos : 1 ≤ c.x i := c.hx_pos i
  have hy_eq : (if decide (b = 1) then a * c.x i + 1 else a * c.x i - 1) =
      2 ^ c.v i * c.x (nextIdx c.hk i) := by
    rcases hb with rfl | rfl
    · simp only [decide_true, ↓reduceIte]
      have hz : ((a * c.x i + 1 : ℕ) : ℤ) = ((2 ^ c.v i * c.x (nextIdx c.hk i) : ℕ) : ℤ) := by
        push_cast; exact hcyc
      exact_mod_cast hz
    · have hdec : decide ((-1 : ℤ) = 1) = false := by decide
      simp only [hdec, Bool.false_eq_true, ↓reduceIte]
      have hge1 : 1 ≤ a * c.x i := by nlinarith
      have hz : ((a * c.x i - 1 : ℕ) : ℤ) = ((2 ^ c.v i * c.x (nextIdx c.hk i) : ℕ) : ℤ) := by
        have hsub : ((a * c.x i - 1 : ℕ) : ℤ) = (a : ℤ) * (c.x i : ℤ) + (-1 : ℤ) := by omega
        rw [hsub]; exact hcyc
      exact_mod_cast hz
  have hle : c.v i ≤ a * c.x i + 1 := by
    have hv_pow : c.v i < 2 ^ c.v i := Nat.lt_two_pow_self
    have hnext : 1 ≤ c.x (nextIdx c.hk i) := c.hx_pos _
    have hle1 : 2 ^ c.v i ≤ a * c.x i + 1 := by
      have hle0 : 2 ^ c.v i ≤ 2 ^ c.v i * c.x (nextIdx c.hk i) := Nat.le_mul_of_pos_right _ hnext
      rw [← hy_eq] at hle0; split_ifs at hle0 <;> omega
    omega
  exact syrStep2_pow_two_mul (c.hv_pos i) (c.hx_odd _) hy_eq hle

/-- Every element of a `SyrOddCycleAny a b k` is coprime to `a`. -/
theorem syrOddCycleAny_gcd_eq_one {a k : ℕ} {b : ℤ} (_ha : 3 ≤ a) (hb : b = 1 ∨ b = -1)
    (c : SyrOddCycleAny a b k) (i₀ : Fin k) : Nat.gcd (c.x i₀) a = 1 := by
  let j : Fin k := ⟨(i₀.1 + k - 1) % k, Nat.mod_lt _ c.hk⟩
  have hnext : nextIdx c.hk j = i₀ := by
    ext; dsimp [nextIdx, j]; have hi : i₀.1 < k := i₀.2; rw [Nat.mod_add_mod]
    have hsum : i₀.1 + k - 1 + 1 = i₀.1 + k := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  have hstep := c.hstep j; rw [hnext] at hstep
  have hdvd_x : Nat.gcd (c.x i₀) a ∣ c.x i₀ := Nat.gcd_dvd_left _ _
  have hdvd_a : Nat.gcd (c.x i₀) a ∣ a := Nat.gcd_dvd_right _ _
  have hdvd_1 : Nat.gcd (c.x i₀) a ∣ 1 := by
    have hxj : 1 ≤ c.x j := c.hx_pos j; have ha1 : 1 ≤ a := by omega
    have hax : 1 ≤ a * c.x j := by nlinarith
    rcases hb with rfl | rfl
    · have hnat : a * c.x j + 1 = 2 ^ c.v j * c.x i₀ := by exact_mod_cast hstep
      have hL : Nat.gcd (c.x i₀) a ∣ 2 ^ c.v j * c.x i₀ := dvd_mul_of_dvd_right hdvd_x _
      have hA : Nat.gcd (c.x i₀) a ∣ a * c.x j := dvd_mul_of_dvd_left hdvd_a _
      rw [← hnat] at hL; exact (Nat.dvd_add_right hA).mp hL
    · have hnat : a * c.x j - 1 = 2 ^ c.v j * c.x i₀ := by
        have hz : ((a * c.x j - 1 : ℕ) : ℤ) = (a : ℤ) * (c.x j : ℤ) + (-1 : ℤ) := by omega
        exact_mod_cast hz.trans hstep
      have hL : Nat.gcd (c.x i₀) a ∣ 2 ^ c.v j * c.x i₀ := dvd_mul_of_dvd_right hdvd_x _
      have hA : Nat.gcd (c.x i₀) a ∣ a * c.x j := dvd_mul_of_dvd_left hdvd_a _
      have hsum : a * c.x j = 2 ^ c.v j * c.x i₀ + 1 := by omega
      rw [hsum] at hA; exact (Nat.dvd_add_right hL).mp hA
  exact Nat.eq_one_of_dvd_one hdvd_1

/-- Strip common factors of `2` from affine multiplier `(c, d)`. -/
def stripCommon2 : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, c, d => (c, d)
  | fuel + 1, c, d =>
    if c % 2 == 0 && d % 2 == 0 then stripCommon2 fuel (c / 2) (d / 2)
    else (c, d)

theorem stripCommon2_spec :
    ∀ fuel c d : ℕ, ∃ v : ℕ,
      c = 2 ^ v * (stripCommon2 fuel c d).1 ∧
      d = 2 ^ v * (stripCommon2 fuel c d).2 := by
  intro fuel; induction fuel with
  | zero => intro c d; exact ⟨0, by simp [stripCommon2]⟩
  | succ f ih =>
    intro c d; unfold stripCommon2; split_ifs with h
    · obtain ⟨v, hv1, hv2⟩ := ih (c / 2) (d / 2)
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      have hmul : ∀ z b y : ℕ, z = 2 * b → b = 2 ^ v * y → z = 2 ^ (v + 1) * y :=
        fun _ _ _ h1 h2 => by rw [h1, h2, pow_succ']; ring
      exact ⟨v + 1, hmul _ _ _ (by omega) hv1, hmul _ _ _ (by omega) hv2⟩
    · exact ⟨0, by simp⟩

/-- Exact multi-step affine chain checker (`stp` steps mod `256`). -/
def affChainOk (a : ℕ) (isPlus : Bool) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, c, d, c_tgt, d_tgt => decide (c = c_tgt ∧ d = d_tgt ∧ 1 ≤ d ∧ c % 2 = 0 ∧ d % 2 = 1)
  | stp + 1, c, d, c_tgt, d_tgt =>
    if c % 2 == 0 && d % 2 == 1 && 1 ≤ d then
      let yd := if isPlus then a * d + 1 else a * d - 1
      let p := stripCommon2 64 (a * c) yd
      affChainOk a isPlus stp p.1 p.2 c_tgt d_tgt
    else false

private lemma affChainOk_head_prop {a : ℕ} {isPlus : Bool} :
    ∀ stp c d c_tgt d_tgt : ℕ,
      affChainOk a isPlus stp c d c_tgt d_tgt = true →
      c % 2 = 0 ∧ d % 2 = 1 ∧ 1 ≤ d := by
  intro stp; cases stp with
  | zero =>
    intro c d c_tgt d_tgt h; simp only [affChainOk, decide_eq_true_eq] at h
    exact ⟨h.2.2.2.1, h.2.2.2.2, h.2.2.1⟩
  | succ stp =>
    intro c d c_tgt d_tgt h; unfold affChainOk at h
    by_cases hc : (c % 2 == 0 && d % 2 == 1 && 1 ≤ d) = true
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc; exact ⟨hc.1.1, hc.1.2, hc.2⟩
    · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte] at h

theorem affChainOk_sound {a : ℕ} {isPlus : Bool} (ha : 3 ≤ a) (ha_odd : a % 2 = 1) :
    ∀ stp c d c_tgt d_tgt : ℕ,
      affChainOk a isPlus stp c d c_tgt d_tgt = true →
      ∀ q : ℕ, (syrStep2 a isPlus)^[stp] (c * q + d) = c_tgt * q + d_tgt := by
  intro stp; induction stp with
  | zero =>
    intro c d c_tgt d_tgt hok q; simp only [affChainOk, decide_eq_true_eq] at hok
    rcases hok with ⟨rfl, rfl, _⟩; rfl
  | succ stp ih =>
    intro c d c_tgt d_tgt hok q; unfold affChainOk at hok
    by_cases hcd : (c % 2 == 0 && d % 2 == 1 && 1 ≤ d) = true
    · simp only [hcd, ↓reduceIte] at hok
      have hcd' := hcd; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcd'
      rcases hcd' with ⟨⟨hc_ev, hd_odd⟩, hd1⟩
      let yd := if isPlus then a * d + 1 else a * d - 1
      obtain ⟨v, hv1, hv2⟩ := stripCommon2_spec 64 (a * c) yd
      rcases hsp : stripCommon2 64 (a * c) yd with ⟨p1, p2⟩
      rw [hsp] at hv1 hv2 hok; dsimp only at hv1 hv2 hok
      have hp_prop := affChainOk_head_prop stp p1 p2 c_tgt d_tgt hok
      have hxp_odd : (p1 * q + p2) % 2 = 1 := by
        rw [Nat.add_mod, Nat.mul_mod, hp_prop.1, hp_prop.2.1]; omega
      have hxp_pos : 1 ≤ p1 * q + p2 := by have := hp_prop.2.2; omega
      have had_odd : (a * d) % 2 = 1 := by rw [Nat.mul_mod, ha_odd, hd_odd]
      have hyd_even : yd % 2 = 0 := by
        dsimp [yd]; cases isPlus
        · have hge : 1 ≤ a * d := by nlinarith
          simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [↓reduceIte]; omega
      have hv1_pos : 1 ≤ v := by
        by_contra hv0; have hvz : v = 0 := by omega
        rw [hvz, pow_zero, one_mul] at hv2; rw [← hv2] at hp_prop; omega
      have hy_eq : (if isPlus then a * (c * q + d) + 1 else a * (c * q + d) - 1) =
          2 ^ v * (p1 * q + p2) := by
        have hmul : a * (c * q + d) = (a * c) * q + a * d := by ring
        have h1 : (if isPlus then a * (c * q + d) + 1 else a * (c * q + d) - 1) = (a * c) * q + yd := by
          dsimp [yd]; cases isPlus <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · have hge : 1 ≤ a * d := by nlinarith
            rw [hmul, Nat.add_sub_assoc hge]
          · rw [hmul]; ring
        rw [h1, hv1, hv2]; ring
      have hv_le : v ≤ a * (c * q + d) + 1 := by
        have hlt : v < 2 ^ v := Nat.lt_two_pow_self
        have hle2 : 2 ^ v ≤ 2 ^ v * (p1 * q + p2) := Nat.le_mul_of_pos_right _ hxp_pos
        rw [← hy_eq] at hle2; split_ifs at hle2 <;> omega
      have hstep1 : syrStep2 a isPlus (c * q + d) = p1 * q + p2 :=
        syrStep2_pow_two_mul hv1_pos hxp_odd hy_eq hv_le
      rw [Function.iterate_succ_apply, hstep1]; exact ih p1 p2 c_tgt d_tgt hok q
    · simp only [Bool.eq_false_iff.mpr hcd, Bool.false_eq_true, ↓reduceIte] at hok

/-- Validates every odd residue entry `1, 3, ..., 255` of a `mod 256` macro-step table. -/
def checkMacTable (a : ℕ) (isPlus : Bool) (macT : ℕ → ℕ × ℕ × ℕ) : Bool :=
  allTree (fun j =>
    let r := 2 * j + 1
    let p := macT r
    if p.1 == 0 then true
    else decide (1 ≤ p.1 ∧ p.1 ≤ 8) && affChainOk a isPlus p.1 256 r p.2.1 p.2.2) 7 0

theorem checkMacTable_sound {a : ℕ} {isPlus : Bool} {macT : ℕ → ℕ × ℕ × ℕ}
    (ha : 3 ≤ a) (ha_odd : a % 2 = 1) (hok : checkMacTable a isPlus macT = true)
    (cur : ℕ) (hcur_odd : cur % 2 = 1) (hpos : (macT (cur % 256)).1 ≠ 0) :
    let p := macT (cur % 256)
    1 ≤ p.1 ∧ p.1 ≤ 8 ∧ (syrStep2 a isPlus)^[p.1] cur = p.2.1 * (cur / 256) + p.2.2 := by
  have hmod_lt : cur % 256 < 256 := Nat.mod_lt cur (by decide)
  have hmod_odd : (cur % 256) % 2 = 1 := by omega
  let j := (cur % 256 - 1) / 2
  have hj : j < 2 ^ 7 := by omega
  have hleaf := allTree_sound _ 7 0 hok j hj
  have hreq : 2 * (0 + j) + 1 = cur % 256 := by omega
  dsimp only at hleaf; rw [hreq] at hleaf
  have hne : ((macT (cur % 256)).1 == 0) = false := beq_false_of_ne hpos
  simp only [hne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hleaf
  refine ⟨hleaf.1.1, hleaf.1.2, ?_⟩
  have haff := affChainOk_sound ha ha_odd _ _ _ _ _ hleaf.2 (cur / 256)
  have hdiv : 256 * (cur / 256) + cur % 256 = cur := Nat.div_add_mod cur 256
  rwa [hdiv] at haff

/-- Multi-step macro iterator using `match` destructuring (avoids repeated projection). -/
def fastN (a : ℕ) (isPlus : Bool) (macT : ℕ → ℕ × ℕ × ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, cur, rem => (cur, rem)
  | n + 1, cur, rem =>
    match macT (cur % 256) with
    | (0, _, _) => fastN a isPlus macT n (syrStep2 a isPlus cur) (rem - 1)
    | (stp, mult, add) => fastN a isPlus macT n (mult * (cur / 256) + add) (rem - stp)

/-- Single-step fallback iterator for short tails `rem < 8`. -/
def tailAdvance (a : ℕ) (isPlus : Bool) (cur : ℕ) : ℕ → ℕ
  | 0 => cur
  | rem + 1 => tailAdvance a isPlus (syrStep2 a isPlus cur) rem

/-- Binary cascade over `fastN 16/8/4/2/1` keeping kernel recursion depth shallow (`blocks = 32` covers `k ≤ 512`). -/
def advanceBlocks (a : ℕ) (isPlus : Bool) (macT : ℕ → ℕ × ℕ × ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, cur, rem => tailAdvance a isPlus cur rem
  | b + 1, cur, rem =>
    if Nat.ble 128 rem then
      match fastN a isPlus macT 16 cur rem with | (c, r) => advanceBlocks a isPlus macT b c r
    else if Nat.ble 64 rem then
      match fastN a isPlus macT 8 cur rem with | (c, r) => advanceBlocks a isPlus macT b c r
    else if Nat.ble 32 rem then
      match fastN a isPlus macT 4 cur rem with | (c, r) => advanceBlocks a isPlus macT b c r
    else if Nat.ble 16 rem then
      match fastN a isPlus macT 2 cur rem with | (c, r) => advanceBlocks a isPlus macT b c r
    else if Nat.ble 8 rem then
      match fastN a isPlus macT 1 cur rem with | (c, r) => advanceBlocks a isPlus macT b c r
    else tailAdvance a isPlus cur rem

theorem fastN_spec {a k : ℕ} {b : ℤ} {macT : ℕ → ℕ × ℕ × ℕ}
    (ha : 3 ≤ a) (ha_odd : a % 2 = 1) (hb : b = 1 ∨ b = -1)
    (htab : checkMacTable a (decide (b = 1)) macT = true)
    (c : SyrOddCycleAny a b k) :
    ∀ n step rem : ℕ, 8 * n ≤ rem →
      let cur := (syrStep2 a (decide (b = 1)))^[step] (c.x ⟨0, c.hk⟩)
      let res := fastN a (decide (b = 1)) macT n cur rem
      res.2 ≤ rem ∧ res.1 = (syrStep2 a (decide (b = 1)))^[step + (rem - res.2)] (c.x ⟨0, c.hk⟩) := by
  intro n
  have horb_odd : ∀ r : ℕ, ((syrStep2 a (decide (b = 1)))^[r] (c.x ⟨0, c.hk⟩)) % 2 = 1 := by
    intro r
    have heq : (syrStep2 a (decide (b = 1)))^[r] (c.x ⟨0, c.hk⟩) = c.x ⟨r % k, Nat.mod_lt _ c.hk⟩ := by
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Function.iterate_succ_apply', ih]
        have hs := syrOddCycleAny_step_syrStep2 ha hb c ⟨r % k, Nat.mod_lt _ c.hk⟩
        have hnx : nextIdx c.hk ⟨r % k, Nat.mod_lt _ c.hk⟩ = ⟨(r + 1) % k, Nat.mod_lt _ c.hk⟩ := by
          ext; exact Nat.mod_add_mod r k 1
        rwa [hnx] at hs
    rw [heq]; exact c.hx_odd _
  induction n with
  | zero => intro step rem _; simp [fastN]
  | succ n ih =>
    intro step rem h8 cur
    rcases hm : macT (cur % 256) with ⟨stp, mult, add⟩
    cases stp with
    | zero =>
      have hbody : fastN a (decide (b = 1)) macT (n + 1) cur rem =
          fastN a (decide (b = 1)) macT n (syrStep2 a (decide (b = 1)) cur) (rem - 1) := by
        conv_lhs => unfold fastN
        rw [hm]; exact rfl
      rw [hbody]
      have hnxt : syrStep2 a (decide (b = 1)) cur = (syrStep2 a (decide (b = 1)))^[step + 1] (c.x ⟨0, c.hk⟩) :=
        (Function.iterate_succ_apply' _ _ _).symm
      rw [hnxt]
      have ih' := ih (step + 1) (rem - 1) (by omega)
      refine ⟨by have h1 := ih'.1; omega, ?_⟩; rw [ih'.2]; congr 1; have h1 := ih'.1; omega
    | succ stp' =>
      have hbody : fastN a (decide (b = 1)) macT (n + 1) cur rem =
          fastN a (decide (b = 1)) macT n (mult * (cur / 256) + add) (rem - (stp' + 1)) := by
        conv_lhs => unfold fastN
        rw [hm]; exact rfl
      rw [hbody]
      have hne : (macT (cur % 256)).1 ≠ 0 := by rw [hm]; omega
      obtain ⟨hp1, hp8, hiter⟩ := checkMacTable_sound ha ha_odd htab cur (horb_odd step) hne
      rw [hm] at hp1 hp8 hiter; dsimp only at hp1 hp8 hiter
      have hnxt : mult * (cur / 256) + add =
          (syrStep2 a (decide (b = 1)))^[step + (stp' + 1)] (c.x ⟨0, c.hk⟩) := by
        rw [← hiter]
        calc (syrStep2 a (decide (b = 1)))^[stp' + 1] ((syrStep2 a (decide (b = 1)))^[step] (c.x ⟨0, c.hk⟩))
            = (syrStep2 a (decide (b = 1)))^[stp' + 1 + step] (c.x ⟨0, c.hk⟩) :=
                (Function.iterate_add_apply _ _ _ _).symm
          _ = (syrStep2 a (decide (b = 1)))^[step + (stp' + 1)] (c.x ⟨0, c.hk⟩) := by rw [add_comm]
      rw [hnxt]
      have h8' : 8 * n ≤ rem - (stp' + 1) := by omega
      have ih' := ih (step + (stp' + 1)) (rem - (stp' + 1)) h8'
      have hrem1 := ih'.1
      refine ⟨le_trans hrem1 (Nat.sub_le _ _), ?_⟩
      rw [ih'.2]; congr 1; omega

theorem advanceBlocks_spec {a k : ℕ} {b : ℤ} {macT : ℕ → ℕ × ℕ × ℕ}
    (ha : 3 ≤ a) (ha_odd : a % 2 = 1) (hb : b = 1 ∨ b = -1)
    (htab : checkMacTable a (decide (b = 1)) macT = true)
    (c : SyrOddCycleAny a b k) :
    ∀ blocks step rem : ℕ,
      advanceBlocks a (decide (b = 1)) macT blocks ((syrStep2 a (decide (b = 1)))^[step] (c.x ⟨0, c.hk⟩)) rem =
        (syrStep2 a (decide (b = 1)))^[step + rem] (c.x ⟨0, c.hk⟩) := by
  have htail : ∀ rem cur : ℕ, tailAdvance a (decide (b = 1)) cur rem = (syrStep2 a (decide (b = 1)))^[rem] cur := by
    intro rem; induction rem with
    | zero => intro cur; simp [tailAdvance]
    | succ rem ih => intro cur; unfold tailAdvance; rw [ih, ← Function.iterate_succ_apply]
  have htail2 : ∀ rem step' : ℕ,
      tailAdvance a (decide (b = 1)) ((syrStep2 a (decide (b = 1)))^[step'] (c.x ⟨0, c.hk⟩)) rem =
        (syrStep2 a (decide (b = 1)))^[step' + rem] (c.x ⟨0, c.hk⟩) := by
    intro rem step'; rw [htail, ← Function.iterate_add_apply]; congr 1; omega
  intro blocks; induction blocks with
  | zero => intro step rem; exact htail2 rem step
  | succ blocks ih =>
    intro step rem; unfold advanceBlocks
    by_cases h128 : Nat.ble 128 rem = true
    · simp only [h128, ↓reduceIte]
      have hres := fastN_spec ha ha_odd hb htab c 16 step rem (by have := Nat.le_of_ble_eq_true h128; omega)
      rcases hfn : fastN a (decide (b = 1)) macT 16 ((syrStep2 a (decide (b = 1)))^[step] (c.x ⟨0, c.hk⟩)) rem with ⟨c1, r1⟩
      dsimp only at hres; rw [hfn] at hres; dsimp only at hres ⊢
      rw [hres.2, ih]; congr 1; have := hres.1; omega
    · have h128f : Nat.ble 128 rem = false := Bool.eq_false_iff.mpr h128
      by_cases h64 : Nat.ble 64 rem = true
      · simp only [h128f, Bool.false_eq_true, ↓reduceIte, h64]
        have hres := fastN_spec ha ha_odd hb htab c 8 step rem (by have := Nat.le_of_ble_eq_true h64; omega)
        rcases hfn : fastN a (decide (b = 1)) macT 8 ((syrStep2 a (decide (b = 1)))^[step] (c.x ⟨0, c.hk⟩)) rem with ⟨c1, r1⟩
        dsimp only at hres; rw [hfn] at hres; dsimp only at hres ⊢
        rw [hres.2, ih]; congr 1; have := hres.1; omega
      · have h64f : Nat.ble 64 rem = false := Bool.eq_false_iff.mpr h64
        by_cases h32 : Nat.ble 32 rem = true
        · simp only [h128f, h64f, Bool.false_eq_true, ↓reduceIte, h32]
          have hres := fastN_spec ha ha_odd hb htab c 4 step rem (by have := Nat.le_of_ble_eq_true h32; omega)
          rcases hfn : fastN a (decide (b = 1)) macT 4 ((syrStep2 a (decide (b = 1)))^[step] (c.x ⟨0, c.hk⟩)) rem with ⟨c1, r1⟩
          dsimp only at hres; rw [hfn] at hres; dsimp only at hres ⊢
          rw [hres.2, ih]; congr 1; have := hres.1; omega
        · have h32f : Nat.ble 32 rem = false := Bool.eq_false_iff.mpr h32
          by_cases h16 : Nat.ble 16 rem = true
          · simp only [h128f, h64f, h32f, Bool.false_eq_true, ↓reduceIte, h16]
            have hres := fastN_spec ha ha_odd hb htab c 2 step rem (by have := Nat.le_of_ble_eq_true h16; omega)
            rcases hfn : fastN a (decide (b = 1)) macT 2 ((syrStep2 a (decide (b = 1)))^[step] (c.x ⟨0, c.hk⟩)) rem with ⟨c1, r1⟩
            dsimp only at hres; rw [hfn] at hres; dsimp only at hres ⊢
            rw [hres.2, ih]; congr 1; have := hres.1; omega
          · have h16f : Nat.ble 16 rem = false := Bool.eq_false_iff.mpr h16
            by_cases h8 : Nat.ble 8 rem = true
            · simp only [h128f, h64f, h32f, h16f, Bool.false_eq_true, ↓reduceIte, h8]
              have hres := fastN_spec ha ha_odd hb htab c 1 step rem (by have := Nat.le_of_ble_eq_true h8; omega)
              rcases hfn : fastN a (decide (b = 1)) macT 1 ((syrStep2 a (decide (b = 1)))^[step] (c.x ⟨0, c.hk⟩)) rem with ⟨c1, r1⟩
              dsimp only at hres; rw [hfn] at hres; dsimp only at hres ⊢
              rw [hres.2, ih]; congr 1; have := hres.1; omega
            · have h8f : Nat.ble 8 rem = false := Bool.eq_false_iff.mpr h8
              simp only [h128f, h64f, h32f, h16f, h8f, Bool.false_eq_true, ↓reduceIte]; exact htail2 rem step

/-- Repeated-squaring `a ^ k` bounded by `2 ^ fuel` without exceeding literal threshold `256`. -/
def fastPowR (a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 1
  | fuel + 1, k =>
    let half := fastPowR a fuel (k / 2)
    if k % 2 = 0 then half * half else a * (half * half)

theorem fastPowR_eq (a : ℕ) : ∀ fuel k : ℕ, k < 2 ^ fuel → fastPowR a fuel k = a ^ k := by
  intro fuel; induction fuel with
  | zero =>
    intro k hk; have : k = 0 := by omega
    subst this; simp [fastPowR]
  | succ fuel ih =>
    intro k hk; cases k with
    | zero => simp [fastPowR]
    | succ k' =>
      simp only [fastPowR]
      have hhalf : (k' + 1) / 2 < 2 ^ fuel := by
        have hp : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
        omega
      rw [ih ((k' + 1) / 2) hhalf]; split_ifs with hev
      · have hmul : (k' + 1) / 2 + (k' + 1) / 2 = k' + 1 := by omega
        rw [← pow_add, hmul]
      · have hmul : (k' + 1) / 2 + (k' + 1) / 2 + 1 = k' + 1 := by omega
        calc a * (a ^ ((k' + 1) / 2) * a ^ ((k' + 1) / 2))
            = a ^ 1 * a ^ ((k' + 1) / 2 + (k' + 1) / 2) := by rw [pow_one, ← pow_add]
          _ = a ^ ((k' + 1) / 2 + (k' + 1) / 2 + 1) := by rw [← pow_add]; congr 1; omega
          _ = a ^ (k' + 1) := by rw [hmul]

def pow2Step (n K p2 step pStep : ℕ) : ℕ × ℕ :=
  let pNext := p2 * pStep
  if Nat.ble pNext n then (K + step, pNext) else (K, p2)

private lemma pow2Step_spec {n K step : ℕ} (hle : 2 ^ K ≤ n) (hlt : n < 2 ^ (K + 2 * step)) :
    let res := pow2Step n K (2 ^ K) step (2 ^ step)
    res.2 = 2 ^ res.1 ∧ res.2 ≤ n ∧ n < res.2 * 2 ^ step := by
  unfold pow2Step; dsimp only
  have hmul : 2 ^ K * 2 ^ step = 2 ^ (K + step) := (pow_add 2 K step).symm
  split_ifs with h
  · have hle' := Nat.le_of_ble_eq_true h
    have hmul2 : 2 ^ (K + 2 * step) = 2 ^ (K + step) * 2 ^ step := by
      rw [← pow_add]; congr 1; omega
    refine ⟨hmul, hle', ?_⟩
    rw [hmul, ← hmul2]; exact hlt
  · have hlt' : n < 2 ^ K * 2 ^ step := by
      by_contra hge
      exact h (Nat.ble_eq_true_of_le (by omega : 2 ^ K * 2 ^ step ≤ n))
    exact ⟨rfl, hle, hlt'⟩

def pow2PairsAux : ℕ → ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, _, _, acc => acc
  | d + 1, step, p, acc => pow2PairsAux d (2 * step) (p * p) ((step, p) :: acc)

def pow2Loop (n K p2 : ℕ) : List (ℕ × ℕ) → ℕ × ℕ
  | [] => (K + 1, 2 * p2)
  | (step, pStep) :: rest =>
    let r := pow2Step n K p2 step pStep
    pow2Loop n r.1 r.2 rest

def ceilLog2Fast2048 (n : ℕ) : ℕ × ℕ :=
  pow2Loop n 0 1 (pow2PairsAux 11 1 2 [])

private def ValidPowChain : ℕ → List (ℕ × ℕ) → Prop
  | top, [] => top = 1
  | top, (s, q) :: rest => q = 2 ^ s ∧ top = 2 * s ∧ ValidPowChain s rest

private lemma pow2PairsAux_valid : ∀ d step p acc,
    p = 2 ^ step → ValidPowChain step acc →
    ValidPowChain (2 ^ d * step) (pow2PairsAux d step p acc) := by
  intro d; induction d with
  | zero => intro step p acc _ hacc; simpa [pow2PairsAux] using hacc
  | succ d ih =>
    intro step p acc hp hacc
    unfold pow2PairsAux
    have hmul : p * p = 2 ^ (2 * step) := by rw [hp, ← pow_add]; congr 1; omega
    have hchain : ValidPowChain (2 * step) ((step, p) :: acc) := ⟨hp, rfl, hacc⟩
    have hres := ih (2 * step) (p * p) ((step, p) :: acc) hmul hchain
    rwa [show 2 ^ d * (2 * step) = 2 ^ (d + 1) * step by rw [pow_succ']; ring] at hres

private lemma pow2Loop_spec (n : ℕ) : ∀ (ps : List (ℕ × ℕ)) (top K : ℕ),
    ValidPowChain top ps → 2 ^ K ≤ n → n < 2 ^ (K + top) →
    let res := pow2Loop n K (2 ^ K) ps
    res.2 = 2 ^ res.1 ∧ n < res.2 ∧ res.2 / 2 ≤ n ∧ 1 ≤ res.1 := by
  intro ps; induction ps with
  | nil =>
    intro top K hval hle hlt
    change top = 1 at hval; subst hval
    unfold pow2Loop; dsimp only
    refine ⟨(pow_succ' 2 K).symm, ?_, ?_, by omega⟩
    · rwa [← pow_succ']
    · rw [Nat.mul_div_right _ (by decide)]; exact hle
  | cons sq rest ih =>
    rcases sq with ⟨s, q⟩
    intro top K hval hle hlt
    rcases hval with ⟨rfl, rfl, hrest⟩
    unfold pow2Loop; dsimp only
    have hstep := pow2Step_spec hle hlt
    rcases hp : pow2Step n K (2 ^ K) s (2 ^ s) with ⟨K', p'⟩
    rw [hp] at hstep; dsimp only at hstep ⊢
    obtain ⟨hp', hle', hlt'⟩ := hstep
    rw [hp']
    have hle2 : 2 ^ K' ≤ n := by rwa [← hp']
    have hlt2 : n < 2 ^ (K' + s) := by
      have hmul : 2 ^ K' * 2 ^ s = 2 ^ (K' + s) := (pow_add 2 K' s).symm
      rwa [← hmul, ← hp']
    exact ih s K' hrest hle2 hlt2

theorem ceilLog2Fast2048_spec {n : ℕ} (hn1 : 1 ≤ n)
    (hn2048 : n < (((2 ^ 256) ^ 2) ^ 2) ^ 2) :
    let res := ceilLog2Fast2048 n
    res.2 = 2 ^ res.1 ∧ n < res.2 ∧ res.2 / 2 ≤ n ∧ 1 ≤ res.1 := by
  have h0 : 2 ^ 0 ≤ n := by simpa using hn1
  have h2048 : n < 2 ^ (0 + 2 ^ 11 * 1) := by
    have hpow : (((2 ^ 256) ^ 2) ^ 2) ^ 2 = 2 ^ (0 + 2 ^ 11 * 1) := by
      repeat rw [← pow_mul]
      congr 1
    rwa [← hpow]
  have hchain := pow2PairsAux_valid 11 1 2 [] rfl rfl
  unfold ceilLog2Fast2048
  exact pow2Loop_spec n (pow2PairsAux 11 1 2 []) (2 ^ 11 * 1) 0 hchain h0 h2048

private lemma xSeqAny_step' {a k : ℕ} {b : ℤ} (c : SyrOddCycleAny a b k) (r : ℕ) :
    (a : ℤ) * (xSeqAny c r : ℤ) + b = ((2 ^ vSeqAny c r * xSeqAny c (r + 1) : ℕ) : ℤ) := by
  let idx : Fin k := ⟨r % k, Nat.mod_lt _ c.hk⟩
  have hnext : nextIdx c.hk idx = ⟨(r + 1) % k, Nat.mod_lt _ c.hk⟩ := by
    ext; exact Nat.mod_add_mod r k 1
  have h := c.hstep idx; dsimp [xSeqAny, vSeqAny] at *; rwa [hnext] at h

private lemma xSeqAny_plus_lower' {a k : ℕ} (ha : 1 ≤ a) (c : SyrOddCycleAny a 1 k) :
    ∀ r : ℕ, 1 ≤ r → a ^ r * xSeqAny c 0 < 2 ^ sSumAny c r * xSeqAny c r := by
  intro r hr; induction r with
  | zero => omega
  | succ r ih =>
    have hs : sSumAny c (r + 1) = sSumAny c r + vSeqAny c r := Finset.sum_range_succ _ _
    have hstep_nat : a * xSeqAny c r + 1 = 2 ^ vSeqAny c r * xSeqAny c (r + 1) := by
      exact_mod_cast xSeqAny_step' c r
    rcases eq_or_lt_of_le (Nat.zero_le r) with h0 | hr1
    · obtain rfl : r = 0 := h0.symm
      simp only [sSumAny, Finset.range_one, Finset.sum_singleton, zero_add, pow_one] at hstep_nat ⊢; omega
    · have ih' := ih hr1
      calc a ^ (r + 1) * xSeqAny c 0 = a * (a ^ r * xSeqAny c 0) := by rw [pow_succ']; ring
        _ < a * (2 ^ sSumAny c r * xSeqAny c r) := Nat.mul_lt_mul_of_pos_left ih' ha
        _ = 2 ^ sSumAny c r * (a * xSeqAny c r) := by ring
        _ < 2 ^ sSumAny c r * (a * xSeqAny c r + 1) :=
          Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (pow_pos (by decide) _)
        _ = 2 ^ sSumAny c r * (2 ^ vSeqAny c r * xSeqAny c (r + 1)) := by rw [hstep_nat]
        _ = 2 ^ sSumAny c (r + 1) * xSeqAny c (r + 1) := by rw [hs, pow_add]; ring

private lemma xSeqAny_plus_upper' {a k B : ℕ} (c : SyrOddCycleAny a 1 k) (hB : ∀ i, B ≤ c.x i) :
    ∀ r : ℕ, 2 ^ sSumAny c r * B ^ r * xSeqAny c r ≤ (a * B + 1) ^ r * xSeqAny c 0 := by
  intro r; induction r with
  | zero => simp [sSumAny]
  | succ r ih =>
    have hs : sSumAny c (r + 1) = sSumAny c r + vSeqAny c r := Finset.sum_range_succ _ _
    have hstep_nat : a * xSeqAny c r + 1 = 2 ^ vSeqAny c r * xSeqAny c (r + 1) := by
      exact_mod_cast xSeqAny_step' c r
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

private lemma xSeqAny_minus_upper' {a k : ℕ} (ha : 1 ≤ a) (c : SyrOddCycleAny a (-1) k) :
    ∀ r : ℕ, 1 ≤ r → 2 ^ sSumAny c r * xSeqAny c r < a ^ r * xSeqAny c 0 := by
  intro r hr; induction r with
  | zero => omega
  | succ r ih =>
    have hs : sSumAny c (r + 1) = sSumAny c r + vSeqAny c r := Finset.sum_range_succ _ _
    have hxpos : 1 ≤ xSeqAny c r := c.hx_pos _
    have hax1 : 1 ≤ a * xSeqAny c r := by nlinarith
    have hstep_nat : a * xSeqAny c r - 1 = 2 ^ vSeqAny c r * xSeqAny c (r + 1) := by
      have hz : ((a * xSeqAny c r - 1 : ℕ) : ℤ) = (a : ℤ) * (xSeqAny c r : ℤ) + (-1 : ℤ) := by omega
      exact_mod_cast hz.trans (xSeqAny_step' c r)
    rcases eq_or_lt_of_le (Nat.zero_le r) with h0 | hr1
    · obtain rfl : r = 0 := h0.symm
      simp only [sSumAny, Finset.range_one, Finset.sum_singleton, zero_add, pow_one] at hstep_nat ⊢; omega
    · have ih' := ih hr1
      calc 2 ^ sSumAny c (r + 1) * xSeqAny c (r + 1)
          = 2 ^ sSumAny c r * (2 ^ vSeqAny c r * xSeqAny c (r + 1)) := by rw [hs, pow_add]; ring
        _ = 2 ^ sSumAny c r * (a * xSeqAny c r - 1) := by rw [hstep_nat]
        _ < 2 ^ sSumAny c r * (a * xSeqAny c r) := Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos (by decide) _)
        _ = a * (2 ^ sSumAny c r * xSeqAny c r) := by ring
        _ < a * (a ^ r * xSeqAny c 0) := Nat.mul_lt_mul_of_pos_left ih' ha
        _ = a ^ (r + 1) * xSeqAny c 0 := by rw [pow_succ']; ring

private lemma xSeqAny_minus_lower' {a k B : ℕ} (ha : 1 ≤ a) (hB : 1 ≤ B) (c : SyrOddCycleAny a (-1) k)
    (hge : ∀ i, B ≤ c.x i) :
    ∀ r : ℕ, (a * B - 1) ^ r * xSeqAny c 0 ≤ 2 ^ sSumAny c r * B ^ r * xSeqAny c r := by
  intro r; induction r with
  | zero => simp [sSumAny]
  | succ r ih =>
    have hs : sSumAny c (r + 1) = sSumAny c r + vSeqAny c r := Finset.sum_range_succ _ _
    have hxpos : 1 ≤ xSeqAny c r := c.hx_pos _
    have hax1 : 1 ≤ a * xSeqAny c r := by nlinarith
    have hstep_nat : a * xSeqAny c r - 1 = 2 ^ vSeqAny c r * xSeqAny c (r + 1) := by
      have hz : ((a * xSeqAny c r - 1 : ℕ) : ℤ) = (a : ℤ) * (xSeqAny c r : ℤ) + (-1 : ℤ) := by omega
      exact_mod_cast hz.trans (xSeqAny_step' c r)
    have hBr : B ≤ xSeqAny c r := hge _
    have haB1 : 1 ≤ a * B := by nlinarith
    have hlin : (a * B - 1) * xSeqAny c r ≤ B * (2 ^ vSeqAny c r * xSeqAny c (r + 1)) := by
      rw [← hstep_nat]; zify [haB1, hax1]; nlinarith
    calc (a * B - 1) ^ (r + 1) * xSeqAny c 0
        = (a * B - 1) * ((a * B - 1) ^ r * xSeqAny c 0) := by rw [pow_succ']; ring
      _ ≤ (a * B - 1) * (2 ^ sSumAny c r * B ^ r * xSeqAny c r) := by gcongr
      _ = 2 ^ sSumAny c r * B ^ r * ((a * B - 1) * xSeqAny c r) := by ring
      _ ≤ 2 ^ sSumAny c r * B ^ r * (B * (2 ^ vSeqAny c r * xSeqAny c (r + 1))) := by gcongr
      _ = 2 ^ sSumAny c (r + 1) * B ^ (r + 1) * xSeqAny c (r + 1) := by rw [hs, pow_add, pow_succ']; ring

/-- Exact cycle minimum upper-bound verifier up to `2^{2048}` (`k < 1024`). -/
def checkBmin2048 (a : ℕ) (isPlus : Bool) (B k : ℕ) : Bool :=
  let pa := fastPowR a 10 k
  let cl := ceilLog2Fast2048 pa
  let Bk := fastPowR B 10 k
  if isPlus then decide (fastPowR (a * B + 1) 10 k < cl.2 * Bk)
  else decide (cl.2 / 2 * Bk < fastPowR (a * B - 1) 10 k)

theorem syrOddCycleAny_min_lt_2048 {a B k : ℕ} {b : ℤ}
    (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1) (hB : 1 ≤ B) (hk1 : 1 ≤ k)
    (hk10 : k < 2 ^ 10) (hpa : a ^ k < (((2 ^ 256) ^ 2) ^ 2) ^ 2)
    (hchk : checkBmin2048 a (decide (b = 1)) B k = true)
    (c : SyrOddCycleAny a b k) : ∃ i₀ : Fin k, c.x i₀ < B := by
  by_contra hnone
  have hge : ∀ i : Fin k, B ≤ c.x i := fun i => by by_contra hc; exact hnone ⟨i, by omega⟩
  have ha1 : 1 ≤ a := by omega
  have hpa1 : 1 ≤ a ^ k := Nat.one_le_pow k a ha1
  have hfast : fastPowR a 10 k = a ^ k := fastPowR_eq a 10 k hk10
  have hBpow : fastPowR B 10 k = B ^ k := fastPowR_eq B 10 k hk10
  have hP : fastPowR (a * B + 1) 10 k = (a * B + 1) ^ k := fastPowR_eq (a * B + 1) 10 k hk10
  have hM : fastPowR (a * B - 1) 10 k = (a * B - 1) ^ k := fastPowR_eq (a * B - 1) 10 k hk10
  have hf := ceilLog2Fast2048_spec hpa1 hpa
  have hxk : xSeqAny c k = xSeqAny c 0 := by dsimp [xSeqAny]; congr 1; ext; exact Nat.mod_self k
  have hx0_pos : 1 ≤ xSeqAny c 0 := c.hx_pos _
  let S := sSumAny c k
  unfold checkBmin2048 at hchk; dsimp only at hchk
  rw [hfast, hBpow, hP, hM] at hchk
  rcases hb with rfl | rfl
  · simp only [decide_true, ↓reduceIte, decide_eq_true_eq] at hchk
    have hlow := xSeqAny_plus_lower' ha1 c k hk1
    have hup := xSeqAny_plus_upper' c hge k
    rw [hxk] at hlow hup
    have haS : a ^ k < 2 ^ S := Nat.lt_of_mul_lt_mul_right hlow
    have hB_le : 2 ^ S * B ^ k ≤ (a * B + 1) ^ k := Nat.le_of_mul_le_mul_right hup hx0_pos
    have hK_le_S : (ceilLog2Fast2048 (a ^ k)).1 ≤ S := by
      by_contra hlt_SK
      have hS_le : S ≤ (ceilLog2Fast2048 (a ^ k)).1 - 1 := by omega
      have hpow_le : 2 ^ S ≤ 2 ^ ((ceilLog2Fast2048 (a ^ k)).1 - 1) := Nat.pow_le_pow_right (by decide) hS_le
      have hdiv_eq : (ceilLog2Fast2048 (a ^ k)).2 / 2 = 2 ^ ((ceilLog2Fast2048 (a ^ k)).1 - 1) := by
        obtain ⟨K', hK'⟩ : ∃ K', (ceilLog2Fast2048 (a ^ k)).1 = K' + 1 := ⟨(ceilLog2Fast2048 (a ^ k)).1 - 1, by omega⟩
        rw [hf.1, hK', pow_succ]; exact Nat.mul_div_left (2 ^ K') (by decide)
      omega
    have hpow_le2 : (ceilLog2Fast2048 (a ^ k)).2 ≤ 2 ^ S := by
      rw [hf.1]; exact Nat.pow_le_pow_right (by decide) hK_le_S
    have hmul_le : (ceilLog2Fast2048 (a ^ k)).2 * B ^ k ≤ (a * B + 1) ^ k :=
      le_trans (Nat.mul_le_mul_right (B ^ k) hpow_le2) hB_le
    omega
  · have hdec : decide ((-1 : ℤ) = 1) = false := by decide
    simp only [hdec, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hchk
    have hup := xSeqAny_minus_upper' ha1 c k hk1
    have hlow := xSeqAny_minus_lower' ha1 hB c hge k
    rw [hxk] at hup hlow
    have hSa : 2 ^ S < a ^ k := Nat.lt_of_mul_lt_mul_right hup
    have hB_le : (a * B - 1) ^ k ≤ 2 ^ S * B ^ k := Nat.le_of_mul_le_mul_right hlow hx0_pos
    have hS_le : S ≤ (ceilLog2Fast2048 (a ^ k)).1 - 1 := by
      by_contra hgt
      have hK_le : (ceilLog2Fast2048 (a ^ k)).1 ≤ S := by omega
      have hpow_ge : 2 ^ (ceilLog2Fast2048 (a ^ k)).1 ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) hK_le
      rw [← hf.1] at hpow_ge; omega
    have hdiv_eq : (ceilLog2Fast2048 (a ^ k)).2 / 2 = 2 ^ ((ceilLog2Fast2048 (a ^ k)).1 - 1) := by
      obtain ⟨K', hK'⟩ : ∃ K', (ceilLog2Fast2048 (a ^ k)).1 = K' + 1 := ⟨(ceilLog2Fast2048 (a ^ k)).1 - 1, by omega⟩
      rw [hf.1, hK', pow_succ]; exact Nat.mul_div_left (2 ^ K') (by decide)
    have hpow_le2 : 2 ^ S ≤ (ceilLog2Fast2048 (a ^ k)).2 / 2 := by
      rw [hdiv_eq]; exact Nat.pow_le_pow_right (by decide) hS_le
    have hmul_le : (a * B - 1) ^ k ≤ ((ceilLog2Fast2048 (a ^ k)).2 / 2) * B ^ k :=
      le_trans hB_le (Nat.mul_le_mul_right (B ^ k) hpow_le2)
    omega

def strictSorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => decide (a < b) && strictSorted (b :: t)

private lemma strictSorted_head_lt : ∀ {a x : ℕ} {t : List ℕ},
    strictSorted (a :: t) = true → x ∈ t → a < x := by
  intro a x t; induction t generalizing a with
  | nil => intro _ hx; simp at hx
  | cons b t ih =>
    intro hs hx; unfold strictSorted at hs; simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact hs.1
    · exact lt_trans hs.1 (ih hs.2 hxt)

private lemma strictSorted_cons_of_lt {a : ℕ} : ∀ {t : List ℕ},
    strictSorted t = true → (∀ y ∈ t, a < y) → strictSorted (a :: t) = true := by
  intro t ht hall
  cases t with
  | nil => rfl
  | cons b t => unfold strictSorted; simp [hall b (List.mem_cons_self), ht]

def activeKsOf (ksB : List (ℕ × ℕ)) (xMin : ℕ) : List ℕ :=
  ksB.filterMap fun p => if xMin < p.2 then some p.1 else none

private lemma mem_activeKsOf {ksB : List (ℕ × ℕ)} {xMin k B : ℕ}
    (hmem : (k, B) ∈ ksB) (hlt : xMin < B) : k ∈ activeKsOf ksB xMin := by
  induction ksB with
  | nil => simp at hmem
  | cons p ps ih =>
    unfold activeKsOf
    rcases List.mem_cons.mp hmem with rfl | hps
    · simp only [List.filterMap_cons, hlt, ↓reduceIte]; exact List.mem_cons_self
    · simp only [List.filterMap_cons]
      split_ifs
      · exact List.mem_cons_of_mem _ (ih hps)
      · exact ih hps

private lemma mem_activeKsOf_exists {ksB : List (ℕ × ℕ)} {xMin y : ℕ}
    (hy : y ∈ activeKsOf ksB xMin) : ∃ q ∈ ksB, q.1 = y := by
  induction ksB with
  | nil => simp [activeKsOf] at hy
  | cons q qs ih =>
    unfold activeKsOf at hy; rw [List.filterMap_cons] at hy
    split_ifs at hy
    · rcases List.mem_cons.mp hy with rfl | hq
      · exact ⟨q, List.mem_cons_self, rfl⟩
      · obtain ⟨r, hr, hry⟩ := ih hq; exact ⟨r, List.mem_cons_of_mem _ hr, hry⟩
    · obtain ⟨r, hr, hry⟩ := ih hy; exact ⟨r, List.mem_cons_of_mem _ hr, hry⟩

lemma strictSorted_activeKsOf : ∀ (ksB : List (ℕ × ℕ)) (xMin : ℕ),
    strictSorted (ksB.map Prod.fst) = true → strictSorted (activeKsOf ksB xMin) = true := by
  intro ksB xMin; induction ksB with
  | nil => intro _; rfl
  | cons p ps ih =>
    intro hs
    have hps_sort : strictSorted (ps.map Prod.fst) = true := by
      cases ps with
      | nil => rfl
      | cons q qs => simp only [List.map_cons, strictSorted, Bool.and_eq_true] at hs; exact hs.2
    have ih' := ih hps_sort; unfold activeKsOf; rw [List.filterMap_cons]
    split_ifs with hlt
    · apply strictSorted_cons_of_lt ih'
      intro y hy
      obtain ⟨q, hq_mem, rfl⟩ := mem_activeKsOf_exists hy
      exact strictSorted_head_lt hs (List.mem_map.mpr ⟨q, hq_mem, rfl⟩)
    · exact ih'

/-- Merged sorted-target direct-return verifier with `1`-step fast-path. -/
def checkTargets (a : ℕ) (isPlus : Bool) (macT : ℕ → ℕ × ℕ × ℕ) (blocks x : ℕ) :
    ℕ → ℕ → List ℕ → Bool
  | _, _, [] => true
  | step, cur, k :: ks =>
    if k ≤ step then checkTargets a isPlus macT blocks x step cur ks
    else
      let cur' :=
        if k == step + 1 then syrStep2 a isPlus cur
        else advanceBlocks a isPlus macT blocks cur (k - step)
      if Nat.beq cur' x then false
      else checkTargets a isPlus macT blocks x k cur' ks

lemma checkTargets_sound {a k_tgt blocks : ℕ} {b : ℤ} {macT : ℕ → ℕ × ℕ × ℕ}
    (ha : 3 ≤ a) (ha_odd : a % 2 = 1) (hb : b = 1 ∨ b = -1)
    (htab : checkMacTable a (decide (b = 1)) macT = true)
    (c : SyrOddCycleAny a b k_tgt) :
    let x := c.x ⟨0, c.hk⟩
    ∀ ks : List ℕ, strictSorted ks = true → k_tgt ∈ ks →
      ∀ step : ℕ, step < k_tgt →
        checkTargets a (decide (b = 1)) macT blocks x step ((syrStep2 a (decide (b = 1)))^[step] x) ks = true →
        False := by
  intro x ks
  have hcyc_ret : (syrStep2 a (decide (b = 1)))^[k_tgt] x = x := by
    have horb : ∀ r : ℕ, (syrStep2 a (decide (b = 1)))^[r] x = xSeqAny c r := by
      intro r; induction r with
      | zero => simp [xSeqAny, x]
      | succ r ih =>
        rw [Function.iterate_succ_apply', ih]
        have hs := syrOddCycleAny_step_syrStep2 ha hb c ⟨r % k_tgt, Nat.mod_lt _ c.hk⟩
        dsimp [xSeqAny] at hs ⊢
        have hnx : nextIdx c.hk ⟨r % k_tgt, Nat.mod_lt _ c.hk⟩ = ⟨(r + 1) % k_tgt, Nat.mod_lt _ c.hk⟩ := by
          ext; exact Nat.mod_add_mod r k_tgt 1
        rwa [hnx] at hs
    rw [horb k_tgt]; dsimp [xSeqAny, x]; congr 1; ext; exact Nat.mod_self k_tgt
  induction ks with
  | nil => intro _ hm; simp at hm
  | cons k ks ih =>
    intro hsort hmem step hlt hok; unfold checkTargets at hok
    by_cases hks : k ≤ step
    · simp only [hks, ↓reduceIte] at hok
      have hmem' : k_tgt ∈ ks := by rcases List.mem_cons.mp hmem with rfl | h; omega; exact h
      have hsort' : strictSorted ks = true := by
        cases ks with
        | nil => rfl
        | cons k2 ks2 => unfold strictSorted at hsort; simp only [Bool.and_eq_true] at hsort; exact hsort.2
      exact ih hsort' hmem' step hlt hok
    · have hlt_k : step < k := by omega
      simp only [hks, ↓reduceIte] at hok
      have hcur'_eq :
          (if (k == step + 1) = true then syrStep2 a (decide (b = 1)) ((syrStep2 a (decide (b = 1)))^[step] x)
           else advanceBlocks a (decide (b = 1)) macT blocks ((syrStep2 a (decide (b = 1)))^[step] x) (k - step)) =
            (syrStep2 a (decide (b = 1)))^[k] x := by
        by_cases h1 : (k == step + 1) = true
        · have hk1 : k = step + 1 := beq_iff_eq.mp h1
          rw [hk1]; simp only [beq_self_eq_true, ↓reduceIte]
          exact (Function.iterate_succ_apply' _ _ _).symm
        · have h1f : (k == step + 1) = false := Bool.eq_false_iff.mpr h1
          simp only [h1f, Bool.false_eq_true, ↓reduceIte]
          have hadv := advanceBlocks_spec ha ha_odd hb htab c blocks step (k - step)
          have hsum : step + (k - step) = k := by omega
          rwa [hsum] at hadv
      rw [hcur'_eq] at hok
      rcases List.mem_cons.mp hmem with rfl | hmem_tail
      · have hbeq : Nat.beq x x = true := Nat.beq_refl x
        rw [hcyc_ret, hbeq] at hok; simp at hok
      · have hk_lt : k < k_tgt := strictSorted_head_lt hsort hmem_tail
        have hne : Nat.beq ((syrStep2 a (decide (b = 1)))^[k] x) x = false := by
          by_cases heq : Nat.beq ((syrStep2 a (decide (b = 1)))^[k] x) x = true
          · rw [heq] at hok; simp at hok
          · exact Bool.eq_false_iff.mpr heq
        rw [hne] at hok
        simp only [Bool.false_eq_true, ↓reduceIte] at hok
        have hsort' : strictSorted ks = true := by
          cases ks with
          | nil => rfl
          | cons k2 ks2 => unfold strictSorted at hsort; simp only [Bool.and_eq_true] at hsort; exact hsort.2
        exact ih hsort' hmem_tail k hk_lt hok

/-- Per-chunk merged direct-return verifier for `2^dOdd` consecutive odd integers. -/
def checkDRChunk (a : ℕ) (isPlus : Bool) (macT : ℕ → ℕ × ℕ × ℕ) (ksB : List (ℕ × ℕ))
    (blocks dOdd halfBase : ℕ) : Bool :=
  let xMin := 2 * halfBase + 1
  let ks := activeKsOf ksB xMin
  if ks.isEmpty then true
  else
    allTree (fun j =>
      let x := 2 * (halfBase + j) + 1
      if Nat.gcd x a != 1 then true
      else
        let x1 := syrStep2 a isPlus x
        if Nat.ble x1 x then true
        else checkTargets a isPlus macT blocks x 1 x1 ks) dOdd 0

/-- Direct-Return soundness for ANY strictly-sorted list `ksB` of `(k, B_min)` pairs (supports `B > 512` vs `B ≤ 512` splitting). -/
theorem checkDRList_sound {a k_hi dOdd dChunks : ℕ} {b : ℤ}
    {macT : ℕ → ℕ × ℕ × ℕ} {ksB : List (ℕ × ℕ)} {blocks : ℕ}
    (ha : 3 ≤ a) (ha_odd : a % 2 = 1) (hb : b = 1 ∨ b = -1)
    (hk10 : k_hi < 2 ^ 10)
    (hpow : fastPowR a 10 k_hi < (((2 ^ 256) ^ 2) ^ 2) ^ 2)
    (htab : checkMacTable a (decide (b = 1)) macT = true)
    (hsort : strictSorted (ksB.map Prod.fst) = true)
    (hksB_ok : ksB.all (fun kb =>
      decide (2 ≤ kb.1 ∧ kb.1 ≤ k_hi ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ dChunks * 2 ^ dOdd)) &&
      checkBmin2048 a (decide (b = 1)) kb.2 kb.1) = true)
    (hchunks : allTree (fun j => checkDRChunk a (decide (b = 1)) macT ksB blocks dOdd (j * 2 ^ dOdd)) dChunks 0 = true)
    {k B : ℕ} (hkb_mem : (k, B) ∈ ksB) (c : SyrOddCycleAny a b k) : False := by
  have hkb_ok := List.all_eq_true.mp hksB_ok (k, B) hkb_mem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hkb_ok
  rcases hkb_ok with ⟨⟨hk2, hk_hi, hB1, hB_cov⟩, hBmin⟩
  have hpa : a ^ k < (((2 ^ 256) ^ 2) ^ 2) ^ 2 := by
    have ha_pos : 0 < a := by omega
    have hle_p : a ^ k ≤ a ^ k_hi := Nat.pow_le_pow_right ha_pos hk_hi
    have hpow' : a ^ k_hi < (((2 ^ 256) ^ 2) ^ 2) ^ 2 := by
      rw [← fastPowR_eq a 10 k_hi hk10]; exact hpow
    exact lt_of_le_of_lt hle_p hpow'
  obtain ⟨i₀, c', hx0_eq, hi0_all, hmin_lt⟩ :
      ∃ (i₀ : Fin k) (c' : SyrOddCycleAny a b k),
        c'.x ⟨0, c'.hk⟩ = c.x i₀ ∧ (∀ j : Fin k, c.x i₀ ≤ c.x j) ∧
        (∀ r : Fin k, r.1 ≠ 0 → c'.x ⟨0, c'.hk⟩ < c'.x r) := by
    have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, c.hk⟩, Finset.mem_univ _⟩
    obtain ⟨i₀, _, hi0_min⟩ := Finset.exists_min_image Finset.univ c.x hne
    have hi0_all : ∀ j : Fin k, c.x i₀ ≤ c.x j := fun j => hi0_min j (Finset.mem_univ j)
    let c' : SyrOddCycleAny a b k :=
      { hk := c.hk
        x := fun r => c.x (shiftIdx c.hk i₀ r.1)
        v := fun r => c.v (shiftIdx c.hk i₀ r.1)
        hx_pos := fun r => c.hx_pos _
        hx_odd := fun r => c.hx_odd _
        hx_inj := c.hx_inj.comp (shiftIdx_bijective c.hk i₀).injective
        hv_pos := fun r => c.hv_pos _
        hstep := fun r => by
          have hnext : shiftIdx c.hk i₀ (nextIdx c.hk r).1 = nextIdx c.hk (shiftIdx c.hk i₀ r.1) := by
            ext; dsimp [shiftIdx, nextIdx]; rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
          rw [hnext]; exact c.hstep _ }
    have hx0_eq : c'.x ⟨0, c'.hk⟩ = c.x i₀ := by dsimp [c']; rw [shiftIdx_zero]
    refine ⟨i₀, c', hx0_eq, hi0_all, fun r hr0 => ?_⟩
    have h0r : (⟨0, c.hk⟩ : Fin k) ≠ r := fun h => hr0 (congrArg Fin.val h).symm
    have hne_x : c'.x ⟨0, c'.hk⟩ ≠ c'.x r := fun h => h0r (c'.hx_inj h)
    have hle : c'.x ⟨0, c'.hk⟩ ≤ c'.x r := by rw [hx0_eq]; exact hi0_all _
    omega
  obtain ⟨i_lt, hi_lt⟩ := syrOddCycleAny_min_lt_2048 ha hb hB1 (by omega) (by omega) hpa hBmin c
  have hx0_lt_B : c'.x ⟨0, c'.hk⟩ < B := by rw [hx0_eq]; exact lt_of_le_of_lt (hi0_all i_lt) hi_lt
  have hx0_odd : c'.x ⟨0, c'.hk⟩ % 2 = 1 := c'.hx_odd _
  have hx0_pos : 1 ≤ c'.x ⟨0, c'.hk⟩ := c'.hx_pos _
  let halfIdx := (c'.x ⟨0, c'.hk⟩ - 1) / 2
  have hlt2 : c'.x ⟨0, c'.hk⟩ - 1 < 2 * (2 ^ dChunks * 2 ^ dOdd) := by omega
  have hhalf_lt : halfIdx < 2 ^ dChunks * 2 ^ dOdd := Nat.div_lt_of_lt_mul hlt2
  let q := halfIdx / 2 ^ dOdd
  let rem := halfIdx % 2 ^ dOdd
  have hq_lt : q < 2 ^ dChunks := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have hrem_lt : rem < 2 ^ dOdd := Nat.mod_lt _ (pow_pos (by decide) _)
  have hchunk := allTree_sound _ dChunks 0 hchunks q hq_lt
  rw [zero_add] at hchunk
  unfold checkDRChunk at hchunk
  have hxMin_lt : 2 * (q * 2 ^ dOdd) + 1 < B := by
    have hqd : q * 2 ^ dOdd ≤ halfIdx := Nat.div_mul_le_self _ _
    omega
  have hk_act : k ∈ activeKsOf ksB (2 * (q * 2 ^ dOdd) + 1) := mem_activeKsOf hkb_mem hxMin_lt
  have hnonempty : (activeKsOf ksB (2 * (q * 2 ^ dOdd) + 1)).isEmpty = false := by
    cases h : activeKsOf ksB (2 * (q * 2 ^ dOdd) + 1) with
    | nil => rw [h] at hk_act; simp at hk_act
    | cons _ _ => rfl
  simp only [hnonempty, Bool.false_eq_true, ↓reduceIte] at hchunk
  have hleaf := allTree_sound _ dOdd 0 hchunk rem hrem_lt
  have hbuild : 2 * (q * 2 ^ dOdd + (0 + rem)) + 1 = c'.x ⟨0, c'.hk⟩ := by
    have hdiv : q * 2 ^ dOdd + rem = halfIdx := by
      rw [mul_comm]; exact Nat.div_add_mod halfIdx (2 ^ dOdd)
    omega
  rw [hbuild] at hleaf
  have hgcd : Nat.gcd (c'.x ⟨0, c'.hk⟩) a = 1 := syrOddCycleAny_gcd_eq_one ha hb c' ⟨0, c'.hk⟩
  have hgcd_f : (Nat.gcd (c'.x ⟨0, c'.hk⟩) a != 1) = false := by simp [hgcd]
  simp only [hgcd_f, Bool.false_eq_true, ↓reduceIte] at hleaf
  have hx1_eq : syrStep2 a (decide (b = 1)) (c'.x ⟨0, c'.hk⟩) = c'.x ⟨1 % k, Nat.mod_lt _ c'.hk⟩ := by
    have hs := syrOddCycleAny_step_syrStep2 ha hb c' ⟨0, c'.hk⟩
    have hnx : nextIdx c'.hk ⟨0, c'.hk⟩ = ⟨1 % k, Nat.mod_lt _ c'.hk⟩ := by ext; rfl
    rwa [hnx] at hs
  have hne0 : (⟨1 % k, Nat.mod_lt _ c'.hk⟩ : Fin k).1 ≠ 0 := by
    change 1 % k ≠ 0; rw [Nat.mod_eq_of_lt (by omega)]; decide
  have hx1_gt : c'.x ⟨0, c'.hk⟩ < syrStep2 a (decide (b = 1)) (c'.x ⟨0, c'.hk⟩) := by
    rw [hx1_eq]; exact hmin_lt _ hne0
  have hble_f : Nat.ble (syrStep2 a (decide (b = 1)) (c'.x ⟨0, c'.hk⟩)) (c'.x ⟨0, c'.hk⟩) = false := by
    by_cases hb1 : Nat.ble (syrStep2 a (decide (b = 1)) (c'.x ⟨0, c'.hk⟩)) (c'.x ⟨0, c'.hk⟩) = true
    · have := Nat.le_of_ble_eq_true hb1; omega
    · exact Bool.eq_false_iff.mpr hb1
  simp only [hble_f, Bool.false_eq_true, ↓reduceIte] at hleaf
  have hsort_ks : strictSorted (activeKsOf ksB (2 * (q * 2 ^ dOdd) + 1)) = true :=
    strictSorted_activeKsOf ksB _ hsort
  have hleaf1 : checkTargets a (decide (b = 1)) macT blocks (c'.x ⟨0, c'.hk⟩) 1
      ((syrStep2 a (decide (b = 1)))^[1] (c'.x ⟨0, c'.hk⟩))
      (activeKsOf ksB (2 * (q * 2 ^ dOdd) + 1)) = true := by
    simpa only [Function.iterate_one] using hleaf
  exact checkTargets_sound ha ha_odd hb htab c' _ hsort_ks hk_act 1 (by omega) hleaf1

/-- Covers `[k_lo..k_hi]` (`k_hi - k_lo < 512`) by a short list of bounded sublists `≤ 64` items each. -/
def checkKsCover (k_lo k_hi : ℕ) (sublists : List (List (ℕ × ℕ))) (j : ℕ) : Bool :=
  let k := k_lo + j
  if k ≤ k_hi then sublists.any (fun L => L.any (fun p => p.1 == k)) else true

lemma checkKsCover_mem {k_lo k_hi : ℕ} {sublists : List (List (ℕ × ℕ))}
    (hcov : allTree (checkKsCover k_lo k_hi sublists) 9 0 = true)
    {k : ℕ} (hk_lo : k_lo ≤ k) (hk_hi : k ≤ k_hi) (hlt : k - k_lo < 2 ^ 9) :
    ∃ L ∈ sublists, ∃ p ∈ L, p.1 = k := by
  have hj := allTree_sound _ 9 0 hcov (k - k_lo) hlt
  dsimp [checkKsCover] at hj
  have hadd : k_lo + (0 + (k - k_lo)) = k := by omega
  rw [hadd] at hj
  simp only [hk_hi, ↓reduceIte, List.any_eq_true, beq_iff_eq] at hj
  exact hj

end HighBaseMultiStepEngine


/-!
## §1. Complete Unbounded `C.K = 6` (`[3..10,001]`) and `C.K = 7` (`[3..5,001]`) Censuses (`ZERO` PNT)
-/

section ExtendedK6AndK7Censuses

private def toFourEightC {a k : ℕ} {b : ℤ} (c : SyrOddCycleAny a b k) :
    UnboundedFourToEightCyclesAndTwoHundredToThreeFiftyZeroPNT.SyrOddCycleAny a b k :=
  { hk := c.hk, x := c.x, v := c.v, hx_pos := c.hx_pos, hx_odd := c.hx_odd
    hx_inj := c.hx_inj, hv_pos := c.hv_pos, hstep := c.hstep }


def checkK2_2003_10001 (j : ℕ) : Bool :=
  let a := 2 * j + 2003
  if a ≤ 10001 then checkFixedKSign a true 2 2 [] && checkFixedKSign a false 2 2 [] else true

private lemma k2_ext_c0 : allTree checkK2_2003_10001 8 0 = true := by decide
private lemma k2_ext_c1 : allTree checkK2_2003_10001 8 256 = true := by decide
private lemma k2_ext_c2 : allTree checkK2_2003_10001 8 512 = true := by decide
private lemma k2_ext_c3 : allTree checkK2_2003_10001 8 768 = true := by decide
private lemma k2_ext_c4 : allTree checkK2_2003_10001 8 1024 = true := by decide
private lemma k2_ext_c5 : allTree checkK2_2003_10001 8 1280 = true := by decide
private lemma k2_ext_c6 : allTree checkK2_2003_10001 8 1536 = true := by decide
private lemma k2_ext_c7 : allTree checkK2_2003_10001 8 1792 = true := by decide
private lemma k2_ext_c8 : allTree checkK2_2003_10001 8 2048 = true := by decide
private lemma k2_ext_c9 : allTree checkK2_2003_10001 8 2304 = true := by decide
private lemma k2_ext_c10 : allTree checkK2_2003_10001 8 2560 = true := by decide
private lemma k2_ext_c11 : allTree checkK2_2003_10001 8 2816 = true := by decide
private lemma k2_ext_c12 : allTree checkK2_2003_10001 8 3072 = true := by decide
private lemma k2_ext_c13 : allTree checkK2_2003_10001 8 3328 = true := by decide
private lemma k2_ext_c14 : allTree checkK2_2003_10001 8 3584 = true := by decide
private lemma k2_ext_c15 : allTree checkK2_2003_10001 8 3840 = true := by decide

private lemma k2_ext_all_ok : allTree checkK2_2003_10001 12 0 = true := by
  have g0 : allTree checkK2_2003_10001 9 0 = true := allTree_succ_intro k2_ext_c0 k2_ext_c1
  have g1 : allTree checkK2_2003_10001 9 512 = true := allTree_succ_intro k2_ext_c2 k2_ext_c3
  have g2 : allTree checkK2_2003_10001 9 1024 = true := allTree_succ_intro k2_ext_c4 k2_ext_c5
  have g3 : allTree checkK2_2003_10001 9 1536 = true := allTree_succ_intro k2_ext_c6 k2_ext_c7
  have g4 : allTree checkK2_2003_10001 9 2048 = true := allTree_succ_intro k2_ext_c8 k2_ext_c9
  have g5 : allTree checkK2_2003_10001 9 2560 = true := allTree_succ_intro k2_ext_c10 k2_ext_c11
  have g6 : allTree checkK2_2003_10001 9 3072 = true := allTree_succ_intro k2_ext_c12 k2_ext_c13
  have g7 : allTree checkK2_2003_10001 9 3584 = true := allTree_succ_intro k2_ext_c14 k2_ext_c15
  have h0 : allTree checkK2_2003_10001 10 0 = true := allTree_succ_intro g0 g1
  have h1 : allTree checkK2_2003_10001 10 1024 = true := allTree_succ_intro g2 g3
  have h2 : allTree checkK2_2003_10001 10 2048 = true := allTree_succ_intro g4 g5
  have h3 : allTree checkK2_2003_10001 10 3072 = true := allTree_succ_intro g6 g7
  exact allTree_succ_intro (allTree_succ_intro h0 h1) (allTree_succ_intro h2 h3)

/-- Unbounded `C.K = 2` empty across `[2,003..10,001]` (`8,000` sign-cases). -/
theorem unbounded_k2_2003_to_10001_empty :
    ∀ a : ℕ, 2003 ≤ a → a ≤ 10001 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 2 → False := by
  have hpow : (10001 : ℕ) ^ 2 < (2 ^ 256) ^ 2 := by
    calc (10001 : ℕ) ^ 2 < (2 ^ 14) ^ 2 := Nat.pow_lt_pow_left (by decide) (by decide)
      _ = 2 ^ 28 := by rw [← pow_mul]
      _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by decide)
      _ ≤ (2 ^ 256) ^ 2 := Nat.le_self_pow (by decide) _
  apply empty_fixedK_of_range 2003 10001 2 2 (by decide) hpow (by decide) (by decide)
  intro a ha_lo ha_hi _
  let j := (a - 2003) / 2
  have hj : j < 2 ^ 12 := by omega
  have ha_eq : 2 * j + 2003 = a := by omega
  have hp := allTree_sound checkK2_2003_10001 12 0 k2_ext_all_ok j hj
  rw [zero_add] at hp; dsimp [checkK2_2003_10001] at hp; rw [ha_eq] at hp; simpa [ha_hi] using hp

/-- Complete unbounded `C.K = 2` census across `[3..10,001]` (`10,000` sign-cases):
ONLY `3x-1:{5,7}`, `5x+1:{1,3}`, `181x+1:{27,611},{35,99}` exist! -/
theorem unbounded_k2_3_to_10001_complete :
    ∀ a : ℕ, 3 ≤ a → a ≤ 10001 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ c : SyrOddCycleAny a b 2,
        (a = 3 ∧ b = -1 ∧ ∃ i₀, c.x i₀ = 5 ∧ c.x (nextIdx c.hk i₀) = 7) ∨
        (a = 5 ∧ b = 1 ∧ ∃ i₀, c.x i₀ = 1 ∧ c.x (nextIdx c.hk i₀) = 3) ∨
        (a = 181 ∧ b = 1 ∧
          ((∃ i₀, c.x i₀ = 27 ∧ c.x (nextIdx c.hk i₀) = 611) ∨
           (∃ i₀, c.x i₀ = 35 ∧ c.x (nextIdx c.hk i₀) = 99))) := by
  intro a ha3 ha10001 ha_odd b hb c
  by_cases ha2001 : a ≤ 2001
  · exact UnboundedFourToEightCyclesAndTwoHundredToThreeFiftyZeroPNT.unbounded_k2_3_to_2001_complete
      a ha3 ha2001 ha_odd b hb (toFourEightC c)
  · exact False.elim (unbounded_k2_2003_to_10001_empty a (by omega) ha10001 ha_odd b hb c)


def checkK3_503_10001 (j : ℕ) : Bool :=
  let a := 2 * j + 503
  if a ≤ 10001 then checkFixedKSign a true 3 9 [] && checkFixedKSign a false 3 9 [] else true

private lemma k3_ext_c0 : allTree checkK3_503_10001 8 0 = true := by decide
private lemma k3_ext_c1 : allTree checkK3_503_10001 8 256 = true := by decide
private lemma k3_ext_c2 : allTree checkK3_503_10001 8 512 = true := by decide
private lemma k3_ext_c3 : allTree checkK3_503_10001 8 768 = true := by decide
private lemma k3_ext_c4 : allTree checkK3_503_10001 8 1024 = true := by decide
private lemma k3_ext_c5 : allTree checkK3_503_10001 8 1280 = true := by decide
private lemma k3_ext_c6 : allTree checkK3_503_10001 8 1536 = true := by decide
private lemma k3_ext_c7 : allTree checkK3_503_10001 8 1792 = true := by decide
private lemma k3_ext_c8 : allTree checkK3_503_10001 8 2048 = true := by decide
private lemma k3_ext_c9 : allTree checkK3_503_10001 8 2304 = true := by decide
private lemma k3_ext_c10 : allTree checkK3_503_10001 8 2560 = true := by decide
private lemma k3_ext_c11 : allTree checkK3_503_10001 8 2816 = true := by decide
private lemma k3_ext_c12 : allTree checkK3_503_10001 8 3072 = true := by decide
private lemma k3_ext_c13 : allTree checkK3_503_10001 8 3328 = true := by decide
private lemma k3_ext_c14 : allTree checkK3_503_10001 8 3584 = true := by decide
private lemma k3_ext_c15 : allTree checkK3_503_10001 8 3840 = true := by decide
private lemma k3_ext_c16 : allTree checkK3_503_10001 8 4096 = true := by decide
private lemma k3_ext_c17 : allTree checkK3_503_10001 8 4352 = true := by decide
private lemma k3_ext_c18 : allTree checkK3_503_10001 8 4608 = true := by decide

private lemma k3_ext_tail : allTree checkK3_503_10001 11 6144 = true := by decide

private lemma k3_ext_all_ok : allTree checkK3_503_10001 13 0 = true := by
  have c19 : allTree checkK3_503_10001 8 4864 = true := by decide
  have c20 : allTree checkK3_503_10001 8 5120 = true := by decide
  have c21 : allTree checkK3_503_10001 8 5376 = true := by decide
  have c22 : allTree checkK3_503_10001 8 5632 = true := by decide
  have c23 : allTree checkK3_503_10001 8 5888 = true := by decide
  have g0 : allTree checkK3_503_10001 9 0 = true := allTree_succ_intro k3_ext_c0 k3_ext_c1
  have g1 : allTree checkK3_503_10001 9 512 = true := allTree_succ_intro k3_ext_c2 k3_ext_c3
  have g2 : allTree checkK3_503_10001 9 1024 = true := allTree_succ_intro k3_ext_c4 k3_ext_c5
  have g3 : allTree checkK3_503_10001 9 1536 = true := allTree_succ_intro k3_ext_c6 k3_ext_c7
  have g4 : allTree checkK3_503_10001 9 2048 = true := allTree_succ_intro k3_ext_c8 k3_ext_c9
  have g5 : allTree checkK3_503_10001 9 2560 = true := allTree_succ_intro k3_ext_c10 k3_ext_c11
  have g6 : allTree checkK3_503_10001 9 3072 = true := allTree_succ_intro k3_ext_c12 k3_ext_c13
  have g7 : allTree checkK3_503_10001 9 3584 = true := allTree_succ_intro k3_ext_c14 k3_ext_c15
  have g8 : allTree checkK3_503_10001 9 4096 = true := allTree_succ_intro k3_ext_c16 k3_ext_c17
  have g9 : allTree checkK3_503_10001 9 4608 = true := allTree_succ_intro k3_ext_c18 c19
  have g10 : allTree checkK3_503_10001 9 5120 = true := allTree_succ_intro c20 c21
  have g11 : allTree checkK3_503_10001 9 5632 = true := allTree_succ_intro c22 c23
  have h0 : allTree checkK3_503_10001 10 0 = true := allTree_succ_intro g0 g1
  have h1 : allTree checkK3_503_10001 10 1024 = true := allTree_succ_intro g2 g3
  have h2 : allTree checkK3_503_10001 10 2048 = true := allTree_succ_intro g4 g5
  have h3 : allTree checkK3_503_10001 10 3072 = true := allTree_succ_intro g6 g7
  have h4 : allTree checkK3_503_10001 10 4096 = true := allTree_succ_intro g8 g9
  have h5 : allTree checkK3_503_10001 10 5120 = true := allTree_succ_intro g10 g11
  have q0 : allTree checkK3_503_10001 11 0 = true := allTree_succ_intro h0 h1
  have q1 : allTree checkK3_503_10001 11 2048 = true := allTree_succ_intro h2 h3
  have q2 : allTree checkK3_503_10001 11 4096 = true := allTree_succ_intro h4 h5
  exact allTree_succ_intro (allTree_succ_intro q0 q1) (allTree_succ_intro q2 k3_ext_tail)

/-- Unbounded `C.K = 3` empty across `[503..10,001]` (`9,500` sign-cases). -/
theorem unbounded_k3_503_to_10001_empty :
    ∀ a : ℕ, 503 ≤ a → a ≤ 10001 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 3 → False := by
  have hpow : (10001 : ℕ) ^ 3 < (2 ^ 256) ^ 2 := by
    calc (10001 : ℕ) ^ 3 < (2 ^ 14) ^ 3 := Nat.pow_lt_pow_left (by decide) (by decide)
      _ = 2 ^ 42 := by rw [← pow_mul]
      _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by decide)
      _ ≤ (2 ^ 256) ^ 2 := Nat.le_self_pow (by decide) _
  apply empty_fixedK_of_range 503 10001 3 9 (by decide) hpow (by decide) (by decide)
  intro a ha_lo ha_hi _
  let j := (a - 503) / 2
  have hj : j < 2 ^ 13 := by omega
  have ha_eq : 2 * j + 503 = a := by omega
  have hp := allTree_sound checkK3_503_10001 13 0 k3_ext_all_ok j hj
  rw [zero_add] at hp; dsimp [checkK3_503_10001] at hp; rw [ha_eq] at hp; simpa [ha_hi] using hp

/-- Complete unbounded `C.K = 3` census across `[3..10,001]` (`10,000` sign-cases):
ONLY `5x+1:{13,33,83},{17,43,27}` exist! -/
theorem unbounded_k3_3_to_10001_complete :
    ∀ a : ℕ, 3 ≤ a → a ≤ 10001 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ c : SyrOddCycleAny a b 3,
        a = 5 ∧ b = 1 ∧
        ((∃ i₀, c.x i₀ = 13 ∧ c.x (nextIdx c.hk i₀) = 33 ∧
            c.x (nextIdx c.hk (nextIdx c.hk i₀)) = 83) ∨
         (∃ i₀, c.x i₀ = 17 ∧ c.x (nextIdx c.hk i₀) = 43 ∧
            c.x (nextIdx c.hk (nextIdx c.hk i₀)) = 27)) := by
  intro a ha3 ha10001 ha_odd b hb c
  by_cases ha501 : a ≤ 501
  · exact UnboundedFourToEightCyclesAndTwoHundredToThreeFiftyZeroPNT.unbounded_k3_3_to_501_complete
      a ha3 ha501 ha_odd b hb (toFourEightC c)
  · exact False.elim (unbounded_k3_503_to_10001_empty a (by omega) ha10001 ha_odd b hb c)


def checkK6_503_10001 (j : ℕ) : Bool :=
  let a := 2 * j + 503
  if a ≤ 10001 then checkFixedKSign a true 6 9 [] && checkFixedKSign a false 6 9 [] else true

private lemma k6_ext_c0 : allTree checkK6_503_10001 8 0 = true := by decide
private lemma k6_ext_c1 : allTree checkK6_503_10001 8 256 = true := by decide
private lemma k6_ext_c2 : allTree checkK6_503_10001 8 512 = true := by decide
private lemma k6_ext_c3 : allTree checkK6_503_10001 8 768 = true := by decide
private lemma k6_ext_c4 : allTree checkK6_503_10001 8 1024 = true := by decide
private lemma k6_ext_c5 : allTree checkK6_503_10001 8 1280 = true := by decide
private lemma k6_ext_c6 : allTree checkK6_503_10001 8 1536 = true := by decide
private lemma k6_ext_c7 : allTree checkK6_503_10001 8 1792 = true := by decide
private lemma k6_ext_c8 : allTree checkK6_503_10001 8 2048 = true := by decide
private lemma k6_ext_c9 : allTree checkK6_503_10001 8 2304 = true := by decide
private lemma k6_ext_c10 : allTree checkK6_503_10001 8 2560 = true := by decide
private lemma k6_ext_c11 : allTree checkK6_503_10001 8 2816 = true := by decide
private lemma k6_ext_c12 : allTree checkK6_503_10001 8 3072 = true := by decide
private lemma k6_ext_c13 : allTree checkK6_503_10001 8 3328 = true := by decide
private lemma k6_ext_c14 : allTree checkK6_503_10001 8 3584 = true := by decide
private lemma k6_ext_c15 : allTree checkK6_503_10001 8 3840 = true := by decide
private lemma k6_ext_c16 : allTree checkK6_503_10001 8 4096 = true := by decide
private lemma k6_ext_c17 : allTree checkK6_503_10001 8 4352 = true := by decide
private lemma k6_ext_c18 : allTree checkK6_503_10001 8 4608 = true := by decide

private lemma k6_ext_tail : allTree checkK6_503_10001 11 6144 = true := by decide

private lemma k6_ext_all_ok : allTree checkK6_503_10001 13 0 = true := by
  have c19 : allTree checkK6_503_10001 8 4864 = true := by decide
  have c20 : allTree checkK6_503_10001 8 5120 = true := by decide
  have c21 : allTree checkK6_503_10001 8 5376 = true := by decide
  have c22 : allTree checkK6_503_10001 8 5632 = true := by decide
  have c23 : allTree checkK6_503_10001 8 5888 = true := by decide
  have g0 : allTree checkK6_503_10001 9 0 = true := allTree_succ_intro k6_ext_c0 k6_ext_c1
  have g1 : allTree checkK6_503_10001 9 512 = true := allTree_succ_intro k6_ext_c2 k6_ext_c3
  have g2 : allTree checkK6_503_10001 9 1024 = true := allTree_succ_intro k6_ext_c4 k6_ext_c5
  have g3 : allTree checkK6_503_10001 9 1536 = true := allTree_succ_intro k6_ext_c6 k6_ext_c7
  have g4 : allTree checkK6_503_10001 9 2048 = true := allTree_succ_intro k6_ext_c8 k6_ext_c9
  have g5 : allTree checkK6_503_10001 9 2560 = true := allTree_succ_intro k6_ext_c10 k6_ext_c11
  have g6 : allTree checkK6_503_10001 9 3072 = true := allTree_succ_intro k6_ext_c12 k6_ext_c13
  have g7 : allTree checkK6_503_10001 9 3584 = true := allTree_succ_intro k6_ext_c14 k6_ext_c15
  have g8 : allTree checkK6_503_10001 9 4096 = true := allTree_succ_intro k6_ext_c16 k6_ext_c17
  have g9 : allTree checkK6_503_10001 9 4608 = true := allTree_succ_intro k6_ext_c18 c19
  have g10 : allTree checkK6_503_10001 9 5120 = true := allTree_succ_intro c20 c21
  have g11 : allTree checkK6_503_10001 9 5632 = true := allTree_succ_intro c22 c23
  have h0 : allTree checkK6_503_10001 10 0 = true := allTree_succ_intro g0 g1
  have h1 : allTree checkK6_503_10001 10 1024 = true := allTree_succ_intro g2 g3
  have h2 : allTree checkK6_503_10001 10 2048 = true := allTree_succ_intro g4 g5
  have h3 : allTree checkK6_503_10001 10 3072 = true := allTree_succ_intro g6 g7
  have h4 : allTree checkK6_503_10001 10 4096 = true := allTree_succ_intro g8 g9
  have h5 : allTree checkK6_503_10001 10 5120 = true := allTree_succ_intro g10 g11
  have q0 : allTree checkK6_503_10001 11 0 = true := allTree_succ_intro h0 h1
  have q1 : allTree checkK6_503_10001 11 2048 = true := allTree_succ_intro h2 h3
  have q2 : allTree checkK6_503_10001 11 4096 = true := allTree_succ_intro h4 h5
  exact allTree_succ_intro (allTree_succ_intro q0 q1) (allTree_succ_intro q2 k6_ext_tail)

/-- Unbounded `C.K = 6` empty across `[503..10,001]` (`9,500` sign-cases). -/
theorem unbounded_six_odd_step_503_to_10001_empty :
    ∀ a : ℕ, 503 ≤ a → a ≤ 10001 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 6 → False := by
  have hpow : (10001 : ℕ) ^ 6 < (2 ^ 256) ^ 2 := by
    calc (10001 : ℕ) ^ 6 < (2 ^ 14) ^ 6 := Nat.pow_lt_pow_left (by decide) (by decide)
      _ = 2 ^ 84 := by rw [← pow_mul]
      _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by decide)
      _ ≤ (2 ^ 256) ^ 2 := Nat.le_self_pow (by decide) _
  apply empty_fixedK_of_range 503 10001 6 9 (by decide) hpow (by decide) (by decide)
  intro a ha_lo ha_hi _
  let j := (a - 503) / 2
  have hj : j < 2 ^ 13 := by omega
  have ha_eq : 2 * j + 503 = a := by omega
  have hp := allTree_sound checkK6_503_10001 13 0 k6_ext_all_ok j hj
  rw [zero_add] at hp; dsimp [checkK6_503_10001] at hp; rw [ha_eq] at hp; simpa [ha_hi] using hp

/-- **§1a Complete Unbounded `C.K = 6` Across `[3..10,001]` (`10,000` Sign-Cases, ZERO PNT)**:
Across ALL `5,000` odd moduli `3 ≤ a ≤ 10,001` and BOTH signs `b ∈ {±1}` over ALL `x₀ ∈ ℕ`,
there are **ZERO primitive `6`-odd-step cycles (`SyrOddCycleAny a b 6 → False`)**! -/
theorem unbounded_six_odd_step_3_to_10001_complete :
    ∀ a : ℕ, 3 ≤ a → a ≤ 10001 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 6 → False := by
  intro a ha3 ha10001 ha_odd b hb c
  by_cases ha501 : a ≤ 501
  · exact UnboundedFourToEightCyclesAndTwoHundredToThreeFiftyZeroPNT.unbounded_six_odd_step_3_to_501_complete
      a ha3 ha501 ha_odd b hb (toFourEightC c)
  · exact unbounded_six_odd_step_503_to_10001_empty a (by omega) ha10001 ha_odd b hb c

/-- Complete `AxbMCycle a b m` (`C.K = 6`) characterization across `[3..10,001]` (`10,000` Sign-Cases):
(1) Minimal-period `C.K = 6` `AxbMCycle`s vanish across `[3..10,001]`;
(2) ANY `C : AxbMCycle a b m` with `C.K = 6` in `[3..10,001]` has minimal orbit STRICTLY in
`{1}`, `3-:{5,7}`, `5+:{1,3},{13,33,83},{17,43,27}`, or `181+:{27,611},{35,99}` (`sub` on `[5..10,001] \ {5, 181}` is ONLY `{1}`!). -/
theorem unbounded_six_odd_step_axbMCycle_3_to_10001 :
    (∀ a, 3 ≤ a → a ≤ 10001 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 6 →
      (∀ t, 0 < t → t < C.S → compIterPM a b t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) →
      False) ∧
    (∀ a, 3 ≤ a → a ≤ 10001 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 6 →
      C.t ⟨0, C.hm⟩ = 1 ∨
      (a = 3 ∧ b = -1 ∧ (C.t ⟨0, C.hm⟩ = 5 ∨ C.t ⟨0, C.hm⟩ = 7)) ∨
      (a = 5 ∧ b = 1 ∧ (C.t ⟨0, C.hm⟩ = 1 ∨ C.t ⟨0, C.hm⟩ = 3 ∨
        C.t ⟨0, C.hm⟩ ∈ [13, 33, 83, 17, 43, 27])) ∨
      (a = 181 ∧ b = 1 ∧
        (C.t ⟨0, C.hm⟩ = 27 ∨ C.t ⟨0, C.hm⟩ = 611 ∨ C.t ⟨0, C.hm⟩ = 35 ∨ C.t ⟨0, C.hm⟩ = 99))) := by
  refine ⟨?_, ?_⟩
  · intro a ha3 ha10001 ha_odd b hb m C hK hmin
    obtain ⟨c, _⟩ := axbMCycle_to_syrOddCycleAny_of_minPeriod ha3 ha_odd hb C hmin
    rw [hK] at c
    exact unbounded_six_odd_step_3_to_10001_complete a ha3 ha10001 ha_odd b hb c
  · intro a ha3 ha10001 ha_odd b hb m C hK
    by_cases ha501 : a ≤ 501
    · exact UnboundedFourToEightCyclesAndTwoHundredToThreeFiftyZeroPNT.unbounded_six_odd_step_axbMCycle_3_to_501.2
        a ha3 ha501 ha_odd b hb m C hK
    · obtain ⟨K_min, Q, hK1, _, hK_eq, hdvd, _, c, hc0⟩ :=
        axbMCycle_to_syrOddCycleAny_minOrbit ha3 ha_odd hb C
      rw [hK] at hK_eq hdvd
      have hK_le6 : K_min ≤ 6 := Nat.le_of_dvd (by decide) hdvd
      have hK_cases : K_min = 1 ∨ K_min = 2 ∨ K_min = 3 ∨ K_min = 6 := by
        interval_cases K_min <;> (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
          exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl)) | omega)
      rcases hK_cases with rfl | rfl | rfl | rfl
      · left; rw [← hc0]; exact (syrOddCycleAny_k1_min_one ha3 hb c).1
      · rcases unbounded_k2_3_to_10001_complete a ha3 ha10001 ha_odd b hb c with
          ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
      · obtain ⟨rfl, _⟩ := unbounded_k3_3_to_10001_complete a ha3 ha10001 ha_odd b hb c
        omega
      · exact False.elim (unbounded_six_odd_step_503_to_10001_empty a (by omega) ha10001 ha_odd b hb c)


def checkK7_503_5001 (j : ℕ) : Bool :=
  let a := 2 * j + 503
  if a ≤ 5001 then checkFixedKSign a true 7 4 [] && checkFixedKSign a false 7 4 [] else true

private lemma k7_ext_c0 : allTree checkK7_503_5001 8 0 = true := by decide
private lemma k7_ext_c1 : allTree checkK7_503_5001 8 256 = true := by decide
private lemma k7_ext_c2 : allTree checkK7_503_5001 8 512 = true := by decide
private lemma k7_ext_c3 : allTree checkK7_503_5001 8 768 = true := by decide
private lemma k7_ext_c4 : allTree checkK7_503_5001 8 1024 = true := by decide
private lemma k7_ext_c5 : allTree checkK7_503_5001 8 1280 = true := by decide
private lemma k7_ext_c6 : allTree checkK7_503_5001 8 1536 = true := by decide
private lemma k7_ext_c7 : allTree checkK7_503_5001 8 1792 = true := by decide
private lemma k7_ext_c8 : allTree checkK7_503_5001 8 2048 = true := by decide

private lemma k7_ext_tail : allTree checkK7_503_5001 10 3072 = true := by decide

private lemma k7_ext_all_ok : allTree checkK7_503_5001 12 0 = true := by
  have c9 : allTree checkK7_503_5001 8 2304 = true := by decide
  have c10 : allTree checkK7_503_5001 8 2560 = true := by decide
  have c11 : allTree checkK7_503_5001 8 2816 = true := by decide
  have g0 : allTree checkK7_503_5001 9 0 = true := allTree_succ_intro k7_ext_c0 k7_ext_c1
  have g1 : allTree checkK7_503_5001 9 512 = true := allTree_succ_intro k7_ext_c2 k7_ext_c3
  have g2 : allTree checkK7_503_5001 9 1024 = true := allTree_succ_intro k7_ext_c4 k7_ext_c5
  have g3 : allTree checkK7_503_5001 9 1536 = true := allTree_succ_intro k7_ext_c6 k7_ext_c7
  have g4 : allTree checkK7_503_5001 9 2048 = true := allTree_succ_intro k7_ext_c8 c9
  have g5 : allTree checkK7_503_5001 9 2560 = true := allTree_succ_intro c10 c11
  have h0 : allTree checkK7_503_5001 10 0 = true := allTree_succ_intro g0 g1
  have h1 : allTree checkK7_503_5001 10 1024 = true := allTree_succ_intro g2 g3
  have h2 : allTree checkK7_503_5001 10 2048 = true := allTree_succ_intro g4 g5
  exact allTree_succ_intro (allTree_succ_intro h0 h1) (allTree_succ_intro h2 k7_ext_tail)

/-- Unbounded `C.K = 7` empty across `[503..5,001]` (`4,500` sign-cases). -/
theorem unbounded_seven_odd_step_503_to_5001_empty :
    ∀ a : ℕ, 503 ≤ a → a ≤ 5001 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 7 → False := by
  have hpow : (5001 : ℕ) ^ 7 < (2 ^ 256) ^ 2 := by
    calc (5001 : ℕ) ^ 7 < (2 ^ 13) ^ 7 := Nat.pow_lt_pow_left (by decide) (by decide)
      _ = 2 ^ 91 := by rw [← pow_mul]
      _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by decide)
      _ ≤ (2 ^ 256) ^ 2 := Nat.le_self_pow (by decide) _
  apply empty_fixedK_of_range 503 5001 7 4 (by decide) hpow (by decide) (by decide)
  intro a ha_lo ha_hi _
  let j := (a - 503) / 2
  have hj : j < 2 ^ 12 := by omega
  have ha_eq : 2 * j + 503 = a := by omega
  have hp := allTree_sound checkK7_503_5001 12 0 k7_ext_all_ok j hj
  rw [zero_add] at hp; dsimp [checkK7_503_5001] at hp; rw [ha_eq] at hp; simpa [ha_hi] using hp

/-- **§1b Complete Unbounded `C.K = 7` Across `[3..5,001]` (`5,000` Sign-Cases, ZERO PNT)**:
Across ALL `2,500` odd moduli `3 ≤ a ≤ 5,001` and BOTH signs `b ∈ {±1}` over ALL `x₀ ∈ ℕ`,
ONLY `3x - 1: {17, 25, 37, 55, 41, 61, 91}` exists (`0` for `3x+1` or ANY `a ≥ 5`)! -/
theorem unbounded_seven_odd_step_3_to_5001_complete :
    ∀ a : ℕ, 3 ≤ a → a ≤ 5001 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ c : SyrOddCycleAny a b 7,
        a = 3 ∧ b = -1 ∧
        ∃ i₀ : Fin 7, ∀ j : Fin 7,
          c.x (shiftIdx c.hk i₀ j.1) = [17, 25, 37, 55, 41, 61, 91][j.1] := by
  intro a ha3 ha5001 ha_odd b hb c
  by_cases ha501 : a ≤ 501
  · exact UnboundedFourToEightCyclesAndTwoHundredToThreeFiftyZeroPNT.unbounded_seven_odd_step_3_to_501_complete
      a ha3 ha501 ha_odd b hb (toFourEightC c)
  · exact False.elim (unbounded_seven_odd_step_503_to_5001_empty a (by omega) ha5001 ha_odd b hb c)

/-- Complete `AxbMCycle a b m` (`C.K = 7`) characterization across `[3..5,001]` (`5,000` Sign-Cases). -/
theorem unbounded_seven_odd_step_axbMCycle_3_to_5001 :
    (∀ a, 5 ≤ a → a ≤ 5001 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 7 →
      (∀ t, 0 < t → t < C.S → compIterPM a b t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) →
      False) ∧
    (∀ a, 3 ≤ a → a ≤ 5001 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 7 →
      C.t ⟨0, C.hm⟩ = 1 ∨
      (a = 3 ∧ b = -1 ∧ C.t ⟨0, C.hm⟩ ∈ [17, 25, 37, 55, 41, 61, 91])) := by
  refine ⟨?_, ?_⟩
  · intro a ha5 ha5001 ha_odd b hb m C hK hmin
    obtain ⟨c, _⟩ := axbMCycle_to_syrOddCycleAny_of_minPeriod (by omega) ha_odd hb C hmin
    rw [hK] at c
    have ha3 : 3 ≤ a := by omega
    obtain ⟨ha_eq, _⟩ := unbounded_seven_odd_step_3_to_5001_complete a ha3 ha5001 ha_odd b hb c
    omega
  · intro a ha3 ha5001 ha_odd b hb m C hK
    by_cases ha501 : a ≤ 501
    · exact UnboundedFourToEightCyclesAndTwoHundredToThreeFiftyZeroPNT.unbounded_seven_odd_step_axbMCycle_3_to_501.2.2
        a ha3 ha501 ha_odd b hb m C hK
    · obtain ⟨K_min, _, _, _, hK_eq, hdvd, _, c, hc0⟩ :=
        axbMCycle_to_syrOddCycleAny_minOrbit ha3 ha_odd hb C
      rw [hK] at hK_eq hdvd
      have hK_le7 : K_min ≤ 7 := Nat.le_of_dvd (by decide) hdvd
      have hK_cases : K_min = 1 ∨ K_min = 7 := by
        interval_cases K_min <;> (first | exact Or.inl rfl | exact Or.inr rfl | omega)
      rcases hK_cases with rfl | rfl
      · left; rw [← hc0]; exact (syrOddCycleAny_k1_min_one ha3 hb c).1
      · exact False.elim (unbounded_seven_odd_step_503_to_5001_empty a (by omega) ha5001 ha_odd b hb c)

end ExtendedK6AndK7Censuses


/-!
## §2. High-Base Direct-Return (`gcd(x, a) == 1`) Extensions: `7x ± 1 (≤ 500)` & `[21..29]x ± 1 (≤ 250)`
-/

section HighBaseDirectReturnExtensions


private def mac_7p (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) ((2, 196, 1)) ((3, 10976, 137))) (cond (Nat.ble r 6) ((1, 448, 9)) ((4, 4802, 137)))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) ((1, 28, 1)) ((2, 3136, 137))) (cond (Nat.ble r 14) ((4, 4802, 249)) ((5, 33614, 1999))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) ((3, 1372, 93)) ((5, 33614, 2521))) (cond (Nat.ble r 22) ((3, 686, 57)) ((3, 2744, 249)))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) ((3, 1372, 137)) ((4, 19208, 2041))) (cond (Nat.ble r 30) ((6, 235298, 26891)) ((5, 33614, 4099)))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) ((4, 4802, 627)) ((4, 19208, 2641))) (cond (Nat.ble r 38) ((2, 392, 57)) ((2, 98, 15)))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) ((1, 56, 9)) ((4, 9604, 1621))) (cond (Nat.ble r 46) ((4, 4802, 849)) ((3, 1372, 253))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) ((3, 2744, 529)) ((7, 1647086, 329417))) (cond (Nat.ble r 54) ((5, 33614, 6997)) ((2, 784, 169)))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) ((1, 112, 25)) ((4, 9604, 2221))) (cond (Nat.ble r 62) ((4, 4802, 1149)) ((5, 67228, 16601))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) ((2, 98, 25)) ((4, 9604, 2521))) (cond (Nat.ble r 70) ((2, 196, 53)) ((3, 686, 191)))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) ((0, 256, 73)) ((4, 4802, 1411))) (cond (Nat.ble r 78) ((3, 686, 207)) ((3, 2744, 849))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) ((2, 784, 249)) ((5, 67228, 21849))) (cond (Nat.ble r 86) ((3, 1372, 457)) ((4, 9604, 3273)))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) ((2, 392, 137)) ((6, 235298, 83829))) (cond (Nat.ble r 94) ((5, 33614, 12245)) ((3, 5488, 2041)))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) ((3, 686, 261)) ((6, 235298, 91179))) (cond (Nat.ble r 102) ((4, 4802, 1901)) ((3, 686, 277)))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) ((2, 196, 81)) ((4, 4802, 2011))) (cond (Nat.ble r 110) ((5, 33614, 14347)) ((2, 1568, 681))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) ((4, 9604, 4253)) ((5, 134456, 60505))) (cond (Nat.ble r 118) ((3, 2744, 1257)) ((4, 4802, 2237)))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) ((2, 196, 93)) ((4, 4802, 2311))) (cond (Nat.ble r 126) ((5, 33614, 16447)) ((4, 19208, 9545)))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) ((3, 686, 347)) ((4, 4802, 2461))) (cond (Nat.ble r 134) ((2, 98, 51)) ((3, 1372, 725)))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) ((2, 98, 53)) ((3, 686, 373))) (cond (Nat.ble r 142) ((3, 1372, 757)) ((4, 9604, 5373))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) ((4, 4802, 2727)) ((4, 38416, 22089))) (cond (Nat.ble r 150) ((2, 784, 457)) ((4, 4802, 2837)))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) ((4, 4802, 2881)) ((5, 33614, 20379))) (cond (Nat.ble r 158) ((5, 67228, 41297)) ((4, 9604, 5973)))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) ((3, 1372, 865)) ((5, 33614, 21429))) (cond (Nat.ble r 166) ((3, 686, 443)) ((1, 896, 585)))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) ((2, 98, 65)) ((5, 33614, 22481))) (cond (Nat.ble r 174) ((3, 2744, 1857)) ((4, 4802, 3287))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) ((4, 4802, 3327)) ((6, 470596, 329417))) (cond (Nat.ble r 182) ((4, 9604, 6801)) ((3, 686, 491)))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) ((2, 98, 71)) ((5, 33614, 24581))) (cond (Nat.ble r 190) ((3, 5488, 4057)) ((6, 235298, 175753))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) ((1, 224, 169)) ((5, 33614, 25631))) (cond (Nat.ble r 198) ((3, 686, 529)) ((2, 392, 305)))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) ((1, 14, 11)) ((3, 1372, 1089))) (cond (Nat.ble r 206) ((2, 1568, 1257)) ((4, 4802, 3887))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) ((3, 686, 561)) ((6, 235298, 194121))) (cond (Nat.ble r 214) ((4, 4802, 4001)) ((5, 33614, 28263)))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) ((3, 686, 583)) ((5, 67228, 57565))) (cond (Nat.ble r 222) ((4, 19208, 16601)) ((4, 4802, 4187)))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) ((2, 392, 345)) ((5, 67228, 59665))) (cond (Nat.ble r 230) ((3, 1372, 1229)) ((2, 196, 177)))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) ((3, 686, 627)) ((3, 2744, 2521))) (cond (Nat.ble r 238) ((4, 9604, 8901)) ((3, 686, 641))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) ((5, 33614, 31693)) ((6, 235298, 223533))) (cond (Nat.ble r 246) ((4, 4802, 4601)) ((3, 1372, 1325)))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) ((3, 686, 669)) ((3, 5488, 5385))) (cond (Nat.ble r 254) ((4, 9604, 9501)) ((5, 33614, 33511))))))))
private lemma check_mac_7p : checkMacTable 7 true mac_7p = true := by decide
private lemma hpow_7p : fastPowR 7 10 500 < (((2 ^ 256) ^ 2) ^ 2) ^ 2 := by decide


private def ksB_7p_big : List (ℕ × ℕ) := [(156, 611), (161, 2093), (182, 611), (187, 1565), (208, 611), (213, 1315), (234, 611), (239, 1168), (244, 9315), (260, 611), (265, 1072), (270, 3927), (286, 611), (291, 1005), (296, 2659), (312, 611), (317, 954), (322, 2093), (338, 611), (343, 915), (348, 1772), (353, 19597), (364, 611), (369, 884), (374, 1565), (379, 6257), (390, 611), (395, 859), (400, 1421), (405, 3927), (416, 611), (421, 838), (426, 1315), (431, 2959), (442, 611), (447, 820), (452, 1233), (457, 2428), (462, 46998), (468, 611), (473, 805), (478, 1168), (483, 2093), (488, 9315), (494, 611), (499, 792)]
private lemma ksB_7p_big_sort : strictSorted (ksB_7p_big.map Prod.fst) = true := by decide
private lemma ksB_7p_big_ok : ksB_7p_big.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 500 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 10 * 2 ^ 5)) &&
    checkBmin2048 7 true kb.2 kb.1) = true := by decide

private def chk_7p_big (j : ℕ) : Bool := checkDRChunk 7 true mac_7p ksB_7p_big 32 5 (j * 2 ^ 5)
private lemma dr_7p_big_c_0 : allTree chk_7p_big 0 0 = true := by decide
private lemma dr_7p_big_c_1 : allTree chk_7p_big 0 1 = true := by decide
private lemma dr_7p_big_c_2 : allTree chk_7p_big 0 2 = true := by decide
private lemma dr_7p_big_c_3 : allTree chk_7p_big 0 3 = true := by decide
private lemma dr_7p_big_c_4 : allTree chk_7p_big 0 4 = true := by decide
private lemma dr_7p_big_c_5 : allTree chk_7p_big 0 5 = true := by decide
private lemma dr_7p_big_c_6 : allTree chk_7p_big 0 6 = true := by decide
private lemma dr_7p_big_c_7 : allTree chk_7p_big 0 7 = true := by decide
private lemma dr_7p_big_c_8 : allTree chk_7p_big 0 8 = true := by decide
private lemma dr_7p_big_c_9 : allTree chk_7p_big 0 9 = true := by decide
private lemma dr_7p_big_c_10 : allTree chk_7p_big 0 10 = true := by decide
private lemma dr_7p_big_c_11 : allTree chk_7p_big 0 11 = true := by decide
private lemma dr_7p_big_c_12 : allTree chk_7p_big 0 12 = true := by decide
private lemma dr_7p_big_c_13 : allTree chk_7p_big 0 13 = true := by decide
private lemma dr_7p_big_c_14 : allTree chk_7p_big 0 14 = true := by decide
private lemma dr_7p_big_c_15 : allTree chk_7p_big 0 15 = true := by decide
private lemma dr_7p_big_c_16 : allTree chk_7p_big 0 16 = true := by decide
private lemma dr_7p_big_c_17 : allTree chk_7p_big 0 17 = true := by decide
private lemma dr_7p_big_c_18 : allTree chk_7p_big 0 18 = true := by decide
private lemma dr_7p_big_c_19 : allTree chk_7p_big 0 19 = true := by decide
private lemma dr_7p_big_c_20 : allTree chk_7p_big 0 20 = true := by decide
private lemma dr_7p_big_c_21 : allTree chk_7p_big 0 21 = true := by decide
private lemma dr_7p_big_c_22 : allTree chk_7p_big 0 22 = true := by decide
private lemma dr_7p_big_c_23 : allTree chk_7p_big 0 23 = true := by decide
private lemma dr_7p_big_c_24 : allTree chk_7p_big 0 24 = true := by decide
private lemma dr_7p_big_c_25 : allTree chk_7p_big 0 25 = true := by decide
private lemma dr_7p_big_c_26 : allTree chk_7p_big 0 26 = true := by decide
private lemma dr_7p_big_c_27 : allTree chk_7p_big 0 27 = true := by decide
private lemma dr_7p_big_c_28 : allTree chk_7p_big 0 28 = true := by decide
private lemma dr_7p_big_c_29 : allTree chk_7p_big 0 29 = true := by decide
private lemma dr_7p_big_c_30 : allTree chk_7p_big 0 30 = true := by decide
private lemma dr_7p_big_c_31 : allTree chk_7p_big 0 31 = true := by decide
private lemma dr_7p_big_c_32 : allTree chk_7p_big 0 32 = true := by decide
private lemma dr_7p_big_c_33 : allTree chk_7p_big 0 33 = true := by decide
private lemma dr_7p_big_c_34 : allTree chk_7p_big 0 34 = true := by decide
private lemma dr_7p_big_c_35 : allTree chk_7p_big 0 35 = true := by decide
private lemma dr_7p_big_c_36 : allTree chk_7p_big 0 36 = true := by decide
private lemma dr_7p_big_c_37 : allTree chk_7p_big 0 37 = true := by decide
private lemma dr_7p_big_c_38 : allTree chk_7p_big 0 38 = true := by decide
private lemma dr_7p_big_c_39 : allTree chk_7p_big 0 39 = true := by decide
private lemma dr_7p_big_c_40 : allTree chk_7p_big 0 40 = true := by decide
private lemma dr_7p_big_c_41 : allTree chk_7p_big 0 41 = true := by decide
private lemma dr_7p_big_c_42 : allTree chk_7p_big 0 42 = true := by decide
private lemma dr_7p_big_c_43 : allTree chk_7p_big 0 43 = true := by decide
private lemma dr_7p_big_c_44 : allTree chk_7p_big 0 44 = true := by decide
private lemma dr_7p_big_c_45 : allTree chk_7p_big 0 45 = true := by decide
private lemma dr_7p_big_c_46 : allTree chk_7p_big 0 46 = true := by decide
private lemma dr_7p_big_c_47 : allTree chk_7p_big 0 47 = true := by decide
private lemma dr_7p_big_c_48 : allTree chk_7p_big 0 48 = true := by decide
private lemma dr_7p_big_c_49 : allTree chk_7p_big 0 49 = true := by decide
private lemma dr_7p_big_c_50 : allTree chk_7p_big 0 50 = true := by decide
private lemma dr_7p_big_c_51 : allTree chk_7p_big 0 51 = true := by decide
private lemma dr_7p_big_c_52 : allTree chk_7p_big 0 52 = true := by decide
private lemma dr_7p_big_c_53 : allTree chk_7p_big 0 53 = true := by decide
private lemma dr_7p_big_c_54 : allTree chk_7p_big 0 54 = true := by decide
private lemma dr_7p_big_c_55 : allTree chk_7p_big 0 55 = true := by decide
private lemma dr_7p_big_c_56 : allTree chk_7p_big 0 56 = true := by decide
private lemma dr_7p_big_c_57 : allTree chk_7p_big 0 57 = true := by decide
private lemma dr_7p_big_c_58 : allTree chk_7p_big 0 58 = true := by decide
private lemma dr_7p_big_c_59 : allTree chk_7p_big 0 59 = true := by decide
private lemma dr_7p_big_c_60 : allTree chk_7p_big 0 60 = true := by decide
private lemma dr_7p_big_c_61 : allTree chk_7p_big 0 61 = true := by decide
private lemma dr_7p_big_c_62 : allTree chk_7p_big 0 62 = true := by decide
private lemma dr_7p_big_c_63 : allTree chk_7p_big 0 63 = true := by decide
private lemma dr_7p_big_c_64 : allTree chk_7p_big 0 64 = true := by decide
private lemma dr_7p_big_c_65 : allTree chk_7p_big 0 65 = true := by decide
private lemma dr_7p_big_c_66 : allTree chk_7p_big 0 66 = true := by decide
private lemma dr_7p_big_c_67 : allTree chk_7p_big 0 67 = true := by decide
private lemma dr_7p_big_c_68 : allTree chk_7p_big 0 68 = true := by decide
private lemma dr_7p_big_c_69 : allTree chk_7p_big 0 69 = true := by decide
private lemma dr_7p_big_c_70 : allTree chk_7p_big 0 70 = true := by decide
private lemma dr_7p_big_c_71 : allTree chk_7p_big 0 71 = true := by decide
private lemma dr_7p_big_c_72 : allTree chk_7p_big 0 72 = true := by decide
private lemma dr_7p_big_c_73 : allTree chk_7p_big 0 73 = true := by decide
private lemma dr_7p_big_c_74 : allTree chk_7p_big 0 74 = true := by decide
private lemma dr_7p_big_c_75 : allTree chk_7p_big 0 75 = true := by decide
private lemma dr_7p_big_c_76 : allTree chk_7p_big 0 76 = true := by decide
private lemma dr_7p_big_c_77 : allTree chk_7p_big 0 77 = true := by decide
private lemma dr_7p_big_c_78 : allTree chk_7p_big 0 78 = true := by decide
private lemma dr_7p_big_c_79 : allTree chk_7p_big 0 79 = true := by decide
private lemma dr_7p_big_c_80 : allTree chk_7p_big 0 80 = true := by decide
private lemma dr_7p_big_c_81 : allTree chk_7p_big 0 81 = true := by decide
private lemma dr_7p_big_c_82 : allTree chk_7p_big 0 82 = true := by decide
private lemma dr_7p_big_c_83 : allTree chk_7p_big 0 83 = true := by decide
private lemma dr_7p_big_c_84 : allTree chk_7p_big 0 84 = true := by decide
private lemma dr_7p_big_c_85 : allTree chk_7p_big 0 85 = true := by decide
private lemma dr_7p_big_c_86 : allTree chk_7p_big 0 86 = true := by decide
private lemma dr_7p_big_c_87 : allTree chk_7p_big 0 87 = true := by decide
private lemma dr_7p_big_c_88 : allTree chk_7p_big 0 88 = true := by decide
private lemma dr_7p_big_c_89 : allTree chk_7p_big 0 89 = true := by decide
private lemma dr_7p_big_c_90 : allTree chk_7p_big 0 90 = true := by decide
private lemma dr_7p_big_c_91 : allTree chk_7p_big 0 91 = true := by decide
private lemma dr_7p_big_c_92 : allTree chk_7p_big 0 92 = true := by decide
private lemma dr_7p_big_c_93 : allTree chk_7p_big 0 93 = true := by decide
private lemma dr_7p_big_c_94 : allTree chk_7p_big 0 94 = true := by decide
private lemma dr_7p_big_c_95 : allTree chk_7p_big 0 95 = true := by decide
private lemma dr_7p_big_c_96 : allTree chk_7p_big 0 96 = true := by decide
private lemma dr_7p_big_c_97 : allTree chk_7p_big 0 97 = true := by decide
private lemma dr_7p_big_c_98 : allTree chk_7p_big 0 98 = true := by decide
private lemma dr_7p_big_c_99 : allTree chk_7p_big 0 99 = true := by decide
private lemma dr_7p_big_c_100 : allTree chk_7p_big 0 100 = true := by decide
private lemma dr_7p_big_c_101 : allTree chk_7p_big 0 101 = true := by decide
private lemma dr_7p_big_c_102 : allTree chk_7p_big 0 102 = true := by decide
private lemma dr_7p_big_c_103 : allTree chk_7p_big 0 103 = true := by decide
private lemma dr_7p_big_c_104 : allTree chk_7p_big 0 104 = true := by decide
private lemma dr_7p_big_c_105 : allTree chk_7p_big 0 105 = true := by decide
private lemma dr_7p_big_c_106 : allTree chk_7p_big 0 106 = true := by decide
private lemma dr_7p_big_c_107 : allTree chk_7p_big 0 107 = true := by decide
private lemma dr_7p_big_c_108 : allTree chk_7p_big 0 108 = true := by decide
private lemma dr_7p_big_c_109 : allTree chk_7p_big 0 109 = true := by decide
private lemma dr_7p_big_c_110 : allTree chk_7p_big 0 110 = true := by decide
private lemma dr_7p_big_c_111 : allTree chk_7p_big 0 111 = true := by decide
private lemma dr_7p_big_c_112 : allTree chk_7p_big 0 112 = true := by decide
private lemma dr_7p_big_c_113 : allTree chk_7p_big 0 113 = true := by decide
private lemma dr_7p_big_c_114 : allTree chk_7p_big 0 114 = true := by decide
private lemma dr_7p_big_c_115 : allTree chk_7p_big 0 115 = true := by decide
private lemma dr_7p_big_c_116 : allTree chk_7p_big 0 116 = true := by decide
private lemma dr_7p_big_c_117 : allTree chk_7p_big 0 117 = true := by decide
private lemma dr_7p_big_c_118 : allTree chk_7p_big 0 118 = true := by decide
private lemma dr_7p_big_c_119 : allTree chk_7p_big 0 119 = true := by decide
private lemma dr_7p_big_c_120 : allTree chk_7p_big 0 120 = true := by decide
private lemma dr_7p_big_c_121 : allTree chk_7p_big 0 121 = true := by decide
private lemma dr_7p_big_c_122 : allTree chk_7p_big 0 122 = true := by decide
private lemma dr_7p_big_c_123 : allTree chk_7p_big 0 123 = true := by decide
private lemma dr_7p_big_c_124 : allTree chk_7p_big 0 124 = true := by decide
private lemma dr_7p_big_c_125 : allTree chk_7p_big 0 125 = true := by decide
private lemma dr_7p_big_c_126 : allTree chk_7p_big 0 126 = true := by decide
private lemma dr_7p_big_c_127 : allTree chk_7p_big 0 127 = true := by decide
private lemma dr_7p_big_c_128 : allTree chk_7p_big 0 128 = true := by decide
private lemma dr_7p_big_c_129 : allTree chk_7p_big 0 129 = true := by decide
private lemma dr_7p_big_c_130 : allTree chk_7p_big 0 130 = true := by decide
private lemma dr_7p_big_c_131 : allTree chk_7p_big 0 131 = true := by decide
private lemma dr_7p_big_c_132 : allTree chk_7p_big 0 132 = true := by decide
private lemma dr_7p_big_c_133 : allTree chk_7p_big 0 133 = true := by decide
private lemma dr_7p_big_c_134 : allTree chk_7p_big 0 134 = true := by decide
private lemma dr_7p_big_c_135 : allTree chk_7p_big 0 135 = true := by decide
private lemma dr_7p_big_c_136 : allTree chk_7p_big 0 136 = true := by decide
private lemma dr_7p_big_c_137 : allTree chk_7p_big 0 137 = true := by decide
private lemma dr_7p_big_c_138 : allTree chk_7p_big 0 138 = true := by decide
private lemma dr_7p_big_c_139 : allTree chk_7p_big 0 139 = true := by decide
private lemma dr_7p_big_c_140 : allTree chk_7p_big 0 140 = true := by decide
private lemma dr_7p_big_c_141 : allTree chk_7p_big 0 141 = true := by decide
private lemma dr_7p_big_c_142 : allTree chk_7p_big 0 142 = true := by decide
private lemma dr_7p_big_c_143 : allTree chk_7p_big 0 143 = true := by decide
private lemma dr_7p_big_c_144 : allTree chk_7p_big 0 144 = true := by decide
private lemma dr_7p_big_c_145 : allTree chk_7p_big 0 145 = true := by decide
private lemma dr_7p_big_c_146 : allTree chk_7p_big 0 146 = true := by decide
private lemma dr_7p_big_c_147 : allTree chk_7p_big 0 147 = true := by decide
private lemma dr_7p_big_c_148 : allTree chk_7p_big 0 148 = true := by decide
private lemma dr_7p_big_c_149 : allTree chk_7p_big 0 149 = true := by decide
private lemma dr_7p_big_c_150 : allTree chk_7p_big 0 150 = true := by decide
private lemma dr_7p_big_c_151 : allTree chk_7p_big 0 151 = true := by decide
private lemma dr_7p_big_c_152 : allTree chk_7p_big 0 152 = true := by decide
private lemma dr_7p_big_c_153 : allTree chk_7p_big 0 153 = true := by decide
private lemma dr_7p_big_c_154 : allTree chk_7p_big 0 154 = true := by decide
private lemma dr_7p_big_c_155 : allTree chk_7p_big 0 155 = true := by decide
private lemma dr_7p_big_c_156 : allTree chk_7p_big 0 156 = true := by decide
private lemma dr_7p_big_c_157 : allTree chk_7p_big 0 157 = true := by decide
private lemma dr_7p_big_c_158 : allTree chk_7p_big 0 158 = true := by decide
private lemma dr_7p_big_c_159 : allTree chk_7p_big 0 159 = true := by decide
private lemma dr_7p_big_c_160 : allTree chk_7p_big 0 160 = true := by decide
private lemma dr_7p_big_c_161 : allTree chk_7p_big 0 161 = true := by decide
private lemma dr_7p_big_c_162 : allTree chk_7p_big 0 162 = true := by decide
private lemma dr_7p_big_c_163 : allTree chk_7p_big 0 163 = true := by decide
private lemma dr_7p_big_c_164 : allTree chk_7p_big 0 164 = true := by decide
private lemma dr_7p_big_c_165 : allTree chk_7p_big 0 165 = true := by decide
private lemma dr_7p_big_c_166 : allTree chk_7p_big 0 166 = true := by decide
private lemma dr_7p_big_c_167 : allTree chk_7p_big 0 167 = true := by decide
private lemma dr_7p_big_c_168 : allTree chk_7p_big 0 168 = true := by decide
private lemma dr_7p_big_c_169 : allTree chk_7p_big 0 169 = true := by decide
private lemma dr_7p_big_c_170 : allTree chk_7p_big 0 170 = true := by decide
private lemma dr_7p_big_c_171 : allTree chk_7p_big 0 171 = true := by decide
private lemma dr_7p_big_c_172 : allTree chk_7p_big 0 172 = true := by decide
private lemma dr_7p_big_c_173 : allTree chk_7p_big 0 173 = true := by decide
private lemma dr_7p_big_c_174 : allTree chk_7p_big 0 174 = true := by decide
private lemma dr_7p_big_c_175 : allTree chk_7p_big 0 175 = true := by decide
private lemma dr_7p_big_c_176 : allTree chk_7p_big 0 176 = true := by decide
private lemma dr_7p_big_c_177 : allTree chk_7p_big 0 177 = true := by decide
private lemma dr_7p_big_c_178 : allTree chk_7p_big 0 178 = true := by decide
private lemma dr_7p_big_c_179 : allTree chk_7p_big 0 179 = true := by decide
private lemma dr_7p_big_c_180 : allTree chk_7p_big 0 180 = true := by decide
private lemma dr_7p_big_c_181 : allTree chk_7p_big 0 181 = true := by decide
private lemma dr_7p_big_c_182 : allTree chk_7p_big 0 182 = true := by decide
private lemma dr_7p_big_c_183 : allTree chk_7p_big 0 183 = true := by decide
private lemma dr_7p_big_c_184 : allTree chk_7p_big 0 184 = true := by decide
private lemma dr_7p_big_c_185 : allTree chk_7p_big 0 185 = true := by decide
private lemma dr_7p_big_c_186 : allTree chk_7p_big 0 186 = true := by decide
private lemma dr_7p_big_c_187 : allTree chk_7p_big 0 187 = true := by decide
private lemma dr_7p_big_c_188 : allTree chk_7p_big 0 188 = true := by decide
private lemma dr_7p_big_c_189 : allTree chk_7p_big 0 189 = true := by decide
private lemma dr_7p_big_c_190 : allTree chk_7p_big 0 190 = true := by decide
private lemma dr_7p_big_c_191 : allTree chk_7p_big 0 191 = true := by decide
private lemma dr_7p_big_c_192 : allTree chk_7p_big 0 192 = true := by decide
private lemma dr_7p_big_c_193 : allTree chk_7p_big 0 193 = true := by decide
private lemma dr_7p_big_c_194 : allTree chk_7p_big 0 194 = true := by decide
private lemma dr_7p_big_c_195 : allTree chk_7p_big 0 195 = true := by decide
private lemma dr_7p_big_c_196 : allTree chk_7p_big 0 196 = true := by decide
private lemma dr_7p_big_c_197 : allTree chk_7p_big 0 197 = true := by decide
private lemma dr_7p_big_c_198 : allTree chk_7p_big 0 198 = true := by decide
private lemma dr_7p_big_c_199 : allTree chk_7p_big 0 199 = true := by decide
private lemma dr_7p_big_c_200 : allTree chk_7p_big 0 200 = true := by decide
private lemma dr_7p_big_c_201 : allTree chk_7p_big 0 201 = true := by decide
private lemma dr_7p_big_c_202 : allTree chk_7p_big 0 202 = true := by decide
private lemma dr_7p_big_c_203 : allTree chk_7p_big 0 203 = true := by decide
private lemma dr_7p_big_c_204 : allTree chk_7p_big 0 204 = true := by decide
private lemma dr_7p_big_c_205 : allTree chk_7p_big 0 205 = true := by decide
private lemma dr_7p_big_c_206 : allTree chk_7p_big 0 206 = true := by decide
private lemma dr_7p_big_c_207 : allTree chk_7p_big 0 207 = true := by decide
private lemma dr_7p_big_c_208 : allTree chk_7p_big 0 208 = true := by decide
private lemma dr_7p_big_c_209 : allTree chk_7p_big 0 209 = true := by decide
private lemma dr_7p_big_c_210 : allTree chk_7p_big 0 210 = true := by decide
private lemma dr_7p_big_c_211 : allTree chk_7p_big 0 211 = true := by decide
private lemma dr_7p_big_c_212 : allTree chk_7p_big 0 212 = true := by decide
private lemma dr_7p_big_c_213 : allTree chk_7p_big 0 213 = true := by decide
private lemma dr_7p_big_c_214 : allTree chk_7p_big 0 214 = true := by decide
private lemma dr_7p_big_c_215 : allTree chk_7p_big 0 215 = true := by decide
private lemma dr_7p_big_c_216 : allTree chk_7p_big 0 216 = true := by decide
private lemma dr_7p_big_c_217 : allTree chk_7p_big 0 217 = true := by decide
private lemma dr_7p_big_c_218 : allTree chk_7p_big 0 218 = true := by decide
private lemma dr_7p_big_c_219 : allTree chk_7p_big 0 219 = true := by decide
private lemma dr_7p_big_c_220 : allTree chk_7p_big 0 220 = true := by decide
private lemma dr_7p_big_c_221 : allTree chk_7p_big 0 221 = true := by decide
private lemma dr_7p_big_c_222 : allTree chk_7p_big 0 222 = true := by decide
private lemma dr_7p_big_c_223 : allTree chk_7p_big 0 223 = true := by decide
private lemma dr_7p_big_c_224 : allTree chk_7p_big 0 224 = true := by decide
private lemma dr_7p_big_c_225 : allTree chk_7p_big 0 225 = true := by decide
private lemma dr_7p_big_c_226 : allTree chk_7p_big 0 226 = true := by decide
private lemma dr_7p_big_c_227 : allTree chk_7p_big 0 227 = true := by decide
private lemma dr_7p_big_c_228 : allTree chk_7p_big 0 228 = true := by decide
private lemma dr_7p_big_c_229 : allTree chk_7p_big 0 229 = true := by decide
private lemma dr_7p_big_c_230 : allTree chk_7p_big 0 230 = true := by decide
private lemma dr_7p_big_c_231 : allTree chk_7p_big 0 231 = true := by decide
private lemma dr_7p_big_c_232 : allTree chk_7p_big 0 232 = true := by decide
private lemma dr_7p_big_c_233 : allTree chk_7p_big 0 233 = true := by decide
private lemma dr_7p_big_c_234 : allTree chk_7p_big 0 234 = true := by decide
private lemma dr_7p_big_c_235 : allTree chk_7p_big 0 235 = true := by decide
private lemma dr_7p_big_c_236 : allTree chk_7p_big 0 236 = true := by decide
private lemma dr_7p_big_c_237 : allTree chk_7p_big 0 237 = true := by decide
private lemma dr_7p_big_c_238 : allTree chk_7p_big 0 238 = true := by decide
private lemma dr_7p_big_c_239 : allTree chk_7p_big 0 239 = true := by decide
private lemma dr_7p_big_c_240 : allTree chk_7p_big 0 240 = true := by decide
private lemma dr_7p_big_c_241 : allTree chk_7p_big 0 241 = true := by decide
private lemma dr_7p_big_c_242 : allTree chk_7p_big 0 242 = true := by decide
private lemma dr_7p_big_c_243 : allTree chk_7p_big 0 243 = true := by decide
private lemma dr_7p_big_c_244 : allTree chk_7p_big 0 244 = true := by decide
private lemma dr_7p_big_c_245 : allTree chk_7p_big 0 245 = true := by decide
private lemma dr_7p_big_c_246 : allTree chk_7p_big 0 246 = true := by decide
private lemma dr_7p_big_c_247 : allTree chk_7p_big 0 247 = true := by decide
private lemma dr_7p_big_c_248 : allTree chk_7p_big 0 248 = true := by decide
private lemma dr_7p_big_c_249 : allTree chk_7p_big 0 249 = true := by decide
private lemma dr_7p_big_c_250 : allTree chk_7p_big 0 250 = true := by decide
private lemma dr_7p_big_c_251 : allTree chk_7p_big 0 251 = true := by decide
private lemma dr_7p_big_c_252 : allTree chk_7p_big 0 252 = true := by decide
private lemma dr_7p_big_c_253 : allTree chk_7p_big 0 253 = true := by decide
private lemma dr_7p_big_c_254 : allTree chk_7p_big 0 254 = true := by decide
private lemma dr_7p_big_c_255 : allTree chk_7p_big 0 255 = true := by decide
private lemma dr_7p_big_c_256 : allTree chk_7p_big 0 256 = true := by decide
private lemma dr_7p_big_c_257 : allTree chk_7p_big 0 257 = true := by decide
private lemma dr_7p_big_c_258 : allTree chk_7p_big 0 258 = true := by decide
private lemma dr_7p_big_c_259 : allTree chk_7p_big 0 259 = true := by decide
private lemma dr_7p_big_c_260 : allTree chk_7p_big 0 260 = true := by decide
private lemma dr_7p_big_c_261 : allTree chk_7p_big 0 261 = true := by decide
private lemma dr_7p_big_c_262 : allTree chk_7p_big 0 262 = true := by decide
private lemma dr_7p_big_c_263 : allTree chk_7p_big 0 263 = true := by decide
private lemma dr_7p_big_c_264 : allTree chk_7p_big 0 264 = true := by decide
private lemma dr_7p_big_c_265 : allTree chk_7p_big 0 265 = true := by decide
private lemma dr_7p_big_c_266 : allTree chk_7p_big 0 266 = true := by decide
private lemma dr_7p_big_c_267 : allTree chk_7p_big 0 267 = true := by decide
private lemma dr_7p_big_c_268 : allTree chk_7p_big 0 268 = true := by decide
private lemma dr_7p_big_c_269 : allTree chk_7p_big 0 269 = true := by decide
private lemma dr_7p_big_c_270 : allTree chk_7p_big 0 270 = true := by decide
private lemma dr_7p_big_c_271 : allTree chk_7p_big 0 271 = true := by decide
private lemma dr_7p_big_c_272 : allTree chk_7p_big 0 272 = true := by decide
private lemma dr_7p_big_c_273 : allTree chk_7p_big 0 273 = true := by decide
private lemma dr_7p_big_c_274 : allTree chk_7p_big 0 274 = true := by decide
private lemma dr_7p_big_c_275 : allTree chk_7p_big 0 275 = true := by decide
private lemma dr_7p_big_c_276 : allTree chk_7p_big 0 276 = true := by decide
private lemma dr_7p_big_c_277 : allTree chk_7p_big 0 277 = true := by decide
private lemma dr_7p_big_c_278 : allTree chk_7p_big 0 278 = true := by decide
private lemma dr_7p_big_c_279 : allTree chk_7p_big 0 279 = true := by decide
private lemma dr_7p_big_c_280 : allTree chk_7p_big 0 280 = true := by decide
private lemma dr_7p_big_c_281 : allTree chk_7p_big 0 281 = true := by decide
private lemma dr_7p_big_c_282 : allTree chk_7p_big 0 282 = true := by decide
private lemma dr_7p_big_c_283 : allTree chk_7p_big 0 283 = true := by decide
private lemma dr_7p_big_c_284 : allTree chk_7p_big 0 284 = true := by decide
private lemma dr_7p_big_c_285 : allTree chk_7p_big 0 285 = true := by decide
private lemma dr_7p_big_c_286 : allTree chk_7p_big 0 286 = true := by decide
private lemma dr_7p_big_c_287 : allTree chk_7p_big 0 287 = true := by decide
private lemma dr_7p_big_c_288 : allTree chk_7p_big 0 288 = true := by decide
private lemma dr_7p_big_c_289 : allTree chk_7p_big 0 289 = true := by decide
private lemma dr_7p_big_c_290 : allTree chk_7p_big 0 290 = true := by decide
private lemma dr_7p_big_c_291 : allTree chk_7p_big 0 291 = true := by decide
private lemma dr_7p_big_c_292 : allTree chk_7p_big 0 292 = true := by decide
private lemma dr_7p_big_c_293 : allTree chk_7p_big 0 293 = true := by decide
private lemma dr_7p_big_c_294 : allTree chk_7p_big 0 294 = true := by decide
private lemma dr_7p_big_c_295 : allTree chk_7p_big 0 295 = true := by decide
private lemma dr_7p_big_c_296 : allTree chk_7p_big 0 296 = true := by decide
private lemma dr_7p_big_c_297 : allTree chk_7p_big 0 297 = true := by decide
private lemma dr_7p_big_c_298 : allTree chk_7p_big 0 298 = true := by decide
private lemma dr_7p_big_c_299 : allTree chk_7p_big 0 299 = true := by decide
private lemma dr_7p_big_c_300 : allTree chk_7p_big 0 300 = true := by decide
private lemma dr_7p_big_c_301 : allTree chk_7p_big 0 301 = true := by decide
private lemma dr_7p_big_c_302 : allTree chk_7p_big 0 302 = true := by decide
private lemma dr_7p_big_c_303 : allTree chk_7p_big 0 303 = true := by decide
private lemma dr_7p_big_c_304 : allTree chk_7p_big 0 304 = true := by decide
private lemma dr_7p_big_c_305 : allTree chk_7p_big 0 305 = true := by decide
private lemma dr_7p_big_c_306 : allTree chk_7p_big 0 306 = true := by decide
private lemma dr_7p_big_c_307 : allTree chk_7p_big 0 307 = true := by decide
private lemma dr_7p_big_c_308 : allTree chk_7p_big 0 308 = true := by decide
private lemma dr_7p_big_c_309 : allTree chk_7p_big 0 309 = true := by decide
private lemma dr_7p_big_c_310 : allTree chk_7p_big 0 310 = true := by decide
private lemma dr_7p_big_c_311 : allTree chk_7p_big 0 311 = true := by decide
private lemma dr_7p_big_c_312 : allTree chk_7p_big 0 312 = true := by decide
private lemma dr_7p_big_c_313 : allTree chk_7p_big 0 313 = true := by decide
private lemma dr_7p_big_c_314 : allTree chk_7p_big 0 314 = true := by decide
private lemma dr_7p_big_c_315 : allTree chk_7p_big 0 315 = true := by decide
private lemma dr_7p_big_c_316 : allTree chk_7p_big 0 316 = true := by decide
private lemma dr_7p_big_c_317 : allTree chk_7p_big 0 317 = true := by decide
private lemma dr_7p_big_c_318 : allTree chk_7p_big 0 318 = true := by decide
private lemma dr_7p_big_c_319 : allTree chk_7p_big 0 319 = true := by decide
private lemma dr_7p_big_c_320 : allTree chk_7p_big 0 320 = true := by decide
private lemma dr_7p_big_c_321 : allTree chk_7p_big 0 321 = true := by decide
private lemma dr_7p_big_c_322 : allTree chk_7p_big 0 322 = true := by decide
private lemma dr_7p_big_c_323 : allTree chk_7p_big 0 323 = true := by decide
private lemma dr_7p_big_c_324 : allTree chk_7p_big 0 324 = true := by decide
private lemma dr_7p_big_c_325 : allTree chk_7p_big 0 325 = true := by decide
private lemma dr_7p_big_c_326 : allTree chk_7p_big 0 326 = true := by decide
private lemma dr_7p_big_c_327 : allTree chk_7p_big 0 327 = true := by decide
private lemma dr_7p_big_c_328 : allTree chk_7p_big 0 328 = true := by decide
private lemma dr_7p_big_c_329 : allTree chk_7p_big 0 329 = true := by decide
private lemma dr_7p_big_c_330 : allTree chk_7p_big 0 330 = true := by decide
private lemma dr_7p_big_c_331 : allTree chk_7p_big 0 331 = true := by decide
private lemma dr_7p_big_c_332 : allTree chk_7p_big 0 332 = true := by decide
private lemma dr_7p_big_c_333 : allTree chk_7p_big 0 333 = true := by decide
private lemma dr_7p_big_c_334 : allTree chk_7p_big 0 334 = true := by decide
private lemma dr_7p_big_c_335 : allTree chk_7p_big 0 335 = true := by decide
private lemma dr_7p_big_c_336 : allTree chk_7p_big 0 336 = true := by decide
private lemma dr_7p_big_c_337 : allTree chk_7p_big 0 337 = true := by decide
private lemma dr_7p_big_c_338 : allTree chk_7p_big 0 338 = true := by decide
private lemma dr_7p_big_c_339 : allTree chk_7p_big 0 339 = true := by decide
private lemma dr_7p_big_c_340 : allTree chk_7p_big 0 340 = true := by decide
private lemma dr_7p_big_c_341 : allTree chk_7p_big 0 341 = true := by decide
private lemma dr_7p_big_c_342 : allTree chk_7p_big 0 342 = true := by decide
private lemma dr_7p_big_c_343 : allTree chk_7p_big 0 343 = true := by decide
private lemma dr_7p_big_c_344 : allTree chk_7p_big 0 344 = true := by decide
private lemma dr_7p_big_c_345 : allTree chk_7p_big 0 345 = true := by decide
private lemma dr_7p_big_c_346 : allTree chk_7p_big 0 346 = true := by decide
private lemma dr_7p_big_c_347 : allTree chk_7p_big 0 347 = true := by decide
private lemma dr_7p_big_c_348 : allTree chk_7p_big 0 348 = true := by decide
private lemma dr_7p_big_c_349 : allTree chk_7p_big 0 349 = true := by decide
private lemma dr_7p_big_c_350 : allTree chk_7p_big 0 350 = true := by decide
private lemma dr_7p_big_c_351 : allTree chk_7p_big 0 351 = true := by decide
private lemma dr_7p_big_c_352 : allTree chk_7p_big 0 352 = true := by decide
private lemma dr_7p_big_c_353 : allTree chk_7p_big 0 353 = true := by decide
private lemma dr_7p_big_c_354 : allTree chk_7p_big 0 354 = true := by decide
private lemma dr_7p_big_c_355 : allTree chk_7p_big 0 355 = true := by decide
private lemma dr_7p_big_c_356 : allTree chk_7p_big 0 356 = true := by decide
private lemma dr_7p_big_c_357 : allTree chk_7p_big 0 357 = true := by decide
private lemma dr_7p_big_c_358 : allTree chk_7p_big 0 358 = true := by decide
private lemma dr_7p_big_c_359 : allTree chk_7p_big 0 359 = true := by decide
private lemma dr_7p_big_c_360 : allTree chk_7p_big 0 360 = true := by decide
private lemma dr_7p_big_c_361 : allTree chk_7p_big 0 361 = true := by decide
private lemma dr_7p_big_c_362 : allTree chk_7p_big 0 362 = true := by decide
private lemma dr_7p_big_c_363 : allTree chk_7p_big 0 363 = true := by decide
private lemma dr_7p_big_c_364 : allTree chk_7p_big 0 364 = true := by decide
private lemma dr_7p_big_c_365 : allTree chk_7p_big 0 365 = true := by decide
private lemma dr_7p_big_c_366 : allTree chk_7p_big 0 366 = true := by decide
private lemma dr_7p_big_c_367 : allTree chk_7p_big 0 367 = true := by decide
private lemma dr_7p_big_c_368 : allTree chk_7p_big 0 368 = true := by decide
private lemma dr_7p_big_c_369 : allTree chk_7p_big 0 369 = true := by decide
private lemma dr_7p_big_c_370 : allTree chk_7p_big 0 370 = true := by decide
private lemma dr_7p_big_c_371 : allTree chk_7p_big 0 371 = true := by decide
private lemma dr_7p_big_c_372 : allTree chk_7p_big 0 372 = true := by decide
private lemma dr_7p_big_c_373 : allTree chk_7p_big 0 373 = true := by decide
private lemma dr_7p_big_c_374 : allTree chk_7p_big 0 374 = true := by decide
private lemma dr_7p_big_c_375 : allTree chk_7p_big 0 375 = true := by decide
private lemma dr_7p_big_c_376 : allTree chk_7p_big 0 376 = true := by decide
private lemma dr_7p_big_c_377 : allTree chk_7p_big 0 377 = true := by decide
private lemma dr_7p_big_c_378 : allTree chk_7p_big 0 378 = true := by decide
private lemma dr_7p_big_c_379 : allTree chk_7p_big 0 379 = true := by decide
private lemma dr_7p_big_c_380 : allTree chk_7p_big 0 380 = true := by decide
private lemma dr_7p_big_c_381 : allTree chk_7p_big 0 381 = true := by decide
private lemma dr_7p_big_c_382 : allTree chk_7p_big 0 382 = true := by decide
private lemma dr_7p_big_c_383 : allTree chk_7p_big 0 383 = true := by decide
private lemma dr_7p_big_c_384 : allTree chk_7p_big 0 384 = true := by decide
private lemma dr_7p_big_c_385 : allTree chk_7p_big 0 385 = true := by decide
private lemma dr_7p_big_c_386 : allTree chk_7p_big 0 386 = true := by decide
private lemma dr_7p_big_c_387 : allTree chk_7p_big 0 387 = true := by decide
private lemma dr_7p_big_c_388 : allTree chk_7p_big 0 388 = true := by decide
private lemma dr_7p_big_c_389 : allTree chk_7p_big 0 389 = true := by decide
private lemma dr_7p_big_c_390 : allTree chk_7p_big 0 390 = true := by decide
private lemma dr_7p_big_c_391 : allTree chk_7p_big 0 391 = true := by decide
private lemma dr_7p_big_c_392 : allTree chk_7p_big 0 392 = true := by decide
private lemma dr_7p_big_c_393 : allTree chk_7p_big 0 393 = true := by decide
private lemma dr_7p_big_c_394 : allTree chk_7p_big 0 394 = true := by decide
private lemma dr_7p_big_c_395 : allTree chk_7p_big 0 395 = true := by decide
private lemma dr_7p_big_c_396 : allTree chk_7p_big 0 396 = true := by decide
private lemma dr_7p_big_c_397 : allTree chk_7p_big 0 397 = true := by decide
private lemma dr_7p_big_c_398 : allTree chk_7p_big 0 398 = true := by decide
private lemma dr_7p_big_c_399 : allTree chk_7p_big 0 399 = true := by decide
private lemma dr_7p_big_c_400 : allTree chk_7p_big 0 400 = true := by decide
private lemma dr_7p_big_c_401 : allTree chk_7p_big 0 401 = true := by decide
private lemma dr_7p_big_c_402 : allTree chk_7p_big 0 402 = true := by decide
private lemma dr_7p_big_c_403 : allTree chk_7p_big 0 403 = true := by decide
private lemma dr_7p_big_c_404 : allTree chk_7p_big 0 404 = true := by decide
private lemma dr_7p_big_c_405 : allTree chk_7p_big 0 405 = true := by decide
private lemma dr_7p_big_c_406 : allTree chk_7p_big 0 406 = true := by decide
private lemma dr_7p_big_c_407 : allTree chk_7p_big 0 407 = true := by decide
private lemma dr_7p_big_c_408 : allTree chk_7p_big 0 408 = true := by decide
private lemma dr_7p_big_c_409 : allTree chk_7p_big 0 409 = true := by decide
private lemma dr_7p_big_c_410 : allTree chk_7p_big 0 410 = true := by decide
private lemma dr_7p_big_c_411 : allTree chk_7p_big 0 411 = true := by decide
private lemma dr_7p_big_c_412 : allTree chk_7p_big 0 412 = true := by decide
private lemma dr_7p_big_c_413 : allTree chk_7p_big 0 413 = true := by decide
private lemma dr_7p_big_c_414 : allTree chk_7p_big 0 414 = true := by decide
private lemma dr_7p_big_c_415 : allTree chk_7p_big 0 415 = true := by decide
private lemma dr_7p_big_c_416 : allTree chk_7p_big 0 416 = true := by decide
private lemma dr_7p_big_c_417 : allTree chk_7p_big 0 417 = true := by decide
private lemma dr_7p_big_c_418 : allTree chk_7p_big 0 418 = true := by decide
private lemma dr_7p_big_c_419 : allTree chk_7p_big 0 419 = true := by decide
private lemma dr_7p_big_c_420 : allTree chk_7p_big 0 420 = true := by decide
private lemma dr_7p_big_c_421 : allTree chk_7p_big 0 421 = true := by decide
private lemma dr_7p_big_c_422 : allTree chk_7p_big 0 422 = true := by decide
private lemma dr_7p_big_c_423 : allTree chk_7p_big 0 423 = true := by decide
private lemma dr_7p_big_c_424 : allTree chk_7p_big 0 424 = true := by decide
private lemma dr_7p_big_c_425 : allTree chk_7p_big 0 425 = true := by decide
private lemma dr_7p_big_c_426 : allTree chk_7p_big 0 426 = true := by decide
private lemma dr_7p_big_c_427 : allTree chk_7p_big 0 427 = true := by decide
private lemma dr_7p_big_c_428 : allTree chk_7p_big 0 428 = true := by decide
private lemma dr_7p_big_c_429 : allTree chk_7p_big 0 429 = true := by decide
private lemma dr_7p_big_c_430 : allTree chk_7p_big 0 430 = true := by decide
private lemma dr_7p_big_c_431 : allTree chk_7p_big 0 431 = true := by decide
private lemma dr_7p_big_c_432 : allTree chk_7p_big 0 432 = true := by decide
private lemma dr_7p_big_c_433 : allTree chk_7p_big 0 433 = true := by decide
private lemma dr_7p_big_c_434 : allTree chk_7p_big 0 434 = true := by decide
private lemma dr_7p_big_c_435 : allTree chk_7p_big 0 435 = true := by decide
private lemma dr_7p_big_c_436 : allTree chk_7p_big 0 436 = true := by decide
private lemma dr_7p_big_c_437 : allTree chk_7p_big 0 437 = true := by decide
private lemma dr_7p_big_c_438 : allTree chk_7p_big 0 438 = true := by decide
private lemma dr_7p_big_c_439 : allTree chk_7p_big 0 439 = true := by decide
private lemma dr_7p_big_c_440 : allTree chk_7p_big 0 440 = true := by decide
private lemma dr_7p_big_c_441 : allTree chk_7p_big 0 441 = true := by decide
private lemma dr_7p_big_c_442 : allTree chk_7p_big 0 442 = true := by decide
private lemma dr_7p_big_c_443 : allTree chk_7p_big 0 443 = true := by decide
private lemma dr_7p_big_c_444 : allTree chk_7p_big 0 444 = true := by decide
private lemma dr_7p_big_c_445 : allTree chk_7p_big 0 445 = true := by decide
private lemma dr_7p_big_c_446 : allTree chk_7p_big 0 446 = true := by decide
private lemma dr_7p_big_c_447 : allTree chk_7p_big 0 447 = true := by decide
private lemma dr_7p_big_c_448 : allTree chk_7p_big 0 448 = true := by decide
private lemma dr_7p_big_c_449 : allTree chk_7p_big 0 449 = true := by decide
private lemma dr_7p_big_c_450 : allTree chk_7p_big 0 450 = true := by decide
private lemma dr_7p_big_c_451 : allTree chk_7p_big 0 451 = true := by decide
private lemma dr_7p_big_c_452 : allTree chk_7p_big 0 452 = true := by decide
private lemma dr_7p_big_c_453 : allTree chk_7p_big 0 453 = true := by decide
private lemma dr_7p_big_c_454 : allTree chk_7p_big 0 454 = true := by decide
private lemma dr_7p_big_c_455 : allTree chk_7p_big 0 455 = true := by decide
private lemma dr_7p_big_c_456 : allTree chk_7p_big 0 456 = true := by decide
private lemma dr_7p_big_c_457 : allTree chk_7p_big 0 457 = true := by decide
private lemma dr_7p_big_c_458 : allTree chk_7p_big 0 458 = true := by decide
private lemma dr_7p_big_c_459 : allTree chk_7p_big 0 459 = true := by decide
private lemma dr_7p_big_c_460 : allTree chk_7p_big 0 460 = true := by decide
private lemma dr_7p_big_c_461 : allTree chk_7p_big 0 461 = true := by decide
private lemma dr_7p_big_c_462 : allTree chk_7p_big 0 462 = true := by decide
private lemma dr_7p_big_c_463 : allTree chk_7p_big 0 463 = true := by decide
private lemma dr_7p_big_c_464 : allTree chk_7p_big 0 464 = true := by decide
private lemma dr_7p_big_c_465 : allTree chk_7p_big 0 465 = true := by decide
private lemma dr_7p_big_c_466 : allTree chk_7p_big 0 466 = true := by decide
private lemma dr_7p_big_c_467 : allTree chk_7p_big 0 467 = true := by decide
private lemma dr_7p_big_c_468 : allTree chk_7p_big 0 468 = true := by decide
private lemma dr_7p_big_c_469 : allTree chk_7p_big 0 469 = true := by decide
private lemma dr_7p_big_c_470 : allTree chk_7p_big 0 470 = true := by decide
private lemma dr_7p_big_c_471 : allTree chk_7p_big 0 471 = true := by decide
private lemma dr_7p_big_c_472 : allTree chk_7p_big 0 472 = true := by decide
private lemma dr_7p_big_c_473 : allTree chk_7p_big 0 473 = true := by decide
private lemma dr_7p_big_c_474 : allTree chk_7p_big 0 474 = true := by decide
private lemma dr_7p_big_c_475 : allTree chk_7p_big 0 475 = true := by decide
private lemma dr_7p_big_c_476 : allTree chk_7p_big 0 476 = true := by decide
private lemma dr_7p_big_c_477 : allTree chk_7p_big 0 477 = true := by decide
private lemma dr_7p_big_c_478 : allTree chk_7p_big 0 478 = true := by decide
private lemma dr_7p_big_c_479 : allTree chk_7p_big 0 479 = true := by decide
private lemma dr_7p_big_c_480 : allTree chk_7p_big 0 480 = true := by decide
private lemma dr_7p_big_c_481 : allTree chk_7p_big 0 481 = true := by decide
private lemma dr_7p_big_c_482 : allTree chk_7p_big 0 482 = true := by decide
private lemma dr_7p_big_c_483 : allTree chk_7p_big 0 483 = true := by decide
private lemma dr_7p_big_c_484 : allTree chk_7p_big 0 484 = true := by decide
private lemma dr_7p_big_c_485 : allTree chk_7p_big 0 485 = true := by decide
private lemma dr_7p_big_c_486 : allTree chk_7p_big 0 486 = true := by decide
private lemma dr_7p_big_c_487 : allTree chk_7p_big 0 487 = true := by decide
private lemma dr_7p_big_c_488 : allTree chk_7p_big 0 488 = true := by decide
private lemma dr_7p_big_c_489 : allTree chk_7p_big 0 489 = true := by decide
private lemma dr_7p_big_c_490 : allTree chk_7p_big 0 490 = true := by decide
private lemma dr_7p_big_c_491 : allTree chk_7p_big 0 491 = true := by decide
private lemma dr_7p_big_c_492 : allTree chk_7p_big 0 492 = true := by decide
private lemma dr_7p_big_c_493 : allTree chk_7p_big 0 493 = true := by decide
private lemma dr_7p_big_c_494 : allTree chk_7p_big 0 494 = true := by decide
private lemma dr_7p_big_c_495 : allTree chk_7p_big 0 495 = true := by decide
private lemma dr_7p_big_c_496 : allTree chk_7p_big 0 496 = true := by decide
private lemma dr_7p_big_c_497 : allTree chk_7p_big 0 497 = true := by decide
private lemma dr_7p_big_c_498 : allTree chk_7p_big 0 498 = true := by decide
private lemma dr_7p_big_c_499 : allTree chk_7p_big 0 499 = true := by decide
private lemma dr_7p_big_c_500 : allTree chk_7p_big 0 500 = true := by decide
private lemma dr_7p_big_c_501 : allTree chk_7p_big 0 501 = true := by decide
private lemma dr_7p_big_c_502 : allTree chk_7p_big 0 502 = true := by decide
private lemma dr_7p_big_c_503 : allTree chk_7p_big 0 503 = true := by decide
private lemma dr_7p_big_c_504 : allTree chk_7p_big 0 504 = true := by decide
private lemma dr_7p_big_c_505 : allTree chk_7p_big 0 505 = true := by decide
private lemma dr_7p_big_c_506 : allTree chk_7p_big 0 506 = true := by decide
private lemma dr_7p_big_c_507 : allTree chk_7p_big 0 507 = true := by decide
private lemma dr_7p_big_c_508 : allTree chk_7p_big 0 508 = true := by decide
private lemma dr_7p_big_c_509 : allTree chk_7p_big 0 509 = true := by decide
private lemma dr_7p_big_c_510 : allTree chk_7p_big 0 510 = true := by decide
private lemma dr_7p_big_c_511 : allTree chk_7p_big 0 511 = true := by decide
private lemma dr_7p_big_c_512 : allTree chk_7p_big 0 512 = true := by decide
private lemma dr_7p_big_c_513 : allTree chk_7p_big 0 513 = true := by decide
private lemma dr_7p_big_c_514 : allTree chk_7p_big 0 514 = true := by decide
private lemma dr_7p_big_c_515 : allTree chk_7p_big 0 515 = true := by decide
private lemma dr_7p_big_c_516 : allTree chk_7p_big 0 516 = true := by decide
private lemma dr_7p_big_c_517 : allTree chk_7p_big 0 517 = true := by decide
private lemma dr_7p_big_c_518 : allTree chk_7p_big 0 518 = true := by decide
private lemma dr_7p_big_c_519 : allTree chk_7p_big 0 519 = true := by decide
private lemma dr_7p_big_c_520 : allTree chk_7p_big 0 520 = true := by decide
private lemma dr_7p_big_c_521 : allTree chk_7p_big 0 521 = true := by decide
private lemma dr_7p_big_c_522 : allTree chk_7p_big 0 522 = true := by decide
private lemma dr_7p_big_c_523 : allTree chk_7p_big 0 523 = true := by decide
private lemma dr_7p_big_c_524 : allTree chk_7p_big 0 524 = true := by decide
private lemma dr_7p_big_c_525 : allTree chk_7p_big 0 525 = true := by decide
private lemma dr_7p_big_c_526 : allTree chk_7p_big 0 526 = true := by decide
private lemma dr_7p_big_c_527 : allTree chk_7p_big 0 527 = true := by decide
private lemma dr_7p_big_c_528 : allTree chk_7p_big 0 528 = true := by decide
private lemma dr_7p_big_c_529 : allTree chk_7p_big 0 529 = true := by decide
private lemma dr_7p_big_c_530 : allTree chk_7p_big 0 530 = true := by decide
private lemma dr_7p_big_c_531 : allTree chk_7p_big 0 531 = true := by decide
private lemma dr_7p_big_c_532 : allTree chk_7p_big 0 532 = true := by decide
private lemma dr_7p_big_c_533 : allTree chk_7p_big 0 533 = true := by decide
private lemma dr_7p_big_c_534 : allTree chk_7p_big 0 534 = true := by decide
private lemma dr_7p_big_c_535 : allTree chk_7p_big 0 535 = true := by decide
private lemma dr_7p_big_c_536 : allTree chk_7p_big 0 536 = true := by decide
private lemma dr_7p_big_c_537 : allTree chk_7p_big 0 537 = true := by decide
private lemma dr_7p_big_c_538 : allTree chk_7p_big 0 538 = true := by decide
private lemma dr_7p_big_c_539 : allTree chk_7p_big 0 539 = true := by decide
private lemma dr_7p_big_c_540 : allTree chk_7p_big 0 540 = true := by decide
private lemma dr_7p_big_c_541 : allTree chk_7p_big 0 541 = true := by decide
private lemma dr_7p_big_c_542 : allTree chk_7p_big 0 542 = true := by decide
private lemma dr_7p_big_c_543 : allTree chk_7p_big 0 543 = true := by decide
private lemma dr_7p_big_c_544 : allTree chk_7p_big 0 544 = true := by decide
private lemma dr_7p_big_c_545 : allTree chk_7p_big 0 545 = true := by decide
private lemma dr_7p_big_c_546 : allTree chk_7p_big 0 546 = true := by decide
private lemma dr_7p_big_c_547 : allTree chk_7p_big 0 547 = true := by decide
private lemma dr_7p_big_c_548 : allTree chk_7p_big 0 548 = true := by decide
private lemma dr_7p_big_c_549 : allTree chk_7p_big 0 549 = true := by decide
private lemma dr_7p_big_c_550 : allTree chk_7p_big 0 550 = true := by decide
private lemma dr_7p_big_c_551 : allTree chk_7p_big 0 551 = true := by decide
private lemma dr_7p_big_c_552 : allTree chk_7p_big 0 552 = true := by decide
private lemma dr_7p_big_c_553 : allTree chk_7p_big 0 553 = true := by decide
private lemma dr_7p_big_c_554 : allTree chk_7p_big 0 554 = true := by decide
private lemma dr_7p_big_c_555 : allTree chk_7p_big 0 555 = true := by decide
private lemma dr_7p_big_c_556 : allTree chk_7p_big 0 556 = true := by decide
private lemma dr_7p_big_c_557 : allTree chk_7p_big 0 557 = true := by decide
private lemma dr_7p_big_c_558 : allTree chk_7p_big 0 558 = true := by decide
private lemma dr_7p_big_c_559 : allTree chk_7p_big 0 559 = true := by decide
private lemma dr_7p_big_c_560 : allTree chk_7p_big 0 560 = true := by decide
private lemma dr_7p_big_c_561 : allTree chk_7p_big 0 561 = true := by decide
private lemma dr_7p_big_c_562 : allTree chk_7p_big 0 562 = true := by decide
private lemma dr_7p_big_c_563 : allTree chk_7p_big 0 563 = true := by decide
private lemma dr_7p_big_c_564 : allTree chk_7p_big 0 564 = true := by decide
private lemma dr_7p_big_c_565 : allTree chk_7p_big 0 565 = true := by decide
private lemma dr_7p_big_c_566 : allTree chk_7p_big 0 566 = true := by decide
private lemma dr_7p_big_c_567 : allTree chk_7p_big 0 567 = true := by decide
private lemma dr_7p_big_c_568 : allTree chk_7p_big 0 568 = true := by decide
private lemma dr_7p_big_c_569 : allTree chk_7p_big 0 569 = true := by decide
private lemma dr_7p_big_c_570 : allTree chk_7p_big 0 570 = true := by decide
private lemma dr_7p_big_c_571 : allTree chk_7p_big 0 571 = true := by decide
private lemma dr_7p_big_c_572 : allTree chk_7p_big 0 572 = true := by decide
private lemma dr_7p_big_c_573 : allTree chk_7p_big 0 573 = true := by decide
private lemma dr_7p_big_c_574 : allTree chk_7p_big 0 574 = true := by decide
private lemma dr_7p_big_c_575 : allTree chk_7p_big 0 575 = true := by decide
private lemma dr_7p_big_c_576 : allTree chk_7p_big 0 576 = true := by decide
private lemma dr_7p_big_c_577 : allTree chk_7p_big 0 577 = true := by decide
private lemma dr_7p_big_c_578 : allTree chk_7p_big 0 578 = true := by decide
private lemma dr_7p_big_c_579 : allTree chk_7p_big 0 579 = true := by decide
private lemma dr_7p_big_c_580 : allTree chk_7p_big 0 580 = true := by decide
private lemma dr_7p_big_c_581 : allTree chk_7p_big 0 581 = true := by decide
private lemma dr_7p_big_c_582 : allTree chk_7p_big 0 582 = true := by decide
private lemma dr_7p_big_c_583 : allTree chk_7p_big 0 583 = true := by decide
private lemma dr_7p_big_c_584 : allTree chk_7p_big 0 584 = true := by decide
private lemma dr_7p_big_c_585 : allTree chk_7p_big 0 585 = true := by decide
private lemma dr_7p_big_c_586 : allTree chk_7p_big 0 586 = true := by decide
private lemma dr_7p_big_c_587 : allTree chk_7p_big 0 587 = true := by decide
private lemma dr_7p_big_c_588 : allTree chk_7p_big 0 588 = true := by decide
private lemma dr_7p_big_c_589 : allTree chk_7p_big 0 589 = true := by decide
private lemma dr_7p_big_c_590 : allTree chk_7p_big 0 590 = true := by decide
private lemma dr_7p_big_c_591 : allTree chk_7p_big 0 591 = true := by decide
private lemma dr_7p_big_c_592 : allTree chk_7p_big 0 592 = true := by decide
private lemma dr_7p_big_c_593 : allTree chk_7p_big 0 593 = true := by decide
private lemma dr_7p_big_c_594 : allTree chk_7p_big 0 594 = true := by decide
private lemma dr_7p_big_c_595 : allTree chk_7p_big 0 595 = true := by decide
private lemma dr_7p_big_c_596 : allTree chk_7p_big 0 596 = true := by decide
private lemma dr_7p_big_c_597 : allTree chk_7p_big 0 597 = true := by decide
private lemma dr_7p_big_c_598 : allTree chk_7p_big 0 598 = true := by decide
private lemma dr_7p_big_c_599 : allTree chk_7p_big 0 599 = true := by decide
private lemma dr_7p_big_c_600 : allTree chk_7p_big 0 600 = true := by decide
private lemma dr_7p_big_c_601 : allTree chk_7p_big 0 601 = true := by decide
private lemma dr_7p_big_c_602 : allTree chk_7p_big 0 602 = true := by decide
private lemma dr_7p_big_c_603 : allTree chk_7p_big 0 603 = true := by decide
private lemma dr_7p_big_c_604 : allTree chk_7p_big 0 604 = true := by decide
private lemma dr_7p_big_c_605 : allTree chk_7p_big 0 605 = true := by decide
private lemma dr_7p_big_c_606 : allTree chk_7p_big 0 606 = true := by decide
private lemma dr_7p_big_c_607 : allTree chk_7p_big 0 607 = true := by decide
private lemma dr_7p_big_c_608 : allTree chk_7p_big 0 608 = true := by decide
private lemma dr_7p_big_c_609 : allTree chk_7p_big 0 609 = true := by decide
private lemma dr_7p_big_c_610 : allTree chk_7p_big 0 610 = true := by decide
private lemma dr_7p_big_c_611 : allTree chk_7p_big 0 611 = true := by decide
private lemma dr_7p_big_c_612 : allTree chk_7p_big 0 612 = true := by decide
private lemma dr_7p_big_c_613 : allTree chk_7p_big 0 613 = true := by decide
private lemma dr_7p_big_c_614 : allTree chk_7p_big 0 614 = true := by decide
private lemma dr_7p_big_c_615 : allTree chk_7p_big 0 615 = true := by decide
private lemma dr_7p_big_c_616 : allTree chk_7p_big 0 616 = true := by decide
private lemma dr_7p_big_c_617 : allTree chk_7p_big 0 617 = true := by decide
private lemma dr_7p_big_c_618 : allTree chk_7p_big 0 618 = true := by decide
private lemma dr_7p_big_c_619 : allTree chk_7p_big 0 619 = true := by decide
private lemma dr_7p_big_c_620 : allTree chk_7p_big 0 620 = true := by decide
private lemma dr_7p_big_c_621 : allTree chk_7p_big 0 621 = true := by decide
private lemma dr_7p_big_c_622 : allTree chk_7p_big 0 622 = true := by decide
private lemma dr_7p_big_c_623 : allTree chk_7p_big 0 623 = true := by decide
private lemma dr_7p_big_c_624 : allTree chk_7p_big 0 624 = true := by decide
private lemma dr_7p_big_c_625 : allTree chk_7p_big 0 625 = true := by decide
private lemma dr_7p_big_c_626 : allTree chk_7p_big 0 626 = true := by decide
private lemma dr_7p_big_c_627 : allTree chk_7p_big 0 627 = true := by decide
private lemma dr_7p_big_c_628 : allTree chk_7p_big 0 628 = true := by decide
private lemma dr_7p_big_c_629 : allTree chk_7p_big 0 629 = true := by decide
private lemma dr_7p_big_c_630 : allTree chk_7p_big 0 630 = true := by decide
private lemma dr_7p_big_c_631 : allTree chk_7p_big 0 631 = true := by decide
private lemma dr_7p_big_c_632 : allTree chk_7p_big 0 632 = true := by decide
private lemma dr_7p_big_c_633 : allTree chk_7p_big 0 633 = true := by decide
private lemma dr_7p_big_c_634 : allTree chk_7p_big 0 634 = true := by decide
private lemma dr_7p_big_c_635 : allTree chk_7p_big 0 635 = true := by decide
private lemma dr_7p_big_c_636 : allTree chk_7p_big 0 636 = true := by decide
private lemma dr_7p_big_c_637 : allTree chk_7p_big 0 637 = true := by decide
private lemma dr_7p_big_c_638 : allTree chk_7p_big 0 638 = true := by decide
private lemma dr_7p_big_c_639 : allTree chk_7p_big 0 639 = true := by decide
private lemma dr_7p_big_c_640 : allTree chk_7p_big 0 640 = true := by decide
private lemma dr_7p_big_c_641 : allTree chk_7p_big 0 641 = true := by decide
private lemma dr_7p_big_c_642 : allTree chk_7p_big 0 642 = true := by decide
private lemma dr_7p_big_c_643 : allTree chk_7p_big 0 643 = true := by decide
private lemma dr_7p_big_c_644 : allTree chk_7p_big 0 644 = true := by decide
private lemma dr_7p_big_c_645 : allTree chk_7p_big 0 645 = true := by decide
private lemma dr_7p_big_c_646 : allTree chk_7p_big 0 646 = true := by decide
private lemma dr_7p_big_c_647 : allTree chk_7p_big 0 647 = true := by decide
private lemma dr_7p_big_c_648 : allTree chk_7p_big 0 648 = true := by decide
private lemma dr_7p_big_c_649 : allTree chk_7p_big 0 649 = true := by decide
private lemma dr_7p_big_c_650 : allTree chk_7p_big 0 650 = true := by decide
private lemma dr_7p_big_c_651 : allTree chk_7p_big 0 651 = true := by decide
private lemma dr_7p_big_c_652 : allTree chk_7p_big 0 652 = true := by decide
private lemma dr_7p_big_c_653 : allTree chk_7p_big 0 653 = true := by decide
private lemma dr_7p_big_c_654 : allTree chk_7p_big 0 654 = true := by decide
private lemma dr_7p_big_c_655 : allTree chk_7p_big 0 655 = true := by decide
private lemma dr_7p_big_c_656 : allTree chk_7p_big 0 656 = true := by decide
private lemma dr_7p_big_c_657 : allTree chk_7p_big 0 657 = true := by decide
private lemma dr_7p_big_c_658 : allTree chk_7p_big 0 658 = true := by decide
private lemma dr_7p_big_c_659 : allTree chk_7p_big 0 659 = true := by decide
private lemma dr_7p_big_c_660 : allTree chk_7p_big 0 660 = true := by decide
private lemma dr_7p_big_c_661 : allTree chk_7p_big 0 661 = true := by decide
private lemma dr_7p_big_c_662 : allTree chk_7p_big 0 662 = true := by decide
private lemma dr_7p_big_c_663 : allTree chk_7p_big 0 663 = true := by decide
private lemma dr_7p_big_c_664 : allTree chk_7p_big 0 664 = true := by decide
private lemma dr_7p_big_c_665 : allTree chk_7p_big 0 665 = true := by decide
private lemma dr_7p_big_c_666 : allTree chk_7p_big 0 666 = true := by decide
private lemma dr_7p_big_c_667 : allTree chk_7p_big 0 667 = true := by decide
private lemma dr_7p_big_c_668 : allTree chk_7p_big 0 668 = true := by decide
private lemma dr_7p_big_c_669 : allTree chk_7p_big 0 669 = true := by decide
private lemma dr_7p_big_c_670 : allTree chk_7p_big 0 670 = true := by decide
private lemma dr_7p_big_c_671 : allTree chk_7p_big 0 671 = true := by decide
private lemma dr_7p_big_c_672 : allTree chk_7p_big 0 672 = true := by decide
private lemma dr_7p_big_c_673 : allTree chk_7p_big 0 673 = true := by decide
private lemma dr_7p_big_c_674 : allTree chk_7p_big 0 674 = true := by decide
private lemma dr_7p_big_c_675 : allTree chk_7p_big 0 675 = true := by decide
private lemma dr_7p_big_c_676 : allTree chk_7p_big 0 676 = true := by decide
private lemma dr_7p_big_c_677 : allTree chk_7p_big 0 677 = true := by decide
private lemma dr_7p_big_c_678 : allTree chk_7p_big 0 678 = true := by decide
private lemma dr_7p_big_c_679 : allTree chk_7p_big 0 679 = true := by decide
private lemma dr_7p_big_c_680 : allTree chk_7p_big 0 680 = true := by decide
private lemma dr_7p_big_c_681 : allTree chk_7p_big 0 681 = true := by decide
private lemma dr_7p_big_c_682 : allTree chk_7p_big 0 682 = true := by decide
private lemma dr_7p_big_c_683 : allTree chk_7p_big 0 683 = true := by decide
private lemma dr_7p_big_c_684 : allTree chk_7p_big 0 684 = true := by decide
private lemma dr_7p_big_c_685 : allTree chk_7p_big 0 685 = true := by decide
private lemma dr_7p_big_c_686 : allTree chk_7p_big 0 686 = true := by decide
private lemma dr_7p_big_c_687 : allTree chk_7p_big 0 687 = true := by decide
private lemma dr_7p_big_c_688 : allTree chk_7p_big 0 688 = true := by decide
private lemma dr_7p_big_c_689 : allTree chk_7p_big 0 689 = true := by decide
private lemma dr_7p_big_c_690 : allTree chk_7p_big 0 690 = true := by decide
private lemma dr_7p_big_c_691 : allTree chk_7p_big 0 691 = true := by decide
private lemma dr_7p_big_c_692 : allTree chk_7p_big 0 692 = true := by decide
private lemma dr_7p_big_c_693 : allTree chk_7p_big 0 693 = true := by decide
private lemma dr_7p_big_c_694 : allTree chk_7p_big 0 694 = true := by decide
private lemma dr_7p_big_c_695 : allTree chk_7p_big 0 695 = true := by decide
private lemma dr_7p_big_c_696 : allTree chk_7p_big 0 696 = true := by decide
private lemma dr_7p_big_c_697 : allTree chk_7p_big 0 697 = true := by decide
private lemma dr_7p_big_c_698 : allTree chk_7p_big 0 698 = true := by decide
private lemma dr_7p_big_c_699 : allTree chk_7p_big 0 699 = true := by decide
private lemma dr_7p_big_c_700 : allTree chk_7p_big 0 700 = true := by decide
private lemma dr_7p_big_c_701 : allTree chk_7p_big 0 701 = true := by decide
private lemma dr_7p_big_c_702 : allTree chk_7p_big 0 702 = true := by decide
private lemma dr_7p_big_c_703 : allTree chk_7p_big 0 703 = true := by decide
private lemma dr_7p_big_c_704 : allTree chk_7p_big 0 704 = true := by decide
private lemma dr_7p_big_c_705 : allTree chk_7p_big 0 705 = true := by decide
private lemma dr_7p_big_c_706 : allTree chk_7p_big 0 706 = true := by decide
private lemma dr_7p_big_c_707 : allTree chk_7p_big 0 707 = true := by decide
private lemma dr_7p_big_c_708 : allTree chk_7p_big 0 708 = true := by decide
private lemma dr_7p_big_c_709 : allTree chk_7p_big 0 709 = true := by decide
private lemma dr_7p_big_c_710 : allTree chk_7p_big 0 710 = true := by decide
private lemma dr_7p_big_c_711 : allTree chk_7p_big 0 711 = true := by decide
private lemma dr_7p_big_c_712 : allTree chk_7p_big 0 712 = true := by decide
private lemma dr_7p_big_c_713 : allTree chk_7p_big 0 713 = true := by decide
private lemma dr_7p_big_c_714 : allTree chk_7p_big 0 714 = true := by decide
private lemma dr_7p_big_c_715 : allTree chk_7p_big 0 715 = true := by decide
private lemma dr_7p_big_c_716 : allTree chk_7p_big 0 716 = true := by decide
private lemma dr_7p_big_c_717 : allTree chk_7p_big 0 717 = true := by decide
private lemma dr_7p_big_c_718 : allTree chk_7p_big 0 718 = true := by decide
private lemma dr_7p_big_c_719 : allTree chk_7p_big 0 719 = true := by decide
private lemma dr_7p_big_c_720 : allTree chk_7p_big 0 720 = true := by decide
private lemma dr_7p_big_c_721 : allTree chk_7p_big 0 721 = true := by decide
private lemma dr_7p_big_c_722 : allTree chk_7p_big 0 722 = true := by decide
private lemma dr_7p_big_c_723 : allTree chk_7p_big 0 723 = true := by decide
private lemma dr_7p_big_c_724 : allTree chk_7p_big 0 724 = true := by decide
private lemma dr_7p_big_c_725 : allTree chk_7p_big 0 725 = true := by decide
private lemma dr_7p_big_c_726 : allTree chk_7p_big 0 726 = true := by decide
private lemma dr_7p_big_c_727 : allTree chk_7p_big 0 727 = true := by decide
private lemma dr_7p_big_c_728 : allTree chk_7p_big 0 728 = true := by decide
private lemma dr_7p_big_c_729 : allTree chk_7p_big 0 729 = true := by decide
private lemma dr_7p_big_c_730 : allTree chk_7p_big 0 730 = true := by decide
private lemma dr_7p_big_c_731 : allTree chk_7p_big 0 731 = true := by decide
private lemma dr_7p_big_c_732 : allTree chk_7p_big 0 732 = true := by decide
private lemma dr_7p_big_c_733 : allTree chk_7p_big 0 733 = true := by decide
private lemma dr_7p_big_c_734 : allTree chk_7p_big 0 734 = true := by decide
private lemma dr_7p_big_emp_d0_735 : allTree chk_7p_big 0 735 = true := by decide
private lemma dr_7p_big_emp_d5_736 : allTree chk_7p_big 5 736 = true := by decide
private lemma dr_7p_big_emp_d8_768 : allTree chk_7p_big 8 768 = true := by decide
private lemma dr_7p_big_chunks_ok : allTree chk_7p_big 10 0 = true := by
  have n_d1_0 : allTree chk_7p_big 1 0 = true := allTree_succ_intro dr_7p_big_c_0 dr_7p_big_c_1
  have n_d1_2 : allTree chk_7p_big 1 2 = true := allTree_succ_intro dr_7p_big_c_2 dr_7p_big_c_3
  have n_d2_0 : allTree chk_7p_big 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_7p_big 1 4 = true := allTree_succ_intro dr_7p_big_c_4 dr_7p_big_c_5
  have n_d1_6 : allTree chk_7p_big 1 6 = true := allTree_succ_intro dr_7p_big_c_6 dr_7p_big_c_7
  have n_d2_4 : allTree chk_7p_big 2 4 = true := allTree_succ_intro n_d1_4 n_d1_6
  have n_d3_0 : allTree chk_7p_big 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  have n_d1_8 : allTree chk_7p_big 1 8 = true := allTree_succ_intro dr_7p_big_c_8 dr_7p_big_c_9
  have n_d1_10 : allTree chk_7p_big 1 10 = true := allTree_succ_intro dr_7p_big_c_10 dr_7p_big_c_11
  have n_d2_8 : allTree chk_7p_big 2 8 = true := allTree_succ_intro n_d1_8 n_d1_10
  have n_d1_12 : allTree chk_7p_big 1 12 = true := allTree_succ_intro dr_7p_big_c_12 dr_7p_big_c_13
  have n_d1_14 : allTree chk_7p_big 1 14 = true := allTree_succ_intro dr_7p_big_c_14 dr_7p_big_c_15
  have n_d2_12 : allTree chk_7p_big 2 12 = true := allTree_succ_intro n_d1_12 n_d1_14
  have n_d3_8 : allTree chk_7p_big 3 8 = true := allTree_succ_intro n_d2_8 n_d2_12
  have n_d4_0 : allTree chk_7p_big 4 0 = true := allTree_succ_intro n_d3_0 n_d3_8
  have n_d1_16 : allTree chk_7p_big 1 16 = true := allTree_succ_intro dr_7p_big_c_16 dr_7p_big_c_17
  have n_d1_18 : allTree chk_7p_big 1 18 = true := allTree_succ_intro dr_7p_big_c_18 dr_7p_big_c_19
  have n_d2_16 : allTree chk_7p_big 2 16 = true := allTree_succ_intro n_d1_16 n_d1_18
  have n_d1_20 : allTree chk_7p_big 1 20 = true := allTree_succ_intro dr_7p_big_c_20 dr_7p_big_c_21
  have n_d1_22 : allTree chk_7p_big 1 22 = true := allTree_succ_intro dr_7p_big_c_22 dr_7p_big_c_23
  have n_d2_20 : allTree chk_7p_big 2 20 = true := allTree_succ_intro n_d1_20 n_d1_22
  have n_d3_16 : allTree chk_7p_big 3 16 = true := allTree_succ_intro n_d2_16 n_d2_20
  have n_d1_24 : allTree chk_7p_big 1 24 = true := allTree_succ_intro dr_7p_big_c_24 dr_7p_big_c_25
  have n_d1_26 : allTree chk_7p_big 1 26 = true := allTree_succ_intro dr_7p_big_c_26 dr_7p_big_c_27
  have n_d2_24 : allTree chk_7p_big 2 24 = true := allTree_succ_intro n_d1_24 n_d1_26
  have n_d1_28 : allTree chk_7p_big 1 28 = true := allTree_succ_intro dr_7p_big_c_28 dr_7p_big_c_29
  have n_d1_30 : allTree chk_7p_big 1 30 = true := allTree_succ_intro dr_7p_big_c_30 dr_7p_big_c_31
  have n_d2_28 : allTree chk_7p_big 2 28 = true := allTree_succ_intro n_d1_28 n_d1_30
  have n_d3_24 : allTree chk_7p_big 3 24 = true := allTree_succ_intro n_d2_24 n_d2_28
  have n_d4_16 : allTree chk_7p_big 4 16 = true := allTree_succ_intro n_d3_16 n_d3_24
  have n_d5_0 : allTree chk_7p_big 5 0 = true := allTree_succ_intro n_d4_0 n_d4_16
  have n_d1_32 : allTree chk_7p_big 1 32 = true := allTree_succ_intro dr_7p_big_c_32 dr_7p_big_c_33
  have n_d1_34 : allTree chk_7p_big 1 34 = true := allTree_succ_intro dr_7p_big_c_34 dr_7p_big_c_35
  have n_d2_32 : allTree chk_7p_big 2 32 = true := allTree_succ_intro n_d1_32 n_d1_34
  have n_d1_36 : allTree chk_7p_big 1 36 = true := allTree_succ_intro dr_7p_big_c_36 dr_7p_big_c_37
  have n_d1_38 : allTree chk_7p_big 1 38 = true := allTree_succ_intro dr_7p_big_c_38 dr_7p_big_c_39
  have n_d2_36 : allTree chk_7p_big 2 36 = true := allTree_succ_intro n_d1_36 n_d1_38
  have n_d3_32 : allTree chk_7p_big 3 32 = true := allTree_succ_intro n_d2_32 n_d2_36
  have n_d1_40 : allTree chk_7p_big 1 40 = true := allTree_succ_intro dr_7p_big_c_40 dr_7p_big_c_41
  have n_d1_42 : allTree chk_7p_big 1 42 = true := allTree_succ_intro dr_7p_big_c_42 dr_7p_big_c_43
  have n_d2_40 : allTree chk_7p_big 2 40 = true := allTree_succ_intro n_d1_40 n_d1_42
  have n_d1_44 : allTree chk_7p_big 1 44 = true := allTree_succ_intro dr_7p_big_c_44 dr_7p_big_c_45
  have n_d1_46 : allTree chk_7p_big 1 46 = true := allTree_succ_intro dr_7p_big_c_46 dr_7p_big_c_47
  have n_d2_44 : allTree chk_7p_big 2 44 = true := allTree_succ_intro n_d1_44 n_d1_46
  have n_d3_40 : allTree chk_7p_big 3 40 = true := allTree_succ_intro n_d2_40 n_d2_44
  have n_d4_32 : allTree chk_7p_big 4 32 = true := allTree_succ_intro n_d3_32 n_d3_40
  have n_d1_48 : allTree chk_7p_big 1 48 = true := allTree_succ_intro dr_7p_big_c_48 dr_7p_big_c_49
  have n_d1_50 : allTree chk_7p_big 1 50 = true := allTree_succ_intro dr_7p_big_c_50 dr_7p_big_c_51
  have n_d2_48 : allTree chk_7p_big 2 48 = true := allTree_succ_intro n_d1_48 n_d1_50
  have n_d1_52 : allTree chk_7p_big 1 52 = true := allTree_succ_intro dr_7p_big_c_52 dr_7p_big_c_53
  have n_d1_54 : allTree chk_7p_big 1 54 = true := allTree_succ_intro dr_7p_big_c_54 dr_7p_big_c_55
  have n_d2_52 : allTree chk_7p_big 2 52 = true := allTree_succ_intro n_d1_52 n_d1_54
  have n_d3_48 : allTree chk_7p_big 3 48 = true := allTree_succ_intro n_d2_48 n_d2_52
  have n_d1_56 : allTree chk_7p_big 1 56 = true := allTree_succ_intro dr_7p_big_c_56 dr_7p_big_c_57
  have n_d1_58 : allTree chk_7p_big 1 58 = true := allTree_succ_intro dr_7p_big_c_58 dr_7p_big_c_59
  have n_d2_56 : allTree chk_7p_big 2 56 = true := allTree_succ_intro n_d1_56 n_d1_58
  have n_d1_60 : allTree chk_7p_big 1 60 = true := allTree_succ_intro dr_7p_big_c_60 dr_7p_big_c_61
  have n_d1_62 : allTree chk_7p_big 1 62 = true := allTree_succ_intro dr_7p_big_c_62 dr_7p_big_c_63
  have n_d2_60 : allTree chk_7p_big 2 60 = true := allTree_succ_intro n_d1_60 n_d1_62
  have n_d3_56 : allTree chk_7p_big 3 56 = true := allTree_succ_intro n_d2_56 n_d2_60
  have n_d4_48 : allTree chk_7p_big 4 48 = true := allTree_succ_intro n_d3_48 n_d3_56
  have n_d5_32 : allTree chk_7p_big 5 32 = true := allTree_succ_intro n_d4_32 n_d4_48
  have n_d6_0 : allTree chk_7p_big 6 0 = true := allTree_succ_intro n_d5_0 n_d5_32
  have n_d1_64 : allTree chk_7p_big 1 64 = true := allTree_succ_intro dr_7p_big_c_64 dr_7p_big_c_65
  have n_d1_66 : allTree chk_7p_big 1 66 = true := allTree_succ_intro dr_7p_big_c_66 dr_7p_big_c_67
  have n_d2_64 : allTree chk_7p_big 2 64 = true := allTree_succ_intro n_d1_64 n_d1_66
  have n_d1_68 : allTree chk_7p_big 1 68 = true := allTree_succ_intro dr_7p_big_c_68 dr_7p_big_c_69
  have n_d1_70 : allTree chk_7p_big 1 70 = true := allTree_succ_intro dr_7p_big_c_70 dr_7p_big_c_71
  have n_d2_68 : allTree chk_7p_big 2 68 = true := allTree_succ_intro n_d1_68 n_d1_70
  have n_d3_64 : allTree chk_7p_big 3 64 = true := allTree_succ_intro n_d2_64 n_d2_68
  have n_d1_72 : allTree chk_7p_big 1 72 = true := allTree_succ_intro dr_7p_big_c_72 dr_7p_big_c_73
  have n_d1_74 : allTree chk_7p_big 1 74 = true := allTree_succ_intro dr_7p_big_c_74 dr_7p_big_c_75
  have n_d2_72 : allTree chk_7p_big 2 72 = true := allTree_succ_intro n_d1_72 n_d1_74
  have n_d1_76 : allTree chk_7p_big 1 76 = true := allTree_succ_intro dr_7p_big_c_76 dr_7p_big_c_77
  have n_d1_78 : allTree chk_7p_big 1 78 = true := allTree_succ_intro dr_7p_big_c_78 dr_7p_big_c_79
  have n_d2_76 : allTree chk_7p_big 2 76 = true := allTree_succ_intro n_d1_76 n_d1_78
  have n_d3_72 : allTree chk_7p_big 3 72 = true := allTree_succ_intro n_d2_72 n_d2_76
  have n_d4_64 : allTree chk_7p_big 4 64 = true := allTree_succ_intro n_d3_64 n_d3_72
  have n_d1_80 : allTree chk_7p_big 1 80 = true := allTree_succ_intro dr_7p_big_c_80 dr_7p_big_c_81
  have n_d1_82 : allTree chk_7p_big 1 82 = true := allTree_succ_intro dr_7p_big_c_82 dr_7p_big_c_83
  have n_d2_80 : allTree chk_7p_big 2 80 = true := allTree_succ_intro n_d1_80 n_d1_82
  have n_d1_84 : allTree chk_7p_big 1 84 = true := allTree_succ_intro dr_7p_big_c_84 dr_7p_big_c_85
  have n_d1_86 : allTree chk_7p_big 1 86 = true := allTree_succ_intro dr_7p_big_c_86 dr_7p_big_c_87
  have n_d2_84 : allTree chk_7p_big 2 84 = true := allTree_succ_intro n_d1_84 n_d1_86
  have n_d3_80 : allTree chk_7p_big 3 80 = true := allTree_succ_intro n_d2_80 n_d2_84
  have n_d1_88 : allTree chk_7p_big 1 88 = true := allTree_succ_intro dr_7p_big_c_88 dr_7p_big_c_89
  have n_d1_90 : allTree chk_7p_big 1 90 = true := allTree_succ_intro dr_7p_big_c_90 dr_7p_big_c_91
  have n_d2_88 : allTree chk_7p_big 2 88 = true := allTree_succ_intro n_d1_88 n_d1_90
  have n_d1_92 : allTree chk_7p_big 1 92 = true := allTree_succ_intro dr_7p_big_c_92 dr_7p_big_c_93
  have n_d1_94 : allTree chk_7p_big 1 94 = true := allTree_succ_intro dr_7p_big_c_94 dr_7p_big_c_95
  have n_d2_92 : allTree chk_7p_big 2 92 = true := allTree_succ_intro n_d1_92 n_d1_94
  have n_d3_88 : allTree chk_7p_big 3 88 = true := allTree_succ_intro n_d2_88 n_d2_92
  have n_d4_80 : allTree chk_7p_big 4 80 = true := allTree_succ_intro n_d3_80 n_d3_88
  have n_d5_64 : allTree chk_7p_big 5 64 = true := allTree_succ_intro n_d4_64 n_d4_80
  have n_d1_96 : allTree chk_7p_big 1 96 = true := allTree_succ_intro dr_7p_big_c_96 dr_7p_big_c_97
  have n_d1_98 : allTree chk_7p_big 1 98 = true := allTree_succ_intro dr_7p_big_c_98 dr_7p_big_c_99
  have n_d2_96 : allTree chk_7p_big 2 96 = true := allTree_succ_intro n_d1_96 n_d1_98
  have n_d1_100 : allTree chk_7p_big 1 100 = true := allTree_succ_intro dr_7p_big_c_100 dr_7p_big_c_101
  have n_d1_102 : allTree chk_7p_big 1 102 = true := allTree_succ_intro dr_7p_big_c_102 dr_7p_big_c_103
  have n_d2_100 : allTree chk_7p_big 2 100 = true := allTree_succ_intro n_d1_100 n_d1_102
  have n_d3_96 : allTree chk_7p_big 3 96 = true := allTree_succ_intro n_d2_96 n_d2_100
  have n_d1_104 : allTree chk_7p_big 1 104 = true := allTree_succ_intro dr_7p_big_c_104 dr_7p_big_c_105
  have n_d1_106 : allTree chk_7p_big 1 106 = true := allTree_succ_intro dr_7p_big_c_106 dr_7p_big_c_107
  have n_d2_104 : allTree chk_7p_big 2 104 = true := allTree_succ_intro n_d1_104 n_d1_106
  have n_d1_108 : allTree chk_7p_big 1 108 = true := allTree_succ_intro dr_7p_big_c_108 dr_7p_big_c_109
  have n_d1_110 : allTree chk_7p_big 1 110 = true := allTree_succ_intro dr_7p_big_c_110 dr_7p_big_c_111
  have n_d2_108 : allTree chk_7p_big 2 108 = true := allTree_succ_intro n_d1_108 n_d1_110
  have n_d3_104 : allTree chk_7p_big 3 104 = true := allTree_succ_intro n_d2_104 n_d2_108
  have n_d4_96 : allTree chk_7p_big 4 96 = true := allTree_succ_intro n_d3_96 n_d3_104
  have n_d1_112 : allTree chk_7p_big 1 112 = true := allTree_succ_intro dr_7p_big_c_112 dr_7p_big_c_113
  have n_d1_114 : allTree chk_7p_big 1 114 = true := allTree_succ_intro dr_7p_big_c_114 dr_7p_big_c_115
  have n_d2_112 : allTree chk_7p_big 2 112 = true := allTree_succ_intro n_d1_112 n_d1_114
  have n_d1_116 : allTree chk_7p_big 1 116 = true := allTree_succ_intro dr_7p_big_c_116 dr_7p_big_c_117
  have n_d1_118 : allTree chk_7p_big 1 118 = true := allTree_succ_intro dr_7p_big_c_118 dr_7p_big_c_119
  have n_d2_116 : allTree chk_7p_big 2 116 = true := allTree_succ_intro n_d1_116 n_d1_118
  have n_d3_112 : allTree chk_7p_big 3 112 = true := allTree_succ_intro n_d2_112 n_d2_116
  have n_d1_120 : allTree chk_7p_big 1 120 = true := allTree_succ_intro dr_7p_big_c_120 dr_7p_big_c_121
  have n_d1_122 : allTree chk_7p_big 1 122 = true := allTree_succ_intro dr_7p_big_c_122 dr_7p_big_c_123
  have n_d2_120 : allTree chk_7p_big 2 120 = true := allTree_succ_intro n_d1_120 n_d1_122
  have n_d1_124 : allTree chk_7p_big 1 124 = true := allTree_succ_intro dr_7p_big_c_124 dr_7p_big_c_125
  have n_d1_126 : allTree chk_7p_big 1 126 = true := allTree_succ_intro dr_7p_big_c_126 dr_7p_big_c_127
  have n_d2_124 : allTree chk_7p_big 2 124 = true := allTree_succ_intro n_d1_124 n_d1_126
  have n_d3_120 : allTree chk_7p_big 3 120 = true := allTree_succ_intro n_d2_120 n_d2_124
  have n_d4_112 : allTree chk_7p_big 4 112 = true := allTree_succ_intro n_d3_112 n_d3_120
  have n_d5_96 : allTree chk_7p_big 5 96 = true := allTree_succ_intro n_d4_96 n_d4_112
  have n_d6_64 : allTree chk_7p_big 6 64 = true := allTree_succ_intro n_d5_64 n_d5_96
  have n_d7_0 : allTree chk_7p_big 7 0 = true := allTree_succ_intro n_d6_0 n_d6_64
  have n_d1_128 : allTree chk_7p_big 1 128 = true := allTree_succ_intro dr_7p_big_c_128 dr_7p_big_c_129
  have n_d1_130 : allTree chk_7p_big 1 130 = true := allTree_succ_intro dr_7p_big_c_130 dr_7p_big_c_131
  have n_d2_128 : allTree chk_7p_big 2 128 = true := allTree_succ_intro n_d1_128 n_d1_130
  have n_d1_132 : allTree chk_7p_big 1 132 = true := allTree_succ_intro dr_7p_big_c_132 dr_7p_big_c_133
  have n_d1_134 : allTree chk_7p_big 1 134 = true := allTree_succ_intro dr_7p_big_c_134 dr_7p_big_c_135
  have n_d2_132 : allTree chk_7p_big 2 132 = true := allTree_succ_intro n_d1_132 n_d1_134
  have n_d3_128 : allTree chk_7p_big 3 128 = true := allTree_succ_intro n_d2_128 n_d2_132
  have n_d1_136 : allTree chk_7p_big 1 136 = true := allTree_succ_intro dr_7p_big_c_136 dr_7p_big_c_137
  have n_d1_138 : allTree chk_7p_big 1 138 = true := allTree_succ_intro dr_7p_big_c_138 dr_7p_big_c_139
  have n_d2_136 : allTree chk_7p_big 2 136 = true := allTree_succ_intro n_d1_136 n_d1_138
  have n_d1_140 : allTree chk_7p_big 1 140 = true := allTree_succ_intro dr_7p_big_c_140 dr_7p_big_c_141
  have n_d1_142 : allTree chk_7p_big 1 142 = true := allTree_succ_intro dr_7p_big_c_142 dr_7p_big_c_143
  have n_d2_140 : allTree chk_7p_big 2 140 = true := allTree_succ_intro n_d1_140 n_d1_142
  have n_d3_136 : allTree chk_7p_big 3 136 = true := allTree_succ_intro n_d2_136 n_d2_140
  have n_d4_128 : allTree chk_7p_big 4 128 = true := allTree_succ_intro n_d3_128 n_d3_136
  have n_d1_144 : allTree chk_7p_big 1 144 = true := allTree_succ_intro dr_7p_big_c_144 dr_7p_big_c_145
  have n_d1_146 : allTree chk_7p_big 1 146 = true := allTree_succ_intro dr_7p_big_c_146 dr_7p_big_c_147
  have n_d2_144 : allTree chk_7p_big 2 144 = true := allTree_succ_intro n_d1_144 n_d1_146
  have n_d1_148 : allTree chk_7p_big 1 148 = true := allTree_succ_intro dr_7p_big_c_148 dr_7p_big_c_149
  have n_d1_150 : allTree chk_7p_big 1 150 = true := allTree_succ_intro dr_7p_big_c_150 dr_7p_big_c_151
  have n_d2_148 : allTree chk_7p_big 2 148 = true := allTree_succ_intro n_d1_148 n_d1_150
  have n_d3_144 : allTree chk_7p_big 3 144 = true := allTree_succ_intro n_d2_144 n_d2_148
  have n_d1_152 : allTree chk_7p_big 1 152 = true := allTree_succ_intro dr_7p_big_c_152 dr_7p_big_c_153
  have n_d1_154 : allTree chk_7p_big 1 154 = true := allTree_succ_intro dr_7p_big_c_154 dr_7p_big_c_155
  have n_d2_152 : allTree chk_7p_big 2 152 = true := allTree_succ_intro n_d1_152 n_d1_154
  have n_d1_156 : allTree chk_7p_big 1 156 = true := allTree_succ_intro dr_7p_big_c_156 dr_7p_big_c_157
  have n_d1_158 : allTree chk_7p_big 1 158 = true := allTree_succ_intro dr_7p_big_c_158 dr_7p_big_c_159
  have n_d2_156 : allTree chk_7p_big 2 156 = true := allTree_succ_intro n_d1_156 n_d1_158
  have n_d3_152 : allTree chk_7p_big 3 152 = true := allTree_succ_intro n_d2_152 n_d2_156
  have n_d4_144 : allTree chk_7p_big 4 144 = true := allTree_succ_intro n_d3_144 n_d3_152
  have n_d5_128 : allTree chk_7p_big 5 128 = true := allTree_succ_intro n_d4_128 n_d4_144
  have n_d1_160 : allTree chk_7p_big 1 160 = true := allTree_succ_intro dr_7p_big_c_160 dr_7p_big_c_161
  have n_d1_162 : allTree chk_7p_big 1 162 = true := allTree_succ_intro dr_7p_big_c_162 dr_7p_big_c_163
  have n_d2_160 : allTree chk_7p_big 2 160 = true := allTree_succ_intro n_d1_160 n_d1_162
  have n_d1_164 : allTree chk_7p_big 1 164 = true := allTree_succ_intro dr_7p_big_c_164 dr_7p_big_c_165
  have n_d1_166 : allTree chk_7p_big 1 166 = true := allTree_succ_intro dr_7p_big_c_166 dr_7p_big_c_167
  have n_d2_164 : allTree chk_7p_big 2 164 = true := allTree_succ_intro n_d1_164 n_d1_166
  have n_d3_160 : allTree chk_7p_big 3 160 = true := allTree_succ_intro n_d2_160 n_d2_164
  have n_d1_168 : allTree chk_7p_big 1 168 = true := allTree_succ_intro dr_7p_big_c_168 dr_7p_big_c_169
  have n_d1_170 : allTree chk_7p_big 1 170 = true := allTree_succ_intro dr_7p_big_c_170 dr_7p_big_c_171
  have n_d2_168 : allTree chk_7p_big 2 168 = true := allTree_succ_intro n_d1_168 n_d1_170
  have n_d1_172 : allTree chk_7p_big 1 172 = true := allTree_succ_intro dr_7p_big_c_172 dr_7p_big_c_173
  have n_d1_174 : allTree chk_7p_big 1 174 = true := allTree_succ_intro dr_7p_big_c_174 dr_7p_big_c_175
  have n_d2_172 : allTree chk_7p_big 2 172 = true := allTree_succ_intro n_d1_172 n_d1_174
  have n_d3_168 : allTree chk_7p_big 3 168 = true := allTree_succ_intro n_d2_168 n_d2_172
  have n_d4_160 : allTree chk_7p_big 4 160 = true := allTree_succ_intro n_d3_160 n_d3_168
  have n_d1_176 : allTree chk_7p_big 1 176 = true := allTree_succ_intro dr_7p_big_c_176 dr_7p_big_c_177
  have n_d1_178 : allTree chk_7p_big 1 178 = true := allTree_succ_intro dr_7p_big_c_178 dr_7p_big_c_179
  have n_d2_176 : allTree chk_7p_big 2 176 = true := allTree_succ_intro n_d1_176 n_d1_178
  have n_d1_180 : allTree chk_7p_big 1 180 = true := allTree_succ_intro dr_7p_big_c_180 dr_7p_big_c_181
  have n_d1_182 : allTree chk_7p_big 1 182 = true := allTree_succ_intro dr_7p_big_c_182 dr_7p_big_c_183
  have n_d2_180 : allTree chk_7p_big 2 180 = true := allTree_succ_intro n_d1_180 n_d1_182
  have n_d3_176 : allTree chk_7p_big 3 176 = true := allTree_succ_intro n_d2_176 n_d2_180
  have n_d1_184 : allTree chk_7p_big 1 184 = true := allTree_succ_intro dr_7p_big_c_184 dr_7p_big_c_185
  have n_d1_186 : allTree chk_7p_big 1 186 = true := allTree_succ_intro dr_7p_big_c_186 dr_7p_big_c_187
  have n_d2_184 : allTree chk_7p_big 2 184 = true := allTree_succ_intro n_d1_184 n_d1_186
  have n_d1_188 : allTree chk_7p_big 1 188 = true := allTree_succ_intro dr_7p_big_c_188 dr_7p_big_c_189
  have n_d1_190 : allTree chk_7p_big 1 190 = true := allTree_succ_intro dr_7p_big_c_190 dr_7p_big_c_191
  have n_d2_188 : allTree chk_7p_big 2 188 = true := allTree_succ_intro n_d1_188 n_d1_190
  have n_d3_184 : allTree chk_7p_big 3 184 = true := allTree_succ_intro n_d2_184 n_d2_188
  have n_d4_176 : allTree chk_7p_big 4 176 = true := allTree_succ_intro n_d3_176 n_d3_184
  have n_d5_160 : allTree chk_7p_big 5 160 = true := allTree_succ_intro n_d4_160 n_d4_176
  have n_d6_128 : allTree chk_7p_big 6 128 = true := allTree_succ_intro n_d5_128 n_d5_160
  have n_d1_192 : allTree chk_7p_big 1 192 = true := allTree_succ_intro dr_7p_big_c_192 dr_7p_big_c_193
  have n_d1_194 : allTree chk_7p_big 1 194 = true := allTree_succ_intro dr_7p_big_c_194 dr_7p_big_c_195
  have n_d2_192 : allTree chk_7p_big 2 192 = true := allTree_succ_intro n_d1_192 n_d1_194
  have n_d1_196 : allTree chk_7p_big 1 196 = true := allTree_succ_intro dr_7p_big_c_196 dr_7p_big_c_197
  have n_d1_198 : allTree chk_7p_big 1 198 = true := allTree_succ_intro dr_7p_big_c_198 dr_7p_big_c_199
  have n_d2_196 : allTree chk_7p_big 2 196 = true := allTree_succ_intro n_d1_196 n_d1_198
  have n_d3_192 : allTree chk_7p_big 3 192 = true := allTree_succ_intro n_d2_192 n_d2_196
  have n_d1_200 : allTree chk_7p_big 1 200 = true := allTree_succ_intro dr_7p_big_c_200 dr_7p_big_c_201
  have n_d1_202 : allTree chk_7p_big 1 202 = true := allTree_succ_intro dr_7p_big_c_202 dr_7p_big_c_203
  have n_d2_200 : allTree chk_7p_big 2 200 = true := allTree_succ_intro n_d1_200 n_d1_202
  have n_d1_204 : allTree chk_7p_big 1 204 = true := allTree_succ_intro dr_7p_big_c_204 dr_7p_big_c_205
  have n_d1_206 : allTree chk_7p_big 1 206 = true := allTree_succ_intro dr_7p_big_c_206 dr_7p_big_c_207
  have n_d2_204 : allTree chk_7p_big 2 204 = true := allTree_succ_intro n_d1_204 n_d1_206
  have n_d3_200 : allTree chk_7p_big 3 200 = true := allTree_succ_intro n_d2_200 n_d2_204
  have n_d4_192 : allTree chk_7p_big 4 192 = true := allTree_succ_intro n_d3_192 n_d3_200
  have n_d1_208 : allTree chk_7p_big 1 208 = true := allTree_succ_intro dr_7p_big_c_208 dr_7p_big_c_209
  have n_d1_210 : allTree chk_7p_big 1 210 = true := allTree_succ_intro dr_7p_big_c_210 dr_7p_big_c_211
  have n_d2_208 : allTree chk_7p_big 2 208 = true := allTree_succ_intro n_d1_208 n_d1_210
  have n_d1_212 : allTree chk_7p_big 1 212 = true := allTree_succ_intro dr_7p_big_c_212 dr_7p_big_c_213
  have n_d1_214 : allTree chk_7p_big 1 214 = true := allTree_succ_intro dr_7p_big_c_214 dr_7p_big_c_215
  have n_d2_212 : allTree chk_7p_big 2 212 = true := allTree_succ_intro n_d1_212 n_d1_214
  have n_d3_208 : allTree chk_7p_big 3 208 = true := allTree_succ_intro n_d2_208 n_d2_212
  have n_d1_216 : allTree chk_7p_big 1 216 = true := allTree_succ_intro dr_7p_big_c_216 dr_7p_big_c_217
  have n_d1_218 : allTree chk_7p_big 1 218 = true := allTree_succ_intro dr_7p_big_c_218 dr_7p_big_c_219
  have n_d2_216 : allTree chk_7p_big 2 216 = true := allTree_succ_intro n_d1_216 n_d1_218
  have n_d1_220 : allTree chk_7p_big 1 220 = true := allTree_succ_intro dr_7p_big_c_220 dr_7p_big_c_221
  have n_d1_222 : allTree chk_7p_big 1 222 = true := allTree_succ_intro dr_7p_big_c_222 dr_7p_big_c_223
  have n_d2_220 : allTree chk_7p_big 2 220 = true := allTree_succ_intro n_d1_220 n_d1_222
  have n_d3_216 : allTree chk_7p_big 3 216 = true := allTree_succ_intro n_d2_216 n_d2_220
  have n_d4_208 : allTree chk_7p_big 4 208 = true := allTree_succ_intro n_d3_208 n_d3_216
  have n_d5_192 : allTree chk_7p_big 5 192 = true := allTree_succ_intro n_d4_192 n_d4_208
  have n_d1_224 : allTree chk_7p_big 1 224 = true := allTree_succ_intro dr_7p_big_c_224 dr_7p_big_c_225
  have n_d1_226 : allTree chk_7p_big 1 226 = true := allTree_succ_intro dr_7p_big_c_226 dr_7p_big_c_227
  have n_d2_224 : allTree chk_7p_big 2 224 = true := allTree_succ_intro n_d1_224 n_d1_226
  have n_d1_228 : allTree chk_7p_big 1 228 = true := allTree_succ_intro dr_7p_big_c_228 dr_7p_big_c_229
  have n_d1_230 : allTree chk_7p_big 1 230 = true := allTree_succ_intro dr_7p_big_c_230 dr_7p_big_c_231
  have n_d2_228 : allTree chk_7p_big 2 228 = true := allTree_succ_intro n_d1_228 n_d1_230
  have n_d3_224 : allTree chk_7p_big 3 224 = true := allTree_succ_intro n_d2_224 n_d2_228
  have n_d1_232 : allTree chk_7p_big 1 232 = true := allTree_succ_intro dr_7p_big_c_232 dr_7p_big_c_233
  have n_d1_234 : allTree chk_7p_big 1 234 = true := allTree_succ_intro dr_7p_big_c_234 dr_7p_big_c_235
  have n_d2_232 : allTree chk_7p_big 2 232 = true := allTree_succ_intro n_d1_232 n_d1_234
  have n_d1_236 : allTree chk_7p_big 1 236 = true := allTree_succ_intro dr_7p_big_c_236 dr_7p_big_c_237
  have n_d1_238 : allTree chk_7p_big 1 238 = true := allTree_succ_intro dr_7p_big_c_238 dr_7p_big_c_239
  have n_d2_236 : allTree chk_7p_big 2 236 = true := allTree_succ_intro n_d1_236 n_d1_238
  have n_d3_232 : allTree chk_7p_big 3 232 = true := allTree_succ_intro n_d2_232 n_d2_236
  have n_d4_224 : allTree chk_7p_big 4 224 = true := allTree_succ_intro n_d3_224 n_d3_232
  have n_d1_240 : allTree chk_7p_big 1 240 = true := allTree_succ_intro dr_7p_big_c_240 dr_7p_big_c_241
  have n_d1_242 : allTree chk_7p_big 1 242 = true := allTree_succ_intro dr_7p_big_c_242 dr_7p_big_c_243
  have n_d2_240 : allTree chk_7p_big 2 240 = true := allTree_succ_intro n_d1_240 n_d1_242
  have n_d1_244 : allTree chk_7p_big 1 244 = true := allTree_succ_intro dr_7p_big_c_244 dr_7p_big_c_245
  have n_d1_246 : allTree chk_7p_big 1 246 = true := allTree_succ_intro dr_7p_big_c_246 dr_7p_big_c_247
  have n_d2_244 : allTree chk_7p_big 2 244 = true := allTree_succ_intro n_d1_244 n_d1_246
  have n_d3_240 : allTree chk_7p_big 3 240 = true := allTree_succ_intro n_d2_240 n_d2_244
  have n_d1_248 : allTree chk_7p_big 1 248 = true := allTree_succ_intro dr_7p_big_c_248 dr_7p_big_c_249
  have n_d1_250 : allTree chk_7p_big 1 250 = true := allTree_succ_intro dr_7p_big_c_250 dr_7p_big_c_251
  have n_d2_248 : allTree chk_7p_big 2 248 = true := allTree_succ_intro n_d1_248 n_d1_250
  have n_d1_252 : allTree chk_7p_big 1 252 = true := allTree_succ_intro dr_7p_big_c_252 dr_7p_big_c_253
  have n_d1_254 : allTree chk_7p_big 1 254 = true := allTree_succ_intro dr_7p_big_c_254 dr_7p_big_c_255
  have n_d2_252 : allTree chk_7p_big 2 252 = true := allTree_succ_intro n_d1_252 n_d1_254
  have n_d3_248 : allTree chk_7p_big 3 248 = true := allTree_succ_intro n_d2_248 n_d2_252
  have n_d4_240 : allTree chk_7p_big 4 240 = true := allTree_succ_intro n_d3_240 n_d3_248
  have n_d5_224 : allTree chk_7p_big 5 224 = true := allTree_succ_intro n_d4_224 n_d4_240
  have n_d6_192 : allTree chk_7p_big 6 192 = true := allTree_succ_intro n_d5_192 n_d5_224
  have n_d7_128 : allTree chk_7p_big 7 128 = true := allTree_succ_intro n_d6_128 n_d6_192
  have n_d8_0 : allTree chk_7p_big 8 0 = true := allTree_succ_intro n_d7_0 n_d7_128
  have n_d1_256 : allTree chk_7p_big 1 256 = true := allTree_succ_intro dr_7p_big_c_256 dr_7p_big_c_257
  have n_d1_258 : allTree chk_7p_big 1 258 = true := allTree_succ_intro dr_7p_big_c_258 dr_7p_big_c_259
  have n_d2_256 : allTree chk_7p_big 2 256 = true := allTree_succ_intro n_d1_256 n_d1_258
  have n_d1_260 : allTree chk_7p_big 1 260 = true := allTree_succ_intro dr_7p_big_c_260 dr_7p_big_c_261
  have n_d1_262 : allTree chk_7p_big 1 262 = true := allTree_succ_intro dr_7p_big_c_262 dr_7p_big_c_263
  have n_d2_260 : allTree chk_7p_big 2 260 = true := allTree_succ_intro n_d1_260 n_d1_262
  have n_d3_256 : allTree chk_7p_big 3 256 = true := allTree_succ_intro n_d2_256 n_d2_260
  have n_d1_264 : allTree chk_7p_big 1 264 = true := allTree_succ_intro dr_7p_big_c_264 dr_7p_big_c_265
  have n_d1_266 : allTree chk_7p_big 1 266 = true := allTree_succ_intro dr_7p_big_c_266 dr_7p_big_c_267
  have n_d2_264 : allTree chk_7p_big 2 264 = true := allTree_succ_intro n_d1_264 n_d1_266
  have n_d1_268 : allTree chk_7p_big 1 268 = true := allTree_succ_intro dr_7p_big_c_268 dr_7p_big_c_269
  have n_d1_270 : allTree chk_7p_big 1 270 = true := allTree_succ_intro dr_7p_big_c_270 dr_7p_big_c_271
  have n_d2_268 : allTree chk_7p_big 2 268 = true := allTree_succ_intro n_d1_268 n_d1_270
  have n_d3_264 : allTree chk_7p_big 3 264 = true := allTree_succ_intro n_d2_264 n_d2_268
  have n_d4_256 : allTree chk_7p_big 4 256 = true := allTree_succ_intro n_d3_256 n_d3_264
  have n_d1_272 : allTree chk_7p_big 1 272 = true := allTree_succ_intro dr_7p_big_c_272 dr_7p_big_c_273
  have n_d1_274 : allTree chk_7p_big 1 274 = true := allTree_succ_intro dr_7p_big_c_274 dr_7p_big_c_275
  have n_d2_272 : allTree chk_7p_big 2 272 = true := allTree_succ_intro n_d1_272 n_d1_274
  have n_d1_276 : allTree chk_7p_big 1 276 = true := allTree_succ_intro dr_7p_big_c_276 dr_7p_big_c_277
  have n_d1_278 : allTree chk_7p_big 1 278 = true := allTree_succ_intro dr_7p_big_c_278 dr_7p_big_c_279
  have n_d2_276 : allTree chk_7p_big 2 276 = true := allTree_succ_intro n_d1_276 n_d1_278
  have n_d3_272 : allTree chk_7p_big 3 272 = true := allTree_succ_intro n_d2_272 n_d2_276
  have n_d1_280 : allTree chk_7p_big 1 280 = true := allTree_succ_intro dr_7p_big_c_280 dr_7p_big_c_281
  have n_d1_282 : allTree chk_7p_big 1 282 = true := allTree_succ_intro dr_7p_big_c_282 dr_7p_big_c_283
  have n_d2_280 : allTree chk_7p_big 2 280 = true := allTree_succ_intro n_d1_280 n_d1_282
  have n_d1_284 : allTree chk_7p_big 1 284 = true := allTree_succ_intro dr_7p_big_c_284 dr_7p_big_c_285
  have n_d1_286 : allTree chk_7p_big 1 286 = true := allTree_succ_intro dr_7p_big_c_286 dr_7p_big_c_287
  have n_d2_284 : allTree chk_7p_big 2 284 = true := allTree_succ_intro n_d1_284 n_d1_286
  have n_d3_280 : allTree chk_7p_big 3 280 = true := allTree_succ_intro n_d2_280 n_d2_284
  have n_d4_272 : allTree chk_7p_big 4 272 = true := allTree_succ_intro n_d3_272 n_d3_280
  have n_d5_256 : allTree chk_7p_big 5 256 = true := allTree_succ_intro n_d4_256 n_d4_272
  have n_d1_288 : allTree chk_7p_big 1 288 = true := allTree_succ_intro dr_7p_big_c_288 dr_7p_big_c_289
  have n_d1_290 : allTree chk_7p_big 1 290 = true := allTree_succ_intro dr_7p_big_c_290 dr_7p_big_c_291
  have n_d2_288 : allTree chk_7p_big 2 288 = true := allTree_succ_intro n_d1_288 n_d1_290
  have n_d1_292 : allTree chk_7p_big 1 292 = true := allTree_succ_intro dr_7p_big_c_292 dr_7p_big_c_293
  have n_d1_294 : allTree chk_7p_big 1 294 = true := allTree_succ_intro dr_7p_big_c_294 dr_7p_big_c_295
  have n_d2_292 : allTree chk_7p_big 2 292 = true := allTree_succ_intro n_d1_292 n_d1_294
  have n_d3_288 : allTree chk_7p_big 3 288 = true := allTree_succ_intro n_d2_288 n_d2_292
  have n_d1_296 : allTree chk_7p_big 1 296 = true := allTree_succ_intro dr_7p_big_c_296 dr_7p_big_c_297
  have n_d1_298 : allTree chk_7p_big 1 298 = true := allTree_succ_intro dr_7p_big_c_298 dr_7p_big_c_299
  have n_d2_296 : allTree chk_7p_big 2 296 = true := allTree_succ_intro n_d1_296 n_d1_298
  have n_d1_300 : allTree chk_7p_big 1 300 = true := allTree_succ_intro dr_7p_big_c_300 dr_7p_big_c_301
  have n_d1_302 : allTree chk_7p_big 1 302 = true := allTree_succ_intro dr_7p_big_c_302 dr_7p_big_c_303
  have n_d2_300 : allTree chk_7p_big 2 300 = true := allTree_succ_intro n_d1_300 n_d1_302
  have n_d3_296 : allTree chk_7p_big 3 296 = true := allTree_succ_intro n_d2_296 n_d2_300
  have n_d4_288 : allTree chk_7p_big 4 288 = true := allTree_succ_intro n_d3_288 n_d3_296
  have n_d1_304 : allTree chk_7p_big 1 304 = true := allTree_succ_intro dr_7p_big_c_304 dr_7p_big_c_305
  have n_d1_306 : allTree chk_7p_big 1 306 = true := allTree_succ_intro dr_7p_big_c_306 dr_7p_big_c_307
  have n_d2_304 : allTree chk_7p_big 2 304 = true := allTree_succ_intro n_d1_304 n_d1_306
  have n_d1_308 : allTree chk_7p_big 1 308 = true := allTree_succ_intro dr_7p_big_c_308 dr_7p_big_c_309
  have n_d1_310 : allTree chk_7p_big 1 310 = true := allTree_succ_intro dr_7p_big_c_310 dr_7p_big_c_311
  have n_d2_308 : allTree chk_7p_big 2 308 = true := allTree_succ_intro n_d1_308 n_d1_310
  have n_d3_304 : allTree chk_7p_big 3 304 = true := allTree_succ_intro n_d2_304 n_d2_308
  have n_d1_312 : allTree chk_7p_big 1 312 = true := allTree_succ_intro dr_7p_big_c_312 dr_7p_big_c_313
  have n_d1_314 : allTree chk_7p_big 1 314 = true := allTree_succ_intro dr_7p_big_c_314 dr_7p_big_c_315
  have n_d2_312 : allTree chk_7p_big 2 312 = true := allTree_succ_intro n_d1_312 n_d1_314
  have n_d1_316 : allTree chk_7p_big 1 316 = true := allTree_succ_intro dr_7p_big_c_316 dr_7p_big_c_317
  have n_d1_318 : allTree chk_7p_big 1 318 = true := allTree_succ_intro dr_7p_big_c_318 dr_7p_big_c_319
  have n_d2_316 : allTree chk_7p_big 2 316 = true := allTree_succ_intro n_d1_316 n_d1_318
  have n_d3_312 : allTree chk_7p_big 3 312 = true := allTree_succ_intro n_d2_312 n_d2_316
  have n_d4_304 : allTree chk_7p_big 4 304 = true := allTree_succ_intro n_d3_304 n_d3_312
  have n_d5_288 : allTree chk_7p_big 5 288 = true := allTree_succ_intro n_d4_288 n_d4_304
  have n_d6_256 : allTree chk_7p_big 6 256 = true := allTree_succ_intro n_d5_256 n_d5_288
  have n_d1_320 : allTree chk_7p_big 1 320 = true := allTree_succ_intro dr_7p_big_c_320 dr_7p_big_c_321
  have n_d1_322 : allTree chk_7p_big 1 322 = true := allTree_succ_intro dr_7p_big_c_322 dr_7p_big_c_323
  have n_d2_320 : allTree chk_7p_big 2 320 = true := allTree_succ_intro n_d1_320 n_d1_322
  have n_d1_324 : allTree chk_7p_big 1 324 = true := allTree_succ_intro dr_7p_big_c_324 dr_7p_big_c_325
  have n_d1_326 : allTree chk_7p_big 1 326 = true := allTree_succ_intro dr_7p_big_c_326 dr_7p_big_c_327
  have n_d2_324 : allTree chk_7p_big 2 324 = true := allTree_succ_intro n_d1_324 n_d1_326
  have n_d3_320 : allTree chk_7p_big 3 320 = true := allTree_succ_intro n_d2_320 n_d2_324
  have n_d1_328 : allTree chk_7p_big 1 328 = true := allTree_succ_intro dr_7p_big_c_328 dr_7p_big_c_329
  have n_d1_330 : allTree chk_7p_big 1 330 = true := allTree_succ_intro dr_7p_big_c_330 dr_7p_big_c_331
  have n_d2_328 : allTree chk_7p_big 2 328 = true := allTree_succ_intro n_d1_328 n_d1_330
  have n_d1_332 : allTree chk_7p_big 1 332 = true := allTree_succ_intro dr_7p_big_c_332 dr_7p_big_c_333
  have n_d1_334 : allTree chk_7p_big 1 334 = true := allTree_succ_intro dr_7p_big_c_334 dr_7p_big_c_335
  have n_d2_332 : allTree chk_7p_big 2 332 = true := allTree_succ_intro n_d1_332 n_d1_334
  have n_d3_328 : allTree chk_7p_big 3 328 = true := allTree_succ_intro n_d2_328 n_d2_332
  have n_d4_320 : allTree chk_7p_big 4 320 = true := allTree_succ_intro n_d3_320 n_d3_328
  have n_d1_336 : allTree chk_7p_big 1 336 = true := allTree_succ_intro dr_7p_big_c_336 dr_7p_big_c_337
  have n_d1_338 : allTree chk_7p_big 1 338 = true := allTree_succ_intro dr_7p_big_c_338 dr_7p_big_c_339
  have n_d2_336 : allTree chk_7p_big 2 336 = true := allTree_succ_intro n_d1_336 n_d1_338
  have n_d1_340 : allTree chk_7p_big 1 340 = true := allTree_succ_intro dr_7p_big_c_340 dr_7p_big_c_341
  have n_d1_342 : allTree chk_7p_big 1 342 = true := allTree_succ_intro dr_7p_big_c_342 dr_7p_big_c_343
  have n_d2_340 : allTree chk_7p_big 2 340 = true := allTree_succ_intro n_d1_340 n_d1_342
  have n_d3_336 : allTree chk_7p_big 3 336 = true := allTree_succ_intro n_d2_336 n_d2_340
  have n_d1_344 : allTree chk_7p_big 1 344 = true := allTree_succ_intro dr_7p_big_c_344 dr_7p_big_c_345
  have n_d1_346 : allTree chk_7p_big 1 346 = true := allTree_succ_intro dr_7p_big_c_346 dr_7p_big_c_347
  have n_d2_344 : allTree chk_7p_big 2 344 = true := allTree_succ_intro n_d1_344 n_d1_346
  have n_d1_348 : allTree chk_7p_big 1 348 = true := allTree_succ_intro dr_7p_big_c_348 dr_7p_big_c_349
  have n_d1_350 : allTree chk_7p_big 1 350 = true := allTree_succ_intro dr_7p_big_c_350 dr_7p_big_c_351
  have n_d2_348 : allTree chk_7p_big 2 348 = true := allTree_succ_intro n_d1_348 n_d1_350
  have n_d3_344 : allTree chk_7p_big 3 344 = true := allTree_succ_intro n_d2_344 n_d2_348
  have n_d4_336 : allTree chk_7p_big 4 336 = true := allTree_succ_intro n_d3_336 n_d3_344
  have n_d5_320 : allTree chk_7p_big 5 320 = true := allTree_succ_intro n_d4_320 n_d4_336
  have n_d1_352 : allTree chk_7p_big 1 352 = true := allTree_succ_intro dr_7p_big_c_352 dr_7p_big_c_353
  have n_d1_354 : allTree chk_7p_big 1 354 = true := allTree_succ_intro dr_7p_big_c_354 dr_7p_big_c_355
  have n_d2_352 : allTree chk_7p_big 2 352 = true := allTree_succ_intro n_d1_352 n_d1_354
  have n_d1_356 : allTree chk_7p_big 1 356 = true := allTree_succ_intro dr_7p_big_c_356 dr_7p_big_c_357
  have n_d1_358 : allTree chk_7p_big 1 358 = true := allTree_succ_intro dr_7p_big_c_358 dr_7p_big_c_359
  have n_d2_356 : allTree chk_7p_big 2 356 = true := allTree_succ_intro n_d1_356 n_d1_358
  have n_d3_352 : allTree chk_7p_big 3 352 = true := allTree_succ_intro n_d2_352 n_d2_356
  have n_d1_360 : allTree chk_7p_big 1 360 = true := allTree_succ_intro dr_7p_big_c_360 dr_7p_big_c_361
  have n_d1_362 : allTree chk_7p_big 1 362 = true := allTree_succ_intro dr_7p_big_c_362 dr_7p_big_c_363
  have n_d2_360 : allTree chk_7p_big 2 360 = true := allTree_succ_intro n_d1_360 n_d1_362
  have n_d1_364 : allTree chk_7p_big 1 364 = true := allTree_succ_intro dr_7p_big_c_364 dr_7p_big_c_365
  have n_d1_366 : allTree chk_7p_big 1 366 = true := allTree_succ_intro dr_7p_big_c_366 dr_7p_big_c_367
  have n_d2_364 : allTree chk_7p_big 2 364 = true := allTree_succ_intro n_d1_364 n_d1_366
  have n_d3_360 : allTree chk_7p_big 3 360 = true := allTree_succ_intro n_d2_360 n_d2_364
  have n_d4_352 : allTree chk_7p_big 4 352 = true := allTree_succ_intro n_d3_352 n_d3_360
  have n_d1_368 : allTree chk_7p_big 1 368 = true := allTree_succ_intro dr_7p_big_c_368 dr_7p_big_c_369
  have n_d1_370 : allTree chk_7p_big 1 370 = true := allTree_succ_intro dr_7p_big_c_370 dr_7p_big_c_371
  have n_d2_368 : allTree chk_7p_big 2 368 = true := allTree_succ_intro n_d1_368 n_d1_370
  have n_d1_372 : allTree chk_7p_big 1 372 = true := allTree_succ_intro dr_7p_big_c_372 dr_7p_big_c_373
  have n_d1_374 : allTree chk_7p_big 1 374 = true := allTree_succ_intro dr_7p_big_c_374 dr_7p_big_c_375
  have n_d2_372 : allTree chk_7p_big 2 372 = true := allTree_succ_intro n_d1_372 n_d1_374
  have n_d3_368 : allTree chk_7p_big 3 368 = true := allTree_succ_intro n_d2_368 n_d2_372
  have n_d1_376 : allTree chk_7p_big 1 376 = true := allTree_succ_intro dr_7p_big_c_376 dr_7p_big_c_377
  have n_d1_378 : allTree chk_7p_big 1 378 = true := allTree_succ_intro dr_7p_big_c_378 dr_7p_big_c_379
  have n_d2_376 : allTree chk_7p_big 2 376 = true := allTree_succ_intro n_d1_376 n_d1_378
  have n_d1_380 : allTree chk_7p_big 1 380 = true := allTree_succ_intro dr_7p_big_c_380 dr_7p_big_c_381
  have n_d1_382 : allTree chk_7p_big 1 382 = true := allTree_succ_intro dr_7p_big_c_382 dr_7p_big_c_383
  have n_d2_380 : allTree chk_7p_big 2 380 = true := allTree_succ_intro n_d1_380 n_d1_382
  have n_d3_376 : allTree chk_7p_big 3 376 = true := allTree_succ_intro n_d2_376 n_d2_380
  have n_d4_368 : allTree chk_7p_big 4 368 = true := allTree_succ_intro n_d3_368 n_d3_376
  have n_d5_352 : allTree chk_7p_big 5 352 = true := allTree_succ_intro n_d4_352 n_d4_368
  have n_d6_320 : allTree chk_7p_big 6 320 = true := allTree_succ_intro n_d5_320 n_d5_352
  have n_d7_256 : allTree chk_7p_big 7 256 = true := allTree_succ_intro n_d6_256 n_d6_320
  have n_d1_384 : allTree chk_7p_big 1 384 = true := allTree_succ_intro dr_7p_big_c_384 dr_7p_big_c_385
  have n_d1_386 : allTree chk_7p_big 1 386 = true := allTree_succ_intro dr_7p_big_c_386 dr_7p_big_c_387
  have n_d2_384 : allTree chk_7p_big 2 384 = true := allTree_succ_intro n_d1_384 n_d1_386
  have n_d1_388 : allTree chk_7p_big 1 388 = true := allTree_succ_intro dr_7p_big_c_388 dr_7p_big_c_389
  have n_d1_390 : allTree chk_7p_big 1 390 = true := allTree_succ_intro dr_7p_big_c_390 dr_7p_big_c_391
  have n_d2_388 : allTree chk_7p_big 2 388 = true := allTree_succ_intro n_d1_388 n_d1_390
  have n_d3_384 : allTree chk_7p_big 3 384 = true := allTree_succ_intro n_d2_384 n_d2_388
  have n_d1_392 : allTree chk_7p_big 1 392 = true := allTree_succ_intro dr_7p_big_c_392 dr_7p_big_c_393
  have n_d1_394 : allTree chk_7p_big 1 394 = true := allTree_succ_intro dr_7p_big_c_394 dr_7p_big_c_395
  have n_d2_392 : allTree chk_7p_big 2 392 = true := allTree_succ_intro n_d1_392 n_d1_394
  have n_d1_396 : allTree chk_7p_big 1 396 = true := allTree_succ_intro dr_7p_big_c_396 dr_7p_big_c_397
  have n_d1_398 : allTree chk_7p_big 1 398 = true := allTree_succ_intro dr_7p_big_c_398 dr_7p_big_c_399
  have n_d2_396 : allTree chk_7p_big 2 396 = true := allTree_succ_intro n_d1_396 n_d1_398
  have n_d3_392 : allTree chk_7p_big 3 392 = true := allTree_succ_intro n_d2_392 n_d2_396
  have n_d4_384 : allTree chk_7p_big 4 384 = true := allTree_succ_intro n_d3_384 n_d3_392
  have n_d1_400 : allTree chk_7p_big 1 400 = true := allTree_succ_intro dr_7p_big_c_400 dr_7p_big_c_401
  have n_d1_402 : allTree chk_7p_big 1 402 = true := allTree_succ_intro dr_7p_big_c_402 dr_7p_big_c_403
  have n_d2_400 : allTree chk_7p_big 2 400 = true := allTree_succ_intro n_d1_400 n_d1_402
  have n_d1_404 : allTree chk_7p_big 1 404 = true := allTree_succ_intro dr_7p_big_c_404 dr_7p_big_c_405
  have n_d1_406 : allTree chk_7p_big 1 406 = true := allTree_succ_intro dr_7p_big_c_406 dr_7p_big_c_407
  have n_d2_404 : allTree chk_7p_big 2 404 = true := allTree_succ_intro n_d1_404 n_d1_406
  have n_d3_400 : allTree chk_7p_big 3 400 = true := allTree_succ_intro n_d2_400 n_d2_404
  have n_d1_408 : allTree chk_7p_big 1 408 = true := allTree_succ_intro dr_7p_big_c_408 dr_7p_big_c_409
  have n_d1_410 : allTree chk_7p_big 1 410 = true := allTree_succ_intro dr_7p_big_c_410 dr_7p_big_c_411
  have n_d2_408 : allTree chk_7p_big 2 408 = true := allTree_succ_intro n_d1_408 n_d1_410
  have n_d1_412 : allTree chk_7p_big 1 412 = true := allTree_succ_intro dr_7p_big_c_412 dr_7p_big_c_413
  have n_d1_414 : allTree chk_7p_big 1 414 = true := allTree_succ_intro dr_7p_big_c_414 dr_7p_big_c_415
  have n_d2_412 : allTree chk_7p_big 2 412 = true := allTree_succ_intro n_d1_412 n_d1_414
  have n_d3_408 : allTree chk_7p_big 3 408 = true := allTree_succ_intro n_d2_408 n_d2_412
  have n_d4_400 : allTree chk_7p_big 4 400 = true := allTree_succ_intro n_d3_400 n_d3_408
  have n_d5_384 : allTree chk_7p_big 5 384 = true := allTree_succ_intro n_d4_384 n_d4_400
  have n_d1_416 : allTree chk_7p_big 1 416 = true := allTree_succ_intro dr_7p_big_c_416 dr_7p_big_c_417
  have n_d1_418 : allTree chk_7p_big 1 418 = true := allTree_succ_intro dr_7p_big_c_418 dr_7p_big_c_419
  have n_d2_416 : allTree chk_7p_big 2 416 = true := allTree_succ_intro n_d1_416 n_d1_418
  have n_d1_420 : allTree chk_7p_big 1 420 = true := allTree_succ_intro dr_7p_big_c_420 dr_7p_big_c_421
  have n_d1_422 : allTree chk_7p_big 1 422 = true := allTree_succ_intro dr_7p_big_c_422 dr_7p_big_c_423
  have n_d2_420 : allTree chk_7p_big 2 420 = true := allTree_succ_intro n_d1_420 n_d1_422
  have n_d3_416 : allTree chk_7p_big 3 416 = true := allTree_succ_intro n_d2_416 n_d2_420
  have n_d1_424 : allTree chk_7p_big 1 424 = true := allTree_succ_intro dr_7p_big_c_424 dr_7p_big_c_425
  have n_d1_426 : allTree chk_7p_big 1 426 = true := allTree_succ_intro dr_7p_big_c_426 dr_7p_big_c_427
  have n_d2_424 : allTree chk_7p_big 2 424 = true := allTree_succ_intro n_d1_424 n_d1_426
  have n_d1_428 : allTree chk_7p_big 1 428 = true := allTree_succ_intro dr_7p_big_c_428 dr_7p_big_c_429
  have n_d1_430 : allTree chk_7p_big 1 430 = true := allTree_succ_intro dr_7p_big_c_430 dr_7p_big_c_431
  have n_d2_428 : allTree chk_7p_big 2 428 = true := allTree_succ_intro n_d1_428 n_d1_430
  have n_d3_424 : allTree chk_7p_big 3 424 = true := allTree_succ_intro n_d2_424 n_d2_428
  have n_d4_416 : allTree chk_7p_big 4 416 = true := allTree_succ_intro n_d3_416 n_d3_424
  have n_d1_432 : allTree chk_7p_big 1 432 = true := allTree_succ_intro dr_7p_big_c_432 dr_7p_big_c_433
  have n_d1_434 : allTree chk_7p_big 1 434 = true := allTree_succ_intro dr_7p_big_c_434 dr_7p_big_c_435
  have n_d2_432 : allTree chk_7p_big 2 432 = true := allTree_succ_intro n_d1_432 n_d1_434
  have n_d1_436 : allTree chk_7p_big 1 436 = true := allTree_succ_intro dr_7p_big_c_436 dr_7p_big_c_437
  have n_d1_438 : allTree chk_7p_big 1 438 = true := allTree_succ_intro dr_7p_big_c_438 dr_7p_big_c_439
  have n_d2_436 : allTree chk_7p_big 2 436 = true := allTree_succ_intro n_d1_436 n_d1_438
  have n_d3_432 : allTree chk_7p_big 3 432 = true := allTree_succ_intro n_d2_432 n_d2_436
  have n_d1_440 : allTree chk_7p_big 1 440 = true := allTree_succ_intro dr_7p_big_c_440 dr_7p_big_c_441
  have n_d1_442 : allTree chk_7p_big 1 442 = true := allTree_succ_intro dr_7p_big_c_442 dr_7p_big_c_443
  have n_d2_440 : allTree chk_7p_big 2 440 = true := allTree_succ_intro n_d1_440 n_d1_442
  have n_d1_444 : allTree chk_7p_big 1 444 = true := allTree_succ_intro dr_7p_big_c_444 dr_7p_big_c_445
  have n_d1_446 : allTree chk_7p_big 1 446 = true := allTree_succ_intro dr_7p_big_c_446 dr_7p_big_c_447
  have n_d2_444 : allTree chk_7p_big 2 444 = true := allTree_succ_intro n_d1_444 n_d1_446
  have n_d3_440 : allTree chk_7p_big 3 440 = true := allTree_succ_intro n_d2_440 n_d2_444
  have n_d4_432 : allTree chk_7p_big 4 432 = true := allTree_succ_intro n_d3_432 n_d3_440
  have n_d5_416 : allTree chk_7p_big 5 416 = true := allTree_succ_intro n_d4_416 n_d4_432
  have n_d6_384 : allTree chk_7p_big 6 384 = true := allTree_succ_intro n_d5_384 n_d5_416
  have n_d1_448 : allTree chk_7p_big 1 448 = true := allTree_succ_intro dr_7p_big_c_448 dr_7p_big_c_449
  have n_d1_450 : allTree chk_7p_big 1 450 = true := allTree_succ_intro dr_7p_big_c_450 dr_7p_big_c_451
  have n_d2_448 : allTree chk_7p_big 2 448 = true := allTree_succ_intro n_d1_448 n_d1_450
  have n_d1_452 : allTree chk_7p_big 1 452 = true := allTree_succ_intro dr_7p_big_c_452 dr_7p_big_c_453
  have n_d1_454 : allTree chk_7p_big 1 454 = true := allTree_succ_intro dr_7p_big_c_454 dr_7p_big_c_455
  have n_d2_452 : allTree chk_7p_big 2 452 = true := allTree_succ_intro n_d1_452 n_d1_454
  have n_d3_448 : allTree chk_7p_big 3 448 = true := allTree_succ_intro n_d2_448 n_d2_452
  have n_d1_456 : allTree chk_7p_big 1 456 = true := allTree_succ_intro dr_7p_big_c_456 dr_7p_big_c_457
  have n_d1_458 : allTree chk_7p_big 1 458 = true := allTree_succ_intro dr_7p_big_c_458 dr_7p_big_c_459
  have n_d2_456 : allTree chk_7p_big 2 456 = true := allTree_succ_intro n_d1_456 n_d1_458
  have n_d1_460 : allTree chk_7p_big 1 460 = true := allTree_succ_intro dr_7p_big_c_460 dr_7p_big_c_461
  have n_d1_462 : allTree chk_7p_big 1 462 = true := allTree_succ_intro dr_7p_big_c_462 dr_7p_big_c_463
  have n_d2_460 : allTree chk_7p_big 2 460 = true := allTree_succ_intro n_d1_460 n_d1_462
  have n_d3_456 : allTree chk_7p_big 3 456 = true := allTree_succ_intro n_d2_456 n_d2_460
  have n_d4_448 : allTree chk_7p_big 4 448 = true := allTree_succ_intro n_d3_448 n_d3_456
  have n_d1_464 : allTree chk_7p_big 1 464 = true := allTree_succ_intro dr_7p_big_c_464 dr_7p_big_c_465
  have n_d1_466 : allTree chk_7p_big 1 466 = true := allTree_succ_intro dr_7p_big_c_466 dr_7p_big_c_467
  have n_d2_464 : allTree chk_7p_big 2 464 = true := allTree_succ_intro n_d1_464 n_d1_466
  have n_d1_468 : allTree chk_7p_big 1 468 = true := allTree_succ_intro dr_7p_big_c_468 dr_7p_big_c_469
  have n_d1_470 : allTree chk_7p_big 1 470 = true := allTree_succ_intro dr_7p_big_c_470 dr_7p_big_c_471
  have n_d2_468 : allTree chk_7p_big 2 468 = true := allTree_succ_intro n_d1_468 n_d1_470
  have n_d3_464 : allTree chk_7p_big 3 464 = true := allTree_succ_intro n_d2_464 n_d2_468
  have n_d1_472 : allTree chk_7p_big 1 472 = true := allTree_succ_intro dr_7p_big_c_472 dr_7p_big_c_473
  have n_d1_474 : allTree chk_7p_big 1 474 = true := allTree_succ_intro dr_7p_big_c_474 dr_7p_big_c_475
  have n_d2_472 : allTree chk_7p_big 2 472 = true := allTree_succ_intro n_d1_472 n_d1_474
  have n_d1_476 : allTree chk_7p_big 1 476 = true := allTree_succ_intro dr_7p_big_c_476 dr_7p_big_c_477
  have n_d1_478 : allTree chk_7p_big 1 478 = true := allTree_succ_intro dr_7p_big_c_478 dr_7p_big_c_479
  have n_d2_476 : allTree chk_7p_big 2 476 = true := allTree_succ_intro n_d1_476 n_d1_478
  have n_d3_472 : allTree chk_7p_big 3 472 = true := allTree_succ_intro n_d2_472 n_d2_476
  have n_d4_464 : allTree chk_7p_big 4 464 = true := allTree_succ_intro n_d3_464 n_d3_472
  have n_d5_448 : allTree chk_7p_big 5 448 = true := allTree_succ_intro n_d4_448 n_d4_464
  have n_d1_480 : allTree chk_7p_big 1 480 = true := allTree_succ_intro dr_7p_big_c_480 dr_7p_big_c_481
  have n_d1_482 : allTree chk_7p_big 1 482 = true := allTree_succ_intro dr_7p_big_c_482 dr_7p_big_c_483
  have n_d2_480 : allTree chk_7p_big 2 480 = true := allTree_succ_intro n_d1_480 n_d1_482
  have n_d1_484 : allTree chk_7p_big 1 484 = true := allTree_succ_intro dr_7p_big_c_484 dr_7p_big_c_485
  have n_d1_486 : allTree chk_7p_big 1 486 = true := allTree_succ_intro dr_7p_big_c_486 dr_7p_big_c_487
  have n_d2_484 : allTree chk_7p_big 2 484 = true := allTree_succ_intro n_d1_484 n_d1_486
  have n_d3_480 : allTree chk_7p_big 3 480 = true := allTree_succ_intro n_d2_480 n_d2_484
  have n_d1_488 : allTree chk_7p_big 1 488 = true := allTree_succ_intro dr_7p_big_c_488 dr_7p_big_c_489
  have n_d1_490 : allTree chk_7p_big 1 490 = true := allTree_succ_intro dr_7p_big_c_490 dr_7p_big_c_491
  have n_d2_488 : allTree chk_7p_big 2 488 = true := allTree_succ_intro n_d1_488 n_d1_490
  have n_d1_492 : allTree chk_7p_big 1 492 = true := allTree_succ_intro dr_7p_big_c_492 dr_7p_big_c_493
  have n_d1_494 : allTree chk_7p_big 1 494 = true := allTree_succ_intro dr_7p_big_c_494 dr_7p_big_c_495
  have n_d2_492 : allTree chk_7p_big 2 492 = true := allTree_succ_intro n_d1_492 n_d1_494
  have n_d3_488 : allTree chk_7p_big 3 488 = true := allTree_succ_intro n_d2_488 n_d2_492
  have n_d4_480 : allTree chk_7p_big 4 480 = true := allTree_succ_intro n_d3_480 n_d3_488
  have n_d1_496 : allTree chk_7p_big 1 496 = true := allTree_succ_intro dr_7p_big_c_496 dr_7p_big_c_497
  have n_d1_498 : allTree chk_7p_big 1 498 = true := allTree_succ_intro dr_7p_big_c_498 dr_7p_big_c_499
  have n_d2_496 : allTree chk_7p_big 2 496 = true := allTree_succ_intro n_d1_496 n_d1_498
  have n_d1_500 : allTree chk_7p_big 1 500 = true := allTree_succ_intro dr_7p_big_c_500 dr_7p_big_c_501
  have n_d1_502 : allTree chk_7p_big 1 502 = true := allTree_succ_intro dr_7p_big_c_502 dr_7p_big_c_503
  have n_d2_500 : allTree chk_7p_big 2 500 = true := allTree_succ_intro n_d1_500 n_d1_502
  have n_d3_496 : allTree chk_7p_big 3 496 = true := allTree_succ_intro n_d2_496 n_d2_500
  have n_d1_504 : allTree chk_7p_big 1 504 = true := allTree_succ_intro dr_7p_big_c_504 dr_7p_big_c_505
  have n_d1_506 : allTree chk_7p_big 1 506 = true := allTree_succ_intro dr_7p_big_c_506 dr_7p_big_c_507
  have n_d2_504 : allTree chk_7p_big 2 504 = true := allTree_succ_intro n_d1_504 n_d1_506
  have n_d1_508 : allTree chk_7p_big 1 508 = true := allTree_succ_intro dr_7p_big_c_508 dr_7p_big_c_509
  have n_d1_510 : allTree chk_7p_big 1 510 = true := allTree_succ_intro dr_7p_big_c_510 dr_7p_big_c_511
  have n_d2_508 : allTree chk_7p_big 2 508 = true := allTree_succ_intro n_d1_508 n_d1_510
  have n_d3_504 : allTree chk_7p_big 3 504 = true := allTree_succ_intro n_d2_504 n_d2_508
  have n_d4_496 : allTree chk_7p_big 4 496 = true := allTree_succ_intro n_d3_496 n_d3_504
  have n_d5_480 : allTree chk_7p_big 5 480 = true := allTree_succ_intro n_d4_480 n_d4_496
  have n_d6_448 : allTree chk_7p_big 6 448 = true := allTree_succ_intro n_d5_448 n_d5_480
  have n_d7_384 : allTree chk_7p_big 7 384 = true := allTree_succ_intro n_d6_384 n_d6_448
  have n_d8_256 : allTree chk_7p_big 8 256 = true := allTree_succ_intro n_d7_256 n_d7_384
  have n_d9_0 : allTree chk_7p_big 9 0 = true := allTree_succ_intro n_d8_0 n_d8_256
  have n_d1_512 : allTree chk_7p_big 1 512 = true := allTree_succ_intro dr_7p_big_c_512 dr_7p_big_c_513
  have n_d1_514 : allTree chk_7p_big 1 514 = true := allTree_succ_intro dr_7p_big_c_514 dr_7p_big_c_515
  have n_d2_512 : allTree chk_7p_big 2 512 = true := allTree_succ_intro n_d1_512 n_d1_514
  have n_d1_516 : allTree chk_7p_big 1 516 = true := allTree_succ_intro dr_7p_big_c_516 dr_7p_big_c_517
  have n_d1_518 : allTree chk_7p_big 1 518 = true := allTree_succ_intro dr_7p_big_c_518 dr_7p_big_c_519
  have n_d2_516 : allTree chk_7p_big 2 516 = true := allTree_succ_intro n_d1_516 n_d1_518
  have n_d3_512 : allTree chk_7p_big 3 512 = true := allTree_succ_intro n_d2_512 n_d2_516
  have n_d1_520 : allTree chk_7p_big 1 520 = true := allTree_succ_intro dr_7p_big_c_520 dr_7p_big_c_521
  have n_d1_522 : allTree chk_7p_big 1 522 = true := allTree_succ_intro dr_7p_big_c_522 dr_7p_big_c_523
  have n_d2_520 : allTree chk_7p_big 2 520 = true := allTree_succ_intro n_d1_520 n_d1_522
  have n_d1_524 : allTree chk_7p_big 1 524 = true := allTree_succ_intro dr_7p_big_c_524 dr_7p_big_c_525
  have n_d1_526 : allTree chk_7p_big 1 526 = true := allTree_succ_intro dr_7p_big_c_526 dr_7p_big_c_527
  have n_d2_524 : allTree chk_7p_big 2 524 = true := allTree_succ_intro n_d1_524 n_d1_526
  have n_d3_520 : allTree chk_7p_big 3 520 = true := allTree_succ_intro n_d2_520 n_d2_524
  have n_d4_512 : allTree chk_7p_big 4 512 = true := allTree_succ_intro n_d3_512 n_d3_520
  have n_d1_528 : allTree chk_7p_big 1 528 = true := allTree_succ_intro dr_7p_big_c_528 dr_7p_big_c_529
  have n_d1_530 : allTree chk_7p_big 1 530 = true := allTree_succ_intro dr_7p_big_c_530 dr_7p_big_c_531
  have n_d2_528 : allTree chk_7p_big 2 528 = true := allTree_succ_intro n_d1_528 n_d1_530
  have n_d1_532 : allTree chk_7p_big 1 532 = true := allTree_succ_intro dr_7p_big_c_532 dr_7p_big_c_533
  have n_d1_534 : allTree chk_7p_big 1 534 = true := allTree_succ_intro dr_7p_big_c_534 dr_7p_big_c_535
  have n_d2_532 : allTree chk_7p_big 2 532 = true := allTree_succ_intro n_d1_532 n_d1_534
  have n_d3_528 : allTree chk_7p_big 3 528 = true := allTree_succ_intro n_d2_528 n_d2_532
  have n_d1_536 : allTree chk_7p_big 1 536 = true := allTree_succ_intro dr_7p_big_c_536 dr_7p_big_c_537
  have n_d1_538 : allTree chk_7p_big 1 538 = true := allTree_succ_intro dr_7p_big_c_538 dr_7p_big_c_539
  have n_d2_536 : allTree chk_7p_big 2 536 = true := allTree_succ_intro n_d1_536 n_d1_538
  have n_d1_540 : allTree chk_7p_big 1 540 = true := allTree_succ_intro dr_7p_big_c_540 dr_7p_big_c_541
  have n_d1_542 : allTree chk_7p_big 1 542 = true := allTree_succ_intro dr_7p_big_c_542 dr_7p_big_c_543
  have n_d2_540 : allTree chk_7p_big 2 540 = true := allTree_succ_intro n_d1_540 n_d1_542
  have n_d3_536 : allTree chk_7p_big 3 536 = true := allTree_succ_intro n_d2_536 n_d2_540
  have n_d4_528 : allTree chk_7p_big 4 528 = true := allTree_succ_intro n_d3_528 n_d3_536
  have n_d5_512 : allTree chk_7p_big 5 512 = true := allTree_succ_intro n_d4_512 n_d4_528
  have n_d1_544 : allTree chk_7p_big 1 544 = true := allTree_succ_intro dr_7p_big_c_544 dr_7p_big_c_545
  have n_d1_546 : allTree chk_7p_big 1 546 = true := allTree_succ_intro dr_7p_big_c_546 dr_7p_big_c_547
  have n_d2_544 : allTree chk_7p_big 2 544 = true := allTree_succ_intro n_d1_544 n_d1_546
  have n_d1_548 : allTree chk_7p_big 1 548 = true := allTree_succ_intro dr_7p_big_c_548 dr_7p_big_c_549
  have n_d1_550 : allTree chk_7p_big 1 550 = true := allTree_succ_intro dr_7p_big_c_550 dr_7p_big_c_551
  have n_d2_548 : allTree chk_7p_big 2 548 = true := allTree_succ_intro n_d1_548 n_d1_550
  have n_d3_544 : allTree chk_7p_big 3 544 = true := allTree_succ_intro n_d2_544 n_d2_548
  have n_d1_552 : allTree chk_7p_big 1 552 = true := allTree_succ_intro dr_7p_big_c_552 dr_7p_big_c_553
  have n_d1_554 : allTree chk_7p_big 1 554 = true := allTree_succ_intro dr_7p_big_c_554 dr_7p_big_c_555
  have n_d2_552 : allTree chk_7p_big 2 552 = true := allTree_succ_intro n_d1_552 n_d1_554
  have n_d1_556 : allTree chk_7p_big 1 556 = true := allTree_succ_intro dr_7p_big_c_556 dr_7p_big_c_557
  have n_d1_558 : allTree chk_7p_big 1 558 = true := allTree_succ_intro dr_7p_big_c_558 dr_7p_big_c_559
  have n_d2_556 : allTree chk_7p_big 2 556 = true := allTree_succ_intro n_d1_556 n_d1_558
  have n_d3_552 : allTree chk_7p_big 3 552 = true := allTree_succ_intro n_d2_552 n_d2_556
  have n_d4_544 : allTree chk_7p_big 4 544 = true := allTree_succ_intro n_d3_544 n_d3_552
  have n_d1_560 : allTree chk_7p_big 1 560 = true := allTree_succ_intro dr_7p_big_c_560 dr_7p_big_c_561
  have n_d1_562 : allTree chk_7p_big 1 562 = true := allTree_succ_intro dr_7p_big_c_562 dr_7p_big_c_563
  have n_d2_560 : allTree chk_7p_big 2 560 = true := allTree_succ_intro n_d1_560 n_d1_562
  have n_d1_564 : allTree chk_7p_big 1 564 = true := allTree_succ_intro dr_7p_big_c_564 dr_7p_big_c_565
  have n_d1_566 : allTree chk_7p_big 1 566 = true := allTree_succ_intro dr_7p_big_c_566 dr_7p_big_c_567
  have n_d2_564 : allTree chk_7p_big 2 564 = true := allTree_succ_intro n_d1_564 n_d1_566
  have n_d3_560 : allTree chk_7p_big 3 560 = true := allTree_succ_intro n_d2_560 n_d2_564
  have n_d1_568 : allTree chk_7p_big 1 568 = true := allTree_succ_intro dr_7p_big_c_568 dr_7p_big_c_569
  have n_d1_570 : allTree chk_7p_big 1 570 = true := allTree_succ_intro dr_7p_big_c_570 dr_7p_big_c_571
  have n_d2_568 : allTree chk_7p_big 2 568 = true := allTree_succ_intro n_d1_568 n_d1_570
  have n_d1_572 : allTree chk_7p_big 1 572 = true := allTree_succ_intro dr_7p_big_c_572 dr_7p_big_c_573
  have n_d1_574 : allTree chk_7p_big 1 574 = true := allTree_succ_intro dr_7p_big_c_574 dr_7p_big_c_575
  have n_d2_572 : allTree chk_7p_big 2 572 = true := allTree_succ_intro n_d1_572 n_d1_574
  have n_d3_568 : allTree chk_7p_big 3 568 = true := allTree_succ_intro n_d2_568 n_d2_572
  have n_d4_560 : allTree chk_7p_big 4 560 = true := allTree_succ_intro n_d3_560 n_d3_568
  have n_d5_544 : allTree chk_7p_big 5 544 = true := allTree_succ_intro n_d4_544 n_d4_560
  have n_d6_512 : allTree chk_7p_big 6 512 = true := allTree_succ_intro n_d5_512 n_d5_544
  have n_d1_576 : allTree chk_7p_big 1 576 = true := allTree_succ_intro dr_7p_big_c_576 dr_7p_big_c_577
  have n_d1_578 : allTree chk_7p_big 1 578 = true := allTree_succ_intro dr_7p_big_c_578 dr_7p_big_c_579
  have n_d2_576 : allTree chk_7p_big 2 576 = true := allTree_succ_intro n_d1_576 n_d1_578
  have n_d1_580 : allTree chk_7p_big 1 580 = true := allTree_succ_intro dr_7p_big_c_580 dr_7p_big_c_581
  have n_d1_582 : allTree chk_7p_big 1 582 = true := allTree_succ_intro dr_7p_big_c_582 dr_7p_big_c_583
  have n_d2_580 : allTree chk_7p_big 2 580 = true := allTree_succ_intro n_d1_580 n_d1_582
  have n_d3_576 : allTree chk_7p_big 3 576 = true := allTree_succ_intro n_d2_576 n_d2_580
  have n_d1_584 : allTree chk_7p_big 1 584 = true := allTree_succ_intro dr_7p_big_c_584 dr_7p_big_c_585
  have n_d1_586 : allTree chk_7p_big 1 586 = true := allTree_succ_intro dr_7p_big_c_586 dr_7p_big_c_587
  have n_d2_584 : allTree chk_7p_big 2 584 = true := allTree_succ_intro n_d1_584 n_d1_586
  have n_d1_588 : allTree chk_7p_big 1 588 = true := allTree_succ_intro dr_7p_big_c_588 dr_7p_big_c_589
  have n_d1_590 : allTree chk_7p_big 1 590 = true := allTree_succ_intro dr_7p_big_c_590 dr_7p_big_c_591
  have n_d2_588 : allTree chk_7p_big 2 588 = true := allTree_succ_intro n_d1_588 n_d1_590
  have n_d3_584 : allTree chk_7p_big 3 584 = true := allTree_succ_intro n_d2_584 n_d2_588
  have n_d4_576 : allTree chk_7p_big 4 576 = true := allTree_succ_intro n_d3_576 n_d3_584
  have n_d1_592 : allTree chk_7p_big 1 592 = true := allTree_succ_intro dr_7p_big_c_592 dr_7p_big_c_593
  have n_d1_594 : allTree chk_7p_big 1 594 = true := allTree_succ_intro dr_7p_big_c_594 dr_7p_big_c_595
  have n_d2_592 : allTree chk_7p_big 2 592 = true := allTree_succ_intro n_d1_592 n_d1_594
  have n_d1_596 : allTree chk_7p_big 1 596 = true := allTree_succ_intro dr_7p_big_c_596 dr_7p_big_c_597
  have n_d1_598 : allTree chk_7p_big 1 598 = true := allTree_succ_intro dr_7p_big_c_598 dr_7p_big_c_599
  have n_d2_596 : allTree chk_7p_big 2 596 = true := allTree_succ_intro n_d1_596 n_d1_598
  have n_d3_592 : allTree chk_7p_big 3 592 = true := allTree_succ_intro n_d2_592 n_d2_596
  have n_d1_600 : allTree chk_7p_big 1 600 = true := allTree_succ_intro dr_7p_big_c_600 dr_7p_big_c_601
  have n_d1_602 : allTree chk_7p_big 1 602 = true := allTree_succ_intro dr_7p_big_c_602 dr_7p_big_c_603
  have n_d2_600 : allTree chk_7p_big 2 600 = true := allTree_succ_intro n_d1_600 n_d1_602
  have n_d1_604 : allTree chk_7p_big 1 604 = true := allTree_succ_intro dr_7p_big_c_604 dr_7p_big_c_605
  have n_d1_606 : allTree chk_7p_big 1 606 = true := allTree_succ_intro dr_7p_big_c_606 dr_7p_big_c_607
  have n_d2_604 : allTree chk_7p_big 2 604 = true := allTree_succ_intro n_d1_604 n_d1_606
  have n_d3_600 : allTree chk_7p_big 3 600 = true := allTree_succ_intro n_d2_600 n_d2_604
  have n_d4_592 : allTree chk_7p_big 4 592 = true := allTree_succ_intro n_d3_592 n_d3_600
  have n_d5_576 : allTree chk_7p_big 5 576 = true := allTree_succ_intro n_d4_576 n_d4_592
  have n_d1_608 : allTree chk_7p_big 1 608 = true := allTree_succ_intro dr_7p_big_c_608 dr_7p_big_c_609
  have n_d1_610 : allTree chk_7p_big 1 610 = true := allTree_succ_intro dr_7p_big_c_610 dr_7p_big_c_611
  have n_d2_608 : allTree chk_7p_big 2 608 = true := allTree_succ_intro n_d1_608 n_d1_610
  have n_d1_612 : allTree chk_7p_big 1 612 = true := allTree_succ_intro dr_7p_big_c_612 dr_7p_big_c_613
  have n_d1_614 : allTree chk_7p_big 1 614 = true := allTree_succ_intro dr_7p_big_c_614 dr_7p_big_c_615
  have n_d2_612 : allTree chk_7p_big 2 612 = true := allTree_succ_intro n_d1_612 n_d1_614
  have n_d3_608 : allTree chk_7p_big 3 608 = true := allTree_succ_intro n_d2_608 n_d2_612
  have n_d1_616 : allTree chk_7p_big 1 616 = true := allTree_succ_intro dr_7p_big_c_616 dr_7p_big_c_617
  have n_d1_618 : allTree chk_7p_big 1 618 = true := allTree_succ_intro dr_7p_big_c_618 dr_7p_big_c_619
  have n_d2_616 : allTree chk_7p_big 2 616 = true := allTree_succ_intro n_d1_616 n_d1_618
  have n_d1_620 : allTree chk_7p_big 1 620 = true := allTree_succ_intro dr_7p_big_c_620 dr_7p_big_c_621
  have n_d1_622 : allTree chk_7p_big 1 622 = true := allTree_succ_intro dr_7p_big_c_622 dr_7p_big_c_623
  have n_d2_620 : allTree chk_7p_big 2 620 = true := allTree_succ_intro n_d1_620 n_d1_622
  have n_d3_616 : allTree chk_7p_big 3 616 = true := allTree_succ_intro n_d2_616 n_d2_620
  have n_d4_608 : allTree chk_7p_big 4 608 = true := allTree_succ_intro n_d3_608 n_d3_616
  have n_d1_624 : allTree chk_7p_big 1 624 = true := allTree_succ_intro dr_7p_big_c_624 dr_7p_big_c_625
  have n_d1_626 : allTree chk_7p_big 1 626 = true := allTree_succ_intro dr_7p_big_c_626 dr_7p_big_c_627
  have n_d2_624 : allTree chk_7p_big 2 624 = true := allTree_succ_intro n_d1_624 n_d1_626
  have n_d1_628 : allTree chk_7p_big 1 628 = true := allTree_succ_intro dr_7p_big_c_628 dr_7p_big_c_629
  have n_d1_630 : allTree chk_7p_big 1 630 = true := allTree_succ_intro dr_7p_big_c_630 dr_7p_big_c_631
  have n_d2_628 : allTree chk_7p_big 2 628 = true := allTree_succ_intro n_d1_628 n_d1_630
  have n_d3_624 : allTree chk_7p_big 3 624 = true := allTree_succ_intro n_d2_624 n_d2_628
  have n_d1_632 : allTree chk_7p_big 1 632 = true := allTree_succ_intro dr_7p_big_c_632 dr_7p_big_c_633
  have n_d1_634 : allTree chk_7p_big 1 634 = true := allTree_succ_intro dr_7p_big_c_634 dr_7p_big_c_635
  have n_d2_632 : allTree chk_7p_big 2 632 = true := allTree_succ_intro n_d1_632 n_d1_634
  have n_d1_636 : allTree chk_7p_big 1 636 = true := allTree_succ_intro dr_7p_big_c_636 dr_7p_big_c_637
  have n_d1_638 : allTree chk_7p_big 1 638 = true := allTree_succ_intro dr_7p_big_c_638 dr_7p_big_c_639
  have n_d2_636 : allTree chk_7p_big 2 636 = true := allTree_succ_intro n_d1_636 n_d1_638
  have n_d3_632 : allTree chk_7p_big 3 632 = true := allTree_succ_intro n_d2_632 n_d2_636
  have n_d4_624 : allTree chk_7p_big 4 624 = true := allTree_succ_intro n_d3_624 n_d3_632
  have n_d5_608 : allTree chk_7p_big 5 608 = true := allTree_succ_intro n_d4_608 n_d4_624
  have n_d6_576 : allTree chk_7p_big 6 576 = true := allTree_succ_intro n_d5_576 n_d5_608
  have n_d7_512 : allTree chk_7p_big 7 512 = true := allTree_succ_intro n_d6_512 n_d6_576
  have n_d1_640 : allTree chk_7p_big 1 640 = true := allTree_succ_intro dr_7p_big_c_640 dr_7p_big_c_641
  have n_d1_642 : allTree chk_7p_big 1 642 = true := allTree_succ_intro dr_7p_big_c_642 dr_7p_big_c_643
  have n_d2_640 : allTree chk_7p_big 2 640 = true := allTree_succ_intro n_d1_640 n_d1_642
  have n_d1_644 : allTree chk_7p_big 1 644 = true := allTree_succ_intro dr_7p_big_c_644 dr_7p_big_c_645
  have n_d1_646 : allTree chk_7p_big 1 646 = true := allTree_succ_intro dr_7p_big_c_646 dr_7p_big_c_647
  have n_d2_644 : allTree chk_7p_big 2 644 = true := allTree_succ_intro n_d1_644 n_d1_646
  have n_d3_640 : allTree chk_7p_big 3 640 = true := allTree_succ_intro n_d2_640 n_d2_644
  have n_d1_648 : allTree chk_7p_big 1 648 = true := allTree_succ_intro dr_7p_big_c_648 dr_7p_big_c_649
  have n_d1_650 : allTree chk_7p_big 1 650 = true := allTree_succ_intro dr_7p_big_c_650 dr_7p_big_c_651
  have n_d2_648 : allTree chk_7p_big 2 648 = true := allTree_succ_intro n_d1_648 n_d1_650
  have n_d1_652 : allTree chk_7p_big 1 652 = true := allTree_succ_intro dr_7p_big_c_652 dr_7p_big_c_653
  have n_d1_654 : allTree chk_7p_big 1 654 = true := allTree_succ_intro dr_7p_big_c_654 dr_7p_big_c_655
  have n_d2_652 : allTree chk_7p_big 2 652 = true := allTree_succ_intro n_d1_652 n_d1_654
  have n_d3_648 : allTree chk_7p_big 3 648 = true := allTree_succ_intro n_d2_648 n_d2_652
  have n_d4_640 : allTree chk_7p_big 4 640 = true := allTree_succ_intro n_d3_640 n_d3_648
  have n_d1_656 : allTree chk_7p_big 1 656 = true := allTree_succ_intro dr_7p_big_c_656 dr_7p_big_c_657
  have n_d1_658 : allTree chk_7p_big 1 658 = true := allTree_succ_intro dr_7p_big_c_658 dr_7p_big_c_659
  have n_d2_656 : allTree chk_7p_big 2 656 = true := allTree_succ_intro n_d1_656 n_d1_658
  have n_d1_660 : allTree chk_7p_big 1 660 = true := allTree_succ_intro dr_7p_big_c_660 dr_7p_big_c_661
  have n_d1_662 : allTree chk_7p_big 1 662 = true := allTree_succ_intro dr_7p_big_c_662 dr_7p_big_c_663
  have n_d2_660 : allTree chk_7p_big 2 660 = true := allTree_succ_intro n_d1_660 n_d1_662
  have n_d3_656 : allTree chk_7p_big 3 656 = true := allTree_succ_intro n_d2_656 n_d2_660
  have n_d1_664 : allTree chk_7p_big 1 664 = true := allTree_succ_intro dr_7p_big_c_664 dr_7p_big_c_665
  have n_d1_666 : allTree chk_7p_big 1 666 = true := allTree_succ_intro dr_7p_big_c_666 dr_7p_big_c_667
  have n_d2_664 : allTree chk_7p_big 2 664 = true := allTree_succ_intro n_d1_664 n_d1_666
  have n_d1_668 : allTree chk_7p_big 1 668 = true := allTree_succ_intro dr_7p_big_c_668 dr_7p_big_c_669
  have n_d1_670 : allTree chk_7p_big 1 670 = true := allTree_succ_intro dr_7p_big_c_670 dr_7p_big_c_671
  have n_d2_668 : allTree chk_7p_big 2 668 = true := allTree_succ_intro n_d1_668 n_d1_670
  have n_d3_664 : allTree chk_7p_big 3 664 = true := allTree_succ_intro n_d2_664 n_d2_668
  have n_d4_656 : allTree chk_7p_big 4 656 = true := allTree_succ_intro n_d3_656 n_d3_664
  have n_d5_640 : allTree chk_7p_big 5 640 = true := allTree_succ_intro n_d4_640 n_d4_656
  have n_d1_672 : allTree chk_7p_big 1 672 = true := allTree_succ_intro dr_7p_big_c_672 dr_7p_big_c_673
  have n_d1_674 : allTree chk_7p_big 1 674 = true := allTree_succ_intro dr_7p_big_c_674 dr_7p_big_c_675
  have n_d2_672 : allTree chk_7p_big 2 672 = true := allTree_succ_intro n_d1_672 n_d1_674
  have n_d1_676 : allTree chk_7p_big 1 676 = true := allTree_succ_intro dr_7p_big_c_676 dr_7p_big_c_677
  have n_d1_678 : allTree chk_7p_big 1 678 = true := allTree_succ_intro dr_7p_big_c_678 dr_7p_big_c_679
  have n_d2_676 : allTree chk_7p_big 2 676 = true := allTree_succ_intro n_d1_676 n_d1_678
  have n_d3_672 : allTree chk_7p_big 3 672 = true := allTree_succ_intro n_d2_672 n_d2_676
  have n_d1_680 : allTree chk_7p_big 1 680 = true := allTree_succ_intro dr_7p_big_c_680 dr_7p_big_c_681
  have n_d1_682 : allTree chk_7p_big 1 682 = true := allTree_succ_intro dr_7p_big_c_682 dr_7p_big_c_683
  have n_d2_680 : allTree chk_7p_big 2 680 = true := allTree_succ_intro n_d1_680 n_d1_682
  have n_d1_684 : allTree chk_7p_big 1 684 = true := allTree_succ_intro dr_7p_big_c_684 dr_7p_big_c_685
  have n_d1_686 : allTree chk_7p_big 1 686 = true := allTree_succ_intro dr_7p_big_c_686 dr_7p_big_c_687
  have n_d2_684 : allTree chk_7p_big 2 684 = true := allTree_succ_intro n_d1_684 n_d1_686
  have n_d3_680 : allTree chk_7p_big 3 680 = true := allTree_succ_intro n_d2_680 n_d2_684
  have n_d4_672 : allTree chk_7p_big 4 672 = true := allTree_succ_intro n_d3_672 n_d3_680
  have n_d1_688 : allTree chk_7p_big 1 688 = true := allTree_succ_intro dr_7p_big_c_688 dr_7p_big_c_689
  have n_d1_690 : allTree chk_7p_big 1 690 = true := allTree_succ_intro dr_7p_big_c_690 dr_7p_big_c_691
  have n_d2_688 : allTree chk_7p_big 2 688 = true := allTree_succ_intro n_d1_688 n_d1_690
  have n_d1_692 : allTree chk_7p_big 1 692 = true := allTree_succ_intro dr_7p_big_c_692 dr_7p_big_c_693
  have n_d1_694 : allTree chk_7p_big 1 694 = true := allTree_succ_intro dr_7p_big_c_694 dr_7p_big_c_695
  have n_d2_692 : allTree chk_7p_big 2 692 = true := allTree_succ_intro n_d1_692 n_d1_694
  have n_d3_688 : allTree chk_7p_big 3 688 = true := allTree_succ_intro n_d2_688 n_d2_692
  have n_d1_696 : allTree chk_7p_big 1 696 = true := allTree_succ_intro dr_7p_big_c_696 dr_7p_big_c_697
  have n_d1_698 : allTree chk_7p_big 1 698 = true := allTree_succ_intro dr_7p_big_c_698 dr_7p_big_c_699
  have n_d2_696 : allTree chk_7p_big 2 696 = true := allTree_succ_intro n_d1_696 n_d1_698
  have n_d1_700 : allTree chk_7p_big 1 700 = true := allTree_succ_intro dr_7p_big_c_700 dr_7p_big_c_701
  have n_d1_702 : allTree chk_7p_big 1 702 = true := allTree_succ_intro dr_7p_big_c_702 dr_7p_big_c_703
  have n_d2_700 : allTree chk_7p_big 2 700 = true := allTree_succ_intro n_d1_700 n_d1_702
  have n_d3_696 : allTree chk_7p_big 3 696 = true := allTree_succ_intro n_d2_696 n_d2_700
  have n_d4_688 : allTree chk_7p_big 4 688 = true := allTree_succ_intro n_d3_688 n_d3_696
  have n_d5_672 : allTree chk_7p_big 5 672 = true := allTree_succ_intro n_d4_672 n_d4_688
  have n_d6_640 : allTree chk_7p_big 6 640 = true := allTree_succ_intro n_d5_640 n_d5_672
  have n_d1_704 : allTree chk_7p_big 1 704 = true := allTree_succ_intro dr_7p_big_c_704 dr_7p_big_c_705
  have n_d1_706 : allTree chk_7p_big 1 706 = true := allTree_succ_intro dr_7p_big_c_706 dr_7p_big_c_707
  have n_d2_704 : allTree chk_7p_big 2 704 = true := allTree_succ_intro n_d1_704 n_d1_706
  have n_d1_708 : allTree chk_7p_big 1 708 = true := allTree_succ_intro dr_7p_big_c_708 dr_7p_big_c_709
  have n_d1_710 : allTree chk_7p_big 1 710 = true := allTree_succ_intro dr_7p_big_c_710 dr_7p_big_c_711
  have n_d2_708 : allTree chk_7p_big 2 708 = true := allTree_succ_intro n_d1_708 n_d1_710
  have n_d3_704 : allTree chk_7p_big 3 704 = true := allTree_succ_intro n_d2_704 n_d2_708
  have n_d1_712 : allTree chk_7p_big 1 712 = true := allTree_succ_intro dr_7p_big_c_712 dr_7p_big_c_713
  have n_d1_714 : allTree chk_7p_big 1 714 = true := allTree_succ_intro dr_7p_big_c_714 dr_7p_big_c_715
  have n_d2_712 : allTree chk_7p_big 2 712 = true := allTree_succ_intro n_d1_712 n_d1_714
  have n_d1_716 : allTree chk_7p_big 1 716 = true := allTree_succ_intro dr_7p_big_c_716 dr_7p_big_c_717
  have n_d1_718 : allTree chk_7p_big 1 718 = true := allTree_succ_intro dr_7p_big_c_718 dr_7p_big_c_719
  have n_d2_716 : allTree chk_7p_big 2 716 = true := allTree_succ_intro n_d1_716 n_d1_718
  have n_d3_712 : allTree chk_7p_big 3 712 = true := allTree_succ_intro n_d2_712 n_d2_716
  have n_d4_704 : allTree chk_7p_big 4 704 = true := allTree_succ_intro n_d3_704 n_d3_712
  have n_d1_720 : allTree chk_7p_big 1 720 = true := allTree_succ_intro dr_7p_big_c_720 dr_7p_big_c_721
  have n_d1_722 : allTree chk_7p_big 1 722 = true := allTree_succ_intro dr_7p_big_c_722 dr_7p_big_c_723
  have n_d2_720 : allTree chk_7p_big 2 720 = true := allTree_succ_intro n_d1_720 n_d1_722
  have n_d1_724 : allTree chk_7p_big 1 724 = true := allTree_succ_intro dr_7p_big_c_724 dr_7p_big_c_725
  have n_d1_726 : allTree chk_7p_big 1 726 = true := allTree_succ_intro dr_7p_big_c_726 dr_7p_big_c_727
  have n_d2_724 : allTree chk_7p_big 2 724 = true := allTree_succ_intro n_d1_724 n_d1_726
  have n_d3_720 : allTree chk_7p_big 3 720 = true := allTree_succ_intro n_d2_720 n_d2_724
  have n_d1_728 : allTree chk_7p_big 1 728 = true := allTree_succ_intro dr_7p_big_c_728 dr_7p_big_c_729
  have n_d1_730 : allTree chk_7p_big 1 730 = true := allTree_succ_intro dr_7p_big_c_730 dr_7p_big_c_731
  have n_d2_728 : allTree chk_7p_big 2 728 = true := allTree_succ_intro n_d1_728 n_d1_730
  have n_d1_732 : allTree chk_7p_big 1 732 = true := allTree_succ_intro dr_7p_big_c_732 dr_7p_big_c_733
  have n_d1_734 : allTree chk_7p_big 1 734 = true := allTree_succ_intro dr_7p_big_c_734 dr_7p_big_emp_d0_735
  have n_d2_732 : allTree chk_7p_big 2 732 = true := allTree_succ_intro n_d1_732 n_d1_734
  have n_d3_728 : allTree chk_7p_big 3 728 = true := allTree_succ_intro n_d2_728 n_d2_732
  have n_d4_720 : allTree chk_7p_big 4 720 = true := allTree_succ_intro n_d3_720 n_d3_728
  have n_d5_704 : allTree chk_7p_big 5 704 = true := allTree_succ_intro n_d4_704 n_d4_720
  have n_d6_704 : allTree chk_7p_big 6 704 = true := allTree_succ_intro n_d5_704 dr_7p_big_emp_d5_736
  have n_d7_640 : allTree chk_7p_big 7 640 = true := allTree_succ_intro n_d6_640 n_d6_704
  have n_d8_512 : allTree chk_7p_big 8 512 = true := allTree_succ_intro n_d7_512 n_d7_640
  have n_d9_512 : allTree chk_7p_big 9 512 = true := allTree_succ_intro n_d8_512 dr_7p_big_emp_d8_768
  have n_d10_0 : allTree chk_7p_big 10 0 = true := allTree_succ_intro n_d9_0 n_d9_512
  exact n_d10_0

private def ksB_7p_sm0 : List (ℕ × ℕ) := [(151, 349), (152, 111), (153, 67), (154, 48), (155, 38), (157, 132), (158, 75), (159, 52), (160, 40), (162, 161), (163, 84), (164, 57), (165, 44), (166, 35), (167, 201), (168, 95), (169, 63), (170, 47), (171, 38), (172, 263), (173, 109), (174, 69), (175, 51), (176, 40), (177, 372), (178, 127), (179, 77), (180, 55), (181, 43), (183, 149), (184, 85), (185, 60), (186, 47), (188, 179), (189, 95), (190, 65), (191, 50), (192, 40), (193, 221), (194, 108), (195, 71), (196, 54), (197, 43), (198, 284), (199, 122), (200, 78), (201, 58), (202, 46), (203, 392), (204, 141), (205, 86), (206, 62), (207, 49), (209, 164), (210, 95), (211, 68), (212, 52), (214, 196), (215, 106), (216, 73), (217, 56), (218, 46), (219, 239), (220, 119)]
private lemma ksB_7p_sm0_sort : strictSorted (ksB_7p_sm0.map Prod.fst) = true := by decide
private lemma ksB_7p_sm0_ok : ksB_7p_sm0.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 500 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 7 true kb.2 kb.1) = true := by decide

private def chk_7p_sm0 (j : ℕ) : Bool := checkDRChunk 7 true mac_7p ksB_7p_sm0 32 5 (j * 2 ^ 5)
private lemma dr_7p_sm0_ok : allTree chk_7p_sm0 3 0 = true := by decide

private def ksB_7p_sm1 : List (ℕ × ℕ) := [(221, 80), (222, 60), (223, 48), (224, 303), (225, 135), (226, 87), (227, 64), (228, 51), (229, 408), (230, 154), (231, 95), (232, 69), (233, 55), (235, 179), (236, 105), (237, 75), (238, 58), (240, 211), (241, 117), (242, 81), (243, 62), (245, 255), (246, 130), (247, 88), (248, 66), (249, 53), (250, 320), (251, 147), (252, 95), (253, 71), (254, 57), (255, 423), (256, 167), (257, 104), (258, 76), (259, 60), (261, 192), (262, 115), (263, 82), (264, 64), (266, 225), (267, 127), (268, 88), (269, 68), (271, 270), (272, 141), (273, 95), (274, 72), (275, 58), (276, 335), (277, 158), (278, 104), (279, 77), (280, 62), (281, 435), (282, 179), (283, 113), (284, 83), (285, 65), (287, 205), (288, 124), (289, 89), (290, 69), (292, 239)]
private lemma ksB_7p_sm1_sort : strictSorted (ksB_7p_sm1.map Prod.fst) = true := by decide
private lemma ksB_7p_sm1_ok : ksB_7p_sm1.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 500 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 7 true kb.2 kb.1) = true := by decide

private def chk_7p_sm1 (j : ℕ) : Bool := checkDRChunk 7 true mac_7p ksB_7p_sm1 32 5 (j * 2 ^ 5)
private lemma dr_7p_sm1_ok : allTree chk_7p_sm1 3 0 = true := by decide

private def ksB_7p_sm2 : List (ℕ × ℕ) := [(293, 136), (294, 95), (295, 74), (297, 284), (298, 151), (299, 103), (300, 78), (301, 63), (302, 349), (303, 169), (304, 111), (305, 83), (306, 67), (307, 446), (308, 190), (309, 121), (310, 89), (311, 71), (313, 217), (314, 132), (315, 95), (316, 75), (318, 251), (319, 145), (320, 102), (321, 79), (323, 297), (324, 161), (325, 110), (326, 84), (327, 68), (328, 361), (329, 179), (330, 119), (331, 90), (332, 72), (333, 456), (334, 201), (335, 129), (336, 95), (337, 76), (339, 228), (340, 141), (341, 102), (342, 80), (344, 263), (345, 154), (346, 109), (347, 85), (349, 309), (350, 170), (351, 117), (352, 90), (354, 372), (355, 189), (356, 127), (357, 95), (358, 77), (359, 464), (360, 211), (361, 137), (362, 102), (363, 81), (365, 239)]
private lemma ksB_7p_sm2_sort : strictSorted (ksB_7p_sm2.map Prod.fst) = true := by decide
private lemma ksB_7p_sm2_ok : ksB_7p_sm2.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 500 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 7 true kb.2 kb.1) = true := by decide

private def chk_7p_sm2 (j : ℕ) : Bool := checkDRChunk 7 true mac_7p ksB_7p_sm2 32 5 (j * 2 ^ 5)
private lemma dr_7p_sm2_ok : allTree chk_7p_sm2 3 0 = true := by decide

private def ksB_7p_sm3 : List (ℕ × ℕ) := [(366, 149), (367, 108), (368, 85), (370, 274), (371, 163), (372, 116), (373, 90), (375, 320), (376, 179), (377, 124), (378, 95), (380, 382), (381, 198), (382, 134), (383, 101), (384, 82), (385, 472), (386, 221), (387, 144), (388, 108), (389, 86), (391, 249), (392, 157), (393, 115), (394, 90), (396, 284), (397, 171), (398, 122), (399, 95), (401, 330), (402, 187), (403, 131), (404, 101), (406, 392), (407, 207), (408, 141), (409, 107), (410, 86), (411, 479), (412, 230), (413, 152), (414, 113), (415, 91), (417, 259), (418, 164), (419, 121), (420, 95), (422, 294), (423, 179), (424, 129), (425, 101), (427, 340), (428, 196), (429, 138), (430, 106), (432, 400), (433, 215), (434, 148), (435, 112), (436, 91), (437, 485), (438, 239), (439, 159), (440, 119)]
private lemma ksB_7p_sm3_sort : strictSorted (ksB_7p_sm3.map Prod.fst) = true := by decide
private lemma ksB_7p_sm3_ok : ksB_7p_sm3.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 500 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 7 true kb.2 kb.1) = true := by decide

private def chk_7p_sm3 (j : ℕ) : Bool := checkDRChunk 7 true mac_7p ksB_7p_sm3 32 5 (j * 2 ^ 5)
private lemma dr_7p_sm3_ok : allTree chk_7p_sm3 3 0 = true := by decide

private def ksB_7p_sm4 : List (ℕ × ℕ) := [(441, 95), (443, 268), (444, 172), (445, 127), (446, 100), (448, 303), (449, 186), (450, 135), (451, 106), (453, 349), (454, 203), (455, 144), (456, 111), (458, 408), (459, 223), (460, 154), (461, 118), (463, 491), (464, 247), (465, 166), (466, 125), (467, 100), (469, 276), (470, 179), (471, 132), (472, 105), (474, 312), (475, 194), (476, 141), (477, 111), (479, 357), (480, 211), (481, 150), (482, 117), (484, 416), (485, 231), (486, 161), (487, 123), (489, 496), (490, 255), (491, 172), (492, 130), (493, 105), (495, 284), (496, 186), (497, 138), (498, 110), (500, 320)]
private lemma ksB_7p_sm4_sort : strictSorted (ksB_7p_sm4.map Prod.fst) = true := by decide
private lemma ksB_7p_sm4_ok : ksB_7p_sm4.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 500 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 7 true kb.2 kb.1) = true := by decide

private def chk_7p_sm4 (j : ℕ) : Bool := checkDRChunk 7 true mac_7p ksB_7p_sm4 32 5 (j * 2 ^ 5)
private lemma dr_7p_sm4_ok : allTree chk_7p_sm4 3 0 = true := by decide
private def cov_7p_fn : ℕ → Bool := checkKsCover 151 500 [ksB_7p_big, ksB_7p_sm0, ksB_7p_sm1, ksB_7p_sm2, ksB_7p_sm3, ksB_7p_sm4]
private lemma cov_7p_c0 : allTree cov_7p_fn 6 0 = true := by decide
private lemma cov_7p_c1 : allTree cov_7p_fn 6 64 = true := by decide
private lemma cov_7p_c2 : allTree cov_7p_fn 6 128 = true := by decide
private lemma cov_7p_c3 : allTree cov_7p_fn 6 192 = true := by decide
private lemma cov_7p_c4 : allTree cov_7p_fn 6 256 = true := by decide
private lemma cov_7p_c5 : allTree cov_7p_fn 6 320 = true := by decide
private lemma cov_7p_c6 : allTree cov_7p_fn 6 384 = true := by decide
private lemma cov_7p_c7 : allTree cov_7p_fn 6 448 = true := by decide

private lemma cov_7p_ok : allTree cov_7p_fn 9 0 = true := by
  have g0 := allTree_succ_intro cov_7p_c0 cov_7p_c1
  have g1 := allTree_succ_intro cov_7p_c2 cov_7p_c3
  have g2 := allTree_succ_intro cov_7p_c4 cov_7p_c5
  have g3 := allTree_succ_intro cov_7p_c6 cov_7p_c7
  exact allTree_succ_intro (allTree_succ_intro g0 g1) (allTree_succ_intro g2 g3)


private lemma dr_7p_range_empty :
    ∀ k : ℕ, 151 ≤ k → k ≤ 500 → SyrOddCycleAny 7 1 k → False := by
  intro k hk_lo hk_hi c
  obtain ⟨L, hL_mem, ⟨k', B⟩, hkb_mem, hfst⟩ :=
    checkKsCover_mem (sublists := [ksB_7p_big, ksB_7p_sm0, ksB_7p_sm1, ksB_7p_sm2, ksB_7p_sm3, ksB_7p_sm4]) cov_7p_ok hk_lo hk_hi (by omega)
  dsimp at hfst; subst hfst
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL_mem
  rcases hL_mem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkDRList_sound (a := 7) (k_hi := 500) (dOdd := 5) (dChunks := 10)
      (b := 1) (macT := mac_7p) (ksB := ksB_7p_big) (blocks := 32)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_7p check_mac_7p ksB_7p_big_sort ksB_7p_big_ok dr_7p_big_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 7) (k_hi := 500) (dOdd := 5) (dChunks := 3)
      (b := 1) (macT := mac_7p) (ksB := ksB_7p_sm0) (blocks := 32)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_7p check_mac_7p ksB_7p_sm0_sort ksB_7p_sm0_ok dr_7p_sm0_ok hkb_mem c
  · exact checkDRList_sound (a := 7) (k_hi := 500) (dOdd := 5) (dChunks := 3)
      (b := 1) (macT := mac_7p) (ksB := ksB_7p_sm1) (blocks := 32)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_7p check_mac_7p ksB_7p_sm1_sort ksB_7p_sm1_ok dr_7p_sm1_ok hkb_mem c
  · exact checkDRList_sound (a := 7) (k_hi := 500) (dOdd := 5) (dChunks := 3)
      (b := 1) (macT := mac_7p) (ksB := ksB_7p_sm2) (blocks := 32)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_7p check_mac_7p ksB_7p_sm2_sort ksB_7p_sm2_ok dr_7p_sm2_ok hkb_mem c
  · exact checkDRList_sound (a := 7) (k_hi := 500) (dOdd := 5) (dChunks := 3)
      (b := 1) (macT := mac_7p) (ksB := ksB_7p_sm3) (blocks := 32)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_7p check_mac_7p ksB_7p_sm3_sort ksB_7p_sm3_ok dr_7p_sm3_ok hkb_mem c
  · exact checkDRList_sound (a := 7) (k_hi := 500) (dOdd := 5) (dChunks := 3)
      (b := 1) (macT := mac_7p) (ksB := ksB_7p_sm4) (blocks := 32)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_7p check_mac_7p ksB_7p_sm4_sort ksB_7p_sm4_ok dr_7p_sm4_ok hkb_mem c

private def mac_7m (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) ((5, 33614, 103)) ((4, 9604, 103))) (cond (Nat.ble r 6) ((3, 5488, 103)) ((3, 686, 17)))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) ((3, 1372, 47)) ((4, 4802, 201))) (cond (Nat.ble r 14) ((6, 235298, 11765)) ((5, 33614, 1921))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) ((3, 686, 45)) ((4, 9604, 703))) (cond (Nat.ble r 22) ((3, 2744, 223)) ((3, 686, 59)))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) ((2, 196, 19)) ((3, 1372, 143))) (cond (Nat.ble r 30) ((5, 67228, 7563)) ((2, 392, 47)))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) ((4, 4802, 615)) ((4, 19208, 2607))) (cond (Nat.ble r 38) ((5, 67228, 9663)) ((3, 686, 103)))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) ((5, 33614, 5351)) ((4, 4802, 801))) (cond (Nat.ble r 46) ((6, 235298, 41177)) ((3, 686, 125))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) ((4, 4802, 915)) ((2, 1568, 311))) (cond (Nat.ble r 54) ((3, 1372, 283)) ((1, 14, 3)))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) ((2, 392, 87)) ((3, 686, 157))) (cond (Nat.ble r 62) ((5, 33614, 7983)) ((1, 224, 55))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) ((6, 235298, 59545)) ((3, 5488, 1431))) (cond (Nat.ble r 70) ((5, 33614, 9033)) ((2, 98, 27)))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) ((3, 686, 195)) ((4, 9604, 2803))) (cond (Nat.ble r 78) ((6, 470596, 141179)) ((4, 4802, 1475))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) ((4, 4802, 1515)) ((3, 2744, 887))) (cond (Nat.ble r 86) ((5, 33614, 11133)) ((2, 98, 33)))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) ((1, 896, 311)) ((3, 686, 243))) (cond (Nat.ble r 94) ((5, 33614, 12185)) ((3, 1372, 507)))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) ((4, 9604, 3631)) ((5, 67228, 25931))) (cond (Nat.ble r 102) ((5, 33614, 13235)) ((4, 4802, 1921)))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) ((4, 4802, 1965)) ((2, 784, 327))) (cond (Nat.ble r 110) ((4, 38416, 16327)) ((4, 4802, 2075))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) ((4, 9604, 4231)) ((3, 1372, 615))) (cond (Nat.ble r 118) ((3, 686, 313)) ((2, 98, 45)))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) ((3, 1372, 647)) ((2, 98, 47))) (cond (Nat.ble r 126) ((4, 4802, 2341)) ((3, 686, 339)))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) ((4, 19208, 9663)) ((5, 33614, 17167))) (cond (Nat.ble r 134) ((4, 4802, 2491)) ((2, 196, 103)))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) ((4, 4802, 2565)) ((3, 2744, 1487))) (cond (Nat.ble r 142) ((5, 134456, 73951)) ((4, 9604, 5351))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) ((2, 1568, 887)) ((5, 33614, 19267))) (cond (Nat.ble r 150) ((4, 4802, 2791)) ((2, 196, 115)))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) ((3, 686, 409)) ((4, 4802, 2901))) (cond (Nat.ble r 158) ((6, 235298, 144119)) ((3, 686, 425)))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) ((3, 5488, 3447)) ((5, 33614, 21369))) (cond (Nat.ble r 166) ((6, 235298, 151469)) ((2, 392, 255)))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) ((4, 9604, 6331)) ((3, 1372, 915))) (cond (Nat.ble r 174) ((5, 67228, 45379)) ((2, 784, 535))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) ((3, 2744, 1895)) ((3, 686, 479))) (cond (Nat.ble r 182) ((4, 4802, 3391)) ((0, 256, 183)))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) ((3, 686, 495)) ((2, 196, 143))) (cond (Nat.ble r 190) ((4, 9604, 7083)) ((2, 98, 73))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) ((5, 67228, 50627)) ((4, 4802, 3653))) (cond (Nat.ble r 198) ((4, 9604, 7383)) ((1, 112, 87)))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) ((2, 784, 615)) ((5, 33614, 26617))) (cond (Nat.ble r 206) ((7, 1647086, 1317669)) ((3, 2744, 2215))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) ((3, 1372, 1119)) ((4, 4802, 3953))) (cond (Nat.ble r 214) ((4, 9604, 7983)) ((1, 56, 47)))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) ((2, 98, 83)) ((2, 392, 335))) (cond (Nat.ble r 222) ((4, 19208, 16567)) ((4, 4802, 4175)))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) ((5, 33614, 29515)) ((6, 235298, 208407))) (cond (Nat.ble r 230) ((4, 19208, 17167)) ((3, 1372, 1235)))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) ((3, 2744, 2495)) ((3, 686, 629))) (cond (Nat.ble r 238) ((5, 33614, 31093)) ((3, 1372, 1279))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) ((5, 33614, 31615)) ((4, 4802, 4553))) (cond (Nat.ble r 246) ((2, 3136, 2999)) ((1, 28, 27)))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) ((4, 4802, 4665)) ((1, 448, 439))) (cond (Nat.ble r 254) ((3, 10976, 10839)) ((2, 196, 195))))))))
private lemma check_mac_7m : checkMacTable 7 false mac_7m = true := by decide
private lemma hpow_7m : fastPowR 7 10 500 < (((2 ^ 256) ^ 2) ^ 2) ^ 2 := by decide


private def ksB_7m_big : List (ℕ × ℕ) := [(166, 1636), (171, 611), (192, 3259), (197, 831), (218, 13321), (223, 1145), (228, 611), (249, 1636), (254, 769), (275, 2508), (280, 972), (285, 611), (301, 4486), (306, 1247), (311, 734), (316, 525), (327, 13321), (332, 1636), (337, 884), (342, 611), (358, 2232), (363, 1072), (368, 712), (373, 537), (384, 3259), (389, 1313), (394, 831), (399, 611), (410, 5446), (415, 1636), (420, 972), (425, 697), (430, 546), (436, 13321), (441, 2089), (446, 1145), (451, 795), (456, 611), (467, 2770), (472, 1361), (477, 908), (482, 685), (487, 553), (493, 3912), (498, 1636)]
private lemma ksB_7m_big_sort : strictSorted (ksB_7m_big.map Prod.fst) = true := by decide
private lemma ksB_7m_big_ok : ksB_7m_big.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 500 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 8 * 2 ^ 5)) &&
    checkBmin2048 7 false kb.2 kb.1) = true := by decide

private def chk_7m_big (j : ℕ) : Bool := checkDRChunk 7 false mac_7m ksB_7m_big 32 5 (j * 2 ^ 5)
private lemma dr_7m_big_c_0 : allTree chk_7m_big 0 0 = true := by decide
private lemma dr_7m_big_c_1 : allTree chk_7m_big 0 1 = true := by decide
private lemma dr_7m_big_c_2 : allTree chk_7m_big 0 2 = true := by decide
private lemma dr_7m_big_c_3 : allTree chk_7m_big 0 3 = true := by decide
private lemma dr_7m_big_c_4 : allTree chk_7m_big 0 4 = true := by decide
private lemma dr_7m_big_c_5 : allTree chk_7m_big 0 5 = true := by decide
private lemma dr_7m_big_c_6 : allTree chk_7m_big 0 6 = true := by decide
private lemma dr_7m_big_c_7 : allTree chk_7m_big 0 7 = true := by decide
private lemma dr_7m_big_c_8 : allTree chk_7m_big 0 8 = true := by decide
private lemma dr_7m_big_c_9 : allTree chk_7m_big 0 9 = true := by decide
private lemma dr_7m_big_c_10 : allTree chk_7m_big 0 10 = true := by decide
private lemma dr_7m_big_c_11 : allTree chk_7m_big 0 11 = true := by decide
private lemma dr_7m_big_c_12 : allTree chk_7m_big 0 12 = true := by decide
private lemma dr_7m_big_c_13 : allTree chk_7m_big 0 13 = true := by decide
private lemma dr_7m_big_c_14 : allTree chk_7m_big 0 14 = true := by decide
private lemma dr_7m_big_c_15 : allTree chk_7m_big 0 15 = true := by decide
private lemma dr_7m_big_c_16 : allTree chk_7m_big 0 16 = true := by decide
private lemma dr_7m_big_c_17 : allTree chk_7m_big 0 17 = true := by decide
private lemma dr_7m_big_c_18 : allTree chk_7m_big 0 18 = true := by decide
private lemma dr_7m_big_c_19 : allTree chk_7m_big 0 19 = true := by decide
private lemma dr_7m_big_c_20 : allTree chk_7m_big 0 20 = true := by decide
private lemma dr_7m_big_c_21 : allTree chk_7m_big 0 21 = true := by decide
private lemma dr_7m_big_c_22 : allTree chk_7m_big 0 22 = true := by decide
private lemma dr_7m_big_c_23 : allTree chk_7m_big 0 23 = true := by decide
private lemma dr_7m_big_c_24 : allTree chk_7m_big 0 24 = true := by decide
private lemma dr_7m_big_c_25 : allTree chk_7m_big 0 25 = true := by decide
private lemma dr_7m_big_c_26 : allTree chk_7m_big 0 26 = true := by decide
private lemma dr_7m_big_c_27 : allTree chk_7m_big 0 27 = true := by decide
private lemma dr_7m_big_c_28 : allTree chk_7m_big 0 28 = true := by decide
private lemma dr_7m_big_c_29 : allTree chk_7m_big 0 29 = true := by decide
private lemma dr_7m_big_c_30 : allTree chk_7m_big 0 30 = true := by decide
private lemma dr_7m_big_c_31 : allTree chk_7m_big 0 31 = true := by decide
private lemma dr_7m_big_c_32 : allTree chk_7m_big 0 32 = true := by decide
private lemma dr_7m_big_c_33 : allTree chk_7m_big 0 33 = true := by decide
private lemma dr_7m_big_c_34 : allTree chk_7m_big 0 34 = true := by decide
private lemma dr_7m_big_c_35 : allTree chk_7m_big 0 35 = true := by decide
private lemma dr_7m_big_c_36 : allTree chk_7m_big 0 36 = true := by decide
private lemma dr_7m_big_c_37 : allTree chk_7m_big 0 37 = true := by decide
private lemma dr_7m_big_c_38 : allTree chk_7m_big 0 38 = true := by decide
private lemma dr_7m_big_c_39 : allTree chk_7m_big 0 39 = true := by decide
private lemma dr_7m_big_c_40 : allTree chk_7m_big 0 40 = true := by decide
private lemma dr_7m_big_c_41 : allTree chk_7m_big 0 41 = true := by decide
private lemma dr_7m_big_c_42 : allTree chk_7m_big 0 42 = true := by decide
private lemma dr_7m_big_c_43 : allTree chk_7m_big 0 43 = true := by decide
private lemma dr_7m_big_c_44 : allTree chk_7m_big 0 44 = true := by decide
private lemma dr_7m_big_c_45 : allTree chk_7m_big 0 45 = true := by decide
private lemma dr_7m_big_c_46 : allTree chk_7m_big 0 46 = true := by decide
private lemma dr_7m_big_c_47 : allTree chk_7m_big 0 47 = true := by decide
private lemma dr_7m_big_c_48 : allTree chk_7m_big 0 48 = true := by decide
private lemma dr_7m_big_c_49 : allTree chk_7m_big 0 49 = true := by decide
private lemma dr_7m_big_c_50 : allTree chk_7m_big 0 50 = true := by decide
private lemma dr_7m_big_c_51 : allTree chk_7m_big 0 51 = true := by decide
private lemma dr_7m_big_c_52 : allTree chk_7m_big 0 52 = true := by decide
private lemma dr_7m_big_c_53 : allTree chk_7m_big 0 53 = true := by decide
private lemma dr_7m_big_c_54 : allTree chk_7m_big 0 54 = true := by decide
private lemma dr_7m_big_c_55 : allTree chk_7m_big 0 55 = true := by decide
private lemma dr_7m_big_c_56 : allTree chk_7m_big 0 56 = true := by decide
private lemma dr_7m_big_c_57 : allTree chk_7m_big 0 57 = true := by decide
private lemma dr_7m_big_c_58 : allTree chk_7m_big 0 58 = true := by decide
private lemma dr_7m_big_c_59 : allTree chk_7m_big 0 59 = true := by decide
private lemma dr_7m_big_c_60 : allTree chk_7m_big 0 60 = true := by decide
private lemma dr_7m_big_c_61 : allTree chk_7m_big 0 61 = true := by decide
private lemma dr_7m_big_c_62 : allTree chk_7m_big 0 62 = true := by decide
private lemma dr_7m_big_c_63 : allTree chk_7m_big 0 63 = true := by decide
private lemma dr_7m_big_c_64 : allTree chk_7m_big 0 64 = true := by decide
private lemma dr_7m_big_c_65 : allTree chk_7m_big 0 65 = true := by decide
private lemma dr_7m_big_c_66 : allTree chk_7m_big 0 66 = true := by decide
private lemma dr_7m_big_c_67 : allTree chk_7m_big 0 67 = true := by decide
private lemma dr_7m_big_c_68 : allTree chk_7m_big 0 68 = true := by decide
private lemma dr_7m_big_c_69 : allTree chk_7m_big 0 69 = true := by decide
private lemma dr_7m_big_c_70 : allTree chk_7m_big 0 70 = true := by decide
private lemma dr_7m_big_c_71 : allTree chk_7m_big 0 71 = true := by decide
private lemma dr_7m_big_c_72 : allTree chk_7m_big 0 72 = true := by decide
private lemma dr_7m_big_c_73 : allTree chk_7m_big 0 73 = true := by decide
private lemma dr_7m_big_c_74 : allTree chk_7m_big 0 74 = true := by decide
private lemma dr_7m_big_c_75 : allTree chk_7m_big 0 75 = true := by decide
private lemma dr_7m_big_c_76 : allTree chk_7m_big 0 76 = true := by decide
private lemma dr_7m_big_c_77 : allTree chk_7m_big 0 77 = true := by decide
private lemma dr_7m_big_c_78 : allTree chk_7m_big 0 78 = true := by decide
private lemma dr_7m_big_c_79 : allTree chk_7m_big 0 79 = true := by decide
private lemma dr_7m_big_c_80 : allTree chk_7m_big 0 80 = true := by decide
private lemma dr_7m_big_c_81 : allTree chk_7m_big 0 81 = true := by decide
private lemma dr_7m_big_c_82 : allTree chk_7m_big 0 82 = true := by decide
private lemma dr_7m_big_c_83 : allTree chk_7m_big 0 83 = true := by decide
private lemma dr_7m_big_c_84 : allTree chk_7m_big 0 84 = true := by decide
private lemma dr_7m_big_c_85 : allTree chk_7m_big 0 85 = true := by decide
private lemma dr_7m_big_c_86 : allTree chk_7m_big 0 86 = true := by decide
private lemma dr_7m_big_c_87 : allTree chk_7m_big 0 87 = true := by decide
private lemma dr_7m_big_c_88 : allTree chk_7m_big 0 88 = true := by decide
private lemma dr_7m_big_c_89 : allTree chk_7m_big 0 89 = true := by decide
private lemma dr_7m_big_c_90 : allTree chk_7m_big 0 90 = true := by decide
private lemma dr_7m_big_c_91 : allTree chk_7m_big 0 91 = true := by decide
private lemma dr_7m_big_c_92 : allTree chk_7m_big 0 92 = true := by decide
private lemma dr_7m_big_c_93 : allTree chk_7m_big 0 93 = true := by decide
private lemma dr_7m_big_c_94 : allTree chk_7m_big 0 94 = true := by decide
private lemma dr_7m_big_c_95 : allTree chk_7m_big 0 95 = true := by decide
private lemma dr_7m_big_c_96 : allTree chk_7m_big 0 96 = true := by decide
private lemma dr_7m_big_c_97 : allTree chk_7m_big 0 97 = true := by decide
private lemma dr_7m_big_c_98 : allTree chk_7m_big 0 98 = true := by decide
private lemma dr_7m_big_c_99 : allTree chk_7m_big 0 99 = true := by decide
private lemma dr_7m_big_c_100 : allTree chk_7m_big 0 100 = true := by decide
private lemma dr_7m_big_c_101 : allTree chk_7m_big 0 101 = true := by decide
private lemma dr_7m_big_c_102 : allTree chk_7m_big 0 102 = true := by decide
private lemma dr_7m_big_c_103 : allTree chk_7m_big 0 103 = true := by decide
private lemma dr_7m_big_c_104 : allTree chk_7m_big 0 104 = true := by decide
private lemma dr_7m_big_c_105 : allTree chk_7m_big 0 105 = true := by decide
private lemma dr_7m_big_c_106 : allTree chk_7m_big 0 106 = true := by decide
private lemma dr_7m_big_c_107 : allTree chk_7m_big 0 107 = true := by decide
private lemma dr_7m_big_c_108 : allTree chk_7m_big 0 108 = true := by decide
private lemma dr_7m_big_c_109 : allTree chk_7m_big 0 109 = true := by decide
private lemma dr_7m_big_c_110 : allTree chk_7m_big 0 110 = true := by decide
private lemma dr_7m_big_c_111 : allTree chk_7m_big 0 111 = true := by decide
private lemma dr_7m_big_c_112 : allTree chk_7m_big 0 112 = true := by decide
private lemma dr_7m_big_c_113 : allTree chk_7m_big 0 113 = true := by decide
private lemma dr_7m_big_c_114 : allTree chk_7m_big 0 114 = true := by decide
private lemma dr_7m_big_c_115 : allTree chk_7m_big 0 115 = true := by decide
private lemma dr_7m_big_c_116 : allTree chk_7m_big 0 116 = true := by decide
private lemma dr_7m_big_c_117 : allTree chk_7m_big 0 117 = true := by decide
private lemma dr_7m_big_c_118 : allTree chk_7m_big 0 118 = true := by decide
private lemma dr_7m_big_c_119 : allTree chk_7m_big 0 119 = true := by decide
private lemma dr_7m_big_c_120 : allTree chk_7m_big 0 120 = true := by decide
private lemma dr_7m_big_c_121 : allTree chk_7m_big 0 121 = true := by decide
private lemma dr_7m_big_c_122 : allTree chk_7m_big 0 122 = true := by decide
private lemma dr_7m_big_c_123 : allTree chk_7m_big 0 123 = true := by decide
private lemma dr_7m_big_c_124 : allTree chk_7m_big 0 124 = true := by decide
private lemma dr_7m_big_c_125 : allTree chk_7m_big 0 125 = true := by decide
private lemma dr_7m_big_c_126 : allTree chk_7m_big 0 126 = true := by decide
private lemma dr_7m_big_c_127 : allTree chk_7m_big 0 127 = true := by decide
private lemma dr_7m_big_c_128 : allTree chk_7m_big 0 128 = true := by decide
private lemma dr_7m_big_c_129 : allTree chk_7m_big 0 129 = true := by decide
private lemma dr_7m_big_c_130 : allTree chk_7m_big 0 130 = true := by decide
private lemma dr_7m_big_c_131 : allTree chk_7m_big 0 131 = true := by decide
private lemma dr_7m_big_c_132 : allTree chk_7m_big 0 132 = true := by decide
private lemma dr_7m_big_c_133 : allTree chk_7m_big 0 133 = true := by decide
private lemma dr_7m_big_c_134 : allTree chk_7m_big 0 134 = true := by decide
private lemma dr_7m_big_c_135 : allTree chk_7m_big 0 135 = true := by decide
private lemma dr_7m_big_c_136 : allTree chk_7m_big 0 136 = true := by decide
private lemma dr_7m_big_c_137 : allTree chk_7m_big 0 137 = true := by decide
private lemma dr_7m_big_c_138 : allTree chk_7m_big 0 138 = true := by decide
private lemma dr_7m_big_c_139 : allTree chk_7m_big 0 139 = true := by decide
private lemma dr_7m_big_c_140 : allTree chk_7m_big 0 140 = true := by decide
private lemma dr_7m_big_c_141 : allTree chk_7m_big 0 141 = true := by decide
private lemma dr_7m_big_c_142 : allTree chk_7m_big 0 142 = true := by decide
private lemma dr_7m_big_c_143 : allTree chk_7m_big 0 143 = true := by decide
private lemma dr_7m_big_c_144 : allTree chk_7m_big 0 144 = true := by decide
private lemma dr_7m_big_c_145 : allTree chk_7m_big 0 145 = true := by decide
private lemma dr_7m_big_c_146 : allTree chk_7m_big 0 146 = true := by decide
private lemma dr_7m_big_c_147 : allTree chk_7m_big 0 147 = true := by decide
private lemma dr_7m_big_c_148 : allTree chk_7m_big 0 148 = true := by decide
private lemma dr_7m_big_c_149 : allTree chk_7m_big 0 149 = true := by decide
private lemma dr_7m_big_c_150 : allTree chk_7m_big 0 150 = true := by decide
private lemma dr_7m_big_c_151 : allTree chk_7m_big 0 151 = true := by decide
private lemma dr_7m_big_c_152 : allTree chk_7m_big 0 152 = true := by decide
private lemma dr_7m_big_c_153 : allTree chk_7m_big 0 153 = true := by decide
private lemma dr_7m_big_c_154 : allTree chk_7m_big 0 154 = true := by decide
private lemma dr_7m_big_c_155 : allTree chk_7m_big 0 155 = true := by decide
private lemma dr_7m_big_c_156 : allTree chk_7m_big 0 156 = true := by decide
private lemma dr_7m_big_c_157 : allTree chk_7m_big 0 157 = true := by decide
private lemma dr_7m_big_c_158 : allTree chk_7m_big 0 158 = true := by decide
private lemma dr_7m_big_c_159 : allTree chk_7m_big 0 159 = true := by decide
private lemma dr_7m_big_c_160 : allTree chk_7m_big 0 160 = true := by decide
private lemma dr_7m_big_c_161 : allTree chk_7m_big 0 161 = true := by decide
private lemma dr_7m_big_c_162 : allTree chk_7m_big 0 162 = true := by decide
private lemma dr_7m_big_c_163 : allTree chk_7m_big 0 163 = true := by decide
private lemma dr_7m_big_c_164 : allTree chk_7m_big 0 164 = true := by decide
private lemma dr_7m_big_c_165 : allTree chk_7m_big 0 165 = true := by decide
private lemma dr_7m_big_c_166 : allTree chk_7m_big 0 166 = true := by decide
private lemma dr_7m_big_c_167 : allTree chk_7m_big 0 167 = true := by decide
private lemma dr_7m_big_c_168 : allTree chk_7m_big 0 168 = true := by decide
private lemma dr_7m_big_c_169 : allTree chk_7m_big 0 169 = true := by decide
private lemma dr_7m_big_c_170 : allTree chk_7m_big 0 170 = true := by decide
private lemma dr_7m_big_c_171 : allTree chk_7m_big 0 171 = true := by decide
private lemma dr_7m_big_c_172 : allTree chk_7m_big 0 172 = true := by decide
private lemma dr_7m_big_c_173 : allTree chk_7m_big 0 173 = true := by decide
private lemma dr_7m_big_c_174 : allTree chk_7m_big 0 174 = true := by decide
private lemma dr_7m_big_c_175 : allTree chk_7m_big 0 175 = true := by decide
private lemma dr_7m_big_c_176 : allTree chk_7m_big 0 176 = true := by decide
private lemma dr_7m_big_c_177 : allTree chk_7m_big 0 177 = true := by decide
private lemma dr_7m_big_c_178 : allTree chk_7m_big 0 178 = true := by decide
private lemma dr_7m_big_c_179 : allTree chk_7m_big 0 179 = true := by decide
private lemma dr_7m_big_c_180 : allTree chk_7m_big 0 180 = true := by decide
private lemma dr_7m_big_c_181 : allTree chk_7m_big 0 181 = true := by decide
private lemma dr_7m_big_c_182 : allTree chk_7m_big 0 182 = true := by decide
private lemma dr_7m_big_c_183 : allTree chk_7m_big 0 183 = true := by decide
private lemma dr_7m_big_c_184 : allTree chk_7m_big 0 184 = true := by decide
private lemma dr_7m_big_c_185 : allTree chk_7m_big 0 185 = true := by decide
private lemma dr_7m_big_c_186 : allTree chk_7m_big 0 186 = true := by decide
private lemma dr_7m_big_c_187 : allTree chk_7m_big 0 187 = true := by decide
private lemma dr_7m_big_c_188 : allTree chk_7m_big 0 188 = true := by decide
private lemma dr_7m_big_c_189 : allTree chk_7m_big 0 189 = true := by decide
private lemma dr_7m_big_c_190 : allTree chk_7m_big 0 190 = true := by decide
private lemma dr_7m_big_c_191 : allTree chk_7m_big 0 191 = true := by decide
private lemma dr_7m_big_c_192 : allTree chk_7m_big 0 192 = true := by decide
private lemma dr_7m_big_c_193 : allTree chk_7m_big 0 193 = true := by decide
private lemma dr_7m_big_c_194 : allTree chk_7m_big 0 194 = true := by decide
private lemma dr_7m_big_c_195 : allTree chk_7m_big 0 195 = true := by decide
private lemma dr_7m_big_c_196 : allTree chk_7m_big 0 196 = true := by decide
private lemma dr_7m_big_c_197 : allTree chk_7m_big 0 197 = true := by decide
private lemma dr_7m_big_c_198 : allTree chk_7m_big 0 198 = true := by decide
private lemma dr_7m_big_c_199 : allTree chk_7m_big 0 199 = true := by decide
private lemma dr_7m_big_c_200 : allTree chk_7m_big 0 200 = true := by decide
private lemma dr_7m_big_c_201 : allTree chk_7m_big 0 201 = true := by decide
private lemma dr_7m_big_c_202 : allTree chk_7m_big 0 202 = true := by decide
private lemma dr_7m_big_c_203 : allTree chk_7m_big 0 203 = true := by decide
private lemma dr_7m_big_c_204 : allTree chk_7m_big 0 204 = true := by decide
private lemma dr_7m_big_c_205 : allTree chk_7m_big 0 205 = true := by decide
private lemma dr_7m_big_c_206 : allTree chk_7m_big 0 206 = true := by decide
private lemma dr_7m_big_c_207 : allTree chk_7m_big 0 207 = true := by decide
private lemma dr_7m_big_c_208 : allTree chk_7m_big 0 208 = true := by decide
private lemma dr_7m_big_emp_d0_209 : allTree chk_7m_big 0 209 = true := by decide
private lemma dr_7m_big_emp_d1_210 : allTree chk_7m_big 1 210 = true := by decide
private lemma dr_7m_big_emp_d2_212 : allTree chk_7m_big 2 212 = true := by decide
private lemma dr_7m_big_emp_d3_216 : allTree chk_7m_big 3 216 = true := by decide
private lemma dr_7m_big_emp_d5_224 : allTree chk_7m_big 5 224 = true := by decide
private lemma dr_7m_big_chunks_ok : allTree chk_7m_big 8 0 = true := by
  have n_d1_0 : allTree chk_7m_big 1 0 = true := allTree_succ_intro dr_7m_big_c_0 dr_7m_big_c_1
  have n_d1_2 : allTree chk_7m_big 1 2 = true := allTree_succ_intro dr_7m_big_c_2 dr_7m_big_c_3
  have n_d2_0 : allTree chk_7m_big 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_7m_big 1 4 = true := allTree_succ_intro dr_7m_big_c_4 dr_7m_big_c_5
  have n_d1_6 : allTree chk_7m_big 1 6 = true := allTree_succ_intro dr_7m_big_c_6 dr_7m_big_c_7
  have n_d2_4 : allTree chk_7m_big 2 4 = true := allTree_succ_intro n_d1_4 n_d1_6
  have n_d3_0 : allTree chk_7m_big 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  have n_d1_8 : allTree chk_7m_big 1 8 = true := allTree_succ_intro dr_7m_big_c_8 dr_7m_big_c_9
  have n_d1_10 : allTree chk_7m_big 1 10 = true := allTree_succ_intro dr_7m_big_c_10 dr_7m_big_c_11
  have n_d2_8 : allTree chk_7m_big 2 8 = true := allTree_succ_intro n_d1_8 n_d1_10
  have n_d1_12 : allTree chk_7m_big 1 12 = true := allTree_succ_intro dr_7m_big_c_12 dr_7m_big_c_13
  have n_d1_14 : allTree chk_7m_big 1 14 = true := allTree_succ_intro dr_7m_big_c_14 dr_7m_big_c_15
  have n_d2_12 : allTree chk_7m_big 2 12 = true := allTree_succ_intro n_d1_12 n_d1_14
  have n_d3_8 : allTree chk_7m_big 3 8 = true := allTree_succ_intro n_d2_8 n_d2_12
  have n_d4_0 : allTree chk_7m_big 4 0 = true := allTree_succ_intro n_d3_0 n_d3_8
  have n_d1_16 : allTree chk_7m_big 1 16 = true := allTree_succ_intro dr_7m_big_c_16 dr_7m_big_c_17
  have n_d1_18 : allTree chk_7m_big 1 18 = true := allTree_succ_intro dr_7m_big_c_18 dr_7m_big_c_19
  have n_d2_16 : allTree chk_7m_big 2 16 = true := allTree_succ_intro n_d1_16 n_d1_18
  have n_d1_20 : allTree chk_7m_big 1 20 = true := allTree_succ_intro dr_7m_big_c_20 dr_7m_big_c_21
  have n_d1_22 : allTree chk_7m_big 1 22 = true := allTree_succ_intro dr_7m_big_c_22 dr_7m_big_c_23
  have n_d2_20 : allTree chk_7m_big 2 20 = true := allTree_succ_intro n_d1_20 n_d1_22
  have n_d3_16 : allTree chk_7m_big 3 16 = true := allTree_succ_intro n_d2_16 n_d2_20
  have n_d1_24 : allTree chk_7m_big 1 24 = true := allTree_succ_intro dr_7m_big_c_24 dr_7m_big_c_25
  have n_d1_26 : allTree chk_7m_big 1 26 = true := allTree_succ_intro dr_7m_big_c_26 dr_7m_big_c_27
  have n_d2_24 : allTree chk_7m_big 2 24 = true := allTree_succ_intro n_d1_24 n_d1_26
  have n_d1_28 : allTree chk_7m_big 1 28 = true := allTree_succ_intro dr_7m_big_c_28 dr_7m_big_c_29
  have n_d1_30 : allTree chk_7m_big 1 30 = true := allTree_succ_intro dr_7m_big_c_30 dr_7m_big_c_31
  have n_d2_28 : allTree chk_7m_big 2 28 = true := allTree_succ_intro n_d1_28 n_d1_30
  have n_d3_24 : allTree chk_7m_big 3 24 = true := allTree_succ_intro n_d2_24 n_d2_28
  have n_d4_16 : allTree chk_7m_big 4 16 = true := allTree_succ_intro n_d3_16 n_d3_24
  have n_d5_0 : allTree chk_7m_big 5 0 = true := allTree_succ_intro n_d4_0 n_d4_16
  have n_d1_32 : allTree chk_7m_big 1 32 = true := allTree_succ_intro dr_7m_big_c_32 dr_7m_big_c_33
  have n_d1_34 : allTree chk_7m_big 1 34 = true := allTree_succ_intro dr_7m_big_c_34 dr_7m_big_c_35
  have n_d2_32 : allTree chk_7m_big 2 32 = true := allTree_succ_intro n_d1_32 n_d1_34
  have n_d1_36 : allTree chk_7m_big 1 36 = true := allTree_succ_intro dr_7m_big_c_36 dr_7m_big_c_37
  have n_d1_38 : allTree chk_7m_big 1 38 = true := allTree_succ_intro dr_7m_big_c_38 dr_7m_big_c_39
  have n_d2_36 : allTree chk_7m_big 2 36 = true := allTree_succ_intro n_d1_36 n_d1_38
  have n_d3_32 : allTree chk_7m_big 3 32 = true := allTree_succ_intro n_d2_32 n_d2_36
  have n_d1_40 : allTree chk_7m_big 1 40 = true := allTree_succ_intro dr_7m_big_c_40 dr_7m_big_c_41
  have n_d1_42 : allTree chk_7m_big 1 42 = true := allTree_succ_intro dr_7m_big_c_42 dr_7m_big_c_43
  have n_d2_40 : allTree chk_7m_big 2 40 = true := allTree_succ_intro n_d1_40 n_d1_42
  have n_d1_44 : allTree chk_7m_big 1 44 = true := allTree_succ_intro dr_7m_big_c_44 dr_7m_big_c_45
  have n_d1_46 : allTree chk_7m_big 1 46 = true := allTree_succ_intro dr_7m_big_c_46 dr_7m_big_c_47
  have n_d2_44 : allTree chk_7m_big 2 44 = true := allTree_succ_intro n_d1_44 n_d1_46
  have n_d3_40 : allTree chk_7m_big 3 40 = true := allTree_succ_intro n_d2_40 n_d2_44
  have n_d4_32 : allTree chk_7m_big 4 32 = true := allTree_succ_intro n_d3_32 n_d3_40
  have n_d1_48 : allTree chk_7m_big 1 48 = true := allTree_succ_intro dr_7m_big_c_48 dr_7m_big_c_49
  have n_d1_50 : allTree chk_7m_big 1 50 = true := allTree_succ_intro dr_7m_big_c_50 dr_7m_big_c_51
  have n_d2_48 : allTree chk_7m_big 2 48 = true := allTree_succ_intro n_d1_48 n_d1_50
  have n_d1_52 : allTree chk_7m_big 1 52 = true := allTree_succ_intro dr_7m_big_c_52 dr_7m_big_c_53
  have n_d1_54 : allTree chk_7m_big 1 54 = true := allTree_succ_intro dr_7m_big_c_54 dr_7m_big_c_55
  have n_d2_52 : allTree chk_7m_big 2 52 = true := allTree_succ_intro n_d1_52 n_d1_54
  have n_d3_48 : allTree chk_7m_big 3 48 = true := allTree_succ_intro n_d2_48 n_d2_52
  have n_d1_56 : allTree chk_7m_big 1 56 = true := allTree_succ_intro dr_7m_big_c_56 dr_7m_big_c_57
  have n_d1_58 : allTree chk_7m_big 1 58 = true := allTree_succ_intro dr_7m_big_c_58 dr_7m_big_c_59
  have n_d2_56 : allTree chk_7m_big 2 56 = true := allTree_succ_intro n_d1_56 n_d1_58
  have n_d1_60 : allTree chk_7m_big 1 60 = true := allTree_succ_intro dr_7m_big_c_60 dr_7m_big_c_61
  have n_d1_62 : allTree chk_7m_big 1 62 = true := allTree_succ_intro dr_7m_big_c_62 dr_7m_big_c_63
  have n_d2_60 : allTree chk_7m_big 2 60 = true := allTree_succ_intro n_d1_60 n_d1_62
  have n_d3_56 : allTree chk_7m_big 3 56 = true := allTree_succ_intro n_d2_56 n_d2_60
  have n_d4_48 : allTree chk_7m_big 4 48 = true := allTree_succ_intro n_d3_48 n_d3_56
  have n_d5_32 : allTree chk_7m_big 5 32 = true := allTree_succ_intro n_d4_32 n_d4_48
  have n_d6_0 : allTree chk_7m_big 6 0 = true := allTree_succ_intro n_d5_0 n_d5_32
  have n_d1_64 : allTree chk_7m_big 1 64 = true := allTree_succ_intro dr_7m_big_c_64 dr_7m_big_c_65
  have n_d1_66 : allTree chk_7m_big 1 66 = true := allTree_succ_intro dr_7m_big_c_66 dr_7m_big_c_67
  have n_d2_64 : allTree chk_7m_big 2 64 = true := allTree_succ_intro n_d1_64 n_d1_66
  have n_d1_68 : allTree chk_7m_big 1 68 = true := allTree_succ_intro dr_7m_big_c_68 dr_7m_big_c_69
  have n_d1_70 : allTree chk_7m_big 1 70 = true := allTree_succ_intro dr_7m_big_c_70 dr_7m_big_c_71
  have n_d2_68 : allTree chk_7m_big 2 68 = true := allTree_succ_intro n_d1_68 n_d1_70
  have n_d3_64 : allTree chk_7m_big 3 64 = true := allTree_succ_intro n_d2_64 n_d2_68
  have n_d1_72 : allTree chk_7m_big 1 72 = true := allTree_succ_intro dr_7m_big_c_72 dr_7m_big_c_73
  have n_d1_74 : allTree chk_7m_big 1 74 = true := allTree_succ_intro dr_7m_big_c_74 dr_7m_big_c_75
  have n_d2_72 : allTree chk_7m_big 2 72 = true := allTree_succ_intro n_d1_72 n_d1_74
  have n_d1_76 : allTree chk_7m_big 1 76 = true := allTree_succ_intro dr_7m_big_c_76 dr_7m_big_c_77
  have n_d1_78 : allTree chk_7m_big 1 78 = true := allTree_succ_intro dr_7m_big_c_78 dr_7m_big_c_79
  have n_d2_76 : allTree chk_7m_big 2 76 = true := allTree_succ_intro n_d1_76 n_d1_78
  have n_d3_72 : allTree chk_7m_big 3 72 = true := allTree_succ_intro n_d2_72 n_d2_76
  have n_d4_64 : allTree chk_7m_big 4 64 = true := allTree_succ_intro n_d3_64 n_d3_72
  have n_d1_80 : allTree chk_7m_big 1 80 = true := allTree_succ_intro dr_7m_big_c_80 dr_7m_big_c_81
  have n_d1_82 : allTree chk_7m_big 1 82 = true := allTree_succ_intro dr_7m_big_c_82 dr_7m_big_c_83
  have n_d2_80 : allTree chk_7m_big 2 80 = true := allTree_succ_intro n_d1_80 n_d1_82
  have n_d1_84 : allTree chk_7m_big 1 84 = true := allTree_succ_intro dr_7m_big_c_84 dr_7m_big_c_85
  have n_d1_86 : allTree chk_7m_big 1 86 = true := allTree_succ_intro dr_7m_big_c_86 dr_7m_big_c_87
  have n_d2_84 : allTree chk_7m_big 2 84 = true := allTree_succ_intro n_d1_84 n_d1_86
  have n_d3_80 : allTree chk_7m_big 3 80 = true := allTree_succ_intro n_d2_80 n_d2_84
  have n_d1_88 : allTree chk_7m_big 1 88 = true := allTree_succ_intro dr_7m_big_c_88 dr_7m_big_c_89
  have n_d1_90 : allTree chk_7m_big 1 90 = true := allTree_succ_intro dr_7m_big_c_90 dr_7m_big_c_91
  have n_d2_88 : allTree chk_7m_big 2 88 = true := allTree_succ_intro n_d1_88 n_d1_90
  have n_d1_92 : allTree chk_7m_big 1 92 = true := allTree_succ_intro dr_7m_big_c_92 dr_7m_big_c_93
  have n_d1_94 : allTree chk_7m_big 1 94 = true := allTree_succ_intro dr_7m_big_c_94 dr_7m_big_c_95
  have n_d2_92 : allTree chk_7m_big 2 92 = true := allTree_succ_intro n_d1_92 n_d1_94
  have n_d3_88 : allTree chk_7m_big 3 88 = true := allTree_succ_intro n_d2_88 n_d2_92
  have n_d4_80 : allTree chk_7m_big 4 80 = true := allTree_succ_intro n_d3_80 n_d3_88
  have n_d5_64 : allTree chk_7m_big 5 64 = true := allTree_succ_intro n_d4_64 n_d4_80
  have n_d1_96 : allTree chk_7m_big 1 96 = true := allTree_succ_intro dr_7m_big_c_96 dr_7m_big_c_97
  have n_d1_98 : allTree chk_7m_big 1 98 = true := allTree_succ_intro dr_7m_big_c_98 dr_7m_big_c_99
  have n_d2_96 : allTree chk_7m_big 2 96 = true := allTree_succ_intro n_d1_96 n_d1_98
  have n_d1_100 : allTree chk_7m_big 1 100 = true := allTree_succ_intro dr_7m_big_c_100 dr_7m_big_c_101
  have n_d1_102 : allTree chk_7m_big 1 102 = true := allTree_succ_intro dr_7m_big_c_102 dr_7m_big_c_103
  have n_d2_100 : allTree chk_7m_big 2 100 = true := allTree_succ_intro n_d1_100 n_d1_102
  have n_d3_96 : allTree chk_7m_big 3 96 = true := allTree_succ_intro n_d2_96 n_d2_100
  have n_d1_104 : allTree chk_7m_big 1 104 = true := allTree_succ_intro dr_7m_big_c_104 dr_7m_big_c_105
  have n_d1_106 : allTree chk_7m_big 1 106 = true := allTree_succ_intro dr_7m_big_c_106 dr_7m_big_c_107
  have n_d2_104 : allTree chk_7m_big 2 104 = true := allTree_succ_intro n_d1_104 n_d1_106
  have n_d1_108 : allTree chk_7m_big 1 108 = true := allTree_succ_intro dr_7m_big_c_108 dr_7m_big_c_109
  have n_d1_110 : allTree chk_7m_big 1 110 = true := allTree_succ_intro dr_7m_big_c_110 dr_7m_big_c_111
  have n_d2_108 : allTree chk_7m_big 2 108 = true := allTree_succ_intro n_d1_108 n_d1_110
  have n_d3_104 : allTree chk_7m_big 3 104 = true := allTree_succ_intro n_d2_104 n_d2_108
  have n_d4_96 : allTree chk_7m_big 4 96 = true := allTree_succ_intro n_d3_96 n_d3_104
  have n_d1_112 : allTree chk_7m_big 1 112 = true := allTree_succ_intro dr_7m_big_c_112 dr_7m_big_c_113
  have n_d1_114 : allTree chk_7m_big 1 114 = true := allTree_succ_intro dr_7m_big_c_114 dr_7m_big_c_115
  have n_d2_112 : allTree chk_7m_big 2 112 = true := allTree_succ_intro n_d1_112 n_d1_114
  have n_d1_116 : allTree chk_7m_big 1 116 = true := allTree_succ_intro dr_7m_big_c_116 dr_7m_big_c_117
  have n_d1_118 : allTree chk_7m_big 1 118 = true := allTree_succ_intro dr_7m_big_c_118 dr_7m_big_c_119
  have n_d2_116 : allTree chk_7m_big 2 116 = true := allTree_succ_intro n_d1_116 n_d1_118
  have n_d3_112 : allTree chk_7m_big 3 112 = true := allTree_succ_intro n_d2_112 n_d2_116
  have n_d1_120 : allTree chk_7m_big 1 120 = true := allTree_succ_intro dr_7m_big_c_120 dr_7m_big_c_121
  have n_d1_122 : allTree chk_7m_big 1 122 = true := allTree_succ_intro dr_7m_big_c_122 dr_7m_big_c_123
  have n_d2_120 : allTree chk_7m_big 2 120 = true := allTree_succ_intro n_d1_120 n_d1_122
  have n_d1_124 : allTree chk_7m_big 1 124 = true := allTree_succ_intro dr_7m_big_c_124 dr_7m_big_c_125
  have n_d1_126 : allTree chk_7m_big 1 126 = true := allTree_succ_intro dr_7m_big_c_126 dr_7m_big_c_127
  have n_d2_124 : allTree chk_7m_big 2 124 = true := allTree_succ_intro n_d1_124 n_d1_126
  have n_d3_120 : allTree chk_7m_big 3 120 = true := allTree_succ_intro n_d2_120 n_d2_124
  have n_d4_112 : allTree chk_7m_big 4 112 = true := allTree_succ_intro n_d3_112 n_d3_120
  have n_d5_96 : allTree chk_7m_big 5 96 = true := allTree_succ_intro n_d4_96 n_d4_112
  have n_d6_64 : allTree chk_7m_big 6 64 = true := allTree_succ_intro n_d5_64 n_d5_96
  have n_d7_0 : allTree chk_7m_big 7 0 = true := allTree_succ_intro n_d6_0 n_d6_64
  have n_d1_128 : allTree chk_7m_big 1 128 = true := allTree_succ_intro dr_7m_big_c_128 dr_7m_big_c_129
  have n_d1_130 : allTree chk_7m_big 1 130 = true := allTree_succ_intro dr_7m_big_c_130 dr_7m_big_c_131
  have n_d2_128 : allTree chk_7m_big 2 128 = true := allTree_succ_intro n_d1_128 n_d1_130
  have n_d1_132 : allTree chk_7m_big 1 132 = true := allTree_succ_intro dr_7m_big_c_132 dr_7m_big_c_133
  have n_d1_134 : allTree chk_7m_big 1 134 = true := allTree_succ_intro dr_7m_big_c_134 dr_7m_big_c_135
  have n_d2_132 : allTree chk_7m_big 2 132 = true := allTree_succ_intro n_d1_132 n_d1_134
  have n_d3_128 : allTree chk_7m_big 3 128 = true := allTree_succ_intro n_d2_128 n_d2_132
  have n_d1_136 : allTree chk_7m_big 1 136 = true := allTree_succ_intro dr_7m_big_c_136 dr_7m_big_c_137
  have n_d1_138 : allTree chk_7m_big 1 138 = true := allTree_succ_intro dr_7m_big_c_138 dr_7m_big_c_139
  have n_d2_136 : allTree chk_7m_big 2 136 = true := allTree_succ_intro n_d1_136 n_d1_138
  have n_d1_140 : allTree chk_7m_big 1 140 = true := allTree_succ_intro dr_7m_big_c_140 dr_7m_big_c_141
  have n_d1_142 : allTree chk_7m_big 1 142 = true := allTree_succ_intro dr_7m_big_c_142 dr_7m_big_c_143
  have n_d2_140 : allTree chk_7m_big 2 140 = true := allTree_succ_intro n_d1_140 n_d1_142
  have n_d3_136 : allTree chk_7m_big 3 136 = true := allTree_succ_intro n_d2_136 n_d2_140
  have n_d4_128 : allTree chk_7m_big 4 128 = true := allTree_succ_intro n_d3_128 n_d3_136
  have n_d1_144 : allTree chk_7m_big 1 144 = true := allTree_succ_intro dr_7m_big_c_144 dr_7m_big_c_145
  have n_d1_146 : allTree chk_7m_big 1 146 = true := allTree_succ_intro dr_7m_big_c_146 dr_7m_big_c_147
  have n_d2_144 : allTree chk_7m_big 2 144 = true := allTree_succ_intro n_d1_144 n_d1_146
  have n_d1_148 : allTree chk_7m_big 1 148 = true := allTree_succ_intro dr_7m_big_c_148 dr_7m_big_c_149
  have n_d1_150 : allTree chk_7m_big 1 150 = true := allTree_succ_intro dr_7m_big_c_150 dr_7m_big_c_151
  have n_d2_148 : allTree chk_7m_big 2 148 = true := allTree_succ_intro n_d1_148 n_d1_150
  have n_d3_144 : allTree chk_7m_big 3 144 = true := allTree_succ_intro n_d2_144 n_d2_148
  have n_d1_152 : allTree chk_7m_big 1 152 = true := allTree_succ_intro dr_7m_big_c_152 dr_7m_big_c_153
  have n_d1_154 : allTree chk_7m_big 1 154 = true := allTree_succ_intro dr_7m_big_c_154 dr_7m_big_c_155
  have n_d2_152 : allTree chk_7m_big 2 152 = true := allTree_succ_intro n_d1_152 n_d1_154
  have n_d1_156 : allTree chk_7m_big 1 156 = true := allTree_succ_intro dr_7m_big_c_156 dr_7m_big_c_157
  have n_d1_158 : allTree chk_7m_big 1 158 = true := allTree_succ_intro dr_7m_big_c_158 dr_7m_big_c_159
  have n_d2_156 : allTree chk_7m_big 2 156 = true := allTree_succ_intro n_d1_156 n_d1_158
  have n_d3_152 : allTree chk_7m_big 3 152 = true := allTree_succ_intro n_d2_152 n_d2_156
  have n_d4_144 : allTree chk_7m_big 4 144 = true := allTree_succ_intro n_d3_144 n_d3_152
  have n_d5_128 : allTree chk_7m_big 5 128 = true := allTree_succ_intro n_d4_128 n_d4_144
  have n_d1_160 : allTree chk_7m_big 1 160 = true := allTree_succ_intro dr_7m_big_c_160 dr_7m_big_c_161
  have n_d1_162 : allTree chk_7m_big 1 162 = true := allTree_succ_intro dr_7m_big_c_162 dr_7m_big_c_163
  have n_d2_160 : allTree chk_7m_big 2 160 = true := allTree_succ_intro n_d1_160 n_d1_162
  have n_d1_164 : allTree chk_7m_big 1 164 = true := allTree_succ_intro dr_7m_big_c_164 dr_7m_big_c_165
  have n_d1_166 : allTree chk_7m_big 1 166 = true := allTree_succ_intro dr_7m_big_c_166 dr_7m_big_c_167
  have n_d2_164 : allTree chk_7m_big 2 164 = true := allTree_succ_intro n_d1_164 n_d1_166
  have n_d3_160 : allTree chk_7m_big 3 160 = true := allTree_succ_intro n_d2_160 n_d2_164
  have n_d1_168 : allTree chk_7m_big 1 168 = true := allTree_succ_intro dr_7m_big_c_168 dr_7m_big_c_169
  have n_d1_170 : allTree chk_7m_big 1 170 = true := allTree_succ_intro dr_7m_big_c_170 dr_7m_big_c_171
  have n_d2_168 : allTree chk_7m_big 2 168 = true := allTree_succ_intro n_d1_168 n_d1_170
  have n_d1_172 : allTree chk_7m_big 1 172 = true := allTree_succ_intro dr_7m_big_c_172 dr_7m_big_c_173
  have n_d1_174 : allTree chk_7m_big 1 174 = true := allTree_succ_intro dr_7m_big_c_174 dr_7m_big_c_175
  have n_d2_172 : allTree chk_7m_big 2 172 = true := allTree_succ_intro n_d1_172 n_d1_174
  have n_d3_168 : allTree chk_7m_big 3 168 = true := allTree_succ_intro n_d2_168 n_d2_172
  have n_d4_160 : allTree chk_7m_big 4 160 = true := allTree_succ_intro n_d3_160 n_d3_168
  have n_d1_176 : allTree chk_7m_big 1 176 = true := allTree_succ_intro dr_7m_big_c_176 dr_7m_big_c_177
  have n_d1_178 : allTree chk_7m_big 1 178 = true := allTree_succ_intro dr_7m_big_c_178 dr_7m_big_c_179
  have n_d2_176 : allTree chk_7m_big 2 176 = true := allTree_succ_intro n_d1_176 n_d1_178
  have n_d1_180 : allTree chk_7m_big 1 180 = true := allTree_succ_intro dr_7m_big_c_180 dr_7m_big_c_181
  have n_d1_182 : allTree chk_7m_big 1 182 = true := allTree_succ_intro dr_7m_big_c_182 dr_7m_big_c_183
  have n_d2_180 : allTree chk_7m_big 2 180 = true := allTree_succ_intro n_d1_180 n_d1_182
  have n_d3_176 : allTree chk_7m_big 3 176 = true := allTree_succ_intro n_d2_176 n_d2_180
  have n_d1_184 : allTree chk_7m_big 1 184 = true := allTree_succ_intro dr_7m_big_c_184 dr_7m_big_c_185
  have n_d1_186 : allTree chk_7m_big 1 186 = true := allTree_succ_intro dr_7m_big_c_186 dr_7m_big_c_187
  have n_d2_184 : allTree chk_7m_big 2 184 = true := allTree_succ_intro n_d1_184 n_d1_186
  have n_d1_188 : allTree chk_7m_big 1 188 = true := allTree_succ_intro dr_7m_big_c_188 dr_7m_big_c_189
  have n_d1_190 : allTree chk_7m_big 1 190 = true := allTree_succ_intro dr_7m_big_c_190 dr_7m_big_c_191
  have n_d2_188 : allTree chk_7m_big 2 188 = true := allTree_succ_intro n_d1_188 n_d1_190
  have n_d3_184 : allTree chk_7m_big 3 184 = true := allTree_succ_intro n_d2_184 n_d2_188
  have n_d4_176 : allTree chk_7m_big 4 176 = true := allTree_succ_intro n_d3_176 n_d3_184
  have n_d5_160 : allTree chk_7m_big 5 160 = true := allTree_succ_intro n_d4_160 n_d4_176
  have n_d6_128 : allTree chk_7m_big 6 128 = true := allTree_succ_intro n_d5_128 n_d5_160
  have n_d1_192 : allTree chk_7m_big 1 192 = true := allTree_succ_intro dr_7m_big_c_192 dr_7m_big_c_193
  have n_d1_194 : allTree chk_7m_big 1 194 = true := allTree_succ_intro dr_7m_big_c_194 dr_7m_big_c_195
  have n_d2_192 : allTree chk_7m_big 2 192 = true := allTree_succ_intro n_d1_192 n_d1_194
  have n_d1_196 : allTree chk_7m_big 1 196 = true := allTree_succ_intro dr_7m_big_c_196 dr_7m_big_c_197
  have n_d1_198 : allTree chk_7m_big 1 198 = true := allTree_succ_intro dr_7m_big_c_198 dr_7m_big_c_199
  have n_d2_196 : allTree chk_7m_big 2 196 = true := allTree_succ_intro n_d1_196 n_d1_198
  have n_d3_192 : allTree chk_7m_big 3 192 = true := allTree_succ_intro n_d2_192 n_d2_196
  have n_d1_200 : allTree chk_7m_big 1 200 = true := allTree_succ_intro dr_7m_big_c_200 dr_7m_big_c_201
  have n_d1_202 : allTree chk_7m_big 1 202 = true := allTree_succ_intro dr_7m_big_c_202 dr_7m_big_c_203
  have n_d2_200 : allTree chk_7m_big 2 200 = true := allTree_succ_intro n_d1_200 n_d1_202
  have n_d1_204 : allTree chk_7m_big 1 204 = true := allTree_succ_intro dr_7m_big_c_204 dr_7m_big_c_205
  have n_d1_206 : allTree chk_7m_big 1 206 = true := allTree_succ_intro dr_7m_big_c_206 dr_7m_big_c_207
  have n_d2_204 : allTree chk_7m_big 2 204 = true := allTree_succ_intro n_d1_204 n_d1_206
  have n_d3_200 : allTree chk_7m_big 3 200 = true := allTree_succ_intro n_d2_200 n_d2_204
  have n_d4_192 : allTree chk_7m_big 4 192 = true := allTree_succ_intro n_d3_192 n_d3_200
  have n_d1_208 : allTree chk_7m_big 1 208 = true := allTree_succ_intro dr_7m_big_c_208 dr_7m_big_emp_d0_209
  have n_d2_208 : allTree chk_7m_big 2 208 = true := allTree_succ_intro n_d1_208 dr_7m_big_emp_d1_210
  have n_d3_208 : allTree chk_7m_big 3 208 = true := allTree_succ_intro n_d2_208 dr_7m_big_emp_d2_212
  have n_d4_208 : allTree chk_7m_big 4 208 = true := allTree_succ_intro n_d3_208 dr_7m_big_emp_d3_216
  have n_d5_192 : allTree chk_7m_big 5 192 = true := allTree_succ_intro n_d4_192 n_d4_208
  have n_d6_192 : allTree chk_7m_big 6 192 = true := allTree_succ_intro n_d5_192 dr_7m_big_emp_d5_224
  have n_d7_128 : allTree chk_7m_big 7 128 = true := allTree_succ_intro n_d6_128 n_d6_192
  have n_d8_0 : allTree chk_7m_big 8 0 = true := allTree_succ_intro n_d7_0 n_d7_128
  exact n_d8_0

private def ksB_7m_sm0 : List (ℕ × ℕ) := [(151, 35), (152, 44), (153, 61), (154, 96), (155, 229), (156, 35), (157, 43), (158, 59), (159, 89), (160, 187), (161, 34), (162, 43), (163, 57), (164, 84), (165, 160), (167, 42), (168, 55), (169, 79), (170, 141), (172, 42), (173, 54), (174, 75), (175, 126), (176, 385), (177, 41), (178, 52), (179, 72), (180, 115), (181, 285), (182, 41), (183, 51), (184, 69), (185, 106), (186, 229), (187, 40), (188, 50), (189, 67), (190, 99), (191, 193), (193, 49), (194, 64), (195, 93), (196, 168), (198, 48), (199, 62), (200, 88), (201, 149), (202, 486), (203, 47), (204, 61), (205, 84), (206, 135), (207, 349), (208, 47), (209, 59), (210, 80), (211, 124), (212, 275), (213, 46), (214, 58), (215, 77), (216, 115), (217, 229), (219, 56)]
private lemma ksB_7m_sm0_sort : strictSorted (ksB_7m_sm0.map Prod.fst) = true := by decide
private lemma ksB_7m_sm0_ok : ksB_7m_sm0.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 500 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 7 false kb.2 kb.1) = true := by decide

private def chk_7m_sm0 (j : ℕ) : Bool := checkDRChunk 7 false mac_7m ksB_7m_sm0 32 5 (j * 2 ^ 5)
private lemma dr_7m_sm0_ok : allTree chk_7m_sm0 3 0 = true := by decide

private def ksB_7m_sm1 : List (ℕ × ℕ) := [(220, 74), (221, 108), (222, 197), (224, 55), (225, 71), (226, 101), (227, 174), (229, 54), (230, 69), (231, 96), (232, 157), (233, 423), (234, 53), (235, 67), (236, 91), (237, 143), (238, 327), (239, 52), (240, 65), (241, 87), (242, 132), (243, 268), (244, 51), (245, 64), (246, 84), (247, 123), (248, 229), (250, 62), (251, 81), (252, 115), (253, 201), (255, 61), (256, 78), (257, 109), (258, 179), (259, 509), (260, 59), (261, 75), (262, 103), (263, 163), (264, 385), (265, 58), (266, 73), (267, 98), (268, 149), (269, 311), (270, 57), (271, 71), (272, 94), (273, 139), (274, 263), (276, 69), (277, 90), (278, 129), (279, 229), (281, 67), (282, 87), (283, 122), (284, 203), (286, 66), (287, 84), (288, 115), (289, 184), (290, 450)]
private lemma ksB_7m_sm1_sort : strictSorted (ksB_7m_sm1.map Prod.fst) = true := by decide
private lemma ksB_7m_sm1_ok : ksB_7m_sm1.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 500 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 7 false kb.2 kb.1) = true := by decide

private def chk_7m_sm1 (j : ℕ) : Bool := checkDRChunk 7 false mac_7m ksB_7m_sm1 32 5 (j * 2 ^ 5)
private lemma dr_7m_sm1_ok : allTree chk_7m_sm1 3 0 = true := by decide

private def ksB_7m_sm2 : List (ℕ × ℕ) := [(291, 64), (292, 81), (293, 109), (294, 168), (295, 359), (296, 63), (297, 79), (298, 104), (299, 155), (300, 300), (302, 76), (303, 100), (304, 144), (305, 259), (307, 74), (308, 96), (309, 135), (310, 229), (312, 72), (313, 92), (314, 128), (315, 205), (317, 71), (318, 89), (319, 121), (320, 187), (321, 412), (322, 69), (323, 86), (324, 115), (325, 172), (326, 340), (328, 84), (329, 110), (330, 160), (331, 292), (333, 81), (334, 105), (335, 149), (336, 256), (338, 79), (339, 101), (340, 141), (341, 229), (343, 77), (344, 98), (345, 133), (346, 207), (347, 471), (348, 75), (349, 94), (350, 126), (351, 190), (352, 385), (353, 74), (354, 91), (355, 120), (356, 176), (357, 327), (359, 89), (360, 115), (361, 164), (362, 285), (364, 86)]
private lemma ksB_7m_sm2_sort : strictSorted (ksB_7m_sm2.map Prod.fst) = true := by decide
private lemma ksB_7m_sm2_ok : ksB_7m_sm2.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 500 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 7 false kb.2 kb.1) = true := by decide

private def chk_7m_sm2 (j : ℕ) : Bool := checkDRChunk 7 false mac_7m ksB_7m_sm2 32 5 (j * 2 ^ 5)
private lemma dr_7m_sm2_ok : allTree chk_7m_sm2 3 0 = true := by decide

private def ksB_7m_sm3 : List (ℕ × ℕ) := [(365, 110), (366, 154), (367, 253), (369, 84), (370, 106), (371, 145), (372, 229), (374, 82), (375, 103), (376, 138), (377, 209), (378, 433), (379, 80), (380, 99), (381, 131), (382, 193), (383, 364), (385, 96), (386, 125), (387, 179), (388, 316), (390, 93), (391, 120), (392, 168), (393, 279), (395, 91), (396, 115), (397, 158), (398, 251), (400, 88), (401, 111), (402, 149), (403, 229), (404, 486), (405, 86), (406, 107), (407, 142), (408, 210), (409, 406), (411, 104), (412, 135), (413, 195), (414, 349), (416, 100), (417, 129), (418, 182), (419, 307), (421, 97), (422, 124), (423, 171), (424, 275), (426, 95), (427, 119), (428, 162), (429, 249), (431, 92), (432, 115), (433, 153), (434, 229), (435, 450), (437, 111), (438, 146), (439, 212), (440, 385)]
private lemma ksB_7m_sm3_sort : strictSorted (ksB_7m_sm3.map Prod.fst) = true := by decide
private lemma ksB_7m_sm3_ok : ksB_7m_sm3.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 500 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 7 false kb.2 kb.1) = true := by decide

private def chk_7m_sm3 (j : ℕ) : Bool := checkDRChunk 7 false mac_7m ksB_7m_sm3 32 5 (j * 2 ^ 5)
private lemma dr_7m_sm3_ok : allTree chk_7m_sm3 3 0 = true := by decide

private def ksB_7m_sm4 : List (ℕ × ℕ) := [(442, 108), (443, 139), (444, 197), (445, 337), (447, 104), (448, 133), (449, 185), (450, 300), (452, 101), (453, 128), (454, 174), (455, 271), (457, 99), (458, 123), (459, 165), (460, 248), (461, 499), (462, 96), (463, 119), (464, 157), (465, 229), (466, 423), (468, 115), (469, 149), (470, 213), (471, 368), (473, 111), (474, 143), (475, 199), (476, 327), (478, 108), (479, 137), (480, 187), (481, 294), (483, 105), (484, 132), (485, 177), (486, 268), (488, 102), (489, 127), (490, 168), (491, 247), (492, 464), (494, 123), (495, 160), (496, 229), (497, 402), (499, 119), (500, 153)]
private lemma ksB_7m_sm4_sort : strictSorted (ksB_7m_sm4.map Prod.fst) = true := by decide
private lemma ksB_7m_sm4_ok : ksB_7m_sm4.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 500 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 7 false kb.2 kb.1) = true := by decide

private def chk_7m_sm4 (j : ℕ) : Bool := checkDRChunk 7 false mac_7m ksB_7m_sm4 32 5 (j * 2 ^ 5)
private lemma dr_7m_sm4_ok : allTree chk_7m_sm4 3 0 = true := by decide
private def cov_7m_fn : ℕ → Bool := checkKsCover 151 500 [ksB_7m_big, ksB_7m_sm0, ksB_7m_sm1, ksB_7m_sm2, ksB_7m_sm3, ksB_7m_sm4]
private lemma cov_7m_c0 : allTree cov_7m_fn 6 0 = true := by decide
private lemma cov_7m_c1 : allTree cov_7m_fn 6 64 = true := by decide
private lemma cov_7m_c2 : allTree cov_7m_fn 6 128 = true := by decide
private lemma cov_7m_c3 : allTree cov_7m_fn 6 192 = true := by decide
private lemma cov_7m_c4 : allTree cov_7m_fn 6 256 = true := by decide
private lemma cov_7m_c5 : allTree cov_7m_fn 6 320 = true := by decide
private lemma cov_7m_c6 : allTree cov_7m_fn 6 384 = true := by decide
private lemma cov_7m_c7 : allTree cov_7m_fn 6 448 = true := by decide

private lemma cov_7m_ok : allTree cov_7m_fn 9 0 = true := by
  have g0 := allTree_succ_intro cov_7m_c0 cov_7m_c1
  have g1 := allTree_succ_intro cov_7m_c2 cov_7m_c3
  have g2 := allTree_succ_intro cov_7m_c4 cov_7m_c5
  have g3 := allTree_succ_intro cov_7m_c6 cov_7m_c7
  exact allTree_succ_intro (allTree_succ_intro g0 g1) (allTree_succ_intro g2 g3)


private lemma dr_7m_range_empty :
    ∀ k : ℕ, 151 ≤ k → k ≤ 500 → SyrOddCycleAny 7 (-1) k → False := by
  intro k hk_lo hk_hi c
  obtain ⟨L, hL_mem, ⟨k', B⟩, hkb_mem, hfst⟩ :=
    checkKsCover_mem (sublists := [ksB_7m_big, ksB_7m_sm0, ksB_7m_sm1, ksB_7m_sm2, ksB_7m_sm3, ksB_7m_sm4]) cov_7m_ok hk_lo hk_hi (by omega)
  dsimp at hfst; subst hfst
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL_mem
  rcases hL_mem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkDRList_sound (a := 7) (k_hi := 500) (dOdd := 5) (dChunks := 8)
      (b := (-1)) (macT := mac_7m) (ksB := ksB_7m_big) (blocks := 32)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_7m check_mac_7m ksB_7m_big_sort ksB_7m_big_ok dr_7m_big_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 7) (k_hi := 500) (dOdd := 5) (dChunks := 3)
      (b := (-1)) (macT := mac_7m) (ksB := ksB_7m_sm0) (blocks := 32)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_7m check_mac_7m ksB_7m_sm0_sort ksB_7m_sm0_ok dr_7m_sm0_ok hkb_mem c
  · exact checkDRList_sound (a := 7) (k_hi := 500) (dOdd := 5) (dChunks := 3)
      (b := (-1)) (macT := mac_7m) (ksB := ksB_7m_sm1) (blocks := 32)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_7m check_mac_7m ksB_7m_sm1_sort ksB_7m_sm1_ok dr_7m_sm1_ok hkb_mem c
  · exact checkDRList_sound (a := 7) (k_hi := 500) (dOdd := 5) (dChunks := 3)
      (b := (-1)) (macT := mac_7m) (ksB := ksB_7m_sm2) (blocks := 32)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_7m check_mac_7m ksB_7m_sm2_sort ksB_7m_sm2_ok dr_7m_sm2_ok hkb_mem c
  · exact checkDRList_sound (a := 7) (k_hi := 500) (dOdd := 5) (dChunks := 3)
      (b := (-1)) (macT := mac_7m) (ksB := ksB_7m_sm3) (blocks := 32)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_7m check_mac_7m ksB_7m_sm3_sort ksB_7m_sm3_ok dr_7m_sm3_ok hkb_mem c
  · exact checkDRList_sound (a := 7) (k_hi := 500) (dOdd := 5) (dChunks := 3)
      (b := (-1)) (macT := mac_7m) (ksB := ksB_7m_sm4) (blocks := 32)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_7m check_mac_7m ksB_7m_sm4_sort ksB_7m_sm4_ok dr_7m_sm4_ok hkb_mem c

private def mac_21p (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) ((4, 777924, 3203)) ((2, 882, 11))) (cond (Nat.ble r 6) ((6, 171532242, 3385505)) ((6, 171532242, 4728959)))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) ((3, 18522, 655)) ((3, 74088, 3203))) (cond (Nat.ble r 14) ((3, 148176, 7555)) ((3, 37044, 2179))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) ((2, 3528, 235)) ((3, 18522, 1381))) (cond (Nat.ble r 22) ((4, 388962, 31987)) ((4, 777924, 70067)))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) ((6, 171532242, 16786781)) ((4, 388962, 41129))) (cond (Nat.ble r 30) ((2, 28224, 3203)) ((2, 882, 107)))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) ((3, 37044, 4783)) ((2, 882, 121))) (cond (Nat.ble r 38) ((6, 171532242, 24827035)) ((4, 777924, 118687)))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) ((4, 777924, 124751)) ((2, 7056, 1187))) (cond (Nat.ble r 46) ((5, 16336404, 2874995)) ((3, 74088, 13619))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) ((2, 882, 169)) ((1, 336, 67))) (cond (Nat.ble r 54) ((6, 171532242, 35547803)) ((3, 37044, 7967)))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) ((4, 777924, 173371)) ((2, 1764, 407))) (cond (Nat.ble r 62) ((5, 8168202, 1948013)) ((4, 388962, 95813))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) ((3, 74088, 18827)) ((1, 42, 11))) (cond (Nat.ble r 70) ((5, 8168202, 2203265)) ((5, 8168202, 2267239)))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) ((3, 37044, 10571)) ((5, 8168202, 2395187))) (cond (Nat.ble r 78) ((5, 8168202, 2458523)) ((2, 7056, 2179))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) ((4, 388962, 123155)) ((3, 37044, 12023))) (cond (Nat.ble r 86) ((4, 777924, 258455)) ((3, 74088, 25195)))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) ((5, 8168202, 2841421)) ((3, 18522, 6589))) (cond (Nat.ble r 94) ((4, 388962, 141383)) ((2, 1764, 655)))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) ((2, 7056, 2675)) ((2, 1764, 683))) (cond (Nat.ble r 102) ((6, 343064484, 135420191)) ((3, 148176, 59651)))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) ((3, 74088, 30403)) ((4, 388962, 162677))) (cond (Nat.ble r 110) ((4, 1555848, 662771)) ((5, 8168202, 3543551))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) ((2, 1764, 779)) ((3, 18522, 8327))) (cond (Nat.ble r 118) ((5, 8168202, 3734803)) ((2, 14112, 6563)))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) ((3, 148176, 70067)) ((1, 672, 323))) (cond (Nat.ble r 126) ((4, 388962, 190003)) ((3, 18522, 9193)))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) ((5, 8168202, 4117733)) ((1, 84, 43))) (cond (Nat.ble r 134) ((5, 16336404, 8490631)) ((5, 16336404, 8618579)))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) ((2, 14112, 7555)) ((4, 388962, 211297))) (cond (Nat.ble r 142) ((4, 388962, 214313)) ((4, 388962, 217361))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) ((3, 18522, 10495)) ((2, 3528, 2027))) (cond (Nat.ble r 150) ((3, 296352, 172547)) ((5, 8168202, 4819805)))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) ((5, 16336404, 9766943)) ((3, 37044, 22439))) (cond (Nat.ble r 158) ((3, 18522, 11363)) ((1, 1344, 835)))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) ((4, 388962, 244703)) ((1, 168, 107))) (cond (Nat.ble r 166) ((5, 32672808, 21065363)) ((5, 8168202, 5330315)))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) ((5, 8168202, 5393987)) ((3, 18522, 12377))) (cond (Nat.ble r 174) ((6, 171532242, 115953569)) ((4, 388962, 265981))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) ((1, 2688, 1859)) ((2, 882, 617))) (cond (Nat.ble r 182) ((5, 16336404, 11553707)) ((4, 388962, 278135)))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) ((5, 8168202, 5904497)) ((3, 18522, 13535))) (cond (Nat.ble r 190) ((4, 777924, 574487)) ((3, 37044, 27647))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) ((4, 388962, 293323)) ((0, 256, 195))) (cond (Nat.ble r 198) ((4, 3111696, 2395187)) ((4, 1555848, 1209779)))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) ((4, 388962, 305477)) ((4, 777924, 617075))) (cond (Nat.ble r 206) ((4, 777924, 623107)) ((3, 18522, 14981))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) ((3, 37044, 30251)) ((4, 388962, 320723))) (cond (Nat.ble r 214) ((5, 8168202, 6797879)) ((4, 388962, 326755)))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) ((4, 1555848, 1319147)) ((2, 3528, 3019))) (cond (Nat.ble r 222) ((3, 37044, 31987)) ((3, 18522, 16139)))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) ((3, 18522, 16283)) ((3, 18522, 16433))) (cond (Nat.ble r 230) ((7, 3602177082, 3223000547)) ((4, 388962, 351065)))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) ((4, 388962, 354097)) ((3, 37044, 34015))) (cond (Nat.ble r 238) ((5, 8168202, 7563649)) ((4, 777924, 726443))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) ((3, 18522, 17441)) ((2, 1764, 1675))) (cond (Nat.ble r 246) ((4, 1555848, 1489315)) ((3, 18522, 17875)))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) ((4, 388962, 378407)) ((2, 882, 865))) (cond (Nat.ble r 254) ((3, 74088, 73235)) ((2, 3528, 3515))))))))
private lemma check_mac_21p : checkMacTable 21 true mac_21p = true := by decide
private lemma hpow_21p : fastPowR 21 10 250 < (((2 ^ 256) ^ 2) ^ 2) ^ 2 := by decide


private def ksB_21p_big : List (ℕ × ℕ) := [(79, 784), (158, 784), (209, 2538), (237, 784)]
private lemma ksB_21p_big_sort : strictSorted (ksB_21p_big.map Prod.fst) = true := by decide
private lemma ksB_21p_big_ok : ksB_21p_big.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 6 * 2 ^ 5)) &&
    checkBmin2048 21 true kb.2 kb.1) = true := by decide

private def chk_21p_big (j : ℕ) : Bool := checkDRChunk 21 true mac_21p ksB_21p_big 32 5 (j * 2 ^ 5)
private lemma dr_21p_big_c_0 : allTree chk_21p_big 0 0 = true := by decide
private lemma dr_21p_big_c_1 : allTree chk_21p_big 0 1 = true := by decide
private lemma dr_21p_big_c_2 : allTree chk_21p_big 0 2 = true := by decide
private lemma dr_21p_big_c_3 : allTree chk_21p_big 0 3 = true := by decide
private lemma dr_21p_big_c_4 : allTree chk_21p_big 0 4 = true := by decide
private lemma dr_21p_big_c_5 : allTree chk_21p_big 0 5 = true := by decide
private lemma dr_21p_big_c_6 : allTree chk_21p_big 0 6 = true := by decide
private lemma dr_21p_big_c_7 : allTree chk_21p_big 0 7 = true := by decide
private lemma dr_21p_big_c_8 : allTree chk_21p_big 0 8 = true := by decide
private lemma dr_21p_big_c_9 : allTree chk_21p_big 0 9 = true := by decide
private lemma dr_21p_big_c_10 : allTree chk_21p_big 0 10 = true := by decide
private lemma dr_21p_big_c_11 : allTree chk_21p_big 0 11 = true := by decide
private lemma dr_21p_big_c_12 : allTree chk_21p_big 0 12 = true := by decide
private lemma dr_21p_big_c_13 : allTree chk_21p_big 0 13 = true := by decide
private lemma dr_21p_big_c_14 : allTree chk_21p_big 0 14 = true := by decide
private lemma dr_21p_big_c_15 : allTree chk_21p_big 0 15 = true := by decide
private lemma dr_21p_big_c_16 : allTree chk_21p_big 0 16 = true := by decide
private lemma dr_21p_big_c_17 : allTree chk_21p_big 0 17 = true := by decide
private lemma dr_21p_big_c_18 : allTree chk_21p_big 0 18 = true := by decide
private lemma dr_21p_big_c_19 : allTree chk_21p_big 0 19 = true := by decide
private lemma dr_21p_big_c_20 : allTree chk_21p_big 0 20 = true := by decide
private lemma dr_21p_big_c_21 : allTree chk_21p_big 0 21 = true := by decide
private lemma dr_21p_big_c_22 : allTree chk_21p_big 0 22 = true := by decide
private lemma dr_21p_big_c_23 : allTree chk_21p_big 0 23 = true := by decide
private lemma dr_21p_big_c_24 : allTree chk_21p_big 0 24 = true := by decide
private lemma dr_21p_big_c_25 : allTree chk_21p_big 0 25 = true := by decide
private lemma dr_21p_big_c_26 : allTree chk_21p_big 0 26 = true := by decide
private lemma dr_21p_big_c_27 : allTree chk_21p_big 0 27 = true := by decide
private lemma dr_21p_big_c_28 : allTree chk_21p_big 0 28 = true := by decide
private lemma dr_21p_big_c_29 : allTree chk_21p_big 0 29 = true := by decide
private lemma dr_21p_big_c_30 : allTree chk_21p_big 0 30 = true := by decide
private lemma dr_21p_big_c_31 : allTree chk_21p_big 0 31 = true := by decide
private lemma dr_21p_big_c_32 : allTree chk_21p_big 0 32 = true := by decide
private lemma dr_21p_big_c_33 : allTree chk_21p_big 0 33 = true := by decide
private lemma dr_21p_big_c_34 : allTree chk_21p_big 0 34 = true := by decide
private lemma dr_21p_big_c_35 : allTree chk_21p_big 0 35 = true := by decide
private lemma dr_21p_big_c_36 : allTree chk_21p_big 0 36 = true := by decide
private lemma dr_21p_big_c_37 : allTree chk_21p_big 0 37 = true := by decide
private lemma dr_21p_big_c_38 : allTree chk_21p_big 0 38 = true := by decide
private lemma dr_21p_big_c_39 : allTree chk_21p_big 0 39 = true := by decide
private lemma dr_21p_big_emp_d3_40 : allTree chk_21p_big 3 40 = true := by decide
private lemma dr_21p_big_emp_d4_48 : allTree chk_21p_big 4 48 = true := by decide
private lemma dr_21p_big_chunks_ok : allTree chk_21p_big 6 0 = true := by
  have n_d1_0 : allTree chk_21p_big 1 0 = true := allTree_succ_intro dr_21p_big_c_0 dr_21p_big_c_1
  have n_d1_2 : allTree chk_21p_big 1 2 = true := allTree_succ_intro dr_21p_big_c_2 dr_21p_big_c_3
  have n_d2_0 : allTree chk_21p_big 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_21p_big 1 4 = true := allTree_succ_intro dr_21p_big_c_4 dr_21p_big_c_5
  have n_d1_6 : allTree chk_21p_big 1 6 = true := allTree_succ_intro dr_21p_big_c_6 dr_21p_big_c_7
  have n_d2_4 : allTree chk_21p_big 2 4 = true := allTree_succ_intro n_d1_4 n_d1_6
  have n_d3_0 : allTree chk_21p_big 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  have n_d1_8 : allTree chk_21p_big 1 8 = true := allTree_succ_intro dr_21p_big_c_8 dr_21p_big_c_9
  have n_d1_10 : allTree chk_21p_big 1 10 = true := allTree_succ_intro dr_21p_big_c_10 dr_21p_big_c_11
  have n_d2_8 : allTree chk_21p_big 2 8 = true := allTree_succ_intro n_d1_8 n_d1_10
  have n_d1_12 : allTree chk_21p_big 1 12 = true := allTree_succ_intro dr_21p_big_c_12 dr_21p_big_c_13
  have n_d1_14 : allTree chk_21p_big 1 14 = true := allTree_succ_intro dr_21p_big_c_14 dr_21p_big_c_15
  have n_d2_12 : allTree chk_21p_big 2 12 = true := allTree_succ_intro n_d1_12 n_d1_14
  have n_d3_8 : allTree chk_21p_big 3 8 = true := allTree_succ_intro n_d2_8 n_d2_12
  have n_d4_0 : allTree chk_21p_big 4 0 = true := allTree_succ_intro n_d3_0 n_d3_8
  have n_d1_16 : allTree chk_21p_big 1 16 = true := allTree_succ_intro dr_21p_big_c_16 dr_21p_big_c_17
  have n_d1_18 : allTree chk_21p_big 1 18 = true := allTree_succ_intro dr_21p_big_c_18 dr_21p_big_c_19
  have n_d2_16 : allTree chk_21p_big 2 16 = true := allTree_succ_intro n_d1_16 n_d1_18
  have n_d1_20 : allTree chk_21p_big 1 20 = true := allTree_succ_intro dr_21p_big_c_20 dr_21p_big_c_21
  have n_d1_22 : allTree chk_21p_big 1 22 = true := allTree_succ_intro dr_21p_big_c_22 dr_21p_big_c_23
  have n_d2_20 : allTree chk_21p_big 2 20 = true := allTree_succ_intro n_d1_20 n_d1_22
  have n_d3_16 : allTree chk_21p_big 3 16 = true := allTree_succ_intro n_d2_16 n_d2_20
  have n_d1_24 : allTree chk_21p_big 1 24 = true := allTree_succ_intro dr_21p_big_c_24 dr_21p_big_c_25
  have n_d1_26 : allTree chk_21p_big 1 26 = true := allTree_succ_intro dr_21p_big_c_26 dr_21p_big_c_27
  have n_d2_24 : allTree chk_21p_big 2 24 = true := allTree_succ_intro n_d1_24 n_d1_26
  have n_d1_28 : allTree chk_21p_big 1 28 = true := allTree_succ_intro dr_21p_big_c_28 dr_21p_big_c_29
  have n_d1_30 : allTree chk_21p_big 1 30 = true := allTree_succ_intro dr_21p_big_c_30 dr_21p_big_c_31
  have n_d2_28 : allTree chk_21p_big 2 28 = true := allTree_succ_intro n_d1_28 n_d1_30
  have n_d3_24 : allTree chk_21p_big 3 24 = true := allTree_succ_intro n_d2_24 n_d2_28
  have n_d4_16 : allTree chk_21p_big 4 16 = true := allTree_succ_intro n_d3_16 n_d3_24
  have n_d5_0 : allTree chk_21p_big 5 0 = true := allTree_succ_intro n_d4_0 n_d4_16
  have n_d1_32 : allTree chk_21p_big 1 32 = true := allTree_succ_intro dr_21p_big_c_32 dr_21p_big_c_33
  have n_d1_34 : allTree chk_21p_big 1 34 = true := allTree_succ_intro dr_21p_big_c_34 dr_21p_big_c_35
  have n_d2_32 : allTree chk_21p_big 2 32 = true := allTree_succ_intro n_d1_32 n_d1_34
  have n_d1_36 : allTree chk_21p_big 1 36 = true := allTree_succ_intro dr_21p_big_c_36 dr_21p_big_c_37
  have n_d1_38 : allTree chk_21p_big 1 38 = true := allTree_succ_intro dr_21p_big_c_38 dr_21p_big_c_39
  have n_d2_36 : allTree chk_21p_big 2 36 = true := allTree_succ_intro n_d1_36 n_d1_38
  have n_d3_32 : allTree chk_21p_big 3 32 = true := allTree_succ_intro n_d2_32 n_d2_36
  have n_d4_32 : allTree chk_21p_big 4 32 = true := allTree_succ_intro n_d3_32 dr_21p_big_emp_d3_40
  have n_d5_32 : allTree chk_21p_big 5 32 = true := allTree_succ_intro n_d4_32 dr_21p_big_emp_d4_48
  have n_d6_0 : allTree chk_21p_big 6 0 = true := allTree_succ_intro n_d5_0 n_d5_32
  exact n_d6_0

private def ksB_21p_sm0 : List (ℕ × ℕ) := [(2, 1), (3, 1), (4, 1), (5, 9), (6, 1), (7, 2), (8, 1), (9, 2), (10, 9), (11, 2), (12, 3), (13, 1), (14, 2), (15, 9), (16, 2), (17, 4), (18, 2), (19, 3), (20, 9), (21, 2), (22, 5), (23, 2), (24, 3), (25, 9), (26, 3), (27, 5), (28, 128), (29, 4), (30, 9), (31, 3), (32, 5), (33, 43), (34, 4), (35, 9), (36, 3), (37, 6), (38, 29), (39, 4), (40, 9), (41, 4), (42, 6), (43, 23), (44, 5), (45, 9), (46, 4), (47, 6), (48, 20), (49, 5), (50, 9), (51, 4), (52, 6), (53, 18), (54, 5), (55, 9), (56, 128), (57, 7), (58, 17), (59, 5), (60, 9), (61, 62), (62, 7), (63, 16), (64, 5), (65, 9)]
private lemma ksB_21p_sm0_sort : strictSorted (ksB_21p_sm0.map Prod.fst) = true := by decide
private lemma ksB_21p_sm0_ok : ksB_21p_sm0.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 1 * 2 ^ 5)) &&
    checkBmin2048 21 true kb.2 kb.1) = true := by decide

private def chk_21p_sm0 (j : ℕ) : Bool := checkDRChunk 21 true mac_21p ksB_21p_sm0 32 5 (j * 2 ^ 5)
private lemma dr_21p_sm0_ok : allTree chk_21p_sm0 1 0 = true := by decide

private def ksB_21p_sm1 : List (ℕ × ℕ) := [(66, 43), (67, 7), (68, 15), (69, 6), (70, 9), (71, 34), (72, 7), (73, 14), (74, 6), (75, 9), (76, 29), (77, 7), (78, 14), (80, 9), (81, 26), (82, 7), (83, 14), (84, 128), (85, 9), (86, 23), (87, 7), (88, 13), (89, 73), (90, 9), (91, 21), (92, 7), (93, 13), (94, 53), (95, 9), (96, 20), (97, 8), (98, 13), (99, 43), (100, 9), (101, 19), (102, 8), (103, 12), (104, 36), (105, 9), (106, 18), (107, 334), (108, 12), (109, 32), (110, 9), (111, 17), (112, 128), (113, 12), (114, 29), (115, 9), (116, 17), (117, 82), (118, 12), (119, 26), (120, 9), (121, 16), (122, 62), (123, 12), (124, 25), (125, 9), (126, 16), (127, 50), (128, 12), (129, 23), (130, 9)]
private lemma ksB_21p_sm1_sort : strictSorted (ksB_21p_sm1.map Prod.fst) = true := by decide
private lemma ksB_21p_sm1_ok : ksB_21p_sm1.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 21 true kb.2 kb.1) = true := by decide

private def chk_21p_sm1 (j : ℕ) : Bool := checkDRChunk 21 true mac_21p ksB_21p_sm1 32 5 (j * 2 ^ 5)
private lemma dr_21p_sm1_ok : allTree chk_21p_sm1 3 0 = true := by decide

private def ksB_21p_sm2 : List (ℕ × ℕ) := [(131, 15), (132, 43), (133, 12), (134, 22), (135, 250), (136, 15), (137, 38), (138, 11), (139, 21), (140, 128), (141, 15), (142, 34), (143, 11), (144, 20), (145, 88), (146, 14), (147, 31), (148, 11), (149, 19), (150, 68), (151, 14), (152, 29), (153, 11), (154, 19), (155, 56), (156, 14), (157, 27), (159, 18), (160, 48), (161, 14), (162, 26), (163, 215), (164, 18), (165, 43), (166, 14), (167, 24), (168, 128), (169, 17), (170, 39), (171, 13), (172, 23), (173, 93), (174, 17), (175, 35), (176, 13), (177, 22), (178, 73), (179, 16), (180, 33), (181, 13), (182, 21), (183, 62), (184, 16), (185, 31), (186, 442), (187, 21), (188, 53), (189, 16), (190, 29), (191, 195), (192, 20), (193, 47), (194, 15), (195, 27)]
private lemma ksB_21p_sm2_sort : strictSorted (ksB_21p_sm2.map Prod.fst) = true := by decide
private lemma ksB_21p_sm2_ok : ksB_21p_sm2.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 21 true kb.2 kb.1) = true := by decide

private def chk_21p_sm2 (j : ℕ) : Bool := checkDRChunk 21 true mac_21p ksB_21p_sm2 32 5 (j * 2 ^ 5)
private lemma dr_21p_sm2_ok : allTree chk_21p_sm2 3 0 = true := by decide

private def ksB_21p_sm3 : List (ℕ × ℕ) := [(196, 128), (197, 19), (198, 43), (199, 15), (200, 26), (201, 96), (202, 19), (203, 39), (204, 15), (205, 25), (206, 78), (207, 18), (208, 36), (210, 24), (211, 66), (212, 18), (213, 34), (214, 334), (215, 23), (216, 58), (217, 18), (218, 32), (219, 183), (220, 22), (221, 51), (222, 17), (223, 30), (224, 128), (225, 22), (226, 47), (227, 17), (228, 29), (229, 99), (230, 21), (231, 43), (232, 17), (233, 28), (234, 82), (235, 21), (236, 40), (238, 26), (239, 70), (240, 20), (241, 37), (242, 281), (243, 26), (244, 62), (245, 20), (246, 35), (247, 174), (248, 25), (249, 55), (250, 19)]
private lemma ksB_21p_sm3_sort : strictSorted (ksB_21p_sm3.map Prod.fst) = true := by decide
private lemma ksB_21p_sm3_ok : ksB_21p_sm3.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 21 true kb.2 kb.1) = true := by decide

private def chk_21p_sm3 (j : ℕ) : Bool := checkDRChunk 21 true mac_21p ksB_21p_sm3 32 5 (j * 2 ^ 5)
private lemma dr_21p_sm3_ok : allTree chk_21p_sm3 3 0 = true := by decide
private def cov_21p_fn : ℕ → Bool := checkKsCover 2 250 [ksB_21p_big, ksB_21p_sm0, ksB_21p_sm1, ksB_21p_sm2, ksB_21p_sm3]
private lemma cov_21p_c0 : allTree cov_21p_fn 6 0 = true := by decide
private lemma cov_21p_c1 : allTree cov_21p_fn 6 64 = true := by decide
private lemma cov_21p_c2 : allTree cov_21p_fn 6 128 = true := by decide
private lemma cov_21p_c3 : allTree cov_21p_fn 6 192 = true := by decide
private lemma cov_21p_c4 : allTree cov_21p_fn 6 256 = true := by decide
private lemma cov_21p_c5 : allTree cov_21p_fn 6 320 = true := by decide
private lemma cov_21p_c6 : allTree cov_21p_fn 6 384 = true := by decide
private lemma cov_21p_c7 : allTree cov_21p_fn 6 448 = true := by decide

private lemma cov_21p_ok : allTree cov_21p_fn 9 0 = true := by
  have g0 := allTree_succ_intro cov_21p_c0 cov_21p_c1
  have g1 := allTree_succ_intro cov_21p_c2 cov_21p_c3
  have g2 := allTree_succ_intro cov_21p_c4 cov_21p_c5
  have g3 := allTree_succ_intro cov_21p_c6 cov_21p_c7
  exact allTree_succ_intro (allTree_succ_intro g0 g1) (allTree_succ_intro g2 g3)


private lemma dr_21p_range_empty :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 21 1 k → False := by
  intro k hk_lo hk_hi c
  obtain ⟨L, hL_mem, ⟨k', B⟩, hkb_mem, hfst⟩ :=
    checkKsCover_mem (sublists := [ksB_21p_big, ksB_21p_sm0, ksB_21p_sm1, ksB_21p_sm2, ksB_21p_sm3]) cov_21p_ok hk_lo hk_hi (by omega)
  dsimp at hfst; subst hfst
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL_mem
  rcases hL_mem with rfl | rfl | rfl | rfl | rfl
  · exact checkDRList_sound (a := 21) (k_hi := 250) (dOdd := 5) (dChunks := 6)
      (b := 1) (macT := mac_21p) (ksB := ksB_21p_big) (blocks := 32)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_21p check_mac_21p ksB_21p_big_sort ksB_21p_big_ok dr_21p_big_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 21) (k_hi := 250) (dOdd := 5) (dChunks := 1)
      (b := 1) (macT := mac_21p) (ksB := ksB_21p_sm0) (blocks := 32)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_21p check_mac_21p ksB_21p_sm0_sort ksB_21p_sm0_ok dr_21p_sm0_ok hkb_mem c
  · exact checkDRList_sound (a := 21) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := 1) (macT := mac_21p) (ksB := ksB_21p_sm1) (blocks := 32)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_21p check_mac_21p ksB_21p_sm1_sort ksB_21p_sm1_ok dr_21p_sm1_ok hkb_mem c
  · exact checkDRList_sound (a := 21) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := 1) (macT := mac_21p) (ksB := ksB_21p_sm2) (blocks := 32)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_21p check_mac_21p ksB_21p_sm2_sort ksB_21p_sm2_ok dr_21p_sm2_ok hkb_mem c
  · exact checkDRList_sound (a := 21) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := 1) (macT := mac_21p) (ksB := ksB_21p_sm3) (blocks := 32)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_21p check_mac_21p ksB_21p_sm3_sort ksB_21p_sm3_ok dr_21p_sm3_ok hkb_mem c

private def mac_21m (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) ((2, 3528, 13)) ((3, 74088, 853))) (cond (Nat.ble r 6) ((2, 882, 17)) ((4, 388962, 10555)))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) ((3, 18522, 647)) ((4, 1555848, 66533))) (cond (Nat.ble r 14) ((2, 1764, 89)) ((3, 18522, 1081))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) ((4, 777924, 51481)) ((5, 8168202, 604553))) (cond (Nat.ble r 22) ((3, 37044, 3029)) ((4, 388962, 34865)))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) ((4, 388962, 37897)) ((7, 3602177082, 379176535))) (cond (Nat.ble r 30) ((3, 18522, 2089)) ((3, 18522, 2239)))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) ((3, 18522, 2383)) ((3, 37044, 5057))) (cond (Nat.ble r 38) ((2, 3528, 509)) ((4, 1555848, 236701)))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) ((4, 388962, 62207)) ((5, 8168202, 1370323))) (cond (Nat.ble r 46) ((4, 388962, 68239)) ((3, 37044, 6793))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) ((3, 18522, 3541)) ((4, 777924, 154817))) (cond (Nat.ble r 54) ((4, 777924, 160849)) ((4, 388962, 83485)))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) ((4, 1555848, 346069)) ((4, 3111696, 716509))) (cond (Nat.ble r 62) ((0, 256, 61)) ((4, 388962, 95639))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) ((3, 37044, 9397)) ((4, 777924, 203437))) (cond (Nat.ble r 70) ((3, 18522, 4987)) ((5, 8168202, 2263705)))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) ((4, 388962, 110827)) ((5, 16336404, 4782697))) (cond (Nat.ble r 78) ((2, 882, 265)) ((1, 2688, 829))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) ((4, 388962, 122981)) ((6, 171532242, 55578673))) (cond (Nat.ble r 86) ((3, 18522, 6145)) ((5, 8168202, 2774215)))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) ((5, 8168202, 2837887)) ((5, 32672808, 11607445))) (cond (Nat.ble r 94) ((1, 168, 61)) ((4, 388962, 144259)))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) ((1, 1344, 509)) ((3, 18522, 7159))) (cond (Nat.ble r 102) ((3, 37044, 14605)) ((5, 16336404, 6569461)))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) ((5, 8168202, 3348397)) ((3, 296352, 123805))) (cond (Nat.ble r 110) ((2, 3528, 1501)) ((3, 18522, 8027))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) ((4, 388962, 171601)) ((4, 388962, 174649))) (cond (Nat.ble r 118) ((4, 388962, 177665)) ((2, 14112, 6557)))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) ((5, 16336404, 7717825)) ((5, 16336404, 7845773))) (cond (Nat.ble r 126) ((1, 84, 41)) ((5, 8168202, 4050469)))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) ((3, 18522, 9329)) ((4, 388962, 198959))) (cond (Nat.ble r 134) ((1, 672, 349)) ((3, 148176, 78109)))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) ((2, 14112, 7549)) ((5, 8168202, 4433399))) (cond (Nat.ble r 142) ((3, 18522, 10195)) ((2, 1764, 985))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) ((5, 8168202, 4624651)) ((4, 1555848, 893077))) (cond (Nat.ble r 150) ((4, 388962, 226285)) ((3, 74088, 43685)))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) ((3, 148176, 88525)) ((6, 343064484, 207644293))) (cond (Nat.ble r 158) ((2, 1764, 1081)) ((2, 7056, 4381)))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) ((2, 1764, 1109)) ((4, 388962, 247579))) (cond (Nat.ble r 166) ((3, 18522, 11933)) ((5, 8168202, 5326781)))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) ((3, 74088, 48893)) ((4, 777924, 519469))) (cond (Nat.ble r 174) ((3, 37044, 25021)) ((4, 388962, 265807))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) ((2, 7056, 4877)) ((5, 8168202, 5709679))) (cond (Nat.ble r 182) ((5, 8168202, 5773015)) ((3, 37044, 26473)))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) ((5, 8168202, 5900963)) ((5, 8168202, 5964937))) (cond (Nat.ble r 190) ((1, 42, 31)) ((3, 74088, 55261))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) ((4, 388962, 293149)) ((5, 8168202, 6220189))) (cond (Nat.ble r 198) ((2, 1764, 1357)) ((4, 777924, 604553)))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) ((3, 37044, 29077)) ((6, 171532242, 135984439))) (cond (Nat.ble r 206) ((1, 336, 269)) ((2, 882, 713))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) ((3, 74088, 60469)) ((5, 16336404, 13461409))) (cond (Nat.ble r 214) ((2, 7056, 5869)) ((4, 777924, 653173)))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) ((4, 777924, 659237)) ((6, 171532242, 146705207))) (cond (Nat.ble r 222) ((2, 882, 761)) ((3, 37044, 32261)))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) ((2, 882, 775)) ((2, 28224, 25021))) (cond (Nat.ble r 230) ((4, 388962, 347833)) ((6, 171532242, 154745461)))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) ((4, 777924, 707857)) ((4, 388962, 356975))) (cond (Nat.ble r 238) ((3, 18522, 17141)) ((2, 3528, 3293))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) ((3, 37044, 34865)) ((3, 148176, 140621))) (cond (Nat.ble r 246) ((3, 74088, 70885)) ((3, 18522, 17867)))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) ((6, 171532242, 166803283)) ((6, 171532242, 168146737))) (cond (Nat.ble r 254) ((2, 882, 871)) ((4, 777924, 774721))))))))
private lemma check_mac_21m : checkMacTable 21 false mac_21m = true := by decide
private lemma hpow_21m : fastPowR 21 10 250 < (((2 ^ 256) ^ 2) ^ 2) ^ 2 := by decide


private def ksB_21m_big : List (ℕ × ℕ) := [(130, 7061), (181, 1316), (232, 904)]
private lemma ksB_21m_big_sort : strictSorted (ksB_21m_big.map Prod.fst) = true := by decide
private lemma ksB_21m_big_ok : ksB_21m_big.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 7 * 2 ^ 5)) &&
    checkBmin2048 21 false kb.2 kb.1) = true := by decide

private def chk_21m_big (j : ℕ) : Bool := checkDRChunk 21 false mac_21m ksB_21m_big 32 5 (j * 2 ^ 5)
private lemma dr_21m_big_c_0 : allTree chk_21m_big 0 0 = true := by decide
private lemma dr_21m_big_c_1 : allTree chk_21m_big 0 1 = true := by decide
private lemma dr_21m_big_c_2 : allTree chk_21m_big 0 2 = true := by decide
private lemma dr_21m_big_c_3 : allTree chk_21m_big 0 3 = true := by decide
private lemma dr_21m_big_c_4 : allTree chk_21m_big 0 4 = true := by decide
private lemma dr_21m_big_c_5 : allTree chk_21m_big 0 5 = true := by decide
private lemma dr_21m_big_c_6 : allTree chk_21m_big 0 6 = true := by decide
private lemma dr_21m_big_c_7 : allTree chk_21m_big 0 7 = true := by decide
private lemma dr_21m_big_c_8 : allTree chk_21m_big 0 8 = true := by decide
private lemma dr_21m_big_c_9 : allTree chk_21m_big 0 9 = true := by decide
private lemma dr_21m_big_c_10 : allTree chk_21m_big 0 10 = true := by decide
private lemma dr_21m_big_c_11 : allTree chk_21m_big 0 11 = true := by decide
private lemma dr_21m_big_c_12 : allTree chk_21m_big 0 12 = true := by decide
private lemma dr_21m_big_c_13 : allTree chk_21m_big 0 13 = true := by decide
private lemma dr_21m_big_c_14 : allTree chk_21m_big 0 14 = true := by decide
private lemma dr_21m_big_c_15 : allTree chk_21m_big 0 15 = true := by decide
private lemma dr_21m_big_c_16 : allTree chk_21m_big 0 16 = true := by decide
private lemma dr_21m_big_c_17 : allTree chk_21m_big 0 17 = true := by decide
private lemma dr_21m_big_c_18 : allTree chk_21m_big 0 18 = true := by decide
private lemma dr_21m_big_c_19 : allTree chk_21m_big 0 19 = true := by decide
private lemma dr_21m_big_c_20 : allTree chk_21m_big 0 20 = true := by decide
private lemma dr_21m_big_c_21 : allTree chk_21m_big 0 21 = true := by decide
private lemma dr_21m_big_c_22 : allTree chk_21m_big 0 22 = true := by decide
private lemma dr_21m_big_c_23 : allTree chk_21m_big 0 23 = true := by decide
private lemma dr_21m_big_c_24 : allTree chk_21m_big 0 24 = true := by decide
private lemma dr_21m_big_c_25 : allTree chk_21m_big 0 25 = true := by decide
private lemma dr_21m_big_c_26 : allTree chk_21m_big 0 26 = true := by decide
private lemma dr_21m_big_c_27 : allTree chk_21m_big 0 27 = true := by decide
private lemma dr_21m_big_c_28 : allTree chk_21m_big 0 28 = true := by decide
private lemma dr_21m_big_c_29 : allTree chk_21m_big 0 29 = true := by decide
private lemma dr_21m_big_c_30 : allTree chk_21m_big 0 30 = true := by decide
private lemma dr_21m_big_c_31 : allTree chk_21m_big 0 31 = true := by decide
private lemma dr_21m_big_c_32 : allTree chk_21m_big 0 32 = true := by decide
private lemma dr_21m_big_c_33 : allTree chk_21m_big 0 33 = true := by decide
private lemma dr_21m_big_c_34 : allTree chk_21m_big 0 34 = true := by decide
private lemma dr_21m_big_c_35 : allTree chk_21m_big 0 35 = true := by decide
private lemma dr_21m_big_c_36 : allTree chk_21m_big 0 36 = true := by decide
private lemma dr_21m_big_c_37 : allTree chk_21m_big 0 37 = true := by decide
private lemma dr_21m_big_c_38 : allTree chk_21m_big 0 38 = true := by decide
private lemma dr_21m_big_c_39 : allTree chk_21m_big 0 39 = true := by decide
private lemma dr_21m_big_c_40 : allTree chk_21m_big 0 40 = true := by decide
private lemma dr_21m_big_c_41 : allTree chk_21m_big 0 41 = true := by decide
private lemma dr_21m_big_c_42 : allTree chk_21m_big 0 42 = true := by decide
private lemma dr_21m_big_c_43 : allTree chk_21m_big 0 43 = true := by decide
private lemma dr_21m_big_c_44 : allTree chk_21m_big 0 44 = true := by decide
private lemma dr_21m_big_c_45 : allTree chk_21m_big 0 45 = true := by decide
private lemma dr_21m_big_c_46 : allTree chk_21m_big 0 46 = true := by decide
private lemma dr_21m_big_c_47 : allTree chk_21m_big 0 47 = true := by decide
private lemma dr_21m_big_c_48 : allTree chk_21m_big 0 48 = true := by decide
private lemma dr_21m_big_c_49 : allTree chk_21m_big 0 49 = true := by decide
private lemma dr_21m_big_c_50 : allTree chk_21m_big 0 50 = true := by decide
private lemma dr_21m_big_c_51 : allTree chk_21m_big 0 51 = true := by decide
private lemma dr_21m_big_c_52 : allTree chk_21m_big 0 52 = true := by decide
private lemma dr_21m_big_c_53 : allTree chk_21m_big 0 53 = true := by decide
private lemma dr_21m_big_c_54 : allTree chk_21m_big 0 54 = true := by decide
private lemma dr_21m_big_c_55 : allTree chk_21m_big 0 55 = true := by decide
private lemma dr_21m_big_c_56 : allTree chk_21m_big 0 56 = true := by decide
private lemma dr_21m_big_c_57 : allTree chk_21m_big 0 57 = true := by decide
private lemma dr_21m_big_c_58 : allTree chk_21m_big 0 58 = true := by decide
private lemma dr_21m_big_c_59 : allTree chk_21m_big 0 59 = true := by decide
private lemma dr_21m_big_c_60 : allTree chk_21m_big 0 60 = true := by decide
private lemma dr_21m_big_c_61 : allTree chk_21m_big 0 61 = true := by decide
private lemma dr_21m_big_c_62 : allTree chk_21m_big 0 62 = true := by decide
private lemma dr_21m_big_c_63 : allTree chk_21m_big 0 63 = true := by decide
private lemma dr_21m_big_c_64 : allTree chk_21m_big 0 64 = true := by decide
private lemma dr_21m_big_c_65 : allTree chk_21m_big 0 65 = true := by decide
private lemma dr_21m_big_c_66 : allTree chk_21m_big 0 66 = true := by decide
private lemma dr_21m_big_c_67 : allTree chk_21m_big 0 67 = true := by decide
private lemma dr_21m_big_c_68 : allTree chk_21m_big 0 68 = true := by decide
private lemma dr_21m_big_c_69 : allTree chk_21m_big 0 69 = true := by decide
private lemma dr_21m_big_c_70 : allTree chk_21m_big 0 70 = true := by decide
private lemma dr_21m_big_c_71 : allTree chk_21m_big 0 71 = true := by decide
private lemma dr_21m_big_c_72 : allTree chk_21m_big 0 72 = true := by decide
private lemma dr_21m_big_c_73 : allTree chk_21m_big 0 73 = true := by decide
private lemma dr_21m_big_c_74 : allTree chk_21m_big 0 74 = true := by decide
private lemma dr_21m_big_c_75 : allTree chk_21m_big 0 75 = true := by decide
private lemma dr_21m_big_c_76 : allTree chk_21m_big 0 76 = true := by decide
private lemma dr_21m_big_c_77 : allTree chk_21m_big 0 77 = true := by decide
private lemma dr_21m_big_c_78 : allTree chk_21m_big 0 78 = true := by decide
private lemma dr_21m_big_c_79 : allTree chk_21m_big 0 79 = true := by decide
private lemma dr_21m_big_c_80 : allTree chk_21m_big 0 80 = true := by decide
private lemma dr_21m_big_c_81 : allTree chk_21m_big 0 81 = true := by decide
private lemma dr_21m_big_c_82 : allTree chk_21m_big 0 82 = true := by decide
private lemma dr_21m_big_c_83 : allTree chk_21m_big 0 83 = true := by decide
private lemma dr_21m_big_c_84 : allTree chk_21m_big 0 84 = true := by decide
private lemma dr_21m_big_c_85 : allTree chk_21m_big 0 85 = true := by decide
private lemma dr_21m_big_c_86 : allTree chk_21m_big 0 86 = true := by decide
private lemma dr_21m_big_c_87 : allTree chk_21m_big 0 87 = true := by decide
private lemma dr_21m_big_c_88 : allTree chk_21m_big 0 88 = true := by decide
private lemma dr_21m_big_c_89 : allTree chk_21m_big 0 89 = true := by decide
private lemma dr_21m_big_c_90 : allTree chk_21m_big 0 90 = true := by decide
private lemma dr_21m_big_c_91 : allTree chk_21m_big 0 91 = true := by decide
private lemma dr_21m_big_c_92 : allTree chk_21m_big 0 92 = true := by decide
private lemma dr_21m_big_c_93 : allTree chk_21m_big 0 93 = true := by decide
private lemma dr_21m_big_c_94 : allTree chk_21m_big 0 94 = true := by decide
private lemma dr_21m_big_c_95 : allTree chk_21m_big 0 95 = true := by decide
private lemma dr_21m_big_c_96 : allTree chk_21m_big 0 96 = true := by decide
private lemma dr_21m_big_c_97 : allTree chk_21m_big 0 97 = true := by decide
private lemma dr_21m_big_c_98 : allTree chk_21m_big 0 98 = true := by decide
private lemma dr_21m_big_c_99 : allTree chk_21m_big 0 99 = true := by decide
private lemma dr_21m_big_c_100 : allTree chk_21m_big 0 100 = true := by decide
private lemma dr_21m_big_c_101 : allTree chk_21m_big 0 101 = true := by decide
private lemma dr_21m_big_c_102 : allTree chk_21m_big 0 102 = true := by decide
private lemma dr_21m_big_c_103 : allTree chk_21m_big 0 103 = true := by decide
private lemma dr_21m_big_c_104 : allTree chk_21m_big 0 104 = true := by decide
private lemma dr_21m_big_c_105 : allTree chk_21m_big 0 105 = true := by decide
private lemma dr_21m_big_c_106 : allTree chk_21m_big 0 106 = true := by decide
private lemma dr_21m_big_c_107 : allTree chk_21m_big 0 107 = true := by decide
private lemma dr_21m_big_c_108 : allTree chk_21m_big 0 108 = true := by decide
private lemma dr_21m_big_c_109 : allTree chk_21m_big 0 109 = true := by decide
private lemma dr_21m_big_c_110 : allTree chk_21m_big 0 110 = true := by decide
private lemma dr_21m_big_emp_d0_111 : allTree chk_21m_big 0 111 = true := by decide
private lemma dr_21m_big_emp_d4_112 : allTree chk_21m_big 4 112 = true := by decide
private lemma dr_21m_big_chunks_ok : allTree chk_21m_big 7 0 = true := by
  have n_d1_0 : allTree chk_21m_big 1 0 = true := allTree_succ_intro dr_21m_big_c_0 dr_21m_big_c_1
  have n_d1_2 : allTree chk_21m_big 1 2 = true := allTree_succ_intro dr_21m_big_c_2 dr_21m_big_c_3
  have n_d2_0 : allTree chk_21m_big 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_21m_big 1 4 = true := allTree_succ_intro dr_21m_big_c_4 dr_21m_big_c_5
  have n_d1_6 : allTree chk_21m_big 1 6 = true := allTree_succ_intro dr_21m_big_c_6 dr_21m_big_c_7
  have n_d2_4 : allTree chk_21m_big 2 4 = true := allTree_succ_intro n_d1_4 n_d1_6
  have n_d3_0 : allTree chk_21m_big 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  have n_d1_8 : allTree chk_21m_big 1 8 = true := allTree_succ_intro dr_21m_big_c_8 dr_21m_big_c_9
  have n_d1_10 : allTree chk_21m_big 1 10 = true := allTree_succ_intro dr_21m_big_c_10 dr_21m_big_c_11
  have n_d2_8 : allTree chk_21m_big 2 8 = true := allTree_succ_intro n_d1_8 n_d1_10
  have n_d1_12 : allTree chk_21m_big 1 12 = true := allTree_succ_intro dr_21m_big_c_12 dr_21m_big_c_13
  have n_d1_14 : allTree chk_21m_big 1 14 = true := allTree_succ_intro dr_21m_big_c_14 dr_21m_big_c_15
  have n_d2_12 : allTree chk_21m_big 2 12 = true := allTree_succ_intro n_d1_12 n_d1_14
  have n_d3_8 : allTree chk_21m_big 3 8 = true := allTree_succ_intro n_d2_8 n_d2_12
  have n_d4_0 : allTree chk_21m_big 4 0 = true := allTree_succ_intro n_d3_0 n_d3_8
  have n_d1_16 : allTree chk_21m_big 1 16 = true := allTree_succ_intro dr_21m_big_c_16 dr_21m_big_c_17
  have n_d1_18 : allTree chk_21m_big 1 18 = true := allTree_succ_intro dr_21m_big_c_18 dr_21m_big_c_19
  have n_d2_16 : allTree chk_21m_big 2 16 = true := allTree_succ_intro n_d1_16 n_d1_18
  have n_d1_20 : allTree chk_21m_big 1 20 = true := allTree_succ_intro dr_21m_big_c_20 dr_21m_big_c_21
  have n_d1_22 : allTree chk_21m_big 1 22 = true := allTree_succ_intro dr_21m_big_c_22 dr_21m_big_c_23
  have n_d2_20 : allTree chk_21m_big 2 20 = true := allTree_succ_intro n_d1_20 n_d1_22
  have n_d3_16 : allTree chk_21m_big 3 16 = true := allTree_succ_intro n_d2_16 n_d2_20
  have n_d1_24 : allTree chk_21m_big 1 24 = true := allTree_succ_intro dr_21m_big_c_24 dr_21m_big_c_25
  have n_d1_26 : allTree chk_21m_big 1 26 = true := allTree_succ_intro dr_21m_big_c_26 dr_21m_big_c_27
  have n_d2_24 : allTree chk_21m_big 2 24 = true := allTree_succ_intro n_d1_24 n_d1_26
  have n_d1_28 : allTree chk_21m_big 1 28 = true := allTree_succ_intro dr_21m_big_c_28 dr_21m_big_c_29
  have n_d1_30 : allTree chk_21m_big 1 30 = true := allTree_succ_intro dr_21m_big_c_30 dr_21m_big_c_31
  have n_d2_28 : allTree chk_21m_big 2 28 = true := allTree_succ_intro n_d1_28 n_d1_30
  have n_d3_24 : allTree chk_21m_big 3 24 = true := allTree_succ_intro n_d2_24 n_d2_28
  have n_d4_16 : allTree chk_21m_big 4 16 = true := allTree_succ_intro n_d3_16 n_d3_24
  have n_d5_0 : allTree chk_21m_big 5 0 = true := allTree_succ_intro n_d4_0 n_d4_16
  have n_d1_32 : allTree chk_21m_big 1 32 = true := allTree_succ_intro dr_21m_big_c_32 dr_21m_big_c_33
  have n_d1_34 : allTree chk_21m_big 1 34 = true := allTree_succ_intro dr_21m_big_c_34 dr_21m_big_c_35
  have n_d2_32 : allTree chk_21m_big 2 32 = true := allTree_succ_intro n_d1_32 n_d1_34
  have n_d1_36 : allTree chk_21m_big 1 36 = true := allTree_succ_intro dr_21m_big_c_36 dr_21m_big_c_37
  have n_d1_38 : allTree chk_21m_big 1 38 = true := allTree_succ_intro dr_21m_big_c_38 dr_21m_big_c_39
  have n_d2_36 : allTree chk_21m_big 2 36 = true := allTree_succ_intro n_d1_36 n_d1_38
  have n_d3_32 : allTree chk_21m_big 3 32 = true := allTree_succ_intro n_d2_32 n_d2_36
  have n_d1_40 : allTree chk_21m_big 1 40 = true := allTree_succ_intro dr_21m_big_c_40 dr_21m_big_c_41
  have n_d1_42 : allTree chk_21m_big 1 42 = true := allTree_succ_intro dr_21m_big_c_42 dr_21m_big_c_43
  have n_d2_40 : allTree chk_21m_big 2 40 = true := allTree_succ_intro n_d1_40 n_d1_42
  have n_d1_44 : allTree chk_21m_big 1 44 = true := allTree_succ_intro dr_21m_big_c_44 dr_21m_big_c_45
  have n_d1_46 : allTree chk_21m_big 1 46 = true := allTree_succ_intro dr_21m_big_c_46 dr_21m_big_c_47
  have n_d2_44 : allTree chk_21m_big 2 44 = true := allTree_succ_intro n_d1_44 n_d1_46
  have n_d3_40 : allTree chk_21m_big 3 40 = true := allTree_succ_intro n_d2_40 n_d2_44
  have n_d4_32 : allTree chk_21m_big 4 32 = true := allTree_succ_intro n_d3_32 n_d3_40
  have n_d1_48 : allTree chk_21m_big 1 48 = true := allTree_succ_intro dr_21m_big_c_48 dr_21m_big_c_49
  have n_d1_50 : allTree chk_21m_big 1 50 = true := allTree_succ_intro dr_21m_big_c_50 dr_21m_big_c_51
  have n_d2_48 : allTree chk_21m_big 2 48 = true := allTree_succ_intro n_d1_48 n_d1_50
  have n_d1_52 : allTree chk_21m_big 1 52 = true := allTree_succ_intro dr_21m_big_c_52 dr_21m_big_c_53
  have n_d1_54 : allTree chk_21m_big 1 54 = true := allTree_succ_intro dr_21m_big_c_54 dr_21m_big_c_55
  have n_d2_52 : allTree chk_21m_big 2 52 = true := allTree_succ_intro n_d1_52 n_d1_54
  have n_d3_48 : allTree chk_21m_big 3 48 = true := allTree_succ_intro n_d2_48 n_d2_52
  have n_d1_56 : allTree chk_21m_big 1 56 = true := allTree_succ_intro dr_21m_big_c_56 dr_21m_big_c_57
  have n_d1_58 : allTree chk_21m_big 1 58 = true := allTree_succ_intro dr_21m_big_c_58 dr_21m_big_c_59
  have n_d2_56 : allTree chk_21m_big 2 56 = true := allTree_succ_intro n_d1_56 n_d1_58
  have n_d1_60 : allTree chk_21m_big 1 60 = true := allTree_succ_intro dr_21m_big_c_60 dr_21m_big_c_61
  have n_d1_62 : allTree chk_21m_big 1 62 = true := allTree_succ_intro dr_21m_big_c_62 dr_21m_big_c_63
  have n_d2_60 : allTree chk_21m_big 2 60 = true := allTree_succ_intro n_d1_60 n_d1_62
  have n_d3_56 : allTree chk_21m_big 3 56 = true := allTree_succ_intro n_d2_56 n_d2_60
  have n_d4_48 : allTree chk_21m_big 4 48 = true := allTree_succ_intro n_d3_48 n_d3_56
  have n_d5_32 : allTree chk_21m_big 5 32 = true := allTree_succ_intro n_d4_32 n_d4_48
  have n_d6_0 : allTree chk_21m_big 6 0 = true := allTree_succ_intro n_d5_0 n_d5_32
  have n_d1_64 : allTree chk_21m_big 1 64 = true := allTree_succ_intro dr_21m_big_c_64 dr_21m_big_c_65
  have n_d1_66 : allTree chk_21m_big 1 66 = true := allTree_succ_intro dr_21m_big_c_66 dr_21m_big_c_67
  have n_d2_64 : allTree chk_21m_big 2 64 = true := allTree_succ_intro n_d1_64 n_d1_66
  have n_d1_68 : allTree chk_21m_big 1 68 = true := allTree_succ_intro dr_21m_big_c_68 dr_21m_big_c_69
  have n_d1_70 : allTree chk_21m_big 1 70 = true := allTree_succ_intro dr_21m_big_c_70 dr_21m_big_c_71
  have n_d2_68 : allTree chk_21m_big 2 68 = true := allTree_succ_intro n_d1_68 n_d1_70
  have n_d3_64 : allTree chk_21m_big 3 64 = true := allTree_succ_intro n_d2_64 n_d2_68
  have n_d1_72 : allTree chk_21m_big 1 72 = true := allTree_succ_intro dr_21m_big_c_72 dr_21m_big_c_73
  have n_d1_74 : allTree chk_21m_big 1 74 = true := allTree_succ_intro dr_21m_big_c_74 dr_21m_big_c_75
  have n_d2_72 : allTree chk_21m_big 2 72 = true := allTree_succ_intro n_d1_72 n_d1_74
  have n_d1_76 : allTree chk_21m_big 1 76 = true := allTree_succ_intro dr_21m_big_c_76 dr_21m_big_c_77
  have n_d1_78 : allTree chk_21m_big 1 78 = true := allTree_succ_intro dr_21m_big_c_78 dr_21m_big_c_79
  have n_d2_76 : allTree chk_21m_big 2 76 = true := allTree_succ_intro n_d1_76 n_d1_78
  have n_d3_72 : allTree chk_21m_big 3 72 = true := allTree_succ_intro n_d2_72 n_d2_76
  have n_d4_64 : allTree chk_21m_big 4 64 = true := allTree_succ_intro n_d3_64 n_d3_72
  have n_d1_80 : allTree chk_21m_big 1 80 = true := allTree_succ_intro dr_21m_big_c_80 dr_21m_big_c_81
  have n_d1_82 : allTree chk_21m_big 1 82 = true := allTree_succ_intro dr_21m_big_c_82 dr_21m_big_c_83
  have n_d2_80 : allTree chk_21m_big 2 80 = true := allTree_succ_intro n_d1_80 n_d1_82
  have n_d1_84 : allTree chk_21m_big 1 84 = true := allTree_succ_intro dr_21m_big_c_84 dr_21m_big_c_85
  have n_d1_86 : allTree chk_21m_big 1 86 = true := allTree_succ_intro dr_21m_big_c_86 dr_21m_big_c_87
  have n_d2_84 : allTree chk_21m_big 2 84 = true := allTree_succ_intro n_d1_84 n_d1_86
  have n_d3_80 : allTree chk_21m_big 3 80 = true := allTree_succ_intro n_d2_80 n_d2_84
  have n_d1_88 : allTree chk_21m_big 1 88 = true := allTree_succ_intro dr_21m_big_c_88 dr_21m_big_c_89
  have n_d1_90 : allTree chk_21m_big 1 90 = true := allTree_succ_intro dr_21m_big_c_90 dr_21m_big_c_91
  have n_d2_88 : allTree chk_21m_big 2 88 = true := allTree_succ_intro n_d1_88 n_d1_90
  have n_d1_92 : allTree chk_21m_big 1 92 = true := allTree_succ_intro dr_21m_big_c_92 dr_21m_big_c_93
  have n_d1_94 : allTree chk_21m_big 1 94 = true := allTree_succ_intro dr_21m_big_c_94 dr_21m_big_c_95
  have n_d2_92 : allTree chk_21m_big 2 92 = true := allTree_succ_intro n_d1_92 n_d1_94
  have n_d3_88 : allTree chk_21m_big 3 88 = true := allTree_succ_intro n_d2_88 n_d2_92
  have n_d4_80 : allTree chk_21m_big 4 80 = true := allTree_succ_intro n_d3_80 n_d3_88
  have n_d5_64 : allTree chk_21m_big 5 64 = true := allTree_succ_intro n_d4_64 n_d4_80
  have n_d1_96 : allTree chk_21m_big 1 96 = true := allTree_succ_intro dr_21m_big_c_96 dr_21m_big_c_97
  have n_d1_98 : allTree chk_21m_big 1 98 = true := allTree_succ_intro dr_21m_big_c_98 dr_21m_big_c_99
  have n_d2_96 : allTree chk_21m_big 2 96 = true := allTree_succ_intro n_d1_96 n_d1_98
  have n_d1_100 : allTree chk_21m_big 1 100 = true := allTree_succ_intro dr_21m_big_c_100 dr_21m_big_c_101
  have n_d1_102 : allTree chk_21m_big 1 102 = true := allTree_succ_intro dr_21m_big_c_102 dr_21m_big_c_103
  have n_d2_100 : allTree chk_21m_big 2 100 = true := allTree_succ_intro n_d1_100 n_d1_102
  have n_d3_96 : allTree chk_21m_big 3 96 = true := allTree_succ_intro n_d2_96 n_d2_100
  have n_d1_104 : allTree chk_21m_big 1 104 = true := allTree_succ_intro dr_21m_big_c_104 dr_21m_big_c_105
  have n_d1_106 : allTree chk_21m_big 1 106 = true := allTree_succ_intro dr_21m_big_c_106 dr_21m_big_c_107
  have n_d2_104 : allTree chk_21m_big 2 104 = true := allTree_succ_intro n_d1_104 n_d1_106
  have n_d1_108 : allTree chk_21m_big 1 108 = true := allTree_succ_intro dr_21m_big_c_108 dr_21m_big_c_109
  have n_d1_110 : allTree chk_21m_big 1 110 = true := allTree_succ_intro dr_21m_big_c_110 dr_21m_big_emp_d0_111
  have n_d2_108 : allTree chk_21m_big 2 108 = true := allTree_succ_intro n_d1_108 n_d1_110
  have n_d3_104 : allTree chk_21m_big 3 104 = true := allTree_succ_intro n_d2_104 n_d2_108
  have n_d4_96 : allTree chk_21m_big 4 96 = true := allTree_succ_intro n_d3_96 n_d3_104
  have n_d5_96 : allTree chk_21m_big 5 96 = true := allTree_succ_intro n_d4_96 dr_21m_big_emp_d4_112
  have n_d6_64 : allTree chk_21m_big 6 64 = true := allTree_succ_intro n_d5_64 n_d5_96
  have n_d7_0 : allTree chk_21m_big 7 0 = true := allTree_succ_intro n_d6_0 n_d6_64
  exact n_d7_0

private def ksB_21m_sm0 : List (ℕ × ℕ) := [(2, 1), (3, 2), (4, 1), (5, 1), (6, 2), (7, 1), (8, 4), (9, 2), (10, 1), (11, 3), (12, 2), (13, 9), (14, 2), (15, 2), (16, 4), (17, 2), (18, 21), (19, 3), (20, 2), (21, 7), (22, 3), (23, 68), (24, 4), (25, 3), (26, 9), (27, 4), (28, 2), (29, 6), (30, 3), (31, 14), (32, 4), (33, 3), (34, 7), (35, 4), (36, 21), (37, 5), (38, 3), (39, 9), (40, 4), (41, 34), (42, 7), (43, 4), (44, 12), (45, 5), (46, 68), (47, 8), (48, 4), (49, 16), (50, 6), (51, 428), (52, 9), (53, 5), (54, 21), (55, 7), (56, 4), (57, 11), (58, 6), (59, 28), (60, 8), (61, 5), (62, 14), (63, 7), (64, 41), (65, 9)]
private lemma ksB_21m_sm0_sort : strictSorted (ksB_21m_sm0.map Prod.fst) = true := by decide
private lemma ksB_21m_sm0_ok : ksB_21m_sm0.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 21 false kb.2 kb.1) = true := by decide

private def chk_21m_sm0 (j : ℕ) : Bool := checkDRChunk 21 false mac_21m ksB_21m_sm0 32 5 (j * 2 ^ 5)
private lemma dr_21m_sm0_ok : allTree chk_21m_sm0 3 0 = true := by decide

private def ksB_21m_sm1 : List (ℕ × ℕ) := [(66, 6), (67, 17), (68, 7), (69, 68), (70, 11), (71, 6), (72, 21), (73, 8), (74, 162), (75, 13), (76, 7), (77, 26), (78, 9), (79, 6), (80, 15), (81, 8), (82, 34), (83, 11), (84, 7), (85, 17), (86, 9), (87, 46), (88, 12), (89, 7), (90, 21), (91, 9), (92, 68), (93, 14), (94, 8), (95, 25), (96, 10), (97, 122), (98, 16), (99, 9), (100, 30), (101, 12), (102, 428), (103, 18), (104, 9), (105, 38), (106, 13), (107, 8), (108, 21), (109, 10), (110, 49), (111, 14), (112, 9), (113, 24), (114, 11), (115, 68), (116, 16), (117, 9), (118, 28), (119, 12), (120, 106), (121, 18), (122, 10), (123, 34), (124, 14), (125, 217), (126, 21), (127, 11), (128, 41), (129, 15)]
private lemma ksB_21m_sm1_sort : strictSorted (ksB_21m_sm1.map Prod.fst) = true := by decide
private lemma ksB_21m_sm1_ok : ksB_21m_sm1.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 21 false kb.2 kb.1) = true := by decide

private def chk_21m_sm1 (j : ℕ) : Bool := checkDRChunk 21 false mac_21m ksB_21m_sm1 32 5 (j * 2 ^ 5)
private lemma dr_21m_sm1_ok : allTree chk_21m_sm1 3 0 = true := by decide

private def ksB_21m_sm2 : List (ℕ × ℕ) := [(131, 23), (132, 12), (133, 52), (134, 17), (135, 10), (136, 27), (137, 13), (138, 68), (139, 18), (140, 11), (141, 31), (142, 14), (143, 97), (144, 21), (145, 12), (146, 37), (147, 16), (148, 162), (149, 23), (150, 13), (151, 44), (152, 17), (153, 428), (154, 26), (155, 14), (156, 54), (157, 19), (158, 12), (159, 29), (160, 15), (161, 68), (162, 21), (163, 12), (164, 34), (165, 16), (166, 92), (167, 23), (168, 13), (169, 39), (170, 17), (171, 137), (172, 25), (173, 14), (174, 46), (175, 19), (176, 253), (177, 28), (178, 15), (179, 55), (180, 21), (182, 32), (183, 16), (184, 68), (185, 22), (186, 14), (187, 36), (188, 18), (189, 88), (190, 25), (191, 15), (192, 41), (193, 19), (194, 122), (195, 27)]
private lemma ksB_21m_sm2_sort : strictSorted (ksB_21m_sm2.map Prod.fst) = true := by decide
private lemma ksB_21m_sm2_ok : ksB_21m_sm2.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 21 false kb.2 kb.1) = true := by decide

private def chk_21m_sm2 (j : ℕ) : Bool := checkDRChunk 21 false mac_21m ksB_21m_sm2 32 5 (j * 2 ^ 5)
private lemma dr_21m_sm2_ok : allTree chk_21m_sm2 3 0 = true := by decide

private def ksB_21m_sm3 : List (ℕ × ℕ) := [(196, 16), (197, 48), (198, 21), (199, 193), (200, 30), (201, 17), (202, 56), (203, 22), (204, 428), (205, 34), (206, 18), (207, 68), (208, 24), (209, 15), (210, 38), (211, 19), (212, 86), (213, 26), (214, 16), (215, 43), (216, 21), (217, 113), (218, 29), (219, 17), (220, 49), (221, 22), (222, 162), (223, 32), (224, 18), (225, 57), (226, 24), (227, 279), (228, 35), (229, 19), (230, 68), (231, 26), (233, 40), (234, 21), (235, 83), (236, 28), (237, 17), (238, 45), (239, 22), (240, 106), (241, 31), (242, 18), (243, 51), (244, 24), (245, 143), (246, 34), (247, 19), (248, 58), (249, 25), (250, 217)]
private lemma ksB_21m_sm3_sort : strictSorted (ksB_21m_sm3.map Prod.fst) = true := by decide
private lemma ksB_21m_sm3_ok : ksB_21m_sm3.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 21 false kb.2 kb.1) = true := by decide

private def chk_21m_sm3 (j : ℕ) : Bool := checkDRChunk 21 false mac_21m ksB_21m_sm3 32 5 (j * 2 ^ 5)
private lemma dr_21m_sm3_ok : allTree chk_21m_sm3 3 0 = true := by decide
private def cov_21m_fn : ℕ → Bool := checkKsCover 2 250 [ksB_21m_big, ksB_21m_sm0, ksB_21m_sm1, ksB_21m_sm2, ksB_21m_sm3]
private lemma cov_21m_c0 : allTree cov_21m_fn 6 0 = true := by decide
private lemma cov_21m_c1 : allTree cov_21m_fn 6 64 = true := by decide
private lemma cov_21m_c2 : allTree cov_21m_fn 6 128 = true := by decide
private lemma cov_21m_c3 : allTree cov_21m_fn 6 192 = true := by decide
private lemma cov_21m_c4 : allTree cov_21m_fn 6 256 = true := by decide
private lemma cov_21m_c5 : allTree cov_21m_fn 6 320 = true := by decide
private lemma cov_21m_c6 : allTree cov_21m_fn 6 384 = true := by decide
private lemma cov_21m_c7 : allTree cov_21m_fn 6 448 = true := by decide

private lemma cov_21m_ok : allTree cov_21m_fn 9 0 = true := by
  have g0 := allTree_succ_intro cov_21m_c0 cov_21m_c1
  have g1 := allTree_succ_intro cov_21m_c2 cov_21m_c3
  have g2 := allTree_succ_intro cov_21m_c4 cov_21m_c5
  have g3 := allTree_succ_intro cov_21m_c6 cov_21m_c7
  exact allTree_succ_intro (allTree_succ_intro g0 g1) (allTree_succ_intro g2 g3)


private lemma dr_21m_range_empty :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 21 (-1) k → False := by
  intro k hk_lo hk_hi c
  obtain ⟨L, hL_mem, ⟨k', B⟩, hkb_mem, hfst⟩ :=
    checkKsCover_mem (sublists := [ksB_21m_big, ksB_21m_sm0, ksB_21m_sm1, ksB_21m_sm2, ksB_21m_sm3]) cov_21m_ok hk_lo hk_hi (by omega)
  dsimp at hfst; subst hfst
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL_mem
  rcases hL_mem with rfl | rfl | rfl | rfl | rfl
  · exact checkDRList_sound (a := 21) (k_hi := 250) (dOdd := 5) (dChunks := 7)
      (b := (-1)) (macT := mac_21m) (ksB := ksB_21m_big) (blocks := 32)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_21m check_mac_21m ksB_21m_big_sort ksB_21m_big_ok dr_21m_big_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 21) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := (-1)) (macT := mac_21m) (ksB := ksB_21m_sm0) (blocks := 32)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_21m check_mac_21m ksB_21m_sm0_sort ksB_21m_sm0_ok dr_21m_sm0_ok hkb_mem c
  · exact checkDRList_sound (a := 21) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := (-1)) (macT := mac_21m) (ksB := ksB_21m_sm1) (blocks := 32)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_21m check_mac_21m ksB_21m_sm1_sort ksB_21m_sm1_ok dr_21m_sm1_ok hkb_mem c
  · exact checkDRList_sound (a := 21) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := (-1)) (macT := mac_21m) (ksB := ksB_21m_sm2) (blocks := 32)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_21m check_mac_21m ksB_21m_sm2_sort ksB_21m_sm2_ok dr_21m_sm2_ok hkb_mem c
  · exact checkDRList_sound (a := 21) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := (-1)) (macT := mac_21m) (ksB := ksB_21m_sm3) (blocks := 32)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_21m check_mac_21m ksB_21m_sm3_sort ksB_21m_sm3_ok dr_21m_sm3_ok hkb_mem c

private def mac_23p (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) ((5, 12872686, 53303)) ((5, 51490744, 612985))) (cond (Nat.ble r 6) ((3, 97336, 1921)) ((2, 8464, 233)))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) ((3, 24334, 863)) ((4, 559682, 24153))) (cond (Nat.ble r 14) ((4, 1119364, 57069)) ((6, 296071778, 17403445))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) ((2, 2116, 141)) ((4, 559682, 41643))) (cond (Nat.ble r 22) ((2, 1058, 87)) ((3, 24334, 2191)))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) ((1, 92, 9)) ((3, 24334, 2571))) (cond (Nat.ble r 30) ((4, 559682, 63515)) ((4, 559682, 67879)))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) ((3, 48668, 6285)) ((4, 4477456, 612985))) (cond (Nat.ble r 38) ((2, 8464, 1225)) ((4, 1119364, 170741)))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) ((3, 48668, 7809)) ((5, 12872686, 2164605))) (cond (Nat.ble r 46) ((6, 296071778, 52103729)) ((4, 559682, 102859))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) ((4, 559682, 107261)) ((5, 12872686, 2566875))) (cond (Nat.ble r 54) ((3, 24334, 5043)) ((3, 24334, 5233)))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) ((1, 184, 41)) ((5, 12872686, 2969151))) (cond (Nat.ble r 62) ((4, 559682, 133475)) ((3, 24334, 5993))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) ((3, 97336, 24737)) ((6, 592143556, 155085217))) (cond (Nat.ble r 70) ((4, 1119364, 301933)) ((4, 559682, 155331)))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) ((1, 368, 105)) ((5, 12872686, 3773691))) (cond (Nat.ble r 78) ((4, 559682, 168455)) ((5, 12872686, 3974843))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) ((2, 1058, 335)) ((5, 12872686, 4175961))) (cond (Nat.ble r 86) ((3, 24334, 8085)) ((3, 48668, 16549)))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) ((0, 256, 89)) ((3, 48668, 17309))) (cond (Nat.ble r 94) ((3, 24334, 8845)) ((5, 12872686, 4779389)))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) ((2, 8464, 3209)) ((6, 296071778, 114551581))) (cond (Nat.ble r 102) ((4, 559682, 220927)) ((4, 559682, 225291)))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) ((2, 4232, 1737)) ((5, 25745372, 10765553))) (cond (Nat.ble r 110) ((5, 12872686, 5483551)) ((5, 12872686, 5583929))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) ((3, 24334, 10747)) ((5, 25745372, 11570093))) (cond (Nat.ble r 118) ((3, 48668, 22253)) ((1, 2944, 1369)))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) ((2, 2116, 1001)) ((3, 97336, 46785))) (cond (Nat.ble r 126) ((5, 12872686, 6288097)) ((3, 48668, 24153)))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) ((4, 1119364, 564317)) ((6, 296071778, 151560553))) (cond (Nat.ble r 134) ((4, 559682, 290887)) ((3, 24334, 12837)))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) ((2, 2116, 1133)) ((3, 194672, 105737))) (cond (Nat.ble r 142) ((5, 12872686, 7092637)) ((5, 25745372, 14386029))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) ((3, 24334, 13789)) ((3, 389344, 223641))) (cond (Nat.ble r 150) ((1, 1472, 857)) ((2, 4232, 2497)))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) ((2, 1058, 633)) ((2, 33856, 20505))) (cond (Nat.ble r 158) ((3, 48668, 29857)) ((3, 97336, 60473)))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) ((4, 559682, 352119)) ((5, 12872686, 8198675))) (cond (Nat.ble r 166) ((3, 24334, 15689)) ((5, 12872686, 8399865)))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) ((4, 559682, 369645)) ((4, 2238728, 1495817))) (cond (Nat.ble r 174) ((5, 25745372, 17403445)) ((3, 194672, 133113))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) ((3, 48668, 33661)) ((4, 2238728, 1565777))) (cond (Nat.ble r 182) ((2, 4232, 2993)) ((2, 2116, 1513)))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) ((2, 1058, 765)) ((4, 1119364, 817869))) (cond (Nat.ble r 190) ((3, 97336, 71881)) ((2, 16928, 12633))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) ((4, 559682, 422079)) ((7, 6809650894, 5188305443))) (cond (Nat.ble r 198) ((5, 12872686, 9908573)) ((3, 48668, 37841)))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) ((2, 1058, 831)) ((4, 1119364, 887829))) (cond (Nat.ble r 206) ((3, 194672, 155929)) ((4, 2238728, 1810641))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) ((1, 736, 601)) ((4, 1119364, 922809))) (cond (Nat.ble r 214) ((2, 2116, 1761)) ((4, 559682, 470155)))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) ((1, 46, 39)) ((4, 559682, 478895))) (cond (Nat.ble r 222) ((2, 16928, 14617)) ((4, 1119364, 975281)))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) ((3, 24334, 21393)) ((5, 25745372, 22833693))) (cond (Nat.ble r 230) ((3, 48668, 43545)) ((3, 97336, 87849)))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) ((3, 24334, 22155)) ((6, 296071778, 271839749))) (cond (Nat.ble r 238) ((4, 2238728, 2073025)) ((4, 1119364, 1045241))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) ((2, 4232, 3985)) ((6, 296071778, 281091959))) (cond (Nat.ble r 246) ((4, 559682, 535751)) ((2, 1058, 1021)))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) ((3, 24334, 23679)) ((4, 559682, 548855))) (cond (Nat.ble r 254) ((4, 1119364, 1106473)) ((4, 559682, 557601))))))))
private lemma check_mac_23p : checkMacTable 23 true mac_23p = true := by decide
private lemma hpow_23p : fastPowR 23 10 250 < (((2 ^ 256) ^ 2) ^ 2) ^ 2 := by decide


private def ksB_23p_big : List (ℕ × ℕ) := [(212, 2734), (233, 1453)]
private lemma ksB_23p_big_sort : strictSorted (ksB_23p_big.map Prod.fst) = true := by decide
private lemma ksB_23p_big_ok : ksB_23p_big.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 6 * 2 ^ 5)) &&
    checkBmin2048 23 true kb.2 kb.1) = true := by decide

private def chk_23p_big (j : ℕ) : Bool := checkDRChunk 23 true mac_23p ksB_23p_big 32 5 (j * 2 ^ 5)
private lemma dr_23p_big_c_0 : allTree chk_23p_big 0 0 = true := by decide
private lemma dr_23p_big_c_1 : allTree chk_23p_big 0 1 = true := by decide
private lemma dr_23p_big_c_2 : allTree chk_23p_big 0 2 = true := by decide
private lemma dr_23p_big_c_3 : allTree chk_23p_big 0 3 = true := by decide
private lemma dr_23p_big_c_4 : allTree chk_23p_big 0 4 = true := by decide
private lemma dr_23p_big_c_5 : allTree chk_23p_big 0 5 = true := by decide
private lemma dr_23p_big_c_6 : allTree chk_23p_big 0 6 = true := by decide
private lemma dr_23p_big_c_7 : allTree chk_23p_big 0 7 = true := by decide
private lemma dr_23p_big_c_8 : allTree chk_23p_big 0 8 = true := by decide
private lemma dr_23p_big_c_9 : allTree chk_23p_big 0 9 = true := by decide
private lemma dr_23p_big_c_10 : allTree chk_23p_big 0 10 = true := by decide
private lemma dr_23p_big_c_11 : allTree chk_23p_big 0 11 = true := by decide
private lemma dr_23p_big_c_12 : allTree chk_23p_big 0 12 = true := by decide
private lemma dr_23p_big_c_13 : allTree chk_23p_big 0 13 = true := by decide
private lemma dr_23p_big_c_14 : allTree chk_23p_big 0 14 = true := by decide
private lemma dr_23p_big_c_15 : allTree chk_23p_big 0 15 = true := by decide
private lemma dr_23p_big_c_16 : allTree chk_23p_big 0 16 = true := by decide
private lemma dr_23p_big_c_17 : allTree chk_23p_big 0 17 = true := by decide
private lemma dr_23p_big_c_18 : allTree chk_23p_big 0 18 = true := by decide
private lemma dr_23p_big_c_19 : allTree chk_23p_big 0 19 = true := by decide
private lemma dr_23p_big_c_20 : allTree chk_23p_big 0 20 = true := by decide
private lemma dr_23p_big_c_21 : allTree chk_23p_big 0 21 = true := by decide
private lemma dr_23p_big_c_22 : allTree chk_23p_big 0 22 = true := by decide
private lemma dr_23p_big_c_23 : allTree chk_23p_big 0 23 = true := by decide
private lemma dr_23p_big_c_24 : allTree chk_23p_big 0 24 = true := by decide
private lemma dr_23p_big_c_25 : allTree chk_23p_big 0 25 = true := by decide
private lemma dr_23p_big_c_26 : allTree chk_23p_big 0 26 = true := by decide
private lemma dr_23p_big_c_27 : allTree chk_23p_big 0 27 = true := by decide
private lemma dr_23p_big_c_28 : allTree chk_23p_big 0 28 = true := by decide
private lemma dr_23p_big_c_29 : allTree chk_23p_big 0 29 = true := by decide
private lemma dr_23p_big_c_30 : allTree chk_23p_big 0 30 = true := by decide
private lemma dr_23p_big_c_31 : allTree chk_23p_big 0 31 = true := by decide
private lemma dr_23p_big_c_32 : allTree chk_23p_big 0 32 = true := by decide
private lemma dr_23p_big_c_33 : allTree chk_23p_big 0 33 = true := by decide
private lemma dr_23p_big_c_34 : allTree chk_23p_big 0 34 = true := by decide
private lemma dr_23p_big_c_35 : allTree chk_23p_big 0 35 = true := by decide
private lemma dr_23p_big_c_36 : allTree chk_23p_big 0 36 = true := by decide
private lemma dr_23p_big_c_37 : allTree chk_23p_big 0 37 = true := by decide
private lemma dr_23p_big_c_38 : allTree chk_23p_big 0 38 = true := by decide
private lemma dr_23p_big_c_39 : allTree chk_23p_big 0 39 = true := by decide
private lemma dr_23p_big_c_40 : allTree chk_23p_big 0 40 = true := by decide
private lemma dr_23p_big_c_41 : allTree chk_23p_big 0 41 = true := by decide
private lemma dr_23p_big_c_42 : allTree chk_23p_big 0 42 = true := by decide
private lemma dr_23p_big_emp_d0_43 : allTree chk_23p_big 0 43 = true := by decide
private lemma dr_23p_big_emp_d2_44 : allTree chk_23p_big 2 44 = true := by decide
private lemma dr_23p_big_emp_d4_48 : allTree chk_23p_big 4 48 = true := by decide
private lemma dr_23p_big_chunks_ok : allTree chk_23p_big 6 0 = true := by
  have n_d1_0 : allTree chk_23p_big 1 0 = true := allTree_succ_intro dr_23p_big_c_0 dr_23p_big_c_1
  have n_d1_2 : allTree chk_23p_big 1 2 = true := allTree_succ_intro dr_23p_big_c_2 dr_23p_big_c_3
  have n_d2_0 : allTree chk_23p_big 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_23p_big 1 4 = true := allTree_succ_intro dr_23p_big_c_4 dr_23p_big_c_5
  have n_d1_6 : allTree chk_23p_big 1 6 = true := allTree_succ_intro dr_23p_big_c_6 dr_23p_big_c_7
  have n_d2_4 : allTree chk_23p_big 2 4 = true := allTree_succ_intro n_d1_4 n_d1_6
  have n_d3_0 : allTree chk_23p_big 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  have n_d1_8 : allTree chk_23p_big 1 8 = true := allTree_succ_intro dr_23p_big_c_8 dr_23p_big_c_9
  have n_d1_10 : allTree chk_23p_big 1 10 = true := allTree_succ_intro dr_23p_big_c_10 dr_23p_big_c_11
  have n_d2_8 : allTree chk_23p_big 2 8 = true := allTree_succ_intro n_d1_8 n_d1_10
  have n_d1_12 : allTree chk_23p_big 1 12 = true := allTree_succ_intro dr_23p_big_c_12 dr_23p_big_c_13
  have n_d1_14 : allTree chk_23p_big 1 14 = true := allTree_succ_intro dr_23p_big_c_14 dr_23p_big_c_15
  have n_d2_12 : allTree chk_23p_big 2 12 = true := allTree_succ_intro n_d1_12 n_d1_14
  have n_d3_8 : allTree chk_23p_big 3 8 = true := allTree_succ_intro n_d2_8 n_d2_12
  have n_d4_0 : allTree chk_23p_big 4 0 = true := allTree_succ_intro n_d3_0 n_d3_8
  have n_d1_16 : allTree chk_23p_big 1 16 = true := allTree_succ_intro dr_23p_big_c_16 dr_23p_big_c_17
  have n_d1_18 : allTree chk_23p_big 1 18 = true := allTree_succ_intro dr_23p_big_c_18 dr_23p_big_c_19
  have n_d2_16 : allTree chk_23p_big 2 16 = true := allTree_succ_intro n_d1_16 n_d1_18
  have n_d1_20 : allTree chk_23p_big 1 20 = true := allTree_succ_intro dr_23p_big_c_20 dr_23p_big_c_21
  have n_d1_22 : allTree chk_23p_big 1 22 = true := allTree_succ_intro dr_23p_big_c_22 dr_23p_big_c_23
  have n_d2_20 : allTree chk_23p_big 2 20 = true := allTree_succ_intro n_d1_20 n_d1_22
  have n_d3_16 : allTree chk_23p_big 3 16 = true := allTree_succ_intro n_d2_16 n_d2_20
  have n_d1_24 : allTree chk_23p_big 1 24 = true := allTree_succ_intro dr_23p_big_c_24 dr_23p_big_c_25
  have n_d1_26 : allTree chk_23p_big 1 26 = true := allTree_succ_intro dr_23p_big_c_26 dr_23p_big_c_27
  have n_d2_24 : allTree chk_23p_big 2 24 = true := allTree_succ_intro n_d1_24 n_d1_26
  have n_d1_28 : allTree chk_23p_big 1 28 = true := allTree_succ_intro dr_23p_big_c_28 dr_23p_big_c_29
  have n_d1_30 : allTree chk_23p_big 1 30 = true := allTree_succ_intro dr_23p_big_c_30 dr_23p_big_c_31
  have n_d2_28 : allTree chk_23p_big 2 28 = true := allTree_succ_intro n_d1_28 n_d1_30
  have n_d3_24 : allTree chk_23p_big 3 24 = true := allTree_succ_intro n_d2_24 n_d2_28
  have n_d4_16 : allTree chk_23p_big 4 16 = true := allTree_succ_intro n_d3_16 n_d3_24
  have n_d5_0 : allTree chk_23p_big 5 0 = true := allTree_succ_intro n_d4_0 n_d4_16
  have n_d1_32 : allTree chk_23p_big 1 32 = true := allTree_succ_intro dr_23p_big_c_32 dr_23p_big_c_33
  have n_d1_34 : allTree chk_23p_big 1 34 = true := allTree_succ_intro dr_23p_big_c_34 dr_23p_big_c_35
  have n_d2_32 : allTree chk_23p_big 2 32 = true := allTree_succ_intro n_d1_32 n_d1_34
  have n_d1_36 : allTree chk_23p_big 1 36 = true := allTree_succ_intro dr_23p_big_c_36 dr_23p_big_c_37
  have n_d1_38 : allTree chk_23p_big 1 38 = true := allTree_succ_intro dr_23p_big_c_38 dr_23p_big_c_39
  have n_d2_36 : allTree chk_23p_big 2 36 = true := allTree_succ_intro n_d1_36 n_d1_38
  have n_d3_32 : allTree chk_23p_big 3 32 = true := allTree_succ_intro n_d2_32 n_d2_36
  have n_d1_40 : allTree chk_23p_big 1 40 = true := allTree_succ_intro dr_23p_big_c_40 dr_23p_big_c_41
  have n_d1_42 : allTree chk_23p_big 1 42 = true := allTree_succ_intro dr_23p_big_c_42 dr_23p_big_emp_d0_43
  have n_d2_40 : allTree chk_23p_big 2 40 = true := allTree_succ_intro n_d1_40 n_d1_42
  have n_d3_40 : allTree chk_23p_big 3 40 = true := allTree_succ_intro n_d2_40 dr_23p_big_emp_d2_44
  have n_d4_32 : allTree chk_23p_big 4 32 = true := allTree_succ_intro n_d3_32 n_d3_40
  have n_d5_32 : allTree chk_23p_big 5 32 = true := allTree_succ_intro n_d4_32 dr_23p_big_emp_d4_48
  have n_d6_0 : allTree chk_23p_big 6 0 = true := allTree_succ_intro n_d5_0 n_d5_32
  exact n_d6_0

private def ksB_23p_sm0 : List (ℕ × ℕ) := [(2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 2), (8, 1), (9, 2), (10, 1), (11, 3), (12, 2), (13, 5), (14, 2), (15, 7), (16, 2), (17, 11), (18, 2), (19, 23), (20, 3), (21, 254), (22, 3), (23, 2), (24, 4), (25, 2), (26, 5), (27, 2), (28, 6), (29, 3), (30, 7), (31, 3), (32, 9), (33, 3), (34, 11), (35, 4), (36, 15), (37, 4), (38, 23), (39, 5), (40, 44), (41, 5), (42, 254), (43, 6), (44, 3), (45, 7), (46, 4), (47, 8), (48, 4), (49, 9), (50, 4), (51, 11), (52, 5), (53, 14), (54, 5), (55, 17), (56, 6), (57, 23), (58, 6), (59, 34), (60, 7), (61, 61), (62, 8), (63, 254), (64, 9), (65, 5)]
private lemma ksB_23p_sm0_sort : strictSorted (ksB_23p_sm0.map Prod.fst) = true := by decide
private lemma ksB_23p_sm0_ok : ksB_23p_sm0.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 23 true kb.2 kb.1) = true := by decide

private def chk_23p_sm0 (j : ℕ) : Bool := checkDRChunk 23 true mac_23p ksB_23p_sm0 32 5 (j * 2 ^ 5)
private lemma dr_23p_sm0_ok : allTree chk_23p_sm0 2 0 = true := by decide

private def ksB_23p_sm1 : List (ℕ × ℕ) := [(66, 10), (67, 5), (68, 11), (69, 5), (70, 13), (71, 6), (72, 15), (73, 6), (74, 19), (75, 7), (76, 23), (77, 8), (78, 31), (79, 8), (80, 44), (81, 9), (82, 76), (83, 10), (84, 254), (85, 11), (86, 6), (87, 13), (88, 6), (89, 14), (90, 7), (91, 17), (92, 7), (93, 19), (94, 8), (95, 23), (96, 9), (97, 29), (98, 9), (99, 38), (100, 10), (101, 53), (102, 11), (103, 89), (104, 12), (105, 254), (106, 14), (107, 7), (108, 15), (109, 8), (110, 17), (111, 8), (112, 20), (113, 9), (114, 23), (115, 10), (116, 28), (117, 10), (118, 34), (119, 11), (120, 44), (121, 12), (122, 61), (123, 13), (124, 100), (125, 15), (126, 254), (127, 16), (128, 9), (129, 18)]
private lemma ksB_23p_sm1_sort : strictSorted (ksB_23p_sm1.map Prod.fst) = true := by decide
private lemma ksB_23p_sm1_ok : ksB_23p_sm1.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 23 true kb.2 kb.1) = true := by decide

private def chk_23p_sm1 (j : ℕ) : Bool := checkDRChunk 23 true mac_23p ksB_23p_sm1 32 5 (j * 2 ^ 5)
private lemma dr_23p_sm1_ok : allTree chk_23p_sm1 2 0 = true := by decide

private def ksB_23p_sm2 : List (ℕ × ℕ) := [(130, 9), (131, 20), (132, 10), (133, 23), (134, 10), (135, 27), (136, 11), (137, 32), (138, 12), (139, 39), (140, 13), (141, 50), (142, 14), (143, 69), (144, 15), (145, 109), (146, 17), (147, 254), (148, 19), (149, 10), (150, 21), (151, 11), (152, 23), (153, 11), (154, 26), (155, 12), (156, 31), (157, 13), (158, 36), (159, 14), (160, 44), (161, 15), (162, 56), (163, 16), (164, 76), (165, 17), (166, 118), (167, 19), (168, 254), (169, 21), (170, 11), (171, 23), (172, 12), (173, 26), (174, 13), (175, 30), (176, 13), (177, 34), (178, 14), (179, 40), (180, 15), (181, 49), (182, 17), (183, 61), (184, 18), (185, 83), (186, 19), (187, 125), (188, 21), (189, 254), (190, 23), (191, 12), (192, 26), (193, 13)]
private lemma ksB_23p_sm2_sort : strictSorted (ksB_23p_sm2.map Prod.fst) = true := by decide
private lemma ksB_23p_sm2_ok : ksB_23p_sm2.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 23 true kb.2 kb.1) = true := by decide

private def chk_23p_sm2 (j : ℕ) : Bool := checkDRChunk 23 true mac_23p ksB_23p_sm2 32 5 (j * 2 ^ 5)
private lemma dr_23p_sm2_ok : allTree chk_23p_sm2 2 0 = true := by decide

private def ksB_23p_sm3 : List (ℕ × ℕ) := [(194, 29), (195, 14), (196, 33), (197, 15), (198, 38), (199, 16), (200, 44), (201, 17), (202, 53), (203, 18), (204, 67), (205, 20), (206, 89), (207, 21), (208, 132), (209, 23), (210, 254), (211, 26), (213, 28), (214, 14), (215, 32), (216, 15), (217, 36), (218, 16), (219, 41), (220, 17), (221, 48), (222, 19), (223, 57), (224, 20), (225, 72), (226, 21), (227, 95), (228, 23), (229, 138), (230, 25), (231, 254), (232, 28), (234, 31), (235, 16), (236, 34), (237, 17), (238, 39), (239, 18), (240, 44), (241, 19), (242, 51), (243, 20), (244, 61), (245, 22), (246, 76), (247, 23), (248, 100), (249, 25), (250, 144)]
private lemma ksB_23p_sm3_sort : strictSorted (ksB_23p_sm3.map Prod.fst) = true := by decide
private lemma ksB_23p_sm3_ok : ksB_23p_sm3.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 23 true kb.2 kb.1) = true := by decide

private def chk_23p_sm3 (j : ℕ) : Bool := checkDRChunk 23 true mac_23p ksB_23p_sm3 32 5 (j * 2 ^ 5)
private lemma dr_23p_sm3_ok : allTree chk_23p_sm3 2 0 = true := by decide
private def cov_23p_fn : ℕ → Bool := checkKsCover 2 250 [ksB_23p_big, ksB_23p_sm0, ksB_23p_sm1, ksB_23p_sm2, ksB_23p_sm3]
private lemma cov_23p_c0 : allTree cov_23p_fn 6 0 = true := by decide
private lemma cov_23p_c1 : allTree cov_23p_fn 6 64 = true := by decide
private lemma cov_23p_c2 : allTree cov_23p_fn 6 128 = true := by decide
private lemma cov_23p_c3 : allTree cov_23p_fn 6 192 = true := by decide
private lemma cov_23p_c4 : allTree cov_23p_fn 6 256 = true := by decide
private lemma cov_23p_c5 : allTree cov_23p_fn 6 320 = true := by decide
private lemma cov_23p_c6 : allTree cov_23p_fn 6 384 = true := by decide
private lemma cov_23p_c7 : allTree cov_23p_fn 6 448 = true := by decide

private lemma cov_23p_ok : allTree cov_23p_fn 9 0 = true := by
  have g0 := allTree_succ_intro cov_23p_c0 cov_23p_c1
  have g1 := allTree_succ_intro cov_23p_c2 cov_23p_c3
  have g2 := allTree_succ_intro cov_23p_c4 cov_23p_c5
  have g3 := allTree_succ_intro cov_23p_c6 cov_23p_c7
  exact allTree_succ_intro (allTree_succ_intro g0 g1) (allTree_succ_intro g2 g3)


private lemma dr_23p_range_empty :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 23 1 k → False := by
  intro k hk_lo hk_hi c
  obtain ⟨L, hL_mem, ⟨k', B⟩, hkb_mem, hfst⟩ :=
    checkKsCover_mem (sublists := [ksB_23p_big, ksB_23p_sm0, ksB_23p_sm1, ksB_23p_sm2, ksB_23p_sm3]) cov_23p_ok hk_lo hk_hi (by omega)
  dsimp at hfst; subst hfst
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL_mem
  rcases hL_mem with rfl | rfl | rfl | rfl | rfl
  · exact checkDRList_sound (a := 23) (k_hi := 250) (dOdd := 5) (dChunks := 6)
      (b := 1) (macT := mac_23p) (ksB := ksB_23p_big) (blocks := 32)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_23p check_mac_23p ksB_23p_big_sort ksB_23p_big_ok dr_23p_big_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 23) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := 1) (macT := mac_23p) (ksB := ksB_23p_sm0) (blocks := 32)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_23p check_mac_23p ksB_23p_sm0_sort ksB_23p_sm0_ok dr_23p_sm0_ok hkb_mem c
  · exact checkDRList_sound (a := 23) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := 1) (macT := mac_23p) (ksB := ksB_23p_sm1) (blocks := 32)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_23p check_mac_23p ksB_23p_sm1_sort ksB_23p_sm1_ok dr_23p_sm1_ok hkb_mem c
  · exact checkDRList_sound (a := 23) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := 1) (macT := mac_23p) (ksB := ksB_23p_sm2) (blocks := 32)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_23p check_mac_23p ksB_23p_sm2_sort ksB_23p_sm2_ok dr_23p_sm2_ok hkb_mem c
  · exact checkDRList_sound (a := 23) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := 1) (macT := mac_23p) (ksB := ksB_23p_sm3) (blocks := 32)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_23p check_mac_23p ksB_23p_sm3_sort ksB_23p_sm3_ok dr_23p_sm3_ok hkb_mem c

private def mac_23m (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) ((4, 559682, 2081)) ((4, 1119364, 12891))) (cond (Nat.ble r 6) ((4, 559682, 10827)) ((3, 24334, 655)))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) ((2, 1058, 37)) ((4, 559682, 23931))) (cond (Nat.ble r 14) ((6, 296071778, 14979819)) ((2, 4232, 247))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) ((4, 1119364, 74123)) ((4, 2238728, 165703))) (cond (Nat.ble r 22) ((6, 296071778, 24232029)) ((3, 24334, 2179)))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) ((3, 97336, 9487)) ((3, 48668, 5123))) (cond (Nat.ble r 30) ((5, 25745372, 2911679)) ((3, 24334, 2941)))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) ((4, 1119364, 144083)) ((2, 16928, 2311))) (cond (Nat.ble r 38) ((4, 559682, 80787)) ((1, 46, 7)))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) ((4, 559682, 89527)) ((2, 2116, 355))) (cond (Nat.ble r 46) ((4, 1119364, 196555)) ((1, 736, 135))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) ((4, 2238728, 428087)) ((3, 194672, 38743))) (cond (Nat.ble r 54) ((4, 1119364, 231535)) ((2, 1058, 227)))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) ((3, 48668, 10827)) ((5, 12872686, 2964113))) (cond (Nat.ble r 62) ((7, 6809650894, 1621345451)) ((4, 559682, 137603))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) ((2, 16928, 4295)) ((3, 97336, 25455))) (cond (Nat.ble r 70) ((4, 1119364, 301495)) ((2, 1058, 293)))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) ((2, 2116, 603)) ((2, 4232, 1239))) (cond (Nat.ble r 78) ((4, 2238728, 672951)) ((3, 48668, 15007))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) ((3, 194672, 61559)) ((5, 25745372, 8341927))) (cond (Nat.ble r 86) ((4, 2238728, 742911)) ((4, 559682, 190037)))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) ((5, 12872686, 4472821)) ((3, 24334, 8645))) (cond (Nat.ble r 94) ((5, 12872686, 4674011)) ((4, 559682, 207563)))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) ((3, 97336, 36863)) ((3, 48668, 18811))) (cond (Nat.ble r 102) ((2, 33856, 13351)) ((2, 1058, 425)))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) ((2, 4232, 1735)) ((1, 1472, 615))) (cond (Nat.ble r 110) ((3, 389344, 165703)) ((3, 24334, 10545))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) ((5, 25745372, 11359343)) ((5, 12872686, 5780049))) (cond (Nat.ble r 118) ((3, 194672, 88935)) ((2, 2116, 983)))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) ((3, 24334, 11497)) ((4, 559682, 268795))) (cond (Nat.ble r 126) ((6, 296071778, 144511225)) ((4, 1119364, 555047)))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) ((3, 48668, 24515)) ((5, 12872686, 6584589))) (cond (Nat.ble r 134) ((3, 97336, 50551)) ((2, 2116, 1115)))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) ((1, 2944, 1575)) ((3, 48668, 26415))) (cond (Nat.ble r 142) ((5, 25745372, 14175279)) ((3, 24334, 13587))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) ((5, 12872686, 7288757)) ((5, 12872686, 7389135))) (cond (Nat.ble r 150) ((5, 25745372, 14979819)) ((2, 4232, 2495)))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) ((4, 559682, 334391)) ((4, 559682, 338755))) (cond (Nat.ble r 158) ((6, 296071778, 181520197)) ((2, 8464, 5255)))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) ((5, 12872686, 8093297)) ((3, 24334, 15489))) (cond (Nat.ble r 166) ((3, 48668, 31359)) ((0, 256, 167)))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) ((3, 48668, 32119)) ((3, 24334, 16249))) (cond (Nat.ble r 174) ((5, 12872686, 8696725)) ((2, 1058, 723))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) ((5, 12872686, 8897843)) ((4, 559682, 391227))) (cond (Nat.ble r 182) ((5, 12872686, 9098995)) ((1, 368, 263)))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) ((4, 559682, 404351)) ((4, 1119364, 817431))) (cond (Nat.ble r 190) ((6, 592143556, 437058339)) ((3, 97336, 72599))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) ((3, 24334, 18341)) ((4, 559682, 426207))) (cond (Nat.ble r 198) ((5, 12872686, 9903535)) ((1, 184, 143)))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) ((3, 24334, 19101)) ((3, 24334, 19291))) (cond (Nat.ble r 206) ((5, 12872686, 10305811)) ((4, 559682, 452421))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) ((4, 559682, 456823)) ((6, 296071778, 243968049))) (cond (Nat.ble r 214) ((5, 12872686, 10708081)) ((3, 48668, 40859)))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) ((4, 1119364, 948623)) ((2, 8464, 7239))) (cond (Nat.ble r 222) ((4, 4477456, 3864471)) ((3, 48668, 42383)))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) ((4, 559682, 491803)) ((4, 559682, 496167))) (cond (Nat.ble r 230) ((3, 24334, 21763)) ((1, 92, 83)))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) ((3, 24334, 22143)) ((2, 1058, 971))) (cond (Nat.ble r 238) ((4, 559682, 518039)) ((2, 2116, 1975))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) ((6, 296071778, 278668333)) ((4, 1119364, 1062295))) (cond (Nat.ble r 246) ((4, 559682, 535529)) ((3, 24334, 23471)))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) ((2, 8464, 8231)) ((3, 97336, 95415))) (cond (Nat.ble r 254) ((5, 51490744, 50877759)) ((5, 12872686, 12819383))))))))
private lemma check_mac_23m : checkMacTable 23 false mac_23m = true := by decide
private lemma hpow_23m : fastPowR 23 10 250 < (((2 ^ 256) ^ 2) ^ 2) ^ 2 := by decide


private def ksB_23m_big : List (ℕ × ℕ) := [(149, 871), (170, 1928), (191, 35913)]
private lemma ksB_23m_big_sort : strictSorted (ksB_23m_big.map Prod.fst) = true := by decide
private lemma ksB_23m_big_ok : ksB_23m_big.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 10 * 2 ^ 5)) &&
    checkBmin2048 23 false kb.2 kb.1) = true := by decide

private def chk_23m_big (j : ℕ) : Bool := checkDRChunk 23 false mac_23m ksB_23m_big 32 5 (j * 2 ^ 5)
private lemma dr_23m_big_c_0 : allTree chk_23m_big 0 0 = true := by decide
private lemma dr_23m_big_c_1 : allTree chk_23m_big 0 1 = true := by decide
private lemma dr_23m_big_c_2 : allTree chk_23m_big 0 2 = true := by decide
private lemma dr_23m_big_c_3 : allTree chk_23m_big 0 3 = true := by decide
private lemma dr_23m_big_c_4 : allTree chk_23m_big 0 4 = true := by decide
private lemma dr_23m_big_c_5 : allTree chk_23m_big 0 5 = true := by decide
private lemma dr_23m_big_c_6 : allTree chk_23m_big 0 6 = true := by decide
private lemma dr_23m_big_c_7 : allTree chk_23m_big 0 7 = true := by decide
private lemma dr_23m_big_c_8 : allTree chk_23m_big 0 8 = true := by decide
private lemma dr_23m_big_c_9 : allTree chk_23m_big 0 9 = true := by decide
private lemma dr_23m_big_c_10 : allTree chk_23m_big 0 10 = true := by decide
private lemma dr_23m_big_c_11 : allTree chk_23m_big 0 11 = true := by decide
private lemma dr_23m_big_c_12 : allTree chk_23m_big 0 12 = true := by decide
private lemma dr_23m_big_c_13 : allTree chk_23m_big 0 13 = true := by decide
private lemma dr_23m_big_c_14 : allTree chk_23m_big 0 14 = true := by decide
private lemma dr_23m_big_c_15 : allTree chk_23m_big 0 15 = true := by decide
private lemma dr_23m_big_c_16 : allTree chk_23m_big 0 16 = true := by decide
private lemma dr_23m_big_c_17 : allTree chk_23m_big 0 17 = true := by decide
private lemma dr_23m_big_c_18 : allTree chk_23m_big 0 18 = true := by decide
private lemma dr_23m_big_c_19 : allTree chk_23m_big 0 19 = true := by decide
private lemma dr_23m_big_c_20 : allTree chk_23m_big 0 20 = true := by decide
private lemma dr_23m_big_c_21 : allTree chk_23m_big 0 21 = true := by decide
private lemma dr_23m_big_c_22 : allTree chk_23m_big 0 22 = true := by decide
private lemma dr_23m_big_c_23 : allTree chk_23m_big 0 23 = true := by decide
private lemma dr_23m_big_c_24 : allTree chk_23m_big 0 24 = true := by decide
private lemma dr_23m_big_c_25 : allTree chk_23m_big 0 25 = true := by decide
private lemma dr_23m_big_c_26 : allTree chk_23m_big 0 26 = true := by decide
private lemma dr_23m_big_c_27 : allTree chk_23m_big 0 27 = true := by decide
private lemma dr_23m_big_c_28 : allTree chk_23m_big 0 28 = true := by decide
private lemma dr_23m_big_c_29 : allTree chk_23m_big 0 29 = true := by decide
private lemma dr_23m_big_c_30 : allTree chk_23m_big 0 30 = true := by decide
private lemma dr_23m_big_c_31 : allTree chk_23m_big 0 31 = true := by decide
private lemma dr_23m_big_c_32 : allTree chk_23m_big 0 32 = true := by decide
private lemma dr_23m_big_c_33 : allTree chk_23m_big 0 33 = true := by decide
private lemma dr_23m_big_c_34 : allTree chk_23m_big 0 34 = true := by decide
private lemma dr_23m_big_c_35 : allTree chk_23m_big 0 35 = true := by decide
private lemma dr_23m_big_c_36 : allTree chk_23m_big 0 36 = true := by decide
private lemma dr_23m_big_c_37 : allTree chk_23m_big 0 37 = true := by decide
private lemma dr_23m_big_c_38 : allTree chk_23m_big 0 38 = true := by decide
private lemma dr_23m_big_c_39 : allTree chk_23m_big 0 39 = true := by decide
private lemma dr_23m_big_c_40 : allTree chk_23m_big 0 40 = true := by decide
private lemma dr_23m_big_c_41 : allTree chk_23m_big 0 41 = true := by decide
private lemma dr_23m_big_c_42 : allTree chk_23m_big 0 42 = true := by decide
private lemma dr_23m_big_c_43 : allTree chk_23m_big 0 43 = true := by decide
private lemma dr_23m_big_c_44 : allTree chk_23m_big 0 44 = true := by decide
private lemma dr_23m_big_c_45 : allTree chk_23m_big 0 45 = true := by decide
private lemma dr_23m_big_c_46 : allTree chk_23m_big 0 46 = true := by decide
private lemma dr_23m_big_c_47 : allTree chk_23m_big 0 47 = true := by decide
private lemma dr_23m_big_c_48 : allTree chk_23m_big 0 48 = true := by decide
private lemma dr_23m_big_c_49 : allTree chk_23m_big 0 49 = true := by decide
private lemma dr_23m_big_c_50 : allTree chk_23m_big 0 50 = true := by decide
private lemma dr_23m_big_c_51 : allTree chk_23m_big 0 51 = true := by decide
private lemma dr_23m_big_c_52 : allTree chk_23m_big 0 52 = true := by decide
private lemma dr_23m_big_c_53 : allTree chk_23m_big 0 53 = true := by decide
private lemma dr_23m_big_c_54 : allTree chk_23m_big 0 54 = true := by decide
private lemma dr_23m_big_c_55 : allTree chk_23m_big 0 55 = true := by decide
private lemma dr_23m_big_c_56 : allTree chk_23m_big 0 56 = true := by decide
private lemma dr_23m_big_c_57 : allTree chk_23m_big 0 57 = true := by decide
private lemma dr_23m_big_c_58 : allTree chk_23m_big 0 58 = true := by decide
private lemma dr_23m_big_c_59 : allTree chk_23m_big 0 59 = true := by decide
private lemma dr_23m_big_c_60 : allTree chk_23m_big 0 60 = true := by decide
private lemma dr_23m_big_c_61 : allTree chk_23m_big 0 61 = true := by decide
private lemma dr_23m_big_c_62 : allTree chk_23m_big 0 62 = true := by decide
private lemma dr_23m_big_c_63 : allTree chk_23m_big 0 63 = true := by decide
private lemma dr_23m_big_c_64 : allTree chk_23m_big 0 64 = true := by decide
private lemma dr_23m_big_c_65 : allTree chk_23m_big 0 65 = true := by decide
private lemma dr_23m_big_c_66 : allTree chk_23m_big 0 66 = true := by decide
private lemma dr_23m_big_c_67 : allTree chk_23m_big 0 67 = true := by decide
private lemma dr_23m_big_c_68 : allTree chk_23m_big 0 68 = true := by decide
private lemma dr_23m_big_c_69 : allTree chk_23m_big 0 69 = true := by decide
private lemma dr_23m_big_c_70 : allTree chk_23m_big 0 70 = true := by decide
private lemma dr_23m_big_c_71 : allTree chk_23m_big 0 71 = true := by decide
private lemma dr_23m_big_c_72 : allTree chk_23m_big 0 72 = true := by decide
private lemma dr_23m_big_c_73 : allTree chk_23m_big 0 73 = true := by decide
private lemma dr_23m_big_c_74 : allTree chk_23m_big 0 74 = true := by decide
private lemma dr_23m_big_c_75 : allTree chk_23m_big 0 75 = true := by decide
private lemma dr_23m_big_c_76 : allTree chk_23m_big 0 76 = true := by decide
private lemma dr_23m_big_c_77 : allTree chk_23m_big 0 77 = true := by decide
private lemma dr_23m_big_c_78 : allTree chk_23m_big 0 78 = true := by decide
private lemma dr_23m_big_c_79 : allTree chk_23m_big 0 79 = true := by decide
private lemma dr_23m_big_c_80 : allTree chk_23m_big 0 80 = true := by decide
private lemma dr_23m_big_c_81 : allTree chk_23m_big 0 81 = true := by decide
private lemma dr_23m_big_c_82 : allTree chk_23m_big 0 82 = true := by decide
private lemma dr_23m_big_c_83 : allTree chk_23m_big 0 83 = true := by decide
private lemma dr_23m_big_c_84 : allTree chk_23m_big 0 84 = true := by decide
private lemma dr_23m_big_c_85 : allTree chk_23m_big 0 85 = true := by decide
private lemma dr_23m_big_c_86 : allTree chk_23m_big 0 86 = true := by decide
private lemma dr_23m_big_c_87 : allTree chk_23m_big 0 87 = true := by decide
private lemma dr_23m_big_c_88 : allTree chk_23m_big 0 88 = true := by decide
private lemma dr_23m_big_c_89 : allTree chk_23m_big 0 89 = true := by decide
private lemma dr_23m_big_c_90 : allTree chk_23m_big 0 90 = true := by decide
private lemma dr_23m_big_c_91 : allTree chk_23m_big 0 91 = true := by decide
private lemma dr_23m_big_c_92 : allTree chk_23m_big 0 92 = true := by decide
private lemma dr_23m_big_c_93 : allTree chk_23m_big 0 93 = true := by decide
private lemma dr_23m_big_c_94 : allTree chk_23m_big 0 94 = true := by decide
private lemma dr_23m_big_c_95 : allTree chk_23m_big 0 95 = true := by decide
private lemma dr_23m_big_c_96 : allTree chk_23m_big 0 96 = true := by decide
private lemma dr_23m_big_c_97 : allTree chk_23m_big 0 97 = true := by decide
private lemma dr_23m_big_c_98 : allTree chk_23m_big 0 98 = true := by decide
private lemma dr_23m_big_c_99 : allTree chk_23m_big 0 99 = true := by decide
private lemma dr_23m_big_c_100 : allTree chk_23m_big 0 100 = true := by decide
private lemma dr_23m_big_c_101 : allTree chk_23m_big 0 101 = true := by decide
private lemma dr_23m_big_c_102 : allTree chk_23m_big 0 102 = true := by decide
private lemma dr_23m_big_c_103 : allTree chk_23m_big 0 103 = true := by decide
private lemma dr_23m_big_c_104 : allTree chk_23m_big 0 104 = true := by decide
private lemma dr_23m_big_c_105 : allTree chk_23m_big 0 105 = true := by decide
private lemma dr_23m_big_c_106 : allTree chk_23m_big 0 106 = true := by decide
private lemma dr_23m_big_c_107 : allTree chk_23m_big 0 107 = true := by decide
private lemma dr_23m_big_c_108 : allTree chk_23m_big 0 108 = true := by decide
private lemma dr_23m_big_c_109 : allTree chk_23m_big 0 109 = true := by decide
private lemma dr_23m_big_c_110 : allTree chk_23m_big 0 110 = true := by decide
private lemma dr_23m_big_c_111 : allTree chk_23m_big 0 111 = true := by decide
private lemma dr_23m_big_c_112 : allTree chk_23m_big 0 112 = true := by decide
private lemma dr_23m_big_c_113 : allTree chk_23m_big 0 113 = true := by decide
private lemma dr_23m_big_c_114 : allTree chk_23m_big 0 114 = true := by decide
private lemma dr_23m_big_c_115 : allTree chk_23m_big 0 115 = true := by decide
private lemma dr_23m_big_c_116 : allTree chk_23m_big 0 116 = true := by decide
private lemma dr_23m_big_c_117 : allTree chk_23m_big 0 117 = true := by decide
private lemma dr_23m_big_c_118 : allTree chk_23m_big 0 118 = true := by decide
private lemma dr_23m_big_c_119 : allTree chk_23m_big 0 119 = true := by decide
private lemma dr_23m_big_c_120 : allTree chk_23m_big 0 120 = true := by decide
private lemma dr_23m_big_c_121 : allTree chk_23m_big 0 121 = true := by decide
private lemma dr_23m_big_c_122 : allTree chk_23m_big 0 122 = true := by decide
private lemma dr_23m_big_c_123 : allTree chk_23m_big 0 123 = true := by decide
private lemma dr_23m_big_c_124 : allTree chk_23m_big 0 124 = true := by decide
private lemma dr_23m_big_c_125 : allTree chk_23m_big 0 125 = true := by decide
private lemma dr_23m_big_c_126 : allTree chk_23m_big 0 126 = true := by decide
private lemma dr_23m_big_c_127 : allTree chk_23m_big 0 127 = true := by decide
private lemma dr_23m_big_c_128 : allTree chk_23m_big 0 128 = true := by decide
private lemma dr_23m_big_c_129 : allTree chk_23m_big 0 129 = true := by decide
private lemma dr_23m_big_c_130 : allTree chk_23m_big 0 130 = true := by decide
private lemma dr_23m_big_c_131 : allTree chk_23m_big 0 131 = true := by decide
private lemma dr_23m_big_c_132 : allTree chk_23m_big 0 132 = true := by decide
private lemma dr_23m_big_c_133 : allTree chk_23m_big 0 133 = true := by decide
private lemma dr_23m_big_c_134 : allTree chk_23m_big 0 134 = true := by decide
private lemma dr_23m_big_c_135 : allTree chk_23m_big 0 135 = true := by decide
private lemma dr_23m_big_c_136 : allTree chk_23m_big 0 136 = true := by decide
private lemma dr_23m_big_c_137 : allTree chk_23m_big 0 137 = true := by decide
private lemma dr_23m_big_c_138 : allTree chk_23m_big 0 138 = true := by decide
private lemma dr_23m_big_c_139 : allTree chk_23m_big 0 139 = true := by decide
private lemma dr_23m_big_c_140 : allTree chk_23m_big 0 140 = true := by decide
private lemma dr_23m_big_c_141 : allTree chk_23m_big 0 141 = true := by decide
private lemma dr_23m_big_c_142 : allTree chk_23m_big 0 142 = true := by decide
private lemma dr_23m_big_c_143 : allTree chk_23m_big 0 143 = true := by decide
private lemma dr_23m_big_c_144 : allTree chk_23m_big 0 144 = true := by decide
private lemma dr_23m_big_c_145 : allTree chk_23m_big 0 145 = true := by decide
private lemma dr_23m_big_c_146 : allTree chk_23m_big 0 146 = true := by decide
private lemma dr_23m_big_c_147 : allTree chk_23m_big 0 147 = true := by decide
private lemma dr_23m_big_c_148 : allTree chk_23m_big 0 148 = true := by decide
private lemma dr_23m_big_c_149 : allTree chk_23m_big 0 149 = true := by decide
private lemma dr_23m_big_c_150 : allTree chk_23m_big 0 150 = true := by decide
private lemma dr_23m_big_c_151 : allTree chk_23m_big 0 151 = true := by decide
private lemma dr_23m_big_c_152 : allTree chk_23m_big 0 152 = true := by decide
private lemma dr_23m_big_c_153 : allTree chk_23m_big 0 153 = true := by decide
private lemma dr_23m_big_c_154 : allTree chk_23m_big 0 154 = true := by decide
private lemma dr_23m_big_c_155 : allTree chk_23m_big 0 155 = true := by decide
private lemma dr_23m_big_c_156 : allTree chk_23m_big 0 156 = true := by decide
private lemma dr_23m_big_c_157 : allTree chk_23m_big 0 157 = true := by decide
private lemma dr_23m_big_c_158 : allTree chk_23m_big 0 158 = true := by decide
private lemma dr_23m_big_c_159 : allTree chk_23m_big 0 159 = true := by decide
private lemma dr_23m_big_c_160 : allTree chk_23m_big 0 160 = true := by decide
private lemma dr_23m_big_c_161 : allTree chk_23m_big 0 161 = true := by decide
private lemma dr_23m_big_c_162 : allTree chk_23m_big 0 162 = true := by decide
private lemma dr_23m_big_c_163 : allTree chk_23m_big 0 163 = true := by decide
private lemma dr_23m_big_c_164 : allTree chk_23m_big 0 164 = true := by decide
private lemma dr_23m_big_c_165 : allTree chk_23m_big 0 165 = true := by decide
private lemma dr_23m_big_c_166 : allTree chk_23m_big 0 166 = true := by decide
private lemma dr_23m_big_c_167 : allTree chk_23m_big 0 167 = true := by decide
private lemma dr_23m_big_c_168 : allTree chk_23m_big 0 168 = true := by decide
private lemma dr_23m_big_c_169 : allTree chk_23m_big 0 169 = true := by decide
private lemma dr_23m_big_c_170 : allTree chk_23m_big 0 170 = true := by decide
private lemma dr_23m_big_c_171 : allTree chk_23m_big 0 171 = true := by decide
private lemma dr_23m_big_c_172 : allTree chk_23m_big 0 172 = true := by decide
private lemma dr_23m_big_c_173 : allTree chk_23m_big 0 173 = true := by decide
private lemma dr_23m_big_c_174 : allTree chk_23m_big 0 174 = true := by decide
private lemma dr_23m_big_c_175 : allTree chk_23m_big 0 175 = true := by decide
private lemma dr_23m_big_c_176 : allTree chk_23m_big 0 176 = true := by decide
private lemma dr_23m_big_c_177 : allTree chk_23m_big 0 177 = true := by decide
private lemma dr_23m_big_c_178 : allTree chk_23m_big 0 178 = true := by decide
private lemma dr_23m_big_c_179 : allTree chk_23m_big 0 179 = true := by decide
private lemma dr_23m_big_c_180 : allTree chk_23m_big 0 180 = true := by decide
private lemma dr_23m_big_c_181 : allTree chk_23m_big 0 181 = true := by decide
private lemma dr_23m_big_c_182 : allTree chk_23m_big 0 182 = true := by decide
private lemma dr_23m_big_c_183 : allTree chk_23m_big 0 183 = true := by decide
private lemma dr_23m_big_c_184 : allTree chk_23m_big 0 184 = true := by decide
private lemma dr_23m_big_c_185 : allTree chk_23m_big 0 185 = true := by decide
private lemma dr_23m_big_c_186 : allTree chk_23m_big 0 186 = true := by decide
private lemma dr_23m_big_c_187 : allTree chk_23m_big 0 187 = true := by decide
private lemma dr_23m_big_c_188 : allTree chk_23m_big 0 188 = true := by decide
private lemma dr_23m_big_c_189 : allTree chk_23m_big 0 189 = true := by decide
private lemma dr_23m_big_c_190 : allTree chk_23m_big 0 190 = true := by decide
private lemma dr_23m_big_c_191 : allTree chk_23m_big 0 191 = true := by decide
private lemma dr_23m_big_c_192 : allTree chk_23m_big 0 192 = true := by decide
private lemma dr_23m_big_c_193 : allTree chk_23m_big 0 193 = true := by decide
private lemma dr_23m_big_c_194 : allTree chk_23m_big 0 194 = true := by decide
private lemma dr_23m_big_c_195 : allTree chk_23m_big 0 195 = true := by decide
private lemma dr_23m_big_c_196 : allTree chk_23m_big 0 196 = true := by decide
private lemma dr_23m_big_c_197 : allTree chk_23m_big 0 197 = true := by decide
private lemma dr_23m_big_c_198 : allTree chk_23m_big 0 198 = true := by decide
private lemma dr_23m_big_c_199 : allTree chk_23m_big 0 199 = true := by decide
private lemma dr_23m_big_c_200 : allTree chk_23m_big 0 200 = true := by decide
private lemma dr_23m_big_c_201 : allTree chk_23m_big 0 201 = true := by decide
private lemma dr_23m_big_c_202 : allTree chk_23m_big 0 202 = true := by decide
private lemma dr_23m_big_c_203 : allTree chk_23m_big 0 203 = true := by decide
private lemma dr_23m_big_c_204 : allTree chk_23m_big 0 204 = true := by decide
private lemma dr_23m_big_c_205 : allTree chk_23m_big 0 205 = true := by decide
private lemma dr_23m_big_c_206 : allTree chk_23m_big 0 206 = true := by decide
private lemma dr_23m_big_c_207 : allTree chk_23m_big 0 207 = true := by decide
private lemma dr_23m_big_c_208 : allTree chk_23m_big 0 208 = true := by decide
private lemma dr_23m_big_c_209 : allTree chk_23m_big 0 209 = true := by decide
private lemma dr_23m_big_c_210 : allTree chk_23m_big 0 210 = true := by decide
private lemma dr_23m_big_c_211 : allTree chk_23m_big 0 211 = true := by decide
private lemma dr_23m_big_c_212 : allTree chk_23m_big 0 212 = true := by decide
private lemma dr_23m_big_c_213 : allTree chk_23m_big 0 213 = true := by decide
private lemma dr_23m_big_c_214 : allTree chk_23m_big 0 214 = true := by decide
private lemma dr_23m_big_c_215 : allTree chk_23m_big 0 215 = true := by decide
private lemma dr_23m_big_c_216 : allTree chk_23m_big 0 216 = true := by decide
private lemma dr_23m_big_c_217 : allTree chk_23m_big 0 217 = true := by decide
private lemma dr_23m_big_c_218 : allTree chk_23m_big 0 218 = true := by decide
private lemma dr_23m_big_c_219 : allTree chk_23m_big 0 219 = true := by decide
private lemma dr_23m_big_c_220 : allTree chk_23m_big 0 220 = true := by decide
private lemma dr_23m_big_c_221 : allTree chk_23m_big 0 221 = true := by decide
private lemma dr_23m_big_c_222 : allTree chk_23m_big 0 222 = true := by decide
private lemma dr_23m_big_c_223 : allTree chk_23m_big 0 223 = true := by decide
private lemma dr_23m_big_c_224 : allTree chk_23m_big 0 224 = true := by decide
private lemma dr_23m_big_c_225 : allTree chk_23m_big 0 225 = true := by decide
private lemma dr_23m_big_c_226 : allTree chk_23m_big 0 226 = true := by decide
private lemma dr_23m_big_c_227 : allTree chk_23m_big 0 227 = true := by decide
private lemma dr_23m_big_c_228 : allTree chk_23m_big 0 228 = true := by decide
private lemma dr_23m_big_c_229 : allTree chk_23m_big 0 229 = true := by decide
private lemma dr_23m_big_c_230 : allTree chk_23m_big 0 230 = true := by decide
private lemma dr_23m_big_c_231 : allTree chk_23m_big 0 231 = true := by decide
private lemma dr_23m_big_c_232 : allTree chk_23m_big 0 232 = true := by decide
private lemma dr_23m_big_c_233 : allTree chk_23m_big 0 233 = true := by decide
private lemma dr_23m_big_c_234 : allTree chk_23m_big 0 234 = true := by decide
private lemma dr_23m_big_c_235 : allTree chk_23m_big 0 235 = true := by decide
private lemma dr_23m_big_c_236 : allTree chk_23m_big 0 236 = true := by decide
private lemma dr_23m_big_c_237 : allTree chk_23m_big 0 237 = true := by decide
private lemma dr_23m_big_c_238 : allTree chk_23m_big 0 238 = true := by decide
private lemma dr_23m_big_c_239 : allTree chk_23m_big 0 239 = true := by decide
private lemma dr_23m_big_c_240 : allTree chk_23m_big 0 240 = true := by decide
private lemma dr_23m_big_c_241 : allTree chk_23m_big 0 241 = true := by decide
private lemma dr_23m_big_c_242 : allTree chk_23m_big 0 242 = true := by decide
private lemma dr_23m_big_c_243 : allTree chk_23m_big 0 243 = true := by decide
private lemma dr_23m_big_c_244 : allTree chk_23m_big 0 244 = true := by decide
private lemma dr_23m_big_c_245 : allTree chk_23m_big 0 245 = true := by decide
private lemma dr_23m_big_c_246 : allTree chk_23m_big 0 246 = true := by decide
private lemma dr_23m_big_c_247 : allTree chk_23m_big 0 247 = true := by decide
private lemma dr_23m_big_c_248 : allTree chk_23m_big 0 248 = true := by decide
private lemma dr_23m_big_c_249 : allTree chk_23m_big 0 249 = true := by decide
private lemma dr_23m_big_c_250 : allTree chk_23m_big 0 250 = true := by decide
private lemma dr_23m_big_c_251 : allTree chk_23m_big 0 251 = true := by decide
private lemma dr_23m_big_c_252 : allTree chk_23m_big 0 252 = true := by decide
private lemma dr_23m_big_c_253 : allTree chk_23m_big 0 253 = true := by decide
private lemma dr_23m_big_c_254 : allTree chk_23m_big 0 254 = true := by decide
private lemma dr_23m_big_c_255 : allTree chk_23m_big 0 255 = true := by decide
private lemma dr_23m_big_c_256 : allTree chk_23m_big 0 256 = true := by decide
private lemma dr_23m_big_c_257 : allTree chk_23m_big 0 257 = true := by decide
private lemma dr_23m_big_c_258 : allTree chk_23m_big 0 258 = true := by decide
private lemma dr_23m_big_c_259 : allTree chk_23m_big 0 259 = true := by decide
private lemma dr_23m_big_c_260 : allTree chk_23m_big 0 260 = true := by decide
private lemma dr_23m_big_c_261 : allTree chk_23m_big 0 261 = true := by decide
private lemma dr_23m_big_c_262 : allTree chk_23m_big 0 262 = true := by decide
private lemma dr_23m_big_c_263 : allTree chk_23m_big 0 263 = true := by decide
private lemma dr_23m_big_c_264 : allTree chk_23m_big 0 264 = true := by decide
private lemma dr_23m_big_c_265 : allTree chk_23m_big 0 265 = true := by decide
private lemma dr_23m_big_c_266 : allTree chk_23m_big 0 266 = true := by decide
private lemma dr_23m_big_c_267 : allTree chk_23m_big 0 267 = true := by decide
private lemma dr_23m_big_c_268 : allTree chk_23m_big 0 268 = true := by decide
private lemma dr_23m_big_c_269 : allTree chk_23m_big 0 269 = true := by decide
private lemma dr_23m_big_c_270 : allTree chk_23m_big 0 270 = true := by decide
private lemma dr_23m_big_c_271 : allTree chk_23m_big 0 271 = true := by decide
private lemma dr_23m_big_c_272 : allTree chk_23m_big 0 272 = true := by decide
private lemma dr_23m_big_c_273 : allTree chk_23m_big 0 273 = true := by decide
private lemma dr_23m_big_c_274 : allTree chk_23m_big 0 274 = true := by decide
private lemma dr_23m_big_c_275 : allTree chk_23m_big 0 275 = true := by decide
private lemma dr_23m_big_c_276 : allTree chk_23m_big 0 276 = true := by decide
private lemma dr_23m_big_c_277 : allTree chk_23m_big 0 277 = true := by decide
private lemma dr_23m_big_c_278 : allTree chk_23m_big 0 278 = true := by decide
private lemma dr_23m_big_c_279 : allTree chk_23m_big 0 279 = true := by decide
private lemma dr_23m_big_c_280 : allTree chk_23m_big 0 280 = true := by decide
private lemma dr_23m_big_c_281 : allTree chk_23m_big 0 281 = true := by decide
private lemma dr_23m_big_c_282 : allTree chk_23m_big 0 282 = true := by decide
private lemma dr_23m_big_c_283 : allTree chk_23m_big 0 283 = true := by decide
private lemma dr_23m_big_c_284 : allTree chk_23m_big 0 284 = true := by decide
private lemma dr_23m_big_c_285 : allTree chk_23m_big 0 285 = true := by decide
private lemma dr_23m_big_c_286 : allTree chk_23m_big 0 286 = true := by decide
private lemma dr_23m_big_c_287 : allTree chk_23m_big 0 287 = true := by decide
private lemma dr_23m_big_c_288 : allTree chk_23m_big 0 288 = true := by decide
private lemma dr_23m_big_c_289 : allTree chk_23m_big 0 289 = true := by decide
private lemma dr_23m_big_c_290 : allTree chk_23m_big 0 290 = true := by decide
private lemma dr_23m_big_c_291 : allTree chk_23m_big 0 291 = true := by decide
private lemma dr_23m_big_c_292 : allTree chk_23m_big 0 292 = true := by decide
private lemma dr_23m_big_c_293 : allTree chk_23m_big 0 293 = true := by decide
private lemma dr_23m_big_c_294 : allTree chk_23m_big 0 294 = true := by decide
private lemma dr_23m_big_c_295 : allTree chk_23m_big 0 295 = true := by decide
private lemma dr_23m_big_c_296 : allTree chk_23m_big 0 296 = true := by decide
private lemma dr_23m_big_c_297 : allTree chk_23m_big 0 297 = true := by decide
private lemma dr_23m_big_c_298 : allTree chk_23m_big 0 298 = true := by decide
private lemma dr_23m_big_c_299 : allTree chk_23m_big 0 299 = true := by decide
private lemma dr_23m_big_c_300 : allTree chk_23m_big 0 300 = true := by decide
private lemma dr_23m_big_c_301 : allTree chk_23m_big 0 301 = true := by decide
private lemma dr_23m_big_c_302 : allTree chk_23m_big 0 302 = true := by decide
private lemma dr_23m_big_c_303 : allTree chk_23m_big 0 303 = true := by decide
private lemma dr_23m_big_c_304 : allTree chk_23m_big 0 304 = true := by decide
private lemma dr_23m_big_c_305 : allTree chk_23m_big 0 305 = true := by decide
private lemma dr_23m_big_c_306 : allTree chk_23m_big 0 306 = true := by decide
private lemma dr_23m_big_c_307 : allTree chk_23m_big 0 307 = true := by decide
private lemma dr_23m_big_c_308 : allTree chk_23m_big 0 308 = true := by decide
private lemma dr_23m_big_c_309 : allTree chk_23m_big 0 309 = true := by decide
private lemma dr_23m_big_c_310 : allTree chk_23m_big 0 310 = true := by decide
private lemma dr_23m_big_c_311 : allTree chk_23m_big 0 311 = true := by decide
private lemma dr_23m_big_c_312 : allTree chk_23m_big 0 312 = true := by decide
private lemma dr_23m_big_c_313 : allTree chk_23m_big 0 313 = true := by decide
private lemma dr_23m_big_c_314 : allTree chk_23m_big 0 314 = true := by decide
private lemma dr_23m_big_c_315 : allTree chk_23m_big 0 315 = true := by decide
private lemma dr_23m_big_c_316 : allTree chk_23m_big 0 316 = true := by decide
private lemma dr_23m_big_c_317 : allTree chk_23m_big 0 317 = true := by decide
private lemma dr_23m_big_c_318 : allTree chk_23m_big 0 318 = true := by decide
private lemma dr_23m_big_c_319 : allTree chk_23m_big 0 319 = true := by decide
private lemma dr_23m_big_c_320 : allTree chk_23m_big 0 320 = true := by decide
private lemma dr_23m_big_c_321 : allTree chk_23m_big 0 321 = true := by decide
private lemma dr_23m_big_c_322 : allTree chk_23m_big 0 322 = true := by decide
private lemma dr_23m_big_c_323 : allTree chk_23m_big 0 323 = true := by decide
private lemma dr_23m_big_c_324 : allTree chk_23m_big 0 324 = true := by decide
private lemma dr_23m_big_c_325 : allTree chk_23m_big 0 325 = true := by decide
private lemma dr_23m_big_c_326 : allTree chk_23m_big 0 326 = true := by decide
private lemma dr_23m_big_c_327 : allTree chk_23m_big 0 327 = true := by decide
private lemma dr_23m_big_c_328 : allTree chk_23m_big 0 328 = true := by decide
private lemma dr_23m_big_c_329 : allTree chk_23m_big 0 329 = true := by decide
private lemma dr_23m_big_c_330 : allTree chk_23m_big 0 330 = true := by decide
private lemma dr_23m_big_c_331 : allTree chk_23m_big 0 331 = true := by decide
private lemma dr_23m_big_c_332 : allTree chk_23m_big 0 332 = true := by decide
private lemma dr_23m_big_c_333 : allTree chk_23m_big 0 333 = true := by decide
private lemma dr_23m_big_c_334 : allTree chk_23m_big 0 334 = true := by decide
private lemma dr_23m_big_c_335 : allTree chk_23m_big 0 335 = true := by decide
private lemma dr_23m_big_c_336 : allTree chk_23m_big 0 336 = true := by decide
private lemma dr_23m_big_c_337 : allTree chk_23m_big 0 337 = true := by decide
private lemma dr_23m_big_c_338 : allTree chk_23m_big 0 338 = true := by decide
private lemma dr_23m_big_c_339 : allTree chk_23m_big 0 339 = true := by decide
private lemma dr_23m_big_c_340 : allTree chk_23m_big 0 340 = true := by decide
private lemma dr_23m_big_c_341 : allTree chk_23m_big 0 341 = true := by decide
private lemma dr_23m_big_c_342 : allTree chk_23m_big 0 342 = true := by decide
private lemma dr_23m_big_c_343 : allTree chk_23m_big 0 343 = true := by decide
private lemma dr_23m_big_c_344 : allTree chk_23m_big 0 344 = true := by decide
private lemma dr_23m_big_c_345 : allTree chk_23m_big 0 345 = true := by decide
private lemma dr_23m_big_c_346 : allTree chk_23m_big 0 346 = true := by decide
private lemma dr_23m_big_c_347 : allTree chk_23m_big 0 347 = true := by decide
private lemma dr_23m_big_c_348 : allTree chk_23m_big 0 348 = true := by decide
private lemma dr_23m_big_c_349 : allTree chk_23m_big 0 349 = true := by decide
private lemma dr_23m_big_c_350 : allTree chk_23m_big 0 350 = true := by decide
private lemma dr_23m_big_c_351 : allTree chk_23m_big 0 351 = true := by decide
private lemma dr_23m_big_c_352 : allTree chk_23m_big 0 352 = true := by decide
private lemma dr_23m_big_c_353 : allTree chk_23m_big 0 353 = true := by decide
private lemma dr_23m_big_c_354 : allTree chk_23m_big 0 354 = true := by decide
private lemma dr_23m_big_c_355 : allTree chk_23m_big 0 355 = true := by decide
private lemma dr_23m_big_c_356 : allTree chk_23m_big 0 356 = true := by decide
private lemma dr_23m_big_c_357 : allTree chk_23m_big 0 357 = true := by decide
private lemma dr_23m_big_c_358 : allTree chk_23m_big 0 358 = true := by decide
private lemma dr_23m_big_c_359 : allTree chk_23m_big 0 359 = true := by decide
private lemma dr_23m_big_c_360 : allTree chk_23m_big 0 360 = true := by decide
private lemma dr_23m_big_c_361 : allTree chk_23m_big 0 361 = true := by decide
private lemma dr_23m_big_c_362 : allTree chk_23m_big 0 362 = true := by decide
private lemma dr_23m_big_c_363 : allTree chk_23m_big 0 363 = true := by decide
private lemma dr_23m_big_c_364 : allTree chk_23m_big 0 364 = true := by decide
private lemma dr_23m_big_c_365 : allTree chk_23m_big 0 365 = true := by decide
private lemma dr_23m_big_c_366 : allTree chk_23m_big 0 366 = true := by decide
private lemma dr_23m_big_c_367 : allTree chk_23m_big 0 367 = true := by decide
private lemma dr_23m_big_c_368 : allTree chk_23m_big 0 368 = true := by decide
private lemma dr_23m_big_c_369 : allTree chk_23m_big 0 369 = true := by decide
private lemma dr_23m_big_c_370 : allTree chk_23m_big 0 370 = true := by decide
private lemma dr_23m_big_c_371 : allTree chk_23m_big 0 371 = true := by decide
private lemma dr_23m_big_c_372 : allTree chk_23m_big 0 372 = true := by decide
private lemma dr_23m_big_c_373 : allTree chk_23m_big 0 373 = true := by decide
private lemma dr_23m_big_c_374 : allTree chk_23m_big 0 374 = true := by decide
private lemma dr_23m_big_c_375 : allTree chk_23m_big 0 375 = true := by decide
private lemma dr_23m_big_c_376 : allTree chk_23m_big 0 376 = true := by decide
private lemma dr_23m_big_c_377 : allTree chk_23m_big 0 377 = true := by decide
private lemma dr_23m_big_c_378 : allTree chk_23m_big 0 378 = true := by decide
private lemma dr_23m_big_c_379 : allTree chk_23m_big 0 379 = true := by decide
private lemma dr_23m_big_c_380 : allTree chk_23m_big 0 380 = true := by decide
private lemma dr_23m_big_c_381 : allTree chk_23m_big 0 381 = true := by decide
private lemma dr_23m_big_c_382 : allTree chk_23m_big 0 382 = true := by decide
private lemma dr_23m_big_c_383 : allTree chk_23m_big 0 383 = true := by decide
private lemma dr_23m_big_c_384 : allTree chk_23m_big 0 384 = true := by decide
private lemma dr_23m_big_c_385 : allTree chk_23m_big 0 385 = true := by decide
private lemma dr_23m_big_c_386 : allTree chk_23m_big 0 386 = true := by decide
private lemma dr_23m_big_c_387 : allTree chk_23m_big 0 387 = true := by decide
private lemma dr_23m_big_c_388 : allTree chk_23m_big 0 388 = true := by decide
private lemma dr_23m_big_c_389 : allTree chk_23m_big 0 389 = true := by decide
private lemma dr_23m_big_c_390 : allTree chk_23m_big 0 390 = true := by decide
private lemma dr_23m_big_c_391 : allTree chk_23m_big 0 391 = true := by decide
private lemma dr_23m_big_c_392 : allTree chk_23m_big 0 392 = true := by decide
private lemma dr_23m_big_c_393 : allTree chk_23m_big 0 393 = true := by decide
private lemma dr_23m_big_c_394 : allTree chk_23m_big 0 394 = true := by decide
private lemma dr_23m_big_c_395 : allTree chk_23m_big 0 395 = true := by decide
private lemma dr_23m_big_c_396 : allTree chk_23m_big 0 396 = true := by decide
private lemma dr_23m_big_c_397 : allTree chk_23m_big 0 397 = true := by decide
private lemma dr_23m_big_c_398 : allTree chk_23m_big 0 398 = true := by decide
private lemma dr_23m_big_c_399 : allTree chk_23m_big 0 399 = true := by decide
private lemma dr_23m_big_c_400 : allTree chk_23m_big 0 400 = true := by decide
private lemma dr_23m_big_c_401 : allTree chk_23m_big 0 401 = true := by decide
private lemma dr_23m_big_c_402 : allTree chk_23m_big 0 402 = true := by decide
private lemma dr_23m_big_c_403 : allTree chk_23m_big 0 403 = true := by decide
private lemma dr_23m_big_c_404 : allTree chk_23m_big 0 404 = true := by decide
private lemma dr_23m_big_c_405 : allTree chk_23m_big 0 405 = true := by decide
private lemma dr_23m_big_c_406 : allTree chk_23m_big 0 406 = true := by decide
private lemma dr_23m_big_c_407 : allTree chk_23m_big 0 407 = true := by decide
private lemma dr_23m_big_c_408 : allTree chk_23m_big 0 408 = true := by decide
private lemma dr_23m_big_c_409 : allTree chk_23m_big 0 409 = true := by decide
private lemma dr_23m_big_c_410 : allTree chk_23m_big 0 410 = true := by decide
private lemma dr_23m_big_c_411 : allTree chk_23m_big 0 411 = true := by decide
private lemma dr_23m_big_c_412 : allTree chk_23m_big 0 412 = true := by decide
private lemma dr_23m_big_c_413 : allTree chk_23m_big 0 413 = true := by decide
private lemma dr_23m_big_c_414 : allTree chk_23m_big 0 414 = true := by decide
private lemma dr_23m_big_c_415 : allTree chk_23m_big 0 415 = true := by decide
private lemma dr_23m_big_c_416 : allTree chk_23m_big 0 416 = true := by decide
private lemma dr_23m_big_c_417 : allTree chk_23m_big 0 417 = true := by decide
private lemma dr_23m_big_c_418 : allTree chk_23m_big 0 418 = true := by decide
private lemma dr_23m_big_c_419 : allTree chk_23m_big 0 419 = true := by decide
private lemma dr_23m_big_c_420 : allTree chk_23m_big 0 420 = true := by decide
private lemma dr_23m_big_c_421 : allTree chk_23m_big 0 421 = true := by decide
private lemma dr_23m_big_c_422 : allTree chk_23m_big 0 422 = true := by decide
private lemma dr_23m_big_c_423 : allTree chk_23m_big 0 423 = true := by decide
private lemma dr_23m_big_c_424 : allTree chk_23m_big 0 424 = true := by decide
private lemma dr_23m_big_c_425 : allTree chk_23m_big 0 425 = true := by decide
private lemma dr_23m_big_c_426 : allTree chk_23m_big 0 426 = true := by decide
private lemma dr_23m_big_c_427 : allTree chk_23m_big 0 427 = true := by decide
private lemma dr_23m_big_c_428 : allTree chk_23m_big 0 428 = true := by decide
private lemma dr_23m_big_c_429 : allTree chk_23m_big 0 429 = true := by decide
private lemma dr_23m_big_c_430 : allTree chk_23m_big 0 430 = true := by decide
private lemma dr_23m_big_c_431 : allTree chk_23m_big 0 431 = true := by decide
private lemma dr_23m_big_c_432 : allTree chk_23m_big 0 432 = true := by decide
private lemma dr_23m_big_c_433 : allTree chk_23m_big 0 433 = true := by decide
private lemma dr_23m_big_c_434 : allTree chk_23m_big 0 434 = true := by decide
private lemma dr_23m_big_c_435 : allTree chk_23m_big 0 435 = true := by decide
private lemma dr_23m_big_c_436 : allTree chk_23m_big 0 436 = true := by decide
private lemma dr_23m_big_c_437 : allTree chk_23m_big 0 437 = true := by decide
private lemma dr_23m_big_c_438 : allTree chk_23m_big 0 438 = true := by decide
private lemma dr_23m_big_c_439 : allTree chk_23m_big 0 439 = true := by decide
private lemma dr_23m_big_c_440 : allTree chk_23m_big 0 440 = true := by decide
private lemma dr_23m_big_c_441 : allTree chk_23m_big 0 441 = true := by decide
private lemma dr_23m_big_c_442 : allTree chk_23m_big 0 442 = true := by decide
private lemma dr_23m_big_c_443 : allTree chk_23m_big 0 443 = true := by decide
private lemma dr_23m_big_c_444 : allTree chk_23m_big 0 444 = true := by decide
private lemma dr_23m_big_c_445 : allTree chk_23m_big 0 445 = true := by decide
private lemma dr_23m_big_c_446 : allTree chk_23m_big 0 446 = true := by decide
private lemma dr_23m_big_c_447 : allTree chk_23m_big 0 447 = true := by decide
private lemma dr_23m_big_c_448 : allTree chk_23m_big 0 448 = true := by decide
private lemma dr_23m_big_c_449 : allTree chk_23m_big 0 449 = true := by decide
private lemma dr_23m_big_c_450 : allTree chk_23m_big 0 450 = true := by decide
private lemma dr_23m_big_c_451 : allTree chk_23m_big 0 451 = true := by decide
private lemma dr_23m_big_c_452 : allTree chk_23m_big 0 452 = true := by decide
private lemma dr_23m_big_c_453 : allTree chk_23m_big 0 453 = true := by decide
private lemma dr_23m_big_c_454 : allTree chk_23m_big 0 454 = true := by decide
private lemma dr_23m_big_c_455 : allTree chk_23m_big 0 455 = true := by decide
private lemma dr_23m_big_c_456 : allTree chk_23m_big 0 456 = true := by decide
private lemma dr_23m_big_c_457 : allTree chk_23m_big 0 457 = true := by decide
private lemma dr_23m_big_c_458 : allTree chk_23m_big 0 458 = true := by decide
private lemma dr_23m_big_c_459 : allTree chk_23m_big 0 459 = true := by decide
private lemma dr_23m_big_c_460 : allTree chk_23m_big 0 460 = true := by decide
private lemma dr_23m_big_c_461 : allTree chk_23m_big 0 461 = true := by decide
private lemma dr_23m_big_c_462 : allTree chk_23m_big 0 462 = true := by decide
private lemma dr_23m_big_c_463 : allTree chk_23m_big 0 463 = true := by decide
private lemma dr_23m_big_c_464 : allTree chk_23m_big 0 464 = true := by decide
private lemma dr_23m_big_c_465 : allTree chk_23m_big 0 465 = true := by decide
private lemma dr_23m_big_c_466 : allTree chk_23m_big 0 466 = true := by decide
private lemma dr_23m_big_c_467 : allTree chk_23m_big 0 467 = true := by decide
private lemma dr_23m_big_c_468 : allTree chk_23m_big 0 468 = true := by decide
private lemma dr_23m_big_c_469 : allTree chk_23m_big 0 469 = true := by decide
private lemma dr_23m_big_c_470 : allTree chk_23m_big 0 470 = true := by decide
private lemma dr_23m_big_c_471 : allTree chk_23m_big 0 471 = true := by decide
private lemma dr_23m_big_c_472 : allTree chk_23m_big 0 472 = true := by decide
private lemma dr_23m_big_c_473 : allTree chk_23m_big 0 473 = true := by decide
private lemma dr_23m_big_c_474 : allTree chk_23m_big 0 474 = true := by decide
private lemma dr_23m_big_c_475 : allTree chk_23m_big 0 475 = true := by decide
private lemma dr_23m_big_c_476 : allTree chk_23m_big 0 476 = true := by decide
private lemma dr_23m_big_c_477 : allTree chk_23m_big 0 477 = true := by decide
private lemma dr_23m_big_c_478 : allTree chk_23m_big 0 478 = true := by decide
private lemma dr_23m_big_c_479 : allTree chk_23m_big 0 479 = true := by decide
private lemma dr_23m_big_c_480 : allTree chk_23m_big 0 480 = true := by decide
private lemma dr_23m_big_c_481 : allTree chk_23m_big 0 481 = true := by decide
private lemma dr_23m_big_c_482 : allTree chk_23m_big 0 482 = true := by decide
private lemma dr_23m_big_c_483 : allTree chk_23m_big 0 483 = true := by decide
private lemma dr_23m_big_c_484 : allTree chk_23m_big 0 484 = true := by decide
private lemma dr_23m_big_c_485 : allTree chk_23m_big 0 485 = true := by decide
private lemma dr_23m_big_c_486 : allTree chk_23m_big 0 486 = true := by decide
private lemma dr_23m_big_c_487 : allTree chk_23m_big 0 487 = true := by decide
private lemma dr_23m_big_c_488 : allTree chk_23m_big 0 488 = true := by decide
private lemma dr_23m_big_c_489 : allTree chk_23m_big 0 489 = true := by decide
private lemma dr_23m_big_c_490 : allTree chk_23m_big 0 490 = true := by decide
private lemma dr_23m_big_c_491 : allTree chk_23m_big 0 491 = true := by decide
private lemma dr_23m_big_c_492 : allTree chk_23m_big 0 492 = true := by decide
private lemma dr_23m_big_c_493 : allTree chk_23m_big 0 493 = true := by decide
private lemma dr_23m_big_c_494 : allTree chk_23m_big 0 494 = true := by decide
private lemma dr_23m_big_c_495 : allTree chk_23m_big 0 495 = true := by decide
private lemma dr_23m_big_c_496 : allTree chk_23m_big 0 496 = true := by decide
private lemma dr_23m_big_c_497 : allTree chk_23m_big 0 497 = true := by decide
private lemma dr_23m_big_c_498 : allTree chk_23m_big 0 498 = true := by decide
private lemma dr_23m_big_c_499 : allTree chk_23m_big 0 499 = true := by decide
private lemma dr_23m_big_c_500 : allTree chk_23m_big 0 500 = true := by decide
private lemma dr_23m_big_c_501 : allTree chk_23m_big 0 501 = true := by decide
private lemma dr_23m_big_c_502 : allTree chk_23m_big 0 502 = true := by decide
private lemma dr_23m_big_c_503 : allTree chk_23m_big 0 503 = true := by decide
private lemma dr_23m_big_c_504 : allTree chk_23m_big 0 504 = true := by decide
private lemma dr_23m_big_c_505 : allTree chk_23m_big 0 505 = true := by decide
private lemma dr_23m_big_c_506 : allTree chk_23m_big 0 506 = true := by decide
private lemma dr_23m_big_c_507 : allTree chk_23m_big 0 507 = true := by decide
private lemma dr_23m_big_c_508 : allTree chk_23m_big 0 508 = true := by decide
private lemma dr_23m_big_c_509 : allTree chk_23m_big 0 509 = true := by decide
private lemma dr_23m_big_c_510 : allTree chk_23m_big 0 510 = true := by decide
private lemma dr_23m_big_c_511 : allTree chk_23m_big 0 511 = true := by decide
private lemma dr_23m_big_c_512 : allTree chk_23m_big 0 512 = true := by decide
private lemma dr_23m_big_c_513 : allTree chk_23m_big 0 513 = true := by decide
private lemma dr_23m_big_c_514 : allTree chk_23m_big 0 514 = true := by decide
private lemma dr_23m_big_c_515 : allTree chk_23m_big 0 515 = true := by decide
private lemma dr_23m_big_c_516 : allTree chk_23m_big 0 516 = true := by decide
private lemma dr_23m_big_c_517 : allTree chk_23m_big 0 517 = true := by decide
private lemma dr_23m_big_c_518 : allTree chk_23m_big 0 518 = true := by decide
private lemma dr_23m_big_c_519 : allTree chk_23m_big 0 519 = true := by decide
private lemma dr_23m_big_c_520 : allTree chk_23m_big 0 520 = true := by decide
private lemma dr_23m_big_c_521 : allTree chk_23m_big 0 521 = true := by decide
private lemma dr_23m_big_c_522 : allTree chk_23m_big 0 522 = true := by decide
private lemma dr_23m_big_c_523 : allTree chk_23m_big 0 523 = true := by decide
private lemma dr_23m_big_c_524 : allTree chk_23m_big 0 524 = true := by decide
private lemma dr_23m_big_c_525 : allTree chk_23m_big 0 525 = true := by decide
private lemma dr_23m_big_c_526 : allTree chk_23m_big 0 526 = true := by decide
private lemma dr_23m_big_c_527 : allTree chk_23m_big 0 527 = true := by decide
private lemma dr_23m_big_c_528 : allTree chk_23m_big 0 528 = true := by decide
private lemma dr_23m_big_c_529 : allTree chk_23m_big 0 529 = true := by decide
private lemma dr_23m_big_c_530 : allTree chk_23m_big 0 530 = true := by decide
private lemma dr_23m_big_c_531 : allTree chk_23m_big 0 531 = true := by decide
private lemma dr_23m_big_c_532 : allTree chk_23m_big 0 532 = true := by decide
private lemma dr_23m_big_c_533 : allTree chk_23m_big 0 533 = true := by decide
private lemma dr_23m_big_c_534 : allTree chk_23m_big 0 534 = true := by decide
private lemma dr_23m_big_c_535 : allTree chk_23m_big 0 535 = true := by decide
private lemma dr_23m_big_c_536 : allTree chk_23m_big 0 536 = true := by decide
private lemma dr_23m_big_c_537 : allTree chk_23m_big 0 537 = true := by decide
private lemma dr_23m_big_c_538 : allTree chk_23m_big 0 538 = true := by decide
private lemma dr_23m_big_c_539 : allTree chk_23m_big 0 539 = true := by decide
private lemma dr_23m_big_c_540 : allTree chk_23m_big 0 540 = true := by decide
private lemma dr_23m_big_c_541 : allTree chk_23m_big 0 541 = true := by decide
private lemma dr_23m_big_c_542 : allTree chk_23m_big 0 542 = true := by decide
private lemma dr_23m_big_c_543 : allTree chk_23m_big 0 543 = true := by decide
private lemma dr_23m_big_c_544 : allTree chk_23m_big 0 544 = true := by decide
private lemma dr_23m_big_c_545 : allTree chk_23m_big 0 545 = true := by decide
private lemma dr_23m_big_c_546 : allTree chk_23m_big 0 546 = true := by decide
private lemma dr_23m_big_c_547 : allTree chk_23m_big 0 547 = true := by decide
private lemma dr_23m_big_c_548 : allTree chk_23m_big 0 548 = true := by decide
private lemma dr_23m_big_c_549 : allTree chk_23m_big 0 549 = true := by decide
private lemma dr_23m_big_c_550 : allTree chk_23m_big 0 550 = true := by decide
private lemma dr_23m_big_c_551 : allTree chk_23m_big 0 551 = true := by decide
private lemma dr_23m_big_c_552 : allTree chk_23m_big 0 552 = true := by decide
private lemma dr_23m_big_c_553 : allTree chk_23m_big 0 553 = true := by decide
private lemma dr_23m_big_c_554 : allTree chk_23m_big 0 554 = true := by decide
private lemma dr_23m_big_c_555 : allTree chk_23m_big 0 555 = true := by decide
private lemma dr_23m_big_c_556 : allTree chk_23m_big 0 556 = true := by decide
private lemma dr_23m_big_c_557 : allTree chk_23m_big 0 557 = true := by decide
private lemma dr_23m_big_c_558 : allTree chk_23m_big 0 558 = true := by decide
private lemma dr_23m_big_c_559 : allTree chk_23m_big 0 559 = true := by decide
private lemma dr_23m_big_c_560 : allTree chk_23m_big 0 560 = true := by decide
private lemma dr_23m_big_c_561 : allTree chk_23m_big 0 561 = true := by decide
private lemma dr_23m_big_emp_d1_562 : allTree chk_23m_big 1 562 = true := by decide
private lemma dr_23m_big_emp_d2_564 : allTree chk_23m_big 2 564 = true := by decide
private lemma dr_23m_big_emp_d3_568 : allTree chk_23m_big 3 568 = true := by decide
private lemma dr_23m_big_emp_d6_576 : allTree chk_23m_big 6 576 = true := by decide
private lemma dr_23m_big_emp_d7_640 : allTree chk_23m_big 7 640 = true := by decide
private lemma dr_23m_big_emp_d8_768 : allTree chk_23m_big 8 768 = true := by decide
private lemma dr_23m_big_chunks_ok : allTree chk_23m_big 10 0 = true := by
  have n_d1_0 : allTree chk_23m_big 1 0 = true := allTree_succ_intro dr_23m_big_c_0 dr_23m_big_c_1
  have n_d1_2 : allTree chk_23m_big 1 2 = true := allTree_succ_intro dr_23m_big_c_2 dr_23m_big_c_3
  have n_d2_0 : allTree chk_23m_big 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_23m_big 1 4 = true := allTree_succ_intro dr_23m_big_c_4 dr_23m_big_c_5
  have n_d1_6 : allTree chk_23m_big 1 6 = true := allTree_succ_intro dr_23m_big_c_6 dr_23m_big_c_7
  have n_d2_4 : allTree chk_23m_big 2 4 = true := allTree_succ_intro n_d1_4 n_d1_6
  have n_d3_0 : allTree chk_23m_big 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  have n_d1_8 : allTree chk_23m_big 1 8 = true := allTree_succ_intro dr_23m_big_c_8 dr_23m_big_c_9
  have n_d1_10 : allTree chk_23m_big 1 10 = true := allTree_succ_intro dr_23m_big_c_10 dr_23m_big_c_11
  have n_d2_8 : allTree chk_23m_big 2 8 = true := allTree_succ_intro n_d1_8 n_d1_10
  have n_d1_12 : allTree chk_23m_big 1 12 = true := allTree_succ_intro dr_23m_big_c_12 dr_23m_big_c_13
  have n_d1_14 : allTree chk_23m_big 1 14 = true := allTree_succ_intro dr_23m_big_c_14 dr_23m_big_c_15
  have n_d2_12 : allTree chk_23m_big 2 12 = true := allTree_succ_intro n_d1_12 n_d1_14
  have n_d3_8 : allTree chk_23m_big 3 8 = true := allTree_succ_intro n_d2_8 n_d2_12
  have n_d4_0 : allTree chk_23m_big 4 0 = true := allTree_succ_intro n_d3_0 n_d3_8
  have n_d1_16 : allTree chk_23m_big 1 16 = true := allTree_succ_intro dr_23m_big_c_16 dr_23m_big_c_17
  have n_d1_18 : allTree chk_23m_big 1 18 = true := allTree_succ_intro dr_23m_big_c_18 dr_23m_big_c_19
  have n_d2_16 : allTree chk_23m_big 2 16 = true := allTree_succ_intro n_d1_16 n_d1_18
  have n_d1_20 : allTree chk_23m_big 1 20 = true := allTree_succ_intro dr_23m_big_c_20 dr_23m_big_c_21
  have n_d1_22 : allTree chk_23m_big 1 22 = true := allTree_succ_intro dr_23m_big_c_22 dr_23m_big_c_23
  have n_d2_20 : allTree chk_23m_big 2 20 = true := allTree_succ_intro n_d1_20 n_d1_22
  have n_d3_16 : allTree chk_23m_big 3 16 = true := allTree_succ_intro n_d2_16 n_d2_20
  have n_d1_24 : allTree chk_23m_big 1 24 = true := allTree_succ_intro dr_23m_big_c_24 dr_23m_big_c_25
  have n_d1_26 : allTree chk_23m_big 1 26 = true := allTree_succ_intro dr_23m_big_c_26 dr_23m_big_c_27
  have n_d2_24 : allTree chk_23m_big 2 24 = true := allTree_succ_intro n_d1_24 n_d1_26
  have n_d1_28 : allTree chk_23m_big 1 28 = true := allTree_succ_intro dr_23m_big_c_28 dr_23m_big_c_29
  have n_d1_30 : allTree chk_23m_big 1 30 = true := allTree_succ_intro dr_23m_big_c_30 dr_23m_big_c_31
  have n_d2_28 : allTree chk_23m_big 2 28 = true := allTree_succ_intro n_d1_28 n_d1_30
  have n_d3_24 : allTree chk_23m_big 3 24 = true := allTree_succ_intro n_d2_24 n_d2_28
  have n_d4_16 : allTree chk_23m_big 4 16 = true := allTree_succ_intro n_d3_16 n_d3_24
  have n_d5_0 : allTree chk_23m_big 5 0 = true := allTree_succ_intro n_d4_0 n_d4_16
  have n_d1_32 : allTree chk_23m_big 1 32 = true := allTree_succ_intro dr_23m_big_c_32 dr_23m_big_c_33
  have n_d1_34 : allTree chk_23m_big 1 34 = true := allTree_succ_intro dr_23m_big_c_34 dr_23m_big_c_35
  have n_d2_32 : allTree chk_23m_big 2 32 = true := allTree_succ_intro n_d1_32 n_d1_34
  have n_d1_36 : allTree chk_23m_big 1 36 = true := allTree_succ_intro dr_23m_big_c_36 dr_23m_big_c_37
  have n_d1_38 : allTree chk_23m_big 1 38 = true := allTree_succ_intro dr_23m_big_c_38 dr_23m_big_c_39
  have n_d2_36 : allTree chk_23m_big 2 36 = true := allTree_succ_intro n_d1_36 n_d1_38
  have n_d3_32 : allTree chk_23m_big 3 32 = true := allTree_succ_intro n_d2_32 n_d2_36
  have n_d1_40 : allTree chk_23m_big 1 40 = true := allTree_succ_intro dr_23m_big_c_40 dr_23m_big_c_41
  have n_d1_42 : allTree chk_23m_big 1 42 = true := allTree_succ_intro dr_23m_big_c_42 dr_23m_big_c_43
  have n_d2_40 : allTree chk_23m_big 2 40 = true := allTree_succ_intro n_d1_40 n_d1_42
  have n_d1_44 : allTree chk_23m_big 1 44 = true := allTree_succ_intro dr_23m_big_c_44 dr_23m_big_c_45
  have n_d1_46 : allTree chk_23m_big 1 46 = true := allTree_succ_intro dr_23m_big_c_46 dr_23m_big_c_47
  have n_d2_44 : allTree chk_23m_big 2 44 = true := allTree_succ_intro n_d1_44 n_d1_46
  have n_d3_40 : allTree chk_23m_big 3 40 = true := allTree_succ_intro n_d2_40 n_d2_44
  have n_d4_32 : allTree chk_23m_big 4 32 = true := allTree_succ_intro n_d3_32 n_d3_40
  have n_d1_48 : allTree chk_23m_big 1 48 = true := allTree_succ_intro dr_23m_big_c_48 dr_23m_big_c_49
  have n_d1_50 : allTree chk_23m_big 1 50 = true := allTree_succ_intro dr_23m_big_c_50 dr_23m_big_c_51
  have n_d2_48 : allTree chk_23m_big 2 48 = true := allTree_succ_intro n_d1_48 n_d1_50
  have n_d1_52 : allTree chk_23m_big 1 52 = true := allTree_succ_intro dr_23m_big_c_52 dr_23m_big_c_53
  have n_d1_54 : allTree chk_23m_big 1 54 = true := allTree_succ_intro dr_23m_big_c_54 dr_23m_big_c_55
  have n_d2_52 : allTree chk_23m_big 2 52 = true := allTree_succ_intro n_d1_52 n_d1_54
  have n_d3_48 : allTree chk_23m_big 3 48 = true := allTree_succ_intro n_d2_48 n_d2_52
  have n_d1_56 : allTree chk_23m_big 1 56 = true := allTree_succ_intro dr_23m_big_c_56 dr_23m_big_c_57
  have n_d1_58 : allTree chk_23m_big 1 58 = true := allTree_succ_intro dr_23m_big_c_58 dr_23m_big_c_59
  have n_d2_56 : allTree chk_23m_big 2 56 = true := allTree_succ_intro n_d1_56 n_d1_58
  have n_d1_60 : allTree chk_23m_big 1 60 = true := allTree_succ_intro dr_23m_big_c_60 dr_23m_big_c_61
  have n_d1_62 : allTree chk_23m_big 1 62 = true := allTree_succ_intro dr_23m_big_c_62 dr_23m_big_c_63
  have n_d2_60 : allTree chk_23m_big 2 60 = true := allTree_succ_intro n_d1_60 n_d1_62
  have n_d3_56 : allTree chk_23m_big 3 56 = true := allTree_succ_intro n_d2_56 n_d2_60
  have n_d4_48 : allTree chk_23m_big 4 48 = true := allTree_succ_intro n_d3_48 n_d3_56
  have n_d5_32 : allTree chk_23m_big 5 32 = true := allTree_succ_intro n_d4_32 n_d4_48
  have n_d6_0 : allTree chk_23m_big 6 0 = true := allTree_succ_intro n_d5_0 n_d5_32
  have n_d1_64 : allTree chk_23m_big 1 64 = true := allTree_succ_intro dr_23m_big_c_64 dr_23m_big_c_65
  have n_d1_66 : allTree chk_23m_big 1 66 = true := allTree_succ_intro dr_23m_big_c_66 dr_23m_big_c_67
  have n_d2_64 : allTree chk_23m_big 2 64 = true := allTree_succ_intro n_d1_64 n_d1_66
  have n_d1_68 : allTree chk_23m_big 1 68 = true := allTree_succ_intro dr_23m_big_c_68 dr_23m_big_c_69
  have n_d1_70 : allTree chk_23m_big 1 70 = true := allTree_succ_intro dr_23m_big_c_70 dr_23m_big_c_71
  have n_d2_68 : allTree chk_23m_big 2 68 = true := allTree_succ_intro n_d1_68 n_d1_70
  have n_d3_64 : allTree chk_23m_big 3 64 = true := allTree_succ_intro n_d2_64 n_d2_68
  have n_d1_72 : allTree chk_23m_big 1 72 = true := allTree_succ_intro dr_23m_big_c_72 dr_23m_big_c_73
  have n_d1_74 : allTree chk_23m_big 1 74 = true := allTree_succ_intro dr_23m_big_c_74 dr_23m_big_c_75
  have n_d2_72 : allTree chk_23m_big 2 72 = true := allTree_succ_intro n_d1_72 n_d1_74
  have n_d1_76 : allTree chk_23m_big 1 76 = true := allTree_succ_intro dr_23m_big_c_76 dr_23m_big_c_77
  have n_d1_78 : allTree chk_23m_big 1 78 = true := allTree_succ_intro dr_23m_big_c_78 dr_23m_big_c_79
  have n_d2_76 : allTree chk_23m_big 2 76 = true := allTree_succ_intro n_d1_76 n_d1_78
  have n_d3_72 : allTree chk_23m_big 3 72 = true := allTree_succ_intro n_d2_72 n_d2_76
  have n_d4_64 : allTree chk_23m_big 4 64 = true := allTree_succ_intro n_d3_64 n_d3_72
  have n_d1_80 : allTree chk_23m_big 1 80 = true := allTree_succ_intro dr_23m_big_c_80 dr_23m_big_c_81
  have n_d1_82 : allTree chk_23m_big 1 82 = true := allTree_succ_intro dr_23m_big_c_82 dr_23m_big_c_83
  have n_d2_80 : allTree chk_23m_big 2 80 = true := allTree_succ_intro n_d1_80 n_d1_82
  have n_d1_84 : allTree chk_23m_big 1 84 = true := allTree_succ_intro dr_23m_big_c_84 dr_23m_big_c_85
  have n_d1_86 : allTree chk_23m_big 1 86 = true := allTree_succ_intro dr_23m_big_c_86 dr_23m_big_c_87
  have n_d2_84 : allTree chk_23m_big 2 84 = true := allTree_succ_intro n_d1_84 n_d1_86
  have n_d3_80 : allTree chk_23m_big 3 80 = true := allTree_succ_intro n_d2_80 n_d2_84
  have n_d1_88 : allTree chk_23m_big 1 88 = true := allTree_succ_intro dr_23m_big_c_88 dr_23m_big_c_89
  have n_d1_90 : allTree chk_23m_big 1 90 = true := allTree_succ_intro dr_23m_big_c_90 dr_23m_big_c_91
  have n_d2_88 : allTree chk_23m_big 2 88 = true := allTree_succ_intro n_d1_88 n_d1_90
  have n_d1_92 : allTree chk_23m_big 1 92 = true := allTree_succ_intro dr_23m_big_c_92 dr_23m_big_c_93
  have n_d1_94 : allTree chk_23m_big 1 94 = true := allTree_succ_intro dr_23m_big_c_94 dr_23m_big_c_95
  have n_d2_92 : allTree chk_23m_big 2 92 = true := allTree_succ_intro n_d1_92 n_d1_94
  have n_d3_88 : allTree chk_23m_big 3 88 = true := allTree_succ_intro n_d2_88 n_d2_92
  have n_d4_80 : allTree chk_23m_big 4 80 = true := allTree_succ_intro n_d3_80 n_d3_88
  have n_d5_64 : allTree chk_23m_big 5 64 = true := allTree_succ_intro n_d4_64 n_d4_80
  have n_d1_96 : allTree chk_23m_big 1 96 = true := allTree_succ_intro dr_23m_big_c_96 dr_23m_big_c_97
  have n_d1_98 : allTree chk_23m_big 1 98 = true := allTree_succ_intro dr_23m_big_c_98 dr_23m_big_c_99
  have n_d2_96 : allTree chk_23m_big 2 96 = true := allTree_succ_intro n_d1_96 n_d1_98
  have n_d1_100 : allTree chk_23m_big 1 100 = true := allTree_succ_intro dr_23m_big_c_100 dr_23m_big_c_101
  have n_d1_102 : allTree chk_23m_big 1 102 = true := allTree_succ_intro dr_23m_big_c_102 dr_23m_big_c_103
  have n_d2_100 : allTree chk_23m_big 2 100 = true := allTree_succ_intro n_d1_100 n_d1_102
  have n_d3_96 : allTree chk_23m_big 3 96 = true := allTree_succ_intro n_d2_96 n_d2_100
  have n_d1_104 : allTree chk_23m_big 1 104 = true := allTree_succ_intro dr_23m_big_c_104 dr_23m_big_c_105
  have n_d1_106 : allTree chk_23m_big 1 106 = true := allTree_succ_intro dr_23m_big_c_106 dr_23m_big_c_107
  have n_d2_104 : allTree chk_23m_big 2 104 = true := allTree_succ_intro n_d1_104 n_d1_106
  have n_d1_108 : allTree chk_23m_big 1 108 = true := allTree_succ_intro dr_23m_big_c_108 dr_23m_big_c_109
  have n_d1_110 : allTree chk_23m_big 1 110 = true := allTree_succ_intro dr_23m_big_c_110 dr_23m_big_c_111
  have n_d2_108 : allTree chk_23m_big 2 108 = true := allTree_succ_intro n_d1_108 n_d1_110
  have n_d3_104 : allTree chk_23m_big 3 104 = true := allTree_succ_intro n_d2_104 n_d2_108
  have n_d4_96 : allTree chk_23m_big 4 96 = true := allTree_succ_intro n_d3_96 n_d3_104
  have n_d1_112 : allTree chk_23m_big 1 112 = true := allTree_succ_intro dr_23m_big_c_112 dr_23m_big_c_113
  have n_d1_114 : allTree chk_23m_big 1 114 = true := allTree_succ_intro dr_23m_big_c_114 dr_23m_big_c_115
  have n_d2_112 : allTree chk_23m_big 2 112 = true := allTree_succ_intro n_d1_112 n_d1_114
  have n_d1_116 : allTree chk_23m_big 1 116 = true := allTree_succ_intro dr_23m_big_c_116 dr_23m_big_c_117
  have n_d1_118 : allTree chk_23m_big 1 118 = true := allTree_succ_intro dr_23m_big_c_118 dr_23m_big_c_119
  have n_d2_116 : allTree chk_23m_big 2 116 = true := allTree_succ_intro n_d1_116 n_d1_118
  have n_d3_112 : allTree chk_23m_big 3 112 = true := allTree_succ_intro n_d2_112 n_d2_116
  have n_d1_120 : allTree chk_23m_big 1 120 = true := allTree_succ_intro dr_23m_big_c_120 dr_23m_big_c_121
  have n_d1_122 : allTree chk_23m_big 1 122 = true := allTree_succ_intro dr_23m_big_c_122 dr_23m_big_c_123
  have n_d2_120 : allTree chk_23m_big 2 120 = true := allTree_succ_intro n_d1_120 n_d1_122
  have n_d1_124 : allTree chk_23m_big 1 124 = true := allTree_succ_intro dr_23m_big_c_124 dr_23m_big_c_125
  have n_d1_126 : allTree chk_23m_big 1 126 = true := allTree_succ_intro dr_23m_big_c_126 dr_23m_big_c_127
  have n_d2_124 : allTree chk_23m_big 2 124 = true := allTree_succ_intro n_d1_124 n_d1_126
  have n_d3_120 : allTree chk_23m_big 3 120 = true := allTree_succ_intro n_d2_120 n_d2_124
  have n_d4_112 : allTree chk_23m_big 4 112 = true := allTree_succ_intro n_d3_112 n_d3_120
  have n_d5_96 : allTree chk_23m_big 5 96 = true := allTree_succ_intro n_d4_96 n_d4_112
  have n_d6_64 : allTree chk_23m_big 6 64 = true := allTree_succ_intro n_d5_64 n_d5_96
  have n_d7_0 : allTree chk_23m_big 7 0 = true := allTree_succ_intro n_d6_0 n_d6_64
  have n_d1_128 : allTree chk_23m_big 1 128 = true := allTree_succ_intro dr_23m_big_c_128 dr_23m_big_c_129
  have n_d1_130 : allTree chk_23m_big 1 130 = true := allTree_succ_intro dr_23m_big_c_130 dr_23m_big_c_131
  have n_d2_128 : allTree chk_23m_big 2 128 = true := allTree_succ_intro n_d1_128 n_d1_130
  have n_d1_132 : allTree chk_23m_big 1 132 = true := allTree_succ_intro dr_23m_big_c_132 dr_23m_big_c_133
  have n_d1_134 : allTree chk_23m_big 1 134 = true := allTree_succ_intro dr_23m_big_c_134 dr_23m_big_c_135
  have n_d2_132 : allTree chk_23m_big 2 132 = true := allTree_succ_intro n_d1_132 n_d1_134
  have n_d3_128 : allTree chk_23m_big 3 128 = true := allTree_succ_intro n_d2_128 n_d2_132
  have n_d1_136 : allTree chk_23m_big 1 136 = true := allTree_succ_intro dr_23m_big_c_136 dr_23m_big_c_137
  have n_d1_138 : allTree chk_23m_big 1 138 = true := allTree_succ_intro dr_23m_big_c_138 dr_23m_big_c_139
  have n_d2_136 : allTree chk_23m_big 2 136 = true := allTree_succ_intro n_d1_136 n_d1_138
  have n_d1_140 : allTree chk_23m_big 1 140 = true := allTree_succ_intro dr_23m_big_c_140 dr_23m_big_c_141
  have n_d1_142 : allTree chk_23m_big 1 142 = true := allTree_succ_intro dr_23m_big_c_142 dr_23m_big_c_143
  have n_d2_140 : allTree chk_23m_big 2 140 = true := allTree_succ_intro n_d1_140 n_d1_142
  have n_d3_136 : allTree chk_23m_big 3 136 = true := allTree_succ_intro n_d2_136 n_d2_140
  have n_d4_128 : allTree chk_23m_big 4 128 = true := allTree_succ_intro n_d3_128 n_d3_136
  have n_d1_144 : allTree chk_23m_big 1 144 = true := allTree_succ_intro dr_23m_big_c_144 dr_23m_big_c_145
  have n_d1_146 : allTree chk_23m_big 1 146 = true := allTree_succ_intro dr_23m_big_c_146 dr_23m_big_c_147
  have n_d2_144 : allTree chk_23m_big 2 144 = true := allTree_succ_intro n_d1_144 n_d1_146
  have n_d1_148 : allTree chk_23m_big 1 148 = true := allTree_succ_intro dr_23m_big_c_148 dr_23m_big_c_149
  have n_d1_150 : allTree chk_23m_big 1 150 = true := allTree_succ_intro dr_23m_big_c_150 dr_23m_big_c_151
  have n_d2_148 : allTree chk_23m_big 2 148 = true := allTree_succ_intro n_d1_148 n_d1_150
  have n_d3_144 : allTree chk_23m_big 3 144 = true := allTree_succ_intro n_d2_144 n_d2_148
  have n_d1_152 : allTree chk_23m_big 1 152 = true := allTree_succ_intro dr_23m_big_c_152 dr_23m_big_c_153
  have n_d1_154 : allTree chk_23m_big 1 154 = true := allTree_succ_intro dr_23m_big_c_154 dr_23m_big_c_155
  have n_d2_152 : allTree chk_23m_big 2 152 = true := allTree_succ_intro n_d1_152 n_d1_154
  have n_d1_156 : allTree chk_23m_big 1 156 = true := allTree_succ_intro dr_23m_big_c_156 dr_23m_big_c_157
  have n_d1_158 : allTree chk_23m_big 1 158 = true := allTree_succ_intro dr_23m_big_c_158 dr_23m_big_c_159
  have n_d2_156 : allTree chk_23m_big 2 156 = true := allTree_succ_intro n_d1_156 n_d1_158
  have n_d3_152 : allTree chk_23m_big 3 152 = true := allTree_succ_intro n_d2_152 n_d2_156
  have n_d4_144 : allTree chk_23m_big 4 144 = true := allTree_succ_intro n_d3_144 n_d3_152
  have n_d5_128 : allTree chk_23m_big 5 128 = true := allTree_succ_intro n_d4_128 n_d4_144
  have n_d1_160 : allTree chk_23m_big 1 160 = true := allTree_succ_intro dr_23m_big_c_160 dr_23m_big_c_161
  have n_d1_162 : allTree chk_23m_big 1 162 = true := allTree_succ_intro dr_23m_big_c_162 dr_23m_big_c_163
  have n_d2_160 : allTree chk_23m_big 2 160 = true := allTree_succ_intro n_d1_160 n_d1_162
  have n_d1_164 : allTree chk_23m_big 1 164 = true := allTree_succ_intro dr_23m_big_c_164 dr_23m_big_c_165
  have n_d1_166 : allTree chk_23m_big 1 166 = true := allTree_succ_intro dr_23m_big_c_166 dr_23m_big_c_167
  have n_d2_164 : allTree chk_23m_big 2 164 = true := allTree_succ_intro n_d1_164 n_d1_166
  have n_d3_160 : allTree chk_23m_big 3 160 = true := allTree_succ_intro n_d2_160 n_d2_164
  have n_d1_168 : allTree chk_23m_big 1 168 = true := allTree_succ_intro dr_23m_big_c_168 dr_23m_big_c_169
  have n_d1_170 : allTree chk_23m_big 1 170 = true := allTree_succ_intro dr_23m_big_c_170 dr_23m_big_c_171
  have n_d2_168 : allTree chk_23m_big 2 168 = true := allTree_succ_intro n_d1_168 n_d1_170
  have n_d1_172 : allTree chk_23m_big 1 172 = true := allTree_succ_intro dr_23m_big_c_172 dr_23m_big_c_173
  have n_d1_174 : allTree chk_23m_big 1 174 = true := allTree_succ_intro dr_23m_big_c_174 dr_23m_big_c_175
  have n_d2_172 : allTree chk_23m_big 2 172 = true := allTree_succ_intro n_d1_172 n_d1_174
  have n_d3_168 : allTree chk_23m_big 3 168 = true := allTree_succ_intro n_d2_168 n_d2_172
  have n_d4_160 : allTree chk_23m_big 4 160 = true := allTree_succ_intro n_d3_160 n_d3_168
  have n_d1_176 : allTree chk_23m_big 1 176 = true := allTree_succ_intro dr_23m_big_c_176 dr_23m_big_c_177
  have n_d1_178 : allTree chk_23m_big 1 178 = true := allTree_succ_intro dr_23m_big_c_178 dr_23m_big_c_179
  have n_d2_176 : allTree chk_23m_big 2 176 = true := allTree_succ_intro n_d1_176 n_d1_178
  have n_d1_180 : allTree chk_23m_big 1 180 = true := allTree_succ_intro dr_23m_big_c_180 dr_23m_big_c_181
  have n_d1_182 : allTree chk_23m_big 1 182 = true := allTree_succ_intro dr_23m_big_c_182 dr_23m_big_c_183
  have n_d2_180 : allTree chk_23m_big 2 180 = true := allTree_succ_intro n_d1_180 n_d1_182
  have n_d3_176 : allTree chk_23m_big 3 176 = true := allTree_succ_intro n_d2_176 n_d2_180
  have n_d1_184 : allTree chk_23m_big 1 184 = true := allTree_succ_intro dr_23m_big_c_184 dr_23m_big_c_185
  have n_d1_186 : allTree chk_23m_big 1 186 = true := allTree_succ_intro dr_23m_big_c_186 dr_23m_big_c_187
  have n_d2_184 : allTree chk_23m_big 2 184 = true := allTree_succ_intro n_d1_184 n_d1_186
  have n_d1_188 : allTree chk_23m_big 1 188 = true := allTree_succ_intro dr_23m_big_c_188 dr_23m_big_c_189
  have n_d1_190 : allTree chk_23m_big 1 190 = true := allTree_succ_intro dr_23m_big_c_190 dr_23m_big_c_191
  have n_d2_188 : allTree chk_23m_big 2 188 = true := allTree_succ_intro n_d1_188 n_d1_190
  have n_d3_184 : allTree chk_23m_big 3 184 = true := allTree_succ_intro n_d2_184 n_d2_188
  have n_d4_176 : allTree chk_23m_big 4 176 = true := allTree_succ_intro n_d3_176 n_d3_184
  have n_d5_160 : allTree chk_23m_big 5 160 = true := allTree_succ_intro n_d4_160 n_d4_176
  have n_d6_128 : allTree chk_23m_big 6 128 = true := allTree_succ_intro n_d5_128 n_d5_160
  have n_d1_192 : allTree chk_23m_big 1 192 = true := allTree_succ_intro dr_23m_big_c_192 dr_23m_big_c_193
  have n_d1_194 : allTree chk_23m_big 1 194 = true := allTree_succ_intro dr_23m_big_c_194 dr_23m_big_c_195
  have n_d2_192 : allTree chk_23m_big 2 192 = true := allTree_succ_intro n_d1_192 n_d1_194
  have n_d1_196 : allTree chk_23m_big 1 196 = true := allTree_succ_intro dr_23m_big_c_196 dr_23m_big_c_197
  have n_d1_198 : allTree chk_23m_big 1 198 = true := allTree_succ_intro dr_23m_big_c_198 dr_23m_big_c_199
  have n_d2_196 : allTree chk_23m_big 2 196 = true := allTree_succ_intro n_d1_196 n_d1_198
  have n_d3_192 : allTree chk_23m_big 3 192 = true := allTree_succ_intro n_d2_192 n_d2_196
  have n_d1_200 : allTree chk_23m_big 1 200 = true := allTree_succ_intro dr_23m_big_c_200 dr_23m_big_c_201
  have n_d1_202 : allTree chk_23m_big 1 202 = true := allTree_succ_intro dr_23m_big_c_202 dr_23m_big_c_203
  have n_d2_200 : allTree chk_23m_big 2 200 = true := allTree_succ_intro n_d1_200 n_d1_202
  have n_d1_204 : allTree chk_23m_big 1 204 = true := allTree_succ_intro dr_23m_big_c_204 dr_23m_big_c_205
  have n_d1_206 : allTree chk_23m_big 1 206 = true := allTree_succ_intro dr_23m_big_c_206 dr_23m_big_c_207
  have n_d2_204 : allTree chk_23m_big 2 204 = true := allTree_succ_intro n_d1_204 n_d1_206
  have n_d3_200 : allTree chk_23m_big 3 200 = true := allTree_succ_intro n_d2_200 n_d2_204
  have n_d4_192 : allTree chk_23m_big 4 192 = true := allTree_succ_intro n_d3_192 n_d3_200
  have n_d1_208 : allTree chk_23m_big 1 208 = true := allTree_succ_intro dr_23m_big_c_208 dr_23m_big_c_209
  have n_d1_210 : allTree chk_23m_big 1 210 = true := allTree_succ_intro dr_23m_big_c_210 dr_23m_big_c_211
  have n_d2_208 : allTree chk_23m_big 2 208 = true := allTree_succ_intro n_d1_208 n_d1_210
  have n_d1_212 : allTree chk_23m_big 1 212 = true := allTree_succ_intro dr_23m_big_c_212 dr_23m_big_c_213
  have n_d1_214 : allTree chk_23m_big 1 214 = true := allTree_succ_intro dr_23m_big_c_214 dr_23m_big_c_215
  have n_d2_212 : allTree chk_23m_big 2 212 = true := allTree_succ_intro n_d1_212 n_d1_214
  have n_d3_208 : allTree chk_23m_big 3 208 = true := allTree_succ_intro n_d2_208 n_d2_212
  have n_d1_216 : allTree chk_23m_big 1 216 = true := allTree_succ_intro dr_23m_big_c_216 dr_23m_big_c_217
  have n_d1_218 : allTree chk_23m_big 1 218 = true := allTree_succ_intro dr_23m_big_c_218 dr_23m_big_c_219
  have n_d2_216 : allTree chk_23m_big 2 216 = true := allTree_succ_intro n_d1_216 n_d1_218
  have n_d1_220 : allTree chk_23m_big 1 220 = true := allTree_succ_intro dr_23m_big_c_220 dr_23m_big_c_221
  have n_d1_222 : allTree chk_23m_big 1 222 = true := allTree_succ_intro dr_23m_big_c_222 dr_23m_big_c_223
  have n_d2_220 : allTree chk_23m_big 2 220 = true := allTree_succ_intro n_d1_220 n_d1_222
  have n_d3_216 : allTree chk_23m_big 3 216 = true := allTree_succ_intro n_d2_216 n_d2_220
  have n_d4_208 : allTree chk_23m_big 4 208 = true := allTree_succ_intro n_d3_208 n_d3_216
  have n_d5_192 : allTree chk_23m_big 5 192 = true := allTree_succ_intro n_d4_192 n_d4_208
  have n_d1_224 : allTree chk_23m_big 1 224 = true := allTree_succ_intro dr_23m_big_c_224 dr_23m_big_c_225
  have n_d1_226 : allTree chk_23m_big 1 226 = true := allTree_succ_intro dr_23m_big_c_226 dr_23m_big_c_227
  have n_d2_224 : allTree chk_23m_big 2 224 = true := allTree_succ_intro n_d1_224 n_d1_226
  have n_d1_228 : allTree chk_23m_big 1 228 = true := allTree_succ_intro dr_23m_big_c_228 dr_23m_big_c_229
  have n_d1_230 : allTree chk_23m_big 1 230 = true := allTree_succ_intro dr_23m_big_c_230 dr_23m_big_c_231
  have n_d2_228 : allTree chk_23m_big 2 228 = true := allTree_succ_intro n_d1_228 n_d1_230
  have n_d3_224 : allTree chk_23m_big 3 224 = true := allTree_succ_intro n_d2_224 n_d2_228
  have n_d1_232 : allTree chk_23m_big 1 232 = true := allTree_succ_intro dr_23m_big_c_232 dr_23m_big_c_233
  have n_d1_234 : allTree chk_23m_big 1 234 = true := allTree_succ_intro dr_23m_big_c_234 dr_23m_big_c_235
  have n_d2_232 : allTree chk_23m_big 2 232 = true := allTree_succ_intro n_d1_232 n_d1_234
  have n_d1_236 : allTree chk_23m_big 1 236 = true := allTree_succ_intro dr_23m_big_c_236 dr_23m_big_c_237
  have n_d1_238 : allTree chk_23m_big 1 238 = true := allTree_succ_intro dr_23m_big_c_238 dr_23m_big_c_239
  have n_d2_236 : allTree chk_23m_big 2 236 = true := allTree_succ_intro n_d1_236 n_d1_238
  have n_d3_232 : allTree chk_23m_big 3 232 = true := allTree_succ_intro n_d2_232 n_d2_236
  have n_d4_224 : allTree chk_23m_big 4 224 = true := allTree_succ_intro n_d3_224 n_d3_232
  have n_d1_240 : allTree chk_23m_big 1 240 = true := allTree_succ_intro dr_23m_big_c_240 dr_23m_big_c_241
  have n_d1_242 : allTree chk_23m_big 1 242 = true := allTree_succ_intro dr_23m_big_c_242 dr_23m_big_c_243
  have n_d2_240 : allTree chk_23m_big 2 240 = true := allTree_succ_intro n_d1_240 n_d1_242
  have n_d1_244 : allTree chk_23m_big 1 244 = true := allTree_succ_intro dr_23m_big_c_244 dr_23m_big_c_245
  have n_d1_246 : allTree chk_23m_big 1 246 = true := allTree_succ_intro dr_23m_big_c_246 dr_23m_big_c_247
  have n_d2_244 : allTree chk_23m_big 2 244 = true := allTree_succ_intro n_d1_244 n_d1_246
  have n_d3_240 : allTree chk_23m_big 3 240 = true := allTree_succ_intro n_d2_240 n_d2_244
  have n_d1_248 : allTree chk_23m_big 1 248 = true := allTree_succ_intro dr_23m_big_c_248 dr_23m_big_c_249
  have n_d1_250 : allTree chk_23m_big 1 250 = true := allTree_succ_intro dr_23m_big_c_250 dr_23m_big_c_251
  have n_d2_248 : allTree chk_23m_big 2 248 = true := allTree_succ_intro n_d1_248 n_d1_250
  have n_d1_252 : allTree chk_23m_big 1 252 = true := allTree_succ_intro dr_23m_big_c_252 dr_23m_big_c_253
  have n_d1_254 : allTree chk_23m_big 1 254 = true := allTree_succ_intro dr_23m_big_c_254 dr_23m_big_c_255
  have n_d2_252 : allTree chk_23m_big 2 252 = true := allTree_succ_intro n_d1_252 n_d1_254
  have n_d3_248 : allTree chk_23m_big 3 248 = true := allTree_succ_intro n_d2_248 n_d2_252
  have n_d4_240 : allTree chk_23m_big 4 240 = true := allTree_succ_intro n_d3_240 n_d3_248
  have n_d5_224 : allTree chk_23m_big 5 224 = true := allTree_succ_intro n_d4_224 n_d4_240
  have n_d6_192 : allTree chk_23m_big 6 192 = true := allTree_succ_intro n_d5_192 n_d5_224
  have n_d7_128 : allTree chk_23m_big 7 128 = true := allTree_succ_intro n_d6_128 n_d6_192
  have n_d8_0 : allTree chk_23m_big 8 0 = true := allTree_succ_intro n_d7_0 n_d7_128
  have n_d1_256 : allTree chk_23m_big 1 256 = true := allTree_succ_intro dr_23m_big_c_256 dr_23m_big_c_257
  have n_d1_258 : allTree chk_23m_big 1 258 = true := allTree_succ_intro dr_23m_big_c_258 dr_23m_big_c_259
  have n_d2_256 : allTree chk_23m_big 2 256 = true := allTree_succ_intro n_d1_256 n_d1_258
  have n_d1_260 : allTree chk_23m_big 1 260 = true := allTree_succ_intro dr_23m_big_c_260 dr_23m_big_c_261
  have n_d1_262 : allTree chk_23m_big 1 262 = true := allTree_succ_intro dr_23m_big_c_262 dr_23m_big_c_263
  have n_d2_260 : allTree chk_23m_big 2 260 = true := allTree_succ_intro n_d1_260 n_d1_262
  have n_d3_256 : allTree chk_23m_big 3 256 = true := allTree_succ_intro n_d2_256 n_d2_260
  have n_d1_264 : allTree chk_23m_big 1 264 = true := allTree_succ_intro dr_23m_big_c_264 dr_23m_big_c_265
  have n_d1_266 : allTree chk_23m_big 1 266 = true := allTree_succ_intro dr_23m_big_c_266 dr_23m_big_c_267
  have n_d2_264 : allTree chk_23m_big 2 264 = true := allTree_succ_intro n_d1_264 n_d1_266
  have n_d1_268 : allTree chk_23m_big 1 268 = true := allTree_succ_intro dr_23m_big_c_268 dr_23m_big_c_269
  have n_d1_270 : allTree chk_23m_big 1 270 = true := allTree_succ_intro dr_23m_big_c_270 dr_23m_big_c_271
  have n_d2_268 : allTree chk_23m_big 2 268 = true := allTree_succ_intro n_d1_268 n_d1_270
  have n_d3_264 : allTree chk_23m_big 3 264 = true := allTree_succ_intro n_d2_264 n_d2_268
  have n_d4_256 : allTree chk_23m_big 4 256 = true := allTree_succ_intro n_d3_256 n_d3_264
  have n_d1_272 : allTree chk_23m_big 1 272 = true := allTree_succ_intro dr_23m_big_c_272 dr_23m_big_c_273
  have n_d1_274 : allTree chk_23m_big 1 274 = true := allTree_succ_intro dr_23m_big_c_274 dr_23m_big_c_275
  have n_d2_272 : allTree chk_23m_big 2 272 = true := allTree_succ_intro n_d1_272 n_d1_274
  have n_d1_276 : allTree chk_23m_big 1 276 = true := allTree_succ_intro dr_23m_big_c_276 dr_23m_big_c_277
  have n_d1_278 : allTree chk_23m_big 1 278 = true := allTree_succ_intro dr_23m_big_c_278 dr_23m_big_c_279
  have n_d2_276 : allTree chk_23m_big 2 276 = true := allTree_succ_intro n_d1_276 n_d1_278
  have n_d3_272 : allTree chk_23m_big 3 272 = true := allTree_succ_intro n_d2_272 n_d2_276
  have n_d1_280 : allTree chk_23m_big 1 280 = true := allTree_succ_intro dr_23m_big_c_280 dr_23m_big_c_281
  have n_d1_282 : allTree chk_23m_big 1 282 = true := allTree_succ_intro dr_23m_big_c_282 dr_23m_big_c_283
  have n_d2_280 : allTree chk_23m_big 2 280 = true := allTree_succ_intro n_d1_280 n_d1_282
  have n_d1_284 : allTree chk_23m_big 1 284 = true := allTree_succ_intro dr_23m_big_c_284 dr_23m_big_c_285
  have n_d1_286 : allTree chk_23m_big 1 286 = true := allTree_succ_intro dr_23m_big_c_286 dr_23m_big_c_287
  have n_d2_284 : allTree chk_23m_big 2 284 = true := allTree_succ_intro n_d1_284 n_d1_286
  have n_d3_280 : allTree chk_23m_big 3 280 = true := allTree_succ_intro n_d2_280 n_d2_284
  have n_d4_272 : allTree chk_23m_big 4 272 = true := allTree_succ_intro n_d3_272 n_d3_280
  have n_d5_256 : allTree chk_23m_big 5 256 = true := allTree_succ_intro n_d4_256 n_d4_272
  have n_d1_288 : allTree chk_23m_big 1 288 = true := allTree_succ_intro dr_23m_big_c_288 dr_23m_big_c_289
  have n_d1_290 : allTree chk_23m_big 1 290 = true := allTree_succ_intro dr_23m_big_c_290 dr_23m_big_c_291
  have n_d2_288 : allTree chk_23m_big 2 288 = true := allTree_succ_intro n_d1_288 n_d1_290
  have n_d1_292 : allTree chk_23m_big 1 292 = true := allTree_succ_intro dr_23m_big_c_292 dr_23m_big_c_293
  have n_d1_294 : allTree chk_23m_big 1 294 = true := allTree_succ_intro dr_23m_big_c_294 dr_23m_big_c_295
  have n_d2_292 : allTree chk_23m_big 2 292 = true := allTree_succ_intro n_d1_292 n_d1_294
  have n_d3_288 : allTree chk_23m_big 3 288 = true := allTree_succ_intro n_d2_288 n_d2_292
  have n_d1_296 : allTree chk_23m_big 1 296 = true := allTree_succ_intro dr_23m_big_c_296 dr_23m_big_c_297
  have n_d1_298 : allTree chk_23m_big 1 298 = true := allTree_succ_intro dr_23m_big_c_298 dr_23m_big_c_299
  have n_d2_296 : allTree chk_23m_big 2 296 = true := allTree_succ_intro n_d1_296 n_d1_298
  have n_d1_300 : allTree chk_23m_big 1 300 = true := allTree_succ_intro dr_23m_big_c_300 dr_23m_big_c_301
  have n_d1_302 : allTree chk_23m_big 1 302 = true := allTree_succ_intro dr_23m_big_c_302 dr_23m_big_c_303
  have n_d2_300 : allTree chk_23m_big 2 300 = true := allTree_succ_intro n_d1_300 n_d1_302
  have n_d3_296 : allTree chk_23m_big 3 296 = true := allTree_succ_intro n_d2_296 n_d2_300
  have n_d4_288 : allTree chk_23m_big 4 288 = true := allTree_succ_intro n_d3_288 n_d3_296
  have n_d1_304 : allTree chk_23m_big 1 304 = true := allTree_succ_intro dr_23m_big_c_304 dr_23m_big_c_305
  have n_d1_306 : allTree chk_23m_big 1 306 = true := allTree_succ_intro dr_23m_big_c_306 dr_23m_big_c_307
  have n_d2_304 : allTree chk_23m_big 2 304 = true := allTree_succ_intro n_d1_304 n_d1_306
  have n_d1_308 : allTree chk_23m_big 1 308 = true := allTree_succ_intro dr_23m_big_c_308 dr_23m_big_c_309
  have n_d1_310 : allTree chk_23m_big 1 310 = true := allTree_succ_intro dr_23m_big_c_310 dr_23m_big_c_311
  have n_d2_308 : allTree chk_23m_big 2 308 = true := allTree_succ_intro n_d1_308 n_d1_310
  have n_d3_304 : allTree chk_23m_big 3 304 = true := allTree_succ_intro n_d2_304 n_d2_308
  have n_d1_312 : allTree chk_23m_big 1 312 = true := allTree_succ_intro dr_23m_big_c_312 dr_23m_big_c_313
  have n_d1_314 : allTree chk_23m_big 1 314 = true := allTree_succ_intro dr_23m_big_c_314 dr_23m_big_c_315
  have n_d2_312 : allTree chk_23m_big 2 312 = true := allTree_succ_intro n_d1_312 n_d1_314
  have n_d1_316 : allTree chk_23m_big 1 316 = true := allTree_succ_intro dr_23m_big_c_316 dr_23m_big_c_317
  have n_d1_318 : allTree chk_23m_big 1 318 = true := allTree_succ_intro dr_23m_big_c_318 dr_23m_big_c_319
  have n_d2_316 : allTree chk_23m_big 2 316 = true := allTree_succ_intro n_d1_316 n_d1_318
  have n_d3_312 : allTree chk_23m_big 3 312 = true := allTree_succ_intro n_d2_312 n_d2_316
  have n_d4_304 : allTree chk_23m_big 4 304 = true := allTree_succ_intro n_d3_304 n_d3_312
  have n_d5_288 : allTree chk_23m_big 5 288 = true := allTree_succ_intro n_d4_288 n_d4_304
  have n_d6_256 : allTree chk_23m_big 6 256 = true := allTree_succ_intro n_d5_256 n_d5_288
  have n_d1_320 : allTree chk_23m_big 1 320 = true := allTree_succ_intro dr_23m_big_c_320 dr_23m_big_c_321
  have n_d1_322 : allTree chk_23m_big 1 322 = true := allTree_succ_intro dr_23m_big_c_322 dr_23m_big_c_323
  have n_d2_320 : allTree chk_23m_big 2 320 = true := allTree_succ_intro n_d1_320 n_d1_322
  have n_d1_324 : allTree chk_23m_big 1 324 = true := allTree_succ_intro dr_23m_big_c_324 dr_23m_big_c_325
  have n_d1_326 : allTree chk_23m_big 1 326 = true := allTree_succ_intro dr_23m_big_c_326 dr_23m_big_c_327
  have n_d2_324 : allTree chk_23m_big 2 324 = true := allTree_succ_intro n_d1_324 n_d1_326
  have n_d3_320 : allTree chk_23m_big 3 320 = true := allTree_succ_intro n_d2_320 n_d2_324
  have n_d1_328 : allTree chk_23m_big 1 328 = true := allTree_succ_intro dr_23m_big_c_328 dr_23m_big_c_329
  have n_d1_330 : allTree chk_23m_big 1 330 = true := allTree_succ_intro dr_23m_big_c_330 dr_23m_big_c_331
  have n_d2_328 : allTree chk_23m_big 2 328 = true := allTree_succ_intro n_d1_328 n_d1_330
  have n_d1_332 : allTree chk_23m_big 1 332 = true := allTree_succ_intro dr_23m_big_c_332 dr_23m_big_c_333
  have n_d1_334 : allTree chk_23m_big 1 334 = true := allTree_succ_intro dr_23m_big_c_334 dr_23m_big_c_335
  have n_d2_332 : allTree chk_23m_big 2 332 = true := allTree_succ_intro n_d1_332 n_d1_334
  have n_d3_328 : allTree chk_23m_big 3 328 = true := allTree_succ_intro n_d2_328 n_d2_332
  have n_d4_320 : allTree chk_23m_big 4 320 = true := allTree_succ_intro n_d3_320 n_d3_328
  have n_d1_336 : allTree chk_23m_big 1 336 = true := allTree_succ_intro dr_23m_big_c_336 dr_23m_big_c_337
  have n_d1_338 : allTree chk_23m_big 1 338 = true := allTree_succ_intro dr_23m_big_c_338 dr_23m_big_c_339
  have n_d2_336 : allTree chk_23m_big 2 336 = true := allTree_succ_intro n_d1_336 n_d1_338
  have n_d1_340 : allTree chk_23m_big 1 340 = true := allTree_succ_intro dr_23m_big_c_340 dr_23m_big_c_341
  have n_d1_342 : allTree chk_23m_big 1 342 = true := allTree_succ_intro dr_23m_big_c_342 dr_23m_big_c_343
  have n_d2_340 : allTree chk_23m_big 2 340 = true := allTree_succ_intro n_d1_340 n_d1_342
  have n_d3_336 : allTree chk_23m_big 3 336 = true := allTree_succ_intro n_d2_336 n_d2_340
  have n_d1_344 : allTree chk_23m_big 1 344 = true := allTree_succ_intro dr_23m_big_c_344 dr_23m_big_c_345
  have n_d1_346 : allTree chk_23m_big 1 346 = true := allTree_succ_intro dr_23m_big_c_346 dr_23m_big_c_347
  have n_d2_344 : allTree chk_23m_big 2 344 = true := allTree_succ_intro n_d1_344 n_d1_346
  have n_d1_348 : allTree chk_23m_big 1 348 = true := allTree_succ_intro dr_23m_big_c_348 dr_23m_big_c_349
  have n_d1_350 : allTree chk_23m_big 1 350 = true := allTree_succ_intro dr_23m_big_c_350 dr_23m_big_c_351
  have n_d2_348 : allTree chk_23m_big 2 348 = true := allTree_succ_intro n_d1_348 n_d1_350
  have n_d3_344 : allTree chk_23m_big 3 344 = true := allTree_succ_intro n_d2_344 n_d2_348
  have n_d4_336 : allTree chk_23m_big 4 336 = true := allTree_succ_intro n_d3_336 n_d3_344
  have n_d5_320 : allTree chk_23m_big 5 320 = true := allTree_succ_intro n_d4_320 n_d4_336
  have n_d1_352 : allTree chk_23m_big 1 352 = true := allTree_succ_intro dr_23m_big_c_352 dr_23m_big_c_353
  have n_d1_354 : allTree chk_23m_big 1 354 = true := allTree_succ_intro dr_23m_big_c_354 dr_23m_big_c_355
  have n_d2_352 : allTree chk_23m_big 2 352 = true := allTree_succ_intro n_d1_352 n_d1_354
  have n_d1_356 : allTree chk_23m_big 1 356 = true := allTree_succ_intro dr_23m_big_c_356 dr_23m_big_c_357
  have n_d1_358 : allTree chk_23m_big 1 358 = true := allTree_succ_intro dr_23m_big_c_358 dr_23m_big_c_359
  have n_d2_356 : allTree chk_23m_big 2 356 = true := allTree_succ_intro n_d1_356 n_d1_358
  have n_d3_352 : allTree chk_23m_big 3 352 = true := allTree_succ_intro n_d2_352 n_d2_356
  have n_d1_360 : allTree chk_23m_big 1 360 = true := allTree_succ_intro dr_23m_big_c_360 dr_23m_big_c_361
  have n_d1_362 : allTree chk_23m_big 1 362 = true := allTree_succ_intro dr_23m_big_c_362 dr_23m_big_c_363
  have n_d2_360 : allTree chk_23m_big 2 360 = true := allTree_succ_intro n_d1_360 n_d1_362
  have n_d1_364 : allTree chk_23m_big 1 364 = true := allTree_succ_intro dr_23m_big_c_364 dr_23m_big_c_365
  have n_d1_366 : allTree chk_23m_big 1 366 = true := allTree_succ_intro dr_23m_big_c_366 dr_23m_big_c_367
  have n_d2_364 : allTree chk_23m_big 2 364 = true := allTree_succ_intro n_d1_364 n_d1_366
  have n_d3_360 : allTree chk_23m_big 3 360 = true := allTree_succ_intro n_d2_360 n_d2_364
  have n_d4_352 : allTree chk_23m_big 4 352 = true := allTree_succ_intro n_d3_352 n_d3_360
  have n_d1_368 : allTree chk_23m_big 1 368 = true := allTree_succ_intro dr_23m_big_c_368 dr_23m_big_c_369
  have n_d1_370 : allTree chk_23m_big 1 370 = true := allTree_succ_intro dr_23m_big_c_370 dr_23m_big_c_371
  have n_d2_368 : allTree chk_23m_big 2 368 = true := allTree_succ_intro n_d1_368 n_d1_370
  have n_d1_372 : allTree chk_23m_big 1 372 = true := allTree_succ_intro dr_23m_big_c_372 dr_23m_big_c_373
  have n_d1_374 : allTree chk_23m_big 1 374 = true := allTree_succ_intro dr_23m_big_c_374 dr_23m_big_c_375
  have n_d2_372 : allTree chk_23m_big 2 372 = true := allTree_succ_intro n_d1_372 n_d1_374
  have n_d3_368 : allTree chk_23m_big 3 368 = true := allTree_succ_intro n_d2_368 n_d2_372
  have n_d1_376 : allTree chk_23m_big 1 376 = true := allTree_succ_intro dr_23m_big_c_376 dr_23m_big_c_377
  have n_d1_378 : allTree chk_23m_big 1 378 = true := allTree_succ_intro dr_23m_big_c_378 dr_23m_big_c_379
  have n_d2_376 : allTree chk_23m_big 2 376 = true := allTree_succ_intro n_d1_376 n_d1_378
  have n_d1_380 : allTree chk_23m_big 1 380 = true := allTree_succ_intro dr_23m_big_c_380 dr_23m_big_c_381
  have n_d1_382 : allTree chk_23m_big 1 382 = true := allTree_succ_intro dr_23m_big_c_382 dr_23m_big_c_383
  have n_d2_380 : allTree chk_23m_big 2 380 = true := allTree_succ_intro n_d1_380 n_d1_382
  have n_d3_376 : allTree chk_23m_big 3 376 = true := allTree_succ_intro n_d2_376 n_d2_380
  have n_d4_368 : allTree chk_23m_big 4 368 = true := allTree_succ_intro n_d3_368 n_d3_376
  have n_d5_352 : allTree chk_23m_big 5 352 = true := allTree_succ_intro n_d4_352 n_d4_368
  have n_d6_320 : allTree chk_23m_big 6 320 = true := allTree_succ_intro n_d5_320 n_d5_352
  have n_d7_256 : allTree chk_23m_big 7 256 = true := allTree_succ_intro n_d6_256 n_d6_320
  have n_d1_384 : allTree chk_23m_big 1 384 = true := allTree_succ_intro dr_23m_big_c_384 dr_23m_big_c_385
  have n_d1_386 : allTree chk_23m_big 1 386 = true := allTree_succ_intro dr_23m_big_c_386 dr_23m_big_c_387
  have n_d2_384 : allTree chk_23m_big 2 384 = true := allTree_succ_intro n_d1_384 n_d1_386
  have n_d1_388 : allTree chk_23m_big 1 388 = true := allTree_succ_intro dr_23m_big_c_388 dr_23m_big_c_389
  have n_d1_390 : allTree chk_23m_big 1 390 = true := allTree_succ_intro dr_23m_big_c_390 dr_23m_big_c_391
  have n_d2_388 : allTree chk_23m_big 2 388 = true := allTree_succ_intro n_d1_388 n_d1_390
  have n_d3_384 : allTree chk_23m_big 3 384 = true := allTree_succ_intro n_d2_384 n_d2_388
  have n_d1_392 : allTree chk_23m_big 1 392 = true := allTree_succ_intro dr_23m_big_c_392 dr_23m_big_c_393
  have n_d1_394 : allTree chk_23m_big 1 394 = true := allTree_succ_intro dr_23m_big_c_394 dr_23m_big_c_395
  have n_d2_392 : allTree chk_23m_big 2 392 = true := allTree_succ_intro n_d1_392 n_d1_394
  have n_d1_396 : allTree chk_23m_big 1 396 = true := allTree_succ_intro dr_23m_big_c_396 dr_23m_big_c_397
  have n_d1_398 : allTree chk_23m_big 1 398 = true := allTree_succ_intro dr_23m_big_c_398 dr_23m_big_c_399
  have n_d2_396 : allTree chk_23m_big 2 396 = true := allTree_succ_intro n_d1_396 n_d1_398
  have n_d3_392 : allTree chk_23m_big 3 392 = true := allTree_succ_intro n_d2_392 n_d2_396
  have n_d4_384 : allTree chk_23m_big 4 384 = true := allTree_succ_intro n_d3_384 n_d3_392
  have n_d1_400 : allTree chk_23m_big 1 400 = true := allTree_succ_intro dr_23m_big_c_400 dr_23m_big_c_401
  have n_d1_402 : allTree chk_23m_big 1 402 = true := allTree_succ_intro dr_23m_big_c_402 dr_23m_big_c_403
  have n_d2_400 : allTree chk_23m_big 2 400 = true := allTree_succ_intro n_d1_400 n_d1_402
  have n_d1_404 : allTree chk_23m_big 1 404 = true := allTree_succ_intro dr_23m_big_c_404 dr_23m_big_c_405
  have n_d1_406 : allTree chk_23m_big 1 406 = true := allTree_succ_intro dr_23m_big_c_406 dr_23m_big_c_407
  have n_d2_404 : allTree chk_23m_big 2 404 = true := allTree_succ_intro n_d1_404 n_d1_406
  have n_d3_400 : allTree chk_23m_big 3 400 = true := allTree_succ_intro n_d2_400 n_d2_404
  have n_d1_408 : allTree chk_23m_big 1 408 = true := allTree_succ_intro dr_23m_big_c_408 dr_23m_big_c_409
  have n_d1_410 : allTree chk_23m_big 1 410 = true := allTree_succ_intro dr_23m_big_c_410 dr_23m_big_c_411
  have n_d2_408 : allTree chk_23m_big 2 408 = true := allTree_succ_intro n_d1_408 n_d1_410
  have n_d1_412 : allTree chk_23m_big 1 412 = true := allTree_succ_intro dr_23m_big_c_412 dr_23m_big_c_413
  have n_d1_414 : allTree chk_23m_big 1 414 = true := allTree_succ_intro dr_23m_big_c_414 dr_23m_big_c_415
  have n_d2_412 : allTree chk_23m_big 2 412 = true := allTree_succ_intro n_d1_412 n_d1_414
  have n_d3_408 : allTree chk_23m_big 3 408 = true := allTree_succ_intro n_d2_408 n_d2_412
  have n_d4_400 : allTree chk_23m_big 4 400 = true := allTree_succ_intro n_d3_400 n_d3_408
  have n_d5_384 : allTree chk_23m_big 5 384 = true := allTree_succ_intro n_d4_384 n_d4_400
  have n_d1_416 : allTree chk_23m_big 1 416 = true := allTree_succ_intro dr_23m_big_c_416 dr_23m_big_c_417
  have n_d1_418 : allTree chk_23m_big 1 418 = true := allTree_succ_intro dr_23m_big_c_418 dr_23m_big_c_419
  have n_d2_416 : allTree chk_23m_big 2 416 = true := allTree_succ_intro n_d1_416 n_d1_418
  have n_d1_420 : allTree chk_23m_big 1 420 = true := allTree_succ_intro dr_23m_big_c_420 dr_23m_big_c_421
  have n_d1_422 : allTree chk_23m_big 1 422 = true := allTree_succ_intro dr_23m_big_c_422 dr_23m_big_c_423
  have n_d2_420 : allTree chk_23m_big 2 420 = true := allTree_succ_intro n_d1_420 n_d1_422
  have n_d3_416 : allTree chk_23m_big 3 416 = true := allTree_succ_intro n_d2_416 n_d2_420
  have n_d1_424 : allTree chk_23m_big 1 424 = true := allTree_succ_intro dr_23m_big_c_424 dr_23m_big_c_425
  have n_d1_426 : allTree chk_23m_big 1 426 = true := allTree_succ_intro dr_23m_big_c_426 dr_23m_big_c_427
  have n_d2_424 : allTree chk_23m_big 2 424 = true := allTree_succ_intro n_d1_424 n_d1_426
  have n_d1_428 : allTree chk_23m_big 1 428 = true := allTree_succ_intro dr_23m_big_c_428 dr_23m_big_c_429
  have n_d1_430 : allTree chk_23m_big 1 430 = true := allTree_succ_intro dr_23m_big_c_430 dr_23m_big_c_431
  have n_d2_428 : allTree chk_23m_big 2 428 = true := allTree_succ_intro n_d1_428 n_d1_430
  have n_d3_424 : allTree chk_23m_big 3 424 = true := allTree_succ_intro n_d2_424 n_d2_428
  have n_d4_416 : allTree chk_23m_big 4 416 = true := allTree_succ_intro n_d3_416 n_d3_424
  have n_d1_432 : allTree chk_23m_big 1 432 = true := allTree_succ_intro dr_23m_big_c_432 dr_23m_big_c_433
  have n_d1_434 : allTree chk_23m_big 1 434 = true := allTree_succ_intro dr_23m_big_c_434 dr_23m_big_c_435
  have n_d2_432 : allTree chk_23m_big 2 432 = true := allTree_succ_intro n_d1_432 n_d1_434
  have n_d1_436 : allTree chk_23m_big 1 436 = true := allTree_succ_intro dr_23m_big_c_436 dr_23m_big_c_437
  have n_d1_438 : allTree chk_23m_big 1 438 = true := allTree_succ_intro dr_23m_big_c_438 dr_23m_big_c_439
  have n_d2_436 : allTree chk_23m_big 2 436 = true := allTree_succ_intro n_d1_436 n_d1_438
  have n_d3_432 : allTree chk_23m_big 3 432 = true := allTree_succ_intro n_d2_432 n_d2_436
  have n_d1_440 : allTree chk_23m_big 1 440 = true := allTree_succ_intro dr_23m_big_c_440 dr_23m_big_c_441
  have n_d1_442 : allTree chk_23m_big 1 442 = true := allTree_succ_intro dr_23m_big_c_442 dr_23m_big_c_443
  have n_d2_440 : allTree chk_23m_big 2 440 = true := allTree_succ_intro n_d1_440 n_d1_442
  have n_d1_444 : allTree chk_23m_big 1 444 = true := allTree_succ_intro dr_23m_big_c_444 dr_23m_big_c_445
  have n_d1_446 : allTree chk_23m_big 1 446 = true := allTree_succ_intro dr_23m_big_c_446 dr_23m_big_c_447
  have n_d2_444 : allTree chk_23m_big 2 444 = true := allTree_succ_intro n_d1_444 n_d1_446
  have n_d3_440 : allTree chk_23m_big 3 440 = true := allTree_succ_intro n_d2_440 n_d2_444
  have n_d4_432 : allTree chk_23m_big 4 432 = true := allTree_succ_intro n_d3_432 n_d3_440
  have n_d5_416 : allTree chk_23m_big 5 416 = true := allTree_succ_intro n_d4_416 n_d4_432
  have n_d6_384 : allTree chk_23m_big 6 384 = true := allTree_succ_intro n_d5_384 n_d5_416
  have n_d1_448 : allTree chk_23m_big 1 448 = true := allTree_succ_intro dr_23m_big_c_448 dr_23m_big_c_449
  have n_d1_450 : allTree chk_23m_big 1 450 = true := allTree_succ_intro dr_23m_big_c_450 dr_23m_big_c_451
  have n_d2_448 : allTree chk_23m_big 2 448 = true := allTree_succ_intro n_d1_448 n_d1_450
  have n_d1_452 : allTree chk_23m_big 1 452 = true := allTree_succ_intro dr_23m_big_c_452 dr_23m_big_c_453
  have n_d1_454 : allTree chk_23m_big 1 454 = true := allTree_succ_intro dr_23m_big_c_454 dr_23m_big_c_455
  have n_d2_452 : allTree chk_23m_big 2 452 = true := allTree_succ_intro n_d1_452 n_d1_454
  have n_d3_448 : allTree chk_23m_big 3 448 = true := allTree_succ_intro n_d2_448 n_d2_452
  have n_d1_456 : allTree chk_23m_big 1 456 = true := allTree_succ_intro dr_23m_big_c_456 dr_23m_big_c_457
  have n_d1_458 : allTree chk_23m_big 1 458 = true := allTree_succ_intro dr_23m_big_c_458 dr_23m_big_c_459
  have n_d2_456 : allTree chk_23m_big 2 456 = true := allTree_succ_intro n_d1_456 n_d1_458
  have n_d1_460 : allTree chk_23m_big 1 460 = true := allTree_succ_intro dr_23m_big_c_460 dr_23m_big_c_461
  have n_d1_462 : allTree chk_23m_big 1 462 = true := allTree_succ_intro dr_23m_big_c_462 dr_23m_big_c_463
  have n_d2_460 : allTree chk_23m_big 2 460 = true := allTree_succ_intro n_d1_460 n_d1_462
  have n_d3_456 : allTree chk_23m_big 3 456 = true := allTree_succ_intro n_d2_456 n_d2_460
  have n_d4_448 : allTree chk_23m_big 4 448 = true := allTree_succ_intro n_d3_448 n_d3_456
  have n_d1_464 : allTree chk_23m_big 1 464 = true := allTree_succ_intro dr_23m_big_c_464 dr_23m_big_c_465
  have n_d1_466 : allTree chk_23m_big 1 466 = true := allTree_succ_intro dr_23m_big_c_466 dr_23m_big_c_467
  have n_d2_464 : allTree chk_23m_big 2 464 = true := allTree_succ_intro n_d1_464 n_d1_466
  have n_d1_468 : allTree chk_23m_big 1 468 = true := allTree_succ_intro dr_23m_big_c_468 dr_23m_big_c_469
  have n_d1_470 : allTree chk_23m_big 1 470 = true := allTree_succ_intro dr_23m_big_c_470 dr_23m_big_c_471
  have n_d2_468 : allTree chk_23m_big 2 468 = true := allTree_succ_intro n_d1_468 n_d1_470
  have n_d3_464 : allTree chk_23m_big 3 464 = true := allTree_succ_intro n_d2_464 n_d2_468
  have n_d1_472 : allTree chk_23m_big 1 472 = true := allTree_succ_intro dr_23m_big_c_472 dr_23m_big_c_473
  have n_d1_474 : allTree chk_23m_big 1 474 = true := allTree_succ_intro dr_23m_big_c_474 dr_23m_big_c_475
  have n_d2_472 : allTree chk_23m_big 2 472 = true := allTree_succ_intro n_d1_472 n_d1_474
  have n_d1_476 : allTree chk_23m_big 1 476 = true := allTree_succ_intro dr_23m_big_c_476 dr_23m_big_c_477
  have n_d1_478 : allTree chk_23m_big 1 478 = true := allTree_succ_intro dr_23m_big_c_478 dr_23m_big_c_479
  have n_d2_476 : allTree chk_23m_big 2 476 = true := allTree_succ_intro n_d1_476 n_d1_478
  have n_d3_472 : allTree chk_23m_big 3 472 = true := allTree_succ_intro n_d2_472 n_d2_476
  have n_d4_464 : allTree chk_23m_big 4 464 = true := allTree_succ_intro n_d3_464 n_d3_472
  have n_d5_448 : allTree chk_23m_big 5 448 = true := allTree_succ_intro n_d4_448 n_d4_464
  have n_d1_480 : allTree chk_23m_big 1 480 = true := allTree_succ_intro dr_23m_big_c_480 dr_23m_big_c_481
  have n_d1_482 : allTree chk_23m_big 1 482 = true := allTree_succ_intro dr_23m_big_c_482 dr_23m_big_c_483
  have n_d2_480 : allTree chk_23m_big 2 480 = true := allTree_succ_intro n_d1_480 n_d1_482
  have n_d1_484 : allTree chk_23m_big 1 484 = true := allTree_succ_intro dr_23m_big_c_484 dr_23m_big_c_485
  have n_d1_486 : allTree chk_23m_big 1 486 = true := allTree_succ_intro dr_23m_big_c_486 dr_23m_big_c_487
  have n_d2_484 : allTree chk_23m_big 2 484 = true := allTree_succ_intro n_d1_484 n_d1_486
  have n_d3_480 : allTree chk_23m_big 3 480 = true := allTree_succ_intro n_d2_480 n_d2_484
  have n_d1_488 : allTree chk_23m_big 1 488 = true := allTree_succ_intro dr_23m_big_c_488 dr_23m_big_c_489
  have n_d1_490 : allTree chk_23m_big 1 490 = true := allTree_succ_intro dr_23m_big_c_490 dr_23m_big_c_491
  have n_d2_488 : allTree chk_23m_big 2 488 = true := allTree_succ_intro n_d1_488 n_d1_490
  have n_d1_492 : allTree chk_23m_big 1 492 = true := allTree_succ_intro dr_23m_big_c_492 dr_23m_big_c_493
  have n_d1_494 : allTree chk_23m_big 1 494 = true := allTree_succ_intro dr_23m_big_c_494 dr_23m_big_c_495
  have n_d2_492 : allTree chk_23m_big 2 492 = true := allTree_succ_intro n_d1_492 n_d1_494
  have n_d3_488 : allTree chk_23m_big 3 488 = true := allTree_succ_intro n_d2_488 n_d2_492
  have n_d4_480 : allTree chk_23m_big 4 480 = true := allTree_succ_intro n_d3_480 n_d3_488
  have n_d1_496 : allTree chk_23m_big 1 496 = true := allTree_succ_intro dr_23m_big_c_496 dr_23m_big_c_497
  have n_d1_498 : allTree chk_23m_big 1 498 = true := allTree_succ_intro dr_23m_big_c_498 dr_23m_big_c_499
  have n_d2_496 : allTree chk_23m_big 2 496 = true := allTree_succ_intro n_d1_496 n_d1_498
  have n_d1_500 : allTree chk_23m_big 1 500 = true := allTree_succ_intro dr_23m_big_c_500 dr_23m_big_c_501
  have n_d1_502 : allTree chk_23m_big 1 502 = true := allTree_succ_intro dr_23m_big_c_502 dr_23m_big_c_503
  have n_d2_500 : allTree chk_23m_big 2 500 = true := allTree_succ_intro n_d1_500 n_d1_502
  have n_d3_496 : allTree chk_23m_big 3 496 = true := allTree_succ_intro n_d2_496 n_d2_500
  have n_d1_504 : allTree chk_23m_big 1 504 = true := allTree_succ_intro dr_23m_big_c_504 dr_23m_big_c_505
  have n_d1_506 : allTree chk_23m_big 1 506 = true := allTree_succ_intro dr_23m_big_c_506 dr_23m_big_c_507
  have n_d2_504 : allTree chk_23m_big 2 504 = true := allTree_succ_intro n_d1_504 n_d1_506
  have n_d1_508 : allTree chk_23m_big 1 508 = true := allTree_succ_intro dr_23m_big_c_508 dr_23m_big_c_509
  have n_d1_510 : allTree chk_23m_big 1 510 = true := allTree_succ_intro dr_23m_big_c_510 dr_23m_big_c_511
  have n_d2_508 : allTree chk_23m_big 2 508 = true := allTree_succ_intro n_d1_508 n_d1_510
  have n_d3_504 : allTree chk_23m_big 3 504 = true := allTree_succ_intro n_d2_504 n_d2_508
  have n_d4_496 : allTree chk_23m_big 4 496 = true := allTree_succ_intro n_d3_496 n_d3_504
  have n_d5_480 : allTree chk_23m_big 5 480 = true := allTree_succ_intro n_d4_480 n_d4_496
  have n_d6_448 : allTree chk_23m_big 6 448 = true := allTree_succ_intro n_d5_448 n_d5_480
  have n_d7_384 : allTree chk_23m_big 7 384 = true := allTree_succ_intro n_d6_384 n_d6_448
  have n_d8_256 : allTree chk_23m_big 8 256 = true := allTree_succ_intro n_d7_256 n_d7_384
  have n_d9_0 : allTree chk_23m_big 9 0 = true := allTree_succ_intro n_d8_0 n_d8_256
  have n_d1_512 : allTree chk_23m_big 1 512 = true := allTree_succ_intro dr_23m_big_c_512 dr_23m_big_c_513
  have n_d1_514 : allTree chk_23m_big 1 514 = true := allTree_succ_intro dr_23m_big_c_514 dr_23m_big_c_515
  have n_d2_512 : allTree chk_23m_big 2 512 = true := allTree_succ_intro n_d1_512 n_d1_514
  have n_d1_516 : allTree chk_23m_big 1 516 = true := allTree_succ_intro dr_23m_big_c_516 dr_23m_big_c_517
  have n_d1_518 : allTree chk_23m_big 1 518 = true := allTree_succ_intro dr_23m_big_c_518 dr_23m_big_c_519
  have n_d2_516 : allTree chk_23m_big 2 516 = true := allTree_succ_intro n_d1_516 n_d1_518
  have n_d3_512 : allTree chk_23m_big 3 512 = true := allTree_succ_intro n_d2_512 n_d2_516
  have n_d1_520 : allTree chk_23m_big 1 520 = true := allTree_succ_intro dr_23m_big_c_520 dr_23m_big_c_521
  have n_d1_522 : allTree chk_23m_big 1 522 = true := allTree_succ_intro dr_23m_big_c_522 dr_23m_big_c_523
  have n_d2_520 : allTree chk_23m_big 2 520 = true := allTree_succ_intro n_d1_520 n_d1_522
  have n_d1_524 : allTree chk_23m_big 1 524 = true := allTree_succ_intro dr_23m_big_c_524 dr_23m_big_c_525
  have n_d1_526 : allTree chk_23m_big 1 526 = true := allTree_succ_intro dr_23m_big_c_526 dr_23m_big_c_527
  have n_d2_524 : allTree chk_23m_big 2 524 = true := allTree_succ_intro n_d1_524 n_d1_526
  have n_d3_520 : allTree chk_23m_big 3 520 = true := allTree_succ_intro n_d2_520 n_d2_524
  have n_d4_512 : allTree chk_23m_big 4 512 = true := allTree_succ_intro n_d3_512 n_d3_520
  have n_d1_528 : allTree chk_23m_big 1 528 = true := allTree_succ_intro dr_23m_big_c_528 dr_23m_big_c_529
  have n_d1_530 : allTree chk_23m_big 1 530 = true := allTree_succ_intro dr_23m_big_c_530 dr_23m_big_c_531
  have n_d2_528 : allTree chk_23m_big 2 528 = true := allTree_succ_intro n_d1_528 n_d1_530
  have n_d1_532 : allTree chk_23m_big 1 532 = true := allTree_succ_intro dr_23m_big_c_532 dr_23m_big_c_533
  have n_d1_534 : allTree chk_23m_big 1 534 = true := allTree_succ_intro dr_23m_big_c_534 dr_23m_big_c_535
  have n_d2_532 : allTree chk_23m_big 2 532 = true := allTree_succ_intro n_d1_532 n_d1_534
  have n_d3_528 : allTree chk_23m_big 3 528 = true := allTree_succ_intro n_d2_528 n_d2_532
  have n_d1_536 : allTree chk_23m_big 1 536 = true := allTree_succ_intro dr_23m_big_c_536 dr_23m_big_c_537
  have n_d1_538 : allTree chk_23m_big 1 538 = true := allTree_succ_intro dr_23m_big_c_538 dr_23m_big_c_539
  have n_d2_536 : allTree chk_23m_big 2 536 = true := allTree_succ_intro n_d1_536 n_d1_538
  have n_d1_540 : allTree chk_23m_big 1 540 = true := allTree_succ_intro dr_23m_big_c_540 dr_23m_big_c_541
  have n_d1_542 : allTree chk_23m_big 1 542 = true := allTree_succ_intro dr_23m_big_c_542 dr_23m_big_c_543
  have n_d2_540 : allTree chk_23m_big 2 540 = true := allTree_succ_intro n_d1_540 n_d1_542
  have n_d3_536 : allTree chk_23m_big 3 536 = true := allTree_succ_intro n_d2_536 n_d2_540
  have n_d4_528 : allTree chk_23m_big 4 528 = true := allTree_succ_intro n_d3_528 n_d3_536
  have n_d5_512 : allTree chk_23m_big 5 512 = true := allTree_succ_intro n_d4_512 n_d4_528
  have n_d1_544 : allTree chk_23m_big 1 544 = true := allTree_succ_intro dr_23m_big_c_544 dr_23m_big_c_545
  have n_d1_546 : allTree chk_23m_big 1 546 = true := allTree_succ_intro dr_23m_big_c_546 dr_23m_big_c_547
  have n_d2_544 : allTree chk_23m_big 2 544 = true := allTree_succ_intro n_d1_544 n_d1_546
  have n_d1_548 : allTree chk_23m_big 1 548 = true := allTree_succ_intro dr_23m_big_c_548 dr_23m_big_c_549
  have n_d1_550 : allTree chk_23m_big 1 550 = true := allTree_succ_intro dr_23m_big_c_550 dr_23m_big_c_551
  have n_d2_548 : allTree chk_23m_big 2 548 = true := allTree_succ_intro n_d1_548 n_d1_550
  have n_d3_544 : allTree chk_23m_big 3 544 = true := allTree_succ_intro n_d2_544 n_d2_548
  have n_d1_552 : allTree chk_23m_big 1 552 = true := allTree_succ_intro dr_23m_big_c_552 dr_23m_big_c_553
  have n_d1_554 : allTree chk_23m_big 1 554 = true := allTree_succ_intro dr_23m_big_c_554 dr_23m_big_c_555
  have n_d2_552 : allTree chk_23m_big 2 552 = true := allTree_succ_intro n_d1_552 n_d1_554
  have n_d1_556 : allTree chk_23m_big 1 556 = true := allTree_succ_intro dr_23m_big_c_556 dr_23m_big_c_557
  have n_d1_558 : allTree chk_23m_big 1 558 = true := allTree_succ_intro dr_23m_big_c_558 dr_23m_big_c_559
  have n_d2_556 : allTree chk_23m_big 2 556 = true := allTree_succ_intro n_d1_556 n_d1_558
  have n_d3_552 : allTree chk_23m_big 3 552 = true := allTree_succ_intro n_d2_552 n_d2_556
  have n_d4_544 : allTree chk_23m_big 4 544 = true := allTree_succ_intro n_d3_544 n_d3_552
  have n_d1_560 : allTree chk_23m_big 1 560 = true := allTree_succ_intro dr_23m_big_c_560 dr_23m_big_c_561
  have n_d2_560 : allTree chk_23m_big 2 560 = true := allTree_succ_intro n_d1_560 dr_23m_big_emp_d1_562
  have n_d3_560 : allTree chk_23m_big 3 560 = true := allTree_succ_intro n_d2_560 dr_23m_big_emp_d2_564
  have n_d4_560 : allTree chk_23m_big 4 560 = true := allTree_succ_intro n_d3_560 dr_23m_big_emp_d3_568
  have n_d5_544 : allTree chk_23m_big 5 544 = true := allTree_succ_intro n_d4_544 n_d4_560
  have n_d6_512 : allTree chk_23m_big 6 512 = true := allTree_succ_intro n_d5_512 n_d5_544
  have n_d7_512 : allTree chk_23m_big 7 512 = true := allTree_succ_intro n_d6_512 dr_23m_big_emp_d6_576
  have n_d8_512 : allTree chk_23m_big 8 512 = true := allTree_succ_intro n_d7_512 dr_23m_big_emp_d7_640
  have n_d9_512 : allTree chk_23m_big 9 512 = true := allTree_succ_intro n_d8_512 dr_23m_big_emp_d8_768
  have n_d10_0 : allTree chk_23m_big 10 0 = true := allTree_succ_intro n_d9_0 n_d9_512
  exact n_d10_0

private def ksB_23m_sm0 : List (ℕ × ℕ) := [(2, 3), (3, 1), (4, 3), (5, 1), (6, 3), (7, 1), (8, 3), (9, 1), (10, 3), (11, 1), (12, 3), (13, 2), (14, 3), (15, 2), (16, 3), (17, 2), (18, 3), (19, 2), (20, 3), (21, 2), (22, 3), (23, 35), (24, 3), (25, 18), (26, 3), (27, 13), (28, 3), (29, 10), (30, 3), (31, 9), (32, 3), (33, 8), (34, 3), (35, 7), (36, 3), (37, 7), (38, 3), (39, 6), (40, 3), (41, 6), (42, 3), (43, 6), (44, 76), (45, 6), (46, 35), (47, 5), (48, 24), (49, 5), (50, 18), (51, 5), (52, 15), (53, 5), (54, 13), (55, 5), (56, 12), (57, 5), (58, 10), (59, 5), (60, 10), (61, 5), (62, 9), (63, 5), (64, 8), (65, 130)]
private lemma ksB_23m_sm0_sort : strictSorted (ksB_23m_sm0.map Prod.fst) = true := by decide
private lemma ksB_23m_sm0_ok : ksB_23m_sm0.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 23 false kb.2 kb.1) = true := by decide

private def chk_23m_sm0 (j : ℕ) : Bool := checkDRChunk 23 false mac_23m ksB_23m_sm0 32 5 (j * 2 ^ 5)
private lemma dr_23m_sm0_ok : allTree chk_23m_sm0 2 0 = true := by decide

private def ksB_23m_sm1 : List (ℕ × ℕ) := [(66, 8), (67, 54), (68, 8), (69, 35), (70, 7), (71, 26), (72, 7), (73, 21), (74, 7), (75, 18), (76, 7), (77, 16), (78, 6), (79, 14), (80, 6), (81, 13), (82, 6), (83, 12), (84, 6), (85, 11), (86, 205), (87, 10), (88, 76), (89, 10), (90, 47), (91, 9), (92, 35), (93, 9), (94, 28), (95, 9), (96, 24), (97, 8), (98, 20), (99, 8), (100, 18), (101, 8), (102, 16), (103, 7), (104, 15), (105, 7), (106, 14), (107, 318), (108, 13), (109, 101), (110, 12), (111, 61), (112, 12), (113, 44), (114, 11), (115, 35), (116, 10), (117, 29), (118, 10), (119, 25), (120, 10), (121, 22), (122, 9), (123, 20), (124, 9), (125, 18), (126, 9), (127, 17), (128, 505), (129, 16)]
private lemma ksB_23m_sm1_sort : strictSorted (ksB_23m_sm1.map Prod.fst) = true := by decide
private lemma ksB_23m_sm1_ok : ksB_23m_sm1.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 23 false kb.2 kb.1) = true := by decide

private def chk_23m_sm1 (j : ℕ) : Bool := checkDRChunk 23 false mac_23m ksB_23m_sm1 32 5 (j * 2 ^ 5)
private lemma dr_23m_sm1_ok : allTree chk_23m_sm1 3 0 = true := by decide

private def ksB_23m_sm2 : List (ℕ × ℕ) := [(130, 130), (131, 15), (132, 76), (133, 14), (134, 54), (135, 13), (136, 42), (137, 12), (138, 35), (139, 12), (140, 30), (141, 11), (142, 26), (143, 11), (144, 24), (145, 10), (146, 21), (147, 10), (148, 20), (150, 18), (151, 164), (152, 17), (153, 92), (154, 16), (155, 64), (156, 15), (157, 50), (158, 14), (159, 41), (160, 14), (161, 35), (162, 13), (163, 31), (164, 12), (165, 27), (166, 12), (167, 25), (168, 12), (169, 23), (171, 21), (172, 205), (173, 19), (174, 110), (175, 18), (176, 76), (177, 17), (178, 58), (179, 16), (180, 47), (181, 15), (182, 40), (183, 15), (184, 35), (185, 14), (186, 31), (187, 13), (188, 28), (189, 13), (190, 26), (192, 24), (193, 256), (194, 22), (195, 130), (196, 20)]
private lemma ksB_23m_sm2_sort : strictSorted (ksB_23m_sm2.map Prod.fst) = true := by decide
private lemma ksB_23m_sm2_ok : ksB_23m_sm2.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 23 false kb.2 kb.1) = true := by decide

private def chk_23m_sm2 (j : ℕ) : Bool := checkDRChunk 23 false mac_23m ksB_23m_sm2 32 5 (j * 2 ^ 5)
private lemma dr_23m_sm2_ok : allTree chk_23m_sm2 2 0 = true := by decide

private def ksB_23m_sm3 : List (ℕ × ℕ) := [(197, 88), (198, 19), (199, 67), (200, 18), (201, 54), (202, 17), (203, 46), (204, 16), (205, 39), (206, 16), (207, 35), (208, 15), (209, 31), (210, 14), (211, 29), (212, 14), (213, 26), (214, 318), (215, 24), (216, 152), (217, 23), (218, 101), (219, 21), (220, 76), (221, 20), (222, 61), (223, 19), (224, 51), (225, 18), (226, 44), (227, 17), (228, 39), (229, 17), (230, 35), (231, 16), (232, 32), (233, 15), (234, 29), (235, 398), (236, 27), (237, 177), (238, 25), (239, 115), (240, 24), (241, 85), (242, 22), (243, 68), (244, 21), (245, 57), (246, 20), (247, 49), (248, 19), (249, 43), (250, 18)]
private lemma ksB_23m_sm3_sort : strictSorted (ksB_23m_sm3.map Prod.fst) = true := by decide
private lemma ksB_23m_sm3_ok : ksB_23m_sm3.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 23 false kb.2 kb.1) = true := by decide

private def chk_23m_sm3 (j : ℕ) : Bool := checkDRChunk 23 false mac_23m ksB_23m_sm3 32 5 (j * 2 ^ 5)
private lemma dr_23m_sm3_ok : allTree chk_23m_sm3 3 0 = true := by decide
private def cov_23m_fn : ℕ → Bool := checkKsCover 2 250 [ksB_23m_big, ksB_23m_sm0, ksB_23m_sm1, ksB_23m_sm2, ksB_23m_sm3]
private lemma cov_23m_c0 : allTree cov_23m_fn 6 0 = true := by decide
private lemma cov_23m_c1 : allTree cov_23m_fn 6 64 = true := by decide
private lemma cov_23m_c2 : allTree cov_23m_fn 6 128 = true := by decide
private lemma cov_23m_c3 : allTree cov_23m_fn 6 192 = true := by decide
private lemma cov_23m_c4 : allTree cov_23m_fn 6 256 = true := by decide
private lemma cov_23m_c5 : allTree cov_23m_fn 6 320 = true := by decide
private lemma cov_23m_c6 : allTree cov_23m_fn 6 384 = true := by decide
private lemma cov_23m_c7 : allTree cov_23m_fn 6 448 = true := by decide

private lemma cov_23m_ok : allTree cov_23m_fn 9 0 = true := by
  have g0 := allTree_succ_intro cov_23m_c0 cov_23m_c1
  have g1 := allTree_succ_intro cov_23m_c2 cov_23m_c3
  have g2 := allTree_succ_intro cov_23m_c4 cov_23m_c5
  have g3 := allTree_succ_intro cov_23m_c6 cov_23m_c7
  exact allTree_succ_intro (allTree_succ_intro g0 g1) (allTree_succ_intro g2 g3)


private lemma dr_23m_range_empty :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 23 (-1) k → False := by
  intro k hk_lo hk_hi c
  obtain ⟨L, hL_mem, ⟨k', B⟩, hkb_mem, hfst⟩ :=
    checkKsCover_mem (sublists := [ksB_23m_big, ksB_23m_sm0, ksB_23m_sm1, ksB_23m_sm2, ksB_23m_sm3]) cov_23m_ok hk_lo hk_hi (by omega)
  dsimp at hfst; subst hfst
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL_mem
  rcases hL_mem with rfl | rfl | rfl | rfl | rfl
  · exact checkDRList_sound (a := 23) (k_hi := 250) (dOdd := 5) (dChunks := 10)
      (b := (-1)) (macT := mac_23m) (ksB := ksB_23m_big) (blocks := 32)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_23m check_mac_23m ksB_23m_big_sort ksB_23m_big_ok dr_23m_big_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 23) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := (-1)) (macT := mac_23m) (ksB := ksB_23m_sm0) (blocks := 32)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_23m check_mac_23m ksB_23m_sm0_sort ksB_23m_sm0_ok dr_23m_sm0_ok hkb_mem c
  · exact checkDRList_sound (a := 23) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := (-1)) (macT := mac_23m) (ksB := ksB_23m_sm1) (blocks := 32)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_23m check_mac_23m ksB_23m_sm1_sort ksB_23m_sm1_ok dr_23m_sm1_ok hkb_mem c
  · exact checkDRList_sound (a := 23) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := (-1)) (macT := mac_23m) (ksB := ksB_23m_sm2) (blocks := 32)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_23m check_mac_23m ksB_23m_sm2_sort ksB_23m_sm2_ok dr_23m_sm2_ok hkb_mem c
  · exact checkDRList_sound (a := 23) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := (-1)) (macT := mac_23m) (ksB := ksB_23m_sm3) (blocks := 32)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_23m check_mac_23m ksB_23m_sm3_sort ksB_23m_sm3_ok dr_23m_sm3_ok hkb_mem c

private def mac_25p (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) ((5, 19531250, 79613)) ((2, 10000, 119))) (cond (Nat.ble r 6) ((3, 125000, 2463)) ((3, 31250, 863)))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) ((5, 19531250, 689963)) ((4, 781250, 33713))) (cond (Nat.ble r 14) ((5, 19531250, 995163)) ((2, 2500, 147))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) ((4, 781250, 52013)) ((2, 1250, 93))) (cond (Nat.ble r 22) ((3, 31250, 2569)) ((2, 1250, 113)))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) ((5, 78125000, 7642663)) ((5, 19531250, 2063519))) (cond (Nat.ble r 30) ((5, 19531250, 2215863)) ((4, 781250, 94769)))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) ((5, 19531250, 2521019)) ((5, 19531250, 2673913))) (cond (Nat.ble r 38) ((2, 10000, 1447)) ((3, 31250, 4769)))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) ((5, 19531250, 3131369)) ((4, 781250, 131369))) (cond (Nat.ble r 46) ((4, 781250, 137463)) ((2, 5000, 919))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) ((4, 781250, 149669)) ((3, 62500, 12463))) (cond (Nat.ble r 54) ((2, 1250, 259)) ((2, 1250, 269)))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) ((4, 6250000, 1392663)) ((4, 781250, 180197))) (cond (Nat.ble r 62) ((5, 19531250, 4657269)) ((3, 31250, 7697))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) ((4, 781250, 198497)) ((4, 781250, 204613))) (cond (Nat.ble r 70) ((5, 19531250, 5267663)) ((2, 1250, 347)))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) ((4, 781250, 222911)) ((3, 31250, 9161))) (cond (Nat.ble r 78) ((4, 781250, 235119)) ((1, 800, 247))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) ((3, 31250, 9893)) ((2, 2500, 811))) (cond (Nat.ble r 86) ((3, 62500, 20763)) ((1, 50, 17)))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) ((7, 12207031250, 4245923913)) ((5, 39062500, 13892663))) (cond (Nat.ble r 94) ((4, 781250, 283947)) ((4, 1562500, 580163)))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) ((5, 39062500, 14807663)) ((4, 781250, 302269))) (cond (Nat.ble r 102) ((4, 781250, 308363)) ((3, 62500, 25163)))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) ((5, 39062500, 16028363)) ((4, 1562500, 653363))) (cond (Nat.ble r 110) ((3, 31250, 13311)) ((4, 781250, 338913))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) ((4, 1562500, 689963)) ((2, 5000, 2247))) (cond (Nat.ble r 118) ((2, 2500, 1143)) ((2, 2500, 1163)))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) ((6, 488281250, 230872113)) ((4, 1562500, 751019))) (cond (Nat.ble r 126) ((5, 39062500, 19080163)) ((3, 62500, 31019)))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) ((4, 1562500, 787619)) ((3, 31250, 15997))) (cond (Nat.ble r 134) ((4, 781250, 406019)) ((2, 2500, 1319)))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) ((4, 1562500, 836447)) ((3, 62500, 33947))) (cond (Nat.ble r 142) ((4, 1562500, 860863)) ((3, 31250, 17463))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) ((3, 62500, 35411)) ((1, 1600, 919))) (cond (Nat.ble r 150) ((2, 5000, 2911)) ((1, 100, 59)))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) ((6, 488281250, 291907269)) ((4, 3125000, 1892663))) (cond (Nat.ble r 158) ((4, 1562500, 958519)) ((3, 125000, 77663)))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) ((4, 3125000, 1965863)) ((4, 1562500, 995163))) (cond (Nat.ble r 166) ((3, 31250, 20147)) ((2, 5000, 3263)))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) ((4, 3125000, 2063519)) ((3, 125000, 83519))) (cond (Nat.ble r 174) ((3, 62500, 42247)) ((3, 31250, 21369))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) ((3, 125000, 86447)) ((4, 781250, 546413))) (cond (Nat.ble r 182) ((1, 3200, 2263)) ((1, 200, 143)))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) ((5, 19531250, 14117697)) ((3, 250000, 182663))) (cond (Nat.ble r 190) ((4, 3125000, 2307663)) ((2, 10000, 7463))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) ((3, 250000, 188519)) ((3, 62500, 47619))) (cond (Nat.ble r 198) ((4, 1562500, 1202663)) ((1, 400, 311)))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) ((3, 500000, 392663)) ((2, 20000, 15863))) (cond (Nat.ble r 206) ((3, 125000, 100119)) ((2, 1250, 1011))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) ((2, 40000, 32663)) ((3, 31250, 25763))) (cond (Nat.ble r 214) ((4, 781250, 650163)) ((0, 256, 215)))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) ((6, 976562500, 827955163)) ((6, 488281250, 417798913))) (cond (Nat.ble r 222) ((3, 250000, 215863)) ((5, 19531250, 17017663)))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) ((6, 488281250, 429236413)) ((3, 125000, 110863))) (cond (Nat.ble r 230) ((3, 62500, 55919)) ((4, 781250, 705163)))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) ((6, 488281250, 444495163)) ((5, 19531250, 17932663))) (cond (Nat.ble r 238) ((2, 20000, 18519)) ((3, 62500, 58363))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) ((5, 19531250, 18390163)) ((3, 31250, 29669))) (cond (Nat.ble r 246) ((3, 31250, 29913)) ((3, 31250, 30163)))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) ((5, 39062500, 38001019)) ((5, 19531250, 19153363))) (cond (Nat.ble r 254) ((6, 488281250, 482642663)) ((4, 781250, 778363))))))))
private lemma check_mac_25p : checkMacTable 25 true mac_25p = true := by decide
private lemma hpow_25p : fastPowR 25 10 250 < (((2 ^ 256) ^ 2) ^ 2) ^ 2 := by decide


private def ksB_25p_big : List (ℕ × ℕ) := [(132, 694), (205, 1248)]
private lemma ksB_25p_big_sort : strictSorted (ksB_25p_big.map Prod.fst) = true := by decide
private lemma ksB_25p_big_ok : ksB_25p_big.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 5 * 2 ^ 5)) &&
    checkBmin2048 25 true kb.2 kb.1) = true := by decide

private def chk_25p_big (j : ℕ) : Bool := checkDRChunk 25 true mac_25p ksB_25p_big 32 5 (j * 2 ^ 5)
private lemma dr_25p_big_c_0 : allTree chk_25p_big 0 0 = true := by decide
private lemma dr_25p_big_c_1 : allTree chk_25p_big 0 1 = true := by decide
private lemma dr_25p_big_c_2 : allTree chk_25p_big 0 2 = true := by decide
private lemma dr_25p_big_c_3 : allTree chk_25p_big 0 3 = true := by decide
private lemma dr_25p_big_c_4 : allTree chk_25p_big 0 4 = true := by decide
private lemma dr_25p_big_c_5 : allTree chk_25p_big 0 5 = true := by decide
private lemma dr_25p_big_c_6 : allTree chk_25p_big 0 6 = true := by decide
private lemma dr_25p_big_c_7 : allTree chk_25p_big 0 7 = true := by decide
private lemma dr_25p_big_c_8 : allTree chk_25p_big 0 8 = true := by decide
private lemma dr_25p_big_c_9 : allTree chk_25p_big 0 9 = true := by decide
private lemma dr_25p_big_c_10 : allTree chk_25p_big 0 10 = true := by decide
private lemma dr_25p_big_c_11 : allTree chk_25p_big 0 11 = true := by decide
private lemma dr_25p_big_c_12 : allTree chk_25p_big 0 12 = true := by decide
private lemma dr_25p_big_c_13 : allTree chk_25p_big 0 13 = true := by decide
private lemma dr_25p_big_c_14 : allTree chk_25p_big 0 14 = true := by decide
private lemma dr_25p_big_c_15 : allTree chk_25p_big 0 15 = true := by decide
private lemma dr_25p_big_c_16 : allTree chk_25p_big 0 16 = true := by decide
private lemma dr_25p_big_c_17 : allTree chk_25p_big 0 17 = true := by decide
private lemma dr_25p_big_c_18 : allTree chk_25p_big 0 18 = true := by decide
private lemma dr_25p_big_c_19 : allTree chk_25p_big 0 19 = true := by decide
private lemma dr_25p_big_emp_d2_20 : allTree chk_25p_big 2 20 = true := by decide
private lemma dr_25p_big_emp_d3_24 : allTree chk_25p_big 3 24 = true := by decide
private lemma dr_25p_big_chunks_ok : allTree chk_25p_big 5 0 = true := by
  have n_d1_0 : allTree chk_25p_big 1 0 = true := allTree_succ_intro dr_25p_big_c_0 dr_25p_big_c_1
  have n_d1_2 : allTree chk_25p_big 1 2 = true := allTree_succ_intro dr_25p_big_c_2 dr_25p_big_c_3
  have n_d2_0 : allTree chk_25p_big 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_25p_big 1 4 = true := allTree_succ_intro dr_25p_big_c_4 dr_25p_big_c_5
  have n_d1_6 : allTree chk_25p_big 1 6 = true := allTree_succ_intro dr_25p_big_c_6 dr_25p_big_c_7
  have n_d2_4 : allTree chk_25p_big 2 4 = true := allTree_succ_intro n_d1_4 n_d1_6
  have n_d3_0 : allTree chk_25p_big 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  have n_d1_8 : allTree chk_25p_big 1 8 = true := allTree_succ_intro dr_25p_big_c_8 dr_25p_big_c_9
  have n_d1_10 : allTree chk_25p_big 1 10 = true := allTree_succ_intro dr_25p_big_c_10 dr_25p_big_c_11
  have n_d2_8 : allTree chk_25p_big 2 8 = true := allTree_succ_intro n_d1_8 n_d1_10
  have n_d1_12 : allTree chk_25p_big 1 12 = true := allTree_succ_intro dr_25p_big_c_12 dr_25p_big_c_13
  have n_d1_14 : allTree chk_25p_big 1 14 = true := allTree_succ_intro dr_25p_big_c_14 dr_25p_big_c_15
  have n_d2_12 : allTree chk_25p_big 2 12 = true := allTree_succ_intro n_d1_12 n_d1_14
  have n_d3_8 : allTree chk_25p_big 3 8 = true := allTree_succ_intro n_d2_8 n_d2_12
  have n_d4_0 : allTree chk_25p_big 4 0 = true := allTree_succ_intro n_d3_0 n_d3_8
  have n_d1_16 : allTree chk_25p_big 1 16 = true := allTree_succ_intro dr_25p_big_c_16 dr_25p_big_c_17
  have n_d1_18 : allTree chk_25p_big 1 18 = true := allTree_succ_intro dr_25p_big_c_18 dr_25p_big_c_19
  have n_d2_16 : allTree chk_25p_big 2 16 = true := allTree_succ_intro n_d1_16 n_d1_18
  have n_d3_16 : allTree chk_25p_big 3 16 = true := allTree_succ_intro n_d2_16 dr_25p_big_emp_d2_20
  have n_d4_16 : allTree chk_25p_big 4 16 = true := allTree_succ_intro n_d3_16 dr_25p_big_emp_d3_24
  have n_d5_0 : allTree chk_25p_big 5 0 = true := allTree_succ_intro n_d4_0 n_d4_16
  exact n_d5_0

private def ksB_25p_sm0 : List (ℕ × ℕ) := [(2, 1), (3, 3), (4, 1), (5, 1), (6, 3), (7, 1), (8, 1), (9, 3), (10, 2), (11, 1), (12, 3), (13, 2), (14, 1), (15, 3), (16, 2), (17, 18), (18, 3), (19, 2), (20, 10), (21, 3), (22, 2), (23, 7), (24, 3), (25, 2), (26, 6), (27, 3), (28, 2), (29, 6), (30, 3), (31, 45), (32, 5), (33, 3), (34, 18), (35, 5), (36, 3), (37, 13), (38, 5), (39, 3), (40, 10), (41, 4), (42, 3), (43, 8), (44, 4), (45, 99), (46, 7), (47, 4), (48, 30), (49, 7), (50, 4), (51, 18), (52, 6), (53, 4), (54, 14), (55, 6), (56, 4), (57, 11), (58, 6), (59, 273), (60, 10), (61, 5), (62, 45), (63, 9), (64, 5), (65, 26)]
private lemma ksB_25p_sm0_sort : strictSorted (ksB_25p_sm0.map Prod.fst) = true := by decide
private lemma ksB_25p_sm0_ok : ksB_25p_sm0.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 25 true kb.2 kb.1) = true := by decide

private def chk_25p_sm0 (j : ℕ) : Bool := checkDRChunk 25 true mac_25p ksB_25p_sm0 32 5 (j * 2 ^ 5)
private lemma dr_25p_sm0_ok : allTree chk_25p_sm0 3 0 = true := by decide

private def ksB_25p_sm1 : List (ℕ × ℕ) := [(66, 8), (67, 5), (68, 18), (69, 7), (70, 5), (71, 15), (72, 7), (73, 5), (74, 13), (75, 7), (76, 66), (77, 11), (78, 6), (79, 34), (80, 10), (81, 6), (82, 24), (83, 9), (84, 6), (85, 18), (86, 8), (87, 6), (88, 15), (89, 8), (90, 99), (91, 13), (92, 7), (93, 45), (94, 12), (95, 7), (96, 30), (97, 11), (98, 7), (99, 23), (100, 10), (101, 6), (102, 18), (103, 9), (104, 155), (105, 16), (106, 9), (107, 58), (108, 14), (109, 8), (110, 37), (111, 13), (112, 8), (113, 27), (114, 11), (115, 7), (116, 22), (117, 11), (118, 273), (119, 18), (120, 10), (121, 75), (122, 16), (123, 9), (124, 45), (125, 14), (126, 9), (127, 32), (128, 13), (129, 8)]
private lemma ksB_25p_sm1_sort : strictSorted (ksB_25p_sm1.map Prod.fst) = true := by decide
private lemma ksB_25p_sm1_ok : ksB_25p_sm1.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 25 true kb.2 kb.1) = true := by decide

private def chk_25p_sm1 (j : ℕ) : Bool := checkDRChunk 25 true mac_25p ksB_25p_sm1 32 5 (j * 2 ^ 5)
private lemma dr_25p_sm1_ok : allTree chk_25p_sm1 3 0 = true := by decide

private def ksB_25p_sm2 : List (ℕ × ℕ) := [(130, 26), (131, 12), (133, 21), (134, 11), (135, 99), (136, 18), (137, 10), (138, 54), (139, 16), (140, 10), (141, 38), (142, 15), (143, 9), (144, 30), (145, 14), (146, 9), (147, 25), (148, 13), (149, 132), (150, 21), (151, 12), (152, 66), (153, 18), (154, 11), (155, 45), (156, 17), (157, 10), (158, 34), (159, 15), (160, 10), (161, 28), (162, 14), (163, 183), (164, 24), (165, 13), (166, 80), (167, 21), (168, 12), (169, 52), (170, 18), (171, 11), (172, 39), (173, 17), (174, 11), (175, 32), (176, 15), (177, 273), (178, 27), (179, 14), (180, 99), (181, 23), (182, 13), (183, 61), (184, 20), (185, 13), (186, 45), (187, 18), (188, 12), (189, 36), (190, 17), (191, 470), (192, 30), (193, 16), (194, 122)]
private lemma ksB_25p_sm2_sort : strictSorted (ksB_25p_sm2.map Prod.fst) = true := by decide
private lemma ksB_25p_sm2_ok : ksB_25p_sm2.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 25 true kb.2 kb.1) = true := by decide

private def chk_25p_sm2 (j : ℕ) : Bool := checkDRChunk 25 true mac_25p ksB_25p_sm2 32 5 (j * 2 ^ 5)
private lemma dr_25p_sm2_ok : allTree chk_25p_sm2 3 0 = true := by decide

private def ksB_25p_sm3 : List (ℕ × ℕ) := [(195, 26), (196, 15), (197, 71), (198, 23), (199, 14), (200, 51), (201, 20), (202, 13), (203, 40), (204, 18), (206, 33), (207, 17), (208, 155), (209, 28), (210, 16), (211, 84), (212, 25), (213, 15), (214, 58), (215, 22), (216, 14), (217, 45), (218, 20), (219, 13), (220, 37), (221, 18), (222, 201), (223, 31), (224, 17), (225, 99), (226, 27), (227, 16), (228, 66), (229, 24), (230, 15), (231, 50), (232, 22), (233, 14), (234, 40), (235, 20), (236, 273), (237, 34), (238, 18), (239, 117), (240, 30), (241, 17), (242, 75), (243, 26), (244, 16), (245, 56), (246, 24), (247, 15), (248, 45), (249, 22), (250, 402)]
private lemma ksB_25p_sm3_sort : strictSorted (ksB_25p_sm3.map Prod.fst) = true := by decide
private lemma ksB_25p_sm3_ok : ksB_25p_sm3.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 25 true kb.2 kb.1) = true := by decide

private def chk_25p_sm3 (j : ℕ) : Bool := checkDRChunk 25 true mac_25p ksB_25p_sm3 32 5 (j * 2 ^ 5)
private lemma dr_25p_sm3_ok : allTree chk_25p_sm3 3 0 = true := by decide
private def cov_25p_fn : ℕ → Bool := checkKsCover 2 250 [ksB_25p_big, ksB_25p_sm0, ksB_25p_sm1, ksB_25p_sm2, ksB_25p_sm3]
private lemma cov_25p_c0 : allTree cov_25p_fn 6 0 = true := by decide
private lemma cov_25p_c1 : allTree cov_25p_fn 6 64 = true := by decide
private lemma cov_25p_c2 : allTree cov_25p_fn 6 128 = true := by decide
private lemma cov_25p_c3 : allTree cov_25p_fn 6 192 = true := by decide
private lemma cov_25p_c4 : allTree cov_25p_fn 6 256 = true := by decide
private lemma cov_25p_c5 : allTree cov_25p_fn 6 320 = true := by decide
private lemma cov_25p_c6 : allTree cov_25p_fn 6 384 = true := by decide
private lemma cov_25p_c7 : allTree cov_25p_fn 6 448 = true := by decide

private lemma cov_25p_ok : allTree cov_25p_fn 9 0 = true := by
  have g0 := allTree_succ_intro cov_25p_c0 cov_25p_c1
  have g1 := allTree_succ_intro cov_25p_c2 cov_25p_c3
  have g2 := allTree_succ_intro cov_25p_c4 cov_25p_c5
  have g3 := allTree_succ_intro cov_25p_c6 cov_25p_c7
  exact allTree_succ_intro (allTree_succ_intro g0 g1) (allTree_succ_intro g2 g3)


private lemma dr_25p_range_empty :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 25 1 k → False := by
  intro k hk_lo hk_hi c
  obtain ⟨L, hL_mem, ⟨k', B⟩, hkb_mem, hfst⟩ :=
    checkKsCover_mem (sublists := [ksB_25p_big, ksB_25p_sm0, ksB_25p_sm1, ksB_25p_sm2, ksB_25p_sm3]) cov_25p_ok hk_lo hk_hi (by omega)
  dsimp at hfst; subst hfst
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL_mem
  rcases hL_mem with rfl | rfl | rfl | rfl | rfl
  · exact checkDRList_sound (a := 25) (k_hi := 250) (dOdd := 5) (dChunks := 5)
      (b := 1) (macT := mac_25p) (ksB := ksB_25p_big) (blocks := 32)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_25p check_mac_25p ksB_25p_big_sort ksB_25p_big_ok dr_25p_big_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 25) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := 1) (macT := mac_25p) (ksB := ksB_25p_sm0) (blocks := 32)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_25p check_mac_25p ksB_25p_sm0_sort ksB_25p_sm0_ok dr_25p_sm0_ok hkb_mem c
  · exact checkDRList_sound (a := 25) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := 1) (macT := mac_25p) (ksB := ksB_25p_sm1) (blocks := 32)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_25p check_mac_25p ksB_25p_sm1_sort ksB_25p_sm1_ok dr_25p_sm1_ok hkb_mem c
  · exact checkDRList_sound (a := 25) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := 1) (macT := mac_25p) (ksB := ksB_25p_sm2) (blocks := 32)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_25p check_mac_25p ksB_25p_sm2_sort ksB_25p_sm2_ok dr_25p_sm2_ok hkb_mem c
  · exact checkDRList_sound (a := 25) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := 1) (macT := mac_25p) (ksB := ksB_25p_sm3) (blocks := 32)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_25p check_mac_25p ksB_25p_sm3_sort ksB_25p_sm3_ok dr_25p_sm3_ok hkb_mem c

private def mac_25m (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) ((4, 781250, 2887)) ((6, 488281250, 5638587))) (cond (Nat.ble r 6) ((5, 19531250, 377887)) ((5, 39062500, 1061481)))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) ((3, 31250, 1087)) ((3, 31250, 1337))) (cond (Nat.ble r 14) ((3, 31250, 1581)) ((5, 19531250, 1141087))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) ((3, 62500, 4137)) ((2, 20000, 1481))) (cond (Nat.ble r 22) ((5, 19531250, 1598587)) ((6, 488281250, 43786087)))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) ((4, 781250, 76087)) ((3, 62500, 6581))) (cond (Nat.ble r 30) ((3, 125000, 14137)) ((6, 488281250, 59044837)))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) ((5, 19531250, 2513587)) ((3, 250000, 34137))) (cond (Nat.ble r 38) ((6, 488281250, 70482337)) ((6, 976562500, 148607337)))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) ((0, 256, 41)) ((4, 781250, 131087))) (cond (Nat.ble r 46) ((3, 31250, 5487)) ((2, 40000, 7337))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) ((2, 1250, 239)) ((3, 125000, 24881))) (cond (Nat.ble r 54) ((2, 20000, 4137)) ((3, 500000, 107337)))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) ((1, 400, 89)) ((4, 1562500, 359837))) (cond (Nat.ble r 62) ((3, 62500, 14881)) ((3, 250000, 61481))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) ((2, 10000, 2537)) ((4, 3125000, 817337))) (cond (Nat.ble r 70) ((3, 250000, 67337)) ((5, 19531250, 5413553)))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) ((1, 200, 57)) ((1, 3200, 937))) (cond (Nat.ble r 78) ((4, 781250, 234837)) ((3, 125000, 38553))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) ((3, 31250, 9881)) ((3, 62500, 20253))) (cond (Nat.ble r 86) ((3, 125000, 41481)) ((4, 3125000, 1061481)))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) ((2, 5000, 1737)) ((3, 31250, 11103))) (cond (Nat.ble r 94) ((4, 1562500, 567337)) ((4, 3125000, 1159137)))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) ((3, 125000, 47337)) ((4, 1562500, 603981))) (cond (Nat.ble r 102) ((4, 3125000, 1232337)) ((6, 488281250, 196373981)))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) ((1, 100, 41)) ((2, 5000, 2089))) (cond (Nat.ble r 110) ((1, 1600, 681)) ((3, 62500, 27089))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) ((3, 31250, 13787)) ((4, 1562500, 701637))) (cond (Nat.ble r 118) ((3, 62500, 28553)) ((4, 1562500, 726053)))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) ((2, 2500, 1181)) ((4, 781250, 375231))) (cond (Nat.ble r 126) ((3, 31250, 15253)) ((4, 1562500, 774881)))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) ((3, 62500, 31481)) ((5, 39062500, 19982337))) (cond (Nat.ble r 134) ((4, 1562500, 811481)) ((6, 488281250, 257409137)))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) ((2, 2500, 1337)) ((2, 2500, 1357))) (cond (Nat.ble r 142) ((2, 5000, 2753)) ((4, 1562500, 872537))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) ((4, 781250, 442337)) ((3, 31250, 17939))) (cond (Nat.ble r 150) ((4, 1562500, 909137)) ((5, 39062500, 23034137)))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) ((3, 62500, 37337)) ((4, 781250, 472887))) (cond (Nat.ble r 158) ((4, 781250, 478981)) ((5, 39062500, 24254837)))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) ((4, 1562500, 982337)) ((4, 781250, 497303))) (cond (Nat.ble r 166) ((5, 39062500, 25169837)) ((7, 12207031250, 7961107337)))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) ((1, 50, 33)) ((3, 62500, 41737))) (cond (Nat.ble r 174) ((2, 2500, 1689)) ((3, 31250, 21357))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) ((1, 800, 553)) ((4, 781250, 546131))) (cond (Nat.ble r 182) ((3, 31250, 22089)) ((4, 781250, 558339)))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) ((2, 1250, 903)) ((5, 19531250, 14263587))) (cond (Nat.ble r 190) ((4, 781250, 576637)) ((4, 781250, 582753))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) ((3, 31250, 23553)) ((5, 19531250, 14873981))) (cond (Nat.ble r 198) ((4, 781250, 601053)) ((4, 6250000, 4857337)))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) ((2, 1250, 981)) ((2, 1250, 991))) (cond (Nat.ble r 206) ((3, 62500, 50037)) ((4, 781250, 631581))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) ((2, 5000, 4081)) ((4, 781250, 643787))) (cond (Nat.ble r 214) ((4, 781250, 649881)) ((5, 19531250, 16399881)))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) ((3, 31250, 26481)) ((2, 10000, 8553))) (cond (Nat.ble r 222) ((5, 19531250, 16857337)) ((5, 19531250, 17010231)))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) ((4, 781250, 686481)) ((5, 19531250, 17315387))) (cond (Nat.ble r 230) ((5, 19531250, 17467731)) ((5, 78125000, 70482337)))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) ((2, 1250, 1137)) ((3, 31250, 28681))) (cond (Nat.ble r 238) ((2, 1250, 1157)) ((4, 781250, 729237))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) ((2, 2500, 2353)) ((5, 19531250, 18536087))) (cond (Nat.ble r 246) ((4, 781250, 747537)) ((5, 19531250, 18841287)))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) ((3, 31250, 30387)) ((3, 125000, 122537))) (cond (Nat.ble r 254) ((2, 10000, 9881)) ((5, 19531250, 19451637))))))))
private lemma check_mac_25m : checkMacTable 25 false mac_25m = true := by decide
private lemma hpow_25m : fastPowR 25 10 250 < (((2 ^ 256) ^ 2) ^ 2) ^ 2 := by decide


private def ksB_25m_big : List (ℕ × ℕ) := [(73, 2806), (146, 2806), (160, 544), (219, 2806), (233, 728)]
private lemma ksB_25m_big_sort : strictSorted (ksB_25m_big.map Prod.fst) = true := by decide
private lemma ksB_25m_big_ok : ksB_25m_big.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 6 * 2 ^ 5)) &&
    checkBmin2048 25 false kb.2 kb.1) = true := by decide

private def chk_25m_big (j : ℕ) : Bool := checkDRChunk 25 false mac_25m ksB_25m_big 32 5 (j * 2 ^ 5)
private lemma dr_25m_big_c_0 : allTree chk_25m_big 0 0 = true := by decide
private lemma dr_25m_big_c_1 : allTree chk_25m_big 0 1 = true := by decide
private lemma dr_25m_big_c_2 : allTree chk_25m_big 0 2 = true := by decide
private lemma dr_25m_big_c_3 : allTree chk_25m_big 0 3 = true := by decide
private lemma dr_25m_big_c_4 : allTree chk_25m_big 0 4 = true := by decide
private lemma dr_25m_big_c_5 : allTree chk_25m_big 0 5 = true := by decide
private lemma dr_25m_big_c_6 : allTree chk_25m_big 0 6 = true := by decide
private lemma dr_25m_big_c_7 : allTree chk_25m_big 0 7 = true := by decide
private lemma dr_25m_big_c_8 : allTree chk_25m_big 0 8 = true := by decide
private lemma dr_25m_big_c_9 : allTree chk_25m_big 0 9 = true := by decide
private lemma dr_25m_big_c_10 : allTree chk_25m_big 0 10 = true := by decide
private lemma dr_25m_big_c_11 : allTree chk_25m_big 0 11 = true := by decide
private lemma dr_25m_big_c_12 : allTree chk_25m_big 0 12 = true := by decide
private lemma dr_25m_big_c_13 : allTree chk_25m_big 0 13 = true := by decide
private lemma dr_25m_big_c_14 : allTree chk_25m_big 0 14 = true := by decide
private lemma dr_25m_big_c_15 : allTree chk_25m_big 0 15 = true := by decide
private lemma dr_25m_big_c_16 : allTree chk_25m_big 0 16 = true := by decide
private lemma dr_25m_big_c_17 : allTree chk_25m_big 0 17 = true := by decide
private lemma dr_25m_big_c_18 : allTree chk_25m_big 0 18 = true := by decide
private lemma dr_25m_big_c_19 : allTree chk_25m_big 0 19 = true := by decide
private lemma dr_25m_big_c_20 : allTree chk_25m_big 0 20 = true := by decide
private lemma dr_25m_big_c_21 : allTree chk_25m_big 0 21 = true := by decide
private lemma dr_25m_big_c_22 : allTree chk_25m_big 0 22 = true := by decide
private lemma dr_25m_big_c_23 : allTree chk_25m_big 0 23 = true := by decide
private lemma dr_25m_big_c_24 : allTree chk_25m_big 0 24 = true := by decide
private lemma dr_25m_big_c_25 : allTree chk_25m_big 0 25 = true := by decide
private lemma dr_25m_big_c_26 : allTree chk_25m_big 0 26 = true := by decide
private lemma dr_25m_big_c_27 : allTree chk_25m_big 0 27 = true := by decide
private lemma dr_25m_big_c_28 : allTree chk_25m_big 0 28 = true := by decide
private lemma dr_25m_big_c_29 : allTree chk_25m_big 0 29 = true := by decide
private lemma dr_25m_big_c_30 : allTree chk_25m_big 0 30 = true := by decide
private lemma dr_25m_big_c_31 : allTree chk_25m_big 0 31 = true := by decide
private lemma dr_25m_big_c_32 : allTree chk_25m_big 0 32 = true := by decide
private lemma dr_25m_big_c_33 : allTree chk_25m_big 0 33 = true := by decide
private lemma dr_25m_big_c_34 : allTree chk_25m_big 0 34 = true := by decide
private lemma dr_25m_big_c_35 : allTree chk_25m_big 0 35 = true := by decide
private lemma dr_25m_big_c_36 : allTree chk_25m_big 0 36 = true := by decide
private lemma dr_25m_big_c_37 : allTree chk_25m_big 0 37 = true := by decide
private lemma dr_25m_big_c_38 : allTree chk_25m_big 0 38 = true := by decide
private lemma dr_25m_big_c_39 : allTree chk_25m_big 0 39 = true := by decide
private lemma dr_25m_big_c_40 : allTree chk_25m_big 0 40 = true := by decide
private lemma dr_25m_big_c_41 : allTree chk_25m_big 0 41 = true := by decide
private lemma dr_25m_big_c_42 : allTree chk_25m_big 0 42 = true := by decide
private lemma dr_25m_big_c_43 : allTree chk_25m_big 0 43 = true := by decide
private lemma dr_25m_big_emp_d2_44 : allTree chk_25m_big 2 44 = true := by decide
private lemma dr_25m_big_emp_d4_48 : allTree chk_25m_big 4 48 = true := by decide
private lemma dr_25m_big_chunks_ok : allTree chk_25m_big 6 0 = true := by
  have n_d1_0 : allTree chk_25m_big 1 0 = true := allTree_succ_intro dr_25m_big_c_0 dr_25m_big_c_1
  have n_d1_2 : allTree chk_25m_big 1 2 = true := allTree_succ_intro dr_25m_big_c_2 dr_25m_big_c_3
  have n_d2_0 : allTree chk_25m_big 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_25m_big 1 4 = true := allTree_succ_intro dr_25m_big_c_4 dr_25m_big_c_5
  have n_d1_6 : allTree chk_25m_big 1 6 = true := allTree_succ_intro dr_25m_big_c_6 dr_25m_big_c_7
  have n_d2_4 : allTree chk_25m_big 2 4 = true := allTree_succ_intro n_d1_4 n_d1_6
  have n_d3_0 : allTree chk_25m_big 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  have n_d1_8 : allTree chk_25m_big 1 8 = true := allTree_succ_intro dr_25m_big_c_8 dr_25m_big_c_9
  have n_d1_10 : allTree chk_25m_big 1 10 = true := allTree_succ_intro dr_25m_big_c_10 dr_25m_big_c_11
  have n_d2_8 : allTree chk_25m_big 2 8 = true := allTree_succ_intro n_d1_8 n_d1_10
  have n_d1_12 : allTree chk_25m_big 1 12 = true := allTree_succ_intro dr_25m_big_c_12 dr_25m_big_c_13
  have n_d1_14 : allTree chk_25m_big 1 14 = true := allTree_succ_intro dr_25m_big_c_14 dr_25m_big_c_15
  have n_d2_12 : allTree chk_25m_big 2 12 = true := allTree_succ_intro n_d1_12 n_d1_14
  have n_d3_8 : allTree chk_25m_big 3 8 = true := allTree_succ_intro n_d2_8 n_d2_12
  have n_d4_0 : allTree chk_25m_big 4 0 = true := allTree_succ_intro n_d3_0 n_d3_8
  have n_d1_16 : allTree chk_25m_big 1 16 = true := allTree_succ_intro dr_25m_big_c_16 dr_25m_big_c_17
  have n_d1_18 : allTree chk_25m_big 1 18 = true := allTree_succ_intro dr_25m_big_c_18 dr_25m_big_c_19
  have n_d2_16 : allTree chk_25m_big 2 16 = true := allTree_succ_intro n_d1_16 n_d1_18
  have n_d1_20 : allTree chk_25m_big 1 20 = true := allTree_succ_intro dr_25m_big_c_20 dr_25m_big_c_21
  have n_d1_22 : allTree chk_25m_big 1 22 = true := allTree_succ_intro dr_25m_big_c_22 dr_25m_big_c_23
  have n_d2_20 : allTree chk_25m_big 2 20 = true := allTree_succ_intro n_d1_20 n_d1_22
  have n_d3_16 : allTree chk_25m_big 3 16 = true := allTree_succ_intro n_d2_16 n_d2_20
  have n_d1_24 : allTree chk_25m_big 1 24 = true := allTree_succ_intro dr_25m_big_c_24 dr_25m_big_c_25
  have n_d1_26 : allTree chk_25m_big 1 26 = true := allTree_succ_intro dr_25m_big_c_26 dr_25m_big_c_27
  have n_d2_24 : allTree chk_25m_big 2 24 = true := allTree_succ_intro n_d1_24 n_d1_26
  have n_d1_28 : allTree chk_25m_big 1 28 = true := allTree_succ_intro dr_25m_big_c_28 dr_25m_big_c_29
  have n_d1_30 : allTree chk_25m_big 1 30 = true := allTree_succ_intro dr_25m_big_c_30 dr_25m_big_c_31
  have n_d2_28 : allTree chk_25m_big 2 28 = true := allTree_succ_intro n_d1_28 n_d1_30
  have n_d3_24 : allTree chk_25m_big 3 24 = true := allTree_succ_intro n_d2_24 n_d2_28
  have n_d4_16 : allTree chk_25m_big 4 16 = true := allTree_succ_intro n_d3_16 n_d3_24
  have n_d5_0 : allTree chk_25m_big 5 0 = true := allTree_succ_intro n_d4_0 n_d4_16
  have n_d1_32 : allTree chk_25m_big 1 32 = true := allTree_succ_intro dr_25m_big_c_32 dr_25m_big_c_33
  have n_d1_34 : allTree chk_25m_big 1 34 = true := allTree_succ_intro dr_25m_big_c_34 dr_25m_big_c_35
  have n_d2_32 : allTree chk_25m_big 2 32 = true := allTree_succ_intro n_d1_32 n_d1_34
  have n_d1_36 : allTree chk_25m_big 1 36 = true := allTree_succ_intro dr_25m_big_c_36 dr_25m_big_c_37
  have n_d1_38 : allTree chk_25m_big 1 38 = true := allTree_succ_intro dr_25m_big_c_38 dr_25m_big_c_39
  have n_d2_36 : allTree chk_25m_big 2 36 = true := allTree_succ_intro n_d1_36 n_d1_38
  have n_d3_32 : allTree chk_25m_big 3 32 = true := allTree_succ_intro n_d2_32 n_d2_36
  have n_d1_40 : allTree chk_25m_big 1 40 = true := allTree_succ_intro dr_25m_big_c_40 dr_25m_big_c_41
  have n_d1_42 : allTree chk_25m_big 1 42 = true := allTree_succ_intro dr_25m_big_c_42 dr_25m_big_c_43
  have n_d2_40 : allTree chk_25m_big 2 40 = true := allTree_succ_intro n_d1_40 n_d1_42
  have n_d3_40 : allTree chk_25m_big 3 40 = true := allTree_succ_intro n_d2_40 dr_25m_big_emp_d2_44
  have n_d4_32 : allTree chk_25m_big 4 32 = true := allTree_succ_intro n_d3_32 n_d3_40
  have n_d5_32 : allTree chk_25m_big 5 32 = true := allTree_succ_intro n_d4_32 dr_25m_big_emp_d4_48
  have n_d6_0 : allTree chk_25m_big 6 0 = true := allTree_succ_intro n_d5_0 n_d5_32
  exact n_d6_0

private def ksB_25m_sm0 : List (ℕ × ℕ) := [(2, 1), (3, 1), (4, 1), (5, 2), (6, 1), (7, 1), (8, 4), (9, 1), (10, 2), (11, 8), (12, 1), (13, 3), (14, 58), (15, 2), (16, 4), (17, 2), (18, 2), (19, 5), (20, 2), (21, 3), (22, 8), (23, 2), (24, 4), (25, 15), (26, 3), (27, 5), (28, 58), (29, 3), (30, 6), (31, 2), (32, 4), (33, 8), (34, 3), (35, 4), (36, 12), (37, 3), (38, 5), (39, 21), (40, 4), (41, 6), (42, 58), (43, 4), (44, 8), (45, 3), (46, 5), (47, 11), (48, 4), (49, 6), (50, 15), (51, 4), (52, 7), (53, 25), (54, 5), (55, 8), (56, 58), (57, 5), (58, 10), (59, 4), (60, 6), (61, 13), (62, 4), (63, 7), (64, 18), (65, 5)]
private lemma ksB_25m_sm0_sort : strictSorted (ksB_25m_sm0.map Prod.fst) = true := by decide
private lemma ksB_25m_sm0_ok : ksB_25m_sm0.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 25 false kb.2 kb.1) = true := by decide

private def chk_25m_sm0 (j : ℕ) : Bool := checkDRChunk 25 false mac_25m ksB_25m_sm0 32 5 (j * 2 ^ 5)
private lemma dr_25m_sm0_ok : allTree chk_25m_sm0 0 0 = true := by decide

private def ksB_25m_sm1 : List (ℕ × ℕ) := [(66, 8), (67, 28), (68, 6), (69, 10), (70, 58), (71, 6), (72, 12), (74, 7), (75, 15), (76, 5), (77, 8), (78, 21), (79, 6), (80, 10), (81, 31), (82, 6), (83, 11), (84, 58), (85, 7), (86, 14), (87, 325), (88, 8), (89, 17), (90, 6), (91, 9), (92, 23), (93, 7), (94, 11), (95, 33), (96, 7), (97, 13), (98, 58), (99, 8), (100, 15), (101, 198), (102, 9), (103, 19), (104, 7), (105, 11), (106, 25), (107, 7), (108, 12), (109, 35), (110, 8), (111, 14), (112, 58), (113, 9), (114, 17), (115, 153), (116, 10), (117, 21), (118, 8), (119, 12), (120, 27), (121, 8), (122, 13), (123, 37), (124, 9), (125, 15), (126, 58), (127, 10), (128, 18), (129, 130), (130, 11)]
private lemma ksB_25m_sm1_sort : strictSorted (ksB_25m_sm1.map Prod.fst) = true := by decide
private lemma ksB_25m_sm1_ok : ksB_25m_sm1.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 25 false kb.2 kb.1) = true := by decide

private def chk_25m_sm1 (j : ℕ) : Bool := checkDRChunk 25 false mac_25m ksB_25m_sm1 32 5 (j * 2 ^ 5)
private lemma dr_25m_sm1_ok : allTree chk_25m_sm1 3 0 = true := by decide

private def ksB_25m_sm2 : List (ℕ × ℕ) := [(131, 22), (132, 8), (133, 13), (134, 28), (135, 9), (136, 14), (137, 38), (138, 10), (139, 17), (140, 58), (141, 11), (142, 20), (143, 116), (144, 12), (145, 24), (147, 14), (148, 30), (149, 10), (150, 15), (151, 40), (152, 11), (153, 18), (154, 58), (155, 12), (156, 21), (157, 107), (158, 13), (159, 25), (161, 15), (162, 31), (163, 10), (164, 16), (165, 41), (166, 11), (167, 19), (168, 58), (169, 13), (170, 22), (171, 100), (172, 14), (173, 26), (174, 325), (175, 15), (176, 32), (177, 11), (178, 17), (179, 42), (180, 12), (181, 20), (182, 58), (183, 13), (184, 23), (185, 95), (186, 15), (187, 27), (188, 242), (189, 16), (190, 33), (191, 12), (192, 18), (193, 43), (194, 13), (195, 21), (196, 58)]
private lemma ksB_25m_sm2_sort : strictSorted (ksB_25m_sm2.map Prod.fst) = true := by decide
private lemma ksB_25m_sm2_ok : ksB_25m_sm2.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 25 false kb.2 kb.1) = true := by decide

private def chk_25m_sm2 (j : ℕ) : Bool := checkDRChunk 25 false mac_25m ksB_25m_sm2 32 5 (j * 2 ^ 5)
private lemma dr_25m_sm2_ok : allTree chk_25m_sm2 3 0 = true := by decide

private def ksB_25m_sm3 : List (ℕ × ℕ) := [(197, 14), (198, 24), (199, 91), (200, 15), (201, 28), (202, 198), (203, 17), (204, 34), (205, 12), (206, 19), (207, 43), (208, 14), (209, 22), (210, 58), (211, 15), (212, 25), (213, 87), (214, 16), (215, 29), (216, 171), (217, 18), (218, 35), (220, 20), (221, 44), (222, 14), (223, 23), (224, 58), (225, 15), (226, 26), (227, 85), (228, 17), (229, 30), (230, 153), (231, 19), (232, 36), (234, 21), (235, 45), (236, 15), (237, 24), (238, 58), (239, 16), (240, 27), (241, 83), (242, 18), (243, 31), (244, 140), (245, 20), (246, 37), (247, 439), (248, 22), (249, 45), (250, 15)]
private lemma ksB_25m_sm3_sort : strictSorted (ksB_25m_sm3.map Prod.fst) = true := by decide
private lemma ksB_25m_sm3_ok : ksB_25m_sm3.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 25 false kb.2 kb.1) = true := by decide

private def chk_25m_sm3 (j : ℕ) : Bool := checkDRChunk 25 false mac_25m ksB_25m_sm3 32 5 (j * 2 ^ 5)
private lemma dr_25m_sm3_ok : allTree chk_25m_sm3 3 0 = true := by decide
private def cov_25m_fn : ℕ → Bool := checkKsCover 2 250 [ksB_25m_big, ksB_25m_sm0, ksB_25m_sm1, ksB_25m_sm2, ksB_25m_sm3]
private lemma cov_25m_c0 : allTree cov_25m_fn 6 0 = true := by decide
private lemma cov_25m_c1 : allTree cov_25m_fn 6 64 = true := by decide
private lemma cov_25m_c2 : allTree cov_25m_fn 6 128 = true := by decide
private lemma cov_25m_c3 : allTree cov_25m_fn 6 192 = true := by decide
private lemma cov_25m_c4 : allTree cov_25m_fn 6 256 = true := by decide
private lemma cov_25m_c5 : allTree cov_25m_fn 6 320 = true := by decide
private lemma cov_25m_c6 : allTree cov_25m_fn 6 384 = true := by decide
private lemma cov_25m_c7 : allTree cov_25m_fn 6 448 = true := by decide

private lemma cov_25m_ok : allTree cov_25m_fn 9 0 = true := by
  have g0 := allTree_succ_intro cov_25m_c0 cov_25m_c1
  have g1 := allTree_succ_intro cov_25m_c2 cov_25m_c3
  have g2 := allTree_succ_intro cov_25m_c4 cov_25m_c5
  have g3 := allTree_succ_intro cov_25m_c6 cov_25m_c7
  exact allTree_succ_intro (allTree_succ_intro g0 g1) (allTree_succ_intro g2 g3)


private lemma dr_25m_range_empty :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 25 (-1) k → False := by
  intro k hk_lo hk_hi c
  obtain ⟨L, hL_mem, ⟨k', B⟩, hkb_mem, hfst⟩ :=
    checkKsCover_mem (sublists := [ksB_25m_big, ksB_25m_sm0, ksB_25m_sm1, ksB_25m_sm2, ksB_25m_sm3]) cov_25m_ok hk_lo hk_hi (by omega)
  dsimp at hfst; subst hfst
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL_mem
  rcases hL_mem with rfl | rfl | rfl | rfl | rfl
  · exact checkDRList_sound (a := 25) (k_hi := 250) (dOdd := 5) (dChunks := 6)
      (b := (-1)) (macT := mac_25m) (ksB := ksB_25m_big) (blocks := 32)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_25m check_mac_25m ksB_25m_big_sort ksB_25m_big_ok dr_25m_big_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 25) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := (-1)) (macT := mac_25m) (ksB := ksB_25m_sm0) (blocks := 32)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_25m check_mac_25m ksB_25m_sm0_sort ksB_25m_sm0_ok dr_25m_sm0_ok hkb_mem c
  · exact checkDRList_sound (a := 25) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := (-1)) (macT := mac_25m) (ksB := ksB_25m_sm1) (blocks := 32)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_25m check_mac_25m ksB_25m_sm1_sort ksB_25m_sm1_ok dr_25m_sm1_ok hkb_mem c
  · exact checkDRList_sound (a := 25) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := (-1)) (macT := mac_25m) (ksB := ksB_25m_sm2) (blocks := 32)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_25m check_mac_25m ksB_25m_sm2_sort ksB_25m_sm2_ok dr_25m_sm2_ok hkb_mem c
  · exact checkDRList_sound (a := 25) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := (-1)) (macT := mac_25m) (ksB := ksB_25m_sm3) (blocks := 32)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_25m check_mac_25m ksB_25m_sm3_sort ksB_25m_sm3_ok dr_25m_sm3_ok hkb_mem c

private def mac_27p (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) ((5, 28697814, 116917)) ((4, 1062882, 12623))) (cond (Nat.ble r 6) ((3, 78732, 1553)) ((4, 4251528, 116917)))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) ((3, 39366, 1391)) ((5, 28697814, 1237667))) (cond (Nat.ble r 14) ((2, 2916, 149)) ((4, 2125764, 124889))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) ((4, 2125764, 141521)) ((5, 57395628, 4268849))) (cond (Nat.ble r 22) ((4, 2125764, 174785)) ((5, 114791256, 10331213)))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) ((3, 39366, 3851)) ((1, 3456, 365))) (cond (Nat.ble r 30) ((3, 39366, 4469)) ((4, 2125764, 257749)))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) ((4, 2125764, 274381)) ((4, 1062882, 145483))) (cond (Nat.ble r 38) ((2, 1458, 211)) ((5, 28697814, 4376417)))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) ((4, 1062882, 170411)) ((3, 78732, 13237))) (cond (Nat.ble r 46) ((2, 1458, 257)) ((4, 1062882, 195305))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) ((4, 1062882, 203621)) ((4, 1062882, 211913))) (cond (Nat.ble r 54) ((4, 1062882, 220253)) ((4, 8503056, 1828157)))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) ((5, 28697814, 6394613)) ((3, 39366, 9079))) (cond (Nat.ble r 62) ((4, 1062882, 253517)) ((5, 57395628, 14133677))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) ((5, 57395628, 14582741)) ((3, 39366, 10309))) (cond (Nat.ble r 70) ((2, 5832, 1573)) ((6, 774840978, 215018375)))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) ((1, 1728, 493)) ((3, 157464, 46157))) (cond (Nat.ble r 78) ((2, 1458, 439)) ((4, 1062882, 328165))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) ((4, 1062882, 336481)) ((4, 4251528, 1379093))) (cond (Nat.ble r 86) ((4, 1062882, 353113)) ((6, 1549681956, 526891865)))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) ((3, 78732, 27385)) ((2, 2916, 1037))) (cond (Nat.ble r 94) ((1, 432, 157)) ((4, 1062882, 394595)))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) ((4, 1062882, 402911)) ((5, 28697814, 11102495))) (cond (Nat.ble r 102) ((3, 39366, 15539)) ((3, 629856, 253517)))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) ((3, 39366, 16153)) ((2, 11664, 4877))) (cond (Nat.ble r 110) ((1, 54, 23)) ((3, 39366, 17075))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) ((3, 39366, 17383)) ((5, 28697814, 12896105))) (cond (Nat.ble r 118) ((3, 39366, 17999)) ((6, 774840978, 360301055)))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) ((3, 157464, 74453)) ((3, 78732, 37841))) (cond (Nat.ble r 126) ((3, 39366, 19231)) ((4, 4251528, 2109821)))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) ((4, 4251528, 2143085)) ((3, 78732, 40301))) (cond (Nat.ble r 134) ((4, 1062882, 552407)) ((5, 28697814, 15138097)))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) ((2, 2916, 1561)) ((4, 2125764, 1154561))) (cond (Nat.ble r 142) ((3, 39366, 21695)) ((5, 28697814, 16034909))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) ((5, 28697814, 16259441)) ((6, 774840978, 445049951))) (cond (Nat.ble r 150) ((5, 28697814, 16708505)) ((6, 774840978, 457156177)))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) ((2, 11664, 6973)) ((2, 1458, 883))) (cond (Nat.ble r 158) ((2, 2916, 1789)) ((5, 28697814, 17828519)))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) ((5, 28697814, 18053051)) ((3, 157464, 100285))) (cond (Nat.ble r 166) ((1, 864, 557)) ((4, 2125764, 1387061)))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) ((3, 78732, 51989)) ((4, 1062882, 710141))) (cond (Nat.ble r 174) ((1, 108, 73)) ((3, 78732, 53833))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) ((3, 78732, 54449)) ((3, 314928, 220253))) (cond (Nat.ble r 182) ((3, 78732, 55681)) ((5, 28697814, 20518937)))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) ((4, 2125764, 1536557)) ((2, 5832, 4261))) (cond (Nat.ble r 190) ((3, 78732, 58145)) ((6, 774840978, 578225129))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) ((6, 774840978, 584287493)) ((2, 23328, 17773))) (cond (Nat.ble r 198) ((3, 39366, 30301)) ((5, 57395628, 44625101)))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) ((2, 1458, 1145)) ((4, 1062882, 843001))) (cond (Nat.ble r 206) ((1, 216, 173)) ((3, 157464, 127349))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) ((3, 157464, 128581)) ((5, 28697814, 23657785))) (cond (Nat.ble r 214) ((3, 157464, 131045)) ((7, 20920706406, 17573393381)))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) ((4, 1062882, 901139)) ((3, 39366, 33683))) (cond (Nat.ble r 222) ((2, 1458, 1259)) ((3, 314928, 274381)))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) ((3, 314928, 276845)) ((4, 2125764, 1885289))) (cond (Nat.ble r 230) ((2, 2916, 2609)) ((4, 1062882, 959251)))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) ((2, 5832, 5309)) ((3, 39366, 36143))) (cond (Nat.ble r 238) ((0, 256, 237)) ((2, 46656, 43565))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) ((2, 23328, 21965)) ((4, 2125764, 2018149))) (cond (Nat.ble r 246) ((2, 11664, 11165)) ((5, 57395628, 55386781)))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) ((4, 1062882, 1033999)) ((4, 1062882, 1042295))) (cond (Nat.ble r 254) ((2, 5832, 5765)) ((5, 28697814, 28590199))))))))
private lemma check_mac_27p : checkMacTable 27 true mac_27p = true := by decide
private lemma hpow_27p : fastPowR 27 10 250 < (((2 ^ 256) ^ 2) ^ 2) ^ 2 := by decide


private def ksB_27p_big : List (ℕ × ℕ) := [(102, 3696), (151, 674), (204, 3696)]
private lemma ksB_27p_big_sort : strictSorted (ksB_27p_big.map Prod.fst) = true := by decide
private lemma ksB_27p_big_ok : ksB_27p_big.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 6 * 2 ^ 5)) &&
    checkBmin2048 27 true kb.2 kb.1) = true := by decide

private def chk_27p_big (j : ℕ) : Bool := checkDRChunk 27 true mac_27p ksB_27p_big 32 5 (j * 2 ^ 5)
private lemma dr_27p_big_c_0 : allTree chk_27p_big 0 0 = true := by decide
private lemma dr_27p_big_c_1 : allTree chk_27p_big 0 1 = true := by decide
private lemma dr_27p_big_c_2 : allTree chk_27p_big 0 2 = true := by decide
private lemma dr_27p_big_c_3 : allTree chk_27p_big 0 3 = true := by decide
private lemma dr_27p_big_c_4 : allTree chk_27p_big 0 4 = true := by decide
private lemma dr_27p_big_c_5 : allTree chk_27p_big 0 5 = true := by decide
private lemma dr_27p_big_c_6 : allTree chk_27p_big 0 6 = true := by decide
private lemma dr_27p_big_c_7 : allTree chk_27p_big 0 7 = true := by decide
private lemma dr_27p_big_c_8 : allTree chk_27p_big 0 8 = true := by decide
private lemma dr_27p_big_c_9 : allTree chk_27p_big 0 9 = true := by decide
private lemma dr_27p_big_c_10 : allTree chk_27p_big 0 10 = true := by decide
private lemma dr_27p_big_c_11 : allTree chk_27p_big 0 11 = true := by decide
private lemma dr_27p_big_c_12 : allTree chk_27p_big 0 12 = true := by decide
private lemma dr_27p_big_c_13 : allTree chk_27p_big 0 13 = true := by decide
private lemma dr_27p_big_c_14 : allTree chk_27p_big 0 14 = true := by decide
private lemma dr_27p_big_c_15 : allTree chk_27p_big 0 15 = true := by decide
private lemma dr_27p_big_c_16 : allTree chk_27p_big 0 16 = true := by decide
private lemma dr_27p_big_c_17 : allTree chk_27p_big 0 17 = true := by decide
private lemma dr_27p_big_c_18 : allTree chk_27p_big 0 18 = true := by decide
private lemma dr_27p_big_c_19 : allTree chk_27p_big 0 19 = true := by decide
private lemma dr_27p_big_c_20 : allTree chk_27p_big 0 20 = true := by decide
private lemma dr_27p_big_c_21 : allTree chk_27p_big 0 21 = true := by decide
private lemma dr_27p_big_c_22 : allTree chk_27p_big 0 22 = true := by decide
private lemma dr_27p_big_c_23 : allTree chk_27p_big 0 23 = true := by decide
private lemma dr_27p_big_c_24 : allTree chk_27p_big 0 24 = true := by decide
private lemma dr_27p_big_c_25 : allTree chk_27p_big 0 25 = true := by decide
private lemma dr_27p_big_c_26 : allTree chk_27p_big 0 26 = true := by decide
private lemma dr_27p_big_c_27 : allTree chk_27p_big 0 27 = true := by decide
private lemma dr_27p_big_c_28 : allTree chk_27p_big 0 28 = true := by decide
private lemma dr_27p_big_c_29 : allTree chk_27p_big 0 29 = true := by decide
private lemma dr_27p_big_c_30 : allTree chk_27p_big 0 30 = true := by decide
private lemma dr_27p_big_c_31 : allTree chk_27p_big 0 31 = true := by decide
private lemma dr_27p_big_c_32 : allTree chk_27p_big 0 32 = true := by decide
private lemma dr_27p_big_c_33 : allTree chk_27p_big 0 33 = true := by decide
private lemma dr_27p_big_c_34 : allTree chk_27p_big 0 34 = true := by decide
private lemma dr_27p_big_c_35 : allTree chk_27p_big 0 35 = true := by decide
private lemma dr_27p_big_c_36 : allTree chk_27p_big 0 36 = true := by decide
private lemma dr_27p_big_c_37 : allTree chk_27p_big 0 37 = true := by decide
private lemma dr_27p_big_c_38 : allTree chk_27p_big 0 38 = true := by decide
private lemma dr_27p_big_c_39 : allTree chk_27p_big 0 39 = true := by decide
private lemma dr_27p_big_c_40 : allTree chk_27p_big 0 40 = true := by decide
private lemma dr_27p_big_c_41 : allTree chk_27p_big 0 41 = true := by decide
private lemma dr_27p_big_c_42 : allTree chk_27p_big 0 42 = true := by decide
private lemma dr_27p_big_c_43 : allTree chk_27p_big 0 43 = true := by decide
private lemma dr_27p_big_c_44 : allTree chk_27p_big 0 44 = true := by decide
private lemma dr_27p_big_c_45 : allTree chk_27p_big 0 45 = true := by decide
private lemma dr_27p_big_c_46 : allTree chk_27p_big 0 46 = true := by decide
private lemma dr_27p_big_c_47 : allTree chk_27p_big 0 47 = true := by decide
private lemma dr_27p_big_c_48 : allTree chk_27p_big 0 48 = true := by decide
private lemma dr_27p_big_c_49 : allTree chk_27p_big 0 49 = true := by decide
private lemma dr_27p_big_c_50 : allTree chk_27p_big 0 50 = true := by decide
private lemma dr_27p_big_c_51 : allTree chk_27p_big 0 51 = true := by decide
private lemma dr_27p_big_c_52 : allTree chk_27p_big 0 52 = true := by decide
private lemma dr_27p_big_c_53 : allTree chk_27p_big 0 53 = true := by decide
private lemma dr_27p_big_c_54 : allTree chk_27p_big 0 54 = true := by decide
private lemma dr_27p_big_c_55 : allTree chk_27p_big 0 55 = true := by decide
private lemma dr_27p_big_c_56 : allTree chk_27p_big 0 56 = true := by decide
private lemma dr_27p_big_c_57 : allTree chk_27p_big 0 57 = true := by decide
private lemma dr_27p_big_emp_d1_58 : allTree chk_27p_big 1 58 = true := by decide
private lemma dr_27p_big_emp_d2_60 : allTree chk_27p_big 2 60 = true := by decide
private lemma dr_27p_big_chunks_ok : allTree chk_27p_big 6 0 = true := by
  have n_d1_0 : allTree chk_27p_big 1 0 = true := allTree_succ_intro dr_27p_big_c_0 dr_27p_big_c_1
  have n_d1_2 : allTree chk_27p_big 1 2 = true := allTree_succ_intro dr_27p_big_c_2 dr_27p_big_c_3
  have n_d2_0 : allTree chk_27p_big 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_27p_big 1 4 = true := allTree_succ_intro dr_27p_big_c_4 dr_27p_big_c_5
  have n_d1_6 : allTree chk_27p_big 1 6 = true := allTree_succ_intro dr_27p_big_c_6 dr_27p_big_c_7
  have n_d2_4 : allTree chk_27p_big 2 4 = true := allTree_succ_intro n_d1_4 n_d1_6
  have n_d3_0 : allTree chk_27p_big 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  have n_d1_8 : allTree chk_27p_big 1 8 = true := allTree_succ_intro dr_27p_big_c_8 dr_27p_big_c_9
  have n_d1_10 : allTree chk_27p_big 1 10 = true := allTree_succ_intro dr_27p_big_c_10 dr_27p_big_c_11
  have n_d2_8 : allTree chk_27p_big 2 8 = true := allTree_succ_intro n_d1_8 n_d1_10
  have n_d1_12 : allTree chk_27p_big 1 12 = true := allTree_succ_intro dr_27p_big_c_12 dr_27p_big_c_13
  have n_d1_14 : allTree chk_27p_big 1 14 = true := allTree_succ_intro dr_27p_big_c_14 dr_27p_big_c_15
  have n_d2_12 : allTree chk_27p_big 2 12 = true := allTree_succ_intro n_d1_12 n_d1_14
  have n_d3_8 : allTree chk_27p_big 3 8 = true := allTree_succ_intro n_d2_8 n_d2_12
  have n_d4_0 : allTree chk_27p_big 4 0 = true := allTree_succ_intro n_d3_0 n_d3_8
  have n_d1_16 : allTree chk_27p_big 1 16 = true := allTree_succ_intro dr_27p_big_c_16 dr_27p_big_c_17
  have n_d1_18 : allTree chk_27p_big 1 18 = true := allTree_succ_intro dr_27p_big_c_18 dr_27p_big_c_19
  have n_d2_16 : allTree chk_27p_big 2 16 = true := allTree_succ_intro n_d1_16 n_d1_18
  have n_d1_20 : allTree chk_27p_big 1 20 = true := allTree_succ_intro dr_27p_big_c_20 dr_27p_big_c_21
  have n_d1_22 : allTree chk_27p_big 1 22 = true := allTree_succ_intro dr_27p_big_c_22 dr_27p_big_c_23
  have n_d2_20 : allTree chk_27p_big 2 20 = true := allTree_succ_intro n_d1_20 n_d1_22
  have n_d3_16 : allTree chk_27p_big 3 16 = true := allTree_succ_intro n_d2_16 n_d2_20
  have n_d1_24 : allTree chk_27p_big 1 24 = true := allTree_succ_intro dr_27p_big_c_24 dr_27p_big_c_25
  have n_d1_26 : allTree chk_27p_big 1 26 = true := allTree_succ_intro dr_27p_big_c_26 dr_27p_big_c_27
  have n_d2_24 : allTree chk_27p_big 2 24 = true := allTree_succ_intro n_d1_24 n_d1_26
  have n_d1_28 : allTree chk_27p_big 1 28 = true := allTree_succ_intro dr_27p_big_c_28 dr_27p_big_c_29
  have n_d1_30 : allTree chk_27p_big 1 30 = true := allTree_succ_intro dr_27p_big_c_30 dr_27p_big_c_31
  have n_d2_28 : allTree chk_27p_big 2 28 = true := allTree_succ_intro n_d1_28 n_d1_30
  have n_d3_24 : allTree chk_27p_big 3 24 = true := allTree_succ_intro n_d2_24 n_d2_28
  have n_d4_16 : allTree chk_27p_big 4 16 = true := allTree_succ_intro n_d3_16 n_d3_24
  have n_d5_0 : allTree chk_27p_big 5 0 = true := allTree_succ_intro n_d4_0 n_d4_16
  have n_d1_32 : allTree chk_27p_big 1 32 = true := allTree_succ_intro dr_27p_big_c_32 dr_27p_big_c_33
  have n_d1_34 : allTree chk_27p_big 1 34 = true := allTree_succ_intro dr_27p_big_c_34 dr_27p_big_c_35
  have n_d2_32 : allTree chk_27p_big 2 32 = true := allTree_succ_intro n_d1_32 n_d1_34
  have n_d1_36 : allTree chk_27p_big 1 36 = true := allTree_succ_intro dr_27p_big_c_36 dr_27p_big_c_37
  have n_d1_38 : allTree chk_27p_big 1 38 = true := allTree_succ_intro dr_27p_big_c_38 dr_27p_big_c_39
  have n_d2_36 : allTree chk_27p_big 2 36 = true := allTree_succ_intro n_d1_36 n_d1_38
  have n_d3_32 : allTree chk_27p_big 3 32 = true := allTree_succ_intro n_d2_32 n_d2_36
  have n_d1_40 : allTree chk_27p_big 1 40 = true := allTree_succ_intro dr_27p_big_c_40 dr_27p_big_c_41
  have n_d1_42 : allTree chk_27p_big 1 42 = true := allTree_succ_intro dr_27p_big_c_42 dr_27p_big_c_43
  have n_d2_40 : allTree chk_27p_big 2 40 = true := allTree_succ_intro n_d1_40 n_d1_42
  have n_d1_44 : allTree chk_27p_big 1 44 = true := allTree_succ_intro dr_27p_big_c_44 dr_27p_big_c_45
  have n_d1_46 : allTree chk_27p_big 1 46 = true := allTree_succ_intro dr_27p_big_c_46 dr_27p_big_c_47
  have n_d2_44 : allTree chk_27p_big 2 44 = true := allTree_succ_intro n_d1_44 n_d1_46
  have n_d3_40 : allTree chk_27p_big 3 40 = true := allTree_succ_intro n_d2_40 n_d2_44
  have n_d4_32 : allTree chk_27p_big 4 32 = true := allTree_succ_intro n_d3_32 n_d3_40
  have n_d1_48 : allTree chk_27p_big 1 48 = true := allTree_succ_intro dr_27p_big_c_48 dr_27p_big_c_49
  have n_d1_50 : allTree chk_27p_big 1 50 = true := allTree_succ_intro dr_27p_big_c_50 dr_27p_big_c_51
  have n_d2_48 : allTree chk_27p_big 2 48 = true := allTree_succ_intro n_d1_48 n_d1_50
  have n_d1_52 : allTree chk_27p_big 1 52 = true := allTree_succ_intro dr_27p_big_c_52 dr_27p_big_c_53
  have n_d1_54 : allTree chk_27p_big 1 54 = true := allTree_succ_intro dr_27p_big_c_54 dr_27p_big_c_55
  have n_d2_52 : allTree chk_27p_big 2 52 = true := allTree_succ_intro n_d1_52 n_d1_54
  have n_d3_48 : allTree chk_27p_big 3 48 = true := allTree_succ_intro n_d2_48 n_d2_52
  have n_d1_56 : allTree chk_27p_big 1 56 = true := allTree_succ_intro dr_27p_big_c_56 dr_27p_big_c_57
  have n_d2_56 : allTree chk_27p_big 2 56 = true := allTree_succ_intro n_d1_56 dr_27p_big_emp_d1_58
  have n_d3_56 : allTree chk_27p_big 3 56 = true := allTree_succ_intro n_d2_56 dr_27p_big_emp_d2_60
  have n_d4_48 : allTree chk_27p_big 4 48 = true := allTree_succ_intro n_d3_48 n_d3_56
  have n_d5_32 : allTree chk_27p_big 5 32 = true := allTree_succ_intro n_d4_32 n_d4_48
  have n_d6_0 : allTree chk_27p_big 6 0 = true := allTree_succ_intro n_d5_0 n_d5_32
  exact n_d6_0

private def ksB_27p_sm0 : List (ℕ × ℕ) := [(2, 1), (3, 1), (4, 1), (5, 2), (6, 1), (7, 1), (8, 1), (9, 3), (10, 2), (11, 1), (12, 1), (13, 4), (14, 2), (15, 2), (16, 1), (17, 6), (18, 3), (19, 2), (20, 2), (21, 8), (22, 3), (23, 2), (24, 2), (25, 11), (26, 4), (27, 3), (28, 2), (29, 15), (30, 5), (31, 3), (32, 3), (33, 20), (34, 6), (35, 4), (36, 3), (37, 29), (38, 7), (39, 4), (40, 3), (41, 45), (42, 8), (43, 5), (44, 3), (45, 80), (46, 9), (47, 5), (48, 4), (49, 250), (50, 11), (51, 6), (52, 4), (53, 3), (54, 13), (55, 7), (56, 5), (57, 4), (58, 15), (59, 7), (60, 5), (61, 4), (62, 17), (63, 8), (64, 5), (65, 4)]
private lemma ksB_27p_sm0_sort : strictSorted (ksB_27p_sm0.map Prod.fst) = true := by decide
private lemma ksB_27p_sm0_ok : ksB_27p_sm0.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 27 true kb.2 kb.1) = true := by decide

private def chk_27p_sm0 (j : ℕ) : Bool := checkDRChunk 27 true mac_27p ksB_27p_sm0 32 5 (j * 2 ^ 5)
private lemma dr_27p_sm0_ok : allTree chk_27p_sm0 2 0 = true := by decide

private def ksB_27p_sm1 : List (ℕ × ℕ) := [(66, 20), (67, 9), (68, 6), (69, 5), (70, 24), (71, 10), (72, 6), (73, 5), (74, 29), (75, 11), (76, 7), (77, 5), (78, 36), (79, 12), (80, 8), (81, 6), (82, 45), (83, 13), (84, 8), (85, 6), (86, 58), (87, 15), (88, 9), (89, 6), (90, 80), (91, 16), (92, 9), (93, 7), (94, 124), (95, 18), (96, 10), (97, 7), (98, 250), (99, 20), (100, 11), (101, 8), (103, 23), (104, 12), (105, 8), (106, 6), (107, 26), (108, 13), (109, 9), (110, 7), (111, 29), (112, 14), (113, 9), (114, 7), (115, 33), (116, 15), (117, 10), (118, 7), (119, 38), (120, 16), (121, 10), (122, 8), (123, 45), (124, 17), (125, 11), (126, 8), (127, 53), (128, 19), (129, 12), (130, 9)]
private lemma ksB_27p_sm1_sort : strictSorted (ksB_27p_sm1.map Prod.fst) = true := by decide
private lemma ksB_27p_sm1_ok : ksB_27p_sm1.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 27 true kb.2 kb.1) = true := by decide

private def chk_27p_sm1 (j : ℕ) : Bool := checkDRChunk 27 true mac_27p ksB_27p_sm1 32 5 (j * 2 ^ 5)
private lemma dr_27p_sm1_ok : allTree chk_27p_sm1 2 0 = true := by decide

private def ksB_27p_sm2 : List (ℕ × ℕ) := [(131, 64), (132, 20), (133, 12), (134, 9), (135, 80), (136, 22), (137, 13), (138, 9), (139, 106), (140, 24), (141, 14), (142, 10), (143, 150), (144, 26), (145, 15), (146, 10), (147, 250), (148, 29), (149, 16), (150, 11), (152, 32), (153, 17), (154, 11), (155, 9), (156, 36), (157, 18), (158, 12), (159, 9), (160, 40), (161, 19), (162, 13), (163, 10), (164, 45), (165, 20), (166, 13), (167, 10), (168, 51), (169, 22), (170, 14), (171, 10), (172, 58), (173, 23), (174, 15), (175, 11), (176, 68), (177, 25), (178, 16), (179, 11), (180, 80), (181, 27), (182, 16), (183, 12), (184, 98), (185, 29), (186, 17), (187, 12), (188, 124), (189, 31), (190, 18), (191, 13), (192, 167), (193, 34), (194, 19), (195, 14)]
private lemma ksB_27p_sm2_sort : strictSorted (ksB_27p_sm2.map Prod.fst) = true := by decide
private lemma ksB_27p_sm2_ok : ksB_27p_sm2.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 27 true kb.2 kb.1) = true := by decide

private def chk_27p_sm2 (j : ℕ) : Bool := checkDRChunk 27 true mac_27p ksB_27p_sm2 32 5 (j * 2 ^ 5)
private lemma dr_27p_sm2_ok : allTree chk_27p_sm2 2 0 = true := by decide

private def ksB_27p_sm3 : List (ℕ × ℕ) := [(196, 250), (197, 37), (198, 20), (199, 14), (200, 475), (201, 41), (202, 22), (203, 15), (205, 45), (206, 23), (207, 15), (208, 12), (209, 49), (210, 24), (211, 16), (212, 12), (213, 55), (214, 26), (215, 17), (216, 13), (217, 62), (218, 27), (219, 18), (220, 13), (221, 70), (222, 29), (223, 19), (224, 14), (225, 80), (226, 31), (227, 19), (228, 14), (229, 94), (230, 33), (231, 20), (232, 15), (233, 112), (234, 36), (235, 21), (236, 15), (237, 139), (238, 38), (239, 22), (240, 16), (241, 179), (242, 41), (243, 24), (244, 17), (245, 250), (246, 45), (247, 25), (248, 17), (249, 404), (250, 49)]
private lemma ksB_27p_sm3_sort : strictSorted (ksB_27p_sm3.map Prod.fst) = true := by decide
private lemma ksB_27p_sm3_ok : ksB_27p_sm3.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 27 true kb.2 kb.1) = true := by decide

private def chk_27p_sm3 (j : ℕ) : Bool := checkDRChunk 27 true mac_27p ksB_27p_sm3 32 5 (j * 2 ^ 5)
private lemma dr_27p_sm3_ok : allTree chk_27p_sm3 3 0 = true := by decide
private def cov_27p_fn : ℕ → Bool := checkKsCover 2 250 [ksB_27p_big, ksB_27p_sm0, ksB_27p_sm1, ksB_27p_sm2, ksB_27p_sm3]
private lemma cov_27p_c0 : allTree cov_27p_fn 6 0 = true := by decide
private lemma cov_27p_c1 : allTree cov_27p_fn 6 64 = true := by decide
private lemma cov_27p_c2 : allTree cov_27p_fn 6 128 = true := by decide
private lemma cov_27p_c3 : allTree cov_27p_fn 6 192 = true := by decide
private lemma cov_27p_c4 : allTree cov_27p_fn 6 256 = true := by decide
private lemma cov_27p_c5 : allTree cov_27p_fn 6 320 = true := by decide
private lemma cov_27p_c6 : allTree cov_27p_fn 6 384 = true := by decide
private lemma cov_27p_c7 : allTree cov_27p_fn 6 448 = true := by decide

private lemma cov_27p_ok : allTree cov_27p_fn 9 0 = true := by
  have g0 := allTree_succ_intro cov_27p_c0 cov_27p_c1
  have g1 := allTree_succ_intro cov_27p_c2 cov_27p_c3
  have g2 := allTree_succ_intro cov_27p_c4 cov_27p_c5
  have g3 := allTree_succ_intro cov_27p_c6 cov_27p_c7
  exact allTree_succ_intro (allTree_succ_intro g0 g1) (allTree_succ_intro g2 g3)


private lemma dr_27p_range_empty :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 27 1 k → False := by
  intro k hk_lo hk_hi c
  obtain ⟨L, hL_mem, ⟨k', B⟩, hkb_mem, hfst⟩ :=
    checkKsCover_mem (sublists := [ksB_27p_big, ksB_27p_sm0, ksB_27p_sm1, ksB_27p_sm2, ksB_27p_sm3]) cov_27p_ok hk_lo hk_hi (by omega)
  dsimp at hfst; subst hfst
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL_mem
  rcases hL_mem with rfl | rfl | rfl | rfl | rfl
  · exact checkDRList_sound (a := 27) (k_hi := 250) (dOdd := 5) (dChunks := 6)
      (b := 1) (macT := mac_27p) (ksB := ksB_27p_big) (blocks := 32)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_27p check_mac_27p ksB_27p_big_sort ksB_27p_big_ok dr_27p_big_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 27) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := 1) (macT := mac_27p) (ksB := ksB_27p_sm0) (blocks := 32)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_27p check_mac_27p ksB_27p_sm0_sort ksB_27p_sm0_ok dr_27p_sm0_ok hkb_mem c
  · exact checkDRList_sound (a := 27) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := 1) (macT := mac_27p) (ksB := ksB_27p_sm1) (blocks := 32)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_27p check_mac_27p ksB_27p_sm1_sort ksB_27p_sm1_ok dr_27p_sm1_ok hkb_mem c
  · exact checkDRList_sound (a := 27) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := 1) (macT := mac_27p) (ksB := ksB_27p_sm2) (blocks := 32)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_27p check_mac_27p ksB_27p_sm2_sort ksB_27p_sm2_ok dr_27p_sm2_ok hkb_mem c
  · exact checkDRList_sound (a := 27) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := 1) (macT := mac_27p) (ksB := ksB_27p_sm3) (blocks := 32)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_27p check_mac_27p ksB_27p_sm3_sort ksB_27p_sm3_ok dr_27p_sm3_ok hkb_mem c

private def mac_27m (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) ((5, 28697814, 107615)) ((2, 5832, 67))) (cond (Nat.ble r 6) ((4, 1062882, 20587)) ((4, 1062882, 28883)))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) ((5, 57395628, 2008847)) ((2, 11664, 499))) (cond (Nat.ble r 14) ((4, 2125764, 107615)) ((2, 23328, 1363))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) ((2, 46656, 3091)) ((0, 256, 19))) (cond (Nat.ble r 22) ((3, 39366, 3223)) ((2, 5832, 523)))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) ((4, 1062882, 103631)) ((2, 2916, 307))) (cond (Nat.ble r 30) ((4, 2125764, 240475)) ((3, 314928, 38083)))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) ((3, 314928, 40547)) ((2, 1458, 199))) (cond (Nat.ble r 38) ((3, 39366, 5683)) ((4, 1062882, 161743)))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) ((7, 20920706406, 3347313025)) ((3, 157464, 26419))) (cond (Nat.ble r 46) ((5, 28697814, 5040029)) ((3, 157464, 28883))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) ((3, 157464, 30115)) ((1, 216, 43))) (cond (Nat.ble r 54) ((4, 1062882, 219881)) ((2, 1458, 313)))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) ((5, 57395628, 12770527)) ((3, 39366, 9065))) (cond (Nat.ble r 62) ((2, 23328, 5555)) ((6, 774840978, 190553485))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) ((6, 774840978, 196615849)) ((3, 78732, 20587))) (cond (Nat.ble r 70) ((2, 5832, 1571)) ((4, 2125764, 589207)))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) ((5, 28697814, 8178877)) ((3, 78732, 23051))) (cond (Nat.ble r 78) ((3, 314928, 94675)) ((3, 78732, 24283))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) ((3, 78732, 24899)) ((1, 108, 35))) (cond (Nat.ble r 86) ((4, 1062882, 352741)) ((3, 78732, 26743)))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) ((4, 2125764, 738703)) ((1, 864, 307))) (cond (Nat.ble r 94) ((3, 157464, 57179)) ((5, 28697814, 10644763)))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) ((5, 28697814, 10869295)) ((2, 2916, 1127))) (cond (Nat.ble r 102) ((2, 1458, 575)) ((2, 11664, 4691)))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) ((6, 774840978, 317684801)) ((5, 28697814, 11989309))) (cond (Nat.ble r 110) ((6, 774840978, 329791027)) ((5, 28697814, 12438373))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) ((5, 28697814, 12662905)) ((3, 39366, 17671))) (cond (Nat.ble r 118) ((4, 2125764, 971203)) ((2, 2916, 1355)))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) ((5, 28697814, 13559717)) ((4, 1062882, 510475))) (cond (Nat.ble r 126) ((3, 78732, 38431)) ((4, 4251528, 2108443)))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) ((4, 4251528, 2141707)) ((3, 39366, 20135))) (cond (Nat.ble r 134) ((3, 78732, 40891)) ((3, 157464, 83011)))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) ((6, 774840978, 414539923)) ((3, 39366, 21367))) (cond (Nat.ble r 142) ((5, 28697814, 15801709)) ((3, 39366, 21983))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) ((3, 39366, 22291)) ((1, 54, 31))) (cond (Nat.ble r 150) ((2, 11664, 6787)) ((3, 39366, 23213)))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) ((3, 629856, 376339)) ((3, 39366, 23827))) (cond (Nat.ble r 158) ((5, 28697814, 17595319)) ((4, 1062882, 659971)))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) ((4, 1062882, 668287)) ((1, 432, 275))) (cond (Nat.ble r 166) ((2, 2916, 1879)) ((3, 78732, 51347)))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) ((6, 1549681956, 1022790091)) ((4, 1062882, 709769))) (cond (Nat.ble r 174) ((4, 4251528, 2872435)) ((4, 1062882, 726401))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) ((4, 1062882, 734717)) ((2, 1458, 1019))) (cond (Nat.ble r 182) ((3, 157464, 111307)) ((1, 1728, 1235)))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) ((6, 774840978, 559822603)) ((2, 5832, 4259))) (cond (Nat.ble r 190) ((3, 39366, 29057)) ((5, 57395628, 42812887))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) ((5, 57395628, 43261951)) ((4, 1062882, 809365))) (cond (Nat.ble r 198) ((3, 39366, 30287)) ((5, 28697814, 22303201)))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) ((4, 8503056, 6674899)) ((4, 1062882, 842629))) (cond (Nat.ble r 206) ((4, 1062882, 850969)) ((4, 1062882, 859261))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) ((4, 1062882, 867577)) ((2, 1458, 1201))) (cond (Nat.ble r 214) ((3, 78732, 65495)) ((4, 1062882, 892471)))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) ((5, 28697814, 24321397)) ((2, 1458, 1247))) (cond (Nat.ble r 222) ((4, 1062882, 917399)) ((4, 2125764, 1851383)))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) ((4, 2125764, 1868015)) ((3, 39366, 34897))) (cond (Nat.ble r 230) ((1, 3456, 3091)) ((3, 39366, 35515)))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) ((5, 114791256, 104460043)) ((4, 2125764, 1950979))) (cond (Nat.ble r 238) ((5, 57395628, 53126779)) ((4, 2125764, 1984243))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) ((4, 2125764, 2000875)) ((2, 2916, 2767))) (cond (Nat.ble r 246) ((5, 28697814, 27460147)) ((3, 39366, 37975)))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) ((4, 4251528, 4134611)) ((3, 78732, 77179))) (cond (Nat.ble r 254) ((4, 1062882, 1050259)) ((5, 28697814, 28580897))))))))
private lemma check_mac_27m : checkMacTable 27 false mac_27m = true := by decide
private lemma hpow_27m : fastPowR 27 10 250 < (((2 ^ 256) ^ 2) ^ 2) ^ 2 := by decide


private def ksB_27m_big : List (ℕ × ℕ) := [(155, 1096), (208, 670)]
private lemma ksB_27m_big_sort : strictSorted (ksB_27m_big.map Prod.fst) = true := by decide
private lemma ksB_27m_big_ok : ksB_27m_big.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 5 * 2 ^ 5)) &&
    checkBmin2048 27 false kb.2 kb.1) = true := by decide

private def chk_27m_big (j : ℕ) : Bool := checkDRChunk 27 false mac_27m ksB_27m_big 32 5 (j * 2 ^ 5)
private lemma dr_27m_big_c_0 : allTree chk_27m_big 0 0 = true := by decide
private lemma dr_27m_big_c_1 : allTree chk_27m_big 0 1 = true := by decide
private lemma dr_27m_big_c_2 : allTree chk_27m_big 0 2 = true := by decide
private lemma dr_27m_big_c_3 : allTree chk_27m_big 0 3 = true := by decide
private lemma dr_27m_big_c_4 : allTree chk_27m_big 0 4 = true := by decide
private lemma dr_27m_big_c_5 : allTree chk_27m_big 0 5 = true := by decide
private lemma dr_27m_big_c_6 : allTree chk_27m_big 0 6 = true := by decide
private lemma dr_27m_big_c_7 : allTree chk_27m_big 0 7 = true := by decide
private lemma dr_27m_big_c_8 : allTree chk_27m_big 0 8 = true := by decide
private lemma dr_27m_big_c_9 : allTree chk_27m_big 0 9 = true := by decide
private lemma dr_27m_big_c_10 : allTree chk_27m_big 0 10 = true := by decide
private lemma dr_27m_big_c_11 : allTree chk_27m_big 0 11 = true := by decide
private lemma dr_27m_big_c_12 : allTree chk_27m_big 0 12 = true := by decide
private lemma dr_27m_big_c_13 : allTree chk_27m_big 0 13 = true := by decide
private lemma dr_27m_big_c_14 : allTree chk_27m_big 0 14 = true := by decide
private lemma dr_27m_big_c_15 : allTree chk_27m_big 0 15 = true := by decide
private lemma dr_27m_big_c_16 : allTree chk_27m_big 0 16 = true := by decide
private lemma dr_27m_big_c_17 : allTree chk_27m_big 0 17 = true := by decide
private lemma dr_27m_big_emp_d1_18 : allTree chk_27m_big 1 18 = true := by decide
private lemma dr_27m_big_emp_d2_20 : allTree chk_27m_big 2 20 = true := by decide
private lemma dr_27m_big_emp_d3_24 : allTree chk_27m_big 3 24 = true := by decide
private lemma dr_27m_big_chunks_ok : allTree chk_27m_big 5 0 = true := by
  have n_d1_0 : allTree chk_27m_big 1 0 = true := allTree_succ_intro dr_27m_big_c_0 dr_27m_big_c_1
  have n_d1_2 : allTree chk_27m_big 1 2 = true := allTree_succ_intro dr_27m_big_c_2 dr_27m_big_c_3
  have n_d2_0 : allTree chk_27m_big 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_27m_big 1 4 = true := allTree_succ_intro dr_27m_big_c_4 dr_27m_big_c_5
  have n_d1_6 : allTree chk_27m_big 1 6 = true := allTree_succ_intro dr_27m_big_c_6 dr_27m_big_c_7
  have n_d2_4 : allTree chk_27m_big 2 4 = true := allTree_succ_intro n_d1_4 n_d1_6
  have n_d3_0 : allTree chk_27m_big 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  have n_d1_8 : allTree chk_27m_big 1 8 = true := allTree_succ_intro dr_27m_big_c_8 dr_27m_big_c_9
  have n_d1_10 : allTree chk_27m_big 1 10 = true := allTree_succ_intro dr_27m_big_c_10 dr_27m_big_c_11
  have n_d2_8 : allTree chk_27m_big 2 8 = true := allTree_succ_intro n_d1_8 n_d1_10
  have n_d1_12 : allTree chk_27m_big 1 12 = true := allTree_succ_intro dr_27m_big_c_12 dr_27m_big_c_13
  have n_d1_14 : allTree chk_27m_big 1 14 = true := allTree_succ_intro dr_27m_big_c_14 dr_27m_big_c_15
  have n_d2_12 : allTree chk_27m_big 2 12 = true := allTree_succ_intro n_d1_12 n_d1_14
  have n_d3_8 : allTree chk_27m_big 3 8 = true := allTree_succ_intro n_d2_8 n_d2_12
  have n_d4_0 : allTree chk_27m_big 4 0 = true := allTree_succ_intro n_d3_0 n_d3_8
  have n_d1_16 : allTree chk_27m_big 1 16 = true := allTree_succ_intro dr_27m_big_c_16 dr_27m_big_c_17
  have n_d2_16 : allTree chk_27m_big 2 16 = true := allTree_succ_intro n_d1_16 dr_27m_big_emp_d1_18
  have n_d3_16 : allTree chk_27m_big 3 16 = true := allTree_succ_intro n_d2_16 dr_27m_big_emp_d2_20
  have n_d4_16 : allTree chk_27m_big 4 16 = true := allTree_succ_intro n_d3_16 dr_27m_big_emp_d3_24
  have n_d5_0 : allTree chk_27m_big 5 0 = true := allTree_succ_intro n_d4_0 n_d4_16
  exact n_d5_0

private def ksB_27m_sm0 : List (ℕ × ℕ) := [(2, 1), (3, 1), (4, 11), (5, 1), (6, 1), (7, 2), (8, 11), (9, 1), (10, 1), (11, 2), (12, 11), (13, 1), (14, 2), (15, 3), (16, 11), (17, 2), (18, 2), (19, 3), (20, 11), (21, 2), (22, 2), (23, 4), (24, 11), (25, 2), (26, 3), (27, 4), (28, 11), (29, 2), (30, 3), (31, 5), (32, 11), (33, 2), (34, 3), (35, 5), (36, 11), (37, 3), (38, 3), (39, 5), (40, 11), (41, 3), (42, 4), (43, 6), (44, 11), (45, 3), (46, 4), (47, 6), (48, 11), (49, 3), (50, 4), (51, 6), (52, 11), (53, 314), (54, 4), (55, 6), (56, 11), (57, 107), (58, 4), (59, 6), (60, 11), (61, 68), (62, 5), (63, 7), (64, 11), (65, 52)]
private lemma ksB_27m_sm0_sort : strictSorted (ksB_27m_sm0.map Prod.fst) = true := by decide
private lemma ksB_27m_sm0_ok : ksB_27m_sm0.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 27 false kb.2 kb.1) = true := by decide

private def chk_27m_sm0 (j : ℕ) : Bool := checkDRChunk 27 false mac_27m ksB_27m_sm0 32 5 (j * 2 ^ 5)
private lemma dr_27m_sm0_ok : allTree chk_27m_sm0 3 0 = true := by decide

private def ksB_27m_sm1 : List (ℕ × ℕ) := [(66, 5), (67, 7), (68, 11), (69, 43), (70, 5), (71, 7), (72, 11), (73, 37), (74, 5), (75, 7), (76, 11), (77, 33), (78, 5), (79, 7), (80, 11), (81, 30), (82, 5), (83, 7), (84, 11), (85, 28), (86, 6), (87, 7), (88, 11), (89, 26), (90, 6), (91, 8), (92, 11), (93, 25), (94, 6), (95, 8), (96, 11), (97, 24), (98, 6), (99, 8), (100, 11), (101, 23), (102, 6), (103, 8), (104, 11), (105, 22), (106, 314), (107, 8), (108, 11), (109, 21), (110, 157), (111, 8), (112, 11), (113, 20), (114, 107), (115, 8), (116, 11), (117, 20), (118, 83), (119, 8), (120, 11), (121, 19), (122, 68), (123, 8), (124, 11), (125, 19), (126, 59), (127, 8), (128, 11), (129, 19)]
private lemma ksB_27m_sm1_sort : strictSorted (ksB_27m_sm1.map Prod.fst) = true := by decide
private lemma ksB_27m_sm1_ok : ksB_27m_sm1.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 27 false kb.2 kb.1) = true := by decide

private def chk_27m_sm1 (j : ℕ) : Bool := checkDRChunk 27 false mac_27m ksB_27m_sm1 32 5 (j * 2 ^ 5)
private lemma dr_27m_sm1_ok : allTree chk_27m_sm1 3 0 = true := by decide

private def ksB_27m_sm2 : List (ℕ × ℕ) := [(130, 52), (131, 8), (132, 11), (133, 18), (134, 47), (135, 8), (136, 11), (137, 18), (138, 43), (139, 9), (140, 11), (141, 18), (142, 40), (143, 9), (144, 11), (145, 17), (146, 37), (147, 9), (148, 11), (149, 17), (150, 35), (151, 9), (152, 11), (153, 17), (154, 33), (156, 11), (157, 17), (158, 32), (159, 314), (160, 11), (161, 17), (162, 30), (163, 187), (164, 11), (165, 16), (166, 29), (167, 135), (168, 11), (169, 16), (170, 28), (171, 107), (172, 11), (173, 16), (174, 27), (175, 89), (176, 11), (177, 16), (178, 26), (179, 77), (180, 11), (181, 16), (182, 25), (183, 68), (184, 11), (185, 16), (186, 25), (187, 61), (188, 11), (189, 16), (190, 24), (191, 56), (192, 11), (193, 15), (194, 24)]
private lemma ksB_27m_sm2_sort : strictSorted (ksB_27m_sm2.map Prod.fst) = true := by decide
private lemma ksB_27m_sm2_ok : ksB_27m_sm2.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 27 false kb.2 kb.1) = true := by decide

private def chk_27m_sm2 (j : ℕ) : Bool := checkDRChunk 27 false mac_27m ksB_27m_sm2 32 5 (j * 2 ^ 5)
private lemma dr_27m_sm2_ok : allTree chk_27m_sm2 3 0 = true := by decide

private def ksB_27m_sm3 : List (ℕ × ℕ) := [(195, 52), (196, 11), (197, 15), (198, 23), (199, 48), (200, 11), (201, 15), (202, 23), (203, 45), (204, 11), (205, 15), (206, 22), (207, 43), (209, 15), (210, 22), (211, 41), (212, 314), (213, 15), (214, 21), (215, 39), (216, 208), (217, 15), (218, 21), (219, 37), (220, 157), (221, 15), (222, 21), (223, 36), (224, 127), (225, 15), (226, 20), (227, 34), (228, 107), (229, 15), (230, 20), (231, 33), (232, 93), (233, 15), (234, 20), (235, 32), (236, 83), (237, 14), (238, 20), (239, 31), (240, 75), (241, 14), (242, 19), (243, 30), (244, 68), (245, 14), (246, 19), (247, 29), (248, 63), (249, 14), (250, 19)]
private lemma ksB_27m_sm3_sort : strictSorted (ksB_27m_sm3.map Prod.fst) = true := by decide
private lemma ksB_27m_sm3_ok : ksB_27m_sm3.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 27 false kb.2 kb.1) = true := by decide

private def chk_27m_sm3 (j : ℕ) : Bool := checkDRChunk 27 false mac_27m ksB_27m_sm3 32 5 (j * 2 ^ 5)
private lemma dr_27m_sm3_ok : allTree chk_27m_sm3 3 0 = true := by decide
private def cov_27m_fn : ℕ → Bool := checkKsCover 2 250 [ksB_27m_big, ksB_27m_sm0, ksB_27m_sm1, ksB_27m_sm2, ksB_27m_sm3]
private lemma cov_27m_c0 : allTree cov_27m_fn 6 0 = true := by decide
private lemma cov_27m_c1 : allTree cov_27m_fn 6 64 = true := by decide
private lemma cov_27m_c2 : allTree cov_27m_fn 6 128 = true := by decide
private lemma cov_27m_c3 : allTree cov_27m_fn 6 192 = true := by decide
private lemma cov_27m_c4 : allTree cov_27m_fn 6 256 = true := by decide
private lemma cov_27m_c5 : allTree cov_27m_fn 6 320 = true := by decide
private lemma cov_27m_c6 : allTree cov_27m_fn 6 384 = true := by decide
private lemma cov_27m_c7 : allTree cov_27m_fn 6 448 = true := by decide

private lemma cov_27m_ok : allTree cov_27m_fn 9 0 = true := by
  have g0 := allTree_succ_intro cov_27m_c0 cov_27m_c1
  have g1 := allTree_succ_intro cov_27m_c2 cov_27m_c3
  have g2 := allTree_succ_intro cov_27m_c4 cov_27m_c5
  have g3 := allTree_succ_intro cov_27m_c6 cov_27m_c7
  exact allTree_succ_intro (allTree_succ_intro g0 g1) (allTree_succ_intro g2 g3)


private lemma dr_27m_range_empty :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 27 (-1) k → False := by
  intro k hk_lo hk_hi c
  obtain ⟨L, hL_mem, ⟨k', B⟩, hkb_mem, hfst⟩ :=
    checkKsCover_mem (sublists := [ksB_27m_big, ksB_27m_sm0, ksB_27m_sm1, ksB_27m_sm2, ksB_27m_sm3]) cov_27m_ok hk_lo hk_hi (by omega)
  dsimp at hfst; subst hfst
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL_mem
  rcases hL_mem with rfl | rfl | rfl | rfl | rfl
  · exact checkDRList_sound (a := 27) (k_hi := 250) (dOdd := 5) (dChunks := 5)
      (b := (-1)) (macT := mac_27m) (ksB := ksB_27m_big) (blocks := 32)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_27m check_mac_27m ksB_27m_big_sort ksB_27m_big_ok dr_27m_big_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 27) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := (-1)) (macT := mac_27m) (ksB := ksB_27m_sm0) (blocks := 32)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_27m check_mac_27m ksB_27m_sm0_sort ksB_27m_sm0_ok dr_27m_sm0_ok hkb_mem c
  · exact checkDRList_sound (a := 27) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := (-1)) (macT := mac_27m) (ksB := ksB_27m_sm1) (blocks := 32)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_27m check_mac_27m ksB_27m_sm1_sort ksB_27m_sm1_ok dr_27m_sm1_ok hkb_mem c
  · exact checkDRList_sound (a := 27) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := (-1)) (macT := mac_27m) (ksB := ksB_27m_sm2) (blocks := 32)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_27m check_mac_27m ksB_27m_sm2_sort ksB_27m_sm2_ok dr_27m_sm2_ok hkb_mem c
  · exact checkDRList_sound (a := 27) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := (-1)) (macT := mac_27m) (ksB := ksB_27m_sm3) (blocks := 32)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_27m check_mac_27m ksB_27m_sm3_sort ksB_27m_sm3_ok dr_27m_sm3_ok hkb_mem c

private def mac_29p (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) ((6, 1189646642, 4819989)) ((1, 928, 11))) (cond (Nat.ble r 6) ((4, 1414562, 27833)) ((3, 97556, 2683)))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) ((2, 13456, 475)) ((2, 1682, 73))) (cond (Nat.ble r 14) ((6, 1189646642, 60583857)) ((6, 1189646642, 69889841))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) ((4, 2829124, 188283)) ((3, 195112, 14515))) (cond (Nat.ble r 22) ((4, 1414562, 116243)) ((2, 13456, 1211)))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) ((3, 48778, 4771)) ((3, 48778, 5155))) (cond (Nat.ble r 30) ((3, 780448, 88523)) ((4, 2829124, 343027)))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) ((4, 2829124, 365103)) ((3, 97556, 13355))) (cond (Nat.ble r 38) ((3, 48778, 7057)) ((3, 48778, 7439)))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) ((5, 41022298, 6575997)) ((2, 1682, 283))) (cond (Nat.ble r 46) ((6, 1189646642, 209289687)) ((4, 2829124, 519847))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) ((3, 97556, 18687)) ((2, 13456, 2683))) (cond (Nat.ble r 54) ((6, 1189646642, 246466201)) ((5, 41022298, 8819785)))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) ((2, 6728, 1499)) ((1, 464, 107))) (cond (Nat.ble r 62) ((5, 82044596, 19561559)) ((3, 97556, 24023))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) ((5, 41022298, 10421781)) ((3, 48778, 12775))) (cond (Nat.ble r 70) ((4, 2829124, 762947)) ((2, 6728, 1867)))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) ((4, 1414562, 403579)) ((1, 58, 17))) (cond (Nat.ble r 78) ((5, 41022298, 12344673)) ((5, 41022298, 12665569))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) ((3, 195112, 61763)) ((5, 41022298, 13307361))) (cond (Nat.ble r 86) ((4, 2829124, 939767)) ((4, 1414562, 480951)))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) ((2, 1682, 585)) ((3, 97556, 34699))) (cond (Nat.ble r 94) ((5, 41022298, 14908567)) ((3, 195112, 72435)))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) ((3, 390224, 147915)) ((2, 6728, 2603))) (cond (Nat.ble r 102) ((3, 97556, 38503)) ((2, 1682, 677)))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) ((4, 1414562, 580399)) ((2, 3364, 1407))) (cond (Nat.ble r 110) ((6, 2379293284, 1013402695)) ((3, 390224, 169259))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) ((2, 26912, 11883)) ((4, 1414562, 635695))) (cond (Nat.ble r 118) ((5, 41022298, 18754409)) ((4, 1414562, 657771)))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) ((4, 1414562, 668813)) ((3, 48778, 23447))) (cond (Nat.ble r 126) ((4, 5658248, 2763635)) ((2, 26912, 13355)))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) ((5, 82044596, 41354711)) ((2, 1682, 861))) (cond (Nat.ble r 134) ((3, 195112, 101395)) ((4, 1414562, 746185)))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) ((3, 48778, 26111)) ((1, 116, 63))) (cond (Nat.ble r 142) ((5, 82044596, 45200495)) ((5, 82044596, 45842287))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) ((5, 41022298, 23241253)) ((4, 1414562, 812515))) (cond (Nat.ble r 150) ((3, 390224, 227179)) ((3, 48778, 28779)))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) ((2, 3364, 2011)) ((2, 6728, 4075))) (cond (Nat.ble r 158) ((4, 1414562, 867729)) ((5, 41022298, 25485041)))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) ((5, 41022298, 25805143)) ((4, 1414562, 900929))) (cond (Nat.ble r 166) ((2, 53824, 34699)) ((2, 3364, 2195)))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) ((4, 2829124, 1868079)) ((1, 232, 155))) (cond (Nat.ble r 174) ((5, 164089192, 110912139)) ((5, 41022298, 28048931))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) ((4, 1414562, 978243)) ((3, 48778, 34115))) (cond (Nat.ble r 182) ((5, 82044596, 58019967)) ((4, 2829124, 2022823)))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) ((3, 48778, 35257)) ((2, 1682, 1229))) (cond (Nat.ble r 190) ((6, 1189646642, 878465927)) ((4, 1414562, 1055615))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) ((4, 5658248, 4266611)) ((2, 3364, 2563))) (cond (Nat.ble r 198) ((5, 41022298, 31573881)) ((3, 48778, 37925)))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) ((3, 97556, 76611)) ((0, 256, 203))) (cond (Nat.ble r 206) ((4, 11316496, 9063675)) ((4, 5658248, 4576099))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) ((4, 1414562, 1155063)) ((4, 2829124, 2332311))) (cond (Nat.ble r 214) ((5, 41022298, 34137771)) ((3, 97556, 81947)))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) ((1, 3712, 3147)) ((4, 1414562, 1210417))) (cond (Nat.ble r 222) ((4, 2829124, 2442739)) ((4, 1414562, 1232435)))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) ((4, 1414562, 1243473)) ((3, 48778, 43261))) (cond (Nat.ble r 230) ((4, 1414562, 1265575)) ((1, 1856, 1675)))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) ((3, 195112, 177611)) ((3, 48778, 44791))) (cond (Nat.ble r 238) ((7, 34499752618, 31944215387)) ((4, 1414562, 1320845))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) ((3, 48778, 45927)) ((3, 97556, 92619))) (cond (Nat.ble r 246) ((4, 5658248, 5415939)) ((3, 195112, 188283)))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) ((3, 97556, 94903)) ((2, 3364, 3299))) (cond (Nat.ble r 254) ((5, 41022298, 40547503)) ((3, 48778, 48595))))))))
private lemma check_mac_29p : checkMacTable 29 true mac_29p = true := by decide
private lemma hpow_29p : fastPowR 29 10 250 < (((2 ^ 256) ^ 2) ^ 2) ^ 2 := by decide


private def ksB_29p_big : List (ℕ × ℕ) := [(155, 596), (162, 1139), (169, 6938)]
private lemma ksB_29p_big_sort : strictSorted (ksB_29p_big.map Prod.fst) = true := by decide
private lemma ksB_29p_big_ok : ksB_29p_big.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 7 * 2 ^ 5)) &&
    checkBmin2048 29 true kb.2 kb.1) = true := by decide

private def chk_29p_big (j : ℕ) : Bool := checkDRChunk 29 true mac_29p ksB_29p_big 32 5 (j * 2 ^ 5)
private lemma dr_29p_big_c_0 : allTree chk_29p_big 0 0 = true := by decide
private lemma dr_29p_big_c_1 : allTree chk_29p_big 0 1 = true := by decide
private lemma dr_29p_big_c_2 : allTree chk_29p_big 0 2 = true := by decide
private lemma dr_29p_big_c_3 : allTree chk_29p_big 0 3 = true := by decide
private lemma dr_29p_big_c_4 : allTree chk_29p_big 0 4 = true := by decide
private lemma dr_29p_big_c_5 : allTree chk_29p_big 0 5 = true := by decide
private lemma dr_29p_big_c_6 : allTree chk_29p_big 0 6 = true := by decide
private lemma dr_29p_big_c_7 : allTree chk_29p_big 0 7 = true := by decide
private lemma dr_29p_big_c_8 : allTree chk_29p_big 0 8 = true := by decide
private lemma dr_29p_big_c_9 : allTree chk_29p_big 0 9 = true := by decide
private lemma dr_29p_big_c_10 : allTree chk_29p_big 0 10 = true := by decide
private lemma dr_29p_big_c_11 : allTree chk_29p_big 0 11 = true := by decide
private lemma dr_29p_big_c_12 : allTree chk_29p_big 0 12 = true := by decide
private lemma dr_29p_big_c_13 : allTree chk_29p_big 0 13 = true := by decide
private lemma dr_29p_big_c_14 : allTree chk_29p_big 0 14 = true := by decide
private lemma dr_29p_big_c_15 : allTree chk_29p_big 0 15 = true := by decide
private lemma dr_29p_big_c_16 : allTree chk_29p_big 0 16 = true := by decide
private lemma dr_29p_big_c_17 : allTree chk_29p_big 0 17 = true := by decide
private lemma dr_29p_big_c_18 : allTree chk_29p_big 0 18 = true := by decide
private lemma dr_29p_big_c_19 : allTree chk_29p_big 0 19 = true := by decide
private lemma dr_29p_big_c_20 : allTree chk_29p_big 0 20 = true := by decide
private lemma dr_29p_big_c_21 : allTree chk_29p_big 0 21 = true := by decide
private lemma dr_29p_big_c_22 : allTree chk_29p_big 0 22 = true := by decide
private lemma dr_29p_big_c_23 : allTree chk_29p_big 0 23 = true := by decide
private lemma dr_29p_big_c_24 : allTree chk_29p_big 0 24 = true := by decide
private lemma dr_29p_big_c_25 : allTree chk_29p_big 0 25 = true := by decide
private lemma dr_29p_big_c_26 : allTree chk_29p_big 0 26 = true := by decide
private lemma dr_29p_big_c_27 : allTree chk_29p_big 0 27 = true := by decide
private lemma dr_29p_big_c_28 : allTree chk_29p_big 0 28 = true := by decide
private lemma dr_29p_big_c_29 : allTree chk_29p_big 0 29 = true := by decide
private lemma dr_29p_big_c_30 : allTree chk_29p_big 0 30 = true := by decide
private lemma dr_29p_big_c_31 : allTree chk_29p_big 0 31 = true := by decide
private lemma dr_29p_big_c_32 : allTree chk_29p_big 0 32 = true := by decide
private lemma dr_29p_big_c_33 : allTree chk_29p_big 0 33 = true := by decide
private lemma dr_29p_big_c_34 : allTree chk_29p_big 0 34 = true := by decide
private lemma dr_29p_big_c_35 : allTree chk_29p_big 0 35 = true := by decide
private lemma dr_29p_big_c_36 : allTree chk_29p_big 0 36 = true := by decide
private lemma dr_29p_big_c_37 : allTree chk_29p_big 0 37 = true := by decide
private lemma dr_29p_big_c_38 : allTree chk_29p_big 0 38 = true := by decide
private lemma dr_29p_big_c_39 : allTree chk_29p_big 0 39 = true := by decide
private lemma dr_29p_big_c_40 : allTree chk_29p_big 0 40 = true := by decide
private lemma dr_29p_big_c_41 : allTree chk_29p_big 0 41 = true := by decide
private lemma dr_29p_big_c_42 : allTree chk_29p_big 0 42 = true := by decide
private lemma dr_29p_big_c_43 : allTree chk_29p_big 0 43 = true := by decide
private lemma dr_29p_big_c_44 : allTree chk_29p_big 0 44 = true := by decide
private lemma dr_29p_big_c_45 : allTree chk_29p_big 0 45 = true := by decide
private lemma dr_29p_big_c_46 : allTree chk_29p_big 0 46 = true := by decide
private lemma dr_29p_big_c_47 : allTree chk_29p_big 0 47 = true := by decide
private lemma dr_29p_big_c_48 : allTree chk_29p_big 0 48 = true := by decide
private lemma dr_29p_big_c_49 : allTree chk_29p_big 0 49 = true := by decide
private lemma dr_29p_big_c_50 : allTree chk_29p_big 0 50 = true := by decide
private lemma dr_29p_big_c_51 : allTree chk_29p_big 0 51 = true := by decide
private lemma dr_29p_big_c_52 : allTree chk_29p_big 0 52 = true := by decide
private lemma dr_29p_big_c_53 : allTree chk_29p_big 0 53 = true := by decide
private lemma dr_29p_big_c_54 : allTree chk_29p_big 0 54 = true := by decide
private lemma dr_29p_big_c_55 : allTree chk_29p_big 0 55 = true := by decide
private lemma dr_29p_big_c_56 : allTree chk_29p_big 0 56 = true := by decide
private lemma dr_29p_big_c_57 : allTree chk_29p_big 0 57 = true := by decide
private lemma dr_29p_big_c_58 : allTree chk_29p_big 0 58 = true := by decide
private lemma dr_29p_big_c_59 : allTree chk_29p_big 0 59 = true := by decide
private lemma dr_29p_big_c_60 : allTree chk_29p_big 0 60 = true := by decide
private lemma dr_29p_big_c_61 : allTree chk_29p_big 0 61 = true := by decide
private lemma dr_29p_big_c_62 : allTree chk_29p_big 0 62 = true := by decide
private lemma dr_29p_big_c_63 : allTree chk_29p_big 0 63 = true := by decide
private lemma dr_29p_big_c_64 : allTree chk_29p_big 0 64 = true := by decide
private lemma dr_29p_big_c_65 : allTree chk_29p_big 0 65 = true := by decide
private lemma dr_29p_big_c_66 : allTree chk_29p_big 0 66 = true := by decide
private lemma dr_29p_big_c_67 : allTree chk_29p_big 0 67 = true := by decide
private lemma dr_29p_big_c_68 : allTree chk_29p_big 0 68 = true := by decide
private lemma dr_29p_big_c_69 : allTree chk_29p_big 0 69 = true := by decide
private lemma dr_29p_big_c_70 : allTree chk_29p_big 0 70 = true := by decide
private lemma dr_29p_big_c_71 : allTree chk_29p_big 0 71 = true := by decide
private lemma dr_29p_big_c_72 : allTree chk_29p_big 0 72 = true := by decide
private lemma dr_29p_big_c_73 : allTree chk_29p_big 0 73 = true := by decide
private lemma dr_29p_big_c_74 : allTree chk_29p_big 0 74 = true := by decide
private lemma dr_29p_big_c_75 : allTree chk_29p_big 0 75 = true := by decide
private lemma dr_29p_big_c_76 : allTree chk_29p_big 0 76 = true := by decide
private lemma dr_29p_big_c_77 : allTree chk_29p_big 0 77 = true := by decide
private lemma dr_29p_big_c_78 : allTree chk_29p_big 0 78 = true := by decide
private lemma dr_29p_big_c_79 : allTree chk_29p_big 0 79 = true := by decide
private lemma dr_29p_big_c_80 : allTree chk_29p_big 0 80 = true := by decide
private lemma dr_29p_big_c_81 : allTree chk_29p_big 0 81 = true := by decide
private lemma dr_29p_big_c_82 : allTree chk_29p_big 0 82 = true := by decide
private lemma dr_29p_big_c_83 : allTree chk_29p_big 0 83 = true := by decide
private lemma dr_29p_big_c_84 : allTree chk_29p_big 0 84 = true := by decide
private lemma dr_29p_big_c_85 : allTree chk_29p_big 0 85 = true := by decide
private lemma dr_29p_big_c_86 : allTree chk_29p_big 0 86 = true := by decide
private lemma dr_29p_big_c_87 : allTree chk_29p_big 0 87 = true := by decide
private lemma dr_29p_big_c_88 : allTree chk_29p_big 0 88 = true := by decide
private lemma dr_29p_big_c_89 : allTree chk_29p_big 0 89 = true := by decide
private lemma dr_29p_big_c_90 : allTree chk_29p_big 0 90 = true := by decide
private lemma dr_29p_big_c_91 : allTree chk_29p_big 0 91 = true := by decide
private lemma dr_29p_big_c_92 : allTree chk_29p_big 0 92 = true := by decide
private lemma dr_29p_big_c_93 : allTree chk_29p_big 0 93 = true := by decide
private lemma dr_29p_big_c_94 : allTree chk_29p_big 0 94 = true := by decide
private lemma dr_29p_big_c_95 : allTree chk_29p_big 0 95 = true := by decide
private lemma dr_29p_big_c_96 : allTree chk_29p_big 0 96 = true := by decide
private lemma dr_29p_big_c_97 : allTree chk_29p_big 0 97 = true := by decide
private lemma dr_29p_big_c_98 : allTree chk_29p_big 0 98 = true := by decide
private lemma dr_29p_big_c_99 : allTree chk_29p_big 0 99 = true := by decide
private lemma dr_29p_big_c_100 : allTree chk_29p_big 0 100 = true := by decide
private lemma dr_29p_big_c_101 : allTree chk_29p_big 0 101 = true := by decide
private lemma dr_29p_big_c_102 : allTree chk_29p_big 0 102 = true := by decide
private lemma dr_29p_big_c_103 : allTree chk_29p_big 0 103 = true := by decide
private lemma dr_29p_big_c_104 : allTree chk_29p_big 0 104 = true := by decide
private lemma dr_29p_big_c_105 : allTree chk_29p_big 0 105 = true := by decide
private lemma dr_29p_big_c_106 : allTree chk_29p_big 0 106 = true := by decide
private lemma dr_29p_big_c_107 : allTree chk_29p_big 0 107 = true := by decide
private lemma dr_29p_big_c_108 : allTree chk_29p_big 0 108 = true := by decide
private lemma dr_29p_big_emp_d0_109 : allTree chk_29p_big 0 109 = true := by decide
private lemma dr_29p_big_emp_d1_110 : allTree chk_29p_big 1 110 = true := by decide
private lemma dr_29p_big_emp_d4_112 : allTree chk_29p_big 4 112 = true := by decide
private lemma dr_29p_big_chunks_ok : allTree chk_29p_big 7 0 = true := by
  have n_d1_0 : allTree chk_29p_big 1 0 = true := allTree_succ_intro dr_29p_big_c_0 dr_29p_big_c_1
  have n_d1_2 : allTree chk_29p_big 1 2 = true := allTree_succ_intro dr_29p_big_c_2 dr_29p_big_c_3
  have n_d2_0 : allTree chk_29p_big 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_29p_big 1 4 = true := allTree_succ_intro dr_29p_big_c_4 dr_29p_big_c_5
  have n_d1_6 : allTree chk_29p_big 1 6 = true := allTree_succ_intro dr_29p_big_c_6 dr_29p_big_c_7
  have n_d2_4 : allTree chk_29p_big 2 4 = true := allTree_succ_intro n_d1_4 n_d1_6
  have n_d3_0 : allTree chk_29p_big 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  have n_d1_8 : allTree chk_29p_big 1 8 = true := allTree_succ_intro dr_29p_big_c_8 dr_29p_big_c_9
  have n_d1_10 : allTree chk_29p_big 1 10 = true := allTree_succ_intro dr_29p_big_c_10 dr_29p_big_c_11
  have n_d2_8 : allTree chk_29p_big 2 8 = true := allTree_succ_intro n_d1_8 n_d1_10
  have n_d1_12 : allTree chk_29p_big 1 12 = true := allTree_succ_intro dr_29p_big_c_12 dr_29p_big_c_13
  have n_d1_14 : allTree chk_29p_big 1 14 = true := allTree_succ_intro dr_29p_big_c_14 dr_29p_big_c_15
  have n_d2_12 : allTree chk_29p_big 2 12 = true := allTree_succ_intro n_d1_12 n_d1_14
  have n_d3_8 : allTree chk_29p_big 3 8 = true := allTree_succ_intro n_d2_8 n_d2_12
  have n_d4_0 : allTree chk_29p_big 4 0 = true := allTree_succ_intro n_d3_0 n_d3_8
  have n_d1_16 : allTree chk_29p_big 1 16 = true := allTree_succ_intro dr_29p_big_c_16 dr_29p_big_c_17
  have n_d1_18 : allTree chk_29p_big 1 18 = true := allTree_succ_intro dr_29p_big_c_18 dr_29p_big_c_19
  have n_d2_16 : allTree chk_29p_big 2 16 = true := allTree_succ_intro n_d1_16 n_d1_18
  have n_d1_20 : allTree chk_29p_big 1 20 = true := allTree_succ_intro dr_29p_big_c_20 dr_29p_big_c_21
  have n_d1_22 : allTree chk_29p_big 1 22 = true := allTree_succ_intro dr_29p_big_c_22 dr_29p_big_c_23
  have n_d2_20 : allTree chk_29p_big 2 20 = true := allTree_succ_intro n_d1_20 n_d1_22
  have n_d3_16 : allTree chk_29p_big 3 16 = true := allTree_succ_intro n_d2_16 n_d2_20
  have n_d1_24 : allTree chk_29p_big 1 24 = true := allTree_succ_intro dr_29p_big_c_24 dr_29p_big_c_25
  have n_d1_26 : allTree chk_29p_big 1 26 = true := allTree_succ_intro dr_29p_big_c_26 dr_29p_big_c_27
  have n_d2_24 : allTree chk_29p_big 2 24 = true := allTree_succ_intro n_d1_24 n_d1_26
  have n_d1_28 : allTree chk_29p_big 1 28 = true := allTree_succ_intro dr_29p_big_c_28 dr_29p_big_c_29
  have n_d1_30 : allTree chk_29p_big 1 30 = true := allTree_succ_intro dr_29p_big_c_30 dr_29p_big_c_31
  have n_d2_28 : allTree chk_29p_big 2 28 = true := allTree_succ_intro n_d1_28 n_d1_30
  have n_d3_24 : allTree chk_29p_big 3 24 = true := allTree_succ_intro n_d2_24 n_d2_28
  have n_d4_16 : allTree chk_29p_big 4 16 = true := allTree_succ_intro n_d3_16 n_d3_24
  have n_d5_0 : allTree chk_29p_big 5 0 = true := allTree_succ_intro n_d4_0 n_d4_16
  have n_d1_32 : allTree chk_29p_big 1 32 = true := allTree_succ_intro dr_29p_big_c_32 dr_29p_big_c_33
  have n_d1_34 : allTree chk_29p_big 1 34 = true := allTree_succ_intro dr_29p_big_c_34 dr_29p_big_c_35
  have n_d2_32 : allTree chk_29p_big 2 32 = true := allTree_succ_intro n_d1_32 n_d1_34
  have n_d1_36 : allTree chk_29p_big 1 36 = true := allTree_succ_intro dr_29p_big_c_36 dr_29p_big_c_37
  have n_d1_38 : allTree chk_29p_big 1 38 = true := allTree_succ_intro dr_29p_big_c_38 dr_29p_big_c_39
  have n_d2_36 : allTree chk_29p_big 2 36 = true := allTree_succ_intro n_d1_36 n_d1_38
  have n_d3_32 : allTree chk_29p_big 3 32 = true := allTree_succ_intro n_d2_32 n_d2_36
  have n_d1_40 : allTree chk_29p_big 1 40 = true := allTree_succ_intro dr_29p_big_c_40 dr_29p_big_c_41
  have n_d1_42 : allTree chk_29p_big 1 42 = true := allTree_succ_intro dr_29p_big_c_42 dr_29p_big_c_43
  have n_d2_40 : allTree chk_29p_big 2 40 = true := allTree_succ_intro n_d1_40 n_d1_42
  have n_d1_44 : allTree chk_29p_big 1 44 = true := allTree_succ_intro dr_29p_big_c_44 dr_29p_big_c_45
  have n_d1_46 : allTree chk_29p_big 1 46 = true := allTree_succ_intro dr_29p_big_c_46 dr_29p_big_c_47
  have n_d2_44 : allTree chk_29p_big 2 44 = true := allTree_succ_intro n_d1_44 n_d1_46
  have n_d3_40 : allTree chk_29p_big 3 40 = true := allTree_succ_intro n_d2_40 n_d2_44
  have n_d4_32 : allTree chk_29p_big 4 32 = true := allTree_succ_intro n_d3_32 n_d3_40
  have n_d1_48 : allTree chk_29p_big 1 48 = true := allTree_succ_intro dr_29p_big_c_48 dr_29p_big_c_49
  have n_d1_50 : allTree chk_29p_big 1 50 = true := allTree_succ_intro dr_29p_big_c_50 dr_29p_big_c_51
  have n_d2_48 : allTree chk_29p_big 2 48 = true := allTree_succ_intro n_d1_48 n_d1_50
  have n_d1_52 : allTree chk_29p_big 1 52 = true := allTree_succ_intro dr_29p_big_c_52 dr_29p_big_c_53
  have n_d1_54 : allTree chk_29p_big 1 54 = true := allTree_succ_intro dr_29p_big_c_54 dr_29p_big_c_55
  have n_d2_52 : allTree chk_29p_big 2 52 = true := allTree_succ_intro n_d1_52 n_d1_54
  have n_d3_48 : allTree chk_29p_big 3 48 = true := allTree_succ_intro n_d2_48 n_d2_52
  have n_d1_56 : allTree chk_29p_big 1 56 = true := allTree_succ_intro dr_29p_big_c_56 dr_29p_big_c_57
  have n_d1_58 : allTree chk_29p_big 1 58 = true := allTree_succ_intro dr_29p_big_c_58 dr_29p_big_c_59
  have n_d2_56 : allTree chk_29p_big 2 56 = true := allTree_succ_intro n_d1_56 n_d1_58
  have n_d1_60 : allTree chk_29p_big 1 60 = true := allTree_succ_intro dr_29p_big_c_60 dr_29p_big_c_61
  have n_d1_62 : allTree chk_29p_big 1 62 = true := allTree_succ_intro dr_29p_big_c_62 dr_29p_big_c_63
  have n_d2_60 : allTree chk_29p_big 2 60 = true := allTree_succ_intro n_d1_60 n_d1_62
  have n_d3_56 : allTree chk_29p_big 3 56 = true := allTree_succ_intro n_d2_56 n_d2_60
  have n_d4_48 : allTree chk_29p_big 4 48 = true := allTree_succ_intro n_d3_48 n_d3_56
  have n_d5_32 : allTree chk_29p_big 5 32 = true := allTree_succ_intro n_d4_32 n_d4_48
  have n_d6_0 : allTree chk_29p_big 6 0 = true := allTree_succ_intro n_d5_0 n_d5_32
  have n_d1_64 : allTree chk_29p_big 1 64 = true := allTree_succ_intro dr_29p_big_c_64 dr_29p_big_c_65
  have n_d1_66 : allTree chk_29p_big 1 66 = true := allTree_succ_intro dr_29p_big_c_66 dr_29p_big_c_67
  have n_d2_64 : allTree chk_29p_big 2 64 = true := allTree_succ_intro n_d1_64 n_d1_66
  have n_d1_68 : allTree chk_29p_big 1 68 = true := allTree_succ_intro dr_29p_big_c_68 dr_29p_big_c_69
  have n_d1_70 : allTree chk_29p_big 1 70 = true := allTree_succ_intro dr_29p_big_c_70 dr_29p_big_c_71
  have n_d2_68 : allTree chk_29p_big 2 68 = true := allTree_succ_intro n_d1_68 n_d1_70
  have n_d3_64 : allTree chk_29p_big 3 64 = true := allTree_succ_intro n_d2_64 n_d2_68
  have n_d1_72 : allTree chk_29p_big 1 72 = true := allTree_succ_intro dr_29p_big_c_72 dr_29p_big_c_73
  have n_d1_74 : allTree chk_29p_big 1 74 = true := allTree_succ_intro dr_29p_big_c_74 dr_29p_big_c_75
  have n_d2_72 : allTree chk_29p_big 2 72 = true := allTree_succ_intro n_d1_72 n_d1_74
  have n_d1_76 : allTree chk_29p_big 1 76 = true := allTree_succ_intro dr_29p_big_c_76 dr_29p_big_c_77
  have n_d1_78 : allTree chk_29p_big 1 78 = true := allTree_succ_intro dr_29p_big_c_78 dr_29p_big_c_79
  have n_d2_76 : allTree chk_29p_big 2 76 = true := allTree_succ_intro n_d1_76 n_d1_78
  have n_d3_72 : allTree chk_29p_big 3 72 = true := allTree_succ_intro n_d2_72 n_d2_76
  have n_d4_64 : allTree chk_29p_big 4 64 = true := allTree_succ_intro n_d3_64 n_d3_72
  have n_d1_80 : allTree chk_29p_big 1 80 = true := allTree_succ_intro dr_29p_big_c_80 dr_29p_big_c_81
  have n_d1_82 : allTree chk_29p_big 1 82 = true := allTree_succ_intro dr_29p_big_c_82 dr_29p_big_c_83
  have n_d2_80 : allTree chk_29p_big 2 80 = true := allTree_succ_intro n_d1_80 n_d1_82
  have n_d1_84 : allTree chk_29p_big 1 84 = true := allTree_succ_intro dr_29p_big_c_84 dr_29p_big_c_85
  have n_d1_86 : allTree chk_29p_big 1 86 = true := allTree_succ_intro dr_29p_big_c_86 dr_29p_big_c_87
  have n_d2_84 : allTree chk_29p_big 2 84 = true := allTree_succ_intro n_d1_84 n_d1_86
  have n_d3_80 : allTree chk_29p_big 3 80 = true := allTree_succ_intro n_d2_80 n_d2_84
  have n_d1_88 : allTree chk_29p_big 1 88 = true := allTree_succ_intro dr_29p_big_c_88 dr_29p_big_c_89
  have n_d1_90 : allTree chk_29p_big 1 90 = true := allTree_succ_intro dr_29p_big_c_90 dr_29p_big_c_91
  have n_d2_88 : allTree chk_29p_big 2 88 = true := allTree_succ_intro n_d1_88 n_d1_90
  have n_d1_92 : allTree chk_29p_big 1 92 = true := allTree_succ_intro dr_29p_big_c_92 dr_29p_big_c_93
  have n_d1_94 : allTree chk_29p_big 1 94 = true := allTree_succ_intro dr_29p_big_c_94 dr_29p_big_c_95
  have n_d2_92 : allTree chk_29p_big 2 92 = true := allTree_succ_intro n_d1_92 n_d1_94
  have n_d3_88 : allTree chk_29p_big 3 88 = true := allTree_succ_intro n_d2_88 n_d2_92
  have n_d4_80 : allTree chk_29p_big 4 80 = true := allTree_succ_intro n_d3_80 n_d3_88
  have n_d5_64 : allTree chk_29p_big 5 64 = true := allTree_succ_intro n_d4_64 n_d4_80
  have n_d1_96 : allTree chk_29p_big 1 96 = true := allTree_succ_intro dr_29p_big_c_96 dr_29p_big_c_97
  have n_d1_98 : allTree chk_29p_big 1 98 = true := allTree_succ_intro dr_29p_big_c_98 dr_29p_big_c_99
  have n_d2_96 : allTree chk_29p_big 2 96 = true := allTree_succ_intro n_d1_96 n_d1_98
  have n_d1_100 : allTree chk_29p_big 1 100 = true := allTree_succ_intro dr_29p_big_c_100 dr_29p_big_c_101
  have n_d1_102 : allTree chk_29p_big 1 102 = true := allTree_succ_intro dr_29p_big_c_102 dr_29p_big_c_103
  have n_d2_100 : allTree chk_29p_big 2 100 = true := allTree_succ_intro n_d1_100 n_d1_102
  have n_d3_96 : allTree chk_29p_big 3 96 = true := allTree_succ_intro n_d2_96 n_d2_100
  have n_d1_104 : allTree chk_29p_big 1 104 = true := allTree_succ_intro dr_29p_big_c_104 dr_29p_big_c_105
  have n_d1_106 : allTree chk_29p_big 1 106 = true := allTree_succ_intro dr_29p_big_c_106 dr_29p_big_c_107
  have n_d2_104 : allTree chk_29p_big 2 104 = true := allTree_succ_intro n_d1_104 n_d1_106
  have n_d1_108 : allTree chk_29p_big 1 108 = true := allTree_succ_intro dr_29p_big_c_108 dr_29p_big_emp_d0_109
  have n_d2_108 : allTree chk_29p_big 2 108 = true := allTree_succ_intro n_d1_108 dr_29p_big_emp_d1_110
  have n_d3_104 : allTree chk_29p_big 3 104 = true := allTree_succ_intro n_d2_104 n_d2_108
  have n_d4_96 : allTree chk_29p_big 4 96 = true := allTree_succ_intro n_d3_96 n_d3_104
  have n_d5_96 : allTree chk_29p_big 5 96 = true := allTree_succ_intro n_d4_96 dr_29p_big_emp_d4_112
  have n_d6_64 : allTree chk_29p_big 6 64 = true := allTree_succ_intro n_d5_64 n_d5_96
  have n_d7_0 : allTree chk_29p_big 7 0 = true := allTree_succ_intro n_d6_0 n_d6_64
  exact n_d7_0

private def ksB_29p_sm0 : List (ℕ × ℕ) := [(2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 3), (9, 2), (10, 2), (11, 1), (12, 1), (13, 1), (14, 1), (15, 6), (16, 3), (17, 3), (18, 2), (19, 2), (20, 2), (21, 2), (22, 9), (23, 5), (24, 3), (25, 3), (26, 2), (27, 2), (28, 2), (29, 13), (30, 6), (31, 4), (32, 3), (33, 3), (34, 3), (35, 2), (36, 16), (37, 8), (38, 5), (39, 4), (40, 3), (41, 3), (42, 3), (43, 21), (44, 9), (45, 6), (46, 5), (47, 4), (48, 3), (49, 3), (50, 25), (51, 11), (52, 7), (53, 5), (54, 4), (55, 4), (56, 3), (57, 30), (58, 13), (59, 8), (60, 6), (61, 5), (62, 4), (63, 4), (64, 36), (65, 14)]
private lemma ksB_29p_sm0_sort : strictSorted (ksB_29p_sm0.map Prod.fst) = true := by decide
private lemma ksB_29p_sm0_ok : ksB_29p_sm0.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 29 true kb.2 kb.1) = true := by decide

private def chk_29p_sm0 (j : ℕ) : Bool := checkDRChunk 29 true mac_29p ksB_29p_sm0 32 5 (j * 2 ^ 5)
private lemma dr_29p_sm0_ok : allTree chk_29p_sm0 0 0 = true := by decide

private def ksB_29p_sm1 : List (ℕ × ℕ) := [(66, 9), (67, 7), (68, 6), (69, 5), (70, 4), (71, 43), (72, 16), (73, 10), (74, 8), (75, 6), (76, 5), (77, 5), (78, 51), (79, 18), (80, 11), (81, 8), (82, 7), (83, 6), (84, 5), (85, 60), (86, 21), (87, 13), (88, 9), (89, 7), (90, 6), (91, 5), (92, 70), (93, 23), (94, 14), (95, 10), (96, 8), (97, 7), (98, 6), (99, 83), (100, 25), (101, 15), (102, 11), (103, 9), (104, 7), (105, 6), (106, 98), (107, 28), (108, 16), (109, 12), (110, 9), (111, 8), (112, 7), (113, 117), (114, 30), (115, 18), (116, 13), (117, 10), (118, 8), (119, 7), (120, 142), (121, 33), (122, 19), (123, 14), (124, 11), (125, 9), (126, 7), (127, 174), (128, 36), (129, 21)]
private lemma ksB_29p_sm1_sort : strictSorted (ksB_29p_sm1.map Prod.fst) = true := by decide
private lemma ksB_29p_sm1_ok : ksB_29p_sm1.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 29 true kb.2 kb.1) = true := by decide

private def chk_29p_sm1 (j : ℕ) : Bool := checkDRChunk 29 true mac_29p ksB_29p_sm1 32 5 (j * 2 ^ 5)
private lemma dr_29p_sm1_ok : allTree chk_29p_sm1 2 0 = true := by decide

private def ksB_29p_sm2 : List (ℕ × ℕ) := [(130, 14), (131, 11), (132, 9), (133, 8), (134, 219), (135, 39), (136, 22), (137, 15), (138, 12), (139, 10), (140, 8), (141, 285), (142, 43), (143, 24), (144, 16), (145, 13), (146, 10), (147, 9), (148, 392), (149, 47), (150, 25), (151, 17), (152, 13), (153, 11), (154, 9), (156, 51), (157, 27), (158, 18), (159, 14), (160, 11), (161, 10), (163, 55), (164, 29), (165, 19), (166, 15), (167, 12), (168, 10), (170, 60), (171, 30), (172, 21), (173, 16), (174, 13), (175, 11), (176, 9), (177, 65), (178, 32), (179, 22), (180, 16), (181, 13), (182, 11), (183, 10), (184, 70), (185, 34), (186, 23), (187, 17), (188, 14), (189, 12), (190, 10), (191, 76), (192, 36), (193, 24), (194, 18), (195, 14), (196, 12)]
private lemma ksB_29p_sm2_sort : strictSorted (ksB_29p_sm2.map Prod.fst) = true := by decide
private lemma ksB_29p_sm2_ok : ksB_29p_sm2.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 29 true kb.2 kb.1) = true := by decide

private def chk_29p_sm2 (j : ℕ) : Bool := checkDRChunk 29 true mac_29p ksB_29p_sm2 32 5 (j * 2 ^ 5)
private lemma dr_29p_sm2_ok : allTree chk_29p_sm2 3 0 = true := by decide

private def ksB_29p_sm3 : List (ℕ × ℕ) := [(197, 11), (198, 83), (199, 38), (200, 25), (201, 19), (202, 15), (203, 13), (204, 11), (205, 90), (206, 41), (207, 26), (208, 20), (209, 16), (210, 13), (211, 11), (212, 98), (213, 43), (214, 28), (215, 21), (216, 16), (217, 14), (218, 12), (219, 107), (220, 45), (221, 29), (222, 21), (223, 17), (224, 14), (225, 12), (226, 117), (227, 48), (228, 30), (229, 22), (230, 18), (231, 15), (232, 13), (233, 129), (234, 51), (235, 32), (236, 23), (237, 18), (238, 15), (239, 13), (240, 142), (241, 53), (242, 33), (243, 24), (244, 19), (245, 16), (246, 14), (247, 157), (248, 56), (249, 35), (250, 25)]
private lemma ksB_29p_sm3_sort : strictSorted (ksB_29p_sm3.map Prod.fst) = true := by decide
private lemma ksB_29p_sm3_ok : ksB_29p_sm3.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 29 true kb.2 kb.1) = true := by decide

private def chk_29p_sm3 (j : ℕ) : Bool := checkDRChunk 29 true mac_29p ksB_29p_sm3 32 5 (j * 2 ^ 5)
private lemma dr_29p_sm3_ok : allTree chk_29p_sm3 2 0 = true := by decide
private def cov_29p_fn : ℕ → Bool := checkKsCover 2 250 [ksB_29p_big, ksB_29p_sm0, ksB_29p_sm1, ksB_29p_sm2, ksB_29p_sm3]
private lemma cov_29p_c0 : allTree cov_29p_fn 6 0 = true := by decide
private lemma cov_29p_c1 : allTree cov_29p_fn 6 64 = true := by decide
private lemma cov_29p_c2 : allTree cov_29p_fn 6 128 = true := by decide
private lemma cov_29p_c3 : allTree cov_29p_fn 6 192 = true := by decide
private lemma cov_29p_c4 : allTree cov_29p_fn 6 256 = true := by decide
private lemma cov_29p_c5 : allTree cov_29p_fn 6 320 = true := by decide
private lemma cov_29p_c6 : allTree cov_29p_fn 6 384 = true := by decide
private lemma cov_29p_c7 : allTree cov_29p_fn 6 448 = true := by decide

private lemma cov_29p_ok : allTree cov_29p_fn 9 0 = true := by
  have g0 := allTree_succ_intro cov_29p_c0 cov_29p_c1
  have g1 := allTree_succ_intro cov_29p_c2 cov_29p_c3
  have g2 := allTree_succ_intro cov_29p_c4 cov_29p_c5
  have g3 := allTree_succ_intro cov_29p_c6 cov_29p_c7
  exact allTree_succ_intro (allTree_succ_intro g0 g1) (allTree_succ_intro g2 g3)


private lemma dr_29p_range_empty :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 29 1 k → False := by
  intro k hk_lo hk_hi c
  obtain ⟨L, hL_mem, ⟨k', B⟩, hkb_mem, hfst⟩ :=
    checkKsCover_mem (sublists := [ksB_29p_big, ksB_29p_sm0, ksB_29p_sm1, ksB_29p_sm2, ksB_29p_sm3]) cov_29p_ok hk_lo hk_hi (by omega)
  dsimp at hfst; subst hfst
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL_mem
  rcases hL_mem with rfl | rfl | rfl | rfl | rfl
  · exact checkDRList_sound (a := 29) (k_hi := 250) (dOdd := 5) (dChunks := 7)
      (b := 1) (macT := mac_29p) (ksB := ksB_29p_big) (blocks := 32)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_29p check_mac_29p ksB_29p_big_sort ksB_29p_big_ok dr_29p_big_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 29) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := 1) (macT := mac_29p) (ksB := ksB_29p_sm0) (blocks := 32)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_29p check_mac_29p ksB_29p_sm0_sort ksB_29p_sm0_ok dr_29p_sm0_ok hkb_mem c
  · exact checkDRList_sound (a := 29) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := 1) (macT := mac_29p) (ksB := ksB_29p_sm1) (blocks := 32)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_29p check_mac_29p ksB_29p_sm1_sort ksB_29p_sm1_ok dr_29p_sm1_ok hkb_mem c
  · exact checkDRList_sound (a := 29) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := 1) (macT := mac_29p) (ksB := ksB_29p_sm2) (blocks := 32)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_29p check_mac_29p ksB_29p_sm2_sort ksB_29p_sm2_ok dr_29p_sm2_ok hkb_mem c
  · exact checkDRList_sound (a := 29) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := 1) (macT := mac_29p) (ksB := ksB_29p_sm3) (blocks := 32)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_29p check_mac_29p ksB_29p_sm3_sort ksB_29p_sm3_ok dr_29p_sm3_ok hkb_mem c

private def mac_29m (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) ((3, 48778, 183)) ((5, 41022298, 474795))) (cond (Nat.ble r 6) ((2, 3364, 65)) ((3, 97556, 2653)))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) ((3, 195112, 6829)) ((4, 5658248, 242309))) (cond (Nat.ble r 14) ((3, 97556, 4937)) ((3, 48778, 2851))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) ((4, 1414562, 93717)) ((7, 34499752618, 2555537231))) (cond (Nat.ble r 22) ((3, 48778, 3987)) ((3, 195112, 17501)))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) ((1, 1856, 181)) ((4, 1414562, 148987))) (cond (Nat.ble r 30) ((3, 48778, 5517)) ((4, 1414562, 171089)))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) ((4, 1414562, 182127)) ((4, 2829124, 386385))) (cond (Nat.ble r 38) ((4, 1414562, 204145)) ((1, 3712, 565)))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) ((3, 97556, 15609)) ((5, 41022298, 6884527))) (cond (Nat.ble r 46) ((4, 2829124, 496813)) ((4, 1414562, 259499))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) ((4, 5658248, 1082149)) ((4, 11316496, 2252821))) (cond (Nat.ble r 54) ((0, 256, 53)) ((3, 97556, 20945)))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) ((3, 48778, 10853)) ((5, 41022298, 9448417))) (cond (Nat.ble r 62) ((2, 3364, 801)) ((4, 5658248, 1391637))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) ((4, 1414562, 358947)) ((6, 1189646642, 311180715))) (cond (Nat.ble r 70) ((2, 1682, 453)) ((3, 48778, 13521)))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) ((4, 2829124, 806301)) ((5, 82044596, 24024629))) (cond (Nat.ble r 78) ((3, 48778, 14663)) ((4, 1414562, 436319))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) ((5, 41022298, 12973367)) ((5, 164089192, 53177053))) (cond (Nat.ble r 86) ((1, 232, 77)) ((4, 2829124, 961045)))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) ((2, 3364, 1169)) ((2, 53824, 19125))) (cond (Nat.ble r 94) ((4, 1414562, 513633)) ((5, 41022298, 15217155)))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) ((5, 41022298, 15537257)) ((4, 1414562, 546833))) (cond (Nat.ble r 102) ((2, 6728, 2653)) ((2, 3364, 1353)))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) ((3, 48778, 19999)) ((3, 390224, 163045))) (cond (Nat.ble r 110) ((4, 1414562, 602047)) ((5, 41022298, 17781045))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) ((5, 82044596, 36202309)) ((5, 82044596, 36844101))) (cond (Nat.ble r 118) ((1, 116, 53)) ((3, 48778, 22667)))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) ((4, 1414562, 668377)) ((3, 195112, 93717))) (cond (Nat.ble r 126) ((2, 1682, 821)) ((5, 82044596, 40689885)))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) ((2, 26912, 13557)) ((4, 5658248, 2894613))) (cond (Nat.ble r 134) ((3, 48778, 25331)) ((4, 1414562, 745749)))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) ((4, 1414562, 756791)) ((5, 41022298, 22267889))) (cond (Nat.ble r 142) ((4, 1414562, 778867)) ((2, 26912, 15029))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) ((3, 390224, 220965)) ((6, 2379293284, 1365890589))) (cond (Nat.ble r 150) ((2, 3364, 1957)) ((4, 1414562, 834163)))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) ((2, 1682, 1005)) ((3, 97556, 59053))) (cond (Nat.ble r 158) ((2, 6728, 4125)) ((3, 390224, 242309)))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) ((3, 195112, 122677)) ((5, 41022298, 26113731))) (cond (Nat.ble r 166) ((3, 97556, 62857)) ((2, 1682, 1097)))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) ((4, 1414562, 933611)) ((4, 2829124, 1889357))) (cond (Nat.ble r 174) ((5, 41022298, 27714937)) ((3, 195112, 133349))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) ((5, 41022298, 28356729)) ((5, 41022298, 28677625))) (cond (Nat.ble r 182) ((1, 58, 41)) ((4, 1414562, 1010983)))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) ((2, 6728, 4861)) ((4, 2829124, 2066177))) (cond (Nat.ble r 190) ((3, 48778, 36003)) ((5, 41022298, 30600517))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) ((3, 97556, 73533)) ((5, 82044596, 62483037))) (cond (Nat.ble r 198) ((1, 464, 357)) ((2, 6728, 5229)))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) ((5, 41022298, 32202513)) ((6, 1189646642, 943180441))) (cond (Nat.ble r 206) ((2, 13456, 10773)) ((3, 97556, 78869))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) ((4, 2829124, 2309277)) ((6, 1189646642, 980356955))) (cond (Nat.ble r 214) ((2, 1682, 1399)) ((5, 41022298, 34446301)))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) ((3, 48778, 41339)) ((3, 48778, 41721))) (cond (Nat.ble r 222) ((3, 97556, 84201)) ((4, 2829124, 2464021)))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) ((4, 2829124, 2486097)) ((3, 780448, 691925))) (cond (Nat.ble r 230) ((3, 48778, 43623)) ((3, 48778, 44007)))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) ((2, 13456, 12245)) ((4, 1414562, 1298319))) (cond (Nat.ble r 238) ((3, 195112, 180597)) ((4, 2829124, 2640841))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) ((6, 1189646642, 1119756801)) ((6, 1189646642, 1129062785))) (cond (Nat.ble r 246) ((2, 1682, 1609)) ((2, 13456, 12981)))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) ((3, 97556, 94873)) ((4, 1414562, 1386729))) (cond (Nat.ble r 254) ((1, 928, 917)) ((6, 1189646642, 1184826653))))))))
private lemma check_mac_29m : checkMacTable 29 false mac_29m = true := by decide
private lemma hpow_29m : fastPowR 29 10 250 < (((2 ^ 256) ^ 2) ^ 2) ^ 2 := by decide


private def ksB_29m_big : List (ℕ × ℕ) := [(176, 1881), (183, 866), (190, 577)]
private lemma ksB_29m_big_sort : strictSorted (ksB_29m_big.map Prod.fst) = true := by decide
private lemma ksB_29m_big_ok : ksB_29m_big.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 5 * 2 ^ 5)) &&
    checkBmin2048 29 false kb.2 kb.1) = true := by decide

private def chk_29m_big (j : ℕ) : Bool := checkDRChunk 29 false mac_29m ksB_29m_big 32 5 (j * 2 ^ 5)
private lemma dr_29m_big_c_0 : allTree chk_29m_big 0 0 = true := by decide
private lemma dr_29m_big_c_1 : allTree chk_29m_big 0 1 = true := by decide
private lemma dr_29m_big_c_2 : allTree chk_29m_big 0 2 = true := by decide
private lemma dr_29m_big_c_3 : allTree chk_29m_big 0 3 = true := by decide
private lemma dr_29m_big_c_4 : allTree chk_29m_big 0 4 = true := by decide
private lemma dr_29m_big_c_5 : allTree chk_29m_big 0 5 = true := by decide
private lemma dr_29m_big_c_6 : allTree chk_29m_big 0 6 = true := by decide
private lemma dr_29m_big_c_7 : allTree chk_29m_big 0 7 = true := by decide
private lemma dr_29m_big_c_8 : allTree chk_29m_big 0 8 = true := by decide
private lemma dr_29m_big_c_9 : allTree chk_29m_big 0 9 = true := by decide
private lemma dr_29m_big_c_10 : allTree chk_29m_big 0 10 = true := by decide
private lemma dr_29m_big_c_11 : allTree chk_29m_big 0 11 = true := by decide
private lemma dr_29m_big_c_12 : allTree chk_29m_big 0 12 = true := by decide
private lemma dr_29m_big_c_13 : allTree chk_29m_big 0 13 = true := by decide
private lemma dr_29m_big_c_14 : allTree chk_29m_big 0 14 = true := by decide
private lemma dr_29m_big_c_15 : allTree chk_29m_big 0 15 = true := by decide
private lemma dr_29m_big_c_16 : allTree chk_29m_big 0 16 = true := by decide
private lemma dr_29m_big_c_17 : allTree chk_29m_big 0 17 = true := by decide
private lemma dr_29m_big_c_18 : allTree chk_29m_big 0 18 = true := by decide
private lemma dr_29m_big_c_19 : allTree chk_29m_big 0 19 = true := by decide
private lemma dr_29m_big_c_20 : allTree chk_29m_big 0 20 = true := by decide
private lemma dr_29m_big_c_21 : allTree chk_29m_big 0 21 = true := by decide
private lemma dr_29m_big_c_22 : allTree chk_29m_big 0 22 = true := by decide
private lemma dr_29m_big_c_23 : allTree chk_29m_big 0 23 = true := by decide
private lemma dr_29m_big_c_24 : allTree chk_29m_big 0 24 = true := by decide
private lemma dr_29m_big_c_25 : allTree chk_29m_big 0 25 = true := by decide
private lemma dr_29m_big_c_26 : allTree chk_29m_big 0 26 = true := by decide
private lemma dr_29m_big_c_27 : allTree chk_29m_big 0 27 = true := by decide
private lemma dr_29m_big_c_28 : allTree chk_29m_big 0 28 = true := by decide
private lemma dr_29m_big_c_29 : allTree chk_29m_big 0 29 = true := by decide
private lemma dr_29m_big_emp_d1_30 : allTree chk_29m_big 1 30 = true := by decide
private lemma dr_29m_big_chunks_ok : allTree chk_29m_big 5 0 = true := by
  have n_d1_0 : allTree chk_29m_big 1 0 = true := allTree_succ_intro dr_29m_big_c_0 dr_29m_big_c_1
  have n_d1_2 : allTree chk_29m_big 1 2 = true := allTree_succ_intro dr_29m_big_c_2 dr_29m_big_c_3
  have n_d2_0 : allTree chk_29m_big 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_29m_big 1 4 = true := allTree_succ_intro dr_29m_big_c_4 dr_29m_big_c_5
  have n_d1_6 : allTree chk_29m_big 1 6 = true := allTree_succ_intro dr_29m_big_c_6 dr_29m_big_c_7
  have n_d2_4 : allTree chk_29m_big 2 4 = true := allTree_succ_intro n_d1_4 n_d1_6
  have n_d3_0 : allTree chk_29m_big 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  have n_d1_8 : allTree chk_29m_big 1 8 = true := allTree_succ_intro dr_29m_big_c_8 dr_29m_big_c_9
  have n_d1_10 : allTree chk_29m_big 1 10 = true := allTree_succ_intro dr_29m_big_c_10 dr_29m_big_c_11
  have n_d2_8 : allTree chk_29m_big 2 8 = true := allTree_succ_intro n_d1_8 n_d1_10
  have n_d1_12 : allTree chk_29m_big 1 12 = true := allTree_succ_intro dr_29m_big_c_12 dr_29m_big_c_13
  have n_d1_14 : allTree chk_29m_big 1 14 = true := allTree_succ_intro dr_29m_big_c_14 dr_29m_big_c_15
  have n_d2_12 : allTree chk_29m_big 2 12 = true := allTree_succ_intro n_d1_12 n_d1_14
  have n_d3_8 : allTree chk_29m_big 3 8 = true := allTree_succ_intro n_d2_8 n_d2_12
  have n_d4_0 : allTree chk_29m_big 4 0 = true := allTree_succ_intro n_d3_0 n_d3_8
  have n_d1_16 : allTree chk_29m_big 1 16 = true := allTree_succ_intro dr_29m_big_c_16 dr_29m_big_c_17
  have n_d1_18 : allTree chk_29m_big 1 18 = true := allTree_succ_intro dr_29m_big_c_18 dr_29m_big_c_19
  have n_d2_16 : allTree chk_29m_big 2 16 = true := allTree_succ_intro n_d1_16 n_d1_18
  have n_d1_20 : allTree chk_29m_big 1 20 = true := allTree_succ_intro dr_29m_big_c_20 dr_29m_big_c_21
  have n_d1_22 : allTree chk_29m_big 1 22 = true := allTree_succ_intro dr_29m_big_c_22 dr_29m_big_c_23
  have n_d2_20 : allTree chk_29m_big 2 20 = true := allTree_succ_intro n_d1_20 n_d1_22
  have n_d3_16 : allTree chk_29m_big 3 16 = true := allTree_succ_intro n_d2_16 n_d2_20
  have n_d1_24 : allTree chk_29m_big 1 24 = true := allTree_succ_intro dr_29m_big_c_24 dr_29m_big_c_25
  have n_d1_26 : allTree chk_29m_big 1 26 = true := allTree_succ_intro dr_29m_big_c_26 dr_29m_big_c_27
  have n_d2_24 : allTree chk_29m_big 2 24 = true := allTree_succ_intro n_d1_24 n_d1_26
  have n_d1_28 : allTree chk_29m_big 1 28 = true := allTree_succ_intro dr_29m_big_c_28 dr_29m_big_c_29
  have n_d2_28 : allTree chk_29m_big 2 28 = true := allTree_succ_intro n_d1_28 dr_29m_big_emp_d1_30
  have n_d3_24 : allTree chk_29m_big 3 24 = true := allTree_succ_intro n_d2_24 n_d2_28
  have n_d4_16 : allTree chk_29m_big 4 16 = true := allTree_succ_intro n_d3_16 n_d3_24
  have n_d5_0 : allTree chk_29m_big 5 0 = true := allTree_succ_intro n_d4_0 n_d4_16
  exact n_d5_0

private def ksB_29m_sm0 : List (ℕ × ℕ) := [(2, 1), (3, 1), (4, 1), (5, 1), (6, 3), (7, 60), (8, 1), (9, 1), (10, 1), (11, 2), (12, 3), (13, 5), (14, 60), (15, 1), (16, 2), (17, 2), (18, 3), (19, 4), (20, 7), (21, 60), (22, 2), (23, 2), (24, 3), (25, 3), (26, 5), (27, 9), (28, 60), (29, 2), (30, 3), (31, 3), (32, 4), (33, 6), (34, 10), (35, 60), (36, 3), (37, 3), (38, 4), (39, 5), (40, 7), (41, 12), (42, 60), (43, 3), (44, 3), (45, 4), (46, 5), (47, 8), (48, 14), (49, 60), (50, 3), (51, 4), (52, 5), (53, 6), (54, 9), (55, 15), (56, 60), (57, 4), (58, 4), (59, 5), (60, 7), (61, 10), (62, 16), (63, 60), (64, 4), (65, 5)]
private lemma ksB_29m_sm0_sort : strictSorted (ksB_29m_sm0.map Prod.fst) = true := by decide
private lemma ksB_29m_sm0_ok : ksB_29m_sm0.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 29 false kb.2 kb.1) = true := by decide

private def chk_29m_sm0 (j : ℕ) : Bool := checkDRChunk 29 false mac_29m ksB_29m_sm0 32 5 (j * 2 ^ 5)
private lemma dr_29m_sm0_ok : allTree chk_29m_sm0 0 0 = true := by decide

private def ksB_29m_sm1 : List (ℕ × ℕ) := [(66, 6), (67, 7), (68, 10), (69, 18), (70, 60), (71, 4), (72, 5), (73, 6), (74, 8), (75, 11), (76, 19), (77, 60), (78, 5), (79, 6), (80, 7), (81, 9), (82, 12), (83, 20), (84, 60), (85, 5), (86, 6), (87, 7), (88, 9), (89, 13), (90, 21), (91, 60), (92, 5), (93, 6), (94, 8), (95, 10), (96, 14), (97, 22), (98, 60), (99, 6), (100, 7), (101, 8), (102, 10), (103, 14), (104, 23), (105, 60), (106, 6), (107, 7), (108, 9), (109, 11), (110, 15), (111, 24), (112, 60), (113, 6), (114, 8), (115, 9), (116, 11), (117, 16), (118, 25), (119, 60), (120, 7), (121, 8), (122, 10), (123, 12), (124, 16), (125, 26), (126, 60), (127, 7), (128, 8), (129, 10)]
private lemma ksB_29m_sm1_sort : strictSorted (ksB_29m_sm1.map Prod.fst) = true := by decide
private lemma ksB_29m_sm1_ok : ksB_29m_sm1.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 29 false kb.2 kb.1) = true := by decide

private def chk_29m_sm1 (j : ℕ) : Bool := checkDRChunk 29 false mac_29m ksB_29m_sm1 32 5 (j * 2 ^ 5)
private lemma dr_29m_sm1_ok : allTree chk_29m_sm1 0 0 = true := by decide

private def ksB_29m_sm2 : List (ℕ × ℕ) := [(130, 13), (131, 17), (132, 26), (133, 60), (134, 7), (135, 9), (136, 10), (137, 13), (138, 18), (139, 27), (140, 60), (141, 8), (142, 9), (143, 11), (144, 14), (145, 18), (146, 28), (147, 60), (148, 8), (149, 9), (150, 11), (151, 14), (152, 19), (153, 29), (154, 60), (155, 8), (156, 10), (157, 12), (158, 15), (159, 19), (160, 29), (161, 60), (162, 9), (163, 10), (164, 12), (165, 15), (166, 20), (167, 30), (168, 60), (169, 9), (170, 10), (171, 12), (172, 15), (173, 20), (174, 31), (175, 60), (177, 11), (178, 13), (179, 16), (180, 21), (181, 31), (182, 60), (184, 11), (185, 13), (186, 16), (187, 22), (188, 32), (189, 60), (191, 11), (192, 14), (193, 17), (194, 22), (195, 32), (196, 60)]
private lemma ksB_29m_sm2_sort : strictSorted (ksB_29m_sm2.map Prod.fst) = true := by decide
private lemma ksB_29m_sm2_ok : ksB_29m_sm2.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 29 false kb.2 kb.1) = true := by decide

private def chk_29m_sm2 (j : ℕ) : Bool := checkDRChunk 29 false mac_29m ksB_29m_sm2 32 5 (j * 2 ^ 5)
private lemma dr_29m_sm2_ok : allTree chk_29m_sm2 0 0 = true := by decide

private def ksB_29m_sm3 : List (ℕ × ℕ) := [(197, 441), (198, 12), (199, 14), (200, 17), (201, 23), (202, 33), (203, 60), (204, 361), (205, 12), (206, 14), (207, 18), (208, 23), (209, 33), (210, 60), (211, 309), (212, 12), (213, 15), (214, 18), (215, 23), (216, 34), (217, 60), (218, 273), (219, 13), (220, 15), (221, 18), (222, 24), (223, 34), (224, 60), (225, 245), (226, 13), (227, 15), (228, 19), (229, 24), (230, 35), (231, 60), (232, 224), (233, 13), (234, 16), (235, 19), (236, 25), (237, 35), (238, 60), (239, 207), (240, 14), (241, 16), (242, 20), (243, 25), (244, 35), (245, 60), (246, 194), (247, 14), (248, 16), (249, 20), (250, 26)]
private lemma ksB_29m_sm3_sort : strictSorted (ksB_29m_sm3.map Prod.fst) = true := by decide
private lemma ksB_29m_sm3_ok : ksB_29m_sm3.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 29 false kb.2 kb.1) = true := by decide

private def chk_29m_sm3 (j : ℕ) : Bool := checkDRChunk 29 false mac_29m ksB_29m_sm3 32 5 (j * 2 ^ 5)
private lemma dr_29m_sm3_ok : allTree chk_29m_sm3 3 0 = true := by decide
private def cov_29m_fn : ℕ → Bool := checkKsCover 2 250 [ksB_29m_big, ksB_29m_sm0, ksB_29m_sm1, ksB_29m_sm2, ksB_29m_sm3]
private lemma cov_29m_c0 : allTree cov_29m_fn 6 0 = true := by decide
private lemma cov_29m_c1 : allTree cov_29m_fn 6 64 = true := by decide
private lemma cov_29m_c2 : allTree cov_29m_fn 6 128 = true := by decide
private lemma cov_29m_c3 : allTree cov_29m_fn 6 192 = true := by decide
private lemma cov_29m_c4 : allTree cov_29m_fn 6 256 = true := by decide
private lemma cov_29m_c5 : allTree cov_29m_fn 6 320 = true := by decide
private lemma cov_29m_c6 : allTree cov_29m_fn 6 384 = true := by decide
private lemma cov_29m_c7 : allTree cov_29m_fn 6 448 = true := by decide

private lemma cov_29m_ok : allTree cov_29m_fn 9 0 = true := by
  have g0 := allTree_succ_intro cov_29m_c0 cov_29m_c1
  have g1 := allTree_succ_intro cov_29m_c2 cov_29m_c3
  have g2 := allTree_succ_intro cov_29m_c4 cov_29m_c5
  have g3 := allTree_succ_intro cov_29m_c6 cov_29m_c7
  exact allTree_succ_intro (allTree_succ_intro g0 g1) (allTree_succ_intro g2 g3)


private lemma dr_29m_range_empty :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 29 (-1) k → False := by
  intro k hk_lo hk_hi c
  obtain ⟨L, hL_mem, ⟨k', B⟩, hkb_mem, hfst⟩ :=
    checkKsCover_mem (sublists := [ksB_29m_big, ksB_29m_sm0, ksB_29m_sm1, ksB_29m_sm2, ksB_29m_sm3]) cov_29m_ok hk_lo hk_hi (by omega)
  dsimp at hfst; subst hfst
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL_mem
  rcases hL_mem with rfl | rfl | rfl | rfl | rfl
  · exact checkDRList_sound (a := 29) (k_hi := 250) (dOdd := 5) (dChunks := 5)
      (b := (-1)) (macT := mac_29m) (ksB := ksB_29m_big) (blocks := 32)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_29m check_mac_29m ksB_29m_big_sort ksB_29m_big_ok dr_29m_big_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 29) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := (-1)) (macT := mac_29m) (ksB := ksB_29m_sm0) (blocks := 32)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_29m check_mac_29m ksB_29m_sm0_sort ksB_29m_sm0_ok dr_29m_sm0_ok hkb_mem c
  · exact checkDRList_sound (a := 29) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := (-1)) (macT := mac_29m) (ksB := ksB_29m_sm1) (blocks := 32)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_29m check_mac_29m ksB_29m_sm1_sort ksB_29m_sm1_ok dr_29m_sm1_ok hkb_mem c
  · exact checkDRList_sound (a := 29) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := (-1)) (macT := mac_29m) (ksB := ksB_29m_sm2) (blocks := 32)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_29m check_mac_29m ksB_29m_sm2_sort ksB_29m_sm2_ok dr_29m_sm2_ok hkb_mem c
  · exact checkDRList_sound (a := 29) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := (-1)) (macT := mac_29m) (ksB := ksB_29m_sm3) (blocks := 32)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_29m check_mac_29m ksB_29m_sm3_sort ksB_29m_sm3_ok dr_29m_sm3_ok hkb_mem c

/-- **§2a `7x ± 1` Complete Direct-Return (`1 ≤ C.K ≤ 500`, `1,000` Sign-Cases)**:
Extends committed `seven_x_pm_one_le_150_complete` (`b746911`) cleanly across `[151..500]`:
- `7x + 1` (`B_max = 46,998` at `k = 462`): **ONLY `{1}`** (`k = 1`);
- `7x - 1` (`B_max = 13,321` at `k ∈ {218, 327, 436}`): **EMPTY (`False`)**! -/
theorem seven_x_pm_one_le_500_complete :
    (∀ k : ℕ, 1 ≤ k → k ≤ 500 → ∀ c : SyrOddCycleAny 7 1 k, k = 1 ∧ c.x ⟨0, c.hk⟩ = 1) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 7 1 m, 1 ≤ C.K → C.K ≤ 500 → C.t ⟨0, C.hm⟩ = 1) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 7 1 m, 2 ≤ C.K → C.K ≤ 500 →
      (∀ t, 0 < t → t < C.S → compIterPM 7 1 t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) → False) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ 500 → SyrOddCycleAny 7 (-1) k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 7 (-1) m, 1 ≤ C.K → C.K ≤ 500 → False) := by
  have hsyr_p : ∀ k : ℕ, 1 ≤ k → k ≤ 500 → ∀ c : SyrOddCycleAny 7 1 k, k = 1 ∧ c.x ⟨0, c.hk⟩ = 1 := by
    intro k hk1 hk500 c
    by_cases hk150 : k ≤ 150
    · exact seven_x_pm_one_le_150_complete.1 k hk1 hk150 c
    · exact False.elim (dr_7p_range_empty k (by omega) hk500 c)
  have hsyr_m : ∀ k : ℕ, 1 ≤ k → k ≤ 500 → SyrOddCycleAny 7 (-1) k → False := by
    intro k hk1 hk500 c
    by_cases hk150 : k ≤ 150
    · exact seven_x_pm_one_le_150_complete.2.2.2.1 k hk1 hk150 c
    · exact dr_7m_range_empty k (by omega) hk500 c
  refine ⟨hsyr_p, ?_, ?_, hsyr_m, ?_⟩
  · intro m C hK1 hK500
    obtain ⟨K_min, _, hKm1, _, _, hdvd, _, c, hc0⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by decide) (by decide) (Or.inl rfl) C
    have hKm500 : K_min ≤ 500 := le_trans (Nat.le_of_dvd (by omega) hdvd) hK500
    obtain ⟨_, hx1⟩ := hsyr_p K_min hKm1 hKm500 c
    rw [← hc0, hx1]
  · intro m C hK2 hK500 hmin
    obtain ⟨c, _⟩ := axbMCycle_to_syrOddCycleAny_of_minPeriod (by decide) (by decide) (Or.inl rfl) C hmin
    obtain ⟨hK1, _⟩ := hsyr_p C.K (by omega) hK500 c
    omega
  · intro m C hK1 hK500
    obtain ⟨K_min, _, hKm1, _, _, hdvd, _, c, _⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by decide) (by decide) (Or.inr rfl) C
    have hKm500 : K_min ≤ 500 := le_trans (Nat.le_of_dvd (by omega) hdvd) hK500
    exact hsyr_m K_min hKm1 hKm500 c


/-- Direct-Return closure for `21x ± 1` (`1 ≤ C.K ≤ 250`): BOTH sign-cases EMPTY! -/
theorem twentyOne_x_pm_one_le_250_empty :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → ∀ b : ℤ, b = 1 ∨ b = -1 → SyrOddCycleAny 21 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 21 1 m, 1 ≤ C.K → C.K ≤ 250 → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 21 (-1) m, 1 ≤ C.K → C.K ≤ 250 → False) := by
  have hsyr : ∀ k : ℕ, 1 ≤ k → k ≤ 250 → ∀ b : ℤ, b = 1 ∨ b = -1 → SyrOddCycleAny 21 b k → False := by
    intro k hk1 hk250 b hb c
    by_cases hk1_eq : k = 1
    · subst hk1_eq
      obtain ⟨_, heq⟩ := syrOddCycleAny_k1_min_one (by decide) hb c
      let v := c.v ⟨0, c.hk⟩
      change (21 : ℤ) + b = ((2 ^ v : ℕ) : ℤ) at heq
      have hv_lt : v ≤ 5 := by
        by_contra hgt
        have h32 : (32 : ℕ) ≤ 2 ^ v := by
          have h5 : (2 : ℕ) ^ 5 = 32 := by decide
          rw [← h5]; exact Nat.pow_le_pow_right (by decide) (by omega)
        have h32z : (32 : ℤ) ≤ ((2 ^ v : ℕ) : ℤ) := by exact_mod_cast h32
        omega
      rcases hb with rfl | rfl <;> (interval_cases v <;> simp at heq)
    · rcases hb with rfl | rfl
      · exact dr_21p_range_empty k (by omega) hk250 c
      · exact dr_21m_range_empty k (by omega) hk250 c
  refine ⟨hsyr, ?_, ?_⟩
  · intro m C hK1 hK250
    obtain ⟨K_min, _, hKm1, _, _, hdvd, _, c, _⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by decide) (by decide) (Or.inl rfl) C
    exact hsyr K_min hKm1 (le_trans (Nat.le_of_dvd (by omega) hdvd) hK250) 1 (Or.inl rfl) c
  · intro m C hK1 hK250
    obtain ⟨K_min, _, hKm1, _, _, hdvd, _, c, _⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by decide) (by decide) (Or.inr rfl) C
    exact hsyr K_min hKm1 (le_trans (Nat.le_of_dvd (by omega) hdvd) hK250) (-1) (Or.inr rfl) c


/-- Direct-Return closure for `23x ± 1` (`1 ≤ C.K ≤ 250`): BOTH sign-cases EMPTY! -/
theorem twentyThree_x_pm_one_le_250_empty :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → ∀ b : ℤ, b = 1 ∨ b = -1 → SyrOddCycleAny 23 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 23 1 m, 1 ≤ C.K → C.K ≤ 250 → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 23 (-1) m, 1 ≤ C.K → C.K ≤ 250 → False) := by
  have hsyr : ∀ k : ℕ, 1 ≤ k → k ≤ 250 → ∀ b : ℤ, b = 1 ∨ b = -1 → SyrOddCycleAny 23 b k → False := by
    intro k hk1 hk250 b hb c
    by_cases hk1_eq : k = 1
    · subst hk1_eq
      obtain ⟨_, heq⟩ := syrOddCycleAny_k1_min_one (by decide) hb c
      let v := c.v ⟨0, c.hk⟩
      change (23 : ℤ) + b = ((2 ^ v : ℕ) : ℤ) at heq
      have hv_lt : v ≤ 5 := by
        by_contra hgt
        have h32 : (32 : ℕ) ≤ 2 ^ v := by
          have h5 : (2 : ℕ) ^ 5 = 32 := by decide
          rw [← h5]; exact Nat.pow_le_pow_right (by decide) (by omega)
        have h32z : (32 : ℤ) ≤ ((2 ^ v : ℕ) : ℤ) := by exact_mod_cast h32
        omega
      rcases hb with rfl | rfl <;> (interval_cases v <;> simp at heq)
    · rcases hb with rfl | rfl
      · exact dr_23p_range_empty k (by omega) hk250 c
      · exact dr_23m_range_empty k (by omega) hk250 c
  refine ⟨hsyr, ?_, ?_⟩
  · intro m C hK1 hK250
    obtain ⟨K_min, _, hKm1, _, _, hdvd, _, c, _⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by decide) (by decide) (Or.inl rfl) C
    exact hsyr K_min hKm1 (le_trans (Nat.le_of_dvd (by omega) hdvd) hK250) 1 (Or.inl rfl) c
  · intro m C hK1 hK250
    obtain ⟨K_min, _, hKm1, _, _, hdvd, _, c, _⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by decide) (by decide) (Or.inr rfl) C
    exact hsyr K_min hKm1 (le_trans (Nat.le_of_dvd (by omega) hdvd) hK250) (-1) (Or.inr rfl) c


/-- Direct-Return closure for `25x ± 1` (`1 ≤ C.K ≤ 250`): BOTH sign-cases EMPTY! -/
theorem twentyFive_x_pm_one_le_250_empty :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → ∀ b : ℤ, b = 1 ∨ b = -1 → SyrOddCycleAny 25 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 25 1 m, 1 ≤ C.K → C.K ≤ 250 → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 25 (-1) m, 1 ≤ C.K → C.K ≤ 250 → False) := by
  have hsyr : ∀ k : ℕ, 1 ≤ k → k ≤ 250 → ∀ b : ℤ, b = 1 ∨ b = -1 → SyrOddCycleAny 25 b k → False := by
    intro k hk1 hk250 b hb c
    by_cases hk1_eq : k = 1
    · subst hk1_eq
      obtain ⟨_, heq⟩ := syrOddCycleAny_k1_min_one (by decide) hb c
      let v := c.v ⟨0, c.hk⟩
      change (25 : ℤ) + b = ((2 ^ v : ℕ) : ℤ) at heq
      have hv_lt : v ≤ 5 := by
        by_contra hgt
        have h32 : (32 : ℕ) ≤ 2 ^ v := by
          have h5 : (2 : ℕ) ^ 5 = 32 := by decide
          rw [← h5]; exact Nat.pow_le_pow_right (by decide) (by omega)
        have h32z : (32 : ℤ) ≤ ((2 ^ v : ℕ) : ℤ) := by exact_mod_cast h32
        omega
      rcases hb with rfl | rfl <;> (interval_cases v <;> simp at heq)
    · rcases hb with rfl | rfl
      · exact dr_25p_range_empty k (by omega) hk250 c
      · exact dr_25m_range_empty k (by omega) hk250 c
  refine ⟨hsyr, ?_, ?_⟩
  · intro m C hK1 hK250
    obtain ⟨K_min, _, hKm1, _, _, hdvd, _, c, _⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by decide) (by decide) (Or.inl rfl) C
    exact hsyr K_min hKm1 (le_trans (Nat.le_of_dvd (by omega) hdvd) hK250) 1 (Or.inl rfl) c
  · intro m C hK1 hK250
    obtain ⟨K_min, _, hKm1, _, _, hdvd, _, c, _⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by decide) (by decide) (Or.inr rfl) C
    exact hsyr K_min hKm1 (le_trans (Nat.le_of_dvd (by omega) hdvd) hK250) (-1) (Or.inr rfl) c


/-- Direct-Return closure for `27x ± 1` (`1 ≤ C.K ≤ 250`): BOTH sign-cases EMPTY! -/
theorem twentySeven_x_pm_one_le_250_empty :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → ∀ b : ℤ, b = 1 ∨ b = -1 → SyrOddCycleAny 27 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 27 1 m, 1 ≤ C.K → C.K ≤ 250 → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 27 (-1) m, 1 ≤ C.K → C.K ≤ 250 → False) := by
  have hsyr : ∀ k : ℕ, 1 ≤ k → k ≤ 250 → ∀ b : ℤ, b = 1 ∨ b = -1 → SyrOddCycleAny 27 b k → False := by
    intro k hk1 hk250 b hb c
    by_cases hk1_eq : k = 1
    · subst hk1_eq
      obtain ⟨_, heq⟩ := syrOddCycleAny_k1_min_one (by decide) hb c
      let v := c.v ⟨0, c.hk⟩
      change (27 : ℤ) + b = ((2 ^ v : ℕ) : ℤ) at heq
      have hv_lt : v ≤ 5 := by
        by_contra hgt
        have h32 : (32 : ℕ) ≤ 2 ^ v := by
          have h5 : (2 : ℕ) ^ 5 = 32 := by decide
          rw [← h5]; exact Nat.pow_le_pow_right (by decide) (by omega)
        have h32z : (32 : ℤ) ≤ ((2 ^ v : ℕ) : ℤ) := by exact_mod_cast h32
        omega
      rcases hb with rfl | rfl <;> (interval_cases v <;> simp at heq)
    · rcases hb with rfl | rfl
      · exact dr_27p_range_empty k (by omega) hk250 c
      · exact dr_27m_range_empty k (by omega) hk250 c
  refine ⟨hsyr, ?_, ?_⟩
  · intro m C hK1 hK250
    obtain ⟨K_min, _, hKm1, _, _, hdvd, _, c, _⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by decide) (by decide) (Or.inl rfl) C
    exact hsyr K_min hKm1 (le_trans (Nat.le_of_dvd (by omega) hdvd) hK250) 1 (Or.inl rfl) c
  · intro m C hK1 hK250
    obtain ⟨K_min, _, hKm1, _, _, hdvd, _, c, _⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by decide) (by decide) (Or.inr rfl) C
    exact hsyr K_min hKm1 (le_trans (Nat.le_of_dvd (by omega) hdvd) hK250) (-1) (Or.inr rfl) c


/-- Direct-Return closure for `29x ± 1` (`1 ≤ C.K ≤ 250`): BOTH sign-cases EMPTY! -/
theorem twentyNine_x_pm_one_le_250_empty :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → ∀ b : ℤ, b = 1 ∨ b = -1 → SyrOddCycleAny 29 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 29 1 m, 1 ≤ C.K → C.K ≤ 250 → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 29 (-1) m, 1 ≤ C.K → C.K ≤ 250 → False) := by
  have hsyr : ∀ k : ℕ, 1 ≤ k → k ≤ 250 → ∀ b : ℤ, b = 1 ∨ b = -1 → SyrOddCycleAny 29 b k → False := by
    intro k hk1 hk250 b hb c
    by_cases hk1_eq : k = 1
    · subst hk1_eq
      obtain ⟨_, heq⟩ := syrOddCycleAny_k1_min_one (by decide) hb c
      let v := c.v ⟨0, c.hk⟩
      change (29 : ℤ) + b = ((2 ^ v : ℕ) : ℤ) at heq
      have hv_lt : v ≤ 5 := by
        by_contra hgt
        have h32 : (32 : ℕ) ≤ 2 ^ v := by
          have h5 : (2 : ℕ) ^ 5 = 32 := by decide
          rw [← h5]; exact Nat.pow_le_pow_right (by decide) (by omega)
        have h32z : (32 : ℤ) ≤ ((2 ^ v : ℕ) : ℤ) := by exact_mod_cast h32
        omega
      rcases hb with rfl | rfl <;> (interval_cases v <;> simp at heq)
    · rcases hb with rfl | rfl
      · exact dr_29p_range_empty k (by omega) hk250 c
      · exact dr_29m_range_empty k (by omega) hk250 c
  refine ⟨hsyr, ?_, ?_⟩
  · intro m C hK1 hK250
    obtain ⟨K_min, _, hKm1, _, _, hdvd, _, c, _⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by decide) (by decide) (Or.inl rfl) C
    exact hsyr K_min hKm1 (le_trans (Nat.le_of_dvd (by omega) hdvd) hK250) 1 (Or.inl rfl) c
  · intro m C hK1 hK250
    obtain ⟨K_min, _, hKm1, _, _, hdvd, _, c, _⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by decide) (by decide) (Or.inr rfl) C
    exact hsyr K_min hKm1 (le_trans (Nat.le_of_dvd (by omega) hdvd) hK250) (-1) (Or.inr rfl) c


/-- **§2b `[21, 23, 25, 27, 29]x ± 1` Direct-Return Closure (`1 ≤ C.K ≤ 250`, ALL `10/10` Sign-Cases EMPTY)**:
All odd bases `a ∈ {21, 23, 25, 27, 29}` and BOTH signs `b ∈ {±1}` (`1 ≤ C.K ≤ 250`, `B_max ≤ 35,913`)
have **ZERO** `SyrOddCycleAny a b k` AND **ZERO** `AxbMCycle a b m` cycles! -/
theorem high_bases_21_to_29_le_250_empty :
    ∀ a ∈ [21, 23, 25, 27, 29], ∀ b : ℤ, b = 1 ∨ b = -1 →
      (∀ k : ℕ, 1 ≤ k → k ≤ 250 → SyrOddCycleAny a b k → False) ∧
      (∀ m : ℕ, ∀ C : AxbMCycle a b m, 1 ≤ C.K → C.K ≤ 250 → False) := by
  intro a ha b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · refine ⟨fun k hk1 hk250 c => twentyOne_x_pm_one_le_250_empty.1 k hk1 hk250 b hb c, ?_⟩
    rcases hb with rfl | rfl
    · exact twentyOne_x_pm_one_le_250_empty.2.1
    · exact twentyOne_x_pm_one_le_250_empty.2.2
  · refine ⟨fun k hk1 hk250 c => twentyThree_x_pm_one_le_250_empty.1 k hk1 hk250 b hb c, ?_⟩
    rcases hb with rfl | rfl
    · exact twentyThree_x_pm_one_le_250_empty.2.1
    · exact twentyThree_x_pm_one_le_250_empty.2.2
  · refine ⟨fun k hk1 hk250 c => twentyFive_x_pm_one_le_250_empty.1 k hk1 hk250 b hb c, ?_⟩
    rcases hb with rfl | rfl
    · exact twentyFive_x_pm_one_le_250_empty.2.1
    · exact twentyFive_x_pm_one_le_250_empty.2.2
  · refine ⟨fun k hk1 hk250 c => twentySeven_x_pm_one_le_250_empty.1 k hk1 hk250 b hb c, ?_⟩
    rcases hb with rfl | rfl
    · exact twentySeven_x_pm_one_le_250_empty.2.1
    · exact twentySeven_x_pm_one_le_250_empty.2.2
  · refine ⟨fun k hk1 hk250 c => twentyNine_x_pm_one_le_250_empty.1 k hk1 hk250 b hb c, ?_⟩
    rcases hb with rfl | rfl
    · exact twentyNine_x_pm_one_le_250_empty.2.1
    · exact twentyNine_x_pm_one_le_250_empty.2.2

end HighBaseDirectReturnExtensions


/-!
## §3. Unbounded `C.K = 16..20` Across `[5..31]` (`140` Sign-Cases Total, `ZERO` PNT)
-/

section UnboundedK16To20Closures


private lemma k2_pair_local {x : Fin 2 → ℕ} (hk : 1 ≤ 2) (i₀ : Fin 2)
    {u v : ℕ} (h0 : x i₀ = u) (h1 : x (nextIdx hk i₀) = v) :
    x ⟨0, hk⟩ = u ∨ x ⟨0, hk⟩ = v := by
  fin_cases i₀
  · left; exact h0
  · right; have hn : nextIdx hk ⟨1, by decide⟩ = ⟨0, hk⟩ := by ext; simp [nextIdx]
    rw [hn] at h1; exact h1

private lemma k3_mem_local {x : Fin 3 → ℕ} (hk : 1 ≤ 3) (i₀ : Fin 3)
    (h0 : x i₀ = 13) (h1 : x (nextIdx hk i₀) = 33) (h2 : x (nextIdx hk (nextIdx hk i₀)) = 83)
    (_ : 1 ≤ 3) :
    x ⟨0, hk⟩ ∈ [1, 3, 13, 33, 83, 17, 43, 27] := by
  fin_cases i₀
  · rw [h0]; decide
  · have hn : nextIdx hk (nextIdx hk ⟨1, by decide⟩) = ⟨0, hk⟩ := by ext; simp [nextIdx]
    rw [hn] at h2; rw [h2]; decide
  · have hn : nextIdx hk ⟨2, by decide⟩ = ⟨0, hk⟩ := by ext; simp [nextIdx]
    rw [hn] at h1; rw [h1]; decide

private lemma k3_mem_local2 {x : Fin 3 → ℕ} (hk : 1 ≤ 3) (i₀ : Fin 3)
    (h0 : x i₀ = 17) (h1 : x (nextIdx hk i₀) = 43) (h2 : x (nextIdx hk (nextIdx hk i₀)) = 27) :
    x ⟨0, hk⟩ ∈ [1, 3, 13, 33, 83, 17, 43, 27] := by
  fin_cases i₀
  · rw [h0]; decide
  · have hn : nextIdx hk (nextIdx hk ⟨1, by decide⟩) = ⟨0, hk⟩ := by ext; simp [nextIdx]
    rw [hn] at h2; rw [h2]; decide
  · have hn : nextIdx hk ⟨2, by decide⟩ = ⟨0, hk⟩ := by ext; simp [nextIdx]
    rw [hn] at h1; rw [h1]; decide


def checkK16_5_31 (j : ℕ) : Bool :=
  let a := 2 * j + 5
  if a ≤ 31 then checkFixedKSign a true 16 5 [] && checkFixedKSign a false 16 5 [] else true

private lemma k16_5_31_all_ok : allTree checkK16_5_31 4 0 = true := by decide

/-- Unbounded `C.K = 16` empty across `[5..31]` (`28` sign-cases, ZERO PNT). -/
theorem unbounded_sixteen_odd_step_5_to_31_complete :
    ∀ a : ℕ, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 16 → False := by
  have hpow : (31 : ℕ) ^ 16 < (2 ^ 256) ^ 2 := by
    calc (31 : ℕ) ^ 16 < (2 ^ 5) ^ 16 := Nat.pow_lt_pow_left (by decide) (by decide)
      _ = 2 ^ 80 := by rw [← pow_mul]
      _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by decide)
      _ ≤ (2 ^ 256) ^ 2 := Nat.le_self_pow (by decide) _
  apply empty_fixedK_of_range 5 31 16 5 (by decide) hpow (by decide) (by decide)
  intro a ha5 ha31 _
  let j := (a - 5) / 2
  have hj : j < 2 ^ 4 := by omega
  have ha_eq : 2 * j + 5 = a := by omega
  have hp := allTree_sound checkK16_5_31 4 0 k16_5_31_all_ok j hj
  rw [zero_add] at hp; dsimp [checkK16_5_31] at hp; rw [ha_eq] at hp; simpa [ha31] using hp


/-- Complete `AxbMCycle a b m` (`C.K = 16`) characterization across `[5..31]` (`28` sign-cases). -/
theorem unbounded_sixteen_odd_step_axbMCycle_5_to_31 :
    (∀ a, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 16 →
      (∀ t, 0 < t → t < C.S → compIterPM a b t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) →
      False) ∧
    (∀ a, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 16 →
      C.t ⟨0, C.hm⟩ = 1 ∨ (a = 5 ∧ b = 1 ∧ (C.t ⟨0, C.hm⟩ = 1 ∨ C.t ⟨0, C.hm⟩ = 3))) := by
  refine ⟨?_, ?_⟩
  · intro a ha5 ha31 ha_odd b hb m C hK hmin
    obtain ⟨c, _⟩ := axbMCycle_to_syrOddCycleAny_of_minPeriod (by omega) ha_odd hb C hmin
    rw [hK] at c
    exact unbounded_sixteen_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · intro a ha5 ha31 ha_odd b hb m C hK
    obtain ⟨K_min, _, _, _, hK_eq, hdvd, _, c, hc0⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by omega) ha_odd hb C
    rw [hK] at hK_eq hdvd
    have hK_le : K_min ≤ 16 := Nat.le_of_dvd (by decide) hdvd
    have hK_cases : K_min = 1 ∨ K_min = 2 ∨ K_min = 4 ∨ K_min = 8 ∨ K_min = 16 := by
      interval_cases K_min <;> (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr (Or.inl rfl))) | exact Or.inr (Or.inr (Or.inr (Or.inr (rfl)))) | omega)
    rcases hK_cases with rfl | rfl | rfl | rfl | rfl
    · left; rw [← hc0]; exact (syrOddCycleAny_k1_min_one (by omega) hb c).1
    · right
      rcases UnboundedFourToEightCyclesAndTwoHundredToThreeFiftyZeroPNT.unbounded_k2_3_to_2001_complete
          a (by omega) (by omega) ha_odd b hb (toFourEightC c) with
        ⟨rfl, _⟩ | ⟨rfl, rfl, i₀, h1, h3⟩ | ⟨rfl, _⟩
      · omega
      · refine ⟨rfl, rfl, ?_⟩
        have hfin := k2_pair_local c.hk i₀ h1 h3
        rw [← hc0]; exact hfin
      · omega
    · exact False.elim (UnboundedFourToEightCyclesAndTwoHundredToThreeFiftyZeroPNT.unbounded_four_odd_step_3_to_2001_complete
        a (by omega) (by omega) ha_odd b hb (toFourEightC c))
    · exact False.elim (UnboundedFourToEightCyclesAndTwoHundredToThreeFiftyZeroPNT.unbounded_eight_odd_step_5_to_101_complete
        a ha5 (by omega) ha_odd b hb (toFourEightC c))
    · exact False.elim (unbounded_sixteen_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c)

def checkK17_5_31 (j : ℕ) : Bool :=
  let a := 2 * j + 5
  if a ≤ 31 then checkFixedKSign a true 17 5 [] && checkFixedKSign a false 17 5 [] else true

private lemma k17_5_31_all_ok : allTree checkK17_5_31 4 0 = true := by decide

/-- Unbounded `C.K = 17` empty across `[5..31]` (`28` sign-cases, ZERO PNT). -/
theorem unbounded_seventeen_odd_step_5_to_31_complete :
    ∀ a : ℕ, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 17 → False := by
  have hpow : (31 : ℕ) ^ 17 < (2 ^ 256) ^ 2 := by
    calc (31 : ℕ) ^ 17 < (2 ^ 5) ^ 17 := Nat.pow_lt_pow_left (by decide) (by decide)
      _ = 2 ^ 85 := by rw [← pow_mul]
      _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by decide)
      _ ≤ (2 ^ 256) ^ 2 := Nat.le_self_pow (by decide) _
  apply empty_fixedK_of_range 5 31 17 5 (by decide) hpow (by decide) (by decide)
  intro a ha5 ha31 _
  let j := (a - 5) / 2
  have hj : j < 2 ^ 4 := by omega
  have ha_eq : 2 * j + 5 = a := by omega
  have hp := allTree_sound checkK17_5_31 4 0 k17_5_31_all_ok j hj
  rw [zero_add] at hp; dsimp [checkK17_5_31] at hp; rw [ha_eq] at hp; simpa [ha31] using hp


/-- Complete `AxbMCycle a b m` (`C.K = 17`) characterization across `[5..31]` (`28` sign-cases). -/
theorem unbounded_seventeen_odd_step_axbMCycle_5_to_31 :
    (∀ a, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 17 →
      (∀ t, 0 < t → t < C.S → compIterPM a b t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) →
      False) ∧
    (∀ a, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 17 →
      C.t ⟨0, C.hm⟩ = 1) := by
  refine ⟨?_, ?_⟩
  · intro a ha5 ha31 ha_odd b hb m C hK hmin
    obtain ⟨c, _⟩ := axbMCycle_to_syrOddCycleAny_of_minPeriod (by omega) ha_odd hb C hmin
    rw [hK] at c
    exact unbounded_seventeen_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · intro a ha5 ha31 ha_odd b hb m C hK
    obtain ⟨K_min, _, _, _, hK_eq, hdvd, _, c, hc0⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by omega) ha_odd hb C
    rw [hK] at hK_eq hdvd
    have hK_le : K_min ≤ 17 := Nat.le_of_dvd (by decide) hdvd
    have hK_cases : K_min = 1 ∨ K_min = 17 := by
      interval_cases K_min <;> (first | exact Or.inl rfl | exact Or.inr (rfl) | omega)
    rcases hK_cases with rfl | rfl
    · rw [← hc0]; exact (syrOddCycleAny_k1_min_one (by omega) hb c).1
    · exact False.elim (unbounded_seventeen_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c)

def checkK18_5_31 (j : ℕ) : Bool :=
  let a := 2 * j + 5
  if a ≤ 31 then checkFixedKSign a true 18 5 [] && checkFixedKSign a false 18 5 [] else true

private lemma k18_5_31_all_ok : allTree checkK18_5_31 4 0 = true := by decide

/-- Unbounded `C.K = 18` empty across `[5..31]` (`28` sign-cases, ZERO PNT). -/
theorem unbounded_eighteen_odd_step_5_to_31_complete :
    ∀ a : ℕ, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 18 → False := by
  have hpow : (31 : ℕ) ^ 18 < (2 ^ 256) ^ 2 := by
    calc (31 : ℕ) ^ 18 < (2 ^ 5) ^ 18 := Nat.pow_lt_pow_left (by decide) (by decide)
      _ = 2 ^ 90 := by rw [← pow_mul]
      _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by decide)
      _ ≤ (2 ^ 256) ^ 2 := Nat.le_self_pow (by decide) _
  apply empty_fixedK_of_range 5 31 18 5 (by decide) hpow (by decide) (by decide)
  intro a ha5 ha31 _
  let j := (a - 5) / 2
  have hj : j < 2 ^ 4 := by omega
  have ha_eq : 2 * j + 5 = a := by omega
  have hp := allTree_sound checkK18_5_31 4 0 k18_5_31_all_ok j hj
  rw [zero_add] at hp; dsimp [checkK18_5_31] at hp; rw [ha_eq] at hp; simpa [ha31] using hp


/-- Complete `AxbMCycle a b m` (`C.K = 18`) characterization across `[5..31]` (`28` sign-cases). -/
theorem unbounded_eighteen_odd_step_axbMCycle_5_to_31 :
    (∀ a, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 18 →
      (∀ t, 0 < t → t < C.S → compIterPM a b t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) →
      False) ∧
    (∀ a, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 18 →
      C.t ⟨0, C.hm⟩ = 1 ∨ (a = 5 ∧ b = 1 ∧ C.t ⟨0, C.hm⟩ ∈ [1, 3, 13, 33, 83, 17, 43, 27])) := by
  refine ⟨?_, ?_⟩
  · intro a ha5 ha31 ha_odd b hb m C hK hmin
    obtain ⟨c, _⟩ := axbMCycle_to_syrOddCycleAny_of_minPeriod (by omega) ha_odd hb C hmin
    rw [hK] at c
    exact unbounded_eighteen_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · intro a ha5 ha31 ha_odd b hb m C hK
    obtain ⟨K_min, _, _, _, hK_eq, hdvd, _, c, hc0⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by omega) ha_odd hb C
    rw [hK] at hK_eq hdvd
    have hK_le : K_min ≤ 18 := Nat.le_of_dvd (by decide) hdvd
    have hK_cases : K_min = 1 ∨ K_min = 2 ∨ K_min = 3 ∨ K_min = 6 ∨ K_min = 9 ∨ K_min = 18 := by
      interval_cases K_min <;> (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr (Or.inl rfl))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))) | omega)
    rcases hK_cases with rfl | rfl | rfl | rfl | rfl | rfl
    · left; rw [← hc0]; exact (syrOddCycleAny_k1_min_one (by omega) hb c).1
    · right
      rcases UnboundedFourToEightCyclesAndTwoHundredToThreeFiftyZeroPNT.unbounded_k2_3_to_2001_complete
          a (by omega) (by omega) ha_odd b hb (toFourEightC c) with
        ⟨rfl, _⟩ | ⟨rfl, rfl, i₀, h1, h3⟩ | ⟨rfl, _⟩
      · omega
      · refine ⟨rfl, rfl, ?_⟩
        have hfin : c.x ⟨0, c.hk⟩ = 1 ∨ c.x ⟨0, c.hk⟩ = 3 := k2_pair_local c.hk i₀ h1 h3
        rcases hfin with h | h <;> (rw [← hc0, h]; simp)
      · omega
    · right
      obtain ⟨rfl, rfl, htri⟩ := UnboundedFourToEightCyclesAndTwoHundredToThreeFiftyZeroPNT.unbounded_k3_3_to_501_complete
        a (by omega) (by omega) ha_odd b hb (toFourEightC c)
      refine ⟨rfl, rfl, ?_⟩
      rw [← hc0]
      rcases htri with ⟨i₀, h1, h2, h3⟩ | ⟨i₀, h1, h2, h3⟩ <;>
        [exact k3_mem_local c.hk i₀ h1 h2 h3 (by decide); exact k3_mem_local2 c.hk i₀ h1 h2 h3]
    · exact False.elim (UnboundedFourToEightCyclesAndTwoHundredToThreeFiftyZeroPNT.unbounded_six_odd_step_3_to_501_complete
        a (by omega) (by omega) ha_odd b hb (toFourEightC c))
    · exact False.elim (unbounded_nine_odd_step_5_to_251_complete a ha5 (by omega) ha_odd b hb c)
    · exact False.elim (unbounded_eighteen_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c)

def checkK19_5_31 (j : ℕ) : Bool :=
  let a := 2 * j + 5
  if a ≤ 31 then checkFixedKSign a true 19 5 [] && checkFixedKSign a false 19 5 [] else true

private lemma k19_5_31_all_ok : allTree checkK19_5_31 4 0 = true := by decide

/-- Unbounded `C.K = 19` empty across `[5..31]` (`28` sign-cases, ZERO PNT). -/
theorem unbounded_nineteen_odd_step_5_to_31_complete :
    ∀ a : ℕ, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 19 → False := by
  have hpow : (31 : ℕ) ^ 19 < (2 ^ 256) ^ 2 := by
    calc (31 : ℕ) ^ 19 < (2 ^ 5) ^ 19 := Nat.pow_lt_pow_left (by decide) (by decide)
      _ = 2 ^ 95 := by rw [← pow_mul]
      _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by decide)
      _ ≤ (2 ^ 256) ^ 2 := Nat.le_self_pow (by decide) _
  apply empty_fixedK_of_range 5 31 19 5 (by decide) hpow (by decide) (by decide)
  intro a ha5 ha31 _
  let j := (a - 5) / 2
  have hj : j < 2 ^ 4 := by omega
  have ha_eq : 2 * j + 5 = a := by omega
  have hp := allTree_sound checkK19_5_31 4 0 k19_5_31_all_ok j hj
  rw [zero_add] at hp; dsimp [checkK19_5_31] at hp; rw [ha_eq] at hp; simpa [ha31] using hp


/-- Complete `AxbMCycle a b m` (`C.K = 19`) characterization across `[5..31]` (`28` sign-cases). -/
theorem unbounded_nineteen_odd_step_axbMCycle_5_to_31 :
    (∀ a, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 19 →
      (∀ t, 0 < t → t < C.S → compIterPM a b t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) →
      False) ∧
    (∀ a, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 19 →
      C.t ⟨0, C.hm⟩ = 1) := by
  refine ⟨?_, ?_⟩
  · intro a ha5 ha31 ha_odd b hb m C hK hmin
    obtain ⟨c, _⟩ := axbMCycle_to_syrOddCycleAny_of_minPeriod (by omega) ha_odd hb C hmin
    rw [hK] at c
    exact unbounded_nineteen_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · intro a ha5 ha31 ha_odd b hb m C hK
    obtain ⟨K_min, _, _, _, hK_eq, hdvd, _, c, hc0⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by omega) ha_odd hb C
    rw [hK] at hK_eq hdvd
    have hK_le : K_min ≤ 19 := Nat.le_of_dvd (by decide) hdvd
    have hK_cases : K_min = 1 ∨ K_min = 19 := by
      interval_cases K_min <;> (first | exact Or.inl rfl | exact Or.inr (rfl) | omega)
    rcases hK_cases with rfl | rfl
    · rw [← hc0]; exact (syrOddCycleAny_k1_min_one (by omega) hb c).1
    · exact False.elim (unbounded_nineteen_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c)

def checkK20_5_31 (j : ℕ) : Bool :=
  let a := 2 * j + 5
  if a ≤ 31 then checkFixedKSign a true 20 7 [] && checkFixedKSign a false 20 7 [] else true

private lemma k20_5_31_all_ok : allTree checkK20_5_31 4 0 = true := by decide

/-- Unbounded `C.K = 20` empty across `[5..31]` (`28` sign-cases, ZERO PNT). -/
theorem unbounded_twenty_odd_step_5_to_31_complete :
    ∀ a : ℕ, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 20 → False := by
  have hpow : (31 : ℕ) ^ 20 < (2 ^ 256) ^ 2 := by
    calc (31 : ℕ) ^ 20 < (2 ^ 5) ^ 20 := Nat.pow_lt_pow_left (by decide) (by decide)
      _ = 2 ^ 100 := by rw [← pow_mul]
      _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by decide)
      _ ≤ (2 ^ 256) ^ 2 := Nat.le_self_pow (by decide) _
  apply empty_fixedK_of_range 5 31 20 7 (by decide) hpow (by decide) (by decide)
  intro a ha5 ha31 _
  let j := (a - 5) / 2
  have hj : j < 2 ^ 4 := by omega
  have ha_eq : 2 * j + 5 = a := by omega
  have hp := allTree_sound checkK20_5_31 4 0 k20_5_31_all_ok j hj
  rw [zero_add] at hp; dsimp [checkK20_5_31] at hp; rw [ha_eq] at hp; simpa [ha31] using hp


/-- Complete `AxbMCycle a b m` (`C.K = 20`) characterization across `[5..31]` (`28` sign-cases). -/
theorem unbounded_twenty_odd_step_axbMCycle_5_to_31 :
    (∀ a, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 20 →
      (∀ t, 0 < t → t < C.S → compIterPM a b t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) →
      False) ∧
    (∀ a, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 20 →
      C.t ⟨0, C.hm⟩ = 1 ∨ (a = 5 ∧ b = 1 ∧ (C.t ⟨0, C.hm⟩ = 1 ∨ C.t ⟨0, C.hm⟩ = 3))) := by
  refine ⟨?_, ?_⟩
  · intro a ha5 ha31 ha_odd b hb m C hK hmin
    obtain ⟨c, _⟩ := axbMCycle_to_syrOddCycleAny_of_minPeriod (by omega) ha_odd hb C hmin
    rw [hK] at c
    exact unbounded_twenty_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · intro a ha5 ha31 ha_odd b hb m C hK
    obtain ⟨K_min, _, _, _, hK_eq, hdvd, _, c, hc0⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by omega) ha_odd hb C
    rw [hK] at hK_eq hdvd
    have hK_le : K_min ≤ 20 := Nat.le_of_dvd (by decide) hdvd
    have hK_cases : K_min = 1 ∨ K_min = 2 ∨ K_min = 4 ∨ K_min = 5 ∨ K_min = 10 ∨ K_min = 20 := by
      interval_cases K_min <;> (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr (Or.inl rfl))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))) | omega)
    rcases hK_cases with rfl | rfl | rfl | rfl | rfl | rfl
    · left; rw [← hc0]; exact (syrOddCycleAny_k1_min_one (by omega) hb c).1
    · right
      rcases UnboundedFourToEightCyclesAndTwoHundredToThreeFiftyZeroPNT.unbounded_k2_3_to_2001_complete
          a (by omega) (by omega) ha_odd b hb (toFourEightC c) with
        ⟨rfl, _⟩ | ⟨rfl, rfl, i₀, h1, h3⟩ | ⟨rfl, _⟩
      · omega
      · refine ⟨rfl, rfl, ?_⟩
        have hfin := k2_pair_local c.hk i₀ h1 h3
        rw [← hc0]; exact hfin
      · omega
    · exact False.elim (UnboundedFourToEightCyclesAndTwoHundredToThreeFiftyZeroPNT.unbounded_four_odd_step_3_to_2001_complete
        a (by omega) (by omega) ha_odd b hb (toFourEightC c))
    · exact False.elim (UnboundedFourToEightCyclesAndTwoHundredToThreeFiftyZeroPNT.unbounded_five_odd_step_3_to_1001_complete
        a (by omega) (by omega) ha_odd b hb (toFourEightC c))
    · exact False.elim (unbounded_ten_odd_step_5_to_501_complete a ha5 (by omega) ha_odd b hb c)
    · exact False.elim (unbounded_twenty_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c)

end UnboundedK16To20Closures


/-!
## §4. Master Phase 20 Unbounded & High-Base Direct-Return Capstone
-/

section UnboundedSixteenToTwentyMaster

/-- **Master Phase 20 Unbounded (`K = 6, 7, 16..20`) & High-Base Direct-Return Theorem (`ZERO` PNT)**:
Unifies all verified `ZERO`-PNT closures in this module:
1. Unbounded `C.K = 6` across `[3..10,001]` (`10,000` sign-cases -> `0` primitive; full `AxbMCycle`);
2. Unbounded `C.K = 7` across `[3..5,001]` (`5,000` sign-cases -> ONLY `3x-1:{17,25,37,55,41,61,91}`; full `AxbMCycle`);
3. `7x ± 1` Direct-Return (`1 ≤ C.K ≤ 500`): `7x + 1` ONLY `{1}`, `7x - 1` EMPTY (`False`);
4. `[21, 23, 25, 27, 29]x ± 1` Direct-Return (`1 ≤ C.K ≤ 250`): ALL `10/10` sign-cases EMPTY;
5. Unbounded `C.K = 16, 17, 18, 19, 20` across `[5..31]` (`140` sign-cases -> `0` primitive; full `AxbMCycle`). -/
theorem unbounded_sixteen_to_twenty_and_high_base_direct_master :
    (∀ a, 3 ≤ a → a ≤ 10001 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 6 → False) ∧
    (∀ a, 3 ≤ a → a ≤ 10001 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 6 →
      C.t ⟨0, C.hm⟩ = 1 ∨
      (a = 3 ∧ b = -1 ∧ (C.t ⟨0, C.hm⟩ = 5 ∨ C.t ⟨0, C.hm⟩ = 7)) ∨
      (a = 5 ∧ b = 1 ∧ (C.t ⟨0, C.hm⟩ = 1 ∨ C.t ⟨0, C.hm⟩ = 3 ∨
        C.t ⟨0, C.hm⟩ ∈ [13, 33, 83, 17, 43, 27])) ∨
      (a = 181 ∧ b = 1 ∧
        (C.t ⟨0, C.hm⟩ = 27 ∨ C.t ⟨0, C.hm⟩ = 611 ∨ C.t ⟨0, C.hm⟩ = 35 ∨ C.t ⟨0, C.hm⟩ = 99))) ∧
    (∀ a, 3 ≤ a → a ≤ 5001 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 7 →
      C.t ⟨0, C.hm⟩ = 1 ∨
      (a = 3 ∧ b = -1 ∧ C.t ⟨0, C.hm⟩ ∈ [17, 25, 37, 55, 41, 61, 91])) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 7 1 m, 1 ≤ C.K → C.K ≤ 500 → C.t ⟨0, C.hm⟩ = 1) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 7 (-1) m, 1 ≤ C.K → C.K ≤ 500 → False) ∧
    (∀ a ∈ [21, 23, 25, 27, 29], ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m : ℕ, ∀ C : AxbMCycle a b m, 1 ≤ C.K → C.K ≤ 250 → False) ∧
    (∀ a, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 16 →
      C.t ⟨0, C.hm⟩ = 1 ∨ (a = 5 ∧ b = 1 ∧ (C.t ⟨0, C.hm⟩ = 1 ∨ C.t ⟨0, C.hm⟩ = 3))) ∧
    (∀ a, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 17 → C.t ⟨0, C.hm⟩ = 1) ∧
    (∀ a, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 18 →
      C.t ⟨0, C.hm⟩ = 1 ∨ (a = 5 ∧ b = 1 ∧ C.t ⟨0, C.hm⟩ ∈ [1, 3, 13, 33, 83, 17, 43, 27])) ∧
    (∀ a, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 19 → C.t ⟨0, C.hm⟩ = 1) ∧
    (∀ a, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 20 →
      C.t ⟨0, C.hm⟩ = 1 ∨ (a = 5 ∧ b = 1 ∧ (C.t ⟨0, C.hm⟩ = 1 ∨ C.t ⟨0, C.hm⟩ = 3))) :=
  ⟨unbounded_six_odd_step_3_to_10001_complete,
   unbounded_six_odd_step_axbMCycle_3_to_10001.2,
   unbounded_seven_odd_step_axbMCycle_3_to_5001.2,
   seven_x_pm_one_le_500_complete.2.1,
   seven_x_pm_one_le_500_complete.2.2.2.2,
   fun a ha b hb m C hK1 hK250 => (high_bases_21_to_29_le_250_empty a ha b hb).2 m C hK1 hK250,
   unbounded_sixteen_odd_step_axbMCycle_5_to_31.2,
   unbounded_seventeen_odd_step_axbMCycle_5_to_31.2,
   unbounded_eighteen_odd_step_axbMCycle_5_to_31.2,
   unbounded_nineteen_odd_step_axbMCycle_5_to_31.2,
   unbounded_twenty_odd_step_axbMCycle_5_to_31.2⟩

end UnboundedSixteenToTwentyMaster

end UnboundedSixteenToTwentyAndHighBaseDirectZeroPNT

end
