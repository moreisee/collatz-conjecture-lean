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
# Unbounded `C.K = 8..10` (`[3..2,501]` / `[3..1,501]`), `C.K = 21..25`, and `[31..59]x ± 1` Direct-Return (`ZERO` PNT)

Pure-`ℕ` kernel `decide` formalization extending Phase 19 (`b746911`) cleanly using **ZERO** Baker/Rhin/PNT/analytic hypotheses:
1. **§1 Extended Unbounded `C.K = 8` (`[3..2,501]`, `2,500` Signs) & `C.K = 9, 10` (`[3..1,501]`, `1,500` Signs Each)**:
   - `m = 8 [3..2,501]` (`max B_min = 441`): `0` primitive `8`-cycles (`AxbMCycle` characterization incl. `{1}`, `3-:{5,7}`, `5+:{1,3}`, `181+:{27,611},{35,99}`).
   - `m = 9 [3..1,501]` (`max B_min = 107`): `0` primitive `9`-cycles (`AxbMCycle`: `{1}` or `5+:{13,33,83},{17,43,27}`).
   - `m = 10 [3..1,501]` (`max B_min = 253`): `0` primitive `10`-cycles (`AxbMCycle`: `{1}`, `3-:{5,7}`, `5+:{1,3}`, `181+:{27,611},{35,99}`).
2. **§2 High-Base Direct-Return Across All `30` Sign-Cases `[31, 33, ..., 59]x ± 1` (`1 ≤ C.K ≤ 250`)**:
   - `[31..39]x ± 1`: `0` nontrivial (`ONLY {1}` at `31x+1` and `33x-1`, `8/10` EMPTY);
   - `[41..49]x ± 1`: ALL `10/10` EMPTY;
   - `[51..59]x ± 1`: ALL `10/10` EMPTY!
3. **§3 Extended Unbounded `C.K = 21..25` Across `[5..31]` (`140` Sign-Cases)**:
   - `0` primitive cycles across `[5..31]` (`SyrOddCycleAny a b k → False`) + complete `AxbMCycle` characterizations.
4. **§4 Master Capstone**: `unbounded_eight_to_ten_and_thirty_one_to_fifty_nine_master`.
-/

@[expose] public section

namespace UnboundedEightToTenAndThirtyOneToFiftyNineDirectZeroPNT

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
private lemma syrStep2_iter_one (a : ℕ) (isPlus : Bool) (h1 : syrStep2 a isPlus 1 = 1) :
    ∀ m : ℕ, (syrStep2 a isPlus)^[m] 1 = 1 := by
  intro m; induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, h1]

def fastN (a : ℕ) (isPlus : Bool) (macT : ℕ → ℕ × ℕ × ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, cur, rem => (cur, rem)
  | n + 1, cur, rem =>
    if Nat.beq cur 1 && Nat.beq (syrStep2 a isPlus 1) 1 then (1, 0)
    else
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
    by_cases hfix : (Nat.beq cur 1 && Nat.beq (syrStep2 a (decide (b = 1)) 1) 1) = true
    · have hfix2 := hfix
      simp only [Bool.and_eq_true, Nat.beq_eq] at hfix2
      have hres : fastN a (decide (b = 1)) macT (n + 1) cur rem = (1, 0) := by
        conv_lhs => unfold fastN
        simp only [hfix, ↓reduceIte]
      rw [hres]; dsimp only
      refine ⟨Nat.zero_le rem, ?_⟩
      have heq1 : (syrStep2 a (decide (b = 1)))^[step] (c.x ⟨0, c.hk⟩) = 1 := hfix2.1
      calc (1 : ℕ) = (syrStep2 a (decide (b = 1)))^[rem - 0] 1 :=
            (syrStep2_iter_one a (decide (b = 1)) hfix2.2 (rem - 0)).symm
        _ = (syrStep2 a (decide (b = 1)))^[rem - 0] ((syrStep2 a (decide (b = 1)))^[step] (c.x ⟨0, c.hk⟩)) := by
            rw [heq1]
        _ = (syrStep2 a (decide (b = 1)))^[step + (rem - 0)] (c.x ⟨0, c.hk⟩) := by
            rw [← Function.iterate_add_apply, add_comm]
    · have hfix_f : (Nat.beq cur 1 && Nat.beq (syrStep2 a (decide (b = 1)) 1) 1) = false :=
        Bool.eq_false_iff.mpr hfix
      rcases hm : macT (cur % 256) with ⟨stp, mult, add⟩
      cases stp with
      | zero =>
        have hbody : fastN a (decide (b = 1)) macT (n + 1) cur rem =
            fastN a (decide (b = 1)) macT n (syrStep2 a (decide (b = 1)) cur) (rem - 1) := by
          conv_lhs => unfold fastN
          simp only [hfix_f, Bool.false_eq_true, ↓reduceIte]; rw [hm]; exact rfl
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
          simp only [hfix_f, Bool.false_eq_true, ↓reduceIte]; rw [hm]; exact rfl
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
    if Nat.beq cur 1 && Nat.beq (syrStep2 a isPlus 1) 1 && !Nat.beq x 1 then true
    else if k ≤ step then checkTargets a isPlus macT blocks x step cur ks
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
    by_cases hfx : (Nat.beq ((syrStep2 a (decide (b = 1)))^[step] x) 1 &&
        Nat.beq (syrStep2 a (decide (b = 1)) 1) 1 && !Nat.beq x 1) = true
    · exfalso
      simp only [Bool.and_eq_true, Nat.beq_eq] at hfx
      have hx1 : (syrStep2 a (decide (b = 1)))^[step] x = 1 := hfx.1.1
      have hfix1 : syrStep2 a (decide (b = 1)) 1 = 1 := hfx.1.2
      have hxne : x ≠ 1 := by
        intro hx_eq; rw [hx_eq, Nat.beq_refl] at hfx; exact Bool.false_ne_true hfx.2
      have hsum : k_tgt - step + step = k_tgt := by omega
      have hbad : x = 1 := by
        calc x = (syrStep2 a (decide (b = 1)))^[k_tgt] x := hcyc_ret.symm
          _ = (syrStep2 a (decide (b = 1)))^[k_tgt - step] ((syrStep2 a (decide (b = 1)))^[step] x) := by
              rw [← Function.iterate_add_apply, hsum]
          _ = (syrStep2 a (decide (b = 1)))^[k_tgt - step] 1 := by rw [hx1]
          _ = 1 := syrStep2_iter_one a (decide (b = 1)) hfix1 (k_tgt - step)
      exact hxne hbad
    · have hfxf : (Nat.beq ((syrStep2 a (decide (b = 1)))^[step] x) 1 &&
          Nat.beq (syrStep2 a (decide (b = 1)) 1) 1 && !Nat.beq x 1) = false := Bool.eq_false_iff.mpr hfx
      simp only [hfxf, Bool.false_eq_true, ↓reduceIte] at hok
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
## §1. Extended Unbounded `C.K = 8` (`[3..2,501]`) & `C.K = 9, 10` (`[3..1,501]`) Censuses (`ZERO` PNT)
-/

section ExtendedK8To10Censuses

private def toFourEightC {a k : ℕ} {b : ℤ} (c : SyrOddCycleAny a b k) :
    UnboundedFourToEightCyclesAndTwoHundredToThreeFiftyZeroPNT.SyrOddCycleAny a b k :=
  { hk := c.hk, x := c.x, v := c.v, hx_pos := c.hx_pos, hx_odd := c.hx_odd
    hx_inj := c.hx_inj, hv_pos := c.hv_pos, hstep := c.hstep }

private lemma k2_pair_local {x : Fin 2 → ℕ} (hk : 1 ≤ 2) (i₀ : Fin 2)
    {u v : ℕ} (h0 : x i₀ = u) (h1 : x (nextIdx hk i₀) = v) :
    x ⟨0, hk⟩ = u ∨ x ⟨0, hk⟩ = v := by
  fin_cases i₀
  · left; exact h0
  · right; have hn : nextIdx hk ⟨1, by decide⟩ = ⟨0, hk⟩ := by ext; simp [nextIdx]
    rw [hn] at h1; exact h1

private lemma k3_mem_local {x : Fin 3 → ℕ} (hk : 1 ≤ 3) (i₀ : Fin 3)
    (h0 : x i₀ = 13) (h1 : x (nextIdx hk i₀) = 33) (h2 : x (nextIdx hk (nextIdx hk i₀)) = 83) :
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


def checkK2_2003_2501 (j : ℕ) : Bool :=
  let a := 2 * j + 2003
  if a ≤ 2501 then checkFixedKSign a true 2 2 [] && checkFixedKSign a false 2 2 [] else true

private lemma k2_2003_2501_ok : allTree checkK2_2003_2501 8 0 = true := by decide

/-- Unbounded `C.K = 2` empty across `[2,003..2,501]` (`500` sign-cases). -/
theorem unbounded_k2_2003_to_2501_empty :
    ∀ a : ℕ, 2003 ≤ a → a ≤ 2501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 2 → False := by
  have hpow : (2501 : ℕ) ^ 2 < (2 ^ 256) ^ 2 := by
    calc (2501 : ℕ) ^ 2 < (2 ^ 12) ^ 2 := Nat.pow_lt_pow_left (by decide) (by decide)
      _ = 2 ^ 24 := by rw [← pow_mul]
      _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by decide)
      _ ≤ (2 ^ 256) ^ 2 := Nat.le_self_pow (by decide) _
  apply empty_fixedK_of_range 2003 2501 2 2 (by decide) hpow (by decide) (by decide)
  intro a ha_lo ha_hi _
  let j := (a - 2003) / 2
  have hj : j < 2 ^ 8 := by omega
  have ha_eq : 2 * j + 2003 = a := by omega
  have hp := allTree_sound checkK2_2003_2501 8 0 k2_2003_2501_ok j hj
  rw [zero_add] at hp; dsimp [checkK2_2003_2501] at hp; rw [ha_eq] at hp; simpa [ha_hi] using hp

/-- Complete unbounded `C.K = 2` census across `[3..2,501]` (`2,500` sign-cases). -/
theorem unbounded_k2_3_to_2501_complete :
    ∀ a : ℕ, 3 ≤ a → a ≤ 2501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ c : SyrOddCycleAny a b 2,
        (a = 3 ∧ b = -1 ∧ ∃ i₀, c.x i₀ = 5 ∧ c.x (nextIdx c.hk i₀) = 7) ∨
        (a = 5 ∧ b = 1 ∧ ∃ i₀, c.x i₀ = 1 ∧ c.x (nextIdx c.hk i₀) = 3) ∨
        (a = 181 ∧ b = 1 ∧
          ((∃ i₀, c.x i₀ = 27 ∧ c.x (nextIdx c.hk i₀) = 611) ∨
           (∃ i₀, c.x i₀ = 35 ∧ c.x (nextIdx c.hk i₀) = 99))) := by
  intro a ha3 ha2501 ha_odd b hb c
  by_cases ha2001 : a ≤ 2001
  · exact UnboundedFourToEightCyclesAndTwoHundredToThreeFiftyZeroPNT.unbounded_k2_3_to_2001_complete
      a ha3 ha2001 ha_odd b hb (toFourEightC c)
  · exact False.elim (unbounded_k2_2003_to_2501_empty a (by omega) ha2501 ha_odd b hb c)

def checkK4_2003_2501 (j : ℕ) : Bool :=
  let a := 2 * j + 2003
  if a ≤ 2501 then checkFixedKSign a true 4 2 [] && checkFixedKSign a false 4 2 [] else true

private lemma k4_2003_2501_ok : allTree checkK4_2003_2501 8 0 = true := by decide

/-- Complete unbounded `C.K = 4` empty across `[3..2,501]` (`2,500` sign-cases). -/
theorem unbounded_four_odd_step_3_to_2501_complete :
    ∀ a : ℕ, 3 ≤ a → a ≤ 2501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 4 → False := by
  have hext : ∀ a : ℕ, 2003 ≤ a → a ≤ 2501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 4 → False := by
    have hpow : (2501 : ℕ) ^ 4 < (2 ^ 256) ^ 2 := by
      calc (2501 : ℕ) ^ 4 < (2 ^ 12) ^ 4 := Nat.pow_lt_pow_left (by decide) (by decide)
        _ = 2 ^ 48 := by rw [← pow_mul]
        _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by decide)
        _ ≤ (2 ^ 256) ^ 2 := Nat.le_self_pow (by decide) _
    apply empty_fixedK_of_range 2003 2501 4 2 (by decide) hpow (by decide) (by decide)
    intro a ha_lo ha_hi _
    let j := (a - 2003) / 2
    have hj : j < 2 ^ 8 := by omega
    have ha_eq : 2 * j + 2003 = a := by omega
    have hp := allTree_sound checkK4_2003_2501 8 0 k4_2003_2501_ok j hj
    rw [zero_add] at hp; dsimp [checkK4_2003_2501] at hp; rw [ha_eq] at hp; simpa [ha_hi] using hp
  intro a ha3 ha2501 ha_odd b hb c
  by_cases ha2001 : a ≤ 2001
  · exact UnboundedFourToEightCyclesAndTwoHundredToThreeFiftyZeroPNT.unbounded_four_odd_step_3_to_2001_complete
      a ha3 ha2001 ha_odd b hb (toFourEightC c)
  · exact hext a (by omega) ha2501 ha_odd b hb c


def checkK8_3_2501 (j : ℕ) : Bool :=
  let a := 2 * j + 3
  if a ≤ 2501 then checkFixedKSign a true 8 9 [] && checkFixedKSign a false 8 9 [] else true

private lemma k8_ext_c0 : allTree checkK8_3_2501 8 0 = true := by decide
private lemma k8_ext_c1 : allTree checkK8_3_2501 8 256 = true := by decide
private lemma k8_ext_c2 : allTree checkK8_3_2501 8 512 = true := by decide
private lemma k8_ext_c3 : allTree checkK8_3_2501 8 768 = true := by decide
private lemma k8_ext_c4 : allTree checkK8_3_2501 8 1024 = true := by decide
private lemma k8_ext_c5 : allTree checkK8_3_2501 8 1280 = true := by decide
private lemma k8_ext_tail : allTree checkK8_3_2501 9 1536 = true := by decide

private lemma k8_ext_all_ok : allTree checkK8_3_2501 11 0 = true := by
  have g0 := allTree_succ_intro k8_ext_c0 k8_ext_c1
  have g1 := allTree_succ_intro k8_ext_c2 k8_ext_c3
  have g2 := allTree_succ_intro k8_ext_c4 k8_ext_c5
  exact allTree_succ_intro (allTree_succ_intro g0 g1) (allTree_succ_intro g2 k8_ext_tail)

/-- **§1a Complete Unbounded `C.K = 8` Across `[3..2,501]` (`2,500` Sign-Cases, ZERO PNT)**:
Across ALL `1,250` odd moduli `3 ≤ a ≤ 2,501` and BOTH signs `b ∈ {±1}`, ZERO primitive `8`-cycles exist! -/
theorem unbounded_eight_odd_step_3_to_2501_complete :
    ∀ a : ℕ, 3 ≤ a → a ≤ 2501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 8 → False := by
  have hpow : (2501 : ℕ) ^ 8 < (2 ^ 256) ^ 2 := by
    calc (2501 : ℕ) ^ 8 < (2 ^ 12) ^ 8 := Nat.pow_lt_pow_left (by decide) (by decide)
      _ = 2 ^ 96 := by rw [← pow_mul]
      _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by decide)
      _ ≤ (2 ^ 256) ^ 2 := Nat.le_self_pow (by decide) _
  apply empty_fixedK_of_range 3 2501 8 9 (by decide) hpow (by decide) (by decide)
  intro a ha3 ha2501 _
  let j := (a - 3) / 2
  have hj : j < 2 ^ 11 := by omega
  have ha_eq : 2 * j + 3 = a := by omega
  have hp := allTree_sound checkK8_3_2501 11 0 k8_ext_all_ok j hj
  rw [zero_add] at hp; dsimp [checkK8_3_2501] at hp; rw [ha_eq] at hp; simpa [ha2501] using hp

/-- Complete `AxbMCycle a b m` (`C.K = 8`) characterization across `[3..2,501]` (`2,500` Sign-Cases). -/
theorem unbounded_eight_odd_step_axbMCycle_3_to_2501 :
    (∀ a, 3 ≤ a → a ≤ 2501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 8 →
      (∀ t, 0 < t → t < C.S → compIterPM a b t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) →
      False) ∧
    (∀ a, 3 ≤ a → a ≤ 2501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 8 →
      C.t ⟨0, C.hm⟩ = 1 ∨
      (a = 3 ∧ b = -1 ∧ (C.t ⟨0, C.hm⟩ = 5 ∨ C.t ⟨0, C.hm⟩ = 7)) ∨
      (a = 5 ∧ b = 1 ∧ (C.t ⟨0, C.hm⟩ = 1 ∨ C.t ⟨0, C.hm⟩ = 3)) ∨
      (a = 181 ∧ b = 1 ∧
        (C.t ⟨0, C.hm⟩ = 27 ∨ C.t ⟨0, C.hm⟩ = 611 ∨ C.t ⟨0, C.hm⟩ = 35 ∨ C.t ⟨0, C.hm⟩ = 99))) := by
  refine ⟨?_, ?_⟩
  · intro a ha3 ha2501 ha_odd b hb m C hK hmin
    obtain ⟨c, _⟩ := axbMCycle_to_syrOddCycleAny_of_minPeriod ha3 ha_odd hb C hmin
    rw [hK] at c
    exact unbounded_eight_odd_step_3_to_2501_complete a ha3 ha2501 ha_odd b hb c
  · intro a ha3 ha2501 ha_odd b hb m C hK
    obtain ⟨K_min, _, _, _, hK_eq, hdvd, _, c, hc0⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit ha3 ha_odd hb C
    rw [hK] at hK_eq hdvd
    have hK_le : K_min ≤ 8 := Nat.le_of_dvd (by decide) hdvd
    have hK_cases : K_min = 1 ∨ K_min = 2 ∨ K_min = 4 ∨ K_min = 8 := by
      interval_cases K_min <;> (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl)) | omega)
    rcases hK_cases with rfl | rfl | rfl | rfl
    · left; rw [← hc0]; exact (syrOddCycleAny_k1_min_one ha3 hb c).1
    · right
      rcases unbounded_k2_3_to_2501_complete a ha3 ha2501 ha_odd b hb c with
        ⟨rfl, rfl, i₀, h5, h7⟩ | ⟨rfl, rfl, i₀, h1, h3⟩ | ⟨rfl, rfl, ⟨i₀, h27, h611⟩ | ⟨i₀, h35, h99⟩⟩
      · left; refine ⟨rfl, rfl, ?_⟩; rw [← hc0]; exact k2_pair_local c.hk i₀ h5 h7
      · right; left; refine ⟨rfl, rfl, ?_⟩; rw [← hc0]; exact k2_pair_local c.hk i₀ h1 h3
      · right; right; refine ⟨rfl, rfl, ?_⟩
        rcases k2_pair_local c.hk i₀ h27 h611 with h | h <;> rw [← hc0] <;>
          [exact Or.inl h; exact Or.inr (Or.inl h)]
      · right; right; refine ⟨rfl, rfl, ?_⟩
        rcases k2_pair_local c.hk i₀ h35 h99 with h | h <;> rw [← hc0] <;>
          [exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h))]
    · exact False.elim (unbounded_four_odd_step_3_to_2501_complete a ha3 ha2501 ha_odd b hb c)
    · exact False.elim (unbounded_eight_odd_step_3_to_2501_complete a ha3 ha2501 ha_odd b hb c)


def checkK3_503_1501 (j : ℕ) : Bool :=
  let a := 2 * j + 503
  if a ≤ 1501 then checkFixedKSign a true 3 4 [] && checkFixedKSign a false 3 4 [] else true

private lemma k3_503_1501_c0 : allTree checkK3_503_1501 8 0 = true := by decide
private lemma k3_503_1501_c1 : allTree checkK3_503_1501 8 256 = true := by decide

/-- Complete unbounded `C.K = 3` census across `[3..1,501]` (`1,500` sign-cases). -/
theorem unbounded_k3_3_to_1501_complete :
    ∀ a : ℕ, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ c : SyrOddCycleAny a b 3,
        a = 5 ∧ b = 1 ∧
        ((∃ i₀, c.x i₀ = 13 ∧ c.x (nextIdx c.hk i₀) = 33 ∧
            c.x (nextIdx c.hk (nextIdx c.hk i₀)) = 83) ∨
         (∃ i₀, c.x i₀ = 17 ∧ c.x (nextIdx c.hk i₀) = 43 ∧
            c.x (nextIdx c.hk (nextIdx c.hk i₀)) = 27)) := by
  have hext : ∀ a : ℕ, 503 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 3 → False := by
    have hpow : (1501 : ℕ) ^ 3 < (2 ^ 256) ^ 2 := by
      calc (1501 : ℕ) ^ 3 < (2 ^ 11) ^ 3 := Nat.pow_lt_pow_left (by decide) (by decide)
        _ = 2 ^ 33 := by rw [← pow_mul]
        _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by decide)
        _ ≤ (2 ^ 256) ^ 2 := Nat.le_self_pow (by decide) _
    have hall : allTree checkK3_503_1501 9 0 = true := allTree_succ_intro k3_503_1501_c0 k3_503_1501_c1
    apply empty_fixedK_of_range 503 1501 3 4 (by decide) hpow (by decide) (by decide)
    intro a ha_lo ha_hi _
    let j := (a - 503) / 2
    have hj : j < 2 ^ 9 := by omega
    have ha_eq : 2 * j + 503 = a := by omega
    have hp := allTree_sound checkK3_503_1501 9 0 hall j hj
    rw [zero_add] at hp; dsimp [checkK3_503_1501] at hp; rw [ha_eq] at hp; simpa [ha_hi] using hp
  intro a ha3 ha1501 ha_odd b hb c
  by_cases ha501 : a ≤ 501
  · exact UnboundedFourToEightCyclesAndTwoHundredToThreeFiftyZeroPNT.unbounded_k3_3_to_501_complete
      a ha3 ha501 ha_odd b hb (toFourEightC c)
  · exact False.elim (hext a (by omega) ha1501 ha_odd b hb c)

def checkK9_3_1501 (j : ℕ) : Bool :=
  let a := 2 * j + 3
  if a ≤ 1501 then checkFixedKSign a true 9 7 [] && checkFixedKSign a false 9 7 [] else true

private lemma k9_ext_c0 : allTree checkK9_3_1501 8 0 = true := by decide
private lemma k9_ext_c1 : allTree checkK9_3_1501 8 256 = true := by decide
private lemma k9_ext_c2 : allTree checkK9_3_1501 8 512 = true := by decide
private lemma k9_ext_tail : allTree checkK9_3_1501 8 768 = true := by decide

/-- **§1b Complete Unbounded `C.K = 9` Across `[3..1,501]` (`1,500` Sign-Cases, ZERO PNT)**:
Across ALL `750` odd moduli `3 ≤ a ≤ 1,501` and BOTH signs `b ∈ {±1}`, ZERO primitive `9`-cycles exist! -/
theorem unbounded_nine_odd_step_3_to_1501_complete :
    ∀ a : ℕ, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 9 → False := by
  have hpow : (1501 : ℕ) ^ 9 < (2 ^ 256) ^ 2 := by
    calc (1501 : ℕ) ^ 9 < (2 ^ 11) ^ 9 := Nat.pow_lt_pow_left (by decide) (by decide)
      _ = 2 ^ 99 := by rw [← pow_mul]
      _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by decide)
      _ ≤ (2 ^ 256) ^ 2 := Nat.le_self_pow (by decide) _
  have hall : allTree checkK9_3_1501 10 0 = true :=
    allTree_succ_intro (allTree_succ_intro k9_ext_c0 k9_ext_c1) (allTree_succ_intro k9_ext_c2 k9_ext_tail)
  apply empty_fixedK_of_range 3 1501 9 7 (by decide) hpow (by decide) (by decide)
  intro a ha3 ha1501 _
  let j := (a - 3) / 2
  have hj : j < 2 ^ 10 := by omega
  have ha_eq : 2 * j + 3 = a := by omega
  have hp := allTree_sound checkK9_3_1501 10 0 hall j hj
  rw [zero_add] at hp; dsimp [checkK9_3_1501] at hp; rw [ha_eq] at hp; simpa [ha1501] using hp

/-- Complete `AxbMCycle a b m` (`C.K = 9`) characterization across `[3..1,501]` (`1,500` Sign-Cases). -/
theorem unbounded_nine_odd_step_axbMCycle_3_to_1501 :
    (∀ a, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 9 →
      (∀ t, 0 < t → t < C.S → compIterPM a b t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) →
      False) ∧
    (∀ a, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 9 →
      C.t ⟨0, C.hm⟩ = 1 ∨ (a = 5 ∧ b = 1 ∧ C.t ⟨0, C.hm⟩ ∈ [1, 3, 13, 33, 83, 17, 43, 27])) := by
  refine ⟨?_, ?_⟩
  · intro a ha3 ha1501 ha_odd b hb m C hK hmin
    obtain ⟨c, _⟩ := axbMCycle_to_syrOddCycleAny_of_minPeriod ha3 ha_odd hb C hmin
    rw [hK] at c
    exact unbounded_nine_odd_step_3_to_1501_complete a ha3 ha1501 ha_odd b hb c
  · intro a ha3 ha1501 ha_odd b hb m C hK
    obtain ⟨K_min, _, _, _, hK_eq, hdvd, _, c, hc0⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit ha3 ha_odd hb C
    rw [hK] at hK_eq hdvd
    have hK_le : K_min ≤ 9 := Nat.le_of_dvd (by decide) hdvd
    have hK_cases : K_min = 1 ∨ K_min = 3 ∨ K_min = 9 := by
      interval_cases K_min <;> (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | omega)
    rcases hK_cases with rfl | rfl | rfl
    · left; rw [← hc0]; exact (syrOddCycleAny_k1_min_one ha3 hb c).1
    · right
      obtain ⟨rfl, rfl, htri⟩ := unbounded_k3_3_to_1501_complete a ha3 ha1501 ha_odd b hb c
      refine ⟨rfl, rfl, ?_⟩; rw [← hc0]
      rcases htri with ⟨i₀, h1, h2, h3⟩ | ⟨i₀, h1, h2, h3⟩ <;>
        [exact k3_mem_local c.hk i₀ h1 h2 h3; exact k3_mem_local2 c.hk i₀ h1 h2 h3]
    · exact False.elim (unbounded_nine_odd_step_3_to_1501_complete a ha3 ha1501 ha_odd b hb c)


def checkK5_1003_1501 (j : ℕ) : Bool :=
  let a := 2 * j + 1003
  if a ≤ 1501 then checkFixedKSign a true 5 3 [] && checkFixedKSign a false 5 3 [] else true

private lemma k5_1003_1501_ok : allTree checkK5_1003_1501 8 0 = true := by decide

/-- Complete unbounded `C.K = 5` empty across `[3..1,501]` (`1,500` sign-cases). -/
theorem unbounded_five_odd_step_3_to_1501_complete :
    ∀ a : ℕ, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 5 → False := by
  have hext : ∀ a : ℕ, 1003 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 5 → False := by
    have hpow : (1501 : ℕ) ^ 5 < (2 ^ 256) ^ 2 := by
      calc (1501 : ℕ) ^ 5 < (2 ^ 11) ^ 5 := Nat.pow_lt_pow_left (by decide) (by decide)
        _ = 2 ^ 55 := by rw [← pow_mul]
        _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by decide)
        _ ≤ (2 ^ 256) ^ 2 := Nat.le_self_pow (by decide) _
    apply empty_fixedK_of_range 1003 1501 5 3 (by decide) hpow (by decide) (by decide)
    intro a ha_lo ha_hi _
    let j := (a - 1003) / 2
    have hj : j < 2 ^ 8 := by omega
    have ha_eq : 2 * j + 1003 = a := by omega
    have hp := allTree_sound checkK5_1003_1501 8 0 k5_1003_1501_ok j hj
    rw [zero_add] at hp; dsimp [checkK5_1003_1501] at hp; rw [ha_eq] at hp; simpa [ha_hi] using hp
  intro a ha3 ha1501 ha_odd b hb c
  by_cases ha1001 : a ≤ 1001
  · exact UnboundedFourToEightCyclesAndTwoHundredToThreeFiftyZeroPNT.unbounded_five_odd_step_3_to_1001_complete
      a ha3 ha1001 ha_odd b hb (toFourEightC c)
  · exact hext a (by omega) ha1501 ha_odd b hb c

def checkK10_3_1501 (j : ℕ) : Bool :=
  let a := 2 * j + 3
  if a ≤ 1501 then checkFixedKSign a true 10 8 [] && checkFixedKSign a false 10 8 [] else true

private lemma k10_ext_c0 : allTree checkK10_3_1501 8 0 = true := by decide
private lemma k10_ext_c1 : allTree checkK10_3_1501 8 256 = true := by decide
private lemma k10_ext_c2 : allTree checkK10_3_1501 8 512 = true := by decide
private lemma k10_ext_tail : allTree checkK10_3_1501 8 768 = true := by decide

/-- **§1c Complete Unbounded `C.K = 10` Across `[3..1,501]` (`1,500` Sign-Cases, ZERO PNT)**:
Across ALL `750` odd moduli `3 ≤ a ≤ 1,501` and BOTH signs `b ∈ {±1}`, ZERO primitive `10`-cycles exist! -/
theorem unbounded_ten_odd_step_3_to_1501_complete :
    ∀ a : ℕ, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 10 → False := by
  have hpow : (1501 : ℕ) ^ 10 < (2 ^ 256) ^ 2 := by
    calc (1501 : ℕ) ^ 10 < (2 ^ 11) ^ 10 := Nat.pow_lt_pow_left (by decide) (by decide)
      _ = 2 ^ 110 := by rw [← pow_mul]
      _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by decide)
      _ ≤ (2 ^ 256) ^ 2 := Nat.le_self_pow (by decide) _
  have hall : allTree checkK10_3_1501 10 0 = true :=
    allTree_succ_intro (allTree_succ_intro k10_ext_c0 k10_ext_c1) (allTree_succ_intro k10_ext_c2 k10_ext_tail)
  apply empty_fixedK_of_range 3 1501 10 8 (by decide) hpow (by decide) (by decide)
  intro a ha3 ha1501 _
  let j := (a - 3) / 2
  have hj : j < 2 ^ 10 := by omega
  have ha_eq : 2 * j + 3 = a := by omega
  have hp := allTree_sound checkK10_3_1501 10 0 hall j hj
  rw [zero_add] at hp; dsimp [checkK10_3_1501] at hp; rw [ha_eq] at hp; simpa [ha1501] using hp

/-- Complete `AxbMCycle a b m` (`C.K = 10`) characterization across `[3..1,501]` (`1,500` Sign-Cases). -/
theorem unbounded_ten_odd_step_axbMCycle_3_to_1501 :
    (∀ a, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 10 →
      (∀ t, 0 < t → t < C.S → compIterPM a b t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) →
      False) ∧
    (∀ a, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 10 →
      C.t ⟨0, C.hm⟩ = 1 ∨
      (a = 3 ∧ b = -1 ∧ (C.t ⟨0, C.hm⟩ = 5 ∨ C.t ⟨0, C.hm⟩ = 7)) ∨
      (a = 5 ∧ b = 1 ∧ (C.t ⟨0, C.hm⟩ = 1 ∨ C.t ⟨0, C.hm⟩ = 3)) ∨
      (a = 181 ∧ b = 1 ∧
        (C.t ⟨0, C.hm⟩ = 27 ∨ C.t ⟨0, C.hm⟩ = 611 ∨ C.t ⟨0, C.hm⟩ = 35 ∨ C.t ⟨0, C.hm⟩ = 99))) := by
  refine ⟨?_, ?_⟩
  · intro a ha3 ha1501 ha_odd b hb m C hK hmin
    obtain ⟨c, _⟩ := axbMCycle_to_syrOddCycleAny_of_minPeriod ha3 ha_odd hb C hmin
    rw [hK] at c
    exact unbounded_ten_odd_step_3_to_1501_complete a ha3 ha1501 ha_odd b hb c
  · intro a ha3 ha1501 ha_odd b hb m C hK
    obtain ⟨K_min, _, _, _, hK_eq, hdvd, _, c, hc0⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit ha3 ha_odd hb C
    rw [hK] at hK_eq hdvd
    have hK_le : K_min ≤ 10 := Nat.le_of_dvd (by decide) hdvd
    have hK_cases : K_min = 1 ∨ K_min = 2 ∨ K_min = 5 ∨ K_min = 10 := by
      interval_cases K_min <;> (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl)) | omega)
    rcases hK_cases with rfl | rfl | rfl | rfl
    · left; rw [← hc0]; exact (syrOddCycleAny_k1_min_one ha3 hb c).1
    · right
      rcases UnboundedFourToEightCyclesAndTwoHundredToThreeFiftyZeroPNT.unbounded_k2_3_to_2001_complete
          a ha3 (by omega) ha_odd b hb (toFourEightC c) with
        ⟨rfl, rfl, i₀, h5, h7⟩ | ⟨rfl, rfl, i₀, h1, h3⟩ | ⟨rfl, rfl, ⟨i₀, h27, h611⟩ | ⟨i₀, h35, h99⟩⟩
      · left; refine ⟨rfl, rfl, ?_⟩
        have hfin : c.x ⟨0, c.hk⟩ = 5 ∨ c.x ⟨0, c.hk⟩ = 7 := k2_pair_local c.hk i₀ h5 h7
        rw [← hc0]; exact hfin
      · right; left; refine ⟨rfl, rfl, ?_⟩
        have hfin : c.x ⟨0, c.hk⟩ = 1 ∨ c.x ⟨0, c.hk⟩ = 3 := k2_pair_local c.hk i₀ h1 h3
        rw [← hc0]; exact hfin
      · right; right; refine ⟨rfl, rfl, ?_⟩
        have hfin : c.x ⟨0, c.hk⟩ = 27 ∨ c.x ⟨0, c.hk⟩ = 611 := k2_pair_local c.hk i₀ h27 h611
        rcases hfin with h | h <;> rw [← hc0] <;> [exact Or.inl h; exact Or.inr (Or.inl h)]
      · right; right; refine ⟨rfl, rfl, ?_⟩
        have hfin : c.x ⟨0, c.hk⟩ = 35 ∨ c.x ⟨0, c.hk⟩ = 99 := k2_pair_local c.hk i₀ h35 h99
        rcases hfin with h | h <;> rw [← hc0] <;> [exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h))]
    · exact False.elim (unbounded_five_odd_step_3_to_1501_complete a ha3 ha1501 ha_odd b hb c)
    · exact False.elim (unbounded_ten_odd_step_3_to_1501_complete a ha3 ha1501 ha_odd b hb c)

end ExtendedK8To10Censuses


/-!
## §2. High-Base Direct-Return (`gcd(x, a) == 1`) Across `[31..59]x ± 1` (`1 ≤ C.K ≤ 250`)
-/

section HighBaseDirectReturnExtensions


private def mac_31p (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) ((1, 248, 1)) ((3, 238328, 2825))) (cond (Nat.ble r 6) ((3, 238328, 4689)) ((4, 1847042, 50755)))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) ((3, 238328, 8417)) ((5, 229033208, 9872121))) (cond (Nat.ble r 14) ((3, 238328, 12137)) ((4, 1847042, 108477))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) ((1, 496, 33)) ((3, 476656, 35441))) (cond (Nat.ble r 22) ((3, 476656, 39169)) ((4, 1847042, 166195)))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) ((1, 992, 97)) ((3, 953312, 100673))) (cond (Nat.ble r 30) ((1, 1984, 225)) ((2, 1922, 233)))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) ((0, 256, 33)) ((2, 61504, 8417))) (cond (Nat.ble r 38) ((2, 30752, 4449)) ((3, 59582, 9085)))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) ((2, 15376, 2465)) ((4, 14776336, 2483953))) (cond (Nat.ble r 46) ((2, 15376, 2705)) ((3, 59582, 10947))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) ((2, 7688, 1473)) ((4, 7388168, 1472857))) (cond (Nat.ble r 54) ((4, 7388168, 1530641)) ((5, 57258302, 12309333)))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) ((2, 7688, 1713)) ((4, 7388168, 1703737))) (cond (Nat.ble r 62) ((2, 7688, 1833)) ((3, 59582, 14671))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) ((2, 3844, 977)) ((4, 3694084, 967309))) (cond (Nat.ble r 70) ((4, 3694084, 996201)) ((5, 57258302, 15887981)))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) ((4, 3694084, 1053985)) ((6, 3550014724, 1040521557))) (cond (Nat.ble r 78) ((4, 3694084, 1111645)) ((5, 57258302, 17677363))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) ((2, 3844, 1217)) ((4, 3694084, 1198189))) (cond (Nat.ble r 86) ((4, 3694084, 1227081)) ((5, 57258302, 19466621)))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) ((2, 3844, 1337)) ((4, 3694084, 1313629))) (cond (Nat.ble r 94) ((2, 3844, 1397)) ((3, 59582, 22119)))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) ((2, 1922, 729)) ((4, 1847042, 714535))) (cond (Nat.ble r 102) ((4, 1847042, 728981)) ((3, 119164, 47961)))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) ((4, 1847042, 757873)) ((6, 1775007362, 742136699))) (cond (Nat.ble r 110) ((4, 1847042, 786703)) ((3, 119164, 51685))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) ((4, 1847042, 815657)) ((6, 1775007362, 797605743))) (cond (Nat.ble r 118) ((6, 1775007362, 811488349)) ((5, 114516604, 53247817)))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) ((4, 1847042, 873317)) ((6, 1775007362, 853074663))) (cond (Nat.ble r 126) ((4, 1847042, 902147)) ((3, 119164, 59133)))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) ((2, 1922, 969)) ((4, 1847042, 945415))) (cond (Nat.ble r 134) ((4, 1847042, 959861)) ((3, 238328, 125713)))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) ((4, 1847042, 988753)) ((6, 1775007362, 964012619))) (cond (Nat.ble r 142) ((4, 1847042, 1017583)) ((3, 238328, 133161))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) ((2, 1922, 1089)) ((4, 1847042, 1060855))) (cond (Nat.ble r 150) ((4, 1847042, 1075301)) ((3, 476656, 281217)))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) ((2, 1922, 1149)) ((4, 1847042, 1118575))) (cond (Nat.ble r 158) ((2, 1922, 1179)) ((1, 3968, 2465)))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) ((1, 62, 39)) ((3, 59582, 37945))) (cond (Nat.ble r 166) ((3, 59582, 38411)) ((2, 30752, 20065)))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) ((3, 59582, 39343)) ((5, 57258302, 38254469))) (cond (Nat.ble r 174) ((3, 59582, 40273)) ((2, 15376, 10513))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) ((3, 59582, 41207)) ((5, 57258302, 40043793))) (cond (Nat.ble r 182) ((5, 57258302, 40491619)) ((4, 7388168, 5282385)))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) ((3, 59582, 43067)) ((5, 57258302, 41833113))) (cond (Nat.ble r 190) ((3, 59582, 43997)) ((2, 7688, 5737))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) ((3, 59582, 44935)) ((5, 57258302, 43622441))) (cond (Nat.ble r 198) ((5, 57258302, 44070267)) ((4, 3694084, 2872073)))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) ((5, 57258302, 44965919)) ((7, 55025228222, 43640698245))) (cond (Nat.ble r 206) ((5, 57258302, 45859649)) ((4, 3694084, 2987517))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) ((3, 59582, 48655)) ((5, 57258302, 47201081))) (cond (Nat.ble r 214) ((5, 57258302, 47648907)) ((4, 3694084, 3102953)))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) ((3, 59582, 50515)) ((5, 57258302, 48990401))) (cond (Nat.ble r 222) ((3, 59582, 51445)) ((2, 3844, 3349)))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) ((1, 124, 109)) ((3, 119164, 105681))) (cond (Nat.ble r 230) ((3, 119164, 106613)) ((4, 1847042, 1666917)))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) ((3, 119164, 108477)) ((5, 114516604, 105138089))) (cond (Nat.ble r 238) ((3, 119164, 110337)) ((4, 1847042, 1724639))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) ((3, 119164, 112205)) ((5, 114516604, 108716737))) (cond (Nat.ble r 246) ((5, 114516604, 109612389)) ((6, 1775007362, 1712844845)))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) ((3, 119164, 115925)) ((5, 114516604, 112295377))) (cond (Nat.ble r 254) ((3, 119164, 117785)) ((4, 1847042, 1840083))))))))
private lemma check_mac_31p : checkMacTable 31 true mac_31p = true := by decide
private lemma hpow_31p : fastPowR 31 10 250 < (((2 ^ 256) ^ 2) ^ 2) ^ 2 := by decide


private def ksB_31p_big : List (ℕ × ℕ) := [(131, 21517), (153, 894), (175, 521)]
private lemma ksB_31p_big_sort : strictSorted (ksB_31p_big.map Prod.fst) = true := by decide
private lemma ksB_31p_big_ok : ksB_31p_big.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 9 * 2 ^ 5)) &&
    checkBmin2048 31 true kb.2 kb.1) = true := by decide

private def chk_31p_big (j : ℕ) : Bool := checkDRChunk 31 true mac_31p ksB_31p_big 16 5 (j * 2 ^ 5)
private lemma dr_31p_big_c_0 : allTree chk_31p_big 0 0 = true := by decide
private lemma dr_31p_big_c_1 : allTree chk_31p_big 0 1 = true := by decide
private lemma dr_31p_big_c_2 : allTree chk_31p_big 0 2 = true := by decide
private lemma dr_31p_big_c_3 : allTree chk_31p_big 0 3 = true := by decide
private lemma dr_31p_big_c_4 : allTree chk_31p_big 0 4 = true := by decide
private lemma dr_31p_big_c_5 : allTree chk_31p_big 0 5 = true := by decide
private lemma dr_31p_big_c_6 : allTree chk_31p_big 0 6 = true := by decide
private lemma dr_31p_big_c_7 : allTree chk_31p_big 0 7 = true := by decide
private lemma dr_31p_big_c_8 : allTree chk_31p_big 0 8 = true := by decide
private lemma dr_31p_big_c_9 : allTree chk_31p_big 0 9 = true := by decide
private lemma dr_31p_big_c_10 : allTree chk_31p_big 0 10 = true := by decide
private lemma dr_31p_big_c_11 : allTree chk_31p_big 0 11 = true := by decide
private lemma dr_31p_big_c_12 : allTree chk_31p_big 0 12 = true := by decide
private lemma dr_31p_big_c_13 : allTree chk_31p_big 0 13 = true := by decide
private lemma dr_31p_big_c_14 : allTree chk_31p_big 0 14 = true := by decide
private lemma dr_31p_big_c_15 : allTree chk_31p_big 0 15 = true := by decide
private lemma dr_31p_big_c_16 : allTree chk_31p_big 0 16 = true := by decide
private lemma dr_31p_big_c_17 : allTree chk_31p_big 0 17 = true := by decide
private lemma dr_31p_big_c_18 : allTree chk_31p_big 0 18 = true := by decide
private lemma dr_31p_big_c_19 : allTree chk_31p_big 0 19 = true := by decide
private lemma dr_31p_big_c_20 : allTree chk_31p_big 0 20 = true := by decide
private lemma dr_31p_big_c_21 : allTree chk_31p_big 0 21 = true := by decide
private lemma dr_31p_big_c_22 : allTree chk_31p_big 0 22 = true := by decide
private lemma dr_31p_big_c_23 : allTree chk_31p_big 0 23 = true := by decide
private lemma dr_31p_big_c_24 : allTree chk_31p_big 0 24 = true := by decide
private lemma dr_31p_big_c_25 : allTree chk_31p_big 0 25 = true := by decide
private lemma dr_31p_big_c_26 : allTree chk_31p_big 0 26 = true := by decide
private lemma dr_31p_big_c_27 : allTree chk_31p_big 0 27 = true := by decide
private lemma dr_31p_big_c_28 : allTree chk_31p_big 0 28 = true := by decide
private lemma dr_31p_big_c_29 : allTree chk_31p_big 0 29 = true := by decide
private lemma dr_31p_big_c_30 : allTree chk_31p_big 0 30 = true := by decide
private lemma dr_31p_big_c_31 : allTree chk_31p_big 0 31 = true := by decide
private lemma dr_31p_big_c_32 : allTree chk_31p_big 0 32 = true := by decide
private lemma dr_31p_big_c_33 : allTree chk_31p_big 0 33 = true := by decide
private lemma dr_31p_big_c_34 : allTree chk_31p_big 0 34 = true := by decide
private lemma dr_31p_big_c_35 : allTree chk_31p_big 0 35 = true := by decide
private lemma dr_31p_big_c_36 : allTree chk_31p_big 0 36 = true := by decide
private lemma dr_31p_big_c_37 : allTree chk_31p_big 0 37 = true := by decide
private lemma dr_31p_big_c_38 : allTree chk_31p_big 0 38 = true := by decide
private lemma dr_31p_big_c_39 : allTree chk_31p_big 0 39 = true := by decide
private lemma dr_31p_big_c_40 : allTree chk_31p_big 0 40 = true := by decide
private lemma dr_31p_big_c_41 : allTree chk_31p_big 0 41 = true := by decide
private lemma dr_31p_big_c_42 : allTree chk_31p_big 0 42 = true := by decide
private lemma dr_31p_big_c_43 : allTree chk_31p_big 0 43 = true := by decide
private lemma dr_31p_big_c_44 : allTree chk_31p_big 0 44 = true := by decide
private lemma dr_31p_big_c_45 : allTree chk_31p_big 0 45 = true := by decide
private lemma dr_31p_big_c_46 : allTree chk_31p_big 0 46 = true := by decide
private lemma dr_31p_big_c_47 : allTree chk_31p_big 0 47 = true := by decide
private lemma dr_31p_big_c_48 : allTree chk_31p_big 0 48 = true := by decide
private lemma dr_31p_big_c_49 : allTree chk_31p_big 0 49 = true := by decide
private lemma dr_31p_big_c_50 : allTree chk_31p_big 0 50 = true := by decide
private lemma dr_31p_big_c_51 : allTree chk_31p_big 0 51 = true := by decide
private lemma dr_31p_big_c_52 : allTree chk_31p_big 0 52 = true := by decide
private lemma dr_31p_big_c_53 : allTree chk_31p_big 0 53 = true := by decide
private lemma dr_31p_big_c_54 : allTree chk_31p_big 0 54 = true := by decide
private lemma dr_31p_big_c_55 : allTree chk_31p_big 0 55 = true := by decide
private lemma dr_31p_big_c_56 : allTree chk_31p_big 0 56 = true := by decide
private lemma dr_31p_big_c_57 : allTree chk_31p_big 0 57 = true := by decide
private lemma dr_31p_big_c_58 : allTree chk_31p_big 0 58 = true := by decide
private lemma dr_31p_big_c_59 : allTree chk_31p_big 0 59 = true := by decide
private lemma dr_31p_big_c_60 : allTree chk_31p_big 0 60 = true := by decide
private lemma dr_31p_big_c_61 : allTree chk_31p_big 0 61 = true := by decide
private lemma dr_31p_big_c_62 : allTree chk_31p_big 0 62 = true := by decide
private lemma dr_31p_big_c_63 : allTree chk_31p_big 0 63 = true := by decide
private lemma dr_31p_big_c_64 : allTree chk_31p_big 0 64 = true := by decide
private lemma dr_31p_big_c_65 : allTree chk_31p_big 0 65 = true := by decide
private lemma dr_31p_big_c_66 : allTree chk_31p_big 0 66 = true := by decide
private lemma dr_31p_big_c_67 : allTree chk_31p_big 0 67 = true := by decide
private lemma dr_31p_big_c_68 : allTree chk_31p_big 0 68 = true := by decide
private lemma dr_31p_big_c_69 : allTree chk_31p_big 0 69 = true := by decide
private lemma dr_31p_big_c_70 : allTree chk_31p_big 0 70 = true := by decide
private lemma dr_31p_big_c_71 : allTree chk_31p_big 0 71 = true := by decide
private lemma dr_31p_big_c_72 : allTree chk_31p_big 0 72 = true := by decide
private lemma dr_31p_big_c_73 : allTree chk_31p_big 0 73 = true := by decide
private lemma dr_31p_big_c_74 : allTree chk_31p_big 0 74 = true := by decide
private lemma dr_31p_big_c_75 : allTree chk_31p_big 0 75 = true := by decide
private lemma dr_31p_big_c_76 : allTree chk_31p_big 0 76 = true := by decide
private lemma dr_31p_big_c_77 : allTree chk_31p_big 0 77 = true := by decide
private lemma dr_31p_big_c_78 : allTree chk_31p_big 0 78 = true := by decide
private lemma dr_31p_big_c_79 : allTree chk_31p_big 0 79 = true := by decide
private lemma dr_31p_big_c_80 : allTree chk_31p_big 0 80 = true := by decide
private lemma dr_31p_big_c_81 : allTree chk_31p_big 0 81 = true := by decide
private lemma dr_31p_big_c_82 : allTree chk_31p_big 0 82 = true := by decide
private lemma dr_31p_big_c_83 : allTree chk_31p_big 0 83 = true := by decide
private lemma dr_31p_big_c_84 : allTree chk_31p_big 0 84 = true := by decide
private lemma dr_31p_big_c_85 : allTree chk_31p_big 0 85 = true := by decide
private lemma dr_31p_big_c_86 : allTree chk_31p_big 0 86 = true := by decide
private lemma dr_31p_big_c_87 : allTree chk_31p_big 0 87 = true := by decide
private lemma dr_31p_big_c_88 : allTree chk_31p_big 0 88 = true := by decide
private lemma dr_31p_big_c_89 : allTree chk_31p_big 0 89 = true := by decide
private lemma dr_31p_big_c_90 : allTree chk_31p_big 0 90 = true := by decide
private lemma dr_31p_big_c_91 : allTree chk_31p_big 0 91 = true := by decide
private lemma dr_31p_big_c_92 : allTree chk_31p_big 0 92 = true := by decide
private lemma dr_31p_big_c_93 : allTree chk_31p_big 0 93 = true := by decide
private lemma dr_31p_big_c_94 : allTree chk_31p_big 0 94 = true := by decide
private lemma dr_31p_big_c_95 : allTree chk_31p_big 0 95 = true := by decide
private lemma dr_31p_big_c_96 : allTree chk_31p_big 0 96 = true := by decide
private lemma dr_31p_big_c_97 : allTree chk_31p_big 0 97 = true := by decide
private lemma dr_31p_big_c_98 : allTree chk_31p_big 0 98 = true := by decide
private lemma dr_31p_big_c_99 : allTree chk_31p_big 0 99 = true := by decide
private lemma dr_31p_big_c_100 : allTree chk_31p_big 0 100 = true := by decide
private lemma dr_31p_big_c_101 : allTree chk_31p_big 0 101 = true := by decide
private lemma dr_31p_big_c_102 : allTree chk_31p_big 0 102 = true := by decide
private lemma dr_31p_big_c_103 : allTree chk_31p_big 0 103 = true := by decide
private lemma dr_31p_big_c_104 : allTree chk_31p_big 0 104 = true := by decide
private lemma dr_31p_big_c_105 : allTree chk_31p_big 0 105 = true := by decide
private lemma dr_31p_big_c_106 : allTree chk_31p_big 0 106 = true := by decide
private lemma dr_31p_big_c_107 : allTree chk_31p_big 0 107 = true := by decide
private lemma dr_31p_big_c_108 : allTree chk_31p_big 0 108 = true := by decide
private lemma dr_31p_big_c_109 : allTree chk_31p_big 0 109 = true := by decide
private lemma dr_31p_big_c_110 : allTree chk_31p_big 0 110 = true := by decide
private lemma dr_31p_big_c_111 : allTree chk_31p_big 0 111 = true := by decide
private lemma dr_31p_big_c_112 : allTree chk_31p_big 0 112 = true := by decide
private lemma dr_31p_big_c_113 : allTree chk_31p_big 0 113 = true := by decide
private lemma dr_31p_big_c_114 : allTree chk_31p_big 0 114 = true := by decide
private lemma dr_31p_big_c_115 : allTree chk_31p_big 0 115 = true := by decide
private lemma dr_31p_big_c_116 : allTree chk_31p_big 0 116 = true := by decide
private lemma dr_31p_big_c_117 : allTree chk_31p_big 0 117 = true := by decide
private lemma dr_31p_big_c_118 : allTree chk_31p_big 0 118 = true := by decide
private lemma dr_31p_big_c_119 : allTree chk_31p_big 0 119 = true := by decide
private lemma dr_31p_big_c_120 : allTree chk_31p_big 0 120 = true := by decide
private lemma dr_31p_big_c_121 : allTree chk_31p_big 0 121 = true := by decide
private lemma dr_31p_big_c_122 : allTree chk_31p_big 0 122 = true := by decide
private lemma dr_31p_big_c_123 : allTree chk_31p_big 0 123 = true := by decide
private lemma dr_31p_big_c_124 : allTree chk_31p_big 0 124 = true := by decide
private lemma dr_31p_big_c_125 : allTree chk_31p_big 0 125 = true := by decide
private lemma dr_31p_big_c_126 : allTree chk_31p_big 0 126 = true := by decide
private lemma dr_31p_big_c_127 : allTree chk_31p_big 0 127 = true := by decide
private lemma dr_31p_big_c_128 : allTree chk_31p_big 0 128 = true := by decide
private lemma dr_31p_big_c_129 : allTree chk_31p_big 0 129 = true := by decide
private lemma dr_31p_big_c_130 : allTree chk_31p_big 0 130 = true := by decide
private lemma dr_31p_big_c_131 : allTree chk_31p_big 0 131 = true := by decide
private lemma dr_31p_big_c_132 : allTree chk_31p_big 0 132 = true := by decide
private lemma dr_31p_big_c_133 : allTree chk_31p_big 0 133 = true := by decide
private lemma dr_31p_big_c_134 : allTree chk_31p_big 0 134 = true := by decide
private lemma dr_31p_big_c_135 : allTree chk_31p_big 0 135 = true := by decide
private lemma dr_31p_big_c_136 : allTree chk_31p_big 0 136 = true := by decide
private lemma dr_31p_big_c_137 : allTree chk_31p_big 0 137 = true := by decide
private lemma dr_31p_big_c_138 : allTree chk_31p_big 0 138 = true := by decide
private lemma dr_31p_big_c_139 : allTree chk_31p_big 0 139 = true := by decide
private lemma dr_31p_big_c_140 : allTree chk_31p_big 0 140 = true := by decide
private lemma dr_31p_big_c_141 : allTree chk_31p_big 0 141 = true := by decide
private lemma dr_31p_big_c_142 : allTree chk_31p_big 0 142 = true := by decide
private lemma dr_31p_big_c_143 : allTree chk_31p_big 0 143 = true := by decide
private lemma dr_31p_big_c_144 : allTree chk_31p_big 0 144 = true := by decide
private lemma dr_31p_big_c_145 : allTree chk_31p_big 0 145 = true := by decide
private lemma dr_31p_big_c_146 : allTree chk_31p_big 0 146 = true := by decide
private lemma dr_31p_big_c_147 : allTree chk_31p_big 0 147 = true := by decide
private lemma dr_31p_big_c_148 : allTree chk_31p_big 0 148 = true := by decide
private lemma dr_31p_big_c_149 : allTree chk_31p_big 0 149 = true := by decide
private lemma dr_31p_big_c_150 : allTree chk_31p_big 0 150 = true := by decide
private lemma dr_31p_big_c_151 : allTree chk_31p_big 0 151 = true := by decide
private lemma dr_31p_big_c_152 : allTree chk_31p_big 0 152 = true := by decide
private lemma dr_31p_big_c_153 : allTree chk_31p_big 0 153 = true := by decide
private lemma dr_31p_big_c_154 : allTree chk_31p_big 0 154 = true := by decide
private lemma dr_31p_big_c_155 : allTree chk_31p_big 0 155 = true := by decide
private lemma dr_31p_big_c_156 : allTree chk_31p_big 0 156 = true := by decide
private lemma dr_31p_big_c_157 : allTree chk_31p_big 0 157 = true := by decide
private lemma dr_31p_big_c_158 : allTree chk_31p_big 0 158 = true := by decide
private lemma dr_31p_big_c_159 : allTree chk_31p_big 0 159 = true := by decide
private lemma dr_31p_big_c_160 : allTree chk_31p_big 0 160 = true := by decide
private lemma dr_31p_big_c_161 : allTree chk_31p_big 0 161 = true := by decide
private lemma dr_31p_big_c_162 : allTree chk_31p_big 0 162 = true := by decide
private lemma dr_31p_big_c_163 : allTree chk_31p_big 0 163 = true := by decide
private lemma dr_31p_big_c_164 : allTree chk_31p_big 0 164 = true := by decide
private lemma dr_31p_big_c_165 : allTree chk_31p_big 0 165 = true := by decide
private lemma dr_31p_big_c_166 : allTree chk_31p_big 0 166 = true := by decide
private lemma dr_31p_big_c_167 : allTree chk_31p_big 0 167 = true := by decide
private lemma dr_31p_big_c_168 : allTree chk_31p_big 0 168 = true := by decide
private lemma dr_31p_big_c_169 : allTree chk_31p_big 0 169 = true := by decide
private lemma dr_31p_big_c_170 : allTree chk_31p_big 0 170 = true := by decide
private lemma dr_31p_big_c_171 : allTree chk_31p_big 0 171 = true := by decide
private lemma dr_31p_big_c_172 : allTree chk_31p_big 0 172 = true := by decide
private lemma dr_31p_big_c_173 : allTree chk_31p_big 0 173 = true := by decide
private lemma dr_31p_big_c_174 : allTree chk_31p_big 0 174 = true := by decide
private lemma dr_31p_big_c_175 : allTree chk_31p_big 0 175 = true := by decide
private lemma dr_31p_big_c_176 : allTree chk_31p_big 0 176 = true := by decide
private lemma dr_31p_big_c_177 : allTree chk_31p_big 0 177 = true := by decide
private lemma dr_31p_big_c_178 : allTree chk_31p_big 0 178 = true := by decide
private lemma dr_31p_big_c_179 : allTree chk_31p_big 0 179 = true := by decide
private lemma dr_31p_big_c_180 : allTree chk_31p_big 0 180 = true := by decide
private lemma dr_31p_big_c_181 : allTree chk_31p_big 0 181 = true := by decide
private lemma dr_31p_big_c_182 : allTree chk_31p_big 0 182 = true := by decide
private lemma dr_31p_big_c_183 : allTree chk_31p_big 0 183 = true := by decide
private lemma dr_31p_big_c_184 : allTree chk_31p_big 0 184 = true := by decide
private lemma dr_31p_big_c_185 : allTree chk_31p_big 0 185 = true := by decide
private lemma dr_31p_big_c_186 : allTree chk_31p_big 0 186 = true := by decide
private lemma dr_31p_big_c_187 : allTree chk_31p_big 0 187 = true := by decide
private lemma dr_31p_big_c_188 : allTree chk_31p_big 0 188 = true := by decide
private lemma dr_31p_big_c_189 : allTree chk_31p_big 0 189 = true := by decide
private lemma dr_31p_big_c_190 : allTree chk_31p_big 0 190 = true := by decide
private lemma dr_31p_big_c_191 : allTree chk_31p_big 0 191 = true := by decide
private lemma dr_31p_big_c_192 : allTree chk_31p_big 0 192 = true := by decide
private lemma dr_31p_big_c_193 : allTree chk_31p_big 0 193 = true := by decide
private lemma dr_31p_big_c_194 : allTree chk_31p_big 0 194 = true := by decide
private lemma dr_31p_big_c_195 : allTree chk_31p_big 0 195 = true := by decide
private lemma dr_31p_big_c_196 : allTree chk_31p_big 0 196 = true := by decide
private lemma dr_31p_big_c_197 : allTree chk_31p_big 0 197 = true := by decide
private lemma dr_31p_big_c_198 : allTree chk_31p_big 0 198 = true := by decide
private lemma dr_31p_big_c_199 : allTree chk_31p_big 0 199 = true := by decide
private lemma dr_31p_big_c_200 : allTree chk_31p_big 0 200 = true := by decide
private lemma dr_31p_big_c_201 : allTree chk_31p_big 0 201 = true := by decide
private lemma dr_31p_big_c_202 : allTree chk_31p_big 0 202 = true := by decide
private lemma dr_31p_big_c_203 : allTree chk_31p_big 0 203 = true := by decide
private lemma dr_31p_big_c_204 : allTree chk_31p_big 0 204 = true := by decide
private lemma dr_31p_big_c_205 : allTree chk_31p_big 0 205 = true := by decide
private lemma dr_31p_big_c_206 : allTree chk_31p_big 0 206 = true := by decide
private lemma dr_31p_big_c_207 : allTree chk_31p_big 0 207 = true := by decide
private lemma dr_31p_big_c_208 : allTree chk_31p_big 0 208 = true := by decide
private lemma dr_31p_big_c_209 : allTree chk_31p_big 0 209 = true := by decide
private lemma dr_31p_big_c_210 : allTree chk_31p_big 0 210 = true := by decide
private lemma dr_31p_big_c_211 : allTree chk_31p_big 0 211 = true := by decide
private lemma dr_31p_big_c_212 : allTree chk_31p_big 0 212 = true := by decide
private lemma dr_31p_big_c_213 : allTree chk_31p_big 0 213 = true := by decide
private lemma dr_31p_big_c_214 : allTree chk_31p_big 0 214 = true := by decide
private lemma dr_31p_big_c_215 : allTree chk_31p_big 0 215 = true := by decide
private lemma dr_31p_big_c_216 : allTree chk_31p_big 0 216 = true := by decide
private lemma dr_31p_big_c_217 : allTree chk_31p_big 0 217 = true := by decide
private lemma dr_31p_big_c_218 : allTree chk_31p_big 0 218 = true := by decide
private lemma dr_31p_big_c_219 : allTree chk_31p_big 0 219 = true := by decide
private lemma dr_31p_big_c_220 : allTree chk_31p_big 0 220 = true := by decide
private lemma dr_31p_big_c_221 : allTree chk_31p_big 0 221 = true := by decide
private lemma dr_31p_big_c_222 : allTree chk_31p_big 0 222 = true := by decide
private lemma dr_31p_big_c_223 : allTree chk_31p_big 0 223 = true := by decide
private lemma dr_31p_big_c_224 : allTree chk_31p_big 0 224 = true := by decide
private lemma dr_31p_big_c_225 : allTree chk_31p_big 0 225 = true := by decide
private lemma dr_31p_big_c_226 : allTree chk_31p_big 0 226 = true := by decide
private lemma dr_31p_big_c_227 : allTree chk_31p_big 0 227 = true := by decide
private lemma dr_31p_big_c_228 : allTree chk_31p_big 0 228 = true := by decide
private lemma dr_31p_big_c_229 : allTree chk_31p_big 0 229 = true := by decide
private lemma dr_31p_big_c_230 : allTree chk_31p_big 0 230 = true := by decide
private lemma dr_31p_big_c_231 : allTree chk_31p_big 0 231 = true := by decide
private lemma dr_31p_big_c_232 : allTree chk_31p_big 0 232 = true := by decide
private lemma dr_31p_big_c_233 : allTree chk_31p_big 0 233 = true := by decide
private lemma dr_31p_big_c_234 : allTree chk_31p_big 0 234 = true := by decide
private lemma dr_31p_big_c_235 : allTree chk_31p_big 0 235 = true := by decide
private lemma dr_31p_big_c_236 : allTree chk_31p_big 0 236 = true := by decide
private lemma dr_31p_big_c_237 : allTree chk_31p_big 0 237 = true := by decide
private lemma dr_31p_big_c_238 : allTree chk_31p_big 0 238 = true := by decide
private lemma dr_31p_big_c_239 : allTree chk_31p_big 0 239 = true := by decide
private lemma dr_31p_big_c_240 : allTree chk_31p_big 0 240 = true := by decide
private lemma dr_31p_big_c_241 : allTree chk_31p_big 0 241 = true := by decide
private lemma dr_31p_big_c_242 : allTree chk_31p_big 0 242 = true := by decide
private lemma dr_31p_big_c_243 : allTree chk_31p_big 0 243 = true := by decide
private lemma dr_31p_big_c_244 : allTree chk_31p_big 0 244 = true := by decide
private lemma dr_31p_big_c_245 : allTree chk_31p_big 0 245 = true := by decide
private lemma dr_31p_big_c_246 : allTree chk_31p_big 0 246 = true := by decide
private lemma dr_31p_big_c_247 : allTree chk_31p_big 0 247 = true := by decide
private lemma dr_31p_big_c_248 : allTree chk_31p_big 0 248 = true := by decide
private lemma dr_31p_big_c_249 : allTree chk_31p_big 0 249 = true := by decide
private lemma dr_31p_big_c_250 : allTree chk_31p_big 0 250 = true := by decide
private lemma dr_31p_big_c_251 : allTree chk_31p_big 0 251 = true := by decide
private lemma dr_31p_big_c_252 : allTree chk_31p_big 0 252 = true := by decide
private lemma dr_31p_big_c_253 : allTree chk_31p_big 0 253 = true := by decide
private lemma dr_31p_big_c_254 : allTree chk_31p_big 0 254 = true := by decide
private lemma dr_31p_big_c_255 : allTree chk_31p_big 0 255 = true := by decide
private lemma dr_31p_big_c_256 : allTree chk_31p_big 0 256 = true := by decide
private lemma dr_31p_big_c_257 : allTree chk_31p_big 0 257 = true := by decide
private lemma dr_31p_big_c_258 : allTree chk_31p_big 0 258 = true := by decide
private lemma dr_31p_big_c_259 : allTree chk_31p_big 0 259 = true := by decide
private lemma dr_31p_big_c_260 : allTree chk_31p_big 0 260 = true := by decide
private lemma dr_31p_big_c_261 : allTree chk_31p_big 0 261 = true := by decide
private lemma dr_31p_big_c_262 : allTree chk_31p_big 0 262 = true := by decide
private lemma dr_31p_big_c_263 : allTree chk_31p_big 0 263 = true := by decide
private lemma dr_31p_big_c_264 : allTree chk_31p_big 0 264 = true := by decide
private lemma dr_31p_big_c_265 : allTree chk_31p_big 0 265 = true := by decide
private lemma dr_31p_big_c_266 : allTree chk_31p_big 0 266 = true := by decide
private lemma dr_31p_big_c_267 : allTree chk_31p_big 0 267 = true := by decide
private lemma dr_31p_big_c_268 : allTree chk_31p_big 0 268 = true := by decide
private lemma dr_31p_big_c_269 : allTree chk_31p_big 0 269 = true := by decide
private lemma dr_31p_big_c_270 : allTree chk_31p_big 0 270 = true := by decide
private lemma dr_31p_big_c_271 : allTree chk_31p_big 0 271 = true := by decide
private lemma dr_31p_big_c_272 : allTree chk_31p_big 0 272 = true := by decide
private lemma dr_31p_big_c_273 : allTree chk_31p_big 0 273 = true := by decide
private lemma dr_31p_big_c_274 : allTree chk_31p_big 0 274 = true := by decide
private lemma dr_31p_big_c_275 : allTree chk_31p_big 0 275 = true := by decide
private lemma dr_31p_big_c_276 : allTree chk_31p_big 0 276 = true := by decide
private lemma dr_31p_big_c_277 : allTree chk_31p_big 0 277 = true := by decide
private lemma dr_31p_big_c_278 : allTree chk_31p_big 0 278 = true := by decide
private lemma dr_31p_big_c_279 : allTree chk_31p_big 0 279 = true := by decide
private lemma dr_31p_big_c_280 : allTree chk_31p_big 0 280 = true := by decide
private lemma dr_31p_big_c_281 : allTree chk_31p_big 0 281 = true := by decide
private lemma dr_31p_big_c_282 : allTree chk_31p_big 0 282 = true := by decide
private lemma dr_31p_big_c_283 : allTree chk_31p_big 0 283 = true := by decide
private lemma dr_31p_big_c_284 : allTree chk_31p_big 0 284 = true := by decide
private lemma dr_31p_big_c_285 : allTree chk_31p_big 0 285 = true := by decide
private lemma dr_31p_big_c_286 : allTree chk_31p_big 0 286 = true := by decide
private lemma dr_31p_big_c_287 : allTree chk_31p_big 0 287 = true := by decide
private lemma dr_31p_big_c_288 : allTree chk_31p_big 0 288 = true := by decide
private lemma dr_31p_big_c_289 : allTree chk_31p_big 0 289 = true := by decide
private lemma dr_31p_big_c_290 : allTree chk_31p_big 0 290 = true := by decide
private lemma dr_31p_big_c_291 : allTree chk_31p_big 0 291 = true := by decide
private lemma dr_31p_big_c_292 : allTree chk_31p_big 0 292 = true := by decide
private lemma dr_31p_big_c_293 : allTree chk_31p_big 0 293 = true := by decide
private lemma dr_31p_big_c_294 : allTree chk_31p_big 0 294 = true := by decide
private lemma dr_31p_big_c_295 : allTree chk_31p_big 0 295 = true := by decide
private lemma dr_31p_big_c_296 : allTree chk_31p_big 0 296 = true := by decide
private lemma dr_31p_big_c_297 : allTree chk_31p_big 0 297 = true := by decide
private lemma dr_31p_big_c_298 : allTree chk_31p_big 0 298 = true := by decide
private lemma dr_31p_big_c_299 : allTree chk_31p_big 0 299 = true := by decide
private lemma dr_31p_big_c_300 : allTree chk_31p_big 0 300 = true := by decide
private lemma dr_31p_big_c_301 : allTree chk_31p_big 0 301 = true := by decide
private lemma dr_31p_big_c_302 : allTree chk_31p_big 0 302 = true := by decide
private lemma dr_31p_big_c_303 : allTree chk_31p_big 0 303 = true := by decide
private lemma dr_31p_big_c_304 : allTree chk_31p_big 0 304 = true := by decide
private lemma dr_31p_big_c_305 : allTree chk_31p_big 0 305 = true := by decide
private lemma dr_31p_big_c_306 : allTree chk_31p_big 0 306 = true := by decide
private lemma dr_31p_big_c_307 : allTree chk_31p_big 0 307 = true := by decide
private lemma dr_31p_big_c_308 : allTree chk_31p_big 0 308 = true := by decide
private lemma dr_31p_big_c_309 : allTree chk_31p_big 0 309 = true := by decide
private lemma dr_31p_big_c_310 : allTree chk_31p_big 0 310 = true := by decide
private lemma dr_31p_big_c_311 : allTree chk_31p_big 0 311 = true := by decide
private lemma dr_31p_big_c_312 : allTree chk_31p_big 0 312 = true := by decide
private lemma dr_31p_big_c_313 : allTree chk_31p_big 0 313 = true := by decide
private lemma dr_31p_big_c_314 : allTree chk_31p_big 0 314 = true := by decide
private lemma dr_31p_big_c_315 : allTree chk_31p_big 0 315 = true := by decide
private lemma dr_31p_big_c_316 : allTree chk_31p_big 0 316 = true := by decide
private lemma dr_31p_big_c_317 : allTree chk_31p_big 0 317 = true := by decide
private lemma dr_31p_big_c_318 : allTree chk_31p_big 0 318 = true := by decide
private lemma dr_31p_big_c_319 : allTree chk_31p_big 0 319 = true := by decide
private lemma dr_31p_big_c_320 : allTree chk_31p_big 0 320 = true := by decide
private lemma dr_31p_big_c_321 : allTree chk_31p_big 0 321 = true := by decide
private lemma dr_31p_big_c_322 : allTree chk_31p_big 0 322 = true := by decide
private lemma dr_31p_big_c_323 : allTree chk_31p_big 0 323 = true := by decide
private lemma dr_31p_big_c_324 : allTree chk_31p_big 0 324 = true := by decide
private lemma dr_31p_big_c_325 : allTree chk_31p_big 0 325 = true := by decide
private lemma dr_31p_big_c_326 : allTree chk_31p_big 0 326 = true := by decide
private lemma dr_31p_big_c_327 : allTree chk_31p_big 0 327 = true := by decide
private lemma dr_31p_big_c_328 : allTree chk_31p_big 0 328 = true := by decide
private lemma dr_31p_big_c_329 : allTree chk_31p_big 0 329 = true := by decide
private lemma dr_31p_big_c_330 : allTree chk_31p_big 0 330 = true := by decide
private lemma dr_31p_big_c_331 : allTree chk_31p_big 0 331 = true := by decide
private lemma dr_31p_big_c_332 : allTree chk_31p_big 0 332 = true := by decide
private lemma dr_31p_big_c_333 : allTree chk_31p_big 0 333 = true := by decide
private lemma dr_31p_big_c_334 : allTree chk_31p_big 0 334 = true := by decide
private lemma dr_31p_big_c_335 : allTree chk_31p_big 0 335 = true := by decide
private lemma dr_31p_big_c_336 : allTree chk_31p_big 0 336 = true := by decide
private lemma dr_31p_big_emp_d0_337 : allTree chk_31p_big 0 337 = true := by decide
private lemma dr_31p_big_emp_d1_338 : allTree chk_31p_big 1 338 = true := by decide
private lemma dr_31p_big_emp_d2_340 : allTree chk_31p_big 2 340 = true := by decide
private lemma dr_31p_big_emp_d3_344 : allTree chk_31p_big 3 344 = true := by decide
private lemma dr_31p_big_emp_d5_352 : allTree chk_31p_big 5 352 = true := by decide
private lemma dr_31p_big_emp_d7_384 : allTree chk_31p_big 7 384 = true := by decide
private lemma dr_31p_big_chunks_ok : allTree chk_31p_big 9 0 = true := by
  have n_d1_0 : allTree chk_31p_big 1 0 = true := allTree_succ_intro dr_31p_big_c_0 dr_31p_big_c_1
  have n_d1_2 : allTree chk_31p_big 1 2 = true := allTree_succ_intro dr_31p_big_c_2 dr_31p_big_c_3
  have n_d2_0 : allTree chk_31p_big 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_31p_big 1 4 = true := allTree_succ_intro dr_31p_big_c_4 dr_31p_big_c_5
  have n_d1_6 : allTree chk_31p_big 1 6 = true := allTree_succ_intro dr_31p_big_c_6 dr_31p_big_c_7
  have n_d2_4 : allTree chk_31p_big 2 4 = true := allTree_succ_intro n_d1_4 n_d1_6
  have n_d3_0 : allTree chk_31p_big 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  have n_d1_8 : allTree chk_31p_big 1 8 = true := allTree_succ_intro dr_31p_big_c_8 dr_31p_big_c_9
  have n_d1_10 : allTree chk_31p_big 1 10 = true := allTree_succ_intro dr_31p_big_c_10 dr_31p_big_c_11
  have n_d2_8 : allTree chk_31p_big 2 8 = true := allTree_succ_intro n_d1_8 n_d1_10
  have n_d1_12 : allTree chk_31p_big 1 12 = true := allTree_succ_intro dr_31p_big_c_12 dr_31p_big_c_13
  have n_d1_14 : allTree chk_31p_big 1 14 = true := allTree_succ_intro dr_31p_big_c_14 dr_31p_big_c_15
  have n_d2_12 : allTree chk_31p_big 2 12 = true := allTree_succ_intro n_d1_12 n_d1_14
  have n_d3_8 : allTree chk_31p_big 3 8 = true := allTree_succ_intro n_d2_8 n_d2_12
  have n_d4_0 : allTree chk_31p_big 4 0 = true := allTree_succ_intro n_d3_0 n_d3_8
  have n_d1_16 : allTree chk_31p_big 1 16 = true := allTree_succ_intro dr_31p_big_c_16 dr_31p_big_c_17
  have n_d1_18 : allTree chk_31p_big 1 18 = true := allTree_succ_intro dr_31p_big_c_18 dr_31p_big_c_19
  have n_d2_16 : allTree chk_31p_big 2 16 = true := allTree_succ_intro n_d1_16 n_d1_18
  have n_d1_20 : allTree chk_31p_big 1 20 = true := allTree_succ_intro dr_31p_big_c_20 dr_31p_big_c_21
  have n_d1_22 : allTree chk_31p_big 1 22 = true := allTree_succ_intro dr_31p_big_c_22 dr_31p_big_c_23
  have n_d2_20 : allTree chk_31p_big 2 20 = true := allTree_succ_intro n_d1_20 n_d1_22
  have n_d3_16 : allTree chk_31p_big 3 16 = true := allTree_succ_intro n_d2_16 n_d2_20
  have n_d1_24 : allTree chk_31p_big 1 24 = true := allTree_succ_intro dr_31p_big_c_24 dr_31p_big_c_25
  have n_d1_26 : allTree chk_31p_big 1 26 = true := allTree_succ_intro dr_31p_big_c_26 dr_31p_big_c_27
  have n_d2_24 : allTree chk_31p_big 2 24 = true := allTree_succ_intro n_d1_24 n_d1_26
  have n_d1_28 : allTree chk_31p_big 1 28 = true := allTree_succ_intro dr_31p_big_c_28 dr_31p_big_c_29
  have n_d1_30 : allTree chk_31p_big 1 30 = true := allTree_succ_intro dr_31p_big_c_30 dr_31p_big_c_31
  have n_d2_28 : allTree chk_31p_big 2 28 = true := allTree_succ_intro n_d1_28 n_d1_30
  have n_d3_24 : allTree chk_31p_big 3 24 = true := allTree_succ_intro n_d2_24 n_d2_28
  have n_d4_16 : allTree chk_31p_big 4 16 = true := allTree_succ_intro n_d3_16 n_d3_24
  have n_d5_0 : allTree chk_31p_big 5 0 = true := allTree_succ_intro n_d4_0 n_d4_16
  have n_d1_32 : allTree chk_31p_big 1 32 = true := allTree_succ_intro dr_31p_big_c_32 dr_31p_big_c_33
  have n_d1_34 : allTree chk_31p_big 1 34 = true := allTree_succ_intro dr_31p_big_c_34 dr_31p_big_c_35
  have n_d2_32 : allTree chk_31p_big 2 32 = true := allTree_succ_intro n_d1_32 n_d1_34
  have n_d1_36 : allTree chk_31p_big 1 36 = true := allTree_succ_intro dr_31p_big_c_36 dr_31p_big_c_37
  have n_d1_38 : allTree chk_31p_big 1 38 = true := allTree_succ_intro dr_31p_big_c_38 dr_31p_big_c_39
  have n_d2_36 : allTree chk_31p_big 2 36 = true := allTree_succ_intro n_d1_36 n_d1_38
  have n_d3_32 : allTree chk_31p_big 3 32 = true := allTree_succ_intro n_d2_32 n_d2_36
  have n_d1_40 : allTree chk_31p_big 1 40 = true := allTree_succ_intro dr_31p_big_c_40 dr_31p_big_c_41
  have n_d1_42 : allTree chk_31p_big 1 42 = true := allTree_succ_intro dr_31p_big_c_42 dr_31p_big_c_43
  have n_d2_40 : allTree chk_31p_big 2 40 = true := allTree_succ_intro n_d1_40 n_d1_42
  have n_d1_44 : allTree chk_31p_big 1 44 = true := allTree_succ_intro dr_31p_big_c_44 dr_31p_big_c_45
  have n_d1_46 : allTree chk_31p_big 1 46 = true := allTree_succ_intro dr_31p_big_c_46 dr_31p_big_c_47
  have n_d2_44 : allTree chk_31p_big 2 44 = true := allTree_succ_intro n_d1_44 n_d1_46
  have n_d3_40 : allTree chk_31p_big 3 40 = true := allTree_succ_intro n_d2_40 n_d2_44
  have n_d4_32 : allTree chk_31p_big 4 32 = true := allTree_succ_intro n_d3_32 n_d3_40
  have n_d1_48 : allTree chk_31p_big 1 48 = true := allTree_succ_intro dr_31p_big_c_48 dr_31p_big_c_49
  have n_d1_50 : allTree chk_31p_big 1 50 = true := allTree_succ_intro dr_31p_big_c_50 dr_31p_big_c_51
  have n_d2_48 : allTree chk_31p_big 2 48 = true := allTree_succ_intro n_d1_48 n_d1_50
  have n_d1_52 : allTree chk_31p_big 1 52 = true := allTree_succ_intro dr_31p_big_c_52 dr_31p_big_c_53
  have n_d1_54 : allTree chk_31p_big 1 54 = true := allTree_succ_intro dr_31p_big_c_54 dr_31p_big_c_55
  have n_d2_52 : allTree chk_31p_big 2 52 = true := allTree_succ_intro n_d1_52 n_d1_54
  have n_d3_48 : allTree chk_31p_big 3 48 = true := allTree_succ_intro n_d2_48 n_d2_52
  have n_d1_56 : allTree chk_31p_big 1 56 = true := allTree_succ_intro dr_31p_big_c_56 dr_31p_big_c_57
  have n_d1_58 : allTree chk_31p_big 1 58 = true := allTree_succ_intro dr_31p_big_c_58 dr_31p_big_c_59
  have n_d2_56 : allTree chk_31p_big 2 56 = true := allTree_succ_intro n_d1_56 n_d1_58
  have n_d1_60 : allTree chk_31p_big 1 60 = true := allTree_succ_intro dr_31p_big_c_60 dr_31p_big_c_61
  have n_d1_62 : allTree chk_31p_big 1 62 = true := allTree_succ_intro dr_31p_big_c_62 dr_31p_big_c_63
  have n_d2_60 : allTree chk_31p_big 2 60 = true := allTree_succ_intro n_d1_60 n_d1_62
  have n_d3_56 : allTree chk_31p_big 3 56 = true := allTree_succ_intro n_d2_56 n_d2_60
  have n_d4_48 : allTree chk_31p_big 4 48 = true := allTree_succ_intro n_d3_48 n_d3_56
  have n_d5_32 : allTree chk_31p_big 5 32 = true := allTree_succ_intro n_d4_32 n_d4_48
  have n_d6_0 : allTree chk_31p_big 6 0 = true := allTree_succ_intro n_d5_0 n_d5_32
  have n_d1_64 : allTree chk_31p_big 1 64 = true := allTree_succ_intro dr_31p_big_c_64 dr_31p_big_c_65
  have n_d1_66 : allTree chk_31p_big 1 66 = true := allTree_succ_intro dr_31p_big_c_66 dr_31p_big_c_67
  have n_d2_64 : allTree chk_31p_big 2 64 = true := allTree_succ_intro n_d1_64 n_d1_66
  have n_d1_68 : allTree chk_31p_big 1 68 = true := allTree_succ_intro dr_31p_big_c_68 dr_31p_big_c_69
  have n_d1_70 : allTree chk_31p_big 1 70 = true := allTree_succ_intro dr_31p_big_c_70 dr_31p_big_c_71
  have n_d2_68 : allTree chk_31p_big 2 68 = true := allTree_succ_intro n_d1_68 n_d1_70
  have n_d3_64 : allTree chk_31p_big 3 64 = true := allTree_succ_intro n_d2_64 n_d2_68
  have n_d1_72 : allTree chk_31p_big 1 72 = true := allTree_succ_intro dr_31p_big_c_72 dr_31p_big_c_73
  have n_d1_74 : allTree chk_31p_big 1 74 = true := allTree_succ_intro dr_31p_big_c_74 dr_31p_big_c_75
  have n_d2_72 : allTree chk_31p_big 2 72 = true := allTree_succ_intro n_d1_72 n_d1_74
  have n_d1_76 : allTree chk_31p_big 1 76 = true := allTree_succ_intro dr_31p_big_c_76 dr_31p_big_c_77
  have n_d1_78 : allTree chk_31p_big 1 78 = true := allTree_succ_intro dr_31p_big_c_78 dr_31p_big_c_79
  have n_d2_76 : allTree chk_31p_big 2 76 = true := allTree_succ_intro n_d1_76 n_d1_78
  have n_d3_72 : allTree chk_31p_big 3 72 = true := allTree_succ_intro n_d2_72 n_d2_76
  have n_d4_64 : allTree chk_31p_big 4 64 = true := allTree_succ_intro n_d3_64 n_d3_72
  have n_d1_80 : allTree chk_31p_big 1 80 = true := allTree_succ_intro dr_31p_big_c_80 dr_31p_big_c_81
  have n_d1_82 : allTree chk_31p_big 1 82 = true := allTree_succ_intro dr_31p_big_c_82 dr_31p_big_c_83
  have n_d2_80 : allTree chk_31p_big 2 80 = true := allTree_succ_intro n_d1_80 n_d1_82
  have n_d1_84 : allTree chk_31p_big 1 84 = true := allTree_succ_intro dr_31p_big_c_84 dr_31p_big_c_85
  have n_d1_86 : allTree chk_31p_big 1 86 = true := allTree_succ_intro dr_31p_big_c_86 dr_31p_big_c_87
  have n_d2_84 : allTree chk_31p_big 2 84 = true := allTree_succ_intro n_d1_84 n_d1_86
  have n_d3_80 : allTree chk_31p_big 3 80 = true := allTree_succ_intro n_d2_80 n_d2_84
  have n_d1_88 : allTree chk_31p_big 1 88 = true := allTree_succ_intro dr_31p_big_c_88 dr_31p_big_c_89
  have n_d1_90 : allTree chk_31p_big 1 90 = true := allTree_succ_intro dr_31p_big_c_90 dr_31p_big_c_91
  have n_d2_88 : allTree chk_31p_big 2 88 = true := allTree_succ_intro n_d1_88 n_d1_90
  have n_d1_92 : allTree chk_31p_big 1 92 = true := allTree_succ_intro dr_31p_big_c_92 dr_31p_big_c_93
  have n_d1_94 : allTree chk_31p_big 1 94 = true := allTree_succ_intro dr_31p_big_c_94 dr_31p_big_c_95
  have n_d2_92 : allTree chk_31p_big 2 92 = true := allTree_succ_intro n_d1_92 n_d1_94
  have n_d3_88 : allTree chk_31p_big 3 88 = true := allTree_succ_intro n_d2_88 n_d2_92
  have n_d4_80 : allTree chk_31p_big 4 80 = true := allTree_succ_intro n_d3_80 n_d3_88
  have n_d5_64 : allTree chk_31p_big 5 64 = true := allTree_succ_intro n_d4_64 n_d4_80
  have n_d1_96 : allTree chk_31p_big 1 96 = true := allTree_succ_intro dr_31p_big_c_96 dr_31p_big_c_97
  have n_d1_98 : allTree chk_31p_big 1 98 = true := allTree_succ_intro dr_31p_big_c_98 dr_31p_big_c_99
  have n_d2_96 : allTree chk_31p_big 2 96 = true := allTree_succ_intro n_d1_96 n_d1_98
  have n_d1_100 : allTree chk_31p_big 1 100 = true := allTree_succ_intro dr_31p_big_c_100 dr_31p_big_c_101
  have n_d1_102 : allTree chk_31p_big 1 102 = true := allTree_succ_intro dr_31p_big_c_102 dr_31p_big_c_103
  have n_d2_100 : allTree chk_31p_big 2 100 = true := allTree_succ_intro n_d1_100 n_d1_102
  have n_d3_96 : allTree chk_31p_big 3 96 = true := allTree_succ_intro n_d2_96 n_d2_100
  have n_d1_104 : allTree chk_31p_big 1 104 = true := allTree_succ_intro dr_31p_big_c_104 dr_31p_big_c_105
  have n_d1_106 : allTree chk_31p_big 1 106 = true := allTree_succ_intro dr_31p_big_c_106 dr_31p_big_c_107
  have n_d2_104 : allTree chk_31p_big 2 104 = true := allTree_succ_intro n_d1_104 n_d1_106
  have n_d1_108 : allTree chk_31p_big 1 108 = true := allTree_succ_intro dr_31p_big_c_108 dr_31p_big_c_109
  have n_d1_110 : allTree chk_31p_big 1 110 = true := allTree_succ_intro dr_31p_big_c_110 dr_31p_big_c_111
  have n_d2_108 : allTree chk_31p_big 2 108 = true := allTree_succ_intro n_d1_108 n_d1_110
  have n_d3_104 : allTree chk_31p_big 3 104 = true := allTree_succ_intro n_d2_104 n_d2_108
  have n_d4_96 : allTree chk_31p_big 4 96 = true := allTree_succ_intro n_d3_96 n_d3_104
  have n_d1_112 : allTree chk_31p_big 1 112 = true := allTree_succ_intro dr_31p_big_c_112 dr_31p_big_c_113
  have n_d1_114 : allTree chk_31p_big 1 114 = true := allTree_succ_intro dr_31p_big_c_114 dr_31p_big_c_115
  have n_d2_112 : allTree chk_31p_big 2 112 = true := allTree_succ_intro n_d1_112 n_d1_114
  have n_d1_116 : allTree chk_31p_big 1 116 = true := allTree_succ_intro dr_31p_big_c_116 dr_31p_big_c_117
  have n_d1_118 : allTree chk_31p_big 1 118 = true := allTree_succ_intro dr_31p_big_c_118 dr_31p_big_c_119
  have n_d2_116 : allTree chk_31p_big 2 116 = true := allTree_succ_intro n_d1_116 n_d1_118
  have n_d3_112 : allTree chk_31p_big 3 112 = true := allTree_succ_intro n_d2_112 n_d2_116
  have n_d1_120 : allTree chk_31p_big 1 120 = true := allTree_succ_intro dr_31p_big_c_120 dr_31p_big_c_121
  have n_d1_122 : allTree chk_31p_big 1 122 = true := allTree_succ_intro dr_31p_big_c_122 dr_31p_big_c_123
  have n_d2_120 : allTree chk_31p_big 2 120 = true := allTree_succ_intro n_d1_120 n_d1_122
  have n_d1_124 : allTree chk_31p_big 1 124 = true := allTree_succ_intro dr_31p_big_c_124 dr_31p_big_c_125
  have n_d1_126 : allTree chk_31p_big 1 126 = true := allTree_succ_intro dr_31p_big_c_126 dr_31p_big_c_127
  have n_d2_124 : allTree chk_31p_big 2 124 = true := allTree_succ_intro n_d1_124 n_d1_126
  have n_d3_120 : allTree chk_31p_big 3 120 = true := allTree_succ_intro n_d2_120 n_d2_124
  have n_d4_112 : allTree chk_31p_big 4 112 = true := allTree_succ_intro n_d3_112 n_d3_120
  have n_d5_96 : allTree chk_31p_big 5 96 = true := allTree_succ_intro n_d4_96 n_d4_112
  have n_d6_64 : allTree chk_31p_big 6 64 = true := allTree_succ_intro n_d5_64 n_d5_96
  have n_d7_0 : allTree chk_31p_big 7 0 = true := allTree_succ_intro n_d6_0 n_d6_64
  have n_d1_128 : allTree chk_31p_big 1 128 = true := allTree_succ_intro dr_31p_big_c_128 dr_31p_big_c_129
  have n_d1_130 : allTree chk_31p_big 1 130 = true := allTree_succ_intro dr_31p_big_c_130 dr_31p_big_c_131
  have n_d2_128 : allTree chk_31p_big 2 128 = true := allTree_succ_intro n_d1_128 n_d1_130
  have n_d1_132 : allTree chk_31p_big 1 132 = true := allTree_succ_intro dr_31p_big_c_132 dr_31p_big_c_133
  have n_d1_134 : allTree chk_31p_big 1 134 = true := allTree_succ_intro dr_31p_big_c_134 dr_31p_big_c_135
  have n_d2_132 : allTree chk_31p_big 2 132 = true := allTree_succ_intro n_d1_132 n_d1_134
  have n_d3_128 : allTree chk_31p_big 3 128 = true := allTree_succ_intro n_d2_128 n_d2_132
  have n_d1_136 : allTree chk_31p_big 1 136 = true := allTree_succ_intro dr_31p_big_c_136 dr_31p_big_c_137
  have n_d1_138 : allTree chk_31p_big 1 138 = true := allTree_succ_intro dr_31p_big_c_138 dr_31p_big_c_139
  have n_d2_136 : allTree chk_31p_big 2 136 = true := allTree_succ_intro n_d1_136 n_d1_138
  have n_d1_140 : allTree chk_31p_big 1 140 = true := allTree_succ_intro dr_31p_big_c_140 dr_31p_big_c_141
  have n_d1_142 : allTree chk_31p_big 1 142 = true := allTree_succ_intro dr_31p_big_c_142 dr_31p_big_c_143
  have n_d2_140 : allTree chk_31p_big 2 140 = true := allTree_succ_intro n_d1_140 n_d1_142
  have n_d3_136 : allTree chk_31p_big 3 136 = true := allTree_succ_intro n_d2_136 n_d2_140
  have n_d4_128 : allTree chk_31p_big 4 128 = true := allTree_succ_intro n_d3_128 n_d3_136
  have n_d1_144 : allTree chk_31p_big 1 144 = true := allTree_succ_intro dr_31p_big_c_144 dr_31p_big_c_145
  have n_d1_146 : allTree chk_31p_big 1 146 = true := allTree_succ_intro dr_31p_big_c_146 dr_31p_big_c_147
  have n_d2_144 : allTree chk_31p_big 2 144 = true := allTree_succ_intro n_d1_144 n_d1_146
  have n_d1_148 : allTree chk_31p_big 1 148 = true := allTree_succ_intro dr_31p_big_c_148 dr_31p_big_c_149
  have n_d1_150 : allTree chk_31p_big 1 150 = true := allTree_succ_intro dr_31p_big_c_150 dr_31p_big_c_151
  have n_d2_148 : allTree chk_31p_big 2 148 = true := allTree_succ_intro n_d1_148 n_d1_150
  have n_d3_144 : allTree chk_31p_big 3 144 = true := allTree_succ_intro n_d2_144 n_d2_148
  have n_d1_152 : allTree chk_31p_big 1 152 = true := allTree_succ_intro dr_31p_big_c_152 dr_31p_big_c_153
  have n_d1_154 : allTree chk_31p_big 1 154 = true := allTree_succ_intro dr_31p_big_c_154 dr_31p_big_c_155
  have n_d2_152 : allTree chk_31p_big 2 152 = true := allTree_succ_intro n_d1_152 n_d1_154
  have n_d1_156 : allTree chk_31p_big 1 156 = true := allTree_succ_intro dr_31p_big_c_156 dr_31p_big_c_157
  have n_d1_158 : allTree chk_31p_big 1 158 = true := allTree_succ_intro dr_31p_big_c_158 dr_31p_big_c_159
  have n_d2_156 : allTree chk_31p_big 2 156 = true := allTree_succ_intro n_d1_156 n_d1_158
  have n_d3_152 : allTree chk_31p_big 3 152 = true := allTree_succ_intro n_d2_152 n_d2_156
  have n_d4_144 : allTree chk_31p_big 4 144 = true := allTree_succ_intro n_d3_144 n_d3_152
  have n_d5_128 : allTree chk_31p_big 5 128 = true := allTree_succ_intro n_d4_128 n_d4_144
  have n_d1_160 : allTree chk_31p_big 1 160 = true := allTree_succ_intro dr_31p_big_c_160 dr_31p_big_c_161
  have n_d1_162 : allTree chk_31p_big 1 162 = true := allTree_succ_intro dr_31p_big_c_162 dr_31p_big_c_163
  have n_d2_160 : allTree chk_31p_big 2 160 = true := allTree_succ_intro n_d1_160 n_d1_162
  have n_d1_164 : allTree chk_31p_big 1 164 = true := allTree_succ_intro dr_31p_big_c_164 dr_31p_big_c_165
  have n_d1_166 : allTree chk_31p_big 1 166 = true := allTree_succ_intro dr_31p_big_c_166 dr_31p_big_c_167
  have n_d2_164 : allTree chk_31p_big 2 164 = true := allTree_succ_intro n_d1_164 n_d1_166
  have n_d3_160 : allTree chk_31p_big 3 160 = true := allTree_succ_intro n_d2_160 n_d2_164
  have n_d1_168 : allTree chk_31p_big 1 168 = true := allTree_succ_intro dr_31p_big_c_168 dr_31p_big_c_169
  have n_d1_170 : allTree chk_31p_big 1 170 = true := allTree_succ_intro dr_31p_big_c_170 dr_31p_big_c_171
  have n_d2_168 : allTree chk_31p_big 2 168 = true := allTree_succ_intro n_d1_168 n_d1_170
  have n_d1_172 : allTree chk_31p_big 1 172 = true := allTree_succ_intro dr_31p_big_c_172 dr_31p_big_c_173
  have n_d1_174 : allTree chk_31p_big 1 174 = true := allTree_succ_intro dr_31p_big_c_174 dr_31p_big_c_175
  have n_d2_172 : allTree chk_31p_big 2 172 = true := allTree_succ_intro n_d1_172 n_d1_174
  have n_d3_168 : allTree chk_31p_big 3 168 = true := allTree_succ_intro n_d2_168 n_d2_172
  have n_d4_160 : allTree chk_31p_big 4 160 = true := allTree_succ_intro n_d3_160 n_d3_168
  have n_d1_176 : allTree chk_31p_big 1 176 = true := allTree_succ_intro dr_31p_big_c_176 dr_31p_big_c_177
  have n_d1_178 : allTree chk_31p_big 1 178 = true := allTree_succ_intro dr_31p_big_c_178 dr_31p_big_c_179
  have n_d2_176 : allTree chk_31p_big 2 176 = true := allTree_succ_intro n_d1_176 n_d1_178
  have n_d1_180 : allTree chk_31p_big 1 180 = true := allTree_succ_intro dr_31p_big_c_180 dr_31p_big_c_181
  have n_d1_182 : allTree chk_31p_big 1 182 = true := allTree_succ_intro dr_31p_big_c_182 dr_31p_big_c_183
  have n_d2_180 : allTree chk_31p_big 2 180 = true := allTree_succ_intro n_d1_180 n_d1_182
  have n_d3_176 : allTree chk_31p_big 3 176 = true := allTree_succ_intro n_d2_176 n_d2_180
  have n_d1_184 : allTree chk_31p_big 1 184 = true := allTree_succ_intro dr_31p_big_c_184 dr_31p_big_c_185
  have n_d1_186 : allTree chk_31p_big 1 186 = true := allTree_succ_intro dr_31p_big_c_186 dr_31p_big_c_187
  have n_d2_184 : allTree chk_31p_big 2 184 = true := allTree_succ_intro n_d1_184 n_d1_186
  have n_d1_188 : allTree chk_31p_big 1 188 = true := allTree_succ_intro dr_31p_big_c_188 dr_31p_big_c_189
  have n_d1_190 : allTree chk_31p_big 1 190 = true := allTree_succ_intro dr_31p_big_c_190 dr_31p_big_c_191
  have n_d2_188 : allTree chk_31p_big 2 188 = true := allTree_succ_intro n_d1_188 n_d1_190
  have n_d3_184 : allTree chk_31p_big 3 184 = true := allTree_succ_intro n_d2_184 n_d2_188
  have n_d4_176 : allTree chk_31p_big 4 176 = true := allTree_succ_intro n_d3_176 n_d3_184
  have n_d5_160 : allTree chk_31p_big 5 160 = true := allTree_succ_intro n_d4_160 n_d4_176
  have n_d6_128 : allTree chk_31p_big 6 128 = true := allTree_succ_intro n_d5_128 n_d5_160
  have n_d1_192 : allTree chk_31p_big 1 192 = true := allTree_succ_intro dr_31p_big_c_192 dr_31p_big_c_193
  have n_d1_194 : allTree chk_31p_big 1 194 = true := allTree_succ_intro dr_31p_big_c_194 dr_31p_big_c_195
  have n_d2_192 : allTree chk_31p_big 2 192 = true := allTree_succ_intro n_d1_192 n_d1_194
  have n_d1_196 : allTree chk_31p_big 1 196 = true := allTree_succ_intro dr_31p_big_c_196 dr_31p_big_c_197
  have n_d1_198 : allTree chk_31p_big 1 198 = true := allTree_succ_intro dr_31p_big_c_198 dr_31p_big_c_199
  have n_d2_196 : allTree chk_31p_big 2 196 = true := allTree_succ_intro n_d1_196 n_d1_198
  have n_d3_192 : allTree chk_31p_big 3 192 = true := allTree_succ_intro n_d2_192 n_d2_196
  have n_d1_200 : allTree chk_31p_big 1 200 = true := allTree_succ_intro dr_31p_big_c_200 dr_31p_big_c_201
  have n_d1_202 : allTree chk_31p_big 1 202 = true := allTree_succ_intro dr_31p_big_c_202 dr_31p_big_c_203
  have n_d2_200 : allTree chk_31p_big 2 200 = true := allTree_succ_intro n_d1_200 n_d1_202
  have n_d1_204 : allTree chk_31p_big 1 204 = true := allTree_succ_intro dr_31p_big_c_204 dr_31p_big_c_205
  have n_d1_206 : allTree chk_31p_big 1 206 = true := allTree_succ_intro dr_31p_big_c_206 dr_31p_big_c_207
  have n_d2_204 : allTree chk_31p_big 2 204 = true := allTree_succ_intro n_d1_204 n_d1_206
  have n_d3_200 : allTree chk_31p_big 3 200 = true := allTree_succ_intro n_d2_200 n_d2_204
  have n_d4_192 : allTree chk_31p_big 4 192 = true := allTree_succ_intro n_d3_192 n_d3_200
  have n_d1_208 : allTree chk_31p_big 1 208 = true := allTree_succ_intro dr_31p_big_c_208 dr_31p_big_c_209
  have n_d1_210 : allTree chk_31p_big 1 210 = true := allTree_succ_intro dr_31p_big_c_210 dr_31p_big_c_211
  have n_d2_208 : allTree chk_31p_big 2 208 = true := allTree_succ_intro n_d1_208 n_d1_210
  have n_d1_212 : allTree chk_31p_big 1 212 = true := allTree_succ_intro dr_31p_big_c_212 dr_31p_big_c_213
  have n_d1_214 : allTree chk_31p_big 1 214 = true := allTree_succ_intro dr_31p_big_c_214 dr_31p_big_c_215
  have n_d2_212 : allTree chk_31p_big 2 212 = true := allTree_succ_intro n_d1_212 n_d1_214
  have n_d3_208 : allTree chk_31p_big 3 208 = true := allTree_succ_intro n_d2_208 n_d2_212
  have n_d1_216 : allTree chk_31p_big 1 216 = true := allTree_succ_intro dr_31p_big_c_216 dr_31p_big_c_217
  have n_d1_218 : allTree chk_31p_big 1 218 = true := allTree_succ_intro dr_31p_big_c_218 dr_31p_big_c_219
  have n_d2_216 : allTree chk_31p_big 2 216 = true := allTree_succ_intro n_d1_216 n_d1_218
  have n_d1_220 : allTree chk_31p_big 1 220 = true := allTree_succ_intro dr_31p_big_c_220 dr_31p_big_c_221
  have n_d1_222 : allTree chk_31p_big 1 222 = true := allTree_succ_intro dr_31p_big_c_222 dr_31p_big_c_223
  have n_d2_220 : allTree chk_31p_big 2 220 = true := allTree_succ_intro n_d1_220 n_d1_222
  have n_d3_216 : allTree chk_31p_big 3 216 = true := allTree_succ_intro n_d2_216 n_d2_220
  have n_d4_208 : allTree chk_31p_big 4 208 = true := allTree_succ_intro n_d3_208 n_d3_216
  have n_d5_192 : allTree chk_31p_big 5 192 = true := allTree_succ_intro n_d4_192 n_d4_208
  have n_d1_224 : allTree chk_31p_big 1 224 = true := allTree_succ_intro dr_31p_big_c_224 dr_31p_big_c_225
  have n_d1_226 : allTree chk_31p_big 1 226 = true := allTree_succ_intro dr_31p_big_c_226 dr_31p_big_c_227
  have n_d2_224 : allTree chk_31p_big 2 224 = true := allTree_succ_intro n_d1_224 n_d1_226
  have n_d1_228 : allTree chk_31p_big 1 228 = true := allTree_succ_intro dr_31p_big_c_228 dr_31p_big_c_229
  have n_d1_230 : allTree chk_31p_big 1 230 = true := allTree_succ_intro dr_31p_big_c_230 dr_31p_big_c_231
  have n_d2_228 : allTree chk_31p_big 2 228 = true := allTree_succ_intro n_d1_228 n_d1_230
  have n_d3_224 : allTree chk_31p_big 3 224 = true := allTree_succ_intro n_d2_224 n_d2_228
  have n_d1_232 : allTree chk_31p_big 1 232 = true := allTree_succ_intro dr_31p_big_c_232 dr_31p_big_c_233
  have n_d1_234 : allTree chk_31p_big 1 234 = true := allTree_succ_intro dr_31p_big_c_234 dr_31p_big_c_235
  have n_d2_232 : allTree chk_31p_big 2 232 = true := allTree_succ_intro n_d1_232 n_d1_234
  have n_d1_236 : allTree chk_31p_big 1 236 = true := allTree_succ_intro dr_31p_big_c_236 dr_31p_big_c_237
  have n_d1_238 : allTree chk_31p_big 1 238 = true := allTree_succ_intro dr_31p_big_c_238 dr_31p_big_c_239
  have n_d2_236 : allTree chk_31p_big 2 236 = true := allTree_succ_intro n_d1_236 n_d1_238
  have n_d3_232 : allTree chk_31p_big 3 232 = true := allTree_succ_intro n_d2_232 n_d2_236
  have n_d4_224 : allTree chk_31p_big 4 224 = true := allTree_succ_intro n_d3_224 n_d3_232
  have n_d1_240 : allTree chk_31p_big 1 240 = true := allTree_succ_intro dr_31p_big_c_240 dr_31p_big_c_241
  have n_d1_242 : allTree chk_31p_big 1 242 = true := allTree_succ_intro dr_31p_big_c_242 dr_31p_big_c_243
  have n_d2_240 : allTree chk_31p_big 2 240 = true := allTree_succ_intro n_d1_240 n_d1_242
  have n_d1_244 : allTree chk_31p_big 1 244 = true := allTree_succ_intro dr_31p_big_c_244 dr_31p_big_c_245
  have n_d1_246 : allTree chk_31p_big 1 246 = true := allTree_succ_intro dr_31p_big_c_246 dr_31p_big_c_247
  have n_d2_244 : allTree chk_31p_big 2 244 = true := allTree_succ_intro n_d1_244 n_d1_246
  have n_d3_240 : allTree chk_31p_big 3 240 = true := allTree_succ_intro n_d2_240 n_d2_244
  have n_d1_248 : allTree chk_31p_big 1 248 = true := allTree_succ_intro dr_31p_big_c_248 dr_31p_big_c_249
  have n_d1_250 : allTree chk_31p_big 1 250 = true := allTree_succ_intro dr_31p_big_c_250 dr_31p_big_c_251
  have n_d2_248 : allTree chk_31p_big 2 248 = true := allTree_succ_intro n_d1_248 n_d1_250
  have n_d1_252 : allTree chk_31p_big 1 252 = true := allTree_succ_intro dr_31p_big_c_252 dr_31p_big_c_253
  have n_d1_254 : allTree chk_31p_big 1 254 = true := allTree_succ_intro dr_31p_big_c_254 dr_31p_big_c_255
  have n_d2_252 : allTree chk_31p_big 2 252 = true := allTree_succ_intro n_d1_252 n_d1_254
  have n_d3_248 : allTree chk_31p_big 3 248 = true := allTree_succ_intro n_d2_248 n_d2_252
  have n_d4_240 : allTree chk_31p_big 4 240 = true := allTree_succ_intro n_d3_240 n_d3_248
  have n_d5_224 : allTree chk_31p_big 5 224 = true := allTree_succ_intro n_d4_224 n_d4_240
  have n_d6_192 : allTree chk_31p_big 6 192 = true := allTree_succ_intro n_d5_192 n_d5_224
  have n_d7_128 : allTree chk_31p_big 7 128 = true := allTree_succ_intro n_d6_128 n_d6_192
  have n_d8_0 : allTree chk_31p_big 8 0 = true := allTree_succ_intro n_d7_0 n_d7_128
  have n_d1_256 : allTree chk_31p_big 1 256 = true := allTree_succ_intro dr_31p_big_c_256 dr_31p_big_c_257
  have n_d1_258 : allTree chk_31p_big 1 258 = true := allTree_succ_intro dr_31p_big_c_258 dr_31p_big_c_259
  have n_d2_256 : allTree chk_31p_big 2 256 = true := allTree_succ_intro n_d1_256 n_d1_258
  have n_d1_260 : allTree chk_31p_big 1 260 = true := allTree_succ_intro dr_31p_big_c_260 dr_31p_big_c_261
  have n_d1_262 : allTree chk_31p_big 1 262 = true := allTree_succ_intro dr_31p_big_c_262 dr_31p_big_c_263
  have n_d2_260 : allTree chk_31p_big 2 260 = true := allTree_succ_intro n_d1_260 n_d1_262
  have n_d3_256 : allTree chk_31p_big 3 256 = true := allTree_succ_intro n_d2_256 n_d2_260
  have n_d1_264 : allTree chk_31p_big 1 264 = true := allTree_succ_intro dr_31p_big_c_264 dr_31p_big_c_265
  have n_d1_266 : allTree chk_31p_big 1 266 = true := allTree_succ_intro dr_31p_big_c_266 dr_31p_big_c_267
  have n_d2_264 : allTree chk_31p_big 2 264 = true := allTree_succ_intro n_d1_264 n_d1_266
  have n_d1_268 : allTree chk_31p_big 1 268 = true := allTree_succ_intro dr_31p_big_c_268 dr_31p_big_c_269
  have n_d1_270 : allTree chk_31p_big 1 270 = true := allTree_succ_intro dr_31p_big_c_270 dr_31p_big_c_271
  have n_d2_268 : allTree chk_31p_big 2 268 = true := allTree_succ_intro n_d1_268 n_d1_270
  have n_d3_264 : allTree chk_31p_big 3 264 = true := allTree_succ_intro n_d2_264 n_d2_268
  have n_d4_256 : allTree chk_31p_big 4 256 = true := allTree_succ_intro n_d3_256 n_d3_264
  have n_d1_272 : allTree chk_31p_big 1 272 = true := allTree_succ_intro dr_31p_big_c_272 dr_31p_big_c_273
  have n_d1_274 : allTree chk_31p_big 1 274 = true := allTree_succ_intro dr_31p_big_c_274 dr_31p_big_c_275
  have n_d2_272 : allTree chk_31p_big 2 272 = true := allTree_succ_intro n_d1_272 n_d1_274
  have n_d1_276 : allTree chk_31p_big 1 276 = true := allTree_succ_intro dr_31p_big_c_276 dr_31p_big_c_277
  have n_d1_278 : allTree chk_31p_big 1 278 = true := allTree_succ_intro dr_31p_big_c_278 dr_31p_big_c_279
  have n_d2_276 : allTree chk_31p_big 2 276 = true := allTree_succ_intro n_d1_276 n_d1_278
  have n_d3_272 : allTree chk_31p_big 3 272 = true := allTree_succ_intro n_d2_272 n_d2_276
  have n_d1_280 : allTree chk_31p_big 1 280 = true := allTree_succ_intro dr_31p_big_c_280 dr_31p_big_c_281
  have n_d1_282 : allTree chk_31p_big 1 282 = true := allTree_succ_intro dr_31p_big_c_282 dr_31p_big_c_283
  have n_d2_280 : allTree chk_31p_big 2 280 = true := allTree_succ_intro n_d1_280 n_d1_282
  have n_d1_284 : allTree chk_31p_big 1 284 = true := allTree_succ_intro dr_31p_big_c_284 dr_31p_big_c_285
  have n_d1_286 : allTree chk_31p_big 1 286 = true := allTree_succ_intro dr_31p_big_c_286 dr_31p_big_c_287
  have n_d2_284 : allTree chk_31p_big 2 284 = true := allTree_succ_intro n_d1_284 n_d1_286
  have n_d3_280 : allTree chk_31p_big 3 280 = true := allTree_succ_intro n_d2_280 n_d2_284
  have n_d4_272 : allTree chk_31p_big 4 272 = true := allTree_succ_intro n_d3_272 n_d3_280
  have n_d5_256 : allTree chk_31p_big 5 256 = true := allTree_succ_intro n_d4_256 n_d4_272
  have n_d1_288 : allTree chk_31p_big 1 288 = true := allTree_succ_intro dr_31p_big_c_288 dr_31p_big_c_289
  have n_d1_290 : allTree chk_31p_big 1 290 = true := allTree_succ_intro dr_31p_big_c_290 dr_31p_big_c_291
  have n_d2_288 : allTree chk_31p_big 2 288 = true := allTree_succ_intro n_d1_288 n_d1_290
  have n_d1_292 : allTree chk_31p_big 1 292 = true := allTree_succ_intro dr_31p_big_c_292 dr_31p_big_c_293
  have n_d1_294 : allTree chk_31p_big 1 294 = true := allTree_succ_intro dr_31p_big_c_294 dr_31p_big_c_295
  have n_d2_292 : allTree chk_31p_big 2 292 = true := allTree_succ_intro n_d1_292 n_d1_294
  have n_d3_288 : allTree chk_31p_big 3 288 = true := allTree_succ_intro n_d2_288 n_d2_292
  have n_d1_296 : allTree chk_31p_big 1 296 = true := allTree_succ_intro dr_31p_big_c_296 dr_31p_big_c_297
  have n_d1_298 : allTree chk_31p_big 1 298 = true := allTree_succ_intro dr_31p_big_c_298 dr_31p_big_c_299
  have n_d2_296 : allTree chk_31p_big 2 296 = true := allTree_succ_intro n_d1_296 n_d1_298
  have n_d1_300 : allTree chk_31p_big 1 300 = true := allTree_succ_intro dr_31p_big_c_300 dr_31p_big_c_301
  have n_d1_302 : allTree chk_31p_big 1 302 = true := allTree_succ_intro dr_31p_big_c_302 dr_31p_big_c_303
  have n_d2_300 : allTree chk_31p_big 2 300 = true := allTree_succ_intro n_d1_300 n_d1_302
  have n_d3_296 : allTree chk_31p_big 3 296 = true := allTree_succ_intro n_d2_296 n_d2_300
  have n_d4_288 : allTree chk_31p_big 4 288 = true := allTree_succ_intro n_d3_288 n_d3_296
  have n_d1_304 : allTree chk_31p_big 1 304 = true := allTree_succ_intro dr_31p_big_c_304 dr_31p_big_c_305
  have n_d1_306 : allTree chk_31p_big 1 306 = true := allTree_succ_intro dr_31p_big_c_306 dr_31p_big_c_307
  have n_d2_304 : allTree chk_31p_big 2 304 = true := allTree_succ_intro n_d1_304 n_d1_306
  have n_d1_308 : allTree chk_31p_big 1 308 = true := allTree_succ_intro dr_31p_big_c_308 dr_31p_big_c_309
  have n_d1_310 : allTree chk_31p_big 1 310 = true := allTree_succ_intro dr_31p_big_c_310 dr_31p_big_c_311
  have n_d2_308 : allTree chk_31p_big 2 308 = true := allTree_succ_intro n_d1_308 n_d1_310
  have n_d3_304 : allTree chk_31p_big 3 304 = true := allTree_succ_intro n_d2_304 n_d2_308
  have n_d1_312 : allTree chk_31p_big 1 312 = true := allTree_succ_intro dr_31p_big_c_312 dr_31p_big_c_313
  have n_d1_314 : allTree chk_31p_big 1 314 = true := allTree_succ_intro dr_31p_big_c_314 dr_31p_big_c_315
  have n_d2_312 : allTree chk_31p_big 2 312 = true := allTree_succ_intro n_d1_312 n_d1_314
  have n_d1_316 : allTree chk_31p_big 1 316 = true := allTree_succ_intro dr_31p_big_c_316 dr_31p_big_c_317
  have n_d1_318 : allTree chk_31p_big 1 318 = true := allTree_succ_intro dr_31p_big_c_318 dr_31p_big_c_319
  have n_d2_316 : allTree chk_31p_big 2 316 = true := allTree_succ_intro n_d1_316 n_d1_318
  have n_d3_312 : allTree chk_31p_big 3 312 = true := allTree_succ_intro n_d2_312 n_d2_316
  have n_d4_304 : allTree chk_31p_big 4 304 = true := allTree_succ_intro n_d3_304 n_d3_312
  have n_d5_288 : allTree chk_31p_big 5 288 = true := allTree_succ_intro n_d4_288 n_d4_304
  have n_d6_256 : allTree chk_31p_big 6 256 = true := allTree_succ_intro n_d5_256 n_d5_288
  have n_d1_320 : allTree chk_31p_big 1 320 = true := allTree_succ_intro dr_31p_big_c_320 dr_31p_big_c_321
  have n_d1_322 : allTree chk_31p_big 1 322 = true := allTree_succ_intro dr_31p_big_c_322 dr_31p_big_c_323
  have n_d2_320 : allTree chk_31p_big 2 320 = true := allTree_succ_intro n_d1_320 n_d1_322
  have n_d1_324 : allTree chk_31p_big 1 324 = true := allTree_succ_intro dr_31p_big_c_324 dr_31p_big_c_325
  have n_d1_326 : allTree chk_31p_big 1 326 = true := allTree_succ_intro dr_31p_big_c_326 dr_31p_big_c_327
  have n_d2_324 : allTree chk_31p_big 2 324 = true := allTree_succ_intro n_d1_324 n_d1_326
  have n_d3_320 : allTree chk_31p_big 3 320 = true := allTree_succ_intro n_d2_320 n_d2_324
  have n_d1_328 : allTree chk_31p_big 1 328 = true := allTree_succ_intro dr_31p_big_c_328 dr_31p_big_c_329
  have n_d1_330 : allTree chk_31p_big 1 330 = true := allTree_succ_intro dr_31p_big_c_330 dr_31p_big_c_331
  have n_d2_328 : allTree chk_31p_big 2 328 = true := allTree_succ_intro n_d1_328 n_d1_330
  have n_d1_332 : allTree chk_31p_big 1 332 = true := allTree_succ_intro dr_31p_big_c_332 dr_31p_big_c_333
  have n_d1_334 : allTree chk_31p_big 1 334 = true := allTree_succ_intro dr_31p_big_c_334 dr_31p_big_c_335
  have n_d2_332 : allTree chk_31p_big 2 332 = true := allTree_succ_intro n_d1_332 n_d1_334
  have n_d3_328 : allTree chk_31p_big 3 328 = true := allTree_succ_intro n_d2_328 n_d2_332
  have n_d4_320 : allTree chk_31p_big 4 320 = true := allTree_succ_intro n_d3_320 n_d3_328
  have n_d1_336 : allTree chk_31p_big 1 336 = true := allTree_succ_intro dr_31p_big_c_336 dr_31p_big_emp_d0_337
  have n_d2_336 : allTree chk_31p_big 2 336 = true := allTree_succ_intro n_d1_336 dr_31p_big_emp_d1_338
  have n_d3_336 : allTree chk_31p_big 3 336 = true := allTree_succ_intro n_d2_336 dr_31p_big_emp_d2_340
  have n_d4_336 : allTree chk_31p_big 4 336 = true := allTree_succ_intro n_d3_336 dr_31p_big_emp_d3_344
  have n_d5_320 : allTree chk_31p_big 5 320 = true := allTree_succ_intro n_d4_320 n_d4_336
  have n_d6_320 : allTree chk_31p_big 6 320 = true := allTree_succ_intro n_d5_320 dr_31p_big_emp_d5_352
  have n_d7_256 : allTree chk_31p_big 7 256 = true := allTree_succ_intro n_d6_256 n_d6_320
  have n_d8_256 : allTree chk_31p_big 8 256 = true := allTree_succ_intro n_d7_256 dr_31p_big_emp_d7_384
  have n_d9_0 : allTree chk_31p_big 9 0 = true := allTree_succ_intro n_d8_0 n_d8_256
  exact n_d9_0

private def ksB_31p_sm0 : List (ℕ × ℕ) := [(2, 2), (3, 2), (4, 2), (5, 2), (6, 2), (7, 2), (8, 2), (9, 2), (10, 2), (11, 2), (12, 2), (13, 2), (14, 2), (15, 2), (16, 2), (17, 2), (18, 2), (19, 2), (20, 2), (21, 2), (22, 134), (23, 20), (24, 12), (25, 9), (26, 7), (27, 6), (28, 5), (29, 5), (30, 4), (31, 4), (32, 4), (33, 3)]
private lemma ksB_31p_sm0_sort : strictSorted (ksB_31p_sm0.map Prod.fst) = true := by decide
private lemma ksB_31p_sm0_ok : ksB_31p_sm0.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 31 true kb.2 kb.1) = true := by decide

private def chk_31p_sm0 (j : ℕ) : Bool := checkDRChunk 31 true mac_31p ksB_31p_sm0 16 5 (j * 2 ^ 5)
private lemma dr_31p_sm0_c_0 : allTree chk_31p_sm0 0 0 = true := by decide
private lemma dr_31p_sm0_c_1 : allTree chk_31p_sm0 0 1 = true := by decide
private lemma dr_31p_sm0_c_2 : allTree chk_31p_sm0 0 2 = true := by decide
private lemma dr_31p_sm0_emp_d0_3 : allTree chk_31p_sm0 0 3 = true := by decide
private lemma dr_31p_sm0_chunks_ok : allTree chk_31p_sm0 2 0 = true := by
  have n_d1_0 : allTree chk_31p_sm0 1 0 = true := allTree_succ_intro dr_31p_sm0_c_0 dr_31p_sm0_c_1
  have n_d1_2 : allTree chk_31p_sm0 1 2 = true := allTree_succ_intro dr_31p_sm0_c_2 dr_31p_sm0_emp_d0_3
  have n_d2_0 : allTree chk_31p_sm0 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0

private def ksB_31p_sm1 : List (ℕ × ℕ) := [(34, 3), (35, 3), (36, 3), (37, 3), (38, 3), (39, 3), (40, 3), (41, 3), (42, 3), (43, 3), (44, 134), (45, 35), (46, 20), (47, 15), (48, 12), (49, 10), (50, 9), (51, 8), (52, 7), (53, 6), (54, 6), (55, 5), (56, 5), (57, 5), (58, 5), (59, 4), (60, 4), (61, 4), (62, 4), (63, 4), (64, 4), (65, 4)]
private lemma ksB_31p_sm1_sort : strictSorted (ksB_31p_sm1.map Prod.fst) = true := by decide
private lemma ksB_31p_sm1_ok : ksB_31p_sm1.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 31 true kb.2 kb.1) = true := by decide

private def chk_31p_sm1 (j : ℕ) : Bool := checkDRChunk 31 true mac_31p ksB_31p_sm1 16 5 (j * 2 ^ 5)
private lemma dr_31p_sm1_c_0 : allTree chk_31p_sm1 0 0 = true := by decide
private lemma dr_31p_sm1_c_1 : allTree chk_31p_sm1 0 1 = true := by decide
private lemma dr_31p_sm1_c_2 : allTree chk_31p_sm1 0 2 = true := by decide
private lemma dr_31p_sm1_emp_d0_3 : allTree chk_31p_sm1 0 3 = true := by decide
private lemma dr_31p_sm1_chunks_ok : allTree chk_31p_sm1 2 0 = true := by
  have n_d1_0 : allTree chk_31p_sm1 1 0 = true := allTree_succ_intro dr_31p_sm1_c_0 dr_31p_sm1_c_1
  have n_d1_2 : allTree chk_31p_sm1 1 2 = true := allTree_succ_intro dr_31p_sm1_c_2 dr_31p_sm1_emp_d0_3
  have n_d2_0 : allTree chk_31p_sm1 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0

private def ksB_31p_sm2 : List (ℕ × ℕ) := [(66, 134), (67, 46), (68, 28), (69, 20), (70, 16), (71, 14), (72, 12), (73, 10), (74, 9), (75, 9), (76, 8), (77, 7), (78, 7), (79, 6), (80, 6), (81, 6), (82, 6), (83, 5), (84, 5), (85, 5), (86, 5), (87, 5), (88, 134), (89, 55), (90, 35), (91, 26), (92, 20), (93, 17), (94, 15), (95, 13), (96, 12), (97, 11)]
private lemma ksB_31p_sm2_sort : strictSorted (ksB_31p_sm2.map Prod.fst) = true := by decide
private lemma ksB_31p_sm2_ok : ksB_31p_sm2.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 31 true kb.2 kb.1) = true := by decide

private def chk_31p_sm2 (j : ℕ) : Bool := checkDRChunk 31 true mac_31p ksB_31p_sm2 16 5 (j * 2 ^ 5)
private lemma dr_31p_sm2_c_0 : allTree chk_31p_sm2 0 0 = true := by decide
private lemma dr_31p_sm2_c_1 : allTree chk_31p_sm2 0 1 = true := by decide
private lemma dr_31p_sm2_c_2 : allTree chk_31p_sm2 0 2 = true := by decide
private lemma dr_31p_sm2_emp_d0_3 : allTree chk_31p_sm2 0 3 = true := by decide
private lemma dr_31p_sm2_chunks_ok : allTree chk_31p_sm2 2 0 = true := by
  have n_d1_0 : allTree chk_31p_sm2 1 0 = true := allTree_succ_intro dr_31p_sm2_c_0 dr_31p_sm2_c_1
  have n_d1_2 : allTree chk_31p_sm2 1 2 = true := allTree_succ_intro dr_31p_sm2_c_2 dr_31p_sm2_emp_d0_3
  have n_d2_0 : allTree chk_31p_sm2 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0

private def ksB_31p_sm3 : List (ℕ × ℕ) := [(98, 10), (99, 9), (100, 9), (101, 8), (102, 8), (103, 7), (104, 7), (105, 7), (106, 6), (107, 6), (108, 6), (109, 6), (110, 134), (111, 62), (112, 41), (113, 30), (114, 24), (115, 20), (116, 18), (117, 16), (118, 14), (119, 13), (120, 12), (121, 11), (122, 10), (123, 10), (124, 9), (125, 9), (126, 8), (127, 8), (128, 7), (129, 7)]
private lemma ksB_31p_sm3_sort : strictSorted (ksB_31p_sm3.map Prod.fst) = true := by decide
private lemma ksB_31p_sm3_ok : ksB_31p_sm3.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 31 true kb.2 kb.1) = true := by decide

private def chk_31p_sm3 (j : ℕ) : Bool := checkDRChunk 31 true mac_31p ksB_31p_sm3 16 5 (j * 2 ^ 5)
private lemma dr_31p_sm3_c_0 : allTree chk_31p_sm3 0 0 = true := by decide
private lemma dr_31p_sm3_c_1 : allTree chk_31p_sm3 0 1 = true := by decide
private lemma dr_31p_sm3_c_2 : allTree chk_31p_sm3 0 2 = true := by decide
private lemma dr_31p_sm3_emp_d0_3 : allTree chk_31p_sm3 0 3 = true := by decide
private lemma dr_31p_sm3_chunks_ok : allTree chk_31p_sm3 2 0 = true := by
  have n_d1_0 : allTree chk_31p_sm3 1 0 = true := allTree_succ_intro dr_31p_sm3_c_0 dr_31p_sm3_c_1
  have n_d1_2 : allTree chk_31p_sm3 1 2 = true := allTree_succ_intro dr_31p_sm3_c_2 dr_31p_sm3_emp_d0_3
  have n_d2_0 : allTree chk_31p_sm3 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0

private def ksB_31p_sm4 : List (ℕ × ℕ) := [(130, 7), (132, 134), (133, 68), (134, 46), (135, 35), (136, 28), (137, 24), (138, 20), (139, 18), (140, 16), (141, 15), (142, 14), (143, 13), (144, 12), (145, 11), (146, 10), (147, 10), (148, 9), (149, 9), (150, 9), (151, 8), (152, 8), (154, 134), (155, 73), (156, 50), (157, 39), (158, 32), (159, 27), (160, 23), (161, 20), (162, 18), (163, 17)]
private lemma ksB_31p_sm4_sort : strictSorted (ksB_31p_sm4.map Prod.fst) = true := by decide
private lemma ksB_31p_sm4_ok : ksB_31p_sm4.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 31 true kb.2 kb.1) = true := by decide

private def chk_31p_sm4 (j : ℕ) : Bool := checkDRChunk 31 true mac_31p ksB_31p_sm4 16 5 (j * 2 ^ 5)
private lemma dr_31p_sm4_c_0 : allTree chk_31p_sm4 0 0 = true := by decide
private lemma dr_31p_sm4_c_1 : allTree chk_31p_sm4 0 1 = true := by decide
private lemma dr_31p_sm4_c_2 : allTree chk_31p_sm4 0 2 = true := by decide
private lemma dr_31p_sm4_emp_d0_3 : allTree chk_31p_sm4 0 3 = true := by decide
private lemma dr_31p_sm4_chunks_ok : allTree chk_31p_sm4 2 0 = true := by
  have n_d1_0 : allTree chk_31p_sm4 1 0 = true := allTree_succ_intro dr_31p_sm4_c_0 dr_31p_sm4_c_1
  have n_d1_2 : allTree chk_31p_sm4 1 2 = true := allTree_succ_intro dr_31p_sm4_c_2 dr_31p_sm4_emp_d0_3
  have n_d2_0 : allTree chk_31p_sm4 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0

private def ksB_31p_sm5 : List (ℕ × ℕ) := [(164, 15), (165, 14), (166, 13), (167, 12), (168, 12), (169, 11), (170, 11), (171, 10), (172, 10), (173, 9), (174, 9), (176, 134), (177, 77), (178, 55), (179, 42), (180, 35), (181, 29), (182, 26), (183, 23), (184, 20), (185, 19), (186, 17), (187, 16), (188, 15), (189, 14), (190, 13), (191, 12), (192, 12), (193, 11), (194, 11), (195, 10), (196, 10)]
private lemma ksB_31p_sm5_sort : strictSorted (ksB_31p_sm5.map Prod.fst) = true := by decide
private lemma ksB_31p_sm5_ok : ksB_31p_sm5.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 31 true kb.2 kb.1) = true := by decide

private def chk_31p_sm5 (j : ℕ) : Bool := checkDRChunk 31 true mac_31p ksB_31p_sm5 16 5 (j * 2 ^ 5)
private lemma dr_31p_sm5_c_0 : allTree chk_31p_sm5 0 0 = true := by decide
private lemma dr_31p_sm5_c_1 : allTree chk_31p_sm5 0 1 = true := by decide
private lemma dr_31p_sm5_c_2 : allTree chk_31p_sm5 0 2 = true := by decide
private lemma dr_31p_sm5_emp_d0_3 : allTree chk_31p_sm5 0 3 = true := by decide
private lemma dr_31p_sm5_chunks_ok : allTree chk_31p_sm5 2 0 = true := by
  have n_d1_0 : allTree chk_31p_sm5 1 0 = true := allTree_succ_intro dr_31p_sm5_c_0 dr_31p_sm5_c_1
  have n_d1_2 : allTree chk_31p_sm5 1 2 = true := allTree_succ_intro dr_31p_sm5_c_2 dr_31p_sm5_emp_d0_3
  have n_d2_0 : allTree chk_31p_sm5 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0

private def ksB_31p_sm6 : List (ℕ × ℕ) := [(197, 394), (198, 134), (199, 81), (200, 58), (201, 46), (202, 38), (203, 32), (204, 28), (205, 25), (206, 22), (207, 20), (208, 19), (209, 17), (210, 16), (211, 15), (212, 14), (213, 14), (214, 13), (215, 12), (216, 12), (217, 11), (218, 11), (219, 329), (220, 134), (221, 84), (222, 62), (223, 49), (224, 41), (225, 35), (226, 30), (227, 27), (228, 24)]
private lemma ksB_31p_sm6_sort : strictSorted (ksB_31p_sm6.map Prod.fst) = true := by decide
private lemma ksB_31p_sm6_ok : ksB_31p_sm6.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 31 true kb.2 kb.1) = true := by decide

private def chk_31p_sm6 (j : ℕ) : Bool := checkDRChunk 31 true mac_31p ksB_31p_sm6 16 5 (j * 2 ^ 5)
private lemma dr_31p_sm6_c_0 : allTree chk_31p_sm6 0 0 = true := by decide
private lemma dr_31p_sm6_c_1 : allTree chk_31p_sm6 0 1 = true := by decide
private lemma dr_31p_sm6_c_2 : allTree chk_31p_sm6 0 2 = true := by decide
private lemma dr_31p_sm6_c_3 : allTree chk_31p_sm6 0 3 = true := by decide
private lemma dr_31p_sm6_c_4 : allTree chk_31p_sm6 0 4 = true := by decide
private lemma dr_31p_sm6_c_5 : allTree chk_31p_sm6 0 5 = true := by decide
private lemma dr_31p_sm6_c_6 : allTree chk_31p_sm6 0 6 = true := by decide
private lemma dr_31p_sm6_emp_d0_7 : allTree chk_31p_sm6 0 7 = true := by decide
private lemma dr_31p_sm6_chunks_ok : allTree chk_31p_sm6 3 0 = true := by
  have n_d1_0 : allTree chk_31p_sm6 1 0 = true := allTree_succ_intro dr_31p_sm6_c_0 dr_31p_sm6_c_1
  have n_d1_2 : allTree chk_31p_sm6 1 2 = true := allTree_succ_intro dr_31p_sm6_c_2 dr_31p_sm6_c_3
  have n_d2_0 : allTree chk_31p_sm6 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_31p_sm6 1 4 = true := allTree_succ_intro dr_31p_sm6_c_4 dr_31p_sm6_c_5
  have n_d1_6 : allTree chk_31p_sm6 1 6 = true := allTree_succ_intro dr_31p_sm6_c_6 dr_31p_sm6_emp_d0_7
  have n_d2_4 : allTree chk_31p_sm6 2 4 = true := allTree_succ_intro n_d1_4 n_d1_6
  have n_d3_0 : allTree chk_31p_sm6 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  exact n_d3_0

private def ksB_31p_sm7 : List (ℕ × ℕ) := [(229, 22), (230, 20), (231, 19), (232, 18), (233, 17), (234, 16), (235, 15), (236, 14), (237, 13), (238, 13), (239, 12), (240, 12), (241, 290), (242, 134), (243, 87), (244, 65), (245, 52), (246, 43), (247, 37), (248, 33), (249, 29), (250, 26)]
private lemma ksB_31p_sm7_sort : strictSorted (ksB_31p_sm7.map Prod.fst) = true := by decide
private lemma ksB_31p_sm7_ok : ksB_31p_sm7.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 31 true kb.2 kb.1) = true := by decide

private def chk_31p_sm7 (j : ℕ) : Bool := checkDRChunk 31 true mac_31p ksB_31p_sm7 16 5 (j * 2 ^ 5)
private lemma dr_31p_sm7_c_0 : allTree chk_31p_sm7 0 0 = true := by decide
private lemma dr_31p_sm7_c_1 : allTree chk_31p_sm7 0 1 = true := by decide
private lemma dr_31p_sm7_c_2 : allTree chk_31p_sm7 0 2 = true := by decide
private lemma dr_31p_sm7_c_3 : allTree chk_31p_sm7 0 3 = true := by decide
private lemma dr_31p_sm7_c_4 : allTree chk_31p_sm7 0 4 = true := by decide
private lemma dr_31p_sm7_emp_d0_5 : allTree chk_31p_sm7 0 5 = true := by decide
private lemma dr_31p_sm7_emp_d1_6 : allTree chk_31p_sm7 1 6 = true := by decide
private lemma dr_31p_sm7_chunks_ok : allTree chk_31p_sm7 3 0 = true := by
  have n_d1_0 : allTree chk_31p_sm7 1 0 = true := allTree_succ_intro dr_31p_sm7_c_0 dr_31p_sm7_c_1
  have n_d1_2 : allTree chk_31p_sm7 1 2 = true := allTree_succ_intro dr_31p_sm7_c_2 dr_31p_sm7_c_3
  have n_d2_0 : allTree chk_31p_sm7 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_31p_sm7 1 4 = true := allTree_succ_intro dr_31p_sm7_c_4 dr_31p_sm7_emp_d0_5
  have n_d2_4 : allTree chk_31p_sm7 2 4 = true := allTree_succ_intro n_d1_4 dr_31p_sm7_emp_d1_6
  have n_d3_0 : allTree chk_31p_sm7 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  exact n_d3_0
private def cov_31p_fn : ℕ → Bool := checkKsCover 2 250 [ksB_31p_big, ksB_31p_sm0, ksB_31p_sm1, ksB_31p_sm2, ksB_31p_sm3, ksB_31p_sm4, ksB_31p_sm5, ksB_31p_sm6, ksB_31p_sm7]
private lemma cov_31p_c0 : allTree cov_31p_fn 6 0 = true := by decide
private lemma cov_31p_c1 : allTree cov_31p_fn 6 64 = true := by decide
private lemma cov_31p_c2 : allTree cov_31p_fn 6 128 = true := by decide
private lemma cov_31p_c3 : allTree cov_31p_fn 6 192 = true := by decide
private lemma cov_31p_c4 : allTree cov_31p_fn 6 256 = true := by decide
private lemma cov_31p_c5 : allTree cov_31p_fn 6 320 = true := by decide
private lemma cov_31p_c6 : allTree cov_31p_fn 6 384 = true := by decide
private lemma cov_31p_c7 : allTree cov_31p_fn 6 448 = true := by decide

private lemma cov_31p_ok : allTree cov_31p_fn 9 0 = true := by
  have g0 := allTree_succ_intro cov_31p_c0 cov_31p_c1
  have g1 := allTree_succ_intro cov_31p_c2 cov_31p_c3
  have g2 := allTree_succ_intro cov_31p_c4 cov_31p_c5
  have g3 := allTree_succ_intro cov_31p_c6 cov_31p_c7
  exact allTree_succ_intro (allTree_succ_intro g0 g1) (allTree_succ_intro g2 g3)


private lemma dr_31p_range_empty :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 31 1 k → False := by
  intro k hk_lo hk_hi c
  obtain ⟨L, hL_mem, ⟨k', B⟩, hkb_mem, hfst⟩ :=
    checkKsCover_mem (sublists := [ksB_31p_big, ksB_31p_sm0, ksB_31p_sm1, ksB_31p_sm2, ksB_31p_sm3, ksB_31p_sm4, ksB_31p_sm5, ksB_31p_sm6, ksB_31p_sm7]) cov_31p_ok hk_lo hk_hi (by omega)
  dsimp at hfst; subst hfst
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL_mem
  rcases hL_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkDRList_sound (a := 31) (k_hi := 250) (dOdd := 5) (dChunks := 9)
      (b := 1) (macT := mac_31p) (ksB := ksB_31p_big) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_31p check_mac_31p ksB_31p_big_sort ksB_31p_big_ok dr_31p_big_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 31) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := 1) (macT := mac_31p) (ksB := ksB_31p_sm0) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_31p check_mac_31p ksB_31p_sm0_sort ksB_31p_sm0_ok dr_31p_sm0_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 31) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := 1) (macT := mac_31p) (ksB := ksB_31p_sm1) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_31p check_mac_31p ksB_31p_sm1_sort ksB_31p_sm1_ok dr_31p_sm1_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 31) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := 1) (macT := mac_31p) (ksB := ksB_31p_sm2) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_31p check_mac_31p ksB_31p_sm2_sort ksB_31p_sm2_ok dr_31p_sm2_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 31) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := 1) (macT := mac_31p) (ksB := ksB_31p_sm3) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_31p check_mac_31p ksB_31p_sm3_sort ksB_31p_sm3_ok dr_31p_sm3_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 31) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := 1) (macT := mac_31p) (ksB := ksB_31p_sm4) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_31p check_mac_31p ksB_31p_sm4_sort ksB_31p_sm4_ok dr_31p_sm4_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 31) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := 1) (macT := mac_31p) (ksB := ksB_31p_sm5) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_31p check_mac_31p ksB_31p_sm5_sort ksB_31p_sm5_ok dr_31p_sm5_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 31) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := 1) (macT := mac_31p) (ksB := ksB_31p_sm6) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_31p check_mac_31p ksB_31p_sm6_sort ksB_31p_sm6_ok dr_31p_sm6_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 31) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := 1) (macT := mac_31p) (ksB := ksB_31p_sm7) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_31p check_mac_31p ksB_31p_sm7_sort ksB_31p_sm7_ok dr_31p_sm7_chunks_ok hkb_mem c

private def mac_31m (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) ((4, 1847042, 6959)) ((3, 119164, 1379))) (cond (Nat.ble r 6) ((5, 114516604, 2221227)) ((3, 119164, 3239)))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) ((6, 1775007362, 62162517)) ((5, 114516604, 4904215))) (cond (Nat.ble r 14) ((5, 114516604, 5799867)) ((3, 119164, 6959))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) ((4, 1847042, 122403)) ((3, 119164, 8827))) (cond (Nat.ble r 22) ((5, 114516604, 9378515)) ((3, 119164, 10687)))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) ((4, 1847042, 180125)) ((3, 119164, 12551))) (cond (Nat.ble r 30) ((3, 119164, 13483)) ((1, 124, 15)))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) ((2, 3844, 495)) ((3, 59582, 8137))) (cond (Nat.ble r 38) ((5, 57258302, 8267901)) ((3, 59582, 9067)))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) ((4, 3694084, 591131)) ((5, 57258302, 9609395))) (cond (Nat.ble r 46) ((5, 57258302, 10057221)) ((3, 59582, 10927))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) ((4, 3694084, 706567)) ((5, 57258302, 11398653))) (cond (Nat.ble r 54) ((7, 55025228222, 11384529977)) ((5, 57258302, 12292383)))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) ((4, 3694084, 822011)) ((5, 57258302, 13188035))) (cond (Nat.ble r 62) ((5, 57258302, 13635861)) ((3, 59582, 14647))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) ((2, 7688, 1951)) ((3, 59582, 15585))) (cond (Nat.ble r 70) ((5, 57258302, 15425189)) ((3, 59582, 16515)))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) ((4, 7388168, 2105783)) ((5, 57258302, 16766683))) (cond (Nat.ble r 78) ((5, 57258302, 17214509)) ((3, 59582, 18375))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) ((2, 15376, 4863)) ((3, 59582, 19309))) (cond (Nat.ble r 86) ((5, 57258302, 19003833)) ((3, 59582, 20239)))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) ((2, 30752, 10687)) ((3, 59582, 21171))) (cond (Nat.ble r 94) ((3, 59582, 21637)) ((1, 62, 23)))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) ((1, 3968, 1503)) ((2, 1922, 743))) (cond (Nat.ble r 102) ((4, 1847042, 728467)) ((2, 1922, 773)))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) ((3, 476656, 195439)) ((4, 1847042, 771741))) (cond (Nat.ble r 110) ((4, 1847042, 786187)) ((2, 1922, 833))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) ((3, 238328, 105167)) ((4, 1847042, 829459))) (cond (Nat.ble r 118) ((6, 1775007362, 810994743)) ((4, 1847042, 858289)))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) ((3, 238328, 112615)) ((4, 1847042, 887181))) (cond (Nat.ble r 126) ((4, 1847042, 901627)) ((2, 1922, 953)))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) ((3, 119164, 60031)) ((4, 1847042, 944895))) (cond (Nat.ble r 134) ((6, 1775007362, 921932699)) ((4, 1847042, 973725)))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) ((5, 114516604, 61268787)) ((6, 1775007362, 963519013))) (cond (Nat.ble r 142) ((6, 1775007362, 977401619)) ((4, 1847042, 1031385))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) ((3, 119164, 67479)) ((4, 1847042, 1060339))) (cond (Nat.ble r 150) ((6, 1775007362, 1032870663)) ((4, 1847042, 1089169)))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) ((3, 119164, 71203)) ((4, 1847042, 1118061))) (cond (Nat.ble r 158) ((4, 1847042, 1132507)) ((2, 1922, 1193)))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) ((3, 59582, 37463)) ((2, 3844, 2447))) (cond (Nat.ble r 166) ((4, 3694084, 2380455)) ((2, 3844, 2507)))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) ((5, 57258302, 37791681)) ((4, 3694084, 2467003))) (cond (Nat.ble r 174) ((4, 3694084, 2495895)) ((2, 3844, 2627))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) ((5, 57258302, 39580939)) ((4, 3694084, 2582439))) (cond (Nat.ble r 182) ((6, 3550014724, 2509493167)) ((4, 3694084, 2640099)))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) ((5, 57258302, 41370321)) ((4, 3694084, 2697883))) (cond (Nat.ble r 190) ((4, 3694084, 2726775)) ((2, 3844, 2867))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) ((3, 59582, 44911)) ((2, 7688, 5855))) (cond (Nat.ble r 198) ((4, 7388168, 5684431)) ((2, 7688, 5975)))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) ((5, 57258302, 44948969)) ((4, 7388168, 5857527))) (cond (Nat.ble r 206) ((4, 7388168, 5915311)) ((2, 7688, 6215))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) ((3, 59582, 48635)) ((2, 15376, 12671))) (cond (Nat.ble r 214) ((4, 14776336, 12292383)) ((2, 15376, 12911)))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) ((3, 59582, 50497)) ((2, 30752, 26303))) (cond (Nat.ble r 222) ((2, 61504, 53087)) ((0, 256, 223)))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) ((2, 1922, 1689)) ((1, 1984, 1759))) (cond (Nat.ble r 230) ((3, 953312, 852639)) ((1, 992, 895)))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) ((4, 1847042, 1680847)) ((3, 476656, 437487))) (cond (Nat.ble r 238) ((3, 476656, 441215)) ((1, 496, 463))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) ((4, 1847042, 1738565)) ((3, 238328, 226191))) (cond (Nat.ble r 246) ((5, 229033208, 219161087)) ((3, 238328, 229911)))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) ((4, 1847042, 1796287)) ((3, 238328, 233639))) (cond (Nat.ble r 254) ((3, 238328, 235503)) ((1, 248, 247))))))))
private lemma check_mac_31m : checkMacTable 31 false mac_31m = true := by decide
private lemma hpow_31m : fastPowR 31 10 250 < (((2 ^ 256) ^ 2) ^ 2) ^ 2 := by decide


private def ksB_31m_big : List (ℕ × ℕ) := [(109, 686), (218, 686), (240, 1570)]
private lemma ksB_31m_big_sort : strictSorted (ksB_31m_big.map Prod.fst) = true := by decide
private lemma ksB_31m_big_ok : ksB_31m_big.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 5 * 2 ^ 5)) &&
    checkBmin2048 31 false kb.2 kb.1) = true := by decide

private def chk_31m_big (j : ℕ) : Bool := checkDRChunk 31 false mac_31m ksB_31m_big 16 5 (j * 2 ^ 5)
private lemma dr_31m_big_c_0 : allTree chk_31m_big 0 0 = true := by decide
private lemma dr_31m_big_c_1 : allTree chk_31m_big 0 1 = true := by decide
private lemma dr_31m_big_c_2 : allTree chk_31m_big 0 2 = true := by decide
private lemma dr_31m_big_c_3 : allTree chk_31m_big 0 3 = true := by decide
private lemma dr_31m_big_c_4 : allTree chk_31m_big 0 4 = true := by decide
private lemma dr_31m_big_c_5 : allTree chk_31m_big 0 5 = true := by decide
private lemma dr_31m_big_c_6 : allTree chk_31m_big 0 6 = true := by decide
private lemma dr_31m_big_c_7 : allTree chk_31m_big 0 7 = true := by decide
private lemma dr_31m_big_c_8 : allTree chk_31m_big 0 8 = true := by decide
private lemma dr_31m_big_c_9 : allTree chk_31m_big 0 9 = true := by decide
private lemma dr_31m_big_c_10 : allTree chk_31m_big 0 10 = true := by decide
private lemma dr_31m_big_c_11 : allTree chk_31m_big 0 11 = true := by decide
private lemma dr_31m_big_c_12 : allTree chk_31m_big 0 12 = true := by decide
private lemma dr_31m_big_c_13 : allTree chk_31m_big 0 13 = true := by decide
private lemma dr_31m_big_c_14 : allTree chk_31m_big 0 14 = true := by decide
private lemma dr_31m_big_c_15 : allTree chk_31m_big 0 15 = true := by decide
private lemma dr_31m_big_c_16 : allTree chk_31m_big 0 16 = true := by decide
private lemma dr_31m_big_c_17 : allTree chk_31m_big 0 17 = true := by decide
private lemma dr_31m_big_c_18 : allTree chk_31m_big 0 18 = true := by decide
private lemma dr_31m_big_c_19 : allTree chk_31m_big 0 19 = true := by decide
private lemma dr_31m_big_c_20 : allTree chk_31m_big 0 20 = true := by decide
private lemma dr_31m_big_c_21 : allTree chk_31m_big 0 21 = true := by decide
private lemma dr_31m_big_c_22 : allTree chk_31m_big 0 22 = true := by decide
private lemma dr_31m_big_c_23 : allTree chk_31m_big 0 23 = true := by decide
private lemma dr_31m_big_c_24 : allTree chk_31m_big 0 24 = true := by decide
private lemma dr_31m_big_emp_d0_25 : allTree chk_31m_big 0 25 = true := by decide
private lemma dr_31m_big_emp_d1_26 : allTree chk_31m_big 1 26 = true := by decide
private lemma dr_31m_big_emp_d2_28 : allTree chk_31m_big 2 28 = true := by decide
private lemma dr_31m_big_chunks_ok : allTree chk_31m_big 5 0 = true := by
  have n_d1_0 : allTree chk_31m_big 1 0 = true := allTree_succ_intro dr_31m_big_c_0 dr_31m_big_c_1
  have n_d1_2 : allTree chk_31m_big 1 2 = true := allTree_succ_intro dr_31m_big_c_2 dr_31m_big_c_3
  have n_d2_0 : allTree chk_31m_big 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_31m_big 1 4 = true := allTree_succ_intro dr_31m_big_c_4 dr_31m_big_c_5
  have n_d1_6 : allTree chk_31m_big 1 6 = true := allTree_succ_intro dr_31m_big_c_6 dr_31m_big_c_7
  have n_d2_4 : allTree chk_31m_big 2 4 = true := allTree_succ_intro n_d1_4 n_d1_6
  have n_d3_0 : allTree chk_31m_big 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  have n_d1_8 : allTree chk_31m_big 1 8 = true := allTree_succ_intro dr_31m_big_c_8 dr_31m_big_c_9
  have n_d1_10 : allTree chk_31m_big 1 10 = true := allTree_succ_intro dr_31m_big_c_10 dr_31m_big_c_11
  have n_d2_8 : allTree chk_31m_big 2 8 = true := allTree_succ_intro n_d1_8 n_d1_10
  have n_d1_12 : allTree chk_31m_big 1 12 = true := allTree_succ_intro dr_31m_big_c_12 dr_31m_big_c_13
  have n_d1_14 : allTree chk_31m_big 1 14 = true := allTree_succ_intro dr_31m_big_c_14 dr_31m_big_c_15
  have n_d2_12 : allTree chk_31m_big 2 12 = true := allTree_succ_intro n_d1_12 n_d1_14
  have n_d3_8 : allTree chk_31m_big 3 8 = true := allTree_succ_intro n_d2_8 n_d2_12
  have n_d4_0 : allTree chk_31m_big 4 0 = true := allTree_succ_intro n_d3_0 n_d3_8
  have n_d1_16 : allTree chk_31m_big 1 16 = true := allTree_succ_intro dr_31m_big_c_16 dr_31m_big_c_17
  have n_d1_18 : allTree chk_31m_big 1 18 = true := allTree_succ_intro dr_31m_big_c_18 dr_31m_big_c_19
  have n_d2_16 : allTree chk_31m_big 2 16 = true := allTree_succ_intro n_d1_16 n_d1_18
  have n_d1_20 : allTree chk_31m_big 1 20 = true := allTree_succ_intro dr_31m_big_c_20 dr_31m_big_c_21
  have n_d1_22 : allTree chk_31m_big 1 22 = true := allTree_succ_intro dr_31m_big_c_22 dr_31m_big_c_23
  have n_d2_20 : allTree chk_31m_big 2 20 = true := allTree_succ_intro n_d1_20 n_d1_22
  have n_d3_16 : allTree chk_31m_big 3 16 = true := allTree_succ_intro n_d2_16 n_d2_20
  have n_d1_24 : allTree chk_31m_big 1 24 = true := allTree_succ_intro dr_31m_big_c_24 dr_31m_big_emp_d0_25
  have n_d2_24 : allTree chk_31m_big 2 24 = true := allTree_succ_intro n_d1_24 dr_31m_big_emp_d1_26
  have n_d3_24 : allTree chk_31m_big 3 24 = true := allTree_succ_intro n_d2_24 dr_31m_big_emp_d2_28
  have n_d4_16 : allTree chk_31m_big 4 16 = true := allTree_succ_intro n_d3_16 n_d3_24
  have n_d5_0 : allTree chk_31m_big 5 0 = true := allTree_succ_intro n_d4_0 n_d4_16
  exact n_d5_0

private def ksB_31m_sm0 : List (ℕ × ℕ) := [(2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (9, 1), (10, 1), (11, 2), (12, 2), (13, 2), (14, 2), (15, 3), (16, 3), (17, 4), (18, 5), (19, 7), (20, 12), (21, 26), (22, 2), (23, 2), (24, 2), (25, 2), (26, 2), (27, 2), (28, 2), (29, 3), (30, 3), (31, 3), (32, 3), (33, 4)]
private lemma ksB_31m_sm0_sort : strictSorted (ksB_31m_sm0.map Prod.fst) = true := by decide
private lemma ksB_31m_sm0_ok : ksB_31m_sm0.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 31 false kb.2 kb.1) = true := by decide

private def chk_31m_sm0 (j : ℕ) : Bool := checkDRChunk 31 false mac_31m ksB_31m_sm0 16 5 (j * 2 ^ 5)
private lemma dr_31m_sm0_ok : allTree chk_31m_sm0 0 0 = true := by decide

private def ksB_31m_sm1 : List (ℕ × ℕ) := [(34, 4), (35, 5), (36, 5), (37, 6), (38, 7), (39, 9), (40, 12), (41, 16), (42, 26), (43, 66), (44, 3), (45, 3), (46, 3), (47, 3), (48, 3), (49, 4), (50, 4), (51, 4), (52, 4), (53, 5), (54, 5), (55, 6), (56, 7), (57, 7), (58, 8), (59, 10), (60, 12), (61, 14), (62, 19), (63, 26), (64, 44), (65, 133)]
private lemma ksB_31m_sm1_sort : strictSorted (ksB_31m_sm1.map Prod.fst) = true := by decide
private lemma ksB_31m_sm1_ok : ksB_31m_sm1.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 31 false kb.2 kb.1) = true := by decide

private def chk_31m_sm1 (j : ℕ) : Bool := checkDRChunk 31 false mac_31m ksB_31m_sm1 16 5 (j * 2 ^ 5)
private lemma dr_31m_sm1_c_0 : allTree chk_31m_sm1 0 0 = true := by decide
private lemma dr_31m_sm1_c_1 : allTree chk_31m_sm1 0 1 = true := by decide
private lemma dr_31m_sm1_c_2 : allTree chk_31m_sm1 0 2 = true := by decide
private lemma dr_31m_sm1_emp_d0_3 : allTree chk_31m_sm1 0 3 = true := by decide
private lemma dr_31m_sm1_chunks_ok : allTree chk_31m_sm1 2 0 = true := by
  have n_d1_0 : allTree chk_31m_sm1 1 0 = true := allTree_succ_intro dr_31m_sm1_c_0 dr_31m_sm1_c_1
  have n_d1_2 : allTree chk_31m_sm1 1 2 = true := allTree_succ_intro dr_31m_sm1_c_2 dr_31m_sm1_emp_d0_3
  have n_d2_0 : allTree chk_31m_sm1 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0

private def ksB_31m_sm2 : List (ℕ × ℕ) := [(66, 4), (67, 4), (68, 4), (69, 4), (70, 5), (71, 5), (72, 5), (73, 6), (74, 6), (75, 7), (76, 7), (77, 8), (78, 9), (79, 10), (80, 12), (81, 14), (82, 16), (83, 20), (84, 26), (85, 38), (86, 66), (87, 269), (88, 5), (89, 5), (90, 5), (91, 6), (92, 6), (93, 6), (94, 7), (95, 7), (96, 8), (97, 9)]
private lemma ksB_31m_sm2_sort : strictSorted (ksB_31m_sm2.map Prod.fst) = true := by decide
private lemma ksB_31m_sm2_ok : ksB_31m_sm2.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 31 false kb.2 kb.1) = true := by decide

private def chk_31m_sm2 (j : ℕ) : Bool := checkDRChunk 31 false mac_31m ksB_31m_sm2 16 5 (j * 2 ^ 5)
private lemma dr_31m_sm2_c_0 : allTree chk_31m_sm2 0 0 = true := by decide
private lemma dr_31m_sm2_c_1 : allTree chk_31m_sm2 0 1 = true := by decide
private lemma dr_31m_sm2_c_2 : allTree chk_31m_sm2 0 2 = true := by decide
private lemma dr_31m_sm2_c_3 : allTree chk_31m_sm2 0 3 = true := by decide
private lemma dr_31m_sm2_c_4 : allTree chk_31m_sm2 0 4 = true := by decide
private lemma dr_31m_sm2_emp_d0_5 : allTree chk_31m_sm2 0 5 = true := by decide
private lemma dr_31m_sm2_emp_d1_6 : allTree chk_31m_sm2 1 6 = true := by decide
private lemma dr_31m_sm2_chunks_ok : allTree chk_31m_sm2 3 0 = true := by
  have n_d1_0 : allTree chk_31m_sm2 1 0 = true := allTree_succ_intro dr_31m_sm2_c_0 dr_31m_sm2_c_1
  have n_d1_2 : allTree chk_31m_sm2 1 2 = true := allTree_succ_intro dr_31m_sm2_c_2 dr_31m_sm2_c_3
  have n_d2_0 : allTree chk_31m_sm2 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_31m_sm2 1 4 = true := allTree_succ_intro dr_31m_sm2_c_4 dr_31m_sm2_emp_d0_5
  have n_d2_4 : allTree chk_31m_sm2 2 4 = true := allTree_succ_intro n_d1_4 dr_31m_sm2_emp_d1_6
  have n_d3_0 : allTree chk_31m_sm2 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  exact n_d3_0

private def ksB_31m_sm3 : List (ℕ × ℕ) := [(98, 9), (99, 10), (100, 12), (101, 13), (102, 15), (103, 18), (104, 21), (105, 26), (106, 35), (107, 51), (108, 95), (110, 6), (111, 6), (112, 7), (113, 7), (114, 7), (115, 8), (116, 8), (117, 9), (118, 10), (119, 11), (120, 12), (121, 13), (122, 14), (123, 16), (124, 19), (125, 22), (126, 26), (127, 33), (128, 44), (129, 66), (130, 133)]
private lemma ksB_31m_sm3_sort : strictSorted (ksB_31m_sm3.map Prod.fst) = true := by decide
private lemma ksB_31m_sm3_ok : ksB_31m_sm3.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 31 false kb.2 kb.1) = true := by decide

private def chk_31m_sm3 (j : ℕ) : Bool := checkDRChunk 31 false mac_31m ksB_31m_sm3 16 5 (j * 2 ^ 5)
private lemma dr_31m_sm3_c_0 : allTree chk_31m_sm3 0 0 = true := by decide
private lemma dr_31m_sm3_c_1 : allTree chk_31m_sm3 0 1 = true := by decide
private lemma dr_31m_sm3_c_2 : allTree chk_31m_sm3 0 2 = true := by decide
private lemma dr_31m_sm3_emp_d0_3 : allTree chk_31m_sm3 0 3 = true := by decide
private lemma dr_31m_sm3_chunks_ok : allTree chk_31m_sm3 2 0 = true := by
  have n_d1_0 : allTree chk_31m_sm3 1 0 = true := allTree_succ_intro dr_31m_sm3_c_0 dr_31m_sm3_c_1
  have n_d1_2 : allTree chk_31m_sm3 1 2 = true := allTree_succ_intro dr_31m_sm3_c_2 dr_31m_sm3_emp_d0_3
  have n_d2_0 : allTree chk_31m_sm3 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0

private def ksB_31m_sm4 : List (ℕ × ℕ) := [(131, 7), (132, 7), (133, 7), (134, 8), (135, 8), (136, 9), (137, 9), (138, 10), (139, 11), (140, 12), (141, 13), (142, 14), (143, 15), (144, 17), (145, 19), (146, 22), (147, 26), (148, 32), (149, 40), (150, 54), (151, 85), (152, 187), (153, 8), (154, 8), (155, 9), (156, 9), (157, 10), (158, 10), (159, 11), (160, 12), (161, 12), (162, 14)]
private lemma ksB_31m_sm4_sort : strictSorted (ksB_31m_sm4.map Prod.fst) = true := by decide
private lemma ksB_31m_sm4_ok : ksB_31m_sm4.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 31 false kb.2 kb.1) = true := by decide

private def chk_31m_sm4 (j : ℕ) : Bool := checkDRChunk 31 false mac_31m ksB_31m_sm4 16 5 (j * 2 ^ 5)
private lemma dr_31m_sm4_c_0 : allTree chk_31m_sm4 0 0 = true := by decide
private lemma dr_31m_sm4_c_1 : allTree chk_31m_sm4 0 1 = true := by decide
private lemma dr_31m_sm4_c_2 : allTree chk_31m_sm4 0 2 = true := by decide
private lemma dr_31m_sm4_emp_d0_3 : allTree chk_31m_sm4 0 3 = true := by decide
private lemma dr_31m_sm4_chunks_ok : allTree chk_31m_sm4 2 0 = true := by
  have n_d1_0 : allTree chk_31m_sm4 1 0 = true := allTree_succ_intro dr_31m_sm4_c_0 dr_31m_sm4_c_1
  have n_d1_2 : allTree chk_31m_sm4 1 2 = true := allTree_succ_intro dr_31m_sm4_c_2 dr_31m_sm4_emp_d0_3
  have n_d2_0 : allTree chk_31m_sm4 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0

private def ksB_31m_sm5 : List (ℕ × ℕ) := [(163, 15), (164, 16), (165, 18), (166, 20), (167, 23), (168, 26), (169, 31), (170, 38), (171, 48), (172, 66), (173, 107), (174, 269), (175, 9), (176, 9), (177, 10), (178, 10), (179, 11), (180, 12), (181, 12), (182, 13), (183, 14), (184, 15), (185, 17), (186, 19), (187, 21), (188, 23), (189, 26), (190, 30), (191, 36), (192, 44), (193, 57), (194, 80)]
private lemma ksB_31m_sm5_sort : strictSorted (ksB_31m_sm5.map Prod.fst) = true := by decide
private lemma ksB_31m_sm5_ok : ksB_31m_sm5.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 31 false kb.2 kb.1) = true := by decide

private def chk_31m_sm5 (j : ℕ) : Bool := checkDRChunk 31 false mac_31m ksB_31m_sm5 16 5 (j * 2 ^ 5)
private lemma dr_31m_sm5_c_0 : allTree chk_31m_sm5 0 0 = true := by decide
private lemma dr_31m_sm5_c_1 : allTree chk_31m_sm5 0 1 = true := by decide
private lemma dr_31m_sm5_c_2 : allTree chk_31m_sm5 0 2 = true := by decide
private lemma dr_31m_sm5_c_3 : allTree chk_31m_sm5 0 3 = true := by decide
private lemma dr_31m_sm5_c_4 : allTree chk_31m_sm5 0 4 = true := by decide
private lemma dr_31m_sm5_emp_d0_5 : allTree chk_31m_sm5 0 5 = true := by decide
private lemma dr_31m_sm5_emp_d1_6 : allTree chk_31m_sm5 1 6 = true := by decide
private lemma dr_31m_sm5_chunks_ok : allTree chk_31m_sm5 3 0 = true := by
  have n_d1_0 : allTree chk_31m_sm5 1 0 = true := allTree_succ_intro dr_31m_sm5_c_0 dr_31m_sm5_c_1
  have n_d1_2 : allTree chk_31m_sm5 1 2 = true := allTree_succ_intro dr_31m_sm5_c_2 dr_31m_sm5_c_3
  have n_d2_0 : allTree chk_31m_sm5 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_31m_sm5 1 4 = true := allTree_succ_intro dr_31m_sm5_c_4 dr_31m_sm5_emp_d0_5
  have n_d2_4 : allTree chk_31m_sm5 2 4 = true := allTree_succ_intro n_d1_4 dr_31m_sm5_emp_d1_6
  have n_d3_0 : allTree chk_31m_sm5 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  exact n_d3_0

private def ksB_31m_sm6 : List (ℕ × ℕ) := [(195, 133), (196, 406), (197, 10), (198, 10), (199, 11), (200, 12), (201, 12), (202, 13), (203, 14), (204, 15), (205, 16), (206, 18), (207, 19), (208, 21), (209, 23), (210, 26), (211, 30), (212, 35), (213, 41), (214, 51), (215, 66), (216, 95), (217, 167), (219, 11), (220, 12), (221, 12), (222, 13), (223, 14), (224, 15), (225, 16), (226, 17), (227, 18)]
private lemma ksB_31m_sm6_sort : strictSorted (ksB_31m_sm6.map Prod.fst) = true := by decide
private lemma ksB_31m_sm6_ok : ksB_31m_sm6.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 31 false kb.2 kb.1) = true := by decide

private def chk_31m_sm6 (j : ℕ) : Bool := checkDRChunk 31 false mac_31m ksB_31m_sm6 16 5 (j * 2 ^ 5)
private lemma dr_31m_sm6_c_0 : allTree chk_31m_sm6 0 0 = true := by decide
private lemma dr_31m_sm6_c_1 : allTree chk_31m_sm6 0 1 = true := by decide
private lemma dr_31m_sm6_c_2 : allTree chk_31m_sm6 0 2 = true := by decide
private lemma dr_31m_sm6_c_3 : allTree chk_31m_sm6 0 3 = true := by decide
private lemma dr_31m_sm6_c_4 : allTree chk_31m_sm6 0 4 = true := by decide
private lemma dr_31m_sm6_c_5 : allTree chk_31m_sm6 0 5 = true := by decide
private lemma dr_31m_sm6_c_6 : allTree chk_31m_sm6 0 6 = true := by decide
private lemma dr_31m_sm6_emp_d0_7 : allTree chk_31m_sm6 0 7 = true := by decide
private lemma dr_31m_sm6_chunks_ok : allTree chk_31m_sm6 3 0 = true := by
  have n_d1_0 : allTree chk_31m_sm6 1 0 = true := allTree_succ_intro dr_31m_sm6_c_0 dr_31m_sm6_c_1
  have n_d1_2 : allTree chk_31m_sm6 1 2 = true := allTree_succ_intro dr_31m_sm6_c_2 dr_31m_sm6_c_3
  have n_d2_0 : allTree chk_31m_sm6 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_31m_sm6 1 4 = true := allTree_succ_intro dr_31m_sm6_c_4 dr_31m_sm6_c_5
  have n_d1_6 : allTree chk_31m_sm6 1 6 = true := allTree_succ_intro dr_31m_sm6_c_6 dr_31m_sm6_emp_d0_7
  have n_d2_4 : allTree chk_31m_sm6 2 4 = true := allTree_succ_intro n_d1_4 n_d1_6
  have n_d3_0 : allTree chk_31m_sm6 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  exact n_d3_0

private def ksB_31m_sm7 : List (ℕ × ℕ) := [(228, 20), (229, 21), (230, 24), (231, 26), (232, 29), (233, 34), (234, 39), (235, 47), (236, 58), (237, 77), (238, 113), (239, 211), (241, 12), (242, 13), (243, 14), (244, 14), (245, 15), (246, 16), (247, 17), (248, 19), (249, 20), (250, 22)]
private lemma ksB_31m_sm7_sort : strictSorted (ksB_31m_sm7.map Prod.fst) = true := by decide
private lemma ksB_31m_sm7_ok : ksB_31m_sm7.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 31 false kb.2 kb.1) = true := by decide

private def chk_31m_sm7 (j : ℕ) : Bool := checkDRChunk 31 false mac_31m ksB_31m_sm7 16 5 (j * 2 ^ 5)
private lemma dr_31m_sm7_c_0 : allTree chk_31m_sm7 0 0 = true := by decide
private lemma dr_31m_sm7_c_1 : allTree chk_31m_sm7 0 1 = true := by decide
private lemma dr_31m_sm7_c_2 : allTree chk_31m_sm7 0 2 = true := by decide
private lemma dr_31m_sm7_c_3 : allTree chk_31m_sm7 0 3 = true := by decide
private lemma dr_31m_sm7_chunks_ok : allTree chk_31m_sm7 2 0 = true := by
  have n_d1_0 : allTree chk_31m_sm7 1 0 = true := allTree_succ_intro dr_31m_sm7_c_0 dr_31m_sm7_c_1
  have n_d1_2 : allTree chk_31m_sm7 1 2 = true := allTree_succ_intro dr_31m_sm7_c_2 dr_31m_sm7_c_3
  have n_d2_0 : allTree chk_31m_sm7 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0
private def cov_31m_fn : ℕ → Bool := checkKsCover 2 250 [ksB_31m_big, ksB_31m_sm0, ksB_31m_sm1, ksB_31m_sm2, ksB_31m_sm3, ksB_31m_sm4, ksB_31m_sm5, ksB_31m_sm6, ksB_31m_sm7]
private lemma cov_31m_c0 : allTree cov_31m_fn 6 0 = true := by decide
private lemma cov_31m_c1 : allTree cov_31m_fn 6 64 = true := by decide
private lemma cov_31m_c2 : allTree cov_31m_fn 6 128 = true := by decide
private lemma cov_31m_c3 : allTree cov_31m_fn 6 192 = true := by decide
private lemma cov_31m_c4 : allTree cov_31m_fn 6 256 = true := by decide
private lemma cov_31m_c5 : allTree cov_31m_fn 6 320 = true := by decide
private lemma cov_31m_c6 : allTree cov_31m_fn 6 384 = true := by decide
private lemma cov_31m_c7 : allTree cov_31m_fn 6 448 = true := by decide

private lemma cov_31m_ok : allTree cov_31m_fn 9 0 = true := by
  have g0 := allTree_succ_intro cov_31m_c0 cov_31m_c1
  have g1 := allTree_succ_intro cov_31m_c2 cov_31m_c3
  have g2 := allTree_succ_intro cov_31m_c4 cov_31m_c5
  have g3 := allTree_succ_intro cov_31m_c6 cov_31m_c7
  exact allTree_succ_intro (allTree_succ_intro g0 g1) (allTree_succ_intro g2 g3)


private lemma dr_31m_range_empty :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 31 (-1) k → False := by
  intro k hk_lo hk_hi c
  obtain ⟨L, hL_mem, ⟨k', B⟩, hkb_mem, hfst⟩ :=
    checkKsCover_mem (sublists := [ksB_31m_big, ksB_31m_sm0, ksB_31m_sm1, ksB_31m_sm2, ksB_31m_sm3, ksB_31m_sm4, ksB_31m_sm5, ksB_31m_sm6, ksB_31m_sm7]) cov_31m_ok hk_lo hk_hi (by omega)
  dsimp at hfst; subst hfst
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL_mem
  rcases hL_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkDRList_sound (a := 31) (k_hi := 250) (dOdd := 5) (dChunks := 5)
      (b := (-1)) (macT := mac_31m) (ksB := ksB_31m_big) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_31m check_mac_31m ksB_31m_big_sort ksB_31m_big_ok dr_31m_big_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 31) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := (-1)) (macT := mac_31m) (ksB := ksB_31m_sm0) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_31m check_mac_31m ksB_31m_sm0_sort ksB_31m_sm0_ok dr_31m_sm0_ok hkb_mem c
  · exact checkDRList_sound (a := 31) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := (-1)) (macT := mac_31m) (ksB := ksB_31m_sm1) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_31m check_mac_31m ksB_31m_sm1_sort ksB_31m_sm1_ok dr_31m_sm1_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 31) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := (-1)) (macT := mac_31m) (ksB := ksB_31m_sm2) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_31m check_mac_31m ksB_31m_sm2_sort ksB_31m_sm2_ok dr_31m_sm2_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 31) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := (-1)) (macT := mac_31m) (ksB := ksB_31m_sm3) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_31m check_mac_31m ksB_31m_sm3_sort ksB_31m_sm3_ok dr_31m_sm3_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 31) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := (-1)) (macT := mac_31m) (ksB := ksB_31m_sm4) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_31m check_mac_31m ksB_31m_sm4_sort ksB_31m_sm4_ok dr_31m_sm4_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 31) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := (-1)) (macT := mac_31m) (ksB := ksB_31m_sm5) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_31m check_mac_31m ksB_31m_sm5_sort ksB_31m_sm5_ok dr_31m_sm5_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 31) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := (-1)) (macT := mac_31m) (ksB := ksB_31m_sm6) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_31m check_mac_31m ksB_31m_sm6_sort ksB_31m_sm6_ok dr_31m_sm6_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 31) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := (-1)) (macT := mac_31m) (ksB := ksB_31m_sm7) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_31m check_mac_31m ksB_31m_sm7_sort ksB_31m_sm7_ok dr_31m_sm7_chunks_ok hkb_mem c

private def mac_33p (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) ((4, 18974736, 76511)) ((3, 574992, 6815))) (cond (Nat.ble r 6) ((4, 2371842, 46625)) ((2, 17424, 479)))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) ((3, 574992, 20287)) ((2, 17424, 751))) (cond (Nat.ble r 14) ((3, 71874, 3659)) ((1, 528, 31))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) ((3, 1149984, 76511)) ((2, 34848, 2591))) (cond (Nat.ble r 22) ((3, 71874, 5905)) ((1, 1056, 95)))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) ((2, 69696, 6815)) ((1, 2112, 223))) (cond (Nat.ble r 30) ((2, 2178, 247)) ((0, 256, 31)))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) ((7, 85236885954, 10998307865)) ((6, 2582935938, 353480969))) (cond (Nat.ble r 38) ((5, 156541572, 22644947)) ((5, 78270786, 11935721)))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) ((6, 2582935938, 413998877)) ((5, 78270786, 13157579))) (cond (Nat.ble r 46) ((4, 4743684, 834455)) ((4, 2371842, 435881))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) ((6, 2582935938, 494715557)) ((5, 78270786, 15603473))) (cond (Nat.ble r 54) ((4, 4743684, 982691)) ((4, 2371842, 509933)))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) ((5, 78270786, 17437349)) ((4, 2371842, 546959))) (cond (Nat.ble r 62) ((3, 143748, 34271)) ((3, 71874, 17705))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) ((6, 2582935938, 656149049)) ((5, 78270786, 20495393))) (cond (Nat.ble r 70) ((4, 4743684, 1279171)) ((4, 2371842, 658169)))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) ((5, 78270786, 22329269)) ((4, 2371842, 695195))) (cond (Nat.ble r 78) ((3, 143748, 43255)) ((3, 71874, 22193))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) ((5, 78270786, 24775229)) ((4, 2371842, 769313))) (cond (Nat.ble r 86) ((3, 143748, 47747)) ((3, 71874, 24437)))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) ((4, 2371842, 824885)) ((3, 71874, 25559))) (cond (Nat.ble r 94) ((2, 4356, 1583)) ((2, 2178, 809)))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) ((6, 2582935938, 979016041)) ((5, 78270786, 30279241))) (cond (Nat.ble r 102) ((4, 9487368, 3744263)) ((4, 2371842, 954649)))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) ((5, 78270786, 32113117)) ((4, 2371842, 991675))) (cond (Nat.ble r 110) ((3, 287496, 122447)) ((3, 71874, 31177))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) ((5, 78270786, 34559077)) ((4, 2371842, 1065793))) (cond (Nat.ble r 118) ((3, 287496, 131431)) ((3, 71874, 33421)))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) ((4, 2371842, 1121365)) ((3, 71874, 34543))) (cond (Nat.ble r 126) ((2, 8712, 4255)) ((2, 2178, 1081)))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) ((5, 78270786, 39451001)) ((4, 2371842, 1214033))) (cond (Nat.ble r 134) ((3, 574992, 298799)) ((3, 71874, 37913)))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) ((4, 2371842, 1269605)) ((3, 71874, 39035))) (cond (Nat.ble r 142) ((2, 17424, 9599)) ((2, 2178, 1217))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) ((4, 2371842, 1343725)) ((3, 71874, 41281))) (cond (Nat.ble r 150) ((2, 34848, 20287)) ((2, 2178, 1285)))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) ((3, 71874, 42965)) ((2, 2178, 1319))) (cond (Nat.ble r 158) ((1, 4224, 2591)) ((1, 66, 41)))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) ((6, 5165871876, 3249500051)) ((5, 156541572, 99693875))) (cond (Nat.ble r 166) ((6, 2582935938, 1665109595)) ((4, 4743684, 3095219)))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) ((5, 156541572, 103361627)) ((4, 4743684, 3169271))) (cond (Nat.ble r 174) ((5, 78270786, 52903901)) ((3, 143748, 98291))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) ((5, 156541572, 108253547)) ((4, 4743684, 3317507))) (cond (Nat.ble r 182) ((5, 78270786, 55349795)) ((3, 143748, 102779)))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) ((4, 4743684, 3428651)) ((3, 143748, 105023))) (cond (Nat.ble r 190) ((4, 2371842, 1751393)) ((2, 4356, 3251))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) ((5, 156541572, 118037395)) ((4, 4743684, 3613987))) (cond (Nat.ble r 198) ((5, 78270786, 60241715)) ((3, 143748, 111763)))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) ((4, 4743684, 3725131)) ((3, 143748, 114007))) (cond (Nat.ble r 206) ((4, 2371842, 1899629)) ((2, 4356, 3523))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) ((4, 4743684, 3873371)) ((3, 143748, 118499))) (cond (Nat.ble r 214) ((4, 2371842, 1973747)) ((2, 4356, 3659)))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) ((3, 143748, 121867)) ((2, 4356, 3727))) (cond (Nat.ble r 222) ((3, 71874, 62057)) ((1, 132, 115)))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) ((5, 313083144, 275210183)) ((4, 9487368, 8413895))) (cond (Nat.ble r 230) ((5, 78270786, 70025563)) ((3, 287496, 259463)))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) ((4, 9487368, 8636183)) ((3, 287496, 263951))) (cond (Nat.ble r 238) ((4, 2371842, 2196109)) ((2, 8712, 8135))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) ((4, 9487368, 8932663)) ((3, 287496, 272935))) (cond (Nat.ble r 246) ((4, 2371842, 2270227)) ((2, 8712, 8407)))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) ((3, 287496, 279671)) ((2, 8712, 8543))) (cond (Nat.ble r 254) ((3, 71874, 71041)) ((1, 264, 263))))))))
private lemma check_mac_33p : checkMacTable 33 true mac_33p = true := by decide
private lemma hpow_33p : fastPowR 33 10 250 < (((2 ^ 256) ^ 2) ^ 2) ^ 2 := by decide


private def ksB_33p_big : List (ℕ × ℕ) := [(45, 869), (90, 869), (135, 869), (180, 869), (225, 869)]
private lemma ksB_33p_big_sort : strictSorted (ksB_33p_big.map Prod.fst) = true := by decide
private lemma ksB_33p_big_ok : ksB_33p_big.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 4 * 2 ^ 5)) &&
    checkBmin2048 33 true kb.2 kb.1) = true := by decide

private def chk_33p_big (j : ℕ) : Bool := checkDRChunk 33 true mac_33p ksB_33p_big 16 5 (j * 2 ^ 5)
private lemma dr_33p_big_c_0 : allTree chk_33p_big 0 0 = true := by decide
private lemma dr_33p_big_c_1 : allTree chk_33p_big 0 1 = true := by decide
private lemma dr_33p_big_c_2 : allTree chk_33p_big 0 2 = true := by decide
private lemma dr_33p_big_c_3 : allTree chk_33p_big 0 3 = true := by decide
private lemma dr_33p_big_c_4 : allTree chk_33p_big 0 4 = true := by decide
private lemma dr_33p_big_c_5 : allTree chk_33p_big 0 5 = true := by decide
private lemma dr_33p_big_c_6 : allTree chk_33p_big 0 6 = true := by decide
private lemma dr_33p_big_c_7 : allTree chk_33p_big 0 7 = true := by decide
private lemma dr_33p_big_c_8 : allTree chk_33p_big 0 8 = true := by decide
private lemma dr_33p_big_c_9 : allTree chk_33p_big 0 9 = true := by decide
private lemma dr_33p_big_c_10 : allTree chk_33p_big 0 10 = true := by decide
private lemma dr_33p_big_c_11 : allTree chk_33p_big 0 11 = true := by decide
private lemma dr_33p_big_c_12 : allTree chk_33p_big 0 12 = true := by decide
private lemma dr_33p_big_c_13 : allTree chk_33p_big 0 13 = true := by decide
private lemma dr_33p_big_emp_d1_14 : allTree chk_33p_big 1 14 = true := by decide
private lemma dr_33p_big_chunks_ok : allTree chk_33p_big 4 0 = true := by
  have n_d1_0 : allTree chk_33p_big 1 0 = true := allTree_succ_intro dr_33p_big_c_0 dr_33p_big_c_1
  have n_d1_2 : allTree chk_33p_big 1 2 = true := allTree_succ_intro dr_33p_big_c_2 dr_33p_big_c_3
  have n_d2_0 : allTree chk_33p_big 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_33p_big 1 4 = true := allTree_succ_intro dr_33p_big_c_4 dr_33p_big_c_5
  have n_d1_6 : allTree chk_33p_big 1 6 = true := allTree_succ_intro dr_33p_big_c_6 dr_33p_big_c_7
  have n_d2_4 : allTree chk_33p_big 2 4 = true := allTree_succ_intro n_d1_4 n_d1_6
  have n_d3_0 : allTree chk_33p_big 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  have n_d1_8 : allTree chk_33p_big 1 8 = true := allTree_succ_intro dr_33p_big_c_8 dr_33p_big_c_9
  have n_d1_10 : allTree chk_33p_big 1 10 = true := allTree_succ_intro dr_33p_big_c_10 dr_33p_big_c_11
  have n_d2_8 : allTree chk_33p_big 2 8 = true := allTree_succ_intro n_d1_8 n_d1_10
  have n_d1_12 : allTree chk_33p_big 1 12 = true := allTree_succ_intro dr_33p_big_c_12 dr_33p_big_c_13
  have n_d2_12 : allTree chk_33p_big 2 12 = true := allTree_succ_intro n_d1_12 dr_33p_big_emp_d1_14
  have n_d3_8 : allTree chk_33p_big 3 8 = true := allTree_succ_intro n_d2_8 n_d2_12
  have n_d4_0 : allTree chk_33p_big 4 0 = true := allTree_succ_intro n_d3_0 n_d3_8
  exact n_d4_0

private def ksB_33p_sm0 : List (ℕ × ℕ) := [(2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (9, 1), (10, 1), (11, 1), (12, 2), (13, 2), (14, 2), (15, 2), (16, 3), (17, 4), (18, 4), (19, 6), (20, 8), (21, 14), (22, 42), (23, 2), (24, 2), (25, 2), (26, 2), (27, 2), (28, 2), (29, 2), (30, 2), (31, 3), (32, 3), (33, 3)]
private lemma ksB_33p_sm0_sort : strictSorted (ksB_33p_sm0.map Prod.fst) = true := by decide
private lemma ksB_33p_sm0_ok : ksB_33p_sm0.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 33 true kb.2 kb.1) = true := by decide

private def chk_33p_sm0 (j : ℕ) : Bool := checkDRChunk 33 true mac_33p ksB_33p_sm0 16 5 (j * 2 ^ 5)
private lemma dr_33p_sm0_ok : allTree chk_33p_sm0 0 0 = true := by decide

private def ksB_33p_sm1 : List (ℕ × ℕ) := [(34, 4), (35, 4), (36, 4), (37, 5), (38, 6), (39, 7), (40, 8), (41, 10), (42, 14), (43, 21), (44, 42), (46, 3), (47, 3), (48, 3), (49, 3), (50, 3), (51, 4), (52, 4), (53, 4), (54, 4), (55, 5), (56, 5), (57, 6), (58, 6), (59, 7), (60, 8), (61, 10), (62, 11), (63, 14), (64, 18), (65, 25), (66, 42)]
private lemma ksB_33p_sm1_sort : strictSorted (ksB_33p_sm1.map Prod.fst) = true := by decide
private lemma ksB_33p_sm1_ok : ksB_33p_sm1.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 33 true kb.2 kb.1) = true := by decide

private def chk_33p_sm1 (j : ℕ) : Bool := checkDRChunk 33 true mac_33p ksB_33p_sm1 16 5 (j * 2 ^ 5)
private lemma dr_33p_sm1_ok : allTree chk_33p_sm1 0 0 = true := by decide

private def ksB_33p_sm2 : List (ℕ × ℕ) := [(67, 115), (68, 4), (69, 4), (70, 4), (71, 4), (72, 4), (73, 5), (74, 5), (75, 5), (76, 6), (77, 6), (78, 7), (79, 7), (80, 8), (81, 9), (82, 10), (83, 12), (84, 14), (85, 17), (86, 21), (87, 28), (88, 42), (89, 80), (91, 5), (92, 5), (93, 5), (94, 5), (95, 6), (96, 6), (97, 7), (98, 7), (99, 8)]
private lemma ksB_33p_sm2_sort : strictSorted (ksB_33p_sm2.map Prod.fst) = true := by decide
private lemma ksB_33p_sm2_ok : ksB_33p_sm2.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 1 * 2 ^ 5)) &&
    checkBmin2048 33 true kb.2 kb.1) = true := by decide

private def chk_33p_sm2 (j : ℕ) : Bool := checkDRChunk 33 true mac_33p ksB_33p_sm2 16 5 (j * 2 ^ 5)
private lemma dr_33p_sm2_c_0 : allTree chk_33p_sm2 0 0 = true := by decide
private lemma dr_33p_sm2_c_1 : allTree chk_33p_sm2 0 1 = true := by decide
private lemma dr_33p_sm2_chunks_ok : allTree chk_33p_sm2 1 0 = true := by
  have n_d1_0 : allTree chk_33p_sm2 1 0 = true := allTree_succ_intro dr_33p_sm2_c_0 dr_33p_sm2_c_1
  exact n_d1_0

private def ksB_33p_sm3 : List (ℕ × ℕ) := [(100, 8), (101, 9), (102, 10), (103, 11), (104, 12), (105, 14), (106, 16), (107, 19), (108, 23), (109, 30), (110, 42), (111, 68), (112, 176), (113, 6), (114, 6), (115, 6), (116, 6), (117, 7), (118, 7), (119, 8), (120, 8), (121, 9), (122, 10), (123, 10), (124, 11), (125, 13), (126, 14), (127, 16), (128, 18), (129, 21), (130, 25), (131, 32)]
private lemma ksB_33p_sm3_sort : strictSorted (ksB_33p_sm3.map Prod.fst) = true := by decide
private lemma ksB_33p_sm3_ok : ksB_33p_sm3.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 33 true kb.2 kb.1) = true := by decide

private def chk_33p_sm3 (j : ℕ) : Bool := checkDRChunk 33 true mac_33p ksB_33p_sm3 16 5 (j * 2 ^ 5)
private lemma dr_33p_sm3_c_0 : allTree chk_33p_sm3 0 0 = true := by decide
private lemma dr_33p_sm3_c_1 : allTree chk_33p_sm3 0 1 = true := by decide
private lemma dr_33p_sm3_c_2 : allTree chk_33p_sm3 0 2 = true := by decide
private lemma dr_33p_sm3_emp_d0_3 : allTree chk_33p_sm3 0 3 = true := by decide
private lemma dr_33p_sm3_chunks_ok : allTree chk_33p_sm3 2 0 = true := by
  have n_d1_0 : allTree chk_33p_sm3 1 0 = true := allTree_succ_intro dr_33p_sm3_c_0 dr_33p_sm3_c_1
  have n_d1_2 : allTree chk_33p_sm3 1 2 = true := allTree_succ_intro dr_33p_sm3_c_2 dr_33p_sm3_emp_d0_3
  have n_d2_0 : allTree chk_33p_sm3 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0

private def ksB_33p_sm4 : List (ℕ × ℕ) := [(132, 42), (133, 61), (134, 115), (136, 7), (137, 7), (138, 7), (139, 8), (140, 8), (141, 9), (142, 9), (143, 10), (144, 11), (145, 12), (146, 13), (147, 14), (148, 16), (149, 17), (150, 20), (151, 23), (152, 27), (153, 33), (154, 42), (155, 57), (156, 92), (157, 228), (158, 7), (159, 8), (160, 8), (161, 9), (162, 9), (163, 10), (164, 10)]
private lemma ksB_33p_sm4_sort : strictSorted (ksB_33p_sm4.map Prod.fst) = true := by decide
private lemma ksB_33p_sm4_ok : ksB_33p_sm4.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 33 true kb.2 kb.1) = true := by decide

private def chk_33p_sm4 (j : ℕ) : Bool := checkDRChunk 33 true mac_33p ksB_33p_sm4 16 5 (j * 2 ^ 5)
private lemma dr_33p_sm4_c_0 : allTree chk_33p_sm4 0 0 = true := by decide
private lemma dr_33p_sm4_c_1 : allTree chk_33p_sm4 0 1 = true := by decide
private lemma dr_33p_sm4_c_2 : allTree chk_33p_sm4 0 2 = true := by decide
private lemma dr_33p_sm4_c_3 : allTree chk_33p_sm4 0 3 = true := by decide
private lemma dr_33p_sm4_chunks_ok : allTree chk_33p_sm4 2 0 = true := by
  have n_d1_0 : allTree chk_33p_sm4 1 0 = true := allTree_succ_intro dr_33p_sm4_c_0 dr_33p_sm4_c_1
  have n_d1_2 : allTree chk_33p_sm4 1 2 = true := allTree_succ_intro dr_33p_sm4_c_2 dr_33p_sm4_c_3
  have n_d2_0 : allTree chk_33p_sm4 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0

private def ksB_33p_sm5 : List (ℕ × ℕ) := [(165, 11), (166, 12), (167, 13), (168, 14), (169, 15), (170, 17), (171, 19), (172, 21), (173, 24), (174, 28), (175, 34), (176, 42), (177, 55), (178, 80), (179, 147), (181, 9), (182, 9), (183, 10), (184, 10), (185, 11), (186, 11), (187, 12), (188, 13), (189, 14), (190, 15), (191, 17), (192, 18), (193, 20), (194, 22), (195, 25), (196, 29), (197, 34)]
private lemma ksB_33p_sm5_sort : strictSorted (ksB_33p_sm5.map Prod.fst) = true := by decide
private lemma ksB_33p_sm5_ok : ksB_33p_sm5.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 33 true kb.2 kb.1) = true := by decide

private def chk_33p_sm5 (j : ℕ) : Bool := checkDRChunk 33 true mac_33p ksB_33p_sm5 16 5 (j * 2 ^ 5)
private lemma dr_33p_sm5_c_0 : allTree chk_33p_sm5 0 0 = true := by decide
private lemma dr_33p_sm5_c_1 : allTree chk_33p_sm5 0 1 = true := by decide
private lemma dr_33p_sm5_c_2 : allTree chk_33p_sm5 0 2 = true := by decide
private lemma dr_33p_sm5_emp_d0_3 : allTree chk_33p_sm5 0 3 = true := by decide
private lemma dr_33p_sm5_chunks_ok : allTree chk_33p_sm5 2 0 = true := by
  have n_d1_0 : allTree chk_33p_sm5 1 0 = true := allTree_succ_intro dr_33p_sm5_c_0 dr_33p_sm5_c_1
  have n_d1_2 : allTree chk_33p_sm5 1 2 = true := allTree_succ_intro dr_33p_sm5_c_2 dr_33p_sm5_emp_d0_3
  have n_d2_0 : allTree chk_33p_sm5 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0

private def ksB_33p_sm6 : List (ℕ × ℕ) := [(198, 42), (199, 53), (200, 73), (201, 115), (202, 273), (203, 9), (204, 10), (205, 10), (206, 11), (207, 12), (208, 12), (209, 13), (210, 14), (211, 15), (212, 16), (213, 18), (214, 19), (215, 21), (216, 23), (217, 26), (218, 30), (219, 35), (220, 42), (221, 52), (222, 68), (223, 98), (224, 176), (226, 11), (227, 11), (228, 12), (229, 12), (230, 13)]
private lemma ksB_33p_sm6_sort : strictSorted (ksB_33p_sm6.map Prod.fst) = true := by decide
private lemma ksB_33p_sm6_ok : ksB_33p_sm6.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 33 true kb.2 kb.1) = true := by decide

private def chk_33p_sm6 (j : ℕ) : Bool := checkDRChunk 33 true mac_33p ksB_33p_sm6 16 5 (j * 2 ^ 5)
private lemma dr_33p_sm6_c_0 : allTree chk_33p_sm6 0 0 = true := by decide
private lemma dr_33p_sm6_c_1 : allTree chk_33p_sm6 0 1 = true := by decide
private lemma dr_33p_sm6_c_2 : allTree chk_33p_sm6 0 2 = true := by decide
private lemma dr_33p_sm6_c_3 : allTree chk_33p_sm6 0 3 = true := by decide
private lemma dr_33p_sm6_c_4 : allTree chk_33p_sm6 0 4 = true := by decide
private lemma dr_33p_sm6_emp_d0_5 : allTree chk_33p_sm6 0 5 = true := by decide
private lemma dr_33p_sm6_emp_d1_6 : allTree chk_33p_sm6 1 6 = true := by decide
private lemma dr_33p_sm6_chunks_ok : allTree chk_33p_sm6 3 0 = true := by
  have n_d1_0 : allTree chk_33p_sm6 1 0 = true := allTree_succ_intro dr_33p_sm6_c_0 dr_33p_sm6_c_1
  have n_d1_2 : allTree chk_33p_sm6 1 2 = true := allTree_succ_intro dr_33p_sm6_c_2 dr_33p_sm6_c_3
  have n_d2_0 : allTree chk_33p_sm6 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_33p_sm6 1 4 = true := allTree_succ_intro dr_33p_sm6_c_4 dr_33p_sm6_emp_d0_5
  have n_d2_4 : allTree chk_33p_sm6 2 4 = true := allTree_succ_intro n_d1_4 dr_33p_sm6_emp_d1_6
  have n_d3_0 : allTree chk_33p_sm6 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  exact n_d3_0

private def ksB_33p_sm7 : List (ℕ × ℕ) := [(231, 14), (232, 15), (233, 16), (234, 17), (235, 19), (236, 20), (237, 22), (238, 24), (239, 27), (240, 31), (241, 35), (242, 42), (243, 51), (244, 64), (245, 87), (246, 137), (247, 312), (248, 11), (249, 12), (250, 13)]
private lemma ksB_33p_sm7_sort : strictSorted (ksB_33p_sm7.map Prod.fst) = true := by decide
private lemma ksB_33p_sm7_ok : ksB_33p_sm7.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 33 true kb.2 kb.1) = true := by decide

private def chk_33p_sm7 (j : ℕ) : Bool := checkDRChunk 33 true mac_33p ksB_33p_sm7 16 5 (j * 2 ^ 5)
private lemma dr_33p_sm7_c_0 : allTree chk_33p_sm7 0 0 = true := by decide
private lemma dr_33p_sm7_c_1 : allTree chk_33p_sm7 0 1 = true := by decide
private lemma dr_33p_sm7_c_2 : allTree chk_33p_sm7 0 2 = true := by decide
private lemma dr_33p_sm7_c_3 : allTree chk_33p_sm7 0 3 = true := by decide
private lemma dr_33p_sm7_c_4 : allTree chk_33p_sm7 0 4 = true := by decide
private lemma dr_33p_sm7_emp_d0_5 : allTree chk_33p_sm7 0 5 = true := by decide
private lemma dr_33p_sm7_emp_d1_6 : allTree chk_33p_sm7 1 6 = true := by decide
private lemma dr_33p_sm7_chunks_ok : allTree chk_33p_sm7 3 0 = true := by
  have n_d1_0 : allTree chk_33p_sm7 1 0 = true := allTree_succ_intro dr_33p_sm7_c_0 dr_33p_sm7_c_1
  have n_d1_2 : allTree chk_33p_sm7 1 2 = true := allTree_succ_intro dr_33p_sm7_c_2 dr_33p_sm7_c_3
  have n_d2_0 : allTree chk_33p_sm7 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_33p_sm7 1 4 = true := allTree_succ_intro dr_33p_sm7_c_4 dr_33p_sm7_emp_d0_5
  have n_d2_4 : allTree chk_33p_sm7 2 4 = true := allTree_succ_intro n_d1_4 dr_33p_sm7_emp_d1_6
  have n_d3_0 : allTree chk_33p_sm7 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  exact n_d3_0
private def cov_33p_fn : ℕ → Bool := checkKsCover 2 250 [ksB_33p_big, ksB_33p_sm0, ksB_33p_sm1, ksB_33p_sm2, ksB_33p_sm3, ksB_33p_sm4, ksB_33p_sm5, ksB_33p_sm6, ksB_33p_sm7]
private lemma cov_33p_c0 : allTree cov_33p_fn 6 0 = true := by decide
private lemma cov_33p_c1 : allTree cov_33p_fn 6 64 = true := by decide
private lemma cov_33p_c2 : allTree cov_33p_fn 6 128 = true := by decide
private lemma cov_33p_c3 : allTree cov_33p_fn 6 192 = true := by decide
private lemma cov_33p_c4 : allTree cov_33p_fn 6 256 = true := by decide
private lemma cov_33p_c5 : allTree cov_33p_fn 6 320 = true := by decide
private lemma cov_33p_c6 : allTree cov_33p_fn 6 384 = true := by decide
private lemma cov_33p_c7 : allTree cov_33p_fn 6 448 = true := by decide

private lemma cov_33p_ok : allTree cov_33p_fn 9 0 = true := by
  have g0 := allTree_succ_intro cov_33p_c0 cov_33p_c1
  have g1 := allTree_succ_intro cov_33p_c2 cov_33p_c3
  have g2 := allTree_succ_intro cov_33p_c4 cov_33p_c5
  have g3 := allTree_succ_intro cov_33p_c6 cov_33p_c7
  exact allTree_succ_intro (allTree_succ_intro g0 g1) (allTree_succ_intro g2 g3)


private lemma dr_33p_range_empty :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 33 1 k → False := by
  intro k hk_lo hk_hi c
  obtain ⟨L, hL_mem, ⟨k', B⟩, hkb_mem, hfst⟩ :=
    checkKsCover_mem (sublists := [ksB_33p_big, ksB_33p_sm0, ksB_33p_sm1, ksB_33p_sm2, ksB_33p_sm3, ksB_33p_sm4, ksB_33p_sm5, ksB_33p_sm6, ksB_33p_sm7]) cov_33p_ok hk_lo hk_hi (by omega)
  dsimp at hfst; subst hfst
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL_mem
  rcases hL_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkDRList_sound (a := 33) (k_hi := 250) (dOdd := 5) (dChunks := 4)
      (b := 1) (macT := mac_33p) (ksB := ksB_33p_big) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_33p check_mac_33p ksB_33p_big_sort ksB_33p_big_ok dr_33p_big_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 33) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := 1) (macT := mac_33p) (ksB := ksB_33p_sm0) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_33p check_mac_33p ksB_33p_sm0_sort ksB_33p_sm0_ok dr_33p_sm0_ok hkb_mem c
  · exact checkDRList_sound (a := 33) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := 1) (macT := mac_33p) (ksB := ksB_33p_sm1) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_33p check_mac_33p ksB_33p_sm1_sort ksB_33p_sm1_ok dr_33p_sm1_ok hkb_mem c
  · exact checkDRList_sound (a := 33) (k_hi := 250) (dOdd := 5) (dChunks := 1)
      (b := 1) (macT := mac_33p) (ksB := ksB_33p_sm2) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_33p check_mac_33p ksB_33p_sm2_sort ksB_33p_sm2_ok dr_33p_sm2_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 33) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := 1) (macT := mac_33p) (ksB := ksB_33p_sm3) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_33p check_mac_33p ksB_33p_sm3_sort ksB_33p_sm3_ok dr_33p_sm3_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 33) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := 1) (macT := mac_33p) (ksB := ksB_33p_sm4) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_33p check_mac_33p ksB_33p_sm4_sort ksB_33p_sm4_ok dr_33p_sm4_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 33) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := 1) (macT := mac_33p) (ksB := ksB_33p_sm5) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_33p check_mac_33p ksB_33p_sm5_sort ksB_33p_sm5_ok dr_33p_sm5_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 33) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := 1) (macT := mac_33p) (ksB := ksB_33p_sm6) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_33p check_mac_33p ksB_33p_sm6_sort ksB_33p_sm6_ok dr_33p_sm6_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 33) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := 1) (macT := mac_33p) (ksB := ksB_33p_sm7) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_33p check_mac_33p ksB_33p_sm7_sort ksB_33p_sm7_ok dr_33p_sm7_chunks_ok hkb_mem c

private def mac_33m (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) ((1, 264, 1)) ((3, 71874, 833))) (cond (Nat.ble r 6) ((2, 8712, 169)) ((3, 287496, 7825)))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) ((2, 8712, 305)) ((4, 2371842, 101615))) (cond (Nat.ble r 14) ((3, 287496, 14561)) ((4, 9487368, 554705))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) ((2, 8712, 577)) ((4, 2371842, 175733))) (cond (Nat.ble r 22) ((3, 287496, 23545)) ((4, 9487368, 851185)))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) ((3, 287496, 28033)) ((5, 78270786, 8245223))) (cond (Nat.ble r 30) ((4, 9487368, 1073473)) ((5, 313083144, 37872961)))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) ((1, 132, 17)) ((3, 71874, 9817))) (cond (Nat.ble r 38) ((2, 4356, 629)) ((3, 143748, 21881)))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) ((2, 4356, 697)) ((4, 2371842, 398095))) (cond (Nat.ble r 46) ((3, 143748, 25249)) ((4, 4743684, 870313))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) ((2, 4356, 833)) ((4, 2371842, 472213))) (cond (Nat.ble r 54) ((3, 143748, 29741)) ((4, 4743684, 1018553)))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) ((3, 143748, 31985)) ((5, 78270786, 18029071))) (cond (Nat.ble r 62) ((4, 4743684, 1129697)) ((5, 156541572, 38504177))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) ((2, 4356, 1105)) ((4, 2371842, 620449))) (cond (Nat.ble r 70) ((3, 143748, 38725)) ((4, 4743684, 1315033)))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) ((3, 143748, 40969)) ((5, 78270786, 22920991))) (cond (Nat.ble r 78) ((4, 4743684, 1426177)) ((5, 156541572, 48288025))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) ((3, 143748, 45457)) ((5, 78270786, 25366885))) (cond (Nat.ble r 86) ((4, 4743684, 1574413)) ((5, 156541572, 53179945)))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) ((4, 4743684, 1648465)) ((6, 2582935938, 917826343))) (cond (Nat.ble r 94) ((5, 156541572, 56847697)) ((6, 5165871876, 1916371825)))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) ((1, 66, 25)) ((1, 4224, 1633))) (cond (Nat.ble r 102) ((2, 2178, 859)) ((3, 71874, 28909)))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) ((2, 2178, 893)) ((2, 34848, 14561))) (cond (Nat.ble r 110) ((3, 71874, 30593)) ((4, 2371842, 1028117))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) ((2, 2178, 961)) ((2, 17424, 7825))) (cond (Nat.ble r 118) ((3, 71874, 32839)) ((4, 2371842, 1102237)))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) ((3, 71874, 33961)) ((3, 574992, 276193))) (cond (Nat.ble r 126) ((4, 2371842, 1157809)) ((5, 78270786, 38819785)))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) ((2, 2178, 1097)) ((2, 8712, 4457))) (cond (Nat.ble r 134) ((3, 71874, 37331)) ((4, 2371842, 1250477)))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) ((3, 71874, 38453)) ((3, 287496, 156065))) (cond (Nat.ble r 142) ((4, 2371842, 1306049)) ((5, 78270786, 43711709))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) ((3, 71874, 40697)) ((3, 287496, 165049))) (cond (Nat.ble r 150) ((4, 2371842, 1380167)) ((5, 78270786, 46157669)))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) ((4, 2371842, 1417193)) ((4, 9487368, 5743105))) (cond (Nat.ble r 158) ((5, 78270786, 47991545)) ((6, 2582935938, 1603919897)))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) ((2, 2178, 1369)) ((2, 4356, 2773))) (cond (Nat.ble r 166) ((3, 71874, 46315)) ((4, 2371842, 1546957)))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) ((3, 71874, 47437)) ((3, 143748, 96001))) (cond (Nat.ble r 174) ((4, 2371842, 1602529)) ((5, 78270786, 53495557))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) ((3, 71874, 49681)) ((3, 143748, 100493))) (cond (Nat.ble r 182) ((4, 2371842, 1676647)) ((5, 78270786, 55941517)))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) ((4, 2371842, 1713673)) ((4, 4743684, 3464513))) (cond (Nat.ble r 190) ((5, 78270786, 57775393)) ((6, 2582935938, 1926786889))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) ((3, 71874, 54169)) ((3, 143748, 109477))) (cond (Nat.ble r 198) ((4, 2371842, 1824883)) ((5, 78270786, 60833437)))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) ((4, 2371842, 1861909)) ((4, 4743684, 3760993))) (cond (Nat.ble r 206) ((5, 78270786, 62667313)) ((6, 2582935938, 2088220381))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) ((4, 2371842, 1935961)) ((4, 4743684, 3909229))) (cond (Nat.ble r 214) ((5, 78270786, 65113207)) ((6, 2582935938, 2168937061)))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) ((5, 78270786, 66335065)) ((5, 156541572, 133896625))) (cond (Nat.ble r 222) ((6, 2582935938, 2229454969)) ((7, 85236885954, 74238578089)))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) ((0, 256, 225)) ((2, 2178, 1931))) (cond (Nat.ble r 230) ((1, 2112, 1889)) ((2, 69696, 62881)))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) ((1, 1056, 961)) ((3, 71874, 65969))) (cond (Nat.ble r 238) ((2, 34848, 32257)) ((3, 1149984, 1073473))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) ((1, 528, 497)) ((3, 71874, 68215))) (cond (Nat.ble r 246) ((2, 17424, 16673)) ((3, 574992, 554705)))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) ((2, 17424, 16945)) ((4, 2371842, 2325217))) (cond (Nat.ble r 254) ((3, 574992, 568177)) ((4, 18974736, 18898225))))))))
private lemma check_mac_33m : checkMacTable 33 false mac_33m = true := by decide
private lemma hpow_33m : fastPowR 33 10 250 < (((2 ^ 256) ^ 2) ^ 2) ^ 2 := by decide


private def ksB_33m_big : List (ℕ × ℕ) := [(203, 740), (248, 1113)]
private lemma ksB_33m_big_sort : strictSorted (ksB_33m_big.map Prod.fst) = true := by decide
private lemma ksB_33m_big_ok : ksB_33m_big.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 5 * 2 ^ 5)) &&
    checkBmin2048 33 false kb.2 kb.1) = true := by decide

private def chk_33m_big (j : ℕ) : Bool := checkDRChunk 33 false mac_33m ksB_33m_big 16 5 (j * 2 ^ 5)
private lemma dr_33m_big_c_0 : allTree chk_33m_big 0 0 = true := by decide
private lemma dr_33m_big_c_1 : allTree chk_33m_big 0 1 = true := by decide
private lemma dr_33m_big_c_2 : allTree chk_33m_big 0 2 = true := by decide
private lemma dr_33m_big_c_3 : allTree chk_33m_big 0 3 = true := by decide
private lemma dr_33m_big_c_4 : allTree chk_33m_big 0 4 = true := by decide
private lemma dr_33m_big_c_5 : allTree chk_33m_big 0 5 = true := by decide
private lemma dr_33m_big_c_6 : allTree chk_33m_big 0 6 = true := by decide
private lemma dr_33m_big_c_7 : allTree chk_33m_big 0 7 = true := by decide
private lemma dr_33m_big_c_8 : allTree chk_33m_big 0 8 = true := by decide
private lemma dr_33m_big_c_9 : allTree chk_33m_big 0 9 = true := by decide
private lemma dr_33m_big_c_10 : allTree chk_33m_big 0 10 = true := by decide
private lemma dr_33m_big_c_11 : allTree chk_33m_big 0 11 = true := by decide
private lemma dr_33m_big_c_12 : allTree chk_33m_big 0 12 = true := by decide
private lemma dr_33m_big_c_13 : allTree chk_33m_big 0 13 = true := by decide
private lemma dr_33m_big_c_14 : allTree chk_33m_big 0 14 = true := by decide
private lemma dr_33m_big_c_15 : allTree chk_33m_big 0 15 = true := by decide
private lemma dr_33m_big_c_16 : allTree chk_33m_big 0 16 = true := by decide
private lemma dr_33m_big_c_17 : allTree chk_33m_big 0 17 = true := by decide
private lemma dr_33m_big_emp_d1_18 : allTree chk_33m_big 1 18 = true := by decide
private lemma dr_33m_big_emp_d2_20 : allTree chk_33m_big 2 20 = true := by decide
private lemma dr_33m_big_emp_d3_24 : allTree chk_33m_big 3 24 = true := by decide
private lemma dr_33m_big_chunks_ok : allTree chk_33m_big 5 0 = true := by
  have n_d1_0 : allTree chk_33m_big 1 0 = true := allTree_succ_intro dr_33m_big_c_0 dr_33m_big_c_1
  have n_d1_2 : allTree chk_33m_big 1 2 = true := allTree_succ_intro dr_33m_big_c_2 dr_33m_big_c_3
  have n_d2_0 : allTree chk_33m_big 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_33m_big 1 4 = true := allTree_succ_intro dr_33m_big_c_4 dr_33m_big_c_5
  have n_d1_6 : allTree chk_33m_big 1 6 = true := allTree_succ_intro dr_33m_big_c_6 dr_33m_big_c_7
  have n_d2_4 : allTree chk_33m_big 2 4 = true := allTree_succ_intro n_d1_4 n_d1_6
  have n_d3_0 : allTree chk_33m_big 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  have n_d1_8 : allTree chk_33m_big 1 8 = true := allTree_succ_intro dr_33m_big_c_8 dr_33m_big_c_9
  have n_d1_10 : allTree chk_33m_big 1 10 = true := allTree_succ_intro dr_33m_big_c_10 dr_33m_big_c_11
  have n_d2_8 : allTree chk_33m_big 2 8 = true := allTree_succ_intro n_d1_8 n_d1_10
  have n_d1_12 : allTree chk_33m_big 1 12 = true := allTree_succ_intro dr_33m_big_c_12 dr_33m_big_c_13
  have n_d1_14 : allTree chk_33m_big 1 14 = true := allTree_succ_intro dr_33m_big_c_14 dr_33m_big_c_15
  have n_d2_12 : allTree chk_33m_big 2 12 = true := allTree_succ_intro n_d1_12 n_d1_14
  have n_d3_8 : allTree chk_33m_big 3 8 = true := allTree_succ_intro n_d2_8 n_d2_12
  have n_d4_0 : allTree chk_33m_big 4 0 = true := allTree_succ_intro n_d3_0 n_d3_8
  have n_d1_16 : allTree chk_33m_big 1 16 = true := allTree_succ_intro dr_33m_big_c_16 dr_33m_big_c_17
  have n_d2_16 : allTree chk_33m_big 2 16 = true := allTree_succ_intro n_d1_16 dr_33m_big_emp_d1_18
  have n_d3_16 : allTree chk_33m_big 3 16 = true := allTree_succ_intro n_d2_16 dr_33m_big_emp_d2_20
  have n_d4_16 : allTree chk_33m_big 4 16 = true := allTree_succ_intro n_d3_16 dr_33m_big_emp_d3_24
  have n_d5_0 : allTree chk_33m_big 5 0 = true := allTree_succ_intro n_d4_0 n_d4_16
  exact n_d5_0

private def ksB_33m_sm0 : List (ℕ × ℕ) := [(2, 2), (3, 2), (4, 2), (5, 2), (6, 2), (7, 2), (8, 2), (9, 2), (10, 2), (11, 2), (12, 2), (13, 2), (14, 2), (15, 2), (16, 2), (17, 2), (18, 2), (19, 2), (20, 2), (21, 2), (22, 2), (23, 48), (24, 17), (25, 10), (26, 8), (27, 6), (28, 6), (29, 5), (30, 4), (31, 4), (32, 4), (33, 4)]
private lemma ksB_33m_sm0_sort : strictSorted (ksB_33m_sm0.map Prod.fst) = true := by decide
private lemma ksB_33m_sm0_ok : ksB_33m_sm0.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 33 false kb.2 kb.1) = true := by decide

private def chk_33m_sm0 (j : ℕ) : Bool := checkDRChunk 33 false mac_33m ksB_33m_sm0 16 5 (j * 2 ^ 5)
private lemma dr_33m_sm0_ok : allTree chk_33m_sm0 0 0 = true := by decide

private def ksB_33m_sm1 : List (ℕ × ℕ) := [(34, 3), (35, 3), (36, 3), (37, 3), (38, 3), (39, 3), (40, 3), (41, 3), (42, 3), (43, 3), (44, 3), (45, 2), (46, 48), (47, 24), (48, 17), (49, 13), (50, 10), (51, 9), (52, 8), (53, 7), (54, 6), (55, 6), (56, 6), (57, 5), (58, 5), (59, 5), (60, 4), (61, 4), (62, 4), (63, 4), (64, 4), (65, 4)]
private lemma ksB_33m_sm1_sort : strictSorted (ksB_33m_sm1.map Prod.fst) = true := by decide
private lemma ksB_33m_sm1_ok : ksB_33m_sm1.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 33 false kb.2 kb.1) = true := by decide

private def chk_33m_sm1 (j : ℕ) : Bool := checkDRChunk 33 false mac_33m ksB_33m_sm1 16 5 (j * 2 ^ 5)
private lemma dr_33m_sm1_ok : allTree chk_33m_sm1 0 0 = true := by decide

private def ksB_33m_sm2 : List (ℕ × ℕ) := [(66, 4), (67, 4), (68, 159), (69, 48), (70, 29), (71, 21), (72, 17), (73, 14), (74, 12), (75, 10), (76, 9), (77, 9), (78, 8), (79, 7), (80, 7), (81, 6), (82, 6), (83, 6), (84, 6), (85, 5), (86, 5), (87, 5), (88, 5), (89, 5), (90, 4), (91, 100), (92, 48), (93, 32), (94, 24), (95, 20), (96, 17), (97, 14)]
private lemma ksB_33m_sm2_sort : strictSorted (ksB_33m_sm2.map Prod.fst) = true := by decide
private lemma ksB_33m_sm2_ok : ksB_33m_sm2.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 33 false kb.2 kb.1) = true := by decide

private def chk_33m_sm2 (j : ℕ) : Bool := checkDRChunk 33 false mac_33m ksB_33m_sm2 16 5 (j * 2 ^ 5)
private lemma dr_33m_sm2_c_0 : allTree chk_33m_sm2 0 0 = true := by decide
private lemma dr_33m_sm2_c_1 : allTree chk_33m_sm2 0 1 = true := by decide
private lemma dr_33m_sm2_c_2 : allTree chk_33m_sm2 0 2 = true := by decide
private lemma dr_33m_sm2_emp_d0_3 : allTree chk_33m_sm2 0 3 = true := by decide
private lemma dr_33m_sm2_chunks_ok : allTree chk_33m_sm2 2 0 = true := by
  have n_d1_0 : allTree chk_33m_sm2 1 0 = true := allTree_succ_intro dr_33m_sm2_c_0 dr_33m_sm2_c_1
  have n_d1_2 : allTree chk_33m_sm2 1 2 = true := allTree_succ_intro dr_33m_sm2_c_2 dr_33m_sm2_emp_d0_3
  have n_d2_0 : allTree chk_33m_sm2 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0

private def ksB_33m_sm3 : List (ℕ × ℕ) := [(98, 13), (99, 11), (100, 10), (101, 10), (102, 9), (103, 8), (104, 8), (105, 7), (106, 7), (107, 7), (108, 6), (109, 6), (110, 6), (111, 6), (112, 6), (113, 299), (114, 82), (115, 48), (116, 34), (117, 27), (118, 22), (119, 19), (120, 17), (121, 15), (122, 13), (123, 12), (124, 11), (125, 10), (126, 10), (127, 9), (128, 9), (129, 8)]
private lemma ksB_33m_sm3_sort : strictSorted (ksB_33m_sm3.map Prod.fst) = true := by decide
private lemma ksB_33m_sm3_ok : ksB_33m_sm3.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 33 false kb.2 kb.1) = true := by decide

private def chk_33m_sm3 (j : ℕ) : Bool := checkDRChunk 33 false mac_33m ksB_33m_sm3 16 5 (j * 2 ^ 5)
private lemma dr_33m_sm3_c_0 : allTree chk_33m_sm3 0 0 = true := by decide
private lemma dr_33m_sm3_c_1 : allTree chk_33m_sm3 0 1 = true := by decide
private lemma dr_33m_sm3_c_2 : allTree chk_33m_sm3 0 2 = true := by decide
private lemma dr_33m_sm3_c_3 : allTree chk_33m_sm3 0 3 = true := by decide
private lemma dr_33m_sm3_c_4 : allTree chk_33m_sm3 0 4 = true := by decide
private lemma dr_33m_sm3_emp_d0_5 : allTree chk_33m_sm3 0 5 = true := by decide
private lemma dr_33m_sm3_emp_d1_6 : allTree chk_33m_sm3 1 6 = true := by decide
private lemma dr_33m_sm3_chunks_ok : allTree chk_33m_sm3 3 0 = true := by
  have n_d1_0 : allTree chk_33m_sm3 1 0 = true := allTree_succ_intro dr_33m_sm3_c_0 dr_33m_sm3_c_1
  have n_d1_2 : allTree chk_33m_sm3 1 2 = true := allTree_succ_intro dr_33m_sm3_c_2 dr_33m_sm3_c_3
  have n_d2_0 : allTree chk_33m_sm3 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_33m_sm3 1 4 = true := allTree_succ_intro dr_33m_sm3_c_4 dr_33m_sm3_emp_d0_5
  have n_d2_4 : allTree chk_33m_sm3 2 4 = true := allTree_succ_intro n_d1_4 dr_33m_sm3_emp_d1_6
  have n_d3_0 : allTree chk_33m_sm3 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  exact n_d3_0

private def ksB_33m_sm4 : List (ℕ × ℕ) := [(130, 8), (131, 8), (132, 7), (133, 7), (134, 7), (135, 6), (136, 159), (137, 74), (138, 48), (139, 36), (140, 29), (141, 24), (142, 21), (143, 18), (144, 17), (145, 15), (146, 14), (147, 13), (148, 12), (149, 11), (150, 10), (151, 10), (152, 9), (153, 9), (154, 9), (155, 8), (156, 8), (157, 8), (158, 485), (159, 119), (160, 68), (161, 48)]
private lemma ksB_33m_sm4_sort : strictSorted (ksB_33m_sm4.map Prod.fst) = true := by decide
private lemma ksB_33m_sm4_ok : ksB_33m_sm4.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 33 false kb.2 kb.1) = true := by decide

private def chk_33m_sm4 (j : ℕ) : Bool := checkDRChunk 33 false mac_33m ksB_33m_sm4 16 5 (j * 2 ^ 5)
private lemma dr_33m_sm4_c_0 : allTree chk_33m_sm4 0 0 = true := by decide
private lemma dr_33m_sm4_c_1 : allTree chk_33m_sm4 0 1 = true := by decide
private lemma dr_33m_sm4_c_2 : allTree chk_33m_sm4 0 2 = true := by decide
private lemma dr_33m_sm4_c_3 : allTree chk_33m_sm4 0 3 = true := by decide
private lemma dr_33m_sm4_c_4 : allTree chk_33m_sm4 0 4 = true := by decide
private lemma dr_33m_sm4_c_5 : allTree chk_33m_sm4 0 5 = true := by decide
private lemma dr_33m_sm4_c_6 : allTree chk_33m_sm4 0 6 = true := by decide
private lemma dr_33m_sm4_c_7 : allTree chk_33m_sm4 0 7 = true := by decide
private lemma dr_33m_sm4_chunks_ok : allTree chk_33m_sm4 3 0 = true := by
  have n_d1_0 : allTree chk_33m_sm4 1 0 = true := allTree_succ_intro dr_33m_sm4_c_0 dr_33m_sm4_c_1
  have n_d1_2 : allTree chk_33m_sm4 1 2 = true := allTree_succ_intro dr_33m_sm4_c_2 dr_33m_sm4_c_3
  have n_d2_0 : allTree chk_33m_sm4 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_33m_sm4 1 4 = true := allTree_succ_intro dr_33m_sm4_c_4 dr_33m_sm4_c_5
  have n_d1_6 : allTree chk_33m_sm4 1 6 = true := allTree_succ_intro dr_33m_sm4_c_6 dr_33m_sm4_c_7
  have n_d2_4 : allTree chk_33m_sm4 2 4 = true := allTree_succ_intro n_d1_4 n_d1_6
  have n_d3_0 : allTree chk_33m_sm4 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  exact n_d3_0

private def ksB_33m_sm5 : List (ℕ × ℕ) := [(162, 37), (163, 31), (164, 26), (165, 23), (166, 20), (167, 18), (168, 17), (169, 15), (170, 14), (171, 13), (172, 12), (173, 12), (174, 11), (175, 10), (176, 10), (177, 10), (178, 9), (179, 9), (180, 8), (181, 224), (182, 100), (183, 65), (184, 48), (185, 39), (186, 32), (187, 28), (188, 24), (189, 22), (190, 20), (191, 18), (192, 17), (193, 15)]
private lemma ksB_33m_sm5_sort : strictSorted (ksB_33m_sm5.map Prod.fst) = true := by decide
private lemma ksB_33m_sm5_ok : ksB_33m_sm5.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 33 false kb.2 kb.1) = true := by decide

private def chk_33m_sm5 (j : ℕ) : Bool := checkDRChunk 33 false mac_33m ksB_33m_sm5 16 5 (j * 2 ^ 5)
private lemma dr_33m_sm5_c_0 : allTree chk_33m_sm5 0 0 = true := by decide
private lemma dr_33m_sm5_c_1 : allTree chk_33m_sm5 0 1 = true := by decide
private lemma dr_33m_sm5_c_2 : allTree chk_33m_sm5 0 2 = true := by decide
private lemma dr_33m_sm5_c_3 : allTree chk_33m_sm5 0 3 = true := by decide
private lemma dr_33m_sm5_chunks_ok : allTree chk_33m_sm5 2 0 = true := by
  have n_d1_0 : allTree chk_33m_sm5 1 0 = true := allTree_succ_intro dr_33m_sm5_c_0 dr_33m_sm5_c_1
  have n_d1_2 : allTree chk_33m_sm5 1 2 = true := allTree_succ_intro dr_33m_sm5_c_2 dr_33m_sm5_c_3
  have n_d2_0 : allTree chk_33m_sm5 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0

private def ksB_33m_sm6 : List (ℕ × ℕ) := [(194, 14), (195, 13), (196, 13), (197, 12), (198, 11), (199, 11), (200, 10), (201, 10), (202, 10), (204, 159), (205, 89), (206, 63), (207, 48), (208, 39), (209, 33), (210, 29), (211, 26), (212, 23), (213, 21), (214, 19), (215, 18), (216, 17), (217, 15), (218, 15), (219, 14), (220, 13), (221, 12), (222, 12), (223, 11), (224, 11), (225, 10), (226, 299)]
private lemma ksB_33m_sm6_sort : strictSorted (ksB_33m_sm6.map Prod.fst) = true := by decide
private lemma ksB_33m_sm6_ok : ksB_33m_sm6.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 33 false kb.2 kb.1) = true := by decide

private def chk_33m_sm6 (j : ℕ) : Bool := checkDRChunk 33 false mac_33m ksB_33m_sm6 16 5 (j * 2 ^ 5)
private lemma dr_33m_sm6_c_0 : allTree chk_33m_sm6 0 0 = true := by decide
private lemma dr_33m_sm6_c_1 : allTree chk_33m_sm6 0 1 = true := by decide
private lemma dr_33m_sm6_c_2 : allTree chk_33m_sm6 0 2 = true := by decide
private lemma dr_33m_sm6_c_3 : allTree chk_33m_sm6 0 3 = true := by decide
private lemma dr_33m_sm6_c_4 : allTree chk_33m_sm6 0 4 = true := by decide
private lemma dr_33m_sm6_emp_d0_5 : allTree chk_33m_sm6 0 5 = true := by decide
private lemma dr_33m_sm6_emp_d1_6 : allTree chk_33m_sm6 1 6 = true := by decide
private lemma dr_33m_sm6_chunks_ok : allTree chk_33m_sm6 3 0 = true := by
  have n_d1_0 : allTree chk_33m_sm6 1 0 = true := allTree_succ_intro dr_33m_sm6_c_0 dr_33m_sm6_c_1
  have n_d1_2 : allTree chk_33m_sm6 1 2 = true := allTree_succ_intro dr_33m_sm6_c_2 dr_33m_sm6_c_3
  have n_d2_0 : allTree chk_33m_sm6 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_33m_sm6 1 4 = true := allTree_succ_intro dr_33m_sm6_c_4 dr_33m_sm6_emp_d0_5
  have n_d2_4 : allTree chk_33m_sm6 2 4 = true := allTree_succ_intro n_d1_4 dr_33m_sm6_emp_d1_6
  have n_d3_0 : allTree chk_33m_sm6 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  exact n_d3_0

private def ksB_33m_sm7 : List (ℕ × ℕ) := [(227, 129), (228, 82), (229, 61), (230, 48), (231, 40), (232, 34), (233, 30), (234, 27), (235, 24), (236, 22), (237, 20), (238, 19), (239, 18), (240, 17), (241, 16), (242, 15), (243, 14), (244, 13), (245, 13), (246, 12), (247, 12), (249, 202), (250, 111)]
private lemma ksB_33m_sm7_sort : strictSorted (ksB_33m_sm7.map Prod.fst) = true := by decide
private lemma ksB_33m_sm7_ok : ksB_33m_sm7.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 33 false kb.2 kb.1) = true := by decide

private def chk_33m_sm7 (j : ℕ) : Bool := checkDRChunk 33 false mac_33m ksB_33m_sm7 16 5 (j * 2 ^ 5)
private lemma dr_33m_sm7_c_0 : allTree chk_33m_sm7 0 0 = true := by decide
private lemma dr_33m_sm7_c_1 : allTree chk_33m_sm7 0 1 = true := by decide
private lemma dr_33m_sm7_c_2 : allTree chk_33m_sm7 0 2 = true := by decide
private lemma dr_33m_sm7_c_3 : allTree chk_33m_sm7 0 3 = true := by decide
private lemma dr_33m_sm7_chunks_ok : allTree chk_33m_sm7 2 0 = true := by
  have n_d1_0 : allTree chk_33m_sm7 1 0 = true := allTree_succ_intro dr_33m_sm7_c_0 dr_33m_sm7_c_1
  have n_d1_2 : allTree chk_33m_sm7 1 2 = true := allTree_succ_intro dr_33m_sm7_c_2 dr_33m_sm7_c_3
  have n_d2_0 : allTree chk_33m_sm7 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0
private def cov_33m_fn : ℕ → Bool := checkKsCover 2 250 [ksB_33m_big, ksB_33m_sm0, ksB_33m_sm1, ksB_33m_sm2, ksB_33m_sm3, ksB_33m_sm4, ksB_33m_sm5, ksB_33m_sm6, ksB_33m_sm7]
private lemma cov_33m_c0 : allTree cov_33m_fn 6 0 = true := by decide
private lemma cov_33m_c1 : allTree cov_33m_fn 6 64 = true := by decide
private lemma cov_33m_c2 : allTree cov_33m_fn 6 128 = true := by decide
private lemma cov_33m_c3 : allTree cov_33m_fn 6 192 = true := by decide
private lemma cov_33m_c4 : allTree cov_33m_fn 6 256 = true := by decide
private lemma cov_33m_c5 : allTree cov_33m_fn 6 320 = true := by decide
private lemma cov_33m_c6 : allTree cov_33m_fn 6 384 = true := by decide
private lemma cov_33m_c7 : allTree cov_33m_fn 6 448 = true := by decide

private lemma cov_33m_ok : allTree cov_33m_fn 9 0 = true := by
  have g0 := allTree_succ_intro cov_33m_c0 cov_33m_c1
  have g1 := allTree_succ_intro cov_33m_c2 cov_33m_c3
  have g2 := allTree_succ_intro cov_33m_c4 cov_33m_c5
  have g3 := allTree_succ_intro cov_33m_c6 cov_33m_c7
  exact allTree_succ_intro (allTree_succ_intro g0 g1) (allTree_succ_intro g2 g3)


private lemma dr_33m_range_empty :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 33 (-1) k → False := by
  intro k hk_lo hk_hi c
  obtain ⟨L, hL_mem, ⟨k', B⟩, hkb_mem, hfst⟩ :=
    checkKsCover_mem (sublists := [ksB_33m_big, ksB_33m_sm0, ksB_33m_sm1, ksB_33m_sm2, ksB_33m_sm3, ksB_33m_sm4, ksB_33m_sm5, ksB_33m_sm6, ksB_33m_sm7]) cov_33m_ok hk_lo hk_hi (by omega)
  dsimp at hfst; subst hfst
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL_mem
  rcases hL_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkDRList_sound (a := 33) (k_hi := 250) (dOdd := 5) (dChunks := 5)
      (b := (-1)) (macT := mac_33m) (ksB := ksB_33m_big) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_33m check_mac_33m ksB_33m_big_sort ksB_33m_big_ok dr_33m_big_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 33) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := (-1)) (macT := mac_33m) (ksB := ksB_33m_sm0) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_33m check_mac_33m ksB_33m_sm0_sort ksB_33m_sm0_ok dr_33m_sm0_ok hkb_mem c
  · exact checkDRList_sound (a := 33) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := (-1)) (macT := mac_33m) (ksB := ksB_33m_sm1) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_33m check_mac_33m ksB_33m_sm1_sort ksB_33m_sm1_ok dr_33m_sm1_ok hkb_mem c
  · exact checkDRList_sound (a := 33) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := (-1)) (macT := mac_33m) (ksB := ksB_33m_sm2) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_33m check_mac_33m ksB_33m_sm2_sort ksB_33m_sm2_ok dr_33m_sm2_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 33) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := (-1)) (macT := mac_33m) (ksB := ksB_33m_sm3) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_33m check_mac_33m ksB_33m_sm3_sort ksB_33m_sm3_ok dr_33m_sm3_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 33) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := (-1)) (macT := mac_33m) (ksB := ksB_33m_sm4) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_33m check_mac_33m ksB_33m_sm4_sort ksB_33m_sm4_ok dr_33m_sm4_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 33) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := (-1)) (macT := mac_33m) (ksB := ksB_33m_sm5) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_33m check_mac_33m ksB_33m_sm5_sort ksB_33m_sm5_ok dr_33m_sm5_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 33) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := (-1)) (macT := mac_33m) (ksB := ksB_33m_sm6) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_33m check_mac_33m ksB_33m_sm6_sort ksB_33m_sm6_ok dr_33m_sm6_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 33) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := (-1)) (macT := mac_33m) (ksB := ksB_33m_sm7) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_33m check_mac_33m ksB_33m_sm7_sort ksB_33m_sm7_ok dr_33m_sm7_chunks_ok hkb_mem c

private def mac_35p (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) ((5, 105043750, 423553)) ((2, 2450, 29))) (cond (Nat.ble r 6) ((3, 85750, 1689)) ((5, 210087500, 5769453)))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) ((5, 105043750, 3706089)) ((4, 6002500, 258633))) (cond (Nat.ble r 14) ((3, 171500, 8733)) ((6, 3676531250, 215856953))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) ((2, 2450, 163)) ((3, 171500, 12749))) (cond (Nat.ble r 22) ((3, 85750, 7053)) ((4, 3001250, 269999)))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) ((4, 6002500, 586933)) ((4, 6002500, 633789))) (cond (Nat.ble r 30) ((5, 105043750, 11914053)) ((7, 128678593750, 15597405303)))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) ((3, 171500, 22129)) ((2, 9800, 1341))) (cond (Nat.ble r 38) ((2, 4900, 709)) ((4, 3001250, 457577)))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) ((4, 6002500, 962089)) ((4, 3001250, 504473))) (cond (Nat.ble r 46) ((2, 2450, 431)) ((3, 1372000, 252053))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) ((2, 9800, 1877)) ((3, 343000, 68373))) (cond (Nat.ble r 54) ((1, 140, 29)) ((3, 85750, 18433)))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) ((4, 3001250, 668623)) ((5, 210087500, 48443553))) (cond (Nat.ble r 62) ((3, 171500, 40889)) ((5, 210087500, 51726089))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) ((3, 343000, 87133)) ((3, 85750, 22453))) (cond (Nat.ble r 70) ((3, 171500, 46253)) ((4, 12005000, 3330933)))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) ((5, 210087500, 59934053)) ((4, 3001250, 879629))) (cond (Nat.ble r 78) ((2, 9800, 2949)) ((5, 105043750, 32428279))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) ((3, 85750, 27143)) ((2, 19600, 6357))) (cond (Nat.ble r 86) ((1, 280, 93)) ((5, 105043750, 35710903)))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) ((4, 3001250, 1043779)) ((4, 3001250, 1067207))) (cond (Nat.ble r 94) ((3, 343000, 124653)) ((5, 420175000, 155974053)))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) ((2, 19600, 7429)) ((4, 3001250, 1161003))) (cond (Nat.ble r 102) ((2, 2450, 967)) ((5, 105043750, 42276133)))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) ((4, 3001250, 1231357)) ((3, 85750, 35851))) (cond (Nat.ble r 110) ((3, 85750, 36523)) ((4, 6002500, 2603357))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) ((4, 3001250, 1325153)) ((4, 6002500, 2697153))) (cond (Nat.ble r 118) ((0, 256, 117)) ((3, 171500, 79741)))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) ((3, 85750, 40541)) ((4, 12005000, 5769453))) (cond (Nat.ble r 126) ((2, 19600, 9573)) ((4, 24010000, 11914053)))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) ((4, 6002500, 3025453)) ((1, 4480, 2293))) (cond (Nat.ble r 134) ((2, 9800, 5093)) ((6, 3676531250, 1939231053)))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) ((4, 12005000, 6426053)) ((5, 105043750, 57047953))) (cond (Nat.ble r 142) ((4, 3001250, 1653453)) ((5, 210087500, 117378433))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) ((1, 2240, 1269)) ((4, 3001250, 1723733))) (cond (Nat.ble r 150) ((2, 4900, 2853)) ((3, 343000, 202357)))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) ((5, 105043750, 62793203)) ((5, 105043750, 63613183))) (cond (Nat.ble r 158) ((4, 6002500, 3682053)) ((6, 7353062500, 4567811553)))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) ((4, 3001250, 1887883)) ((3, 85750, 54609))) (cond (Nat.ble r 166) ((3, 85750, 55283)) ((3, 686000, 447589)))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) ((5, 105043750, 69358433)) ((3, 171500, 114577))) (cond (Nat.ble r 174) ((1, 1120, 757)) ((4, 3001250, 2051991))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) ((3, 85750, 59299)) ((4, 3001250, 2098889))) (cond (Nat.ble r 182) ((2, 2450, 1733)) ((2, 78400, 56053)))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) ((3, 171500, 123957)) ((6, 3676531250, 2686027803))) (cond (Nat.ble r 190) ((4, 3001250, 2216183)) ((6, 3676531250, 2743472183))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) ((4, 3001250, 2263039)) ((2, 4900, 3733))) (cond (Nat.ble r 198) ((4, 3001250, 2310053)) ((5, 105043750, 81667539)))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) ((6, 3676531250, 2887111553)) ((3, 343000, 272029))) (cond (Nat.ble r 206) ((3, 85750, 68679)) ((4, 12005000, 9708589))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) ((2, 4900, 4001)) ((3, 85750, 70687))) (cond (Nat.ble r 214) ((2, 2450, 2039)) ((4, 6002500, 5041873)))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) ((3, 343000, 290789)) ((3, 686000, 586933))) (cond (Nat.ble r 222) ((4, 3001250, 2591339)) ((6, 3676531250, 3203038589)))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) ((3, 85750, 75377)) ((3, 171500, 152093))) (cond (Nat.ble r 230) ((1, 560, 501)) ((4, 6002500, 5417029)))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) ((3, 686000, 624453)) ((2, 39200, 35989))) (cond (Nat.ble r 238) ((2, 4900, 4537)) ((5, 105043750, 98080623))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) ((3, 171500, 161473)) ((5, 105043750, 99722053))) (cond (Nat.ble r 246) ((1, 70, 67)) ((4, 3001250, 2896093)))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) ((2, 39200, 38133)) ((5, 105043750, 103004589))) (cond (Nat.ble r 254) ((3, 85750, 84757)) ((5, 105043750, 104645857))))))))
private lemma check_mac_35p : checkMacTable 35 true mac_35p = true := by decide
private lemma hpow_35p : fastPowR 35 10 250 < (((2 ^ 256) ^ 2) ^ 2) ^ 2 := by decide


private def ksB_35p_big : List (ℕ × ℕ) := [(116, 1509), (201, 588), (232, 1509)]
private lemma ksB_35p_big_sort : strictSorted (ksB_35p_big.map Prod.fst) = true := by decide
private lemma ksB_35p_big_ok : ksB_35p_big.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 5 * 2 ^ 5)) &&
    checkBmin2048 35 true kb.2 kb.1) = true := by decide

private def chk_35p_big (j : ℕ) : Bool := checkDRChunk 35 true mac_35p ksB_35p_big 16 5 (j * 2 ^ 5)
private lemma dr_35p_big_c_0 : allTree chk_35p_big 0 0 = true := by decide
private lemma dr_35p_big_c_1 : allTree chk_35p_big 0 1 = true := by decide
private lemma dr_35p_big_c_2 : allTree chk_35p_big 0 2 = true := by decide
private lemma dr_35p_big_c_3 : allTree chk_35p_big 0 3 = true := by decide
private lemma dr_35p_big_c_4 : allTree chk_35p_big 0 4 = true := by decide
private lemma dr_35p_big_c_5 : allTree chk_35p_big 0 5 = true := by decide
private lemma dr_35p_big_c_6 : allTree chk_35p_big 0 6 = true := by decide
private lemma dr_35p_big_c_7 : allTree chk_35p_big 0 7 = true := by decide
private lemma dr_35p_big_c_8 : allTree chk_35p_big 0 8 = true := by decide
private lemma dr_35p_big_c_9 : allTree chk_35p_big 0 9 = true := by decide
private lemma dr_35p_big_c_10 : allTree chk_35p_big 0 10 = true := by decide
private lemma dr_35p_big_c_11 : allTree chk_35p_big 0 11 = true := by decide
private lemma dr_35p_big_c_12 : allTree chk_35p_big 0 12 = true := by decide
private lemma dr_35p_big_c_13 : allTree chk_35p_big 0 13 = true := by decide
private lemma dr_35p_big_c_14 : allTree chk_35p_big 0 14 = true := by decide
private lemma dr_35p_big_c_15 : allTree chk_35p_big 0 15 = true := by decide
private lemma dr_35p_big_c_16 : allTree chk_35p_big 0 16 = true := by decide
private lemma dr_35p_big_c_17 : allTree chk_35p_big 0 17 = true := by decide
private lemma dr_35p_big_c_18 : allTree chk_35p_big 0 18 = true := by decide
private lemma dr_35p_big_c_19 : allTree chk_35p_big 0 19 = true := by decide
private lemma dr_35p_big_c_20 : allTree chk_35p_big 0 20 = true := by decide
private lemma dr_35p_big_c_21 : allTree chk_35p_big 0 21 = true := by decide
private lemma dr_35p_big_c_22 : allTree chk_35p_big 0 22 = true := by decide
private lemma dr_35p_big_c_23 : allTree chk_35p_big 0 23 = true := by decide
private lemma dr_35p_big_emp_d3_24 : allTree chk_35p_big 3 24 = true := by decide
private lemma dr_35p_big_chunks_ok : allTree chk_35p_big 5 0 = true := by
  have n_d1_0 : allTree chk_35p_big 1 0 = true := allTree_succ_intro dr_35p_big_c_0 dr_35p_big_c_1
  have n_d1_2 : allTree chk_35p_big 1 2 = true := allTree_succ_intro dr_35p_big_c_2 dr_35p_big_c_3
  have n_d2_0 : allTree chk_35p_big 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_35p_big 1 4 = true := allTree_succ_intro dr_35p_big_c_4 dr_35p_big_c_5
  have n_d1_6 : allTree chk_35p_big 1 6 = true := allTree_succ_intro dr_35p_big_c_6 dr_35p_big_c_7
  have n_d2_4 : allTree chk_35p_big 2 4 = true := allTree_succ_intro n_d1_4 n_d1_6
  have n_d3_0 : allTree chk_35p_big 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  have n_d1_8 : allTree chk_35p_big 1 8 = true := allTree_succ_intro dr_35p_big_c_8 dr_35p_big_c_9
  have n_d1_10 : allTree chk_35p_big 1 10 = true := allTree_succ_intro dr_35p_big_c_10 dr_35p_big_c_11
  have n_d2_8 : allTree chk_35p_big 2 8 = true := allTree_succ_intro n_d1_8 n_d1_10
  have n_d1_12 : allTree chk_35p_big 1 12 = true := allTree_succ_intro dr_35p_big_c_12 dr_35p_big_c_13
  have n_d1_14 : allTree chk_35p_big 1 14 = true := allTree_succ_intro dr_35p_big_c_14 dr_35p_big_c_15
  have n_d2_12 : allTree chk_35p_big 2 12 = true := allTree_succ_intro n_d1_12 n_d1_14
  have n_d3_8 : allTree chk_35p_big 3 8 = true := allTree_succ_intro n_d2_8 n_d2_12
  have n_d4_0 : allTree chk_35p_big 4 0 = true := allTree_succ_intro n_d3_0 n_d3_8
  have n_d1_16 : allTree chk_35p_big 1 16 = true := allTree_succ_intro dr_35p_big_c_16 dr_35p_big_c_17
  have n_d1_18 : allTree chk_35p_big 1 18 = true := allTree_succ_intro dr_35p_big_c_18 dr_35p_big_c_19
  have n_d2_16 : allTree chk_35p_big 2 16 = true := allTree_succ_intro n_d1_16 n_d1_18
  have n_d1_20 : allTree chk_35p_big 1 20 = true := allTree_succ_intro dr_35p_big_c_20 dr_35p_big_c_21
  have n_d1_22 : allTree chk_35p_big 1 22 = true := allTree_succ_intro dr_35p_big_c_22 dr_35p_big_c_23
  have n_d2_20 : allTree chk_35p_big 2 20 = true := allTree_succ_intro n_d1_20 n_d1_22
  have n_d3_16 : allTree chk_35p_big 3 16 = true := allTree_succ_intro n_d2_16 n_d2_20
  have n_d4_16 : allTree chk_35p_big 4 16 = true := allTree_succ_intro n_d3_16 dr_35p_big_emp_d3_24
  have n_d5_0 : allTree chk_35p_big 5 0 = true := allTree_succ_intro n_d4_0 n_d4_16
  exact n_d5_0

private def ksB_35p_sm0 : List (ℕ × ℕ) := [(2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (7, 4), (8, 1), (9, 1), (10, 1), (11, 1), (12, 2), (13, 2), (14, 4), (15, 11), (16, 1), (17, 1), (18, 2), (19, 2), (20, 2), (21, 4), (22, 6), (23, 36), (24, 2), (25, 2), (26, 2), (27, 3), (28, 4), (29, 5), (30, 11), (31, 2), (32, 2), (33, 2)]
private lemma ksB_35p_sm0_sort : strictSorted (ksB_35p_sm0.map Prod.fst) = true := by decide
private lemma ksB_35p_sm0_ok : ksB_35p_sm0.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 35 true kb.2 kb.1) = true := by decide

private def chk_35p_sm0 (j : ℕ) : Bool := checkDRChunk 35 true mac_35p ksB_35p_sm0 16 5 (j * 2 ^ 5)
private lemma dr_35p_sm0_ok : allTree chk_35p_sm0 0 0 = true := by decide

private def ksB_35p_sm1 : List (ℕ × ℕ) := [(34, 3), (35, 4), (36, 5), (37, 8), (38, 18), (39, 2), (40, 2), (41, 3), (42, 4), (43, 5), (44, 6), (45, 11), (46, 36), (47, 3), (48, 3), (49, 4), (50, 4), (51, 6), (52, 8), (53, 15), (54, 119), (55, 3), (56, 4), (57, 4), (58, 5), (59, 7), (60, 11), (61, 23), (62, 3), (63, 4), (64, 4), (65, 5)]
private lemma ksB_35p_sm1_sort : strictSorted (ksB_35p_sm1.map Prod.fst) = true := by decide
private lemma ksB_35p_sm1_ok : ksB_35p_sm1.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 1 * 2 ^ 5)) &&
    checkBmin2048 35 true kb.2 kb.1) = true := by decide

private def chk_35p_sm1 (j : ℕ) : Bool := checkDRChunk 35 true mac_35p ksB_35p_sm1 16 5 (j * 2 ^ 5)
private lemma dr_35p_sm1_c_0 : allTree chk_35p_sm1 0 0 = true := by decide
private lemma dr_35p_sm1_c_1 : allTree chk_35p_sm1 0 1 = true := by decide
private lemma dr_35p_sm1_chunks_ok : allTree chk_35p_sm1 1 0 = true := by
  have n_d1_0 : allTree chk_35p_sm1 1 0 = true := allTree_succ_intro dr_35p_sm1_c_0 dr_35p_sm1_c_1
  exact n_d1_0

private def ksB_35p_sm2 : List (ℕ × ℕ) := [(66, 6), (67, 9), (68, 14), (69, 36), (70, 4), (71, 4), (72, 5), (73, 6), (74, 8), (75, 11), (76, 18), (77, 71), (78, 4), (79, 5), (80, 6), (81, 7), (82, 9), (83, 13), (84, 25), (85, 321), (86, 5), (87, 5), (88, 6), (89, 8), (90, 11), (91, 16), (92, 36), (93, 4), (94, 5), (95, 6), (96, 7), (97, 9)]
private lemma ksB_35p_sm2_sort : strictSorted (ksB_35p_sm2.map Prod.fst) = true := by decide
private lemma ksB_35p_sm2_ok : ksB_35p_sm2.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 35 true kb.2 kb.1) = true := by decide

private def chk_35p_sm2 (j : ℕ) : Bool := checkDRChunk 35 true mac_35p ksB_35p_sm2 16 5 (j * 2 ^ 5)
private lemma dr_35p_sm2_c_0 : allTree chk_35p_sm2 0 0 = true := by decide
private lemma dr_35p_sm2_c_1 : allTree chk_35p_sm2 0 1 = true := by decide
private lemma dr_35p_sm2_c_2 : allTree chk_35p_sm2 0 2 = true := by decide
private lemma dr_35p_sm2_c_3 : allTree chk_35p_sm2 0 3 = true := by decide
private lemma dr_35p_sm2_c_4 : allTree chk_35p_sm2 0 4 = true := by decide
private lemma dr_35p_sm2_c_5 : allTree chk_35p_sm2 0 5 = true := by decide
private lemma dr_35p_sm2_emp_d1_6 : allTree chk_35p_sm2 1 6 = true := by decide
private lemma dr_35p_sm2_chunks_ok : allTree chk_35p_sm2 3 0 = true := by
  have n_d1_0 : allTree chk_35p_sm2 1 0 = true := allTree_succ_intro dr_35p_sm2_c_0 dr_35p_sm2_c_1
  have n_d1_2 : allTree chk_35p_sm2 1 2 = true := allTree_succ_intro dr_35p_sm2_c_2 dr_35p_sm2_c_3
  have n_d2_0 : allTree chk_35p_sm2 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_35p_sm2 1 4 = true := allTree_succ_intro dr_35p_sm2_c_4 dr_35p_sm2_c_5
  have n_d2_4 : allTree chk_35p_sm2 2 4 = true := allTree_succ_intro n_d1_4 dr_35p_sm2_emp_d1_6
  have n_d3_0 : allTree chk_35p_sm2 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  exact n_d3_0

private def ksB_35p_sm3 : List (ℕ × ℕ) := [(98, 13), (99, 21), (100, 58), (101, 5), (102, 6), (103, 7), (104, 8), (105, 11), (106, 15), (107, 27), (108, 119), (109, 5), (110, 6), (111, 8), (112, 9), (113, 12), (114, 18), (115, 36), (117, 6), (118, 7), (119, 8), (120, 11), (121, 14), (122, 23), (123, 52), (124, 6), (125, 7), (126, 8), (127, 9), (128, 12), (129, 17), (130, 28)]
private lemma ksB_35p_sm3_sort : strictSorted (ksB_35p_sm3.map Prod.fst) = true := by decide
private lemma ksB_35p_sm3_ok : ksB_35p_sm3.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 1 * 2 ^ 5)) &&
    checkBmin2048 35 true kb.2 kb.1) = true := by decide

private def chk_35p_sm3 (j : ℕ) : Bool := checkDRChunk 35 true mac_35p ksB_35p_sm3 16 5 (j * 2 ^ 5)
private lemma dr_35p_sm3_c_0 : allTree chk_35p_sm3 0 0 = true := by decide
private lemma dr_35p_sm3_c_1 : allTree chk_35p_sm3 0 1 = true := by decide
private lemma dr_35p_sm3_chunks_ok : allTree chk_35p_sm3 1 0 = true := by
  have n_d1_0 : allTree chk_35p_sm3 1 0 = true := allTree_succ_intro dr_35p_sm3_c_0 dr_35p_sm3_c_1
  exact n_d1_0

private def ksB_35p_sm4 : List (ℕ × ℕ) := [(131, 85), (132, 6), (133, 7), (134, 9), (135, 11), (136, 14), (137, 20), (138, 36), (139, 194), (140, 7), (141, 8), (142, 10), (143, 12), (144, 16), (145, 24), (146, 49), (147, 7), (148, 8), (149, 9), (150, 11), (151, 13), (152, 18), (153, 29), (154, 71), (155, 7), (156, 8), (157, 10), (158, 12), (159, 15), (160, 21), (161, 36), (162, 119)]
private lemma ksB_35p_sm4_sort : strictSorted (ksB_35p_sm4.map Prod.fst) = true := by decide
private lemma ksB_35p_sm4_ok : ksB_35p_sm4.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 35 true kb.2 kb.1) = true := by decide

private def chk_35p_sm4 (j : ℕ) : Bool := checkDRChunk 35 true mac_35p ksB_35p_sm4 16 5 (j * 2 ^ 5)
private lemma dr_35p_sm4_c_0 : allTree chk_35p_sm4 0 0 = true := by decide
private lemma dr_35p_sm4_c_1 : allTree chk_35p_sm4 0 1 = true := by decide
private lemma dr_35p_sm4_c_2 : allTree chk_35p_sm4 0 2 = true := by decide
private lemma dr_35p_sm4_c_3 : allTree chk_35p_sm4 0 3 = true := by decide
private lemma dr_35p_sm4_chunks_ok : allTree chk_35p_sm4 2 0 = true := by
  have n_d1_0 : allTree chk_35p_sm4 1 0 = true := allTree_succ_intro dr_35p_sm4_c_0 dr_35p_sm4_c_1
  have n_d1_2 : allTree chk_35p_sm4 1 2 = true := allTree_succ_intro dr_35p_sm4_c_2 dr_35p_sm4_c_3
  have n_d2_0 : allTree chk_35p_sm4 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0

private def ksB_35p_sm5 : List (ℕ × ℕ) := [(163, 8), (164, 9), (165, 11), (166, 13), (167, 17), (168, 25), (169, 47), (170, 321), (171, 8), (172, 10), (173, 12), (174, 15), (175, 20), (176, 30), (177, 63), (178, 8), (179, 9), (180, 11), (181, 13), (182, 16), (183, 23), (184, 36), (185, 93), (186, 9), (187, 10), (188, 12), (189, 14), (190, 18), (191, 26), (192, 45), (193, 165), (194, 9)]
private lemma ksB_35p_sm5_sort : strictSorted (ksB_35p_sm5.map Prod.fst) = true := by decide
private lemma ksB_35p_sm5_ok : ksB_35p_sm5.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 35 true kb.2 kb.1) = true := by decide

private def chk_35p_sm5 (j : ℕ) : Bool := checkDRChunk 35 true mac_35p ksB_35p_sm5 16 5 (j * 2 ^ 5)
private lemma dr_35p_sm5_c_0 : allTree chk_35p_sm5 0 0 = true := by decide
private lemma dr_35p_sm5_c_1 : allTree chk_35p_sm5 0 1 = true := by decide
private lemma dr_35p_sm5_c_2 : allTree chk_35p_sm5 0 2 = true := by decide
private lemma dr_35p_sm5_c_3 : allTree chk_35p_sm5 0 3 = true := by decide
private lemma dr_35p_sm5_c_4 : allTree chk_35p_sm5 0 4 = true := by decide
private lemma dr_35p_sm5_c_5 : allTree chk_35p_sm5 0 5 = true := by decide
private lemma dr_35p_sm5_emp_d1_6 : allTree chk_35p_sm5 1 6 = true := by decide
private lemma dr_35p_sm5_chunks_ok : allTree chk_35p_sm5 3 0 = true := by
  have n_d1_0 : allTree chk_35p_sm5 1 0 = true := allTree_succ_intro dr_35p_sm5_c_0 dr_35p_sm5_c_1
  have n_d1_2 : allTree chk_35p_sm5 1 2 = true := allTree_succ_intro dr_35p_sm5_c_2 dr_35p_sm5_c_3
  have n_d2_0 : allTree chk_35p_sm5 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_35p_sm5 1 4 = true := allTree_succ_intro dr_35p_sm5_c_4 dr_35p_sm5_c_5
  have n_d2_4 : allTree chk_35p_sm5 2 4 = true := allTree_succ_intro n_d1_4 dr_35p_sm5_emp_d1_6
  have n_d3_0 : allTree chk_35p_sm5 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  exact n_d3_0

private def ksB_35p_sm6 : List (ℕ × ℕ) := [(195, 11), (196, 13), (197, 16), (198, 21), (199, 31), (200, 58), (202, 10), (203, 12), (204, 14), (205, 17), (206, 24), (207, 36), (208, 79), (209, 9), (210, 11), (211, 13), (212, 15), (213, 19), (214, 27), (215, 44), (216, 119), (217, 10), (218, 11), (219, 14), (220, 17), (221, 22), (222, 31), (223, 55), (224, 228), (225, 11), (226, 12), (227, 15)]
private lemma ksB_35p_sm6_sort : strictSorted (ksB_35p_sm6.map Prod.fst) = true := by decide
private lemma ksB_35p_sm6_ok : ksB_35p_sm6.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 35 true kb.2 kb.1) = true := by decide

private def chk_35p_sm6 (j : ℕ) : Bool := checkDRChunk 35 true mac_35p ksB_35p_sm6 16 5 (j * 2 ^ 5)
private lemma dr_35p_sm6_c_0 : allTree chk_35p_sm6 0 0 = true := by decide
private lemma dr_35p_sm6_c_1 : allTree chk_35p_sm6 0 1 = true := by decide
private lemma dr_35p_sm6_c_2 : allTree chk_35p_sm6 0 2 = true := by decide
private lemma dr_35p_sm6_c_3 : allTree chk_35p_sm6 0 3 = true := by decide
private lemma dr_35p_sm6_chunks_ok : allTree chk_35p_sm6 2 0 = true := by
  have n_d1_0 : allTree chk_35p_sm6 1 0 = true := allTree_succ_intro dr_35p_sm6_c_0 dr_35p_sm6_c_1
  have n_d1_2 : allTree chk_35p_sm6 1 2 = true := allTree_succ_intro dr_35p_sm6_c_2 dr_35p_sm6_c_3
  have n_d2_0 : allTree chk_35p_sm6 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0

private def ksB_35p_sm7 : List (ℕ × ℕ) := [(228, 18), (229, 24), (230, 36), (231, 71), (233, 11), (234, 13), (235, 16), (236, 20), (237, 28), (238, 43), (239, 98), (240, 11), (241, 12), (242, 14), (243, 18), (244, 23), (245, 31), (246, 52), (247, 152), (248, 11), (249, 13), (250, 16)]
private lemma ksB_35p_sm7_sort : strictSorted (ksB_35p_sm7.map Prod.fst) = true := by decide
private lemma ksB_35p_sm7_ok : ksB_35p_sm7.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 35 true kb.2 kb.1) = true := by decide

private def chk_35p_sm7 (j : ℕ) : Bool := checkDRChunk 35 true mac_35p ksB_35p_sm7 16 5 (j * 2 ^ 5)
private lemma dr_35p_sm7_c_0 : allTree chk_35p_sm7 0 0 = true := by decide
private lemma dr_35p_sm7_c_1 : allTree chk_35p_sm7 0 1 = true := by decide
private lemma dr_35p_sm7_c_2 : allTree chk_35p_sm7 0 2 = true := by decide
private lemma dr_35p_sm7_emp_d0_3 : allTree chk_35p_sm7 0 3 = true := by decide
private lemma dr_35p_sm7_chunks_ok : allTree chk_35p_sm7 2 0 = true := by
  have n_d1_0 : allTree chk_35p_sm7 1 0 = true := allTree_succ_intro dr_35p_sm7_c_0 dr_35p_sm7_c_1
  have n_d1_2 : allTree chk_35p_sm7 1 2 = true := allTree_succ_intro dr_35p_sm7_c_2 dr_35p_sm7_emp_d0_3
  have n_d2_0 : allTree chk_35p_sm7 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0
private def cov_35p_fn : ℕ → Bool := checkKsCover 2 250 [ksB_35p_big, ksB_35p_sm0, ksB_35p_sm1, ksB_35p_sm2, ksB_35p_sm3, ksB_35p_sm4, ksB_35p_sm5, ksB_35p_sm6, ksB_35p_sm7]
private lemma cov_35p_c0 : allTree cov_35p_fn 6 0 = true := by decide
private lemma cov_35p_c1 : allTree cov_35p_fn 6 64 = true := by decide
private lemma cov_35p_c2 : allTree cov_35p_fn 6 128 = true := by decide
private lemma cov_35p_c3 : allTree cov_35p_fn 6 192 = true := by decide
private lemma cov_35p_c4 : allTree cov_35p_fn 6 256 = true := by decide
private lemma cov_35p_c5 : allTree cov_35p_fn 6 320 = true := by decide
private lemma cov_35p_c6 : allTree cov_35p_fn 6 384 = true := by decide
private lemma cov_35p_c7 : allTree cov_35p_fn 6 448 = true := by decide

private lemma cov_35p_ok : allTree cov_35p_fn 9 0 = true := by
  have g0 := allTree_succ_intro cov_35p_c0 cov_35p_c1
  have g1 := allTree_succ_intro cov_35p_c2 cov_35p_c3
  have g2 := allTree_succ_intro cov_35p_c4 cov_35p_c5
  have g3 := allTree_succ_intro cov_35p_c6 cov_35p_c7
  exact allTree_succ_intro (allTree_succ_intro g0 g1) (allTree_succ_intro g2 g3)


private lemma dr_35p_range_empty :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 35 1 k → False := by
  intro k hk_lo hk_hi c
  obtain ⟨L, hL_mem, ⟨k', B⟩, hkb_mem, hfst⟩ :=
    checkKsCover_mem (sublists := [ksB_35p_big, ksB_35p_sm0, ksB_35p_sm1, ksB_35p_sm2, ksB_35p_sm3, ksB_35p_sm4, ksB_35p_sm5, ksB_35p_sm6, ksB_35p_sm7]) cov_35p_ok hk_lo hk_hi (by omega)
  dsimp at hfst; subst hfst
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL_mem
  rcases hL_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkDRList_sound (a := 35) (k_hi := 250) (dOdd := 5) (dChunks := 5)
      (b := 1) (macT := mac_35p) (ksB := ksB_35p_big) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_35p check_mac_35p ksB_35p_big_sort ksB_35p_big_ok dr_35p_big_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 35) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := 1) (macT := mac_35p) (ksB := ksB_35p_sm0) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_35p check_mac_35p ksB_35p_sm0_sort ksB_35p_sm0_ok dr_35p_sm0_ok hkb_mem c
  · exact checkDRList_sound (a := 35) (k_hi := 250) (dOdd := 5) (dChunks := 1)
      (b := 1) (macT := mac_35p) (ksB := ksB_35p_sm1) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_35p check_mac_35p ksB_35p_sm1_sort ksB_35p_sm1_ok dr_35p_sm1_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 35) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := 1) (macT := mac_35p) (ksB := ksB_35p_sm2) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_35p check_mac_35p ksB_35p_sm2_sort ksB_35p_sm2_ok dr_35p_sm2_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 35) (k_hi := 250) (dOdd := 5) (dChunks := 1)
      (b := 1) (macT := mac_35p) (ksB := ksB_35p_sm3) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_35p check_mac_35p ksB_35p_sm3_sort ksB_35p_sm3_ok dr_35p_sm3_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 35) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := 1) (macT := mac_35p) (ksB := ksB_35p_sm4) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_35p check_mac_35p ksB_35p_sm4_sort ksB_35p_sm4_ok dr_35p_sm4_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 35) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := 1) (macT := mac_35p) (ksB := ksB_35p_sm5) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_35p check_mac_35p ksB_35p_sm5_sort ksB_35p_sm5_ok dr_35p_sm5_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 35) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := 1) (macT := mac_35p) (ksB := ksB_35p_sm6) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_35p check_mac_35p ksB_35p_sm6_sort ksB_35p_sm6_ok dr_35p_sm6_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 35) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := 1) (macT := mac_35p) (ksB := ksB_35p_sm7) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_35p check_mac_35p ksB_35p_sm7_sort ksB_35p_sm7_ok dr_35p_sm7_chunks_ok hkb_mem c

private def mac_35m (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) ((5, 105043750, 397893)) ((3, 85750, 993))) (cond (Nat.ble r 6) ((5, 105043750, 2039161)) ((2, 39200, 1067)))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) ((4, 3001250, 105157)) ((1, 70, 3))) (cond (Nat.ble r 14) ((5, 105043750, 5321697)) ((3, 171500, 10027))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) ((5, 105043750, 6963127)) ((2, 4900, 363))) (cond (Nat.ble r 22) ((2, 39200, 3211)) ((3, 686000, 61547)))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) ((4, 6002500, 585471)) ((1, 560, 59))) (cond (Nat.ble r 30) ((3, 171500, 19407)) ((3, 85750, 10373)))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) ((6, 3676531250, 473492661)) ((4, 3001250, 409911))) (cond (Nat.ble r 38) ((3, 686000, 99067)) ((3, 343000, 52211)))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) ((4, 6002500, 960627)) ((2, 2450, 411))) (cond (Nat.ble r 46) ((3, 85750, 15063)) ((2, 4900, 899))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) ((4, 12005000, 2296411)) ((3, 85750, 17071))) (cond (Nat.ble r 54) ((3, 343000, 70971)) ((6, 3676531250, 789419697)))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) ((5, 105043750, 23376211)) ((4, 3001250, 691197))) (cond (Nat.ble r 62) ((2, 4900, 1167)) ((4, 3001250, 738211))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) ((6, 3676531250, 933059067)) ((4, 3001250, 785067))) (cond (Nat.ble r 70) ((6, 3676531250, 990503447)) ((3, 171500, 47543)))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) ((2, 78400, 22347)) ((2, 2450, 717))) (cond (Nat.ble r 78) ((4, 3001250, 902361)) ((3, 85750, 26451))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) ((4, 3001250, 949259)) ((1, 1120, 363))) (cond (Nat.ble r 86) ((3, 171500, 56923)) ((5, 105043750, 35685317)))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) ((3, 686000, 238411)) ((3, 85750, 30467))) (cond (Nat.ble r 94) ((3, 85750, 31141)) ((4, 3001250, 1113367)))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) ((6, 7353062500, 2785250947)) ((4, 6002500, 2320447))) (cond (Nat.ble r 102) ((5, 105043750, 41430567)) ((5, 105043750, 42250547)))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) ((3, 343000, 140643)) ((2, 4900, 2047))) (cond (Nat.ble r 110) ((4, 3001250, 1277517)) ((1, 2240, 971))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) ((5, 210087500, 92709067)) ((4, 3001250, 1347797))) (cond (Nat.ble r 118) ((5, 105043750, 47995797)) ((4, 12005000, 5578947)))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) ((6, 3676531250, 1737300197)) ((2, 9800, 4707))) (cond (Nat.ble r 126) ((1, 4480, 2187)) ((4, 6002500, 2977047)))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) ((4, 24010000, 12095947)) ((2, 19600, 10027))) (cond (Nat.ble r 134) ((4, 12005000, 6235547)) ((3, 85750, 45209)))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) ((3, 171500, 91759)) ((0, 256, 139))) (cond (Nat.ble r 142) ((4, 6002500, 3305347)) ((4, 3001250, 1676097))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) ((4, 6002500, 3399143)) ((3, 85750, 49227))) (cond (Nat.ble r 150) ((3, 85750, 49899)) ((4, 3001250, 1769893)))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) ((5, 105043750, 62767617)) ((2, 2450, 1483))) (cond (Nat.ble r 158) ((4, 3001250, 1840247)) ((2, 19600, 12171)))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) ((5, 420175000, 264200947)) ((3, 343000, 218347))) (cond (Nat.ble r 166) ((4, 3001250, 1934043)) ((4, 3001250, 1957471)))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) ((5, 105043750, 69332847)) ((1, 280, 187))) (cond (Nat.ble r 174) ((2, 19600, 13243)) ((3, 85750, 58607))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) ((5, 105043750, 72615471)) ((2, 9800, 6851))) (cond (Nat.ble r 182) ((4, 3001250, 2121621)) ((5, 210087500, 150153447)))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) ((4, 12005000, 8674067)) ((3, 171500, 125247))) (cond (Nat.ble r 190) ((3, 85750, 63297)) ((3, 343000, 255867))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) ((5, 210087500, 158361411)) ((3, 171500, 130611))) (cond (Nat.ble r 198) ((5, 210087500, 161643947)) ((4, 3001250, 2332627)))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) ((3, 85750, 67317)) ((1, 140, 111))) (cond (Nat.ble r 206) ((3, 343000, 274627)) ((2, 9800, 7923))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) ((3, 1372000, 1119947)) ((2, 2450, 2019))) (cond (Nat.ble r 214) ((4, 3001250, 2496777)) ((4, 6002500, 5040411)))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) ((4, 3001250, 2543673)) ((2, 4900, 4191))) (cond (Nat.ble r 222) ((2, 9800, 8459)) ((3, 171500, 149371)))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) ((7, 128678593750, 113081188447)) ((5, 105043750, 93129697))) (cond (Nat.ble r 230) ((4, 6002500, 5368711)) ((4, 6002500, 5415567)))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) ((4, 3001250, 2731251)) ((3, 85750, 78697))) (cond (Nat.ble r 238) ((3, 171500, 158751)) ((2, 2450, 2287))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) ((6, 3676531250, 3460674297)) ((3, 171500, 162767))) (cond (Nat.ble r 246) ((4, 6002500, 5743867)) ((5, 105043750, 101337661)))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) ((5, 210087500, 204318047)) ((3, 85750, 84061))) (cond (Nat.ble r 254) ((2, 2450, 2421)) ((5, 105043750, 104620197))))))))
private lemma check_mac_35m : checkMacTable 35 false mac_35m = true := by decide
private lemma hpow_35m : fastPowR 35 10 250 < (((2 ^ 256) ^ 2) ^ 2) ^ 2 := by decide


private def ksB_35m_big : List (ℕ × ℕ) := [(147, 1317), (178, 593)]
private lemma ksB_35m_big_sort : strictSorted (ksB_35m_big.map Prod.fst) = true := by decide
private lemma ksB_35m_big_ok : ksB_35m_big.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 5 * 2 ^ 5)) &&
    checkBmin2048 35 false kb.2 kb.1) = true := by decide

private def chk_35m_big (j : ℕ) : Bool := checkDRChunk 35 false mac_35m ksB_35m_big 16 5 (j * 2 ^ 5)
private lemma dr_35m_big_c_0 : allTree chk_35m_big 0 0 = true := by decide
private lemma dr_35m_big_c_1 : allTree chk_35m_big 0 1 = true := by decide
private lemma dr_35m_big_c_2 : allTree chk_35m_big 0 2 = true := by decide
private lemma dr_35m_big_c_3 : allTree chk_35m_big 0 3 = true := by decide
private lemma dr_35m_big_c_4 : allTree chk_35m_big 0 4 = true := by decide
private lemma dr_35m_big_c_5 : allTree chk_35m_big 0 5 = true := by decide
private lemma dr_35m_big_c_6 : allTree chk_35m_big 0 6 = true := by decide
private lemma dr_35m_big_c_7 : allTree chk_35m_big 0 7 = true := by decide
private lemma dr_35m_big_c_8 : allTree chk_35m_big 0 8 = true := by decide
private lemma dr_35m_big_c_9 : allTree chk_35m_big 0 9 = true := by decide
private lemma dr_35m_big_c_10 : allTree chk_35m_big 0 10 = true := by decide
private lemma dr_35m_big_c_11 : allTree chk_35m_big 0 11 = true := by decide
private lemma dr_35m_big_c_12 : allTree chk_35m_big 0 12 = true := by decide
private lemma dr_35m_big_c_13 : allTree chk_35m_big 0 13 = true := by decide
private lemma dr_35m_big_c_14 : allTree chk_35m_big 0 14 = true := by decide
private lemma dr_35m_big_c_15 : allTree chk_35m_big 0 15 = true := by decide
private lemma dr_35m_big_c_16 : allTree chk_35m_big 0 16 = true := by decide
private lemma dr_35m_big_c_17 : allTree chk_35m_big 0 17 = true := by decide
private lemma dr_35m_big_c_18 : allTree chk_35m_big 0 18 = true := by decide
private lemma dr_35m_big_c_19 : allTree chk_35m_big 0 19 = true := by decide
private lemma dr_35m_big_c_20 : allTree chk_35m_big 0 20 = true := by decide
private lemma dr_35m_big_emp_d0_21 : allTree chk_35m_big 0 21 = true := by decide
private lemma dr_35m_big_emp_d1_22 : allTree chk_35m_big 1 22 = true := by decide
private lemma dr_35m_big_emp_d3_24 : allTree chk_35m_big 3 24 = true := by decide
private lemma dr_35m_big_chunks_ok : allTree chk_35m_big 5 0 = true := by
  have n_d1_0 : allTree chk_35m_big 1 0 = true := allTree_succ_intro dr_35m_big_c_0 dr_35m_big_c_1
  have n_d1_2 : allTree chk_35m_big 1 2 = true := allTree_succ_intro dr_35m_big_c_2 dr_35m_big_c_3
  have n_d2_0 : allTree chk_35m_big 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_35m_big 1 4 = true := allTree_succ_intro dr_35m_big_c_4 dr_35m_big_c_5
  have n_d1_6 : allTree chk_35m_big 1 6 = true := allTree_succ_intro dr_35m_big_c_6 dr_35m_big_c_7
  have n_d2_4 : allTree chk_35m_big 2 4 = true := allTree_succ_intro n_d1_4 n_d1_6
  have n_d3_0 : allTree chk_35m_big 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  have n_d1_8 : allTree chk_35m_big 1 8 = true := allTree_succ_intro dr_35m_big_c_8 dr_35m_big_c_9
  have n_d1_10 : allTree chk_35m_big 1 10 = true := allTree_succ_intro dr_35m_big_c_10 dr_35m_big_c_11
  have n_d2_8 : allTree chk_35m_big 2 8 = true := allTree_succ_intro n_d1_8 n_d1_10
  have n_d1_12 : allTree chk_35m_big 1 12 = true := allTree_succ_intro dr_35m_big_c_12 dr_35m_big_c_13
  have n_d1_14 : allTree chk_35m_big 1 14 = true := allTree_succ_intro dr_35m_big_c_14 dr_35m_big_c_15
  have n_d2_12 : allTree chk_35m_big 2 12 = true := allTree_succ_intro n_d1_12 n_d1_14
  have n_d3_8 : allTree chk_35m_big 3 8 = true := allTree_succ_intro n_d2_8 n_d2_12
  have n_d4_0 : allTree chk_35m_big 4 0 = true := allTree_succ_intro n_d3_0 n_d3_8
  have n_d1_16 : allTree chk_35m_big 1 16 = true := allTree_succ_intro dr_35m_big_c_16 dr_35m_big_c_17
  have n_d1_18 : allTree chk_35m_big 1 18 = true := allTree_succ_intro dr_35m_big_c_18 dr_35m_big_c_19
  have n_d2_16 : allTree chk_35m_big 2 16 = true := allTree_succ_intro n_d1_16 n_d1_18
  have n_d1_20 : allTree chk_35m_big 1 20 = true := allTree_succ_intro dr_35m_big_c_20 dr_35m_big_emp_d0_21
  have n_d2_20 : allTree chk_35m_big 2 20 = true := allTree_succ_intro n_d1_20 dr_35m_big_emp_d1_22
  have n_d3_16 : allTree chk_35m_big 3 16 = true := allTree_succ_intro n_d2_16 n_d2_20
  have n_d4_16 : allTree chk_35m_big 4 16 = true := allTree_succ_intro n_d3_16 dr_35m_big_emp_d3_24
  have n_d5_0 : allTree chk_35m_big 5 0 = true := allTree_succ_intro n_d4_0 n_d4_16
  exact n_d5_0

private def ksB_35m_sm0 : List (ℕ × ℕ) := [(2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 10), (9, 3), (10, 2), (11, 2), (12, 1), (13, 1), (14, 1), (15, 1), (16, 10), (17, 4), (18, 3), (19, 2), (20, 2), (21, 2), (22, 2), (23, 1), (24, 10), (25, 5), (26, 3), (27, 3), (28, 2), (29, 2), (30, 2), (31, 165), (32, 10), (33, 6)]
private lemma ksB_35m_sm0_sort : strictSorted (ksB_35m_sm0.map Prod.fst) = true := by decide
private lemma ksB_35m_sm0_ok : ksB_35m_sm0.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 35 false kb.2 kb.1) = true := by decide

private def chk_35m_sm0 (j : ℕ) : Bool := checkDRChunk 35 false mac_35m ksB_35m_sm0 16 5 (j * 2 ^ 5)
private lemma dr_35m_sm0_c_0 : allTree chk_35m_sm0 0 0 = true := by decide
private lemma dr_35m_sm0_c_1 : allTree chk_35m_sm0 0 1 = true := by decide
private lemma dr_35m_sm0_c_2 : allTree chk_35m_sm0 0 2 = true := by decide
private lemma dr_35m_sm0_emp_d0_3 : allTree chk_35m_sm0 0 3 = true := by decide
private lemma dr_35m_sm0_chunks_ok : allTree chk_35m_sm0 2 0 = true := by
  have n_d1_0 : allTree chk_35m_sm0 1 0 = true := allTree_succ_intro dr_35m_sm0_c_0 dr_35m_sm0_c_1
  have n_d1_2 : allTree chk_35m_sm0 1 2 = true := allTree_succ_intro dr_35m_sm0_c_2 dr_35m_sm0_emp_d0_3
  have n_d2_0 : allTree chk_35m_sm0 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0

private def ksB_35m_sm1 : List (ℕ × ℕ) := [(34, 4), (35, 3), (36, 3), (37, 2), (38, 2), (39, 39), (40, 10), (41, 6), (42, 5), (43, 4), (44, 3), (45, 3), (46, 3), (47, 26), (48, 10), (49, 7), (50, 5), (51, 4), (52, 3), (53, 3), (54, 3), (55, 21), (56, 10), (57, 7), (58, 5), (59, 4), (60, 4), (61, 3), (62, 165), (63, 18), (64, 10), (65, 7)]
private lemma ksB_35m_sm1_sort : strictSorted (ksB_35m_sm1.map Prod.fst) = true := by decide
private lemma ksB_35m_sm1_ok : ksB_35m_sm1.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 35 false kb.2 kb.1) = true := by decide

private def chk_35m_sm1 (j : ℕ) : Bool := checkDRChunk 35 false mac_35m ksB_35m_sm1 16 5 (j * 2 ^ 5)
private lemma dr_35m_sm1_c_0 : allTree chk_35m_sm1 0 0 = true := by decide
private lemma dr_35m_sm1_c_1 : allTree chk_35m_sm1 0 1 = true := by decide
private lemma dr_35m_sm1_c_2 : allTree chk_35m_sm1 0 2 = true := by decide
private lemma dr_35m_sm1_emp_d0_3 : allTree chk_35m_sm1 0 3 = true := by decide
private lemma dr_35m_sm1_chunks_ok : allTree chk_35m_sm1 2 0 = true := by
  have n_d1_0 : allTree chk_35m_sm1 1 0 = true := allTree_succ_intro dr_35m_sm1_c_0 dr_35m_sm1_c_1
  have n_d1_2 : allTree chk_35m_sm1 1 2 = true := allTree_succ_intro dr_35m_sm1_c_2 dr_35m_sm1_emp_d0_3
  have n_d2_0 : allTree chk_35m_sm1 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0

private def ksB_35m_sm2 : List (ℕ × ℕ) := [(66, 6), (67, 5), (68, 4), (69, 4), (70, 58), (71, 17), (72, 10), (73, 7), (74, 6), (75, 5), (76, 4), (77, 4), (78, 39), (79, 16), (80, 10), (81, 8), (82, 6), (83, 5), (84, 5), (85, 4), (86, 30), (87, 15), (88, 10), (89, 8), (90, 6), (91, 5), (92, 5), (93, 165), (94, 26), (95, 14), (96, 10), (97, 8)]
private lemma ksB_35m_sm2_sort : strictSorted (ksB_35m_sm2.map Prod.fst) = true := by decide
private lemma ksB_35m_sm2_ok : ksB_35m_sm2.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 35 false kb.2 kb.1) = true := by decide

private def chk_35m_sm2 (j : ℕ) : Bool := checkDRChunk 35 false mac_35m ksB_35m_sm2 16 5 (j * 2 ^ 5)
private lemma dr_35m_sm2_c_0 : allTree chk_35m_sm2 0 0 = true := by decide
private lemma dr_35m_sm2_c_1 : allTree chk_35m_sm2 0 1 = true := by decide
private lemma dr_35m_sm2_c_2 : allTree chk_35m_sm2 0 2 = true := by decide
private lemma dr_35m_sm2_emp_d0_3 : allTree chk_35m_sm2 0 3 = true := by decide
private lemma dr_35m_sm2_chunks_ok : allTree chk_35m_sm2 2 0 = true := by
  have n_d1_0 : allTree chk_35m_sm2 1 0 = true := allTree_succ_intro dr_35m_sm2_c_0 dr_35m_sm2_c_1
  have n_d1_2 : allTree chk_35m_sm2 1 2 = true := allTree_succ_intro dr_35m_sm2_c_2 dr_35m_sm2_emp_d0_3
  have n_d2_0 : allTree chk_35m_sm2 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0

private def ksB_35m_sm3 : List (ℕ × ℕ) := [(98, 7), (99, 6), (100, 5), (101, 73), (102, 23), (103, 14), (104, 10), (105, 8), (106, 7), (107, 6), (108, 5), (109, 49), (110, 21), (111, 14), (112, 10), (113, 8), (114, 7), (115, 6), (116, 5), (117, 39), (118, 20), (119, 13), (120, 10), (121, 8), (122, 7), (123, 6), (124, 165), (125, 33), (126, 18), (127, 13), (128, 10), (129, 8)]
private lemma ksB_35m_sm3_sort : strictSorted (ksB_35m_sm3.map Prod.fst) = true := by decide
private lemma ksB_35m_sm3_ok : ksB_35m_sm3.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 35 false kb.2 kb.1) = true := by decide

private def chk_35m_sm3 (j : ℕ) : Bool := checkDRChunk 35 false mac_35m ksB_35m_sm3 16 5 (j * 2 ^ 5)
private lemma dr_35m_sm3_c_0 : allTree chk_35m_sm3 0 0 = true := by decide
private lemma dr_35m_sm3_c_1 : allTree chk_35m_sm3 0 1 = true := by decide
private lemma dr_35m_sm3_c_2 : allTree chk_35m_sm3 0 2 = true := by decide
private lemma dr_35m_sm3_emp_d0_3 : allTree chk_35m_sm3 0 3 = true := by decide
private lemma dr_35m_sm3_chunks_ok : allTree chk_35m_sm3 2 0 = true := by
  have n_d1_0 : allTree chk_35m_sm3 1 0 = true := allTree_succ_intro dr_35m_sm3_c_0 dr_35m_sm3_c_1
  have n_d1_2 : allTree chk_35m_sm3 1 2 = true := allTree_succ_intro dr_35m_sm3_c_2 dr_35m_sm3_emp_d0_3
  have n_d2_0 : allTree chk_35m_sm3 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0

private def ksB_35m_sm4 : List (ℕ × ℕ) := [(130, 7), (131, 6), (132, 84), (133, 29), (134, 18), (135, 13), (136, 10), (137, 8), (138, 7), (139, 6), (140, 58), (141, 26), (142, 17), (143, 13), (144, 10), (145, 9), (146, 7), (148, 46), (149, 24), (150, 16), (151, 12), (152, 10), (153, 9), (154, 7), (155, 165), (156, 39), (157, 22), (158, 16), (159, 12), (160, 10), (161, 9), (162, 8)]
private lemma ksB_35m_sm4_sort : strictSorted (ksB_35m_sm4.map Prod.fst) = true := by decide
private lemma ksB_35m_sm4_ok : ksB_35m_sm4.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 35 false kb.2 kb.1) = true := by decide

private def chk_35m_sm4 (j : ℕ) : Bool := checkDRChunk 35 false mac_35m ksB_35m_sm4 16 5 (j * 2 ^ 5)
private lemma dr_35m_sm4_c_0 : allTree chk_35m_sm4 0 0 = true := by decide
private lemma dr_35m_sm4_c_1 : allTree chk_35m_sm4 0 1 = true := by decide
private lemma dr_35m_sm4_c_2 : allTree chk_35m_sm4 0 2 = true := by decide
private lemma dr_35m_sm4_emp_d0_3 : allTree chk_35m_sm4 0 3 = true := by decide
private lemma dr_35m_sm4_chunks_ok : allTree chk_35m_sm4 2 0 = true := by
  have n_d1_0 : allTree chk_35m_sm4 1 0 = true := allTree_succ_intro dr_35m_sm4_c_0 dr_35m_sm4_c_1
  have n_d1_2 : allTree chk_35m_sm4 1 2 = true := allTree_succ_intro dr_35m_sm4_c_2 dr_35m_sm4_emp_d0_3
  have n_d2_0 : allTree chk_35m_sm4 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0

private def ksB_35m_sm5 : List (ℕ × ℕ) := [(163, 92), (164, 34), (165, 21), (166, 15), (167, 12), (168, 10), (169, 9), (170, 8), (171, 66), (172, 30), (173, 20), (174, 15), (175, 12), (176, 10), (177, 9), (179, 53), (180, 28), (181, 19), (182, 15), (183, 12), (184, 10), (185, 9), (186, 165), (187, 44), (188, 26), (189, 18), (190, 14), (191, 12), (192, 10), (193, 9), (194, 99), (195, 39)]
private lemma ksB_35m_sm5_sort : strictSorted (ksB_35m_sm5.map Prod.fst) = true := by decide
private lemma ksB_35m_sm5_ok : ksB_35m_sm5.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 35 false kb.2 kb.1) = true := by decide

private def chk_35m_sm5 (j : ℕ) : Bool := checkDRChunk 35 false mac_35m ksB_35m_sm5 16 5 (j * 2 ^ 5)
private lemma dr_35m_sm5_c_0 : allTree chk_35m_sm5 0 0 = true := by decide
private lemma dr_35m_sm5_c_1 : allTree chk_35m_sm5 0 1 = true := by decide
private lemma dr_35m_sm5_c_2 : allTree chk_35m_sm5 0 2 = true := by decide
private lemma dr_35m_sm5_emp_d0_3 : allTree chk_35m_sm5 0 3 = true := by decide
private lemma dr_35m_sm5_chunks_ok : allTree chk_35m_sm5 2 0 = true := by
  have n_d1_0 : allTree chk_35m_sm5 1 0 = true := allTree_succ_intro dr_35m_sm5_c_0 dr_35m_sm5_c_1
  have n_d1_2 : allTree chk_35m_sm5 1 2 = true := allTree_succ_intro dr_35m_sm5_c_2 dr_35m_sm5_emp_d0_3
  have n_d2_0 : allTree chk_35m_sm5 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0

private def ksB_35m_sm6 : List (ℕ × ℕ) := [(196, 24), (197, 18), (198, 14), (199, 12), (200, 10), (201, 9), (202, 73), (203, 35), (204, 23), (205, 17), (206, 14), (207, 12), (208, 10), (209, 428), (210, 58), (211, 32), (212, 22), (213, 17), (214, 14), (215, 12), (216, 10), (217, 165), (218, 49), (219, 29), (220, 21), (221, 16), (222, 14), (223, 12), (224, 10), (225, 105), (226, 43), (227, 27)]
private lemma ksB_35m_sm6_sort : strictSorted (ksB_35m_sm6.map Prod.fst) = true := by decide
private lemma ksB_35m_sm6_ok : ksB_35m_sm6.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 35 false kb.2 kb.1) = true := by decide

private def chk_35m_sm6 (j : ℕ) : Bool := checkDRChunk 35 false mac_35m ksB_35m_sm6 16 5 (j * 2 ^ 5)
private lemma dr_35m_sm6_c_0 : allTree chk_35m_sm6 0 0 = true := by decide
private lemma dr_35m_sm6_c_1 : allTree chk_35m_sm6 0 1 = true := by decide
private lemma dr_35m_sm6_c_2 : allTree chk_35m_sm6 0 2 = true := by decide
private lemma dr_35m_sm6_c_3 : allTree chk_35m_sm6 0 3 = true := by decide
private lemma dr_35m_sm6_c_4 : allTree chk_35m_sm6 0 4 = true := by decide
private lemma dr_35m_sm6_c_5 : allTree chk_35m_sm6 0 5 = true := by decide
private lemma dr_35m_sm6_c_6 : allTree chk_35m_sm6 0 6 = true := by decide
private lemma dr_35m_sm6_emp_d0_7 : allTree chk_35m_sm6 0 7 = true := by decide
private lemma dr_35m_sm6_chunks_ok : allTree chk_35m_sm6 3 0 = true := by
  have n_d1_0 : allTree chk_35m_sm6 1 0 = true := allTree_succ_intro dr_35m_sm6_c_0 dr_35m_sm6_c_1
  have n_d1_2 : allTree chk_35m_sm6 1 2 = true := allTree_succ_intro dr_35m_sm6_c_2 dr_35m_sm6_c_3
  have n_d2_0 : allTree chk_35m_sm6 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_35m_sm6 1 4 = true := allTree_succ_intro dr_35m_sm6_c_4 dr_35m_sm6_c_5
  have n_d1_6 : allTree chk_35m_sm6 1 6 = true := allTree_succ_intro dr_35m_sm6_c_6 dr_35m_sm6_emp_d0_7
  have n_d2_4 : allTree chk_35m_sm6 2 4 = true := allTree_succ_intro n_d1_4 n_d1_6
  have n_d3_0 : allTree chk_35m_sm6 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  exact n_d3_0

private def ksB_35m_sm7 : List (ℕ × ℕ) := [(228, 20), (229, 16), (230, 13), (231, 12), (232, 10), (233, 79), (234, 39), (235, 26), (236, 20), (237, 16), (238, 13), (239, 11), (240, 355), (241, 64), (242, 35), (243, 25), (244, 19), (245, 15), (246, 13), (247, 11), (248, 165), (249, 54), (250, 33)]
private lemma ksB_35m_sm7_sort : strictSorted (ksB_35m_sm7.map Prod.fst) = true := by decide
private lemma ksB_35m_sm7_ok : ksB_35m_sm7.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 35 false kb.2 kb.1) = true := by decide

private def chk_35m_sm7 (j : ℕ) : Bool := checkDRChunk 35 false mac_35m ksB_35m_sm7 16 5 (j * 2 ^ 5)
private lemma dr_35m_sm7_c_0 : allTree chk_35m_sm7 0 0 = true := by decide
private lemma dr_35m_sm7_c_1 : allTree chk_35m_sm7 0 1 = true := by decide
private lemma dr_35m_sm7_c_2 : allTree chk_35m_sm7 0 2 = true := by decide
private lemma dr_35m_sm7_c_3 : allTree chk_35m_sm7 0 3 = true := by decide
private lemma dr_35m_sm7_c_4 : allTree chk_35m_sm7 0 4 = true := by decide
private lemma dr_35m_sm7_c_5 : allTree chk_35m_sm7 0 5 = true := by decide
private lemma dr_35m_sm7_emp_d1_6 : allTree chk_35m_sm7 1 6 = true := by decide
private lemma dr_35m_sm7_chunks_ok : allTree chk_35m_sm7 3 0 = true := by
  have n_d1_0 : allTree chk_35m_sm7 1 0 = true := allTree_succ_intro dr_35m_sm7_c_0 dr_35m_sm7_c_1
  have n_d1_2 : allTree chk_35m_sm7 1 2 = true := allTree_succ_intro dr_35m_sm7_c_2 dr_35m_sm7_c_3
  have n_d2_0 : allTree chk_35m_sm7 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_35m_sm7 1 4 = true := allTree_succ_intro dr_35m_sm7_c_4 dr_35m_sm7_c_5
  have n_d2_4 : allTree chk_35m_sm7 2 4 = true := allTree_succ_intro n_d1_4 dr_35m_sm7_emp_d1_6
  have n_d3_0 : allTree chk_35m_sm7 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  exact n_d3_0
private def cov_35m_fn : ℕ → Bool := checkKsCover 2 250 [ksB_35m_big, ksB_35m_sm0, ksB_35m_sm1, ksB_35m_sm2, ksB_35m_sm3, ksB_35m_sm4, ksB_35m_sm5, ksB_35m_sm6, ksB_35m_sm7]
private lemma cov_35m_c0 : allTree cov_35m_fn 6 0 = true := by decide
private lemma cov_35m_c1 : allTree cov_35m_fn 6 64 = true := by decide
private lemma cov_35m_c2 : allTree cov_35m_fn 6 128 = true := by decide
private lemma cov_35m_c3 : allTree cov_35m_fn 6 192 = true := by decide
private lemma cov_35m_c4 : allTree cov_35m_fn 6 256 = true := by decide
private lemma cov_35m_c5 : allTree cov_35m_fn 6 320 = true := by decide
private lemma cov_35m_c6 : allTree cov_35m_fn 6 384 = true := by decide
private lemma cov_35m_c7 : allTree cov_35m_fn 6 448 = true := by decide

private lemma cov_35m_ok : allTree cov_35m_fn 9 0 = true := by
  have g0 := allTree_succ_intro cov_35m_c0 cov_35m_c1
  have g1 := allTree_succ_intro cov_35m_c2 cov_35m_c3
  have g2 := allTree_succ_intro cov_35m_c4 cov_35m_c5
  have g3 := allTree_succ_intro cov_35m_c6 cov_35m_c7
  exact allTree_succ_intro (allTree_succ_intro g0 g1) (allTree_succ_intro g2 g3)


private lemma dr_35m_range_empty :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 35 (-1) k → False := by
  intro k hk_lo hk_hi c
  obtain ⟨L, hL_mem, ⟨k', B⟩, hkb_mem, hfst⟩ :=
    checkKsCover_mem (sublists := [ksB_35m_big, ksB_35m_sm0, ksB_35m_sm1, ksB_35m_sm2, ksB_35m_sm3, ksB_35m_sm4, ksB_35m_sm5, ksB_35m_sm6, ksB_35m_sm7]) cov_35m_ok hk_lo hk_hi (by omega)
  dsimp at hfst; subst hfst
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL_mem
  rcases hL_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkDRList_sound (a := 35) (k_hi := 250) (dOdd := 5) (dChunks := 5)
      (b := (-1)) (macT := mac_35m) (ksB := ksB_35m_big) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_35m check_mac_35m ksB_35m_big_sort ksB_35m_big_ok dr_35m_big_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 35) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := (-1)) (macT := mac_35m) (ksB := ksB_35m_sm0) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_35m check_mac_35m ksB_35m_sm0_sort ksB_35m_sm0_ok dr_35m_sm0_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 35) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := (-1)) (macT := mac_35m) (ksB := ksB_35m_sm1) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_35m check_mac_35m ksB_35m_sm1_sort ksB_35m_sm1_ok dr_35m_sm1_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 35) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := (-1)) (macT := mac_35m) (ksB := ksB_35m_sm2) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_35m check_mac_35m ksB_35m_sm2_sort ksB_35m_sm2_ok dr_35m_sm2_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 35) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := (-1)) (macT := mac_35m) (ksB := ksB_35m_sm3) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_35m check_mac_35m ksB_35m_sm3_sort ksB_35m_sm3_ok dr_35m_sm3_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 35) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := (-1)) (macT := mac_35m) (ksB := ksB_35m_sm4) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_35m check_mac_35m ksB_35m_sm4_sort ksB_35m_sm4_ok dr_35m_sm4_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 35) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := (-1)) (macT := mac_35m) (ksB := ksB_35m_sm5) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_35m check_mac_35m ksB_35m_sm5_sort ksB_35m_sm5_ok dr_35m_sm5_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 35) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := (-1)) (macT := mac_35m) (ksB := ksB_35m_sm6) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_35m check_mac_35m ksB_35m_sm6_sort ksB_35m_sm6_ok dr_35m_sm6_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 35) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := (-1)) (macT := mac_35m) (ksB := ksB_35m_sm7) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_35m check_mac_35m ksB_35m_sm7_sort ksB_35m_sm7_ok dr_35m_sm7_chunks_ok hkb_mem c

private def mac_37p (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) ((2, 2738, 11)) ((3, 101306, 1203))) (cond (Nat.ble r 6) ((5, 138687914, 2724227)) ((2, 43808, 1203)))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) ((5, 138687914, 4891271)) ((1, 1184, 51))) (cond (Nat.ble r 14) ((4, 3748322, 190763)) ((2, 10952, 643))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) ((3, 405224, 26955)) ((1, 148, 11))) (cond (Nat.ble r 22) ((5, 277375828, 22784443)) ((5, 277375828, 24953115)))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) ((4, 3748322, 366467)) ((4, 3748322, 395817))) (cond (Nat.ble r 30) ((4, 3748322, 425033)) ((3, 202612, 24559)))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) ((4, 3748322, 483609)) ((2, 10952, 1499))) (cond (Nat.ble r 38) ((3, 1620896, 234451)) ((5, 138687914, 21144557)))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) ((4, 14993288, 2402947)) ((3, 202612, 34059))) (cond (Nat.ble r 46) ((3, 101306, 17819)) ((2, 2738, 503))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) ((2, 21904, 4195)) ((1, 296, 59))) (cond (Nat.ble r 54) ((5, 554751656, 114912843)) ((5, 138687914, 29812547)))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) ((4, 3748322, 835007)) ((3, 101306, 23361))) (cond (Nat.ble r 62) ((6, 5131452818, 1223301789)) ((3, 405224, 99771))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) ((2, 5476, 1391)) ((2, 2738, 717))) (cond (Nat.ble r 70) ((5, 277375828, 74792411)) ((4, 3748322, 1040015)))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) ((4, 3748322, 1069277)) ((3, 101306, 29693))) (cond (Nat.ble r 78) ((4, 7496644, 2255687)) ((4, 3748322, 1157157))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) ((5, 138687914, 43897337)) ((0, 256, 83))) (cond (Nat.ble r 86) ((4, 29986576, 9959827)) ((4, 14993288, 5097139)))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) ((3, 101306, 35231)) ((4, 7496644, 2665795))) (cond (Nat.ble r 94) ((4, 7496644, 2724227)) ((2, 21904, 8131)))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) ((3, 101306, 38397)) ((4, 3748322, 1450123))) (cond (Nat.ble r 102) ((5, 138687914, 54732195)) ((4, 3748322, 1508555)))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) ((6, 5131452818, 2105271825)) ((2, 10952, 4579))) (cond (Nat.ble r 110) ((3, 202612, 86291)) ((2, 5476, 2375))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) ((4, 3748322, 1654955)) ((3, 101306, 45529))) (cond (Nat.ble r 118) ((7, 189863754266, 86794859093)) ((4, 3748322, 1742825)))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) ((4, 7496644, 3544175)) ((3, 202612, 97375))) (cond (Nat.ble r 126) ((5, 138687914, 67734189)) ((5, 138687914, 68818613)))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) ((1, 4736, 2387)) ((2, 5476, 2803))) (cond (Nat.ble r 134) ((4, 14993288, 7791155)) ((3, 101306, 53435)))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) ((4, 7496644, 4012715)) ((2, 2738, 1487))) (cond (Nat.ble r 142) ((3, 405224, 223235)) ((3, 101306, 56601))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) ((4, 3748322, 2123495)) ((2, 2738, 1573))) (cond (Nat.ble r 150) ((6, 5131452818, 2987238605)) ((6, 5131452818, 3027359037)))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) ((3, 202612, 121115)) ((3, 405224, 245403))) (cond (Nat.ble r 158) ((3, 810448, 497123)) ((4, 3748322, 2328503)))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) ((3, 202612, 127447)) ((3, 101306, 64519))) (cond (Nat.ble r 166) ((4, 3748322, 2416329)) ((4, 7496644, 4891271)))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) ((5, 138687914, 91571217)) ((4, 3748322, 2504253))) (cond (Nat.ble r 174) ((2, 87616, 59219)) ((1, 2368, 1619))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) ((3, 101306, 70055)) ((2, 2738, 1915))) (cond (Nat.ble r 182) ((6, 5131452818, 3628670207)) ((4, 7496644, 5359811)))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) ((3, 405224, 292883)) ((2, 21904, 16003))) (cond (Nat.ble r 190) ((5, 277375828, 204812335)) ((4, 3748322, 2797043))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) ((3, 101306, 76387)) ((1, 592, 451))) (cond (Nat.ble r 198) ((6, 5131452818, 3949386013)) ((3, 202612, 157523)))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) ((3, 810448, 636419)) ((2, 5476, 4343))) (cond (Nat.ble r 206) ((5, 138687914, 111074167)) ((3, 202612, 163855))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) ((4, 7496644, 6121151)) ((1, 74, 61))) (cond (Nat.ble r 214) ((5, 138687914, 115408157)) ((5, 138687914, 116492493)))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) ((2, 43808, 37139)) ((5, 138687914, 118661165))) (cond (Nat.ble r 222) ((5, 138687914, 119742157)) ((3, 101306, 88259)))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) ((2, 10952, 9627)) ((3, 202612, 179691))) (cond (Nat.ble r 230) ((4, 7496644, 6706819)) ((3, 405224, 365699)))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) ((5, 277375828, 252486391)) ((3, 101306, 93009))) (cond (Nat.ble r 238) ((4, 3748322, 3470545)) ((3, 101306, 94591))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) ((3, 202612, 190763)) ((2, 5476, 5199))) (cond (Nat.ble r 246) ((6, 10262905636, 9823066823)) ((3, 810448, 782051)))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) ((5, 138687914, 134911195)) ((4, 3748322, 3675599))) (cond (Nat.ble r 254) ((4, 14993288, 14819259)) ((4, 7496644, 7468247))))))))
private lemma check_mac_37p : checkMacTable 37 true mac_37p = true := by decide
private lemma hpow_37p : fastPowR 37 10 250 < (((2 ^ 256) ^ 2) ^ 2) ^ 2 := by decide


private def ksB_37p_big : List (ℕ × ℕ) := [(105, 554), (148, 6399), (210, 554)]
private lemma ksB_37p_big_sort : strictSorted (ksB_37p_big.map Prod.fst) = true := by decide
private lemma ksB_37p_big_ok : ksB_37p_big.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 7 * 2 ^ 5)) &&
    checkBmin2048 37 true kb.2 kb.1) = true := by decide

private def chk_37p_big (j : ℕ) : Bool := checkDRChunk 37 true mac_37p ksB_37p_big 16 5 (j * 2 ^ 5)
private lemma dr_37p_big_c_0 : allTree chk_37p_big 0 0 = true := by decide
private lemma dr_37p_big_c_1 : allTree chk_37p_big 0 1 = true := by decide
private lemma dr_37p_big_c_2 : allTree chk_37p_big 0 2 = true := by decide
private lemma dr_37p_big_c_3 : allTree chk_37p_big 0 3 = true := by decide
private lemma dr_37p_big_c_4 : allTree chk_37p_big 0 4 = true := by decide
private lemma dr_37p_big_c_5 : allTree chk_37p_big 0 5 = true := by decide
private lemma dr_37p_big_c_6 : allTree chk_37p_big 0 6 = true := by decide
private lemma dr_37p_big_c_7 : allTree chk_37p_big 0 7 = true := by decide
private lemma dr_37p_big_c_8 : allTree chk_37p_big 0 8 = true := by decide
private lemma dr_37p_big_c_9 : allTree chk_37p_big 0 9 = true := by decide
private lemma dr_37p_big_c_10 : allTree chk_37p_big 0 10 = true := by decide
private lemma dr_37p_big_c_11 : allTree chk_37p_big 0 11 = true := by decide
private lemma dr_37p_big_c_12 : allTree chk_37p_big 0 12 = true := by decide
private lemma dr_37p_big_c_13 : allTree chk_37p_big 0 13 = true := by decide
private lemma dr_37p_big_c_14 : allTree chk_37p_big 0 14 = true := by decide
private lemma dr_37p_big_c_15 : allTree chk_37p_big 0 15 = true := by decide
private lemma dr_37p_big_c_16 : allTree chk_37p_big 0 16 = true := by decide
private lemma dr_37p_big_c_17 : allTree chk_37p_big 0 17 = true := by decide
private lemma dr_37p_big_c_18 : allTree chk_37p_big 0 18 = true := by decide
private lemma dr_37p_big_c_19 : allTree chk_37p_big 0 19 = true := by decide
private lemma dr_37p_big_c_20 : allTree chk_37p_big 0 20 = true := by decide
private lemma dr_37p_big_c_21 : allTree chk_37p_big 0 21 = true := by decide
private lemma dr_37p_big_c_22 : allTree chk_37p_big 0 22 = true := by decide
private lemma dr_37p_big_c_23 : allTree chk_37p_big 0 23 = true := by decide
private lemma dr_37p_big_c_24 : allTree chk_37p_big 0 24 = true := by decide
private lemma dr_37p_big_c_25 : allTree chk_37p_big 0 25 = true := by decide
private lemma dr_37p_big_c_26 : allTree chk_37p_big 0 26 = true := by decide
private lemma dr_37p_big_c_27 : allTree chk_37p_big 0 27 = true := by decide
private lemma dr_37p_big_c_28 : allTree chk_37p_big 0 28 = true := by decide
private lemma dr_37p_big_c_29 : allTree chk_37p_big 0 29 = true := by decide
private lemma dr_37p_big_c_30 : allTree chk_37p_big 0 30 = true := by decide
private lemma dr_37p_big_c_31 : allTree chk_37p_big 0 31 = true := by decide
private lemma dr_37p_big_c_32 : allTree chk_37p_big 0 32 = true := by decide
private lemma dr_37p_big_c_33 : allTree chk_37p_big 0 33 = true := by decide
private lemma dr_37p_big_c_34 : allTree chk_37p_big 0 34 = true := by decide
private lemma dr_37p_big_c_35 : allTree chk_37p_big 0 35 = true := by decide
private lemma dr_37p_big_c_36 : allTree chk_37p_big 0 36 = true := by decide
private lemma dr_37p_big_c_37 : allTree chk_37p_big 0 37 = true := by decide
private lemma dr_37p_big_c_38 : allTree chk_37p_big 0 38 = true := by decide
private lemma dr_37p_big_c_39 : allTree chk_37p_big 0 39 = true := by decide
private lemma dr_37p_big_c_40 : allTree chk_37p_big 0 40 = true := by decide
private lemma dr_37p_big_c_41 : allTree chk_37p_big 0 41 = true := by decide
private lemma dr_37p_big_c_42 : allTree chk_37p_big 0 42 = true := by decide
private lemma dr_37p_big_c_43 : allTree chk_37p_big 0 43 = true := by decide
private lemma dr_37p_big_c_44 : allTree chk_37p_big 0 44 = true := by decide
private lemma dr_37p_big_c_45 : allTree chk_37p_big 0 45 = true := by decide
private lemma dr_37p_big_c_46 : allTree chk_37p_big 0 46 = true := by decide
private lemma dr_37p_big_c_47 : allTree chk_37p_big 0 47 = true := by decide
private lemma dr_37p_big_c_48 : allTree chk_37p_big 0 48 = true := by decide
private lemma dr_37p_big_c_49 : allTree chk_37p_big 0 49 = true := by decide
private lemma dr_37p_big_c_50 : allTree chk_37p_big 0 50 = true := by decide
private lemma dr_37p_big_c_51 : allTree chk_37p_big 0 51 = true := by decide
private lemma dr_37p_big_c_52 : allTree chk_37p_big 0 52 = true := by decide
private lemma dr_37p_big_c_53 : allTree chk_37p_big 0 53 = true := by decide
private lemma dr_37p_big_c_54 : allTree chk_37p_big 0 54 = true := by decide
private lemma dr_37p_big_c_55 : allTree chk_37p_big 0 55 = true := by decide
private lemma dr_37p_big_c_56 : allTree chk_37p_big 0 56 = true := by decide
private lemma dr_37p_big_c_57 : allTree chk_37p_big 0 57 = true := by decide
private lemma dr_37p_big_c_58 : allTree chk_37p_big 0 58 = true := by decide
private lemma dr_37p_big_c_59 : allTree chk_37p_big 0 59 = true := by decide
private lemma dr_37p_big_c_60 : allTree chk_37p_big 0 60 = true := by decide
private lemma dr_37p_big_c_61 : allTree chk_37p_big 0 61 = true := by decide
private lemma dr_37p_big_c_62 : allTree chk_37p_big 0 62 = true := by decide
private lemma dr_37p_big_c_63 : allTree chk_37p_big 0 63 = true := by decide
private lemma dr_37p_big_c_64 : allTree chk_37p_big 0 64 = true := by decide
private lemma dr_37p_big_c_65 : allTree chk_37p_big 0 65 = true := by decide
private lemma dr_37p_big_c_66 : allTree chk_37p_big 0 66 = true := by decide
private lemma dr_37p_big_c_67 : allTree chk_37p_big 0 67 = true := by decide
private lemma dr_37p_big_c_68 : allTree chk_37p_big 0 68 = true := by decide
private lemma dr_37p_big_c_69 : allTree chk_37p_big 0 69 = true := by decide
private lemma dr_37p_big_c_70 : allTree chk_37p_big 0 70 = true := by decide
private lemma dr_37p_big_c_71 : allTree chk_37p_big 0 71 = true := by decide
private lemma dr_37p_big_c_72 : allTree chk_37p_big 0 72 = true := by decide
private lemma dr_37p_big_c_73 : allTree chk_37p_big 0 73 = true := by decide
private lemma dr_37p_big_c_74 : allTree chk_37p_big 0 74 = true := by decide
private lemma dr_37p_big_c_75 : allTree chk_37p_big 0 75 = true := by decide
private lemma dr_37p_big_c_76 : allTree chk_37p_big 0 76 = true := by decide
private lemma dr_37p_big_c_77 : allTree chk_37p_big 0 77 = true := by decide
private lemma dr_37p_big_c_78 : allTree chk_37p_big 0 78 = true := by decide
private lemma dr_37p_big_c_79 : allTree chk_37p_big 0 79 = true := by decide
private lemma dr_37p_big_c_80 : allTree chk_37p_big 0 80 = true := by decide
private lemma dr_37p_big_c_81 : allTree chk_37p_big 0 81 = true := by decide
private lemma dr_37p_big_c_82 : allTree chk_37p_big 0 82 = true := by decide
private lemma dr_37p_big_c_83 : allTree chk_37p_big 0 83 = true := by decide
private lemma dr_37p_big_c_84 : allTree chk_37p_big 0 84 = true := by decide
private lemma dr_37p_big_c_85 : allTree chk_37p_big 0 85 = true := by decide
private lemma dr_37p_big_c_86 : allTree chk_37p_big 0 86 = true := by decide
private lemma dr_37p_big_c_87 : allTree chk_37p_big 0 87 = true := by decide
private lemma dr_37p_big_c_88 : allTree chk_37p_big 0 88 = true := by decide
private lemma dr_37p_big_c_89 : allTree chk_37p_big 0 89 = true := by decide
private lemma dr_37p_big_c_90 : allTree chk_37p_big 0 90 = true := by decide
private lemma dr_37p_big_c_91 : allTree chk_37p_big 0 91 = true := by decide
private lemma dr_37p_big_c_92 : allTree chk_37p_big 0 92 = true := by decide
private lemma dr_37p_big_c_93 : allTree chk_37p_big 0 93 = true := by decide
private lemma dr_37p_big_c_94 : allTree chk_37p_big 0 94 = true := by decide
private lemma dr_37p_big_c_95 : allTree chk_37p_big 0 95 = true := by decide
private lemma dr_37p_big_c_96 : allTree chk_37p_big 0 96 = true := by decide
private lemma dr_37p_big_c_97 : allTree chk_37p_big 0 97 = true := by decide
private lemma dr_37p_big_c_98 : allTree chk_37p_big 0 98 = true := by decide
private lemma dr_37p_big_c_99 : allTree chk_37p_big 0 99 = true := by decide
private lemma dr_37p_big_emp_d2_100 : allTree chk_37p_big 2 100 = true := by decide
private lemma dr_37p_big_emp_d3_104 : allTree chk_37p_big 3 104 = true := by decide
private lemma dr_37p_big_emp_d4_112 : allTree chk_37p_big 4 112 = true := by decide
private lemma dr_37p_big_chunks_ok : allTree chk_37p_big 7 0 = true := by
  have n_d1_0 : allTree chk_37p_big 1 0 = true := allTree_succ_intro dr_37p_big_c_0 dr_37p_big_c_1
  have n_d1_2 : allTree chk_37p_big 1 2 = true := allTree_succ_intro dr_37p_big_c_2 dr_37p_big_c_3
  have n_d2_0 : allTree chk_37p_big 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_37p_big 1 4 = true := allTree_succ_intro dr_37p_big_c_4 dr_37p_big_c_5
  have n_d1_6 : allTree chk_37p_big 1 6 = true := allTree_succ_intro dr_37p_big_c_6 dr_37p_big_c_7
  have n_d2_4 : allTree chk_37p_big 2 4 = true := allTree_succ_intro n_d1_4 n_d1_6
  have n_d3_0 : allTree chk_37p_big 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  have n_d1_8 : allTree chk_37p_big 1 8 = true := allTree_succ_intro dr_37p_big_c_8 dr_37p_big_c_9
  have n_d1_10 : allTree chk_37p_big 1 10 = true := allTree_succ_intro dr_37p_big_c_10 dr_37p_big_c_11
  have n_d2_8 : allTree chk_37p_big 2 8 = true := allTree_succ_intro n_d1_8 n_d1_10
  have n_d1_12 : allTree chk_37p_big 1 12 = true := allTree_succ_intro dr_37p_big_c_12 dr_37p_big_c_13
  have n_d1_14 : allTree chk_37p_big 1 14 = true := allTree_succ_intro dr_37p_big_c_14 dr_37p_big_c_15
  have n_d2_12 : allTree chk_37p_big 2 12 = true := allTree_succ_intro n_d1_12 n_d1_14
  have n_d3_8 : allTree chk_37p_big 3 8 = true := allTree_succ_intro n_d2_8 n_d2_12
  have n_d4_0 : allTree chk_37p_big 4 0 = true := allTree_succ_intro n_d3_0 n_d3_8
  have n_d1_16 : allTree chk_37p_big 1 16 = true := allTree_succ_intro dr_37p_big_c_16 dr_37p_big_c_17
  have n_d1_18 : allTree chk_37p_big 1 18 = true := allTree_succ_intro dr_37p_big_c_18 dr_37p_big_c_19
  have n_d2_16 : allTree chk_37p_big 2 16 = true := allTree_succ_intro n_d1_16 n_d1_18
  have n_d1_20 : allTree chk_37p_big 1 20 = true := allTree_succ_intro dr_37p_big_c_20 dr_37p_big_c_21
  have n_d1_22 : allTree chk_37p_big 1 22 = true := allTree_succ_intro dr_37p_big_c_22 dr_37p_big_c_23
  have n_d2_20 : allTree chk_37p_big 2 20 = true := allTree_succ_intro n_d1_20 n_d1_22
  have n_d3_16 : allTree chk_37p_big 3 16 = true := allTree_succ_intro n_d2_16 n_d2_20
  have n_d1_24 : allTree chk_37p_big 1 24 = true := allTree_succ_intro dr_37p_big_c_24 dr_37p_big_c_25
  have n_d1_26 : allTree chk_37p_big 1 26 = true := allTree_succ_intro dr_37p_big_c_26 dr_37p_big_c_27
  have n_d2_24 : allTree chk_37p_big 2 24 = true := allTree_succ_intro n_d1_24 n_d1_26
  have n_d1_28 : allTree chk_37p_big 1 28 = true := allTree_succ_intro dr_37p_big_c_28 dr_37p_big_c_29
  have n_d1_30 : allTree chk_37p_big 1 30 = true := allTree_succ_intro dr_37p_big_c_30 dr_37p_big_c_31
  have n_d2_28 : allTree chk_37p_big 2 28 = true := allTree_succ_intro n_d1_28 n_d1_30
  have n_d3_24 : allTree chk_37p_big 3 24 = true := allTree_succ_intro n_d2_24 n_d2_28
  have n_d4_16 : allTree chk_37p_big 4 16 = true := allTree_succ_intro n_d3_16 n_d3_24
  have n_d5_0 : allTree chk_37p_big 5 0 = true := allTree_succ_intro n_d4_0 n_d4_16
  have n_d1_32 : allTree chk_37p_big 1 32 = true := allTree_succ_intro dr_37p_big_c_32 dr_37p_big_c_33
  have n_d1_34 : allTree chk_37p_big 1 34 = true := allTree_succ_intro dr_37p_big_c_34 dr_37p_big_c_35
  have n_d2_32 : allTree chk_37p_big 2 32 = true := allTree_succ_intro n_d1_32 n_d1_34
  have n_d1_36 : allTree chk_37p_big 1 36 = true := allTree_succ_intro dr_37p_big_c_36 dr_37p_big_c_37
  have n_d1_38 : allTree chk_37p_big 1 38 = true := allTree_succ_intro dr_37p_big_c_38 dr_37p_big_c_39
  have n_d2_36 : allTree chk_37p_big 2 36 = true := allTree_succ_intro n_d1_36 n_d1_38
  have n_d3_32 : allTree chk_37p_big 3 32 = true := allTree_succ_intro n_d2_32 n_d2_36
  have n_d1_40 : allTree chk_37p_big 1 40 = true := allTree_succ_intro dr_37p_big_c_40 dr_37p_big_c_41
  have n_d1_42 : allTree chk_37p_big 1 42 = true := allTree_succ_intro dr_37p_big_c_42 dr_37p_big_c_43
  have n_d2_40 : allTree chk_37p_big 2 40 = true := allTree_succ_intro n_d1_40 n_d1_42
  have n_d1_44 : allTree chk_37p_big 1 44 = true := allTree_succ_intro dr_37p_big_c_44 dr_37p_big_c_45
  have n_d1_46 : allTree chk_37p_big 1 46 = true := allTree_succ_intro dr_37p_big_c_46 dr_37p_big_c_47
  have n_d2_44 : allTree chk_37p_big 2 44 = true := allTree_succ_intro n_d1_44 n_d1_46
  have n_d3_40 : allTree chk_37p_big 3 40 = true := allTree_succ_intro n_d2_40 n_d2_44
  have n_d4_32 : allTree chk_37p_big 4 32 = true := allTree_succ_intro n_d3_32 n_d3_40
  have n_d1_48 : allTree chk_37p_big 1 48 = true := allTree_succ_intro dr_37p_big_c_48 dr_37p_big_c_49
  have n_d1_50 : allTree chk_37p_big 1 50 = true := allTree_succ_intro dr_37p_big_c_50 dr_37p_big_c_51
  have n_d2_48 : allTree chk_37p_big 2 48 = true := allTree_succ_intro n_d1_48 n_d1_50
  have n_d1_52 : allTree chk_37p_big 1 52 = true := allTree_succ_intro dr_37p_big_c_52 dr_37p_big_c_53
  have n_d1_54 : allTree chk_37p_big 1 54 = true := allTree_succ_intro dr_37p_big_c_54 dr_37p_big_c_55
  have n_d2_52 : allTree chk_37p_big 2 52 = true := allTree_succ_intro n_d1_52 n_d1_54
  have n_d3_48 : allTree chk_37p_big 3 48 = true := allTree_succ_intro n_d2_48 n_d2_52
  have n_d1_56 : allTree chk_37p_big 1 56 = true := allTree_succ_intro dr_37p_big_c_56 dr_37p_big_c_57
  have n_d1_58 : allTree chk_37p_big 1 58 = true := allTree_succ_intro dr_37p_big_c_58 dr_37p_big_c_59
  have n_d2_56 : allTree chk_37p_big 2 56 = true := allTree_succ_intro n_d1_56 n_d1_58
  have n_d1_60 : allTree chk_37p_big 1 60 = true := allTree_succ_intro dr_37p_big_c_60 dr_37p_big_c_61
  have n_d1_62 : allTree chk_37p_big 1 62 = true := allTree_succ_intro dr_37p_big_c_62 dr_37p_big_c_63
  have n_d2_60 : allTree chk_37p_big 2 60 = true := allTree_succ_intro n_d1_60 n_d1_62
  have n_d3_56 : allTree chk_37p_big 3 56 = true := allTree_succ_intro n_d2_56 n_d2_60
  have n_d4_48 : allTree chk_37p_big 4 48 = true := allTree_succ_intro n_d3_48 n_d3_56
  have n_d5_32 : allTree chk_37p_big 5 32 = true := allTree_succ_intro n_d4_32 n_d4_48
  have n_d6_0 : allTree chk_37p_big 6 0 = true := allTree_succ_intro n_d5_0 n_d5_32
  have n_d1_64 : allTree chk_37p_big 1 64 = true := allTree_succ_intro dr_37p_big_c_64 dr_37p_big_c_65
  have n_d1_66 : allTree chk_37p_big 1 66 = true := allTree_succ_intro dr_37p_big_c_66 dr_37p_big_c_67
  have n_d2_64 : allTree chk_37p_big 2 64 = true := allTree_succ_intro n_d1_64 n_d1_66
  have n_d1_68 : allTree chk_37p_big 1 68 = true := allTree_succ_intro dr_37p_big_c_68 dr_37p_big_c_69
  have n_d1_70 : allTree chk_37p_big 1 70 = true := allTree_succ_intro dr_37p_big_c_70 dr_37p_big_c_71
  have n_d2_68 : allTree chk_37p_big 2 68 = true := allTree_succ_intro n_d1_68 n_d1_70
  have n_d3_64 : allTree chk_37p_big 3 64 = true := allTree_succ_intro n_d2_64 n_d2_68
  have n_d1_72 : allTree chk_37p_big 1 72 = true := allTree_succ_intro dr_37p_big_c_72 dr_37p_big_c_73
  have n_d1_74 : allTree chk_37p_big 1 74 = true := allTree_succ_intro dr_37p_big_c_74 dr_37p_big_c_75
  have n_d2_72 : allTree chk_37p_big 2 72 = true := allTree_succ_intro n_d1_72 n_d1_74
  have n_d1_76 : allTree chk_37p_big 1 76 = true := allTree_succ_intro dr_37p_big_c_76 dr_37p_big_c_77
  have n_d1_78 : allTree chk_37p_big 1 78 = true := allTree_succ_intro dr_37p_big_c_78 dr_37p_big_c_79
  have n_d2_76 : allTree chk_37p_big 2 76 = true := allTree_succ_intro n_d1_76 n_d1_78
  have n_d3_72 : allTree chk_37p_big 3 72 = true := allTree_succ_intro n_d2_72 n_d2_76
  have n_d4_64 : allTree chk_37p_big 4 64 = true := allTree_succ_intro n_d3_64 n_d3_72
  have n_d1_80 : allTree chk_37p_big 1 80 = true := allTree_succ_intro dr_37p_big_c_80 dr_37p_big_c_81
  have n_d1_82 : allTree chk_37p_big 1 82 = true := allTree_succ_intro dr_37p_big_c_82 dr_37p_big_c_83
  have n_d2_80 : allTree chk_37p_big 2 80 = true := allTree_succ_intro n_d1_80 n_d1_82
  have n_d1_84 : allTree chk_37p_big 1 84 = true := allTree_succ_intro dr_37p_big_c_84 dr_37p_big_c_85
  have n_d1_86 : allTree chk_37p_big 1 86 = true := allTree_succ_intro dr_37p_big_c_86 dr_37p_big_c_87
  have n_d2_84 : allTree chk_37p_big 2 84 = true := allTree_succ_intro n_d1_84 n_d1_86
  have n_d3_80 : allTree chk_37p_big 3 80 = true := allTree_succ_intro n_d2_80 n_d2_84
  have n_d1_88 : allTree chk_37p_big 1 88 = true := allTree_succ_intro dr_37p_big_c_88 dr_37p_big_c_89
  have n_d1_90 : allTree chk_37p_big 1 90 = true := allTree_succ_intro dr_37p_big_c_90 dr_37p_big_c_91
  have n_d2_88 : allTree chk_37p_big 2 88 = true := allTree_succ_intro n_d1_88 n_d1_90
  have n_d1_92 : allTree chk_37p_big 1 92 = true := allTree_succ_intro dr_37p_big_c_92 dr_37p_big_c_93
  have n_d1_94 : allTree chk_37p_big 1 94 = true := allTree_succ_intro dr_37p_big_c_94 dr_37p_big_c_95
  have n_d2_92 : allTree chk_37p_big 2 92 = true := allTree_succ_intro n_d1_92 n_d1_94
  have n_d3_88 : allTree chk_37p_big 3 88 = true := allTree_succ_intro n_d2_88 n_d2_92
  have n_d4_80 : allTree chk_37p_big 4 80 = true := allTree_succ_intro n_d3_80 n_d3_88
  have n_d5_64 : allTree chk_37p_big 5 64 = true := allTree_succ_intro n_d4_64 n_d4_80
  have n_d1_96 : allTree chk_37p_big 1 96 = true := allTree_succ_intro dr_37p_big_c_96 dr_37p_big_c_97
  have n_d1_98 : allTree chk_37p_big 1 98 = true := allTree_succ_intro dr_37p_big_c_98 dr_37p_big_c_99
  have n_d2_96 : allTree chk_37p_big 2 96 = true := allTree_succ_intro n_d1_96 n_d1_98
  have n_d3_96 : allTree chk_37p_big 3 96 = true := allTree_succ_intro n_d2_96 dr_37p_big_emp_d2_100
  have n_d4_96 : allTree chk_37p_big 4 96 = true := allTree_succ_intro n_d3_96 dr_37p_big_emp_d3_104
  have n_d5_96 : allTree chk_37p_big 5 96 = true := allTree_succ_intro n_d4_96 dr_37p_big_emp_d4_112
  have n_d6_64 : allTree chk_37p_big 6 64 = true := allTree_succ_intro n_d5_64 n_d5_96
  have n_d7_0 : allTree chk_37p_big 7 0 = true := allTree_succ_intro n_d6_0 n_d6_64
  exact n_d7_0

private def ksB_37p_sm0 : List (ℕ × ℕ) := [(2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (9, 4), (10, 1), (11, 1), (12, 1), (13, 2), (14, 9), (15, 1), (16, 1), (17, 2), (18, 4), (19, 37), (20, 1), (21, 2), (22, 3), (23, 5), (24, 1), (25, 2), (26, 2), (27, 4), (28, 9), (29, 2), (30, 2), (31, 3), (32, 5), (33, 15)]
private lemma ksB_37p_sm0_sort : strictSorted (ksB_37p_sm0.map Prod.fst) = true := by decide
private lemma ksB_37p_sm0_ok : ksB_37p_sm0.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 37 true kb.2 kb.1) = true := by decide

private def chk_37p_sm0 (j : ℕ) : Bool := checkDRChunk 37 true mac_37p ksB_37p_sm0 16 5 (j * 2 ^ 5)
private lemma dr_37p_sm0_ok : allTree chk_37p_sm0 0 0 = true := by decide

private def ksB_37p_sm1 : List (ℕ × ℕ) := [(34, 2), (35, 3), (36, 4), (37, 6), (38, 37), (39, 2), (40, 3), (41, 4), (42, 9), (43, 2), (44, 3), (45, 4), (46, 5), (47, 12), (48, 2), (49, 3), (50, 4), (51, 7), (52, 19), (53, 3), (54, 4), (55, 5), (56, 9), (57, 37), (58, 3), (59, 4), (60, 6), (61, 11), (62, 175), (63, 4), (64, 5), (65, 7)]
private lemma ksB_37p_sm1_sort : strictSorted (ksB_37p_sm1.map Prod.fst) = true := by decide
private lemma ksB_37p_sm1_ok : ksB_37p_sm1.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 37 true kb.2 kb.1) = true := by decide

private def chk_37p_sm1 (j : ℕ) : Bool := checkDRChunk 37 true mac_37p ksB_37p_sm1 16 5 (j * 2 ^ 5)
private lemma dr_37p_sm1_c_0 : allTree chk_37p_sm1 0 0 = true := by decide
private lemma dr_37p_sm1_c_1 : allTree chk_37p_sm1 0 1 = true := by decide
private lemma dr_37p_sm1_c_2 : allTree chk_37p_sm1 0 2 = true := by decide
private lemma dr_37p_sm1_emp_d0_3 : allTree chk_37p_sm1 0 3 = true := by decide
private lemma dr_37p_sm1_chunks_ok : allTree chk_37p_sm1 2 0 = true := by
  have n_d1_0 : allTree chk_37p_sm1 1 0 = true := allTree_succ_intro dr_37p_sm1_c_0 dr_37p_sm1_c_1
  have n_d1_2 : allTree chk_37p_sm1 1 2 = true := allTree_succ_intro dr_37p_sm1_c_2 dr_37p_sm1_emp_d0_3
  have n_d2_0 : allTree chk_37p_sm1 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0

private def ksB_37p_sm2 : List (ℕ × ℕ) := [(66, 15), (67, 3), (68, 4), (69, 5), (70, 9), (71, 22), (72, 4), (73, 4), (74, 6), (75, 11), (76, 37), (77, 4), (78, 5), (79, 7), (80, 13), (81, 93), (82, 4), (83, 6), (84, 9), (85, 17), (86, 4), (87, 5), (88, 7), (89, 10), (90, 24), (91, 4), (92, 5), (93, 7), (94, 12), (95, 37), (96, 5), (97, 6)]
private lemma ksB_37p_sm2_sort : strictSorted (ksB_37p_sm2.map Prod.fst) = true := by decide
private lemma ksB_37p_sm2_ok : ksB_37p_sm2.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 1 * 2 ^ 5)) &&
    checkBmin2048 37 true kb.2 kb.1) = true := by decide

private def chk_37p_sm2 (j : ℕ) : Bool := checkDRChunk 37 true mac_37p ksB_37p_sm2 16 5 (j * 2 ^ 5)
private lemma dr_37p_sm2_c_0 : allTree chk_37p_sm2 0 0 = true := by decide
private lemma dr_37p_sm2_c_1 : allTree chk_37p_sm2 0 1 = true := by decide
private lemma dr_37p_sm2_chunks_ok : allTree chk_37p_sm2 1 0 = true := by
  have n_d1_0 : allTree chk_37p_sm2 1 0 = true := allTree_succ_intro dr_37p_sm2_c_0 dr_37p_sm2_c_1
  exact n_d1_0

private def ksB_37p_sm3 : List (ℕ × ℕ) := [(98, 9), (99, 15), (100, 72), (101, 5), (102, 7), (103, 10), (104, 19), (106, 6), (107, 8), (108, 12), (109, 26), (110, 5), (111, 6), (112, 9), (113, 14), (114, 37), (115, 5), (116, 7), (117, 10), (118, 17), (119, 62), (120, 6), (121, 8), (122, 11), (123, 21), (124, 175), (125, 6), (126, 9), (127, 13), (128, 27), (129, 6), (130, 7)]
private lemma ksB_37p_sm3_sort : strictSorted (ksB_37p_sm3.map Prod.fst) = true := by decide
private lemma ksB_37p_sm3_ok : ksB_37p_sm3.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 37 true kb.2 kb.1) = true := by decide

private def chk_37p_sm3 (j : ℕ) : Bool := checkDRChunk 37 true mac_37p ksB_37p_sm3 16 5 (j * 2 ^ 5)
private lemma dr_37p_sm3_c_0 : allTree chk_37p_sm3 0 0 = true := by decide
private lemma dr_37p_sm3_c_1 : allTree chk_37p_sm3 0 1 = true := by decide
private lemma dr_37p_sm3_c_2 : allTree chk_37p_sm3 0 2 = true := by decide
private lemma dr_37p_sm3_emp_d0_3 : allTree chk_37p_sm3 0 3 = true := by decide
private lemma dr_37p_sm3_chunks_ok : allTree chk_37p_sm3 2 0 = true := by
  have n_d1_0 : allTree chk_37p_sm3 1 0 = true := allTree_succ_intro dr_37p_sm3_c_0 dr_37p_sm3_c_1
  have n_d1_2 : allTree chk_37p_sm3 1 2 = true := allTree_succ_intro dr_37p_sm3_c_2 dr_37p_sm3_emp_d0_3
  have n_d2_0 : allTree chk_37p_sm3 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0

private def ksB_37p_sm4 : List (ℕ × ℕ) := [(131, 10), (132, 15), (133, 37), (134, 6), (135, 8), (136, 11), (137, 18), (138, 57), (139, 7), (140, 9), (141, 12), (142, 22), (143, 116), (144, 7), (145, 9), (146, 14), (147, 28), (149, 8), (150, 11), (151, 16), (152, 37), (153, 7), (154, 9), (155, 12), (156, 19), (157, 53), (158, 7), (159, 9), (160, 13), (161, 23), (162, 93), (163, 8)]
private lemma ksB_37p_sm4_sort : strictSorted (ksB_37p_sm4.map Prod.fst) = true := by decide
private lemma ksB_37p_sm4_ok : ksB_37p_sm4.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 1 * 2 ^ 5)) &&
    checkBmin2048 37 true kb.2 kb.1) = true := by decide

private def chk_37p_sm4 (j : ℕ) : Bool := checkDRChunk 37 true mac_37p ksB_37p_sm4 16 5 (j * 2 ^ 5)
private lemma dr_37p_sm4_c_0 : allTree chk_37p_sm4 0 0 = true := by decide
private lemma dr_37p_sm4_c_1 : allTree chk_37p_sm4 0 1 = true := by decide
private lemma dr_37p_sm4_chunks_ok : allTree chk_37p_sm4 1 0 = true := by
  have n_d1_0 : allTree chk_37p_sm4 1 0 = true := allTree_succ_intro dr_37p_sm4_c_0 dr_37p_sm4_c_1
  exact n_d1_0

private def ksB_37p_sm5 : List (ℕ × ℕ) := [(164, 10), (165, 15), (166, 29), (167, 306), (168, 9), (169, 11), (170, 17), (171, 37), (172, 7), (173, 9), (174, 13), (175, 20), (176, 51), (177, 8), (178, 10), (179, 14), (180, 24), (181, 80), (182, 9), (183, 11), (184, 16), (185, 29), (186, 175), (187, 9), (188, 12), (189, 18), (190, 37), (191, 8), (192, 10), (193, 14), (194, 21), (195, 49)]
private lemma ksB_37p_sm5_sort : strictSorted (ksB_37p_sm5.map Prod.fst) = true := by decide
private lemma ksB_37p_sm5_ok : ksB_37p_sm5.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 37 true kb.2 kb.1) = true := by decide

private def chk_37p_sm5 (j : ℕ) : Bool := checkDRChunk 37 true mac_37p ksB_37p_sm5 16 5 (j * 2 ^ 5)
private lemma dr_37p_sm5_c_0 : allTree chk_37p_sm5 0 0 = true := by decide
private lemma dr_37p_sm5_c_1 : allTree chk_37p_sm5 0 1 = true := by decide
private lemma dr_37p_sm5_c_2 : allTree chk_37p_sm5 0 2 = true := by decide
private lemma dr_37p_sm5_c_3 : allTree chk_37p_sm5 0 3 = true := by decide
private lemma dr_37p_sm5_c_4 : allTree chk_37p_sm5 0 4 = true := by decide
private lemma dr_37p_sm5_emp_d0_5 : allTree chk_37p_sm5 0 5 = true := by decide
private lemma dr_37p_sm5_emp_d1_6 : allTree chk_37p_sm5 1 6 = true := by decide
private lemma dr_37p_sm5_chunks_ok : allTree chk_37p_sm5 3 0 = true := by
  have n_d1_0 : allTree chk_37p_sm5 1 0 = true := allTree_succ_intro dr_37p_sm5_c_0 dr_37p_sm5_c_1
  have n_d1_2 : allTree chk_37p_sm5 1 2 = true := allTree_succ_intro dr_37p_sm5_c_2 dr_37p_sm5_c_3
  have n_d2_0 : allTree chk_37p_sm5 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_37p_sm5 1 4 = true := allTree_succ_intro dr_37p_sm5_c_4 dr_37p_sm5_emp_d0_5
  have n_d2_4 : allTree chk_37p_sm5 2 4 = true := allTree_succ_intro n_d1_4 dr_37p_sm5_emp_d1_6
  have n_d3_0 : allTree chk_37p_sm5 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  exact n_d3_0

private def ksB_37p_sm6 : List (ℕ × ℕ) := [(196, 9), (197, 11), (198, 15), (199, 25), (200, 72), (201, 9), (202, 12), (203, 17), (204, 30), (205, 129), (206, 10), (207, 13), (208, 19), (209, 37), (211, 11), (212, 14), (213, 22), (214, 48), (215, 9), (216, 12), (217, 16), (218, 26), (219, 66), (220, 10), (221, 13), (222, 18), (223, 30), (224, 106), (225, 11), (226, 14), (227, 20), (228, 37)]
private lemma ksB_37p_sm6_sort : strictSorted (ksB_37p_sm6.map Prod.fst) = true := by decide
private lemma ksB_37p_sm6_ok : ksB_37p_sm6.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 37 true kb.2 kb.1) = true := by decide

private def chk_37p_sm6 (j : ℕ) : Bool := checkDRChunk 37 true mac_37p ksB_37p_sm6 16 5 (j * 2 ^ 5)
private lemma dr_37p_sm6_c_0 : allTree chk_37p_sm6 0 0 = true := by decide
private lemma dr_37p_sm6_c_1 : allTree chk_37p_sm6 0 1 = true := by decide
private lemma dr_37p_sm6_c_2 : allTree chk_37p_sm6 0 2 = true := by decide
private lemma dr_37p_sm6_emp_d0_3 : allTree chk_37p_sm6 0 3 = true := by decide
private lemma dr_37p_sm6_chunks_ok : allTree chk_37p_sm6 2 0 = true := by
  have n_d1_0 : allTree chk_37p_sm6 1 0 = true := allTree_succ_intro dr_37p_sm6_c_0 dr_37p_sm6_c_1
  have n_d1_2 : allTree chk_37p_sm6 1 2 = true := allTree_succ_intro dr_37p_sm6_c_2 dr_37p_sm6_emp_d0_3
  have n_d2_0 : allTree chk_37p_sm6 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0

private def ksB_37p_sm7 : List (ℕ × ℕ) := [(229, 254), (230, 11), (231, 15), (232, 23), (233, 47), (234, 10), (235, 12), (236, 17), (237, 26), (238, 62), (239, 10), (240, 13), (241, 18), (242, 31), (243, 93), (244, 11), (245, 14), (246, 21), (247, 37), (248, 175), (249, 12), (250, 16)]
private lemma ksB_37p_sm7_sort : strictSorted (ksB_37p_sm7.map Prod.fst) = true := by decide
private lemma ksB_37p_sm7_ok : ksB_37p_sm7.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 37 true kb.2 kb.1) = true := by decide

private def chk_37p_sm7 (j : ℕ) : Bool := checkDRChunk 37 true mac_37p ksB_37p_sm7 16 5 (j * 2 ^ 5)
private lemma dr_37p_sm7_c_0 : allTree chk_37p_sm7 0 0 = true := by decide
private lemma dr_37p_sm7_c_1 : allTree chk_37p_sm7 0 1 = true := by decide
private lemma dr_37p_sm7_c_2 : allTree chk_37p_sm7 0 2 = true := by decide
private lemma dr_37p_sm7_c_3 : allTree chk_37p_sm7 0 3 = true := by decide
private lemma dr_37p_sm7_chunks_ok : allTree chk_37p_sm7 2 0 = true := by
  have n_d1_0 : allTree chk_37p_sm7 1 0 = true := allTree_succ_intro dr_37p_sm7_c_0 dr_37p_sm7_c_1
  have n_d1_2 : allTree chk_37p_sm7 1 2 = true := allTree_succ_intro dr_37p_sm7_c_2 dr_37p_sm7_c_3
  have n_d2_0 : allTree chk_37p_sm7 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0
private def cov_37p_fn : ℕ → Bool := checkKsCover 2 250 [ksB_37p_big, ksB_37p_sm0, ksB_37p_sm1, ksB_37p_sm2, ksB_37p_sm3, ksB_37p_sm4, ksB_37p_sm5, ksB_37p_sm6, ksB_37p_sm7]
private lemma cov_37p_c0 : allTree cov_37p_fn 6 0 = true := by decide
private lemma cov_37p_c1 : allTree cov_37p_fn 6 64 = true := by decide
private lemma cov_37p_c2 : allTree cov_37p_fn 6 128 = true := by decide
private lemma cov_37p_c3 : allTree cov_37p_fn 6 192 = true := by decide
private lemma cov_37p_c4 : allTree cov_37p_fn 6 256 = true := by decide
private lemma cov_37p_c5 : allTree cov_37p_fn 6 320 = true := by decide
private lemma cov_37p_c6 : allTree cov_37p_fn 6 384 = true := by decide
private lemma cov_37p_c7 : allTree cov_37p_fn 6 448 = true := by decide

private lemma cov_37p_ok : allTree cov_37p_fn 9 0 = true := by
  have g0 := allTree_succ_intro cov_37p_c0 cov_37p_c1
  have g1 := allTree_succ_intro cov_37p_c2 cov_37p_c3
  have g2 := allTree_succ_intro cov_37p_c4 cov_37p_c5
  have g3 := allTree_succ_intro cov_37p_c6 cov_37p_c7
  exact allTree_succ_intro (allTree_succ_intro g0 g1) (allTree_succ_intro g2 g3)


private lemma dr_37p_range_empty :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 37 1 k → False := by
  intro k hk_lo hk_hi c
  obtain ⟨L, hL_mem, ⟨k', B⟩, hkb_mem, hfst⟩ :=
    checkKsCover_mem (sublists := [ksB_37p_big, ksB_37p_sm0, ksB_37p_sm1, ksB_37p_sm2, ksB_37p_sm3, ksB_37p_sm4, ksB_37p_sm5, ksB_37p_sm6, ksB_37p_sm7]) cov_37p_ok hk_lo hk_hi (by omega)
  dsimp at hfst; subst hfst
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL_mem
  rcases hL_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkDRList_sound (a := 37) (k_hi := 250) (dOdd := 5) (dChunks := 7)
      (b := 1) (macT := mac_37p) (ksB := ksB_37p_big) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_37p check_mac_37p ksB_37p_big_sort ksB_37p_big_ok dr_37p_big_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 37) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := 1) (macT := mac_37p) (ksB := ksB_37p_sm0) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_37p check_mac_37p ksB_37p_sm0_sort ksB_37p_sm0_ok dr_37p_sm0_ok hkb_mem c
  · exact checkDRList_sound (a := 37) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := 1) (macT := mac_37p) (ksB := ksB_37p_sm1) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_37p check_mac_37p ksB_37p_sm1_sort ksB_37p_sm1_ok dr_37p_sm1_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 37) (k_hi := 250) (dOdd := 5) (dChunks := 1)
      (b := 1) (macT := mac_37p) (ksB := ksB_37p_sm2) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_37p check_mac_37p ksB_37p_sm2_sort ksB_37p_sm2_ok dr_37p_sm2_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 37) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := 1) (macT := mac_37p) (ksB := ksB_37p_sm3) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_37p check_mac_37p ksB_37p_sm3_sort ksB_37p_sm3_ok dr_37p_sm3_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 37) (k_hi := 250) (dOdd := 5) (dChunks := 1)
      (b := 1) (macT := mac_37p) (ksB := ksB_37p_sm4) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_37p check_mac_37p ksB_37p_sm4_sort ksB_37p_sm4_ok dr_37p_sm4_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 37) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := 1) (macT := mac_37p) (ksB := ksB_37p_sm5) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_37p check_mac_37p ksB_37p_sm5_sort ksB_37p_sm5_ok dr_37p_sm5_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 37) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := 1) (macT := mac_37p) (ksB := ksB_37p_sm6) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_37p check_mac_37p ksB_37p_sm6_sort ksB_37p_sm6_ok dr_37p_sm6_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 37) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := 1) (macT := mac_37p) (ksB := ksB_37p_sm7) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_37p check_mac_37p ksB_37p_sm7_sort ksB_37p_sm7_ok dr_37p_sm7_chunks_ok hkb_mem c

private def mac_37m (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) ((4, 7496644, 28397)) ((4, 14993288, 174029))) (cond (Nat.ble r 6) ((4, 3748322, 72723)) ((5, 138687914, 3776719)))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) ((3, 810448, 28397)) ((6, 10262905636, 439838813))) (cond (Nat.ble r 14) ((2, 5476, 277)) ((3, 202612, 11849))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) ((3, 101306, 6715)) ((4, 3748322, 277777))) (cond (Nat.ble r 22) ((3, 101306, 8297)) ((5, 277375828, 24889437)))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) ((3, 405224, 39525)) ((4, 7496644, 789825))) (cond (Nat.ble r 30) ((3, 202612, 22921)) ((2, 10952, 1325)))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) ((3, 101306, 13047)) ((5, 138687914, 18945757))) (cond (Nat.ble r 38) ((5, 138687914, 20026749)) ((2, 43808, 6669)))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) ((5, 138687914, 22195421)) ((5, 138687914, 23279757))) (cond (Nat.ble r 46) ((1, 74, 13)) ((4, 7496644, 1375493))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) ((3, 202612, 38757)) ((5, 138687914, 27613747))) (cond (Nat.ble r 54) ((2, 5476, 1133)) ((3, 810448, 174029)))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) ((3, 202612, 45089)) ((6, 5131452818, 1182066805))) (cond (Nat.ble r 62) ((1, 592, 141)) ((3, 101306, 24919))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) ((4, 3748322, 951279)) ((5, 277375828, 72563493))) (cond (Nat.ble r 70) ((2, 21904, 5901)) ((3, 405224, 112341)))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) ((4, 7496644, 2136833)) ((6, 5131452818, 1502782611))) (cond (Nat.ble r 78) ((2, 2738, 823)) ((3, 101306, 31251))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) ((1, 2368, 749)) ((2, 87616, 28397))) (cond (Nat.ble r 86) ((4, 3748322, 1244069)) ((5, 138687914, 47116697)))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) ((4, 7496644, 2605373)) ((4, 3748322, 1331993))) (cond (Nat.ble r 94) ((3, 101306, 36787)) ((3, 202612, 75165)))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) ((4, 3748322, 1419819)) ((3, 810448, 313325))) (cond (Nat.ble r 102) ((3, 405224, 159821)) ((3, 202612, 81497)))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) ((6, 5131452818, 2104093781)) ((6, 5131452818, 2144214213))) (cond (Nat.ble r 110) ((2, 2738, 1165)) ((4, 3748322, 1624827))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) ((3, 101306, 44705)) ((3, 405224, 181989))) (cond (Nat.ble r 118) ((2, 2738, 1251)) ((4, 7496644, 3483929)))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) ((3, 101306, 47871)) ((4, 14993288, 7202133))) (cond (Nat.ble r 126) ((2, 5476, 2673)) ((1, 4736, 2349)))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) ((5, 138687914, 69869301)) ((5, 138687914, 70953725))) (cond (Nat.ble r 134) ((3, 202612, 105237)) ((4, 7496644, 3952469)))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) ((4, 3748322, 2005497)) ((7, 189863754266, 103068895173))) (cond (Nat.ble r 142) ((3, 101306, 55777)) ((4, 3748322, 2093367))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) ((2, 5476, 3101)) ((3, 202612, 116321))) (cond (Nat.ble r 150) ((2, 10952, 6373)) ((6, 5131452818, 3026180993)))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) ((4, 3748322, 2239767)) ((5, 138687914, 83955719))) (cond (Nat.ble r 158) ((4, 3748322, 2298199)) ((3, 101306, 62909)))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) ((2, 21904, 13773)) ((4, 7496644, 4772417))) (cond (Nat.ble r 166) ((4, 7496644, 4830849)) ((3, 101306, 66075)))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) ((4, 14993288, 9896149)) ((4, 29986576, 20026749))) (cond (Nat.ble r 174) ((0, 256, 173)) ((5, 138687914, 94790577))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) ((4, 3748322, 2591165)) ((4, 7496644, 5240957))) (cond (Nat.ble r 182) ((3, 101306, 71613)) ((4, 3748322, 2679045)))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) ((4, 3748322, 2708307)) ((5, 277375828, 202583417))) (cond (Nat.ble r 190) ((2, 2738, 2021)) ((2, 5476, 4085))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) ((3, 405224, 305453)) ((6, 5131452818, 3908151029))) (cond (Nat.ble r 198) ((3, 101306, 77945)) ((4, 3748322, 2913315)))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) ((5, 138687914, 108875367)) ((5, 554751656, 439838813))) (cond (Nat.ble r 206) ((1, 296, 237)) ((2, 21904, 17709))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) ((2, 2738, 2235)) ((3, 101306, 83487))) (cond (Nat.ble r 214) ((3, 202612, 168553)) ((4, 14993288, 12590341)))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) ((5, 138687914, 117543357)) ((3, 1620896, 1386445))) (cond (Nat.ble r 222) ((2, 10952, 9453)) ((4, 3748322, 3264713)))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) ((3, 202612, 178053)) ((4, 3748322, 3323289))) (cond (Nat.ble r 230) ((4, 3748322, 3352505)) ((4, 3748322, 3381855)))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) ((5, 277375828, 252422713)) ((5, 277375828, 254591385))) (cond (Nat.ble r 238) ((1, 148, 137)) ((3, 405224, 378269))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) ((2, 10952, 10309)) ((4, 3748322, 3557559))) (cond (Nat.ble r 246) ((1, 1184, 1133)) ((5, 138687914, 133796643)))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) ((2, 43808, 42605)) ((5, 138687914, 135963687))) (cond (Nat.ble r 254) ((3, 101306, 100103)) ((2, 2738, 2727))))))))
private lemma check_mac_37m : checkMacTable 37 false mac_37m = true := by decide
private lemma hpow_37m : fastPowR 37 10 250 < (((2 ^ 256) ^ 2) ^ 2) ^ 2 := by decide


private def ksB_37m_big : List (ℕ × ℕ) := [(191, 1332), (234, 755)]
private lemma ksB_37m_big_sort : strictSorted (ksB_37m_big.map Prod.fst) = true := by decide
private lemma ksB_37m_big_ok : ksB_37m_big.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 5 * 2 ^ 5)) &&
    checkBmin2048 37 false kb.2 kb.1) = true := by decide

private def chk_37m_big (j : ℕ) : Bool := checkDRChunk 37 false mac_37m ksB_37m_big 16 5 (j * 2 ^ 5)
private lemma dr_37m_big_c_0 : allTree chk_37m_big 0 0 = true := by decide
private lemma dr_37m_big_c_1 : allTree chk_37m_big 0 1 = true := by decide
private lemma dr_37m_big_c_2 : allTree chk_37m_big 0 2 = true := by decide
private lemma dr_37m_big_c_3 : allTree chk_37m_big 0 3 = true := by decide
private lemma dr_37m_big_c_4 : allTree chk_37m_big 0 4 = true := by decide
private lemma dr_37m_big_c_5 : allTree chk_37m_big 0 5 = true := by decide
private lemma dr_37m_big_c_6 : allTree chk_37m_big 0 6 = true := by decide
private lemma dr_37m_big_c_7 : allTree chk_37m_big 0 7 = true := by decide
private lemma dr_37m_big_c_8 : allTree chk_37m_big 0 8 = true := by decide
private lemma dr_37m_big_c_9 : allTree chk_37m_big 0 9 = true := by decide
private lemma dr_37m_big_c_10 : allTree chk_37m_big 0 10 = true := by decide
private lemma dr_37m_big_c_11 : allTree chk_37m_big 0 11 = true := by decide
private lemma dr_37m_big_c_12 : allTree chk_37m_big 0 12 = true := by decide
private lemma dr_37m_big_c_13 : allTree chk_37m_big 0 13 = true := by decide
private lemma dr_37m_big_c_14 : allTree chk_37m_big 0 14 = true := by decide
private lemma dr_37m_big_c_15 : allTree chk_37m_big 0 15 = true := by decide
private lemma dr_37m_big_c_16 : allTree chk_37m_big 0 16 = true := by decide
private lemma dr_37m_big_c_17 : allTree chk_37m_big 0 17 = true := by decide
private lemma dr_37m_big_c_18 : allTree chk_37m_big 0 18 = true := by decide
private lemma dr_37m_big_c_19 : allTree chk_37m_big 0 19 = true := by decide
private lemma dr_37m_big_c_20 : allTree chk_37m_big 0 20 = true := by decide
private lemma dr_37m_big_emp_d0_21 : allTree chk_37m_big 0 21 = true := by decide
private lemma dr_37m_big_emp_d1_22 : allTree chk_37m_big 1 22 = true := by decide
private lemma dr_37m_big_emp_d3_24 : allTree chk_37m_big 3 24 = true := by decide
private lemma dr_37m_big_chunks_ok : allTree chk_37m_big 5 0 = true := by
  have n_d1_0 : allTree chk_37m_big 1 0 = true := allTree_succ_intro dr_37m_big_c_0 dr_37m_big_c_1
  have n_d1_2 : allTree chk_37m_big 1 2 = true := allTree_succ_intro dr_37m_big_c_2 dr_37m_big_c_3
  have n_d2_0 : allTree chk_37m_big 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_37m_big 1 4 = true := allTree_succ_intro dr_37m_big_c_4 dr_37m_big_c_5
  have n_d1_6 : allTree chk_37m_big 1 6 = true := allTree_succ_intro dr_37m_big_c_6 dr_37m_big_c_7
  have n_d2_4 : allTree chk_37m_big 2 4 = true := allTree_succ_intro n_d1_4 n_d1_6
  have n_d3_0 : allTree chk_37m_big 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  have n_d1_8 : allTree chk_37m_big 1 8 = true := allTree_succ_intro dr_37m_big_c_8 dr_37m_big_c_9
  have n_d1_10 : allTree chk_37m_big 1 10 = true := allTree_succ_intro dr_37m_big_c_10 dr_37m_big_c_11
  have n_d2_8 : allTree chk_37m_big 2 8 = true := allTree_succ_intro n_d1_8 n_d1_10
  have n_d1_12 : allTree chk_37m_big 1 12 = true := allTree_succ_intro dr_37m_big_c_12 dr_37m_big_c_13
  have n_d1_14 : allTree chk_37m_big 1 14 = true := allTree_succ_intro dr_37m_big_c_14 dr_37m_big_c_15
  have n_d2_12 : allTree chk_37m_big 2 12 = true := allTree_succ_intro n_d1_12 n_d1_14
  have n_d3_8 : allTree chk_37m_big 3 8 = true := allTree_succ_intro n_d2_8 n_d2_12
  have n_d4_0 : allTree chk_37m_big 4 0 = true := allTree_succ_intro n_d3_0 n_d3_8
  have n_d1_16 : allTree chk_37m_big 1 16 = true := allTree_succ_intro dr_37m_big_c_16 dr_37m_big_c_17
  have n_d1_18 : allTree chk_37m_big 1 18 = true := allTree_succ_intro dr_37m_big_c_18 dr_37m_big_c_19
  have n_d2_16 : allTree chk_37m_big 2 16 = true := allTree_succ_intro n_d1_16 n_d1_18
  have n_d1_20 : allTree chk_37m_big 1 20 = true := allTree_succ_intro dr_37m_big_c_20 dr_37m_big_emp_d0_21
  have n_d2_20 : allTree chk_37m_big 2 20 = true := allTree_succ_intro n_d1_20 dr_37m_big_emp_d1_22
  have n_d3_16 : allTree chk_37m_big 3 16 = true := allTree_succ_intro n_d2_16 n_d2_20
  have n_d4_16 : allTree chk_37m_big 4 16 = true := allTree_succ_intro n_d3_16 dr_37m_big_emp_d3_24
  have n_d5_0 : allTree chk_37m_big 5 0 = true := allTree_succ_intro n_d4_0 n_d4_16
  exact n_d5_0

private def ksB_37m_sm0 : List (ℕ × ℕ) := [(2, 1), (3, 1), (4, 1), (5, 5), (6, 1), (7, 1), (8, 1), (9, 1), (10, 5), (11, 2), (12, 1), (13, 1), (14, 1), (15, 5), (16, 2), (17, 2), (18, 1), (19, 1), (20, 5), (21, 3), (22, 2), (23, 2), (24, 35), (25, 5), (26, 3), (27, 2), (28, 2), (29, 16), (30, 5), (31, 3), (32, 2), (33, 2)]
private lemma ksB_37m_sm0_sort : strictSorted (ksB_37m_sm0.map Prod.fst) = true := by decide
private lemma ksB_37m_sm0_ok : ksB_37m_sm0.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 37 false kb.2 kb.1) = true := by decide

private def chk_37m_sm0 (j : ℕ) : Bool := checkDRChunk 37 false mac_37m ksB_37m_sm0 16 5 (j * 2 ^ 5)
private lemma dr_37m_sm0_ok : allTree chk_37m_sm0 0 0 = true := by decide

private def ksB_37m_sm1 : List (ℕ × ℕ) := [(34, 11), (35, 5), (36, 3), (37, 2), (38, 2), (39, 10), (40, 5), (41, 3), (42, 3), (43, 259), (44, 8), (45, 5), (46, 3), (47, 3), (48, 35), (49, 8), (50, 5), (51, 3), (52, 3), (53, 21), (54, 7), (55, 5), (56, 4), (57, 3), (58, 16), (59, 7), (60, 5), (61, 4), (62, 3), (63, 13), (64, 7), (65, 5)]
private lemma ksB_37m_sm1_sort : strictSorted (ksB_37m_sm1.map Prod.fst) = true := by decide
private lemma ksB_37m_sm1_ok : ksB_37m_sm1.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 37 false kb.2 kb.1) = true := by decide

private def chk_37m_sm1 (j : ℕ) : Bool := checkDRChunk 37 false mac_37m ksB_37m_sm1 16 5 (j * 2 ^ 5)
private lemma dr_37m_sm1_c_0 : allTree chk_37m_sm1 0 0 = true := by decide
private lemma dr_37m_sm1_c_1 : allTree chk_37m_sm1 0 1 = true := by decide
private lemma dr_37m_sm1_c_2 : allTree chk_37m_sm1 0 2 = true := by decide
private lemma dr_37m_sm1_c_3 : allTree chk_37m_sm1 0 3 = true := by decide
private lemma dr_37m_sm1_c_4 : allTree chk_37m_sm1 0 4 = true := by decide
private lemma dr_37m_sm1_emp_d0_5 : allTree chk_37m_sm1 0 5 = true := by decide
private lemma dr_37m_sm1_emp_d1_6 : allTree chk_37m_sm1 1 6 = true := by decide
private lemma dr_37m_sm1_chunks_ok : allTree chk_37m_sm1 3 0 = true := by
  have n_d1_0 : allTree chk_37m_sm1 1 0 = true := allTree_succ_intro dr_37m_sm1_c_0 dr_37m_sm1_c_1
  have n_d1_2 : allTree chk_37m_sm1 1 2 = true := allTree_succ_intro dr_37m_sm1_c_2 dr_37m_sm1_c_3
  have n_d2_0 : allTree chk_37m_sm1 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_37m_sm1 1 4 = true := allTree_succ_intro dr_37m_sm1_c_4 dr_37m_sm1_emp_d0_5
  have n_d2_4 : allTree chk_37m_sm1 2 4 = true := allTree_succ_intro n_d1_4 dr_37m_sm1_emp_d1_6
  have n_d3_0 : allTree chk_37m_sm1 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  exact n_d3_0

private def ksB_37m_sm2 : List (ℕ × ℕ) := [(66, 4), (67, 79), (68, 11), (69, 6), (70, 5), (71, 4), (72, 35), (73, 10), (74, 6), (75, 5), (76, 4), (77, 24), (78, 10), (79, 6), (80, 5), (81, 4), (82, 19), (83, 9), (84, 6), (85, 5), (86, 259), (87, 16), (88, 8), (89, 6), (90, 5), (91, 59), (92, 14), (93, 8), (94, 6), (95, 5), (96, 35), (97, 12)]
private lemma ksB_37m_sm2_sort : strictSorted (ksB_37m_sm2.map Prod.fst) = true := by decide
private lemma ksB_37m_sm2_ok : ksB_37m_sm2.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 37 false kb.2 kb.1) = true := by decide

private def chk_37m_sm2 (j : ℕ) : Bool := checkDRChunk 37 false mac_37m ksB_37m_sm2 16 5 (j * 2 ^ 5)
private lemma dr_37m_sm2_c_0 : allTree chk_37m_sm2 0 0 = true := by decide
private lemma dr_37m_sm2_c_1 : allTree chk_37m_sm2 0 1 = true := by decide
private lemma dr_37m_sm2_c_2 : allTree chk_37m_sm2 0 2 = true := by decide
private lemma dr_37m_sm2_c_3 : allTree chk_37m_sm2 0 3 = true := by decide
private lemma dr_37m_sm2_c_4 : allTree chk_37m_sm2 0 4 = true := by decide
private lemma dr_37m_sm2_emp_d0_5 : allTree chk_37m_sm2 0 5 = true := by decide
private lemma dr_37m_sm2_emp_d1_6 : allTree chk_37m_sm2 1 6 = true := by decide
private lemma dr_37m_sm2_chunks_ok : allTree chk_37m_sm2 3 0 = true := by
  have n_d1_0 : allTree chk_37m_sm2 1 0 = true := allTree_succ_intro dr_37m_sm2_c_0 dr_37m_sm2_c_1
  have n_d1_2 : allTree chk_37m_sm2 1 2 = true := allTree_succ_intro dr_37m_sm2_c_2 dr_37m_sm2_c_3
  have n_d2_0 : allTree chk_37m_sm2 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_37m_sm2 1 4 = true := allTree_succ_intro dr_37m_sm2_c_4 dr_37m_sm2_emp_d0_5
  have n_d2_4 : allTree chk_37m_sm2 2 4 = true := allTree_succ_intro n_d1_4 dr_37m_sm2_emp_d1_6
  have n_d3_0 : allTree chk_37m_sm2 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  exact n_d3_0

private def ksB_37m_sm3 : List (ℕ × ℕ) := [(98, 8), (99, 6), (100, 5), (101, 26), (102, 11), (103, 8), (104, 6), (105, 5), (106, 21), (107, 11), (108, 7), (109, 6), (110, 108), (111, 18), (112, 10), (113, 7), (114, 6), (115, 52), (116, 16), (117, 10), (118, 7), (119, 6), (120, 35), (121, 14), (122, 9), (123, 7), (124, 5), (125, 27), (126, 13), (127, 9), (128, 7), (129, 259)]
private lemma ksB_37m_sm3_sort : strictSorted (ksB_37m_sm3.map Prod.fst) = true := by decide
private lemma ksB_37m_sm3_ok : ksB_37m_sm3.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 37 false kb.2 kb.1) = true := by decide

private def chk_37m_sm3 (j : ℕ) : Bool := checkDRChunk 37 false mac_37m ksB_37m_sm3 16 5 (j * 2 ^ 5)
private lemma dr_37m_sm3_c_0 : allTree chk_37m_sm3 0 0 = true := by decide
private lemma dr_37m_sm3_c_1 : allTree chk_37m_sm3 0 1 = true := by decide
private lemma dr_37m_sm3_c_2 : allTree chk_37m_sm3 0 2 = true := by decide
private lemma dr_37m_sm3_c_3 : allTree chk_37m_sm3 0 3 = true := by decide
private lemma dr_37m_sm3_c_4 : allTree chk_37m_sm3 0 4 = true := by decide
private lemma dr_37m_sm3_emp_d0_5 : allTree chk_37m_sm3 0 5 = true := by decide
private lemma dr_37m_sm3_emp_d1_6 : allTree chk_37m_sm3 1 6 = true := by decide
private lemma dr_37m_sm3_chunks_ok : allTree chk_37m_sm3 3 0 = true := by
  have n_d1_0 : allTree chk_37m_sm3 1 0 = true := allTree_succ_intro dr_37m_sm3_c_0 dr_37m_sm3_c_1
  have n_d1_2 : allTree chk_37m_sm3 1 2 = true := allTree_succ_intro dr_37m_sm3_c_2 dr_37m_sm3_c_3
  have n_d2_0 : allTree chk_37m_sm3 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_37m_sm3 1 4 = true := allTree_succ_intro dr_37m_sm3_c_4 dr_37m_sm3_emp_d0_5
  have n_d2_4 : allTree chk_37m_sm3 2 4 = true := allTree_succ_intro n_d1_4 dr_37m_sm3_emp_d1_6
  have n_d3_0 : allTree chk_37m_sm3 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  exact n_d3_0

private def ksB_37m_sm4 : List (ℕ × ℕ) := [(130, 23), (131, 12), (132, 8), (133, 7), (134, 79), (135, 20), (136, 11), (137, 8), (138, 6), (139, 48), (140, 17), (141, 11), (142, 8), (143, 6), (144, 35), (145, 16), (146, 10), (147, 8), (148, 6), (149, 28), (150, 15), (151, 10), (152, 8), (153, 129), (154, 24), (155, 14), (156, 10), (157, 7), (158, 66), (159, 21), (160, 13), (161, 9)]
private lemma ksB_37m_sm4_sort : strictSorted (ksB_37m_sm4.map Prod.fst) = true := by decide
private lemma ksB_37m_sm4_ok : ksB_37m_sm4.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 37 false kb.2 kb.1) = true := by decide

private def chk_37m_sm4 (j : ℕ) : Bool := checkDRChunk 37 false mac_37m ksB_37m_sm4 16 5 (j * 2 ^ 5)
private lemma dr_37m_sm4_c_0 : allTree chk_37m_sm4 0 0 = true := by decide
private lemma dr_37m_sm4_c_1 : allTree chk_37m_sm4 0 1 = true := by decide
private lemma dr_37m_sm4_c_2 : allTree chk_37m_sm4 0 2 = true := by decide
private lemma dr_37m_sm4_emp_d0_3 : allTree chk_37m_sm4 0 3 = true := by decide
private lemma dr_37m_sm4_chunks_ok : allTree chk_37m_sm4 2 0 = true := by
  have n_d1_0 : allTree chk_37m_sm4 1 0 = true := allTree_succ_intro dr_37m_sm4_c_0 dr_37m_sm4_c_1
  have n_d1_2 : allTree chk_37m_sm4 1 2 = true := allTree_succ_intro dr_37m_sm4_c_2 dr_37m_sm4_emp_d0_3
  have n_d2_0 : allTree chk_37m_sm4 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0

private def ksB_37m_sm5 : List (ℕ × ℕ) := [(162, 7), (163, 46), (164, 19), (165, 12), (166, 9), (167, 7), (168, 35), (169, 17), (170, 11), (171, 9), (172, 259), (173, 29), (174, 16), (175, 11), (176, 8), (177, 95), (178, 25), (179, 15), (180, 11), (181, 8), (182, 59), (183, 22), (184, 14), (185, 10), (186, 8), (187, 44), (188, 20), (189, 13), (190, 10), (192, 35), (193, 18), (194, 12)]
private lemma ksB_37m_sm5_sort : strictSorted (ksB_37m_sm5.map Prod.fst) = true := by decide
private lemma ksB_37m_sm5_ok : ksB_37m_sm5.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 37 false kb.2 kb.1) = true := by decide

private def chk_37m_sm5 (j : ℕ) : Bool := checkDRChunk 37 false mac_37m ksB_37m_sm5 16 5 (j * 2 ^ 5)
private lemma dr_37m_sm5_c_0 : allTree chk_37m_sm5 0 0 = true := by decide
private lemma dr_37m_sm5_c_1 : allTree chk_37m_sm5 0 1 = true := by decide
private lemma dr_37m_sm5_c_2 : allTree chk_37m_sm5 0 2 = true := by decide
private lemma dr_37m_sm5_c_3 : allTree chk_37m_sm5 0 3 = true := by decide
private lemma dr_37m_sm5_c_4 : allTree chk_37m_sm5 0 4 = true := by decide
private lemma dr_37m_sm5_emp_d0_5 : allTree chk_37m_sm5 0 5 = true := by decide
private lemma dr_37m_sm5_emp_d1_6 : allTree chk_37m_sm5 1 6 = true := by decide
private lemma dr_37m_sm5_chunks_ok : allTree chk_37m_sm5 3 0 = true := by
  have n_d1_0 : allTree chk_37m_sm5 1 0 = true := allTree_succ_intro dr_37m_sm5_c_0 dr_37m_sm5_c_1
  have n_d1_2 : allTree chk_37m_sm5 1 2 = true := allTree_succ_intro dr_37m_sm5_c_2 dr_37m_sm5_c_3
  have n_d2_0 : allTree chk_37m_sm5 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_37m_sm5 1 4 = true := allTree_succ_intro dr_37m_sm5_c_4 dr_37m_sm5_emp_d0_5
  have n_d2_4 : allTree chk_37m_sm5 2 4 = true := allTree_succ_intro n_d1_4 dr_37m_sm5_emp_d1_6
  have n_d3_0 : allTree chk_37m_sm5 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  exact n_d3_0

private def ksB_37m_sm6 : List (ℕ × ℕ) := [(195, 10), (196, 145), (197, 30), (198, 17), (199, 12), (200, 9), (201, 79), (202, 26), (203, 16), (204, 11), (205, 9), (206, 55), (207, 23), (208, 15), (209, 11), (210, 9), (211, 43), (212, 21), (213, 14), (214, 11), (215, 259), (216, 35), (217, 19), (218, 13), (219, 10), (220, 108), (221, 30), (222, 18), (223, 13), (224, 10), (225, 70), (226, 27)]
private lemma ksB_37m_sm6_sort : strictSorted (ksB_37m_sm6.map Prod.fst) = true := by decide
private lemma ksB_37m_sm6_ok : ksB_37m_sm6.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 37 false kb.2 kb.1) = true := by decide

private def chk_37m_sm6 (j : ℕ) : Bool := checkDRChunk 37 false mac_37m ksB_37m_sm6 16 5 (j * 2 ^ 5)
private lemma dr_37m_sm6_c_0 : allTree chk_37m_sm6 0 0 = true := by decide
private lemma dr_37m_sm6_c_1 : allTree chk_37m_sm6 0 1 = true := by decide
private lemma dr_37m_sm6_c_2 : allTree chk_37m_sm6 0 2 = true := by decide
private lemma dr_37m_sm6_c_3 : allTree chk_37m_sm6 0 3 = true := by decide
private lemma dr_37m_sm6_c_4 : allTree chk_37m_sm6 0 4 = true := by decide
private lemma dr_37m_sm6_emp_d0_5 : allTree chk_37m_sm6 0 5 = true := by decide
private lemma dr_37m_sm6_emp_d1_6 : allTree chk_37m_sm6 1 6 = true := by decide
private lemma dr_37m_sm6_chunks_ok : allTree chk_37m_sm6 3 0 = true := by
  have n_d1_0 : allTree chk_37m_sm6 1 0 = true := allTree_succ_intro dr_37m_sm6_c_0 dr_37m_sm6_c_1
  have n_d1_2 : allTree chk_37m_sm6 1 2 = true := allTree_succ_intro dr_37m_sm6_c_2 dr_37m_sm6_c_3
  have n_d2_0 : allTree chk_37m_sm6 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_37m_sm6 1 4 = true := allTree_succ_intro dr_37m_sm6_c_4 dr_37m_sm6_emp_d0_5
  have n_d2_4 : allTree chk_37m_sm6 2 4 = true := allTree_succ_intro n_d1_4 dr_37m_sm6_emp_d1_6
  have n_d3_0 : allTree chk_37m_sm6 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  exact n_d3_0

private def ksB_37m_sm7 : List (ℕ × ℕ) := [(227, 17), (228, 12), (229, 10), (230, 52), (231, 24), (232, 16), (233, 12), (235, 42), (236, 22), (237, 15), (238, 11), (239, 158), (240, 35), (241, 20), (242, 14), (243, 11), (244, 90), (245, 31), (246, 19), (247, 14), (248, 11), (249, 64), (250, 27)]
private lemma ksB_37m_sm7_sort : strictSorted (ksB_37m_sm7.map Prod.fst) = true := by decide
private lemma ksB_37m_sm7_ok : ksB_37m_sm7.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 37 false kb.2 kb.1) = true := by decide

private def chk_37m_sm7 (j : ℕ) : Bool := checkDRChunk 37 false mac_37m ksB_37m_sm7 16 5 (j * 2 ^ 5)
private lemma dr_37m_sm7_c_0 : allTree chk_37m_sm7 0 0 = true := by decide
private lemma dr_37m_sm7_c_1 : allTree chk_37m_sm7 0 1 = true := by decide
private lemma dr_37m_sm7_c_2 : allTree chk_37m_sm7 0 2 = true := by decide
private lemma dr_37m_sm7_emp_d0_3 : allTree chk_37m_sm7 0 3 = true := by decide
private lemma dr_37m_sm7_chunks_ok : allTree chk_37m_sm7 2 0 = true := by
  have n_d1_0 : allTree chk_37m_sm7 1 0 = true := allTree_succ_intro dr_37m_sm7_c_0 dr_37m_sm7_c_1
  have n_d1_2 : allTree chk_37m_sm7 1 2 = true := allTree_succ_intro dr_37m_sm7_c_2 dr_37m_sm7_emp_d0_3
  have n_d2_0 : allTree chk_37m_sm7 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0
private def cov_37m_fn : ℕ → Bool := checkKsCover 2 250 [ksB_37m_big, ksB_37m_sm0, ksB_37m_sm1, ksB_37m_sm2, ksB_37m_sm3, ksB_37m_sm4, ksB_37m_sm5, ksB_37m_sm6, ksB_37m_sm7]
private lemma cov_37m_c0 : allTree cov_37m_fn 6 0 = true := by decide
private lemma cov_37m_c1 : allTree cov_37m_fn 6 64 = true := by decide
private lemma cov_37m_c2 : allTree cov_37m_fn 6 128 = true := by decide
private lemma cov_37m_c3 : allTree cov_37m_fn 6 192 = true := by decide
private lemma cov_37m_c4 : allTree cov_37m_fn 6 256 = true := by decide
private lemma cov_37m_c5 : allTree cov_37m_fn 6 320 = true := by decide
private lemma cov_37m_c6 : allTree cov_37m_fn 6 384 = true := by decide
private lemma cov_37m_c7 : allTree cov_37m_fn 6 448 = true := by decide

private lemma cov_37m_ok : allTree cov_37m_fn 9 0 = true := by
  have g0 := allTree_succ_intro cov_37m_c0 cov_37m_c1
  have g1 := allTree_succ_intro cov_37m_c2 cov_37m_c3
  have g2 := allTree_succ_intro cov_37m_c4 cov_37m_c5
  have g3 := allTree_succ_intro cov_37m_c6 cov_37m_c7
  exact allTree_succ_intro (allTree_succ_intro g0 g1) (allTree_succ_intro g2 g3)


private lemma dr_37m_range_empty :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 37 (-1) k → False := by
  intro k hk_lo hk_hi c
  obtain ⟨L, hL_mem, ⟨k', B⟩, hkb_mem, hfst⟩ :=
    checkKsCover_mem (sublists := [ksB_37m_big, ksB_37m_sm0, ksB_37m_sm1, ksB_37m_sm2, ksB_37m_sm3, ksB_37m_sm4, ksB_37m_sm5, ksB_37m_sm6, ksB_37m_sm7]) cov_37m_ok hk_lo hk_hi (by omega)
  dsimp at hfst; subst hfst
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL_mem
  rcases hL_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkDRList_sound (a := 37) (k_hi := 250) (dOdd := 5) (dChunks := 5)
      (b := (-1)) (macT := mac_37m) (ksB := ksB_37m_big) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_37m check_mac_37m ksB_37m_big_sort ksB_37m_big_ok dr_37m_big_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 37) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := (-1)) (macT := mac_37m) (ksB := ksB_37m_sm0) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_37m check_mac_37m ksB_37m_sm0_sort ksB_37m_sm0_ok dr_37m_sm0_ok hkb_mem c
  · exact checkDRList_sound (a := 37) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := (-1)) (macT := mac_37m) (ksB := ksB_37m_sm1) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_37m check_mac_37m ksB_37m_sm1_sort ksB_37m_sm1_ok dr_37m_sm1_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 37) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := (-1)) (macT := mac_37m) (ksB := ksB_37m_sm2) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_37m check_mac_37m ksB_37m_sm2_sort ksB_37m_sm2_ok dr_37m_sm2_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 37) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := (-1)) (macT := mac_37m) (ksB := ksB_37m_sm3) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_37m check_mac_37m ksB_37m_sm3_sort ksB_37m_sm3_ok dr_37m_sm3_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 37) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := (-1)) (macT := mac_37m) (ksB := ksB_37m_sm4) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_37m check_mac_37m ksB_37m_sm4_sort ksB_37m_sm4_ok dr_37m_sm4_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 37) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := (-1)) (macT := mac_37m) (ksB := ksB_37m_sm5) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_37m check_mac_37m ksB_37m_sm5_sort ksB_37m_sm5_ok dr_37m_sm5_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 37) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := (-1)) (macT := mac_37m) (ksB := ksB_37m_sm6) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_37m check_mac_37m ksB_37m_sm6_sort ksB_37m_sm6_ok dr_37m_sm6_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 37) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := (-1)) (macT := mac_37m) (ksB := ksB_37m_sm7) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_37m check_mac_37m ksB_37m_sm7_sort ksB_37m_sm7_ok dr_37m_sm7_chunks_ok hkb_mem c

private def mac_39p (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) ((2, 12168, 49)) ((5, 360896796, 4267361))) (cond (Nat.ble r 6) ((3, 237276, 4661)) ((3, 118638, 3257)))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) ((3, 118638, 4193)) ((3, 474552, 20441))) (cond (Nat.ble r 14) ((4, 9253764, 470945)) ((2, 48672, 2857))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) ((5, 180448398, 12004883)) ((6, 7037487522, 523056505))) (cond (Nat.ble r 22) ((4, 4626882, 380065)) ((4, 4626882, 416189)))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) ((3, 118638, 11603)) ((3, 949104, 100201))) (cond (Nat.ble r 30) ((4, 9253764, 1049305)) ((4, 18507528, 2243105)))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) ((2, 6084, 785)) ((3, 1898208, 259721))) (cond (Nat.ble r 38) ((1, 2496, 361)) ((3, 237276, 36173)))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) ((1, 156, 25)) ((2, 97344, 16361))) (cond (Nat.ble r 46) ((4, 4626882, 813833)) ((4, 9253764, 1699913))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) ((3, 237276, 45445)) ((5, 180448398, 35967755))) (cond (Nat.ble r 54) ((3, 118638, 24575)) ((4, 4626882, 994549)))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) ((3, 237276, 52865)) ((4, 18507528, 4267361))) (cond (Nat.ble r 62) ((6, 7037487522, 1677682403)) ((4, 9253764, 2278273))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) ((4, 4626882, 1175363)) ((4, 18507528, 4845721))) (cond (Nat.ble r 70) ((2, 12168, 3281)) ((1, 4992, 1385)))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) ((1, 312, 89)) ((4, 9253764, 2712041))) (cond (Nat.ble r 78) ((4, 4626882, 1392193)) ((4, 4626882, 1428317))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) ((3, 474552, 150209)) ((7, 274462013358, 89014707035))) (cond (Nat.ble r 86) ((5, 180448398, 59934635)) ((3, 118638, 40331)))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) ((1, 624, 217)) ((4, 9253764, 3290401))) (cond (Nat.ble r 94) ((4, 4626882, 1681373)) ((6, 7037487522, 2612312567)))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) ((2, 3042, 1153)) ((4, 9253764, 3579581))) (cond (Nat.ble r 102) ((2, 6084, 2401)) ((2, 12168, 4897)))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) ((0, 256, 105)) ((4, 4626882, 1934381))) (cond (Nat.ble r 110) ((3, 118638, 50527)) ((4, 4626882, 2006677))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) ((2, 24336, 10745)) ((5, 360896796, 162159709))) (cond (Nat.ble r 118) ((3, 237276, 108469)) ((5, 180448398, 83899511)))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) ((2, 12168, 5753)) ((6, 7037487522, 3382035911))) (cond (Nat.ble r 126) ((5, 180448398, 88129597)) ((4, 4626882, 2295857)))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) ((3, 118638, 59797)) ((6, 7037487522, 3601957301))) (cond (Nat.ble r 134) ((4, 4626882, 2404331)) ((2, 6084, 3209)))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) ((2, 6084, 3257)) ((4, 4626882, 2512741))) (cond (Nat.ble r 142) ((5, 180448398, 99407627)) ((3, 118638, 66283))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) ((4, 9253764, 5242517)) ((5, 721793592, 414543617))) (cond (Nat.ble r 150) ((3, 474552, 276257)) ((3, 237276, 139981)))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) ((2, 6084, 3637)) ((4, 4626882, 2801921))) (cond (Nat.ble r 158) ((5, 180448398, 110685647)) ((5, 180448398, 112094473)))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) ((3, 118638, 74627)) ((4, 4626882, 2946511))) (cond (Nat.ble r 166) ((2, 3042, 1961)) ((4, 4626882, 3018815)))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) ((2, 3042, 2009)) ((3, 118638, 79259))) (cond (Nat.ble r 174) ((3, 237276, 160373)) ((5, 180448398, 123372503))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) ((4, 4626882, 3199619)) ((4, 37015056, 25885529))) (cond (Nat.ble r 182) ((2, 24336, 17209)) ((3, 474552, 339281)))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) ((4, 4626882, 3344309)) ((5, 180448398, 131830969))) (cond (Nat.ble r 190) ((5, 360896796, 266483393)) ((5, 180448398, 134650523))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) ((3, 237276, 178913)) ((5, 180448398, 137469979))) (cond (Nat.ble r 198) ((3, 118638, 91309)) ((2, 3042, 2365)))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) ((2, 3042, 2389)) ((5, 180448398, 143108999))) (cond (Nat.ble r 206) ((3, 474552, 380065)) ((3, 237276, 191885))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) ((4, 4626882, 3777979)) ((6, 14074975044, 11602344293))) (cond (Nat.ble r 214) ((4, 9253764, 7700453)) ((2, 24336, 20441)))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) ((2, 3042, 2579)) ((5, 180448398, 154387019))) (cond (Nat.ble r 222) ((3, 949104, 819449)) ((5, 360896796, 314413145)))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) ((1, 1248, 1097)) ((5, 180448398, 160026029))) (cond (Nat.ble r 230) ((3, 118638, 106139)) ((3, 118638, 107065)))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) ((1, 78, 71)) ((3, 237276, 217837))) (cond (Nat.ble r 238) ((2, 48672, 45065)) ((3, 474552, 443089))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) ((3, 118638, 111701)) ((6, 7037487522, 6680858087))) (cond (Nat.ble r 246) ((4, 4626882, 4428587)) ((4, 9253764, 8929421)))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) ((3, 118638, 115411)) ((5, 360896796, 353886137))) (cond (Nat.ble r 254) ((4, 18507528, 18292697)) ((3, 949104, 945497))))))))
private lemma check_mac_39p : checkMacTable 39 true mac_39p = true := by decide
private lemma hpow_39p : fastPowR 39 10 250 < (((2 ^ 256) ^ 2) ^ 2) ^ 2 := by decide


private def ksB_39p_sm0 : List (ℕ × ℕ) := [(2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 119), (8, 1), (9, 1), (10, 3), (11, 1), (12, 1), (13, 2), (14, 119), (15, 1), (16, 2), (17, 5), (18, 1), (19, 2), (20, 3), (21, 119), (22, 2), (23, 2), (24, 6), (25, 2), (26, 2), (27, 4), (28, 119), (29, 2), (30, 3), (31, 8), (32, 2), (33, 3)]
private lemma ksB_39p_sm0_sort : strictSorted (ksB_39p_sm0.map Prod.fst) = true := by decide
private lemma ksB_39p_sm0_ok : ksB_39p_sm0.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 1 * 2 ^ 5)) &&
    checkBmin2048 39 true kb.2 kb.1) = true := by decide

private def chk_39p_sm0 (j : ℕ) : Bool := checkDRChunk 39 true mac_39p ksB_39p_sm0 16 5 (j * 2 ^ 5)
private lemma dr_39p_sm0_c_0 : allTree chk_39p_sm0 0 0 = true := by decide
private lemma dr_39p_sm0_c_1 : allTree chk_39p_sm0 0 1 = true := by decide
private lemma dr_39p_sm0_chunks_ok : allTree chk_39p_sm0 1 0 = true := by
  have n_d1_0 : allTree chk_39p_sm0 1 0 = true := allTree_succ_intro dr_39p_sm0_c_0 dr_39p_sm0_c_1
  exact n_d1_0

private def ksB_39p_sm1 : List (ℕ × ℕ) := [(34, 5), (35, 119), (36, 2), (37, 4), (38, 10), (39, 2), (40, 3), (41, 6), (42, 119), (43, 3), (44, 4), (45, 11), (46, 2), (47, 3), (48, 6), (49, 119), (50, 3), (51, 5), (52, 13), (53, 3), (54, 4), (55, 7), (56, 119), (57, 3), (58, 5), (59, 14), (60, 3), (61, 4), (62, 8), (63, 119), (64, 4), (65, 6)]
private lemma ksB_39p_sm1_sort : strictSorted (ksB_39p_sm1.map Prod.fst) = true := by decide
private lemma ksB_39p_sm1_ok : ksB_39p_sm1.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 1 * 2 ^ 5)) &&
    checkBmin2048 39 true kb.2 kb.1) = true := by decide

private def chk_39p_sm1 (j : ℕ) : Bool := checkDRChunk 39 true mac_39p ksB_39p_sm1 16 5 (j * 2 ^ 5)
private lemma dr_39p_sm1_c_0 : allTree chk_39p_sm1 0 0 = true := by decide
private lemma dr_39p_sm1_c_1 : allTree chk_39p_sm1 0 1 = true := by decide
private lemma dr_39p_sm1_chunks_ok : allTree chk_39p_sm1 1 0 = true := by
  have n_d1_0 : allTree chk_39p_sm1 1 0 = true := allTree_succ_intro dr_39p_sm1_c_0 dr_39p_sm1_c_1
  exact n_d1_0

private def ksB_39p_sm2 : List (ℕ × ℕ) := [(66, 15), (67, 3), (68, 5), (69, 9), (70, 119), (71, 4), (72, 6), (73, 17), (74, 4), (75, 5), (76, 10), (77, 119), (78, 4), (79, 7), (80, 18), (81, 4), (82, 6), (83, 10), (84, 119), (85, 5), (86, 7), (87, 19), (88, 4), (89, 6), (90, 11), (91, 119), (92, 5), (93, 8), (94, 21), (95, 4), (96, 6), (97, 12)]
private lemma ksB_39p_sm2_sort : strictSorted (ksB_39p_sm2.map Prod.fst) = true := by decide
private lemma ksB_39p_sm2_ok : ksB_39p_sm2.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 1 * 2 ^ 5)) &&
    checkBmin2048 39 true kb.2 kb.1) = true := by decide

private def chk_39p_sm2 (j : ℕ) : Bool := checkDRChunk 39 true mac_39p ksB_39p_sm2 16 5 (j * 2 ^ 5)
private lemma dr_39p_sm2_c_0 : allTree chk_39p_sm2 0 0 = true := by decide
private lemma dr_39p_sm2_c_1 : allTree chk_39p_sm2 0 1 = true := by decide
private lemma dr_39p_sm2_chunks_ok : allTree chk_39p_sm2 1 0 = true := by
  have n_d1_0 : allTree chk_39p_sm2 1 0 = true := allTree_succ_intro dr_39p_sm2_c_0 dr_39p_sm2_c_1
  exact n_d1_0

private def ksB_39p_sm3 : List (ℕ × ℕ) := [(98, 119), (99, 5), (100, 9), (101, 22), (102, 5), (103, 7), (104, 13), (105, 119), (106, 6), (107, 9), (108, 23), (109, 5), (110, 7), (111, 13), (112, 119), (113, 6), (114, 10), (115, 24), (116, 5), (117, 8), (118, 14), (119, 119), (120, 6), (121, 10), (122, 25), (123, 6), (124, 8), (125, 15), (126, 119), (127, 7), (128, 11), (129, 27)]
private lemma ksB_39p_sm3_sort : strictSorted (ksB_39p_sm3.map Prod.fst) = true := by decide
private lemma ksB_39p_sm3_ok : ksB_39p_sm3.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 1 * 2 ^ 5)) &&
    checkBmin2048 39 true kb.2 kb.1) = true := by decide

private def chk_39p_sm3 (j : ℕ) : Bool := checkDRChunk 39 true mac_39p ksB_39p_sm3 16 5 (j * 2 ^ 5)
private lemma dr_39p_sm3_c_0 : allTree chk_39p_sm3 0 0 = true := by decide
private lemma dr_39p_sm3_c_1 : allTree chk_39p_sm3 0 1 = true := by decide
private lemma dr_39p_sm3_chunks_ok : allTree chk_39p_sm3 1 0 = true := by
  have n_d1_0 : allTree chk_39p_sm3 1 0 = true := allTree_succ_intro dr_39p_sm3_c_0 dr_39p_sm3_c_1
  exact n_d1_0

private def ksB_39p_sm4 : List (ℕ × ℕ) := [(130, 6), (131, 8), (132, 15), (133, 119), (134, 7), (135, 11), (136, 28), (137, 6), (138, 9), (139, 16), (140, 119), (141, 7), (142, 12), (143, 29), (144, 6), (145, 9), (146, 17), (147, 119), (148, 8), (149, 12), (150, 30), (151, 7), (152, 10), (153, 17), (154, 119), (155, 8), (156, 13), (157, 31), (158, 7), (159, 10), (160, 18), (161, 119)]
private lemma ksB_39p_sm4_sort : strictSorted (ksB_39p_sm4.map Prod.fst) = true := by decide
private lemma ksB_39p_sm4_ok : ksB_39p_sm4.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 1 * 2 ^ 5)) &&
    checkBmin2048 39 true kb.2 kb.1) = true := by decide

private def chk_39p_sm4 (j : ℕ) : Bool := checkDRChunk 39 true mac_39p ksB_39p_sm4 16 5 (j * 2 ^ 5)
private lemma dr_39p_sm4_c_0 : allTree chk_39p_sm4 0 0 = true := by decide
private lemma dr_39p_sm4_c_1 : allTree chk_39p_sm4 0 1 = true := by decide
private lemma dr_39p_sm4_chunks_ok : allTree chk_39p_sm4 1 0 = true := by
  have n_d1_0 : allTree chk_39p_sm4 1 0 = true := allTree_succ_intro dr_39p_sm4_c_0 dr_39p_sm4_c_1
  exact n_d1_0

private def ksB_39p_sm5 : List (ℕ × ℕ) := [(162, 8), (163, 13), (164, 32), (165, 7), (166, 10), (167, 19), (168, 119), (169, 9), (170, 14), (171, 33), (172, 7), (173, 11), (174, 19), (175, 119), (176, 9), (177, 14), (178, 34), (179, 8), (180, 11), (181, 20), (182, 119), (183, 9), (184, 14), (185, 35), (186, 8), (187, 11), (188, 21), (189, 119), (190, 10), (191, 15), (192, 36), (193, 8)]
private lemma ksB_39p_sm5_sort : strictSorted (ksB_39p_sm5.map Prod.fst) = true := by decide
private lemma ksB_39p_sm5_ok : ksB_39p_sm5.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 1 * 2 ^ 5)) &&
    checkBmin2048 39 true kb.2 kb.1) = true := by decide

private def chk_39p_sm5 (j : ℕ) : Bool := checkDRChunk 39 true mac_39p ksB_39p_sm5 16 5 (j * 2 ^ 5)
private lemma dr_39p_sm5_c_0 : allTree chk_39p_sm5 0 0 = true := by decide
private lemma dr_39p_sm5_c_1 : allTree chk_39p_sm5 0 1 = true := by decide
private lemma dr_39p_sm5_chunks_ok : allTree chk_39p_sm5 1 0 = true := by
  have n_d1_0 : allTree chk_39p_sm5 1 0 = true := allTree_succ_intro dr_39p_sm5_c_0 dr_39p_sm5_c_1
  exact n_d1_0

private def ksB_39p_sm6 : List (ℕ × ℕ) := [(194, 12), (195, 21), (196, 119), (197, 10), (198, 15), (199, 36), (200, 9), (201, 12), (202, 22), (203, 119), (204, 10), (205, 16), (206, 37), (207, 9), (208, 13), (209, 23), (210, 119), (211, 10), (212, 16), (213, 38), (214, 9), (215, 13), (216, 23), (217, 119), (218, 11), (219, 17), (220, 39), (221, 9), (222, 13), (223, 24), (224, 119), (225, 11)]
private lemma ksB_39p_sm6_sort : strictSorted (ksB_39p_sm6.map Prod.fst) = true := by decide
private lemma ksB_39p_sm6_ok : ksB_39p_sm6.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 1 * 2 ^ 5)) &&
    checkBmin2048 39 true kb.2 kb.1) = true := by decide

private def chk_39p_sm6 (j : ℕ) : Bool := checkDRChunk 39 true mac_39p ksB_39p_sm6 16 5 (j * 2 ^ 5)
private lemma dr_39p_sm6_c_0 : allTree chk_39p_sm6 0 0 = true := by decide
private lemma dr_39p_sm6_c_1 : allTree chk_39p_sm6 0 1 = true := by decide
private lemma dr_39p_sm6_chunks_ok : allTree chk_39p_sm6 1 0 = true := by
  have n_d1_0 : allTree chk_39p_sm6 1 0 = true := allTree_succ_intro dr_39p_sm6_c_0 dr_39p_sm6_c_1
  exact n_d1_0

private def ksB_39p_sm7 : List (ℕ × ℕ) := [(226, 17), (227, 40), (228, 10), (229, 14), (230, 24), (231, 119), (232, 11), (233, 18), (234, 41), (235, 10), (236, 14), (237, 25), (238, 119), (239, 12), (240, 18), (241, 41), (242, 10), (243, 14), (244, 25), (245, 119), (246, 12), (247, 19), (248, 42), (249, 10), (250, 15)]
private lemma ksB_39p_sm7_sort : strictSorted (ksB_39p_sm7.map Prod.fst) = true := by decide
private lemma ksB_39p_sm7_ok : ksB_39p_sm7.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 1 * 2 ^ 5)) &&
    checkBmin2048 39 true kb.2 kb.1) = true := by decide

private def chk_39p_sm7 (j : ℕ) : Bool := checkDRChunk 39 true mac_39p ksB_39p_sm7 16 5 (j * 2 ^ 5)
private lemma dr_39p_sm7_c_0 : allTree chk_39p_sm7 0 0 = true := by decide
private lemma dr_39p_sm7_c_1 : allTree chk_39p_sm7 0 1 = true := by decide
private lemma dr_39p_sm7_chunks_ok : allTree chk_39p_sm7 1 0 = true := by
  have n_d1_0 : allTree chk_39p_sm7 1 0 = true := allTree_succ_intro dr_39p_sm7_c_0 dr_39p_sm7_c_1
  exact n_d1_0
private def cov_39p_fn : ℕ → Bool := checkKsCover 2 250 [ksB_39p_sm0, ksB_39p_sm1, ksB_39p_sm2, ksB_39p_sm3, ksB_39p_sm4, ksB_39p_sm5, ksB_39p_sm6, ksB_39p_sm7]
private lemma cov_39p_c0 : allTree cov_39p_fn 6 0 = true := by decide
private lemma cov_39p_c1 : allTree cov_39p_fn 6 64 = true := by decide
private lemma cov_39p_c2 : allTree cov_39p_fn 6 128 = true := by decide
private lemma cov_39p_c3 : allTree cov_39p_fn 6 192 = true := by decide
private lemma cov_39p_c4 : allTree cov_39p_fn 6 256 = true := by decide
private lemma cov_39p_c5 : allTree cov_39p_fn 6 320 = true := by decide
private lemma cov_39p_c6 : allTree cov_39p_fn 6 384 = true := by decide
private lemma cov_39p_c7 : allTree cov_39p_fn 6 448 = true := by decide

private lemma cov_39p_ok : allTree cov_39p_fn 9 0 = true := by
  have g0 := allTree_succ_intro cov_39p_c0 cov_39p_c1
  have g1 := allTree_succ_intro cov_39p_c2 cov_39p_c3
  have g2 := allTree_succ_intro cov_39p_c4 cov_39p_c5
  have g3 := allTree_succ_intro cov_39p_c6 cov_39p_c7
  exact allTree_succ_intro (allTree_succ_intro g0 g1) (allTree_succ_intro g2 g3)


private lemma dr_39p_range_empty :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 39 1 k → False := by
  intro k hk_lo hk_hi c
  obtain ⟨L, hL_mem, ⟨k', B⟩, hkb_mem, hfst⟩ :=
    checkKsCover_mem (sublists := [ksB_39p_sm0, ksB_39p_sm1, ksB_39p_sm2, ksB_39p_sm3, ksB_39p_sm4, ksB_39p_sm5, ksB_39p_sm6, ksB_39p_sm7]) cov_39p_ok hk_lo hk_hi (by omega)
  dsimp at hfst; subst hfst
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL_mem
  rcases hL_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkDRList_sound (a := 39) (k_hi := 250) (dOdd := 5) (dChunks := 1)
      (b := 1) (macT := mac_39p) (ksB := ksB_39p_sm0) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_39p check_mac_39p ksB_39p_sm0_sort ksB_39p_sm0_ok dr_39p_sm0_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 39) (k_hi := 250) (dOdd := 5) (dChunks := 1)
      (b := 1) (macT := mac_39p) (ksB := ksB_39p_sm1) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_39p check_mac_39p ksB_39p_sm1_sort ksB_39p_sm1_ok dr_39p_sm1_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 39) (k_hi := 250) (dOdd := 5) (dChunks := 1)
      (b := 1) (macT := mac_39p) (ksB := ksB_39p_sm2) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_39p check_mac_39p ksB_39p_sm2_sort ksB_39p_sm2_ok dr_39p_sm2_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 39) (k_hi := 250) (dOdd := 5) (dChunks := 1)
      (b := 1) (macT := mac_39p) (ksB := ksB_39p_sm3) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_39p check_mac_39p ksB_39p_sm3_sort ksB_39p_sm3_ok dr_39p_sm3_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 39) (k_hi := 250) (dOdd := 5) (dChunks := 1)
      (b := 1) (macT := mac_39p) (ksB := ksB_39p_sm4) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_39p check_mac_39p ksB_39p_sm4_sort ksB_39p_sm4_ok dr_39p_sm4_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 39) (k_hi := 250) (dOdd := 5) (dChunks := 1)
      (b := 1) (macT := mac_39p) (ksB := ksB_39p_sm5) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_39p check_mac_39p ksB_39p_sm5_sort ksB_39p_sm5_ok dr_39p_sm5_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 39) (k_hi := 250) (dOdd := 5) (dChunks := 1)
      (b := 1) (macT := mac_39p) (ksB := ksB_39p_sm6) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_39p check_mac_39p ksB_39p_sm6_sort ksB_39p_sm6_ok dr_39p_sm6_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 39) (k_hi := 250) (dOdd := 5) (dChunks := 1)
      (b := 1) (macT := mac_39p) (ksB := ksB_39p_sm7) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_39p check_mac_39p ksB_39p_sm7_sort ksB_39p_sm7_ok dr_39p_sm7_chunks_ok hkb_mem c

private def mac_39m (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) ((3, 949104, 3607)) ((4, 18507528, 214831))) (cond (Nat.ble r 6) ((5, 360896796, 7010659)) ((3, 118638, 3227)))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) ((4, 9253764, 324343)) ((4, 4626882, 198295))) (cond (Nat.ble r 14) ((6, 7037487522, 356629435)) ((3, 118638, 6937))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) ((3, 474552, 31463)) ((2, 48672, 3607))) (cond (Nat.ble r 22) ((3, 237276, 19439)) ((1, 78, 7)))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) ((3, 118638, 11573)) ((3, 118638, 12499))) (cond (Nat.ble r 30) ((5, 180448398, 20422369)) ((1, 1248, 151)))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) ((5, 360896796, 46483651)) ((3, 949104, 129655))) (cond (Nat.ble r 38) ((5, 180448398, 26061379)) ((2, 3042, 463)))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) ((2, 24336, 3895)) ((4, 9253764, 1553311))) (cond (Nat.ble r 46) ((6, 14074975044, 2472630751)) ((4, 4626882, 848903))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) ((3, 237276, 45391)) ((3, 474552, 94487))) (cond (Nat.ble r 54) ((5, 180448398, 37339399)) ((2, 3042, 653)))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) ((2, 3042, 677)) ((3, 118638, 27329))) (cond (Nat.ble r 62) ((5, 180448398, 42978419)) ((3, 237276, 58363))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) ((5, 180448398, 45797875)) ((5, 360896796, 94413403))) (cond (Nat.ble r 70) ((5, 180448398, 48617429)) ((4, 4626882, 1282573)))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) ((3, 474552, 135271)) ((2, 24336, 7127))) (cond (Nat.ble r 78) ((4, 37015056, 11129527)) ((4, 4626882, 1427263))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) ((5, 180448398, 57075895)) ((3, 237276, 76903))) (cond (Nat.ble r 86) ((3, 118638, 39379)) ((2, 3042, 1033)))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) ((4, 4626882, 1608067)) ((2, 3042, 1081))) (cond (Nat.ble r 94) ((4, 4626882, 1680371)) ((3, 118638, 44011)))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) ((5, 180448398, 68353925)) ((5, 180448398, 69762751))) (cond (Nat.ble r 102) ((4, 4626882, 1824961)) ((2, 6084, 2447)))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) ((3, 237276, 97295)) ((3, 474552, 198295))) (cond (Nat.ble r 110) ((5, 721793592, 307249975)) ((4, 9253764, 4011247))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) ((3, 118638, 52355)) ((5, 180448398, 81040771))) (cond (Nat.ble r 118) ((4, 4626882, 2114141)) ((2, 6084, 2827)))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) ((2, 6084, 2875)) ((4, 4626882, 2222551))) (cond (Nat.ble r 126) ((6, 7037487522, 3435530221)) ((3, 118638, 58841)))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) ((4, 4626882, 2331025)) ((5, 180448398, 92318801))) (cond (Nat.ble r 134) ((6, 7037487522, 3655451611)) ((2, 12168, 6415)))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) ((5, 180448398, 96548887)) ((3, 237276, 128807))) (cond (Nat.ble r 142) ((5, 360896796, 198737087)) ((2, 24336, 13591))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) ((4, 4626882, 2620205)) ((3, 118638, 68111))) (cond (Nat.ble r 150) ((4, 4626882, 2692501)) ((0, 256, 151)))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) ((2, 12168, 7271)) ((2, 6084, 3683))) (cond (Nat.ble r 158) ((4, 9253764, 5674183)) ((2, 3042, 1889)))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) ((6, 7037487522, 4425174955)) ((4, 4626882, 2945509))) (cond (Nat.ble r 166) ((4, 9253764, 5963363)) ((1, 624, 407)))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) ((3, 118638, 78307)) ((5, 180448398, 120513763))) (cond (Nat.ble r 174) ((7, 274462013358, 185447306323)) ((3, 474552, 324343))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) ((4, 4626882, 3198565)) ((4, 4626882, 3234689))) (cond (Nat.ble r 182) ((4, 9253764, 6541723)) ((1, 312, 223)))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) ((1, 4992, 3607)) ((2, 12168, 8887))) (cond (Nat.ble r 190) ((4, 18507528, 13661807)) ((4, 4626882, 3451519))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) ((4, 9253764, 6975491)) ((6, 7037487522, 5359805119))) (cond (Nat.ble r 198) ((4, 18507528, 14240167)) ((3, 237276, 184411)))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) ((4, 4626882, 3632333)) ((3, 118638, 94063))) (cond (Nat.ble r 206) ((5, 180448398, 144480643)) ((3, 237276, 191831))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) ((4, 9253764, 7553851)) ((4, 4626882, 3813049))) (cond (Nat.ble r 214) ((2, 97344, 80983)) ((1, 156, 131)))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) ((3, 237276, 201103)) ((1, 2496, 2135))) (cond (Nat.ble r 222) ((3, 1898208, 1638487)) ((2, 6084, 5299)))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) ((4, 18507528, 16264423)) ((4, 9253764, 8204459))) (cond (Nat.ble r 230) ((3, 949104, 848903)) ((3, 118638, 107035)))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) ((4, 4626882, 4210693)) ((4, 4626882, 4246817))) (cond (Nat.ble r 238) ((6, 7037487522, 6514431017)) ((5, 180448398, 168443515))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) ((2, 48672, 45815)) ((4, 9253764, 8782819))) (cond (Nat.ble r 246) ((3, 474552, 454111)) ((3, 118638, 114445)))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) ((3, 118638, 115381)) ((3, 237276, 232615))) (cond (Nat.ble r 254) ((5, 360896796, 356629435)) ((2, 12168, 12119))))))))
private lemma check_mac_39m : checkMacTable 39 false mac_39m = true := by decide
private lemma hpow_39m : fastPowR 39 10 250 < (((2 ^ 256) ^ 2) ^ 2) ^ 2 := by decide


private def ksB_39m_sm0 : List (ℕ × ℕ) := [(2, 1), (3, 1), (4, 2), (5, 1), (6, 1), (7, 1), (8, 2), (9, 1), (10, 1), (11, 3), (12, 2), (13, 1), (14, 1), (15, 2), (16, 2), (17, 1), (18, 5), (19, 2), (20, 2), (21, 1), (22, 3), (23, 2), (24, 2), (25, 7), (26, 3), (27, 2), (28, 2), (29, 4), (30, 2), (31, 2), (32, 9), (33, 3)]
private lemma ksB_39m_sm0_sort : strictSorted (ksB_39m_sm0.map Prod.fst) = true := by decide
private lemma ksB_39m_sm0_ok : ksB_39m_sm0.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 39 false kb.2 kb.1) = true := by decide

private def chk_39m_sm0 (j : ℕ) : Bool := checkDRChunk 39 false mac_39m ksB_39m_sm0 16 5 (j * 2 ^ 5)
private lemma dr_39m_sm0_ok : allTree chk_39m_sm0 0 0 = true := by decide

private def ksB_39m_sm1 : List (ℕ × ℕ) := [(34, 2), (35, 2), (36, 5), (37, 3), (38, 2), (39, 12), (40, 4), (41, 3), (42, 2), (43, 6), (44, 3), (45, 2), (46, 14), (47, 5), (48, 3), (49, 2), (50, 7), (51, 4), (52, 3), (53, 16), (54, 5), (55, 3), (56, 3), (57, 8), (58, 4), (59, 3), (60, 18), (61, 6), (62, 4), (63, 3), (64, 9), (65, 5)]
private lemma ksB_39m_sm1_sort : strictSorted (ksB_39m_sm1.map Prod.fst) = true := by decide
private lemma ksB_39m_sm1_ok : ksB_39m_sm1.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 39 false kb.2 kb.1) = true := by decide

private def chk_39m_sm1 (j : ℕ) : Bool := checkDRChunk 39 false mac_39m ksB_39m_sm1 16 5 (j * 2 ^ 5)
private lemma dr_39m_sm1_ok : allTree chk_39m_sm1 0 0 = true := by decide

private def ksB_39m_sm2 : List (ℕ × ℕ) := [(66, 3), (67, 21), (68, 7), (69, 4), (70, 3), (71, 10), (72, 5), (73, 4), (74, 23), (75, 7), (76, 5), (77, 3), (78, 12), (79, 6), (80, 4), (81, 26), (82, 8), (83, 5), (84, 4), (85, 13), (86, 6), (87, 4), (88, 29), (89, 9), (90, 5), (91, 4), (92, 14), (93, 7), (94, 5), (95, 32), (96, 9), (97, 6)]
private lemma ksB_39m_sm2_sort : strictSorted (ksB_39m_sm2.map Prod.fst) = true := by decide
private lemma ksB_39m_sm2_ok : ksB_39m_sm2.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 39 false kb.2 kb.1) = true := by decide

private def chk_39m_sm2 (j : ℕ) : Bool := checkDRChunk 39 false mac_39m ksB_39m_sm2 16 5 (j * 2 ^ 5)
private lemma dr_39m_sm2_ok : allTree chk_39m_sm2 0 0 = true := by decide

private def ksB_39m_sm3 : List (ℕ × ℕ) := [(98, 4), (99, 15), (100, 7), (101, 5), (102, 34), (103, 10), (104, 6), (105, 5), (106, 16), (107, 8), (108, 5), (109, 38), (110, 11), (111, 7), (112, 5), (113, 17), (114, 8), (115, 6), (116, 41), (117, 12), (118, 7), (119, 5), (120, 18), (121, 9), (122, 6), (123, 44), (124, 12), (125, 7), (126, 5), (127, 20), (128, 9), (129, 6)]
private lemma ksB_39m_sm3_sort : strictSorted (ksB_39m_sm3.map Prod.fst) = true := by decide
private lemma ksB_39m_sm3_ok : ksB_39m_sm3.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 39 false kb.2 kb.1) = true := by decide

private def chk_39m_sm3 (j : ℕ) : Bool := checkDRChunk 39 false mac_39m ksB_39m_sm3 16 5 (j * 2 ^ 5)
private lemma dr_39m_sm3_ok : allTree chk_39m_sm3 0 0 = true := by decide

private def ksB_39m_sm4 : List (ℕ × ℕ) := [(130, 48), (131, 13), (132, 8), (133, 6), (134, 21), (135, 10), (136, 7), (137, 51), (138, 14), (139, 8), (140, 6), (141, 22), (142, 10), (143, 7), (144, 55), (145, 15), (146, 9), (147, 6), (148, 23), (149, 11), (150, 7), (151, 59), (152, 15), (153, 9), (154, 6), (155, 25), (156, 12), (157, 8), (158, 63), (159, 16), (160, 9), (161, 7)]
private lemma ksB_39m_sm4_sort : strictSorted (ksB_39m_sm4.map Prod.fst) = true := by decide
private lemma ksB_39m_sm4_ok : ksB_39m_sm4.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 39 false kb.2 kb.1) = true := by decide

private def chk_39m_sm4 (j : ℕ) : Bool := checkDRChunk 39 false mac_39m ksB_39m_sm4 16 5 (j * 2 ^ 5)
private lemma dr_39m_sm4_ok : allTree chk_39m_sm4 0 0 = true := by decide

private def ksB_39m_sm5 : List (ℕ × ℕ) := [(162, 26), (163, 12), (164, 8), (165, 67), (166, 17), (167, 10), (168, 7), (169, 27), (170, 13), (171, 8), (172, 72), (173, 18), (174, 10), (175, 7), (176, 29), (177, 13), (178, 9), (179, 77), (180, 18), (181, 11), (182, 8), (183, 30), (184, 14), (185, 9), (186, 82), (187, 19), (188, 11), (189, 8), (190, 32), (191, 14), (192, 9), (193, 87)]
private lemma ksB_39m_sm5_sort : strictSorted (ksB_39m_sm5.map Prod.fst) = true := by decide
private lemma ksB_39m_sm5_ok : ksB_39m_sm5.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 1 * 2 ^ 5)) &&
    checkBmin2048 39 false kb.2 kb.1) = true := by decide

private def chk_39m_sm5 (j : ℕ) : Bool := checkDRChunk 39 false mac_39m ksB_39m_sm5 16 5 (j * 2 ^ 5)
private lemma dr_39m_sm5_c_0 : allTree chk_39m_sm5 0 0 = true := by decide
private lemma dr_39m_sm5_c_1 : allTree chk_39m_sm5 0 1 = true := by decide
private lemma dr_39m_sm5_chunks_ok : allTree chk_39m_sm5 1 0 = true := by
  have n_d1_0 : allTree chk_39m_sm5 1 0 = true := allTree_succ_intro dr_39m_sm5_c_0 dr_39m_sm5_c_1
  exact n_d1_0

private def ksB_39m_sm6 : List (ℕ × ℕ) := [(194, 20), (195, 12), (196, 8), (197, 33), (198, 15), (199, 10), (200, 92), (201, 21), (202, 12), (203, 9), (204, 34), (205, 15), (206, 10), (207, 98), (208, 22), (209, 12), (210, 9), (211, 36), (212, 16), (213, 10), (214, 105), (215, 23), (216, 13), (217, 9), (218, 38), (219, 17), (220, 11), (221, 111), (222, 23), (223, 13), (224, 9), (225, 39)]
private lemma ksB_39m_sm6_sort : strictSorted (ksB_39m_sm6.map Prod.fst) = true := by decide
private lemma ksB_39m_sm6_ok : ksB_39m_sm6.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 1 * 2 ^ 5)) &&
    checkBmin2048 39 false kb.2 kb.1) = true := by decide

private def chk_39m_sm6 (j : ℕ) : Bool := checkDRChunk 39 false mac_39m ksB_39m_sm6 16 5 (j * 2 ^ 5)
private lemma dr_39m_sm6_c_0 : allTree chk_39m_sm6 0 0 = true := by decide
private lemma dr_39m_sm6_c_1 : allTree chk_39m_sm6 0 1 = true := by decide
private lemma dr_39m_sm6_chunks_ok : allTree chk_39m_sm6 1 0 = true := by
  have n_d1_0 : allTree chk_39m_sm6 1 0 = true := allTree_succ_intro dr_39m_sm6_c_0 dr_39m_sm6_c_1
  exact n_d1_0

private def ksB_39m_sm7 : List (ℕ × ℕ) := [(226, 17), (227, 11), (228, 118), (229, 24), (230, 14), (231, 10), (232, 41), (233, 18), (234, 12), (235, 126), (236, 25), (237, 14), (238, 10), (239, 42), (240, 18), (241, 12), (242, 133), (243, 26), (244, 15), (245, 10), (246, 44), (247, 19), (248, 12), (249, 142), (250, 27)]
private lemma ksB_39m_sm7_sort : strictSorted (ksB_39m_sm7.map Prod.fst) = true := by decide
private lemma ksB_39m_sm7_ok : ksB_39m_sm7.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 39 false kb.2 kb.1) = true := by decide

private def chk_39m_sm7 (j : ℕ) : Bool := checkDRChunk 39 false mac_39m ksB_39m_sm7 16 5 (j * 2 ^ 5)
private lemma dr_39m_sm7_c_0 : allTree chk_39m_sm7 0 0 = true := by decide
private lemma dr_39m_sm7_c_1 : allTree chk_39m_sm7 0 1 = true := by decide
private lemma dr_39m_sm7_c_2 : allTree chk_39m_sm7 0 2 = true := by decide
private lemma dr_39m_sm7_emp_d0_3 : allTree chk_39m_sm7 0 3 = true := by decide
private lemma dr_39m_sm7_chunks_ok : allTree chk_39m_sm7 2 0 = true := by
  have n_d1_0 : allTree chk_39m_sm7 1 0 = true := allTree_succ_intro dr_39m_sm7_c_0 dr_39m_sm7_c_1
  have n_d1_2 : allTree chk_39m_sm7 1 2 = true := allTree_succ_intro dr_39m_sm7_c_2 dr_39m_sm7_emp_d0_3
  have n_d2_0 : allTree chk_39m_sm7 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0
private def cov_39m_fn : ℕ → Bool := checkKsCover 2 250 [ksB_39m_sm0, ksB_39m_sm1, ksB_39m_sm2, ksB_39m_sm3, ksB_39m_sm4, ksB_39m_sm5, ksB_39m_sm6, ksB_39m_sm7]
private lemma cov_39m_c0 : allTree cov_39m_fn 6 0 = true := by decide
private lemma cov_39m_c1 : allTree cov_39m_fn 6 64 = true := by decide
private lemma cov_39m_c2 : allTree cov_39m_fn 6 128 = true := by decide
private lemma cov_39m_c3 : allTree cov_39m_fn 6 192 = true := by decide
private lemma cov_39m_c4 : allTree cov_39m_fn 6 256 = true := by decide
private lemma cov_39m_c5 : allTree cov_39m_fn 6 320 = true := by decide
private lemma cov_39m_c6 : allTree cov_39m_fn 6 384 = true := by decide
private lemma cov_39m_c7 : allTree cov_39m_fn 6 448 = true := by decide

private lemma cov_39m_ok : allTree cov_39m_fn 9 0 = true := by
  have g0 := allTree_succ_intro cov_39m_c0 cov_39m_c1
  have g1 := allTree_succ_intro cov_39m_c2 cov_39m_c3
  have g2 := allTree_succ_intro cov_39m_c4 cov_39m_c5
  have g3 := allTree_succ_intro cov_39m_c6 cov_39m_c7
  exact allTree_succ_intro (allTree_succ_intro g0 g1) (allTree_succ_intro g2 g3)


private lemma dr_39m_range_empty :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 39 (-1) k → False := by
  intro k hk_lo hk_hi c
  obtain ⟨L, hL_mem, ⟨k', B⟩, hkb_mem, hfst⟩ :=
    checkKsCover_mem (sublists := [ksB_39m_sm0, ksB_39m_sm1, ksB_39m_sm2, ksB_39m_sm3, ksB_39m_sm4, ksB_39m_sm5, ksB_39m_sm6, ksB_39m_sm7]) cov_39m_ok hk_lo hk_hi (by omega)
  dsimp at hfst; subst hfst
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL_mem
  rcases hL_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkDRList_sound (a := 39) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := (-1)) (macT := mac_39m) (ksB := ksB_39m_sm0) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_39m check_mac_39m ksB_39m_sm0_sort ksB_39m_sm0_ok dr_39m_sm0_ok hkb_mem c
  · exact checkDRList_sound (a := 39) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := (-1)) (macT := mac_39m) (ksB := ksB_39m_sm1) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_39m check_mac_39m ksB_39m_sm1_sort ksB_39m_sm1_ok dr_39m_sm1_ok hkb_mem c
  · exact checkDRList_sound (a := 39) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := (-1)) (macT := mac_39m) (ksB := ksB_39m_sm2) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_39m check_mac_39m ksB_39m_sm2_sort ksB_39m_sm2_ok dr_39m_sm2_ok hkb_mem c
  · exact checkDRList_sound (a := 39) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := (-1)) (macT := mac_39m) (ksB := ksB_39m_sm3) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_39m check_mac_39m ksB_39m_sm3_sort ksB_39m_sm3_ok dr_39m_sm3_ok hkb_mem c
  · exact checkDRList_sound (a := 39) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := (-1)) (macT := mac_39m) (ksB := ksB_39m_sm4) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_39m check_mac_39m ksB_39m_sm4_sort ksB_39m_sm4_ok dr_39m_sm4_ok hkb_mem c
  · exact checkDRList_sound (a := 39) (k_hi := 250) (dOdd := 5) (dChunks := 1)
      (b := (-1)) (macT := mac_39m) (ksB := ksB_39m_sm5) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_39m check_mac_39m ksB_39m_sm5_sort ksB_39m_sm5_ok dr_39m_sm5_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 39) (k_hi := 250) (dOdd := 5) (dChunks := 1)
      (b := (-1)) (macT := mac_39m) (ksB := ksB_39m_sm6) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_39m check_mac_39m ksB_39m_sm6_sort ksB_39m_sm6_ok dr_39m_sm6_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 39) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := (-1)) (macT := mac_39m) (ksB := ksB_39m_sm7) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_39m check_mac_39m ksB_39m_sm7_sort ksB_39m_sm7_ok dr_39m_sm7_chunks_ok hkb_mem c

private def mac_41p (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) ((5, 231712402, 928343)) ((2, 13448, 159))) (cond (Nat.ble r 6) ((1, 5248, 103)) ((3, 137842, 3793)))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) ((5, 463424804, 16338695)) ((5, 231712402, 9980733))) (cond (Nat.ble r 14) ((5, 231712402, 11789909)) ((4, 5651522, 331793))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) ((5, 231712402, 15410363)) ((3, 137842, 10245))) (cond (Nat.ble r 22) ((4, 11303044, 928343)) ((3, 137842, 12403)))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) ((5, 231712402, 22651373)) ((4, 5651522, 596653))) (cond (Nat.ble r 30) ((4, 5651522, 640779)) ((2, 6724, 815)))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) ((4, 5651522, 729083)) ((1, 2624, 359))) (cond (Nat.ble r 38) ((4, 5651522, 817397)) ((2, 3362, 513)))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) ((5, 926849608, 148533591)) ((5, 231712402, 38944783))) (cond (Nat.ble r 46) ((4, 5651522, 993999)) ((4, 5651522, 1038233))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) ((5, 231712402, 44374413)) ((4, 11303044, 2252971))) (cond (Nat.ble r 54) ((3, 275684, 57103)) ((3, 137842, 29633)))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) ((5, 231712402, 51615423)) ((4, 5651522, 1303093))) (cond (Nat.ble r 62) ((3, 137842, 32859)) ((2, 13448, 3311))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) ((4, 5651522, 1435523)) ((4, 5651522, 1479711))) (cond (Nat.ble r 70) ((3, 137842, 37167)) ((2, 3362, 933)))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) ((4, 45212176, 12897063)) ((4, 5651522, 1656313))) (cond (Nat.ble r 78) ((5, 463424804, 139436019)) ((3, 137842, 42553))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) ((4, 5651522, 1788743)) ((3, 275684, 89411))) (cond (Nat.ble r 86) ((3, 551368, 183127)) ((2, 3362, 1143)))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) ((4, 5651522, 1965353)) ((3, 137842, 49013))) (cond (Nat.ble r 94) ((4, 11303044, 4107319)) ((1, 1312, 487)))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) ((3, 137842, 52243)) ((3, 137842, 53321))) (cond (Nat.ble r 102) ((3, 137842, 54397)) ((1, 82, 33)))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) ((7, 389508547762, 159798378569)) ((5, 463424804, 193745767))) (cond (Nat.ble r 110) ((4, 11303044, 4813759)) ((4, 11303044, 4902227))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) ((5, 463424804, 204605027)) ((3, 551368, 247743))) (cond (Nat.ble r 118) ((2, 26896, 12295)) ((3, 275684, 128187)))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) ((5, 463424804, 219087047)) ((4, 11303044, 5431947))) (cond (Nat.ble r 126) ((3, 275684, 134639)) ((4, 5651522, 2804339)))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) ((4, 11303044, 5696807)) ((3, 137842, 70551))) (cond (Nat.ble r 134) ((2, 3362, 1747)) ((2, 6724, 3547)))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) ((6, 9500208482, 5085047489)) ((4, 11303044, 6138387))) (cond (Nat.ble r 142) ((4, 22606088, 12453279)) ((3, 275684, 154027))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) ((4, 11303044, 6403247)) ((2, 26896, 15447))) (cond (Nat.ble r 150) ((5, 231712402, 134887233)) ((2, 6724, 3967)))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) ((4, 11303044, 6756467)) ((3, 275684, 166947))) (cond (Nat.ble r 158) ((3, 551368, 338199)) ((3, 137842, 85629)))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) ((3, 275684, 173407)) ((2, 3362, 2141))) (cond (Nat.ble r 166) ((3, 275684, 177715)) ((1, 164, 107)))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) ((6, 9500208482, 6272573549)) ((4, 22606088, 15102535))) (cond (Nat.ble r 174) ((3, 1102736, 745319)) ((3, 551368, 376975))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) ((4, 22606088, 15632255)) ((5, 231712402, 162042107))) (cond (Nat.ble r 182) ((4, 5651522, 3996373)) ((2, 13448, 9615)))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) ((4, 22606088, 16338695)) ((3, 551368, 402815))) (cond (Nat.ble r 190) ((2, 53792, 39719)) ((3, 137842, 102859))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) ((3, 551368, 415735)) ((3, 275684, 210023))) (cond (Nat.ble r 198) ((2, 6724, 5175)) ((1, 328, 255)))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) ((5, 231712402, 181953649)) ((3, 1102736, 874551))) (cond (Nat.ble r 206) ((6, 9500208482, 7608542631)) ((2, 26896, 21751))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) ((3, 1102736, 900391)) ((4, 5651522, 4658687))) (cond (Nat.ble r 214) ((4, 5651522, 4702813)) ((1, 656, 551)))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) ((3, 2205472, 1869703)) ((2, 53792, 46023))) (cond (Nat.ble r 222) ((5, 231712402, 200056241)) ((2, 3362, 2929)))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) ((2, 107584, 94567)) ((2, 6724, 5963))) (cond (Nat.ble r 230) ((2, 13448, 12031)) ((0, 256, 231)))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) ((6, 19000416964, 17295251339)) ((6, 9500208482, 8721892465))) (cond (Nat.ble r 238) ((5, 231712402, 214538261)) ((5, 231712402, 216351855))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) ((6, 9500208482, 8944507295)) ((4, 5651522, 5365127))) (cond (Nat.ble r 246) ((3, 137842, 131933)) ((4, 5651522, 5453595)))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) ((6, 9500208482, 9241388705)) ((5, 231712402, 227211115))) (cond (Nat.ble r 254) ((4, 5651522, 5585861)) ((3, 275684, 274639))))))))
private lemma check_mac_41p : checkMacTable 41 true mac_41p = true := by decide
private lemma hpow_41p : fastPowR 41 10 250 < (((2 ^ 256) ^ 2) ^ 2) ^ 2 := by decide


private def ksB_41p_big : List (ℕ × ℕ) := [(151, 551), (165, 1482)]
private lemma ksB_41p_big_sort : strictSorted (ksB_41p_big.map Prod.fst) = true := by decide
private lemma ksB_41p_big_ok : ksB_41p_big.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 5 * 2 ^ 5)) &&
    checkBmin2048 41 true kb.2 kb.1) = true := by decide

private def chk_41p_big (j : ℕ) : Bool := checkDRChunk 41 true mac_41p ksB_41p_big 16 5 (j * 2 ^ 5)
private lemma dr_41p_big_c_0 : allTree chk_41p_big 0 0 = true := by decide
private lemma dr_41p_big_c_1 : allTree chk_41p_big 0 1 = true := by decide
private lemma dr_41p_big_c_2 : allTree chk_41p_big 0 2 = true := by decide
private lemma dr_41p_big_c_3 : allTree chk_41p_big 0 3 = true := by decide
private lemma dr_41p_big_c_4 : allTree chk_41p_big 0 4 = true := by decide
private lemma dr_41p_big_c_5 : allTree chk_41p_big 0 5 = true := by decide
private lemma dr_41p_big_c_6 : allTree chk_41p_big 0 6 = true := by decide
private lemma dr_41p_big_c_7 : allTree chk_41p_big 0 7 = true := by decide
private lemma dr_41p_big_c_8 : allTree chk_41p_big 0 8 = true := by decide
private lemma dr_41p_big_c_9 : allTree chk_41p_big 0 9 = true := by decide
private lemma dr_41p_big_c_10 : allTree chk_41p_big 0 10 = true := by decide
private lemma dr_41p_big_c_11 : allTree chk_41p_big 0 11 = true := by decide
private lemma dr_41p_big_c_12 : allTree chk_41p_big 0 12 = true := by decide
private lemma dr_41p_big_c_13 : allTree chk_41p_big 0 13 = true := by decide
private lemma dr_41p_big_c_14 : allTree chk_41p_big 0 14 = true := by decide
private lemma dr_41p_big_c_15 : allTree chk_41p_big 0 15 = true := by decide
private lemma dr_41p_big_c_16 : allTree chk_41p_big 0 16 = true := by decide
private lemma dr_41p_big_c_17 : allTree chk_41p_big 0 17 = true := by decide
private lemma dr_41p_big_c_18 : allTree chk_41p_big 0 18 = true := by decide
private lemma dr_41p_big_c_19 : allTree chk_41p_big 0 19 = true := by decide
private lemma dr_41p_big_c_20 : allTree chk_41p_big 0 20 = true := by decide
private lemma dr_41p_big_c_21 : allTree chk_41p_big 0 21 = true := by decide
private lemma dr_41p_big_c_22 : allTree chk_41p_big 0 22 = true := by decide
private lemma dr_41p_big_c_23 : allTree chk_41p_big 0 23 = true := by decide
private lemma dr_41p_big_emp_d3_24 : allTree chk_41p_big 3 24 = true := by decide
private lemma dr_41p_big_chunks_ok : allTree chk_41p_big 5 0 = true := by
  have n_d1_0 : allTree chk_41p_big 1 0 = true := allTree_succ_intro dr_41p_big_c_0 dr_41p_big_c_1
  have n_d1_2 : allTree chk_41p_big 1 2 = true := allTree_succ_intro dr_41p_big_c_2 dr_41p_big_c_3
  have n_d2_0 : allTree chk_41p_big 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_41p_big 1 4 = true := allTree_succ_intro dr_41p_big_c_4 dr_41p_big_c_5
  have n_d1_6 : allTree chk_41p_big 1 6 = true := allTree_succ_intro dr_41p_big_c_6 dr_41p_big_c_7
  have n_d2_4 : allTree chk_41p_big 2 4 = true := allTree_succ_intro n_d1_4 n_d1_6
  have n_d3_0 : allTree chk_41p_big 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  have n_d1_8 : allTree chk_41p_big 1 8 = true := allTree_succ_intro dr_41p_big_c_8 dr_41p_big_c_9
  have n_d1_10 : allTree chk_41p_big 1 10 = true := allTree_succ_intro dr_41p_big_c_10 dr_41p_big_c_11
  have n_d2_8 : allTree chk_41p_big 2 8 = true := allTree_succ_intro n_d1_8 n_d1_10
  have n_d1_12 : allTree chk_41p_big 1 12 = true := allTree_succ_intro dr_41p_big_c_12 dr_41p_big_c_13
  have n_d1_14 : allTree chk_41p_big 1 14 = true := allTree_succ_intro dr_41p_big_c_14 dr_41p_big_c_15
  have n_d2_12 : allTree chk_41p_big 2 12 = true := allTree_succ_intro n_d1_12 n_d1_14
  have n_d3_8 : allTree chk_41p_big 3 8 = true := allTree_succ_intro n_d2_8 n_d2_12
  have n_d4_0 : allTree chk_41p_big 4 0 = true := allTree_succ_intro n_d3_0 n_d3_8
  have n_d1_16 : allTree chk_41p_big 1 16 = true := allTree_succ_intro dr_41p_big_c_16 dr_41p_big_c_17
  have n_d1_18 : allTree chk_41p_big 1 18 = true := allTree_succ_intro dr_41p_big_c_18 dr_41p_big_c_19
  have n_d2_16 : allTree chk_41p_big 2 16 = true := allTree_succ_intro n_d1_16 n_d1_18
  have n_d1_20 : allTree chk_41p_big 1 20 = true := allTree_succ_intro dr_41p_big_c_20 dr_41p_big_c_21
  have n_d1_22 : allTree chk_41p_big 1 22 = true := allTree_succ_intro dr_41p_big_c_22 dr_41p_big_c_23
  have n_d2_20 : allTree chk_41p_big 2 20 = true := allTree_succ_intro n_d1_20 n_d1_22
  have n_d3_16 : allTree chk_41p_big 3 16 = true := allTree_succ_intro n_d2_16 n_d2_20
  have n_d4_16 : allTree chk_41p_big 4 16 = true := allTree_succ_intro n_d3_16 dr_41p_big_emp_d3_24
  have n_d5_0 : allTree chk_41p_big 5 0 = true := allTree_succ_intro n_d4_0 n_d4_16
  exact n_d5_0

private def ksB_41p_sm0 : List (ℕ × ℕ) := [(2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 3), (9, 1), (10, 1), (11, 6), (12, 1), (13, 2), (14, 1), (15, 1), (16, 3), (17, 1), (18, 2), (19, 4), (20, 1), (21, 2), (22, 6), (23, 2), (24, 3), (25, 15), (26, 2), (27, 3), (28, 1), (29, 2), (30, 4), (31, 2), (32, 3), (33, 6)]
private lemma ksB_41p_sm0_sort : strictSorted (ksB_41p_sm0.map Prod.fst) = true := by decide
private lemma ksB_41p_sm0_ok : ksB_41p_sm0.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 41 true kb.2 kb.1) = true := by decide

private def chk_41p_sm0 (j : ℕ) : Bool := checkDRChunk 41 true mac_41p ksB_41p_sm0 16 5 (j * 2 ^ 5)
private lemma dr_41p_sm0_ok : allTree chk_41p_sm0 0 0 = true := by decide

private def ksB_41p_sm1 : List (ℕ × ℕ) := [(34, 2), (35, 3), (36, 10), (37, 2), (38, 4), (39, 25), (40, 3), (41, 5), (42, 2), (43, 3), (44, 6), (45, 2), (46, 3), (47, 9), (48, 3), (49, 4), (50, 15), (51, 3), (52, 5), (53, 38), (54, 3), (55, 6), (56, 3), (57, 4), (58, 8), (59, 3), (60, 4), (61, 12), (62, 3), (63, 5), (64, 20), (65, 4)]
private lemma ksB_41p_sm1_sort : strictSorted (ksB_41p_sm1.map Prod.fst) = true := by decide
private lemma ksB_41p_sm1_ok : ksB_41p_sm1.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 41 true kb.2 kb.1) = true := by decide

private def chk_41p_sm1 (j : ℕ) : Bool := checkDRChunk 41 true mac_41p ksB_41p_sm1 16 5 (j * 2 ^ 5)
private lemma dr_41p_sm1_ok : allTree chk_41p_sm1 0 0 = true := by decide

private def ksB_41p_sm2 : List (ℕ × ℕ) := [(66, 6), (67, 54), (68, 4), (69, 8), (70, 3), (71, 5), (72, 10), (73, 3), (74, 5), (75, 15), (76, 4), (77, 6), (78, 25), (79, 4), (80, 8), (81, 75), (82, 5), (83, 10), (84, 4), (85, 5), (86, 13), (87, 4), (88, 6), (89, 18), (90, 4), (91, 7), (92, 31), (93, 5), (94, 9), (95, 103), (96, 5), (97, 11)]
private lemma ksB_41p_sm2_sort : strictSorted (ksB_41p_sm2.map Prod.fst) = true := by decide
private lemma ksB_41p_sm2_ok : ksB_41p_sm2.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 1 * 2 ^ 5)) &&
    checkBmin2048 41 true kb.2 kb.1) = true := by decide

private def chk_41p_sm2 (j : ℕ) : Bool := checkDRChunk 41 true mac_41p ksB_41p_sm2 16 5 (j * 2 ^ 5)
private lemma dr_41p_sm2_c_0 : allTree chk_41p_sm2 0 0 = true := by decide
private lemma dr_41p_sm2_c_1 : allTree chk_41p_sm2 0 1 = true := by decide
private lemma dr_41p_sm2_chunks_ok : allTree chk_41p_sm2 1 0 = true := by
  have n_d1_0 : allTree chk_41p_sm2 1 0 = true := allTree_succ_intro dr_41p_sm2_c_0 dr_41p_sm2_c_1
  exact n_d1_0

private def ksB_41p_sm3 : List (ℕ × ℕ) := [(98, 4), (99, 6), (100, 15), (101, 4), (102, 7), (103, 22), (104, 5), (105, 9), (106, 38), (107, 6), (108, 10), (109, 143), (110, 6), (111, 13), (112, 5), (113, 7), (114, 17), (115, 5), (116, 8), (117, 25), (118, 6), (119, 10), (120, 46), (121, 6), (122, 12), (123, 206), (124, 7), (125, 15), (126, 5), (127, 8), (128, 20), (129, 6)]
private lemma ksB_41p_sm3_sort : strictSorted (ksB_41p_sm3.map Prod.fst) = true := by decide
private lemma ksB_41p_sm3_ok : ksB_41p_sm3.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 41 true kb.2 kb.1) = true := by decide

private def chk_41p_sm3 (j : ℕ) : Bool := checkDRChunk 41 true mac_41p ksB_41p_sm3 16 5 (j * 2 ^ 5)
private lemma dr_41p_sm3_c_0 : allTree chk_41p_sm3 0 0 = true := by decide
private lemma dr_41p_sm3_c_1 : allTree chk_41p_sm3 0 1 = true := by decide
private lemma dr_41p_sm3_c_2 : allTree chk_41p_sm3 0 2 = true := by decide
private lemma dr_41p_sm3_c_3 : allTree chk_41p_sm3 0 3 = true := by decide
private lemma dr_41p_sm3_chunks_ok : allTree chk_41p_sm3 2 0 = true := by
  have n_d1_0 : allTree chk_41p_sm3 1 0 = true := allTree_succ_intro dr_41p_sm3_c_0 dr_41p_sm3_c_1
  have n_d1_2 : allTree chk_41p_sm3 1 2 = true := allTree_succ_intro dr_41p_sm3_c_2 dr_41p_sm3_c_3
  have n_d2_0 : allTree chk_41p_sm3 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0

private def ksB_41p_sm4 : List (ℕ × ℕ) := [(130, 9), (131, 29), (132, 6), (133, 11), (134, 54), (135, 7), (136, 13), (137, 314), (138, 8), (139, 17), (140, 6), (141, 9), (142, 22), (143, 6), (144, 10), (145, 33), (146, 7), (147, 12), (148, 64), (149, 8), (150, 15), (152, 9), (153, 19), (154, 6), (155, 10), (156, 25), (157, 7), (158, 11), (159, 38), (160, 8), (161, 14), (162, 75)]
private lemma ksB_41p_sm4_sort : strictSorted (ksB_41p_sm4.map Prod.fst) = true := by decide
private lemma ksB_41p_sm4_ok : ksB_41p_sm4.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 41 true kb.2 kb.1) = true := by decide

private def chk_41p_sm4 (j : ℕ) : Bool := checkDRChunk 41 true mac_41p ksB_41p_sm4 16 5 (j * 2 ^ 5)
private lemma dr_41p_sm4_c_0 : allTree chk_41p_sm4 0 0 = true := by decide
private lemma dr_41p_sm4_c_1 : allTree chk_41p_sm4 0 1 = true := by decide
private lemma dr_41p_sm4_c_2 : allTree chk_41p_sm4 0 2 = true := by decide
private lemma dr_41p_sm4_c_3 : allTree chk_41p_sm4 0 3 = true := by decide
private lemma dr_41p_sm4_c_4 : allTree chk_41p_sm4 0 4 = true := by decide
private lemma dr_41p_sm4_emp_d0_5 : allTree chk_41p_sm4 0 5 = true := by decide
private lemma dr_41p_sm4_emp_d1_6 : allTree chk_41p_sm4 1 6 = true := by decide
private lemma dr_41p_sm4_chunks_ok : allTree chk_41p_sm4 3 0 = true := by
  have n_d1_0 : allTree chk_41p_sm4 1 0 = true := allTree_succ_intro dr_41p_sm4_c_0 dr_41p_sm4_c_1
  have n_d1_2 : allTree chk_41p_sm4 1 2 = true := allTree_succ_intro dr_41p_sm4_c_2 dr_41p_sm4_c_3
  have n_d2_0 : allTree chk_41p_sm4 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_41p_sm4 1 4 = true := allTree_succ_intro dr_41p_sm4_c_4 dr_41p_sm4_emp_d0_5
  have n_d2_4 : allTree chk_41p_sm4 2 4 = true := allTree_succ_intro n_d1_4 dr_41p_sm4_emp_d1_6
  have n_d3_0 : allTree chk_41p_sm4 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  exact n_d3_0

private def ksB_41p_sm5 : List (ℕ × ℕ) := [(163, 8), (164, 16), (166, 10), (167, 21), (168, 7), (169, 11), (170, 28), (171, 7), (172, 13), (173, 43), (174, 8), (175, 15), (176, 88), (177, 9), (178, 18), (179, 7), (180, 10), (181, 23), (182, 7), (183, 12), (184, 31), (185, 8), (186, 14), (187, 48), (188, 9), (189, 16), (190, 103), (191, 10), (192, 20), (193, 7), (194, 11), (195, 25)]
private lemma ksB_41p_sm5_sort : strictSorted (ksB_41p_sm5.map Prod.fst) = true := by decide
private lemma ksB_41p_sm5_ok : ksB_41p_sm5.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 1 * 2 ^ 5)) &&
    checkBmin2048 41 true kb.2 kb.1) = true := by decide

private def chk_41p_sm5 (j : ℕ) : Bool := checkDRChunk 41 true mac_41p ksB_41p_sm5 16 5 (j * 2 ^ 5)
private lemma dr_41p_sm5_c_0 : allTree chk_41p_sm5 0 0 = true := by decide
private lemma dr_41p_sm5_c_1 : allTree chk_41p_sm5 0 1 = true := by decide
private lemma dr_41p_sm5_chunks_ok : allTree chk_41p_sm5 1 0 = true := by
  have n_d1_0 : allTree chk_41p_sm5 1 0 = true := allTree_succ_intro dr_41p_sm5_c_0 dr_41p_sm5_c_1
  exact n_d1_0

private def ksB_41p_sm6 : List (ℕ × ℕ) := [(196, 8), (197, 13), (198, 35), (199, 9), (200, 15), (201, 54), (202, 10), (203, 18), (204, 121), (205, 11), (206, 22), (207, 8), (208, 12), (209, 28), (210, 9), (211, 14), (212, 38), (213, 9), (214, 16), (215, 60), (216, 10), (217, 19), (218, 143), (219, 12), (220, 23), (221, 8), (222, 13), (223, 30), (224, 9), (225, 15), (226, 42), (227, 10)]
private lemma ksB_41p_sm6_sort : strictSorted (ksB_41p_sm6.map Prod.fst) = true := by decide
private lemma ksB_41p_sm6_ok : ksB_41p_sm6.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 41 true kb.2 kb.1) = true := by decide

private def chk_41p_sm6 (j : ℕ) : Bool := checkDRChunk 41 true mac_41p ksB_41p_sm6 16 5 (j * 2 ^ 5)
private lemma dr_41p_sm6_c_0 : allTree chk_41p_sm6 0 0 = true := by decide
private lemma dr_41p_sm6_c_1 : allTree chk_41p_sm6 0 1 = true := by decide
private lemma dr_41p_sm6_c_2 : allTree chk_41p_sm6 0 2 = true := by decide
private lemma dr_41p_sm6_emp_d0_3 : allTree chk_41p_sm6 0 3 = true := by decide
private lemma dr_41p_sm6_chunks_ok : allTree chk_41p_sm6 2 0 = true := by
  have n_d1_0 : allTree chk_41p_sm6 1 0 = true := allTree_succ_intro dr_41p_sm6_c_0 dr_41p_sm6_c_1
  have n_d1_2 : allTree chk_41p_sm6 1 2 = true := allTree_succ_intro dr_41p_sm6_c_2 dr_41p_sm6_emp_d0_3
  have n_d2_0 : allTree chk_41p_sm6 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0

private def ksB_41p_sm7 : List (ℕ × ℕ) := [(228, 17), (229, 67), (230, 11), (231, 21), (232, 171), (233, 12), (234, 25), (235, 9), (236, 14), (237, 33), (238, 10), (239, 16), (240, 46), (241, 11), (242, 19), (243, 75), (244, 12), (245, 22), (246, 206), (247, 13), (248, 27), (249, 10), (250, 15)]
private lemma ksB_41p_sm7_sort : strictSorted (ksB_41p_sm7.map Prod.fst) = true := by decide
private lemma ksB_41p_sm7_ok : ksB_41p_sm7.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 41 true kb.2 kb.1) = true := by decide

private def chk_41p_sm7 (j : ℕ) : Bool := checkDRChunk 41 true mac_41p ksB_41p_sm7 16 5 (j * 2 ^ 5)
private lemma dr_41p_sm7_c_0 : allTree chk_41p_sm7 0 0 = true := by decide
private lemma dr_41p_sm7_c_1 : allTree chk_41p_sm7 0 1 = true := by decide
private lemma dr_41p_sm7_c_2 : allTree chk_41p_sm7 0 2 = true := by decide
private lemma dr_41p_sm7_c_3 : allTree chk_41p_sm7 0 3 = true := by decide
private lemma dr_41p_sm7_chunks_ok : allTree chk_41p_sm7 2 0 = true := by
  have n_d1_0 : allTree chk_41p_sm7 1 0 = true := allTree_succ_intro dr_41p_sm7_c_0 dr_41p_sm7_c_1
  have n_d1_2 : allTree chk_41p_sm7 1 2 = true := allTree_succ_intro dr_41p_sm7_c_2 dr_41p_sm7_c_3
  have n_d2_0 : allTree chk_41p_sm7 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0
private def cov_41p_fn : ℕ → Bool := checkKsCover 2 250 [ksB_41p_big, ksB_41p_sm0, ksB_41p_sm1, ksB_41p_sm2, ksB_41p_sm3, ksB_41p_sm4, ksB_41p_sm5, ksB_41p_sm6, ksB_41p_sm7]
private lemma cov_41p_c0 : allTree cov_41p_fn 6 0 = true := by decide
private lemma cov_41p_c1 : allTree cov_41p_fn 6 64 = true := by decide
private lemma cov_41p_c2 : allTree cov_41p_fn 6 128 = true := by decide
private lemma cov_41p_c3 : allTree cov_41p_fn 6 192 = true := by decide
private lemma cov_41p_c4 : allTree cov_41p_fn 6 256 = true := by decide
private lemma cov_41p_c5 : allTree cov_41p_fn 6 320 = true := by decide
private lemma cov_41p_c6 : allTree cov_41p_fn 6 384 = true := by decide
private lemma cov_41p_c7 : allTree cov_41p_fn 6 448 = true := by decide

private lemma cov_41p_ok : allTree cov_41p_fn 9 0 = true := by
  have g0 := allTree_succ_intro cov_41p_c0 cov_41p_c1
  have g1 := allTree_succ_intro cov_41p_c2 cov_41p_c3
  have g2 := allTree_succ_intro cov_41p_c4 cov_41p_c5
  have g3 := allTree_succ_intro cov_41p_c6 cov_41p_c7
  exact allTree_succ_intro (allTree_succ_intro g0 g1) (allTree_succ_intro g2 g3)


private lemma dr_41p_range_empty :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 41 1 k → False := by
  intro k hk_lo hk_hi c
  obtain ⟨L, hL_mem, ⟨k', B⟩, hkb_mem, hfst⟩ :=
    checkKsCover_mem (sublists := [ksB_41p_big, ksB_41p_sm0, ksB_41p_sm1, ksB_41p_sm2, ksB_41p_sm3, ksB_41p_sm4, ksB_41p_sm5, ksB_41p_sm6, ksB_41p_sm7]) cov_41p_ok hk_lo hk_hi (by omega)
  dsimp at hfst; subst hfst
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL_mem
  rcases hL_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkDRList_sound (a := 41) (k_hi := 250) (dOdd := 5) (dChunks := 5)
      (b := 1) (macT := mac_41p) (ksB := ksB_41p_big) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_41p check_mac_41p ksB_41p_big_sort ksB_41p_big_ok dr_41p_big_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 41) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := 1) (macT := mac_41p) (ksB := ksB_41p_sm0) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_41p check_mac_41p ksB_41p_sm0_sort ksB_41p_sm0_ok dr_41p_sm0_ok hkb_mem c
  · exact checkDRList_sound (a := 41) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := 1) (macT := mac_41p) (ksB := ksB_41p_sm1) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_41p check_mac_41p ksB_41p_sm1_sort ksB_41p_sm1_ok dr_41p_sm1_ok hkb_mem c
  · exact checkDRList_sound (a := 41) (k_hi := 250) (dOdd := 5) (dChunks := 1)
      (b := 1) (macT := mac_41p) (ksB := ksB_41p_sm2) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_41p check_mac_41p ksB_41p_sm2_sort ksB_41p_sm2_ok dr_41p_sm2_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 41) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := 1) (macT := mac_41p) (ksB := ksB_41p_sm3) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_41p check_mac_41p ksB_41p_sm3_sort ksB_41p_sm3_ok dr_41p_sm3_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 41) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := 1) (macT := mac_41p) (ksB := ksB_41p_sm4) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_41p check_mac_41p ksB_41p_sm4_sort ksB_41p_sm4_ok dr_41p_sm4_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 41) (k_hi := 250) (dOdd := 5) (dChunks := 1)
      (b := 1) (macT := mac_41p) (ksB := ksB_41p_sm5) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_41p check_mac_41p ksB_41p_sm5_sort ksB_41p_sm5_ok dr_41p_sm5_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 41) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := 1) (macT := mac_41p) (ksB := ksB_41p_sm6) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_41p check_mac_41p ksB_41p_sm6_sort ksB_41p_sm6_ok dr_41p_sm6_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 41) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := 1) (macT := mac_41p) (ksB := ksB_41p_sm7) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_41p check_mac_41p ksB_41p_sm7_sort ksB_41p_sm7_ok dr_41p_sm7_chunks_ok hkb_mem c

private def mac_41m (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) ((3, 275684, 1045)) ((4, 5651522, 65661))) (cond (Nat.ble r 6) ((5, 231712402, 4501287)) ((6, 9500208482, 258819777)))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) ((4, 5651522, 197927)) ((3, 137842, 5909))) (cond (Nat.ble r 14) ((4, 5651522, 286395)) ((6, 9500208482, 555701187))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) ((5, 231712402, 15360547)) ((5, 231712402, 17174141))) (cond (Nat.ble r 22) ((6, 9500208482, 778316017)) ((6, 19000416964, 1705165625)))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) ((0, 256, 25)) ((2, 13448, 1417))) (cond (Nat.ble r 30) ((2, 6724, 761)) ((2, 107584, 13017)))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) ((2, 3362, 433)) ((5, 231712402, 31656161))) (cond (Nat.ble r 38) ((2, 53792, 7769)) ((3, 2205472, 335769)))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) ((1, 656, 105)) ((4, 5651522, 948709))) (cond (Nat.ble r 46) ((4, 5651522, 992835)) ((3, 1102736, 202345))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) ((2, 26896, 5145)) ((6, 9500208482, 1891665851))) (cond (Nat.ble r 54) ((3, 1102736, 228185)) ((5, 231712402, 49758753)))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) ((1, 328, 73)) ((2, 6724, 1549))) (cond (Nat.ble r 62) ((3, 275684, 65661)) ((3, 551368, 135633))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) ((3, 137842, 34983)) ((2, 53792, 14073))) (cond (Nat.ble r 70) ((3, 551368, 148553)) ((4, 22606088, 6267393)))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) ((2, 13448, 3833)) ((4, 5651522, 1655149))) (cond (Nat.ble r 78) ((5, 231712402, 69670295)) ((4, 22606088, 6973833))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) ((3, 551368, 174393)) ((3, 1102736, 357417))) (cond (Nat.ble r 86) ((4, 22606088, 7503553)) ((6, 9500208482, 3227634933)))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) ((1, 164, 57)) ((3, 275684, 97969))) (cond (Nat.ble r 94) ((2, 3362, 1221)) ((3, 275684, 102277)))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) ((3, 137842, 52213)) ((3, 551368, 213169))) (cond (Nat.ble r 102) ((3, 275684, 108737)) ((4, 11303044, 4546577)))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) ((2, 6724, 2757)) ((5, 231712402, 96825169))) (cond (Nat.ble r 110) ((2, 26896, 11449)) ((4, 11303044, 4899797))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) ((3, 275684, 121657)) ((4, 22606088, 10152809))) (cond (Nat.ble r 118) ((4, 11303044, 5164657)) ((6, 9500208482, 4415160993)))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) ((2, 6724, 3177)) ((2, 3362, 1615))) (cond (Nat.ble r 126) ((3, 137842, 67291)) ((4, 11303044, 5606237)))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) ((4, 5651522, 2847183)) ((3, 275684, 141045))) (cond (Nat.ble r 134) ((4, 11303044, 5871097)) ((5, 463424804, 244337757)))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) ((3, 275684, 147497)) ((2, 26896, 14601))) (cond (Nat.ble r 142) ((3, 551368, 303625)) ((5, 463424804, 258819777))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) ((4, 11303044, 6400817)) ((4, 11303044, 6489285))) (cond (Nat.ble r 150) ((5, 463424804, 269679037)) ((7, 389508547762, 229710169193)))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) ((1, 82, 49)) ((3, 137842, 83445))) (cond (Nat.ble r 158) ((3, 137842, 84521)) ((3, 137842, 85599)))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) ((1, 1312, 825)) ((4, 11303044, 7195725))) (cond (Nat.ble r 166) ((3, 137842, 88829)) ((4, 5651522, 3686169)))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) ((2, 3362, 2219)) ((3, 551368, 368241))) (cond (Nat.ble r 174) ((3, 275684, 186273)) ((4, 5651522, 3862779))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) ((3, 137842, 95289)) ((5, 463424804, 323988785))) (cond (Nat.ble r 182) ((4, 5651522, 3995209)) ((4, 45212176, 32315113)))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) ((2, 3362, 2429)) ((3, 137842, 100675))) (cond (Nat.ble r 190) ((4, 5651522, 4171811)) ((4, 5651522, 4215999))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) ((2, 13448, 10137)) ((3, 137842, 104983))) (cond (Nat.ble r 198) ((4, 5651522, 4348429)) ((5, 231712402, 180096979)))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) ((3, 137842, 108209)) ((3, 275684, 218581))) (cond (Nat.ble r 206) ((4, 11303044, 9050073)) ((5, 231712402, 187337989))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) ((4, 5651522, 4613289)) ((4, 5651522, 4657523))) (cond (Nat.ble r 214) ((5, 231712402, 192767619)) ((5, 926849608, 778316017)))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) ((2, 3362, 2849)) ((4, 5651522, 4834125))) (cond (Nat.ble r 222) ((1, 2624, 2265)) ((4, 5651522, 4922439)))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) ((2, 6724, 5909)) ((4, 5651522, 5010743))) (cond (Nat.ble r 230) ((4, 5651522, 5054869)) ((5, 231712402, 209061029)))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) ((3, 137842, 125439)) ((4, 11303044, 10374701))) (cond (Nat.ble r 238) ((3, 137842, 127597)) ((5, 231712402, 216302039))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) ((4, 5651522, 5319729)) ((5, 231712402, 219922493))) (cond (Nat.ble r 246) ((5, 231712402, 221731669)) ((5, 463424804, 447086109)))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) ((3, 137842, 134049)) ((1, 5248, 5145))) (cond (Nat.ble r 254) ((2, 13448, 13289)) ((5, 231712402, 230784059))))))))
private lemma check_mac_41m : checkMacTable 41 false mac_41m = true := by decide
private lemma hpow_41m : fastPowR 41 10 250 < (((2 ^ 256) ^ 2) ^ 2) ^ 2 := by decide


private def ksB_41m_big : List (ℕ × ℕ) := [(179, 3483), (193, 902), (207, 550)]
private lemma ksB_41m_big_sort : strictSorted (ksB_41m_big.map Prod.fst) = true := by decide
private lemma ksB_41m_big_ok : ksB_41m_big.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 6 * 2 ^ 5)) &&
    checkBmin2048 41 false kb.2 kb.1) = true := by decide

private def chk_41m_big (j : ℕ) : Bool := checkDRChunk 41 false mac_41m ksB_41m_big 16 5 (j * 2 ^ 5)
private lemma dr_41m_big_c_0 : allTree chk_41m_big 0 0 = true := by decide
private lemma dr_41m_big_c_1 : allTree chk_41m_big 0 1 = true := by decide
private lemma dr_41m_big_c_2 : allTree chk_41m_big 0 2 = true := by decide
private lemma dr_41m_big_c_3 : allTree chk_41m_big 0 3 = true := by decide
private lemma dr_41m_big_c_4 : allTree chk_41m_big 0 4 = true := by decide
private lemma dr_41m_big_c_5 : allTree chk_41m_big 0 5 = true := by decide
private lemma dr_41m_big_c_6 : allTree chk_41m_big 0 6 = true := by decide
private lemma dr_41m_big_c_7 : allTree chk_41m_big 0 7 = true := by decide
private lemma dr_41m_big_c_8 : allTree chk_41m_big 0 8 = true := by decide
private lemma dr_41m_big_c_9 : allTree chk_41m_big 0 9 = true := by decide
private lemma dr_41m_big_c_10 : allTree chk_41m_big 0 10 = true := by decide
private lemma dr_41m_big_c_11 : allTree chk_41m_big 0 11 = true := by decide
private lemma dr_41m_big_c_12 : allTree chk_41m_big 0 12 = true := by decide
private lemma dr_41m_big_c_13 : allTree chk_41m_big 0 13 = true := by decide
private lemma dr_41m_big_c_14 : allTree chk_41m_big 0 14 = true := by decide
private lemma dr_41m_big_c_15 : allTree chk_41m_big 0 15 = true := by decide
private lemma dr_41m_big_c_16 : allTree chk_41m_big 0 16 = true := by decide
private lemma dr_41m_big_c_17 : allTree chk_41m_big 0 17 = true := by decide
private lemma dr_41m_big_c_18 : allTree chk_41m_big 0 18 = true := by decide
private lemma dr_41m_big_c_19 : allTree chk_41m_big 0 19 = true := by decide
private lemma dr_41m_big_c_20 : allTree chk_41m_big 0 20 = true := by decide
private lemma dr_41m_big_c_21 : allTree chk_41m_big 0 21 = true := by decide
private lemma dr_41m_big_c_22 : allTree chk_41m_big 0 22 = true := by decide
private lemma dr_41m_big_c_23 : allTree chk_41m_big 0 23 = true := by decide
private lemma dr_41m_big_c_24 : allTree chk_41m_big 0 24 = true := by decide
private lemma dr_41m_big_c_25 : allTree chk_41m_big 0 25 = true := by decide
private lemma dr_41m_big_c_26 : allTree chk_41m_big 0 26 = true := by decide
private lemma dr_41m_big_c_27 : allTree chk_41m_big 0 27 = true := by decide
private lemma dr_41m_big_c_28 : allTree chk_41m_big 0 28 = true := by decide
private lemma dr_41m_big_c_29 : allTree chk_41m_big 0 29 = true := by decide
private lemma dr_41m_big_c_30 : allTree chk_41m_big 0 30 = true := by decide
private lemma dr_41m_big_c_31 : allTree chk_41m_big 0 31 = true := by decide
private lemma dr_41m_big_c_32 : allTree chk_41m_big 0 32 = true := by decide
private lemma dr_41m_big_c_33 : allTree chk_41m_big 0 33 = true := by decide
private lemma dr_41m_big_c_34 : allTree chk_41m_big 0 34 = true := by decide
private lemma dr_41m_big_c_35 : allTree chk_41m_big 0 35 = true := by decide
private lemma dr_41m_big_c_36 : allTree chk_41m_big 0 36 = true := by decide
private lemma dr_41m_big_c_37 : allTree chk_41m_big 0 37 = true := by decide
private lemma dr_41m_big_c_38 : allTree chk_41m_big 0 38 = true := by decide
private lemma dr_41m_big_c_39 : allTree chk_41m_big 0 39 = true := by decide
private lemma dr_41m_big_c_40 : allTree chk_41m_big 0 40 = true := by decide
private lemma dr_41m_big_c_41 : allTree chk_41m_big 0 41 = true := by decide
private lemma dr_41m_big_c_42 : allTree chk_41m_big 0 42 = true := by decide
private lemma dr_41m_big_c_43 : allTree chk_41m_big 0 43 = true := by decide
private lemma dr_41m_big_c_44 : allTree chk_41m_big 0 44 = true := by decide
private lemma dr_41m_big_c_45 : allTree chk_41m_big 0 45 = true := by decide
private lemma dr_41m_big_c_46 : allTree chk_41m_big 0 46 = true := by decide
private lemma dr_41m_big_c_47 : allTree chk_41m_big 0 47 = true := by decide
private lemma dr_41m_big_c_48 : allTree chk_41m_big 0 48 = true := by decide
private lemma dr_41m_big_c_49 : allTree chk_41m_big 0 49 = true := by decide
private lemma dr_41m_big_c_50 : allTree chk_41m_big 0 50 = true := by decide
private lemma dr_41m_big_c_51 : allTree chk_41m_big 0 51 = true := by decide
private lemma dr_41m_big_c_52 : allTree chk_41m_big 0 52 = true := by decide
private lemma dr_41m_big_c_53 : allTree chk_41m_big 0 53 = true := by decide
private lemma dr_41m_big_c_54 : allTree chk_41m_big 0 54 = true := by decide
private lemma dr_41m_big_emp_d0_55 : allTree chk_41m_big 0 55 = true := by decide
private lemma dr_41m_big_emp_d3_56 : allTree chk_41m_big 3 56 = true := by decide
private lemma dr_41m_big_chunks_ok : allTree chk_41m_big 6 0 = true := by
  have n_d1_0 : allTree chk_41m_big 1 0 = true := allTree_succ_intro dr_41m_big_c_0 dr_41m_big_c_1
  have n_d1_2 : allTree chk_41m_big 1 2 = true := allTree_succ_intro dr_41m_big_c_2 dr_41m_big_c_3
  have n_d2_0 : allTree chk_41m_big 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_41m_big 1 4 = true := allTree_succ_intro dr_41m_big_c_4 dr_41m_big_c_5
  have n_d1_6 : allTree chk_41m_big 1 6 = true := allTree_succ_intro dr_41m_big_c_6 dr_41m_big_c_7
  have n_d2_4 : allTree chk_41m_big 2 4 = true := allTree_succ_intro n_d1_4 n_d1_6
  have n_d3_0 : allTree chk_41m_big 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  have n_d1_8 : allTree chk_41m_big 1 8 = true := allTree_succ_intro dr_41m_big_c_8 dr_41m_big_c_9
  have n_d1_10 : allTree chk_41m_big 1 10 = true := allTree_succ_intro dr_41m_big_c_10 dr_41m_big_c_11
  have n_d2_8 : allTree chk_41m_big 2 8 = true := allTree_succ_intro n_d1_8 n_d1_10
  have n_d1_12 : allTree chk_41m_big 1 12 = true := allTree_succ_intro dr_41m_big_c_12 dr_41m_big_c_13
  have n_d1_14 : allTree chk_41m_big 1 14 = true := allTree_succ_intro dr_41m_big_c_14 dr_41m_big_c_15
  have n_d2_12 : allTree chk_41m_big 2 12 = true := allTree_succ_intro n_d1_12 n_d1_14
  have n_d3_8 : allTree chk_41m_big 3 8 = true := allTree_succ_intro n_d2_8 n_d2_12
  have n_d4_0 : allTree chk_41m_big 4 0 = true := allTree_succ_intro n_d3_0 n_d3_8
  have n_d1_16 : allTree chk_41m_big 1 16 = true := allTree_succ_intro dr_41m_big_c_16 dr_41m_big_c_17
  have n_d1_18 : allTree chk_41m_big 1 18 = true := allTree_succ_intro dr_41m_big_c_18 dr_41m_big_c_19
  have n_d2_16 : allTree chk_41m_big 2 16 = true := allTree_succ_intro n_d1_16 n_d1_18
  have n_d1_20 : allTree chk_41m_big 1 20 = true := allTree_succ_intro dr_41m_big_c_20 dr_41m_big_c_21
  have n_d1_22 : allTree chk_41m_big 1 22 = true := allTree_succ_intro dr_41m_big_c_22 dr_41m_big_c_23
  have n_d2_20 : allTree chk_41m_big 2 20 = true := allTree_succ_intro n_d1_20 n_d1_22
  have n_d3_16 : allTree chk_41m_big 3 16 = true := allTree_succ_intro n_d2_16 n_d2_20
  have n_d1_24 : allTree chk_41m_big 1 24 = true := allTree_succ_intro dr_41m_big_c_24 dr_41m_big_c_25
  have n_d1_26 : allTree chk_41m_big 1 26 = true := allTree_succ_intro dr_41m_big_c_26 dr_41m_big_c_27
  have n_d2_24 : allTree chk_41m_big 2 24 = true := allTree_succ_intro n_d1_24 n_d1_26
  have n_d1_28 : allTree chk_41m_big 1 28 = true := allTree_succ_intro dr_41m_big_c_28 dr_41m_big_c_29
  have n_d1_30 : allTree chk_41m_big 1 30 = true := allTree_succ_intro dr_41m_big_c_30 dr_41m_big_c_31
  have n_d2_28 : allTree chk_41m_big 2 28 = true := allTree_succ_intro n_d1_28 n_d1_30
  have n_d3_24 : allTree chk_41m_big 3 24 = true := allTree_succ_intro n_d2_24 n_d2_28
  have n_d4_16 : allTree chk_41m_big 4 16 = true := allTree_succ_intro n_d3_16 n_d3_24
  have n_d5_0 : allTree chk_41m_big 5 0 = true := allTree_succ_intro n_d4_0 n_d4_16
  have n_d1_32 : allTree chk_41m_big 1 32 = true := allTree_succ_intro dr_41m_big_c_32 dr_41m_big_c_33
  have n_d1_34 : allTree chk_41m_big 1 34 = true := allTree_succ_intro dr_41m_big_c_34 dr_41m_big_c_35
  have n_d2_32 : allTree chk_41m_big 2 32 = true := allTree_succ_intro n_d1_32 n_d1_34
  have n_d1_36 : allTree chk_41m_big 1 36 = true := allTree_succ_intro dr_41m_big_c_36 dr_41m_big_c_37
  have n_d1_38 : allTree chk_41m_big 1 38 = true := allTree_succ_intro dr_41m_big_c_38 dr_41m_big_c_39
  have n_d2_36 : allTree chk_41m_big 2 36 = true := allTree_succ_intro n_d1_36 n_d1_38
  have n_d3_32 : allTree chk_41m_big 3 32 = true := allTree_succ_intro n_d2_32 n_d2_36
  have n_d1_40 : allTree chk_41m_big 1 40 = true := allTree_succ_intro dr_41m_big_c_40 dr_41m_big_c_41
  have n_d1_42 : allTree chk_41m_big 1 42 = true := allTree_succ_intro dr_41m_big_c_42 dr_41m_big_c_43
  have n_d2_40 : allTree chk_41m_big 2 40 = true := allTree_succ_intro n_d1_40 n_d1_42
  have n_d1_44 : allTree chk_41m_big 1 44 = true := allTree_succ_intro dr_41m_big_c_44 dr_41m_big_c_45
  have n_d1_46 : allTree chk_41m_big 1 46 = true := allTree_succ_intro dr_41m_big_c_46 dr_41m_big_c_47
  have n_d2_44 : allTree chk_41m_big 2 44 = true := allTree_succ_intro n_d1_44 n_d1_46
  have n_d3_40 : allTree chk_41m_big 3 40 = true := allTree_succ_intro n_d2_40 n_d2_44
  have n_d4_32 : allTree chk_41m_big 4 32 = true := allTree_succ_intro n_d3_32 n_d3_40
  have n_d1_48 : allTree chk_41m_big 1 48 = true := allTree_succ_intro dr_41m_big_c_48 dr_41m_big_c_49
  have n_d1_50 : allTree chk_41m_big 1 50 = true := allTree_succ_intro dr_41m_big_c_50 dr_41m_big_c_51
  have n_d2_48 : allTree chk_41m_big 2 48 = true := allTree_succ_intro n_d1_48 n_d1_50
  have n_d1_52 : allTree chk_41m_big 1 52 = true := allTree_succ_intro dr_41m_big_c_52 dr_41m_big_c_53
  have n_d1_54 : allTree chk_41m_big 1 54 = true := allTree_succ_intro dr_41m_big_c_54 dr_41m_big_emp_d0_55
  have n_d2_52 : allTree chk_41m_big 2 52 = true := allTree_succ_intro n_d1_52 n_d1_54
  have n_d3_48 : allTree chk_41m_big 3 48 = true := allTree_succ_intro n_d2_48 n_d2_52
  have n_d4_48 : allTree chk_41m_big 4 48 = true := allTree_succ_intro n_d3_48 dr_41m_big_emp_d3_56
  have n_d5_32 : allTree chk_41m_big 5 32 = true := allTree_succ_intro n_d4_32 n_d4_48
  have n_d6_0 : allTree chk_41m_big 6 0 = true := allTree_succ_intro n_d5_0 n_d5_32
  exact n_d6_0

private def ksB_41m_sm0 : List (ℕ × ℕ) := [(2, 1), (3, 2), (4, 1), (5, 1), (6, 2), (7, 1), (8, 1), (9, 2), (10, 1), (11, 1), (12, 2), (13, 1), (14, 87), (15, 2), (16, 1), (17, 8), (18, 2), (19, 1), (20, 5), (21, 2), (22, 1), (23, 4), (24, 2), (25, 1), (26, 4), (27, 2), (28, 87), (29, 3), (30, 2), (31, 13), (32, 3), (33, 2)]
private lemma ksB_41m_sm0_sort : strictSorted (ksB_41m_sm0.map Prod.fst) = true := by decide
private lemma ksB_41m_sm0_ok : ksB_41m_sm0.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 1 * 2 ^ 5)) &&
    checkBmin2048 41 false kb.2 kb.1) = true := by decide

private def chk_41m_sm0 (j : ℕ) : Bool := checkDRChunk 41 false mac_41m ksB_41m_sm0 16 5 (j * 2 ^ 5)
private lemma dr_41m_sm0_c_0 : allTree chk_41m_sm0 0 0 = true := by decide
private lemma dr_41m_sm0_c_1 : allTree chk_41m_sm0 0 1 = true := by decide
private lemma dr_41m_sm0_chunks_ok : allTree chk_41m_sm0 1 0 = true := by
  have n_d1_0 : allTree chk_41m_sm0 1 0 = true := allTree_succ_intro dr_41m_sm0_c_0 dr_41m_sm0_c_1
  exact n_d1_0

private def ksB_41m_sm1 : List (ℕ × ℕ) := [(34, 8), (35, 3), (36, 2), (37, 6), (38, 3), (39, 2), (40, 5), (41, 3), (42, 87), (43, 5), (44, 3), (45, 18), (46, 4), (47, 3), (48, 11), (49, 4), (50, 3), (51, 8), (52, 4), (53, 2), (54, 7), (55, 3), (56, 87), (57, 6), (58, 3), (59, 22), (60, 5), (61, 3), (62, 13), (63, 5), (64, 3), (65, 10)]
private lemma ksB_41m_sm1_sort : strictSorted (ksB_41m_sm1.map Prod.fst) = true := by decide
private lemma ksB_41m_sm1_ok : ksB_41m_sm1.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 1 * 2 ^ 5)) &&
    checkBmin2048 41 false kb.2 kb.1) = true := by decide

private def chk_41m_sm1 (j : ℕ) : Bool := checkDRChunk 41 false mac_41m ksB_41m_sm1 16 5 (j * 2 ^ 5)
private lemma dr_41m_sm1_c_0 : allTree chk_41m_sm1 0 0 = true := by decide
private lemma dr_41m_sm1_c_1 : allTree chk_41m_sm1 0 1 = true := by decide
private lemma dr_41m_sm1_chunks_ok : allTree chk_41m_sm1 1 0 = true := by
  have n_d1_0 : allTree chk_41m_sm1 1 0 = true := allTree_succ_intro dr_41m_sm1_c_0 dr_41m_sm1_c_1
  exact n_d1_0

private def ksB_41m_sm2 : List (ℕ × ℕ) := [(66, 4), (67, 3), (68, 8), (69, 4), (70, 87), (71, 7), (72, 4), (73, 26), (74, 6), (75, 4), (76, 16), (77, 6), (78, 4), (79, 12), (80, 5), (81, 3), (82, 10), (83, 5), (84, 87), (85, 8), (86, 5), (87, 29), (88, 7), (89, 4), (90, 18), (91, 6), (92, 4), (93, 13), (94, 6), (95, 4), (96, 11), (97, 6)]
private lemma ksB_41m_sm2_sort : strictSorted (ksB_41m_sm2.map Prod.fst) = true := by decide
private lemma ksB_41m_sm2_ok : ksB_41m_sm2.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 1 * 2 ^ 5)) &&
    checkBmin2048 41 false kb.2 kb.1) = true := by decide

private def chk_41m_sm2 (j : ℕ) : Bool := checkDRChunk 41 false mac_41m ksB_41m_sm2 16 5 (j * 2 ^ 5)
private lemma dr_41m_sm2_c_0 : allTree chk_41m_sm2 0 0 = true := by decide
private lemma dr_41m_sm2_c_1 : allTree chk_41m_sm2 0 1 = true := by decide
private lemma dr_41m_sm2_chunks_ok : allTree chk_41m_sm2 1 0 = true := by
  have n_d1_0 : allTree chk_41m_sm2 1 0 = true := allTree_succ_intro dr_41m_sm2_c_0 dr_41m_sm2_c_1
  exact n_d1_0

private def ksB_41m_sm3 : List (ℕ × ℕ) := [(98, 87), (99, 9), (100, 5), (101, 32), (102, 8), (103, 5), (104, 20), (105, 7), (106, 5), (107, 15), (108, 7), (109, 4), (110, 12), (111, 6), (112, 87), (113, 10), (114, 6), (115, 35), (116, 9), (117, 5), (118, 22), (119, 8), (120, 5), (121, 17), (122, 7), (123, 5), (124, 13), (125, 7), (126, 87), (127, 11), (128, 6), (129, 37)]
private lemma ksB_41m_sm3_sort : strictSorted (ksB_41m_sm3.map Prod.fst) = true := by decide
private lemma ksB_41m_sm3_ok : ksB_41m_sm3.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 1 * 2 ^ 5)) &&
    checkBmin2048 41 false kb.2 kb.1) = true := by decide

private def chk_41m_sm3 (j : ℕ) : Bool := checkDRChunk 41 false mac_41m ksB_41m_sm3 16 5 (j * 2 ^ 5)
private lemma dr_41m_sm3_c_0 : allTree chk_41m_sm3 0 0 = true := by decide
private lemma dr_41m_sm3_c_1 : allTree chk_41m_sm3 0 1 = true := by decide
private lemma dr_41m_sm3_chunks_ok : allTree chk_41m_sm3 1 0 = true := by
  have n_d1_0 : allTree chk_41m_sm3 1 0 = true := allTree_succ_intro dr_41m_sm3_c_0 dr_41m_sm3_c_1
  exact n_d1_0

private def ksB_41m_sm4 : List (ℕ × ℕ) := [(130, 10), (131, 6), (132, 24), (133, 9), (134, 6), (135, 18), (136, 8), (137, 5), (138, 15), (139, 8), (140, 87), (141, 12), (142, 7), (143, 39), (144, 11), (145, 7), (146, 26), (147, 10), (148, 6), (149, 20), (150, 9), (151, 6), (152, 16), (153, 8), (154, 87), (155, 13), (156, 8), (157, 41), (158, 12), (159, 7), (160, 28), (161, 11)]
private lemma ksB_41m_sm4_sort : strictSorted (ksB_41m_sm4.map Prod.fst) = true := by decide
private lemma ksB_41m_sm4_ok : ksB_41m_sm4.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 1 * 2 ^ 5)) &&
    checkBmin2048 41 false kb.2 kb.1) = true := by decide

private def chk_41m_sm4 (j : ℕ) : Bool := checkDRChunk 41 false mac_41m ksB_41m_sm4 16 5 (j * 2 ^ 5)
private lemma dr_41m_sm4_c_0 : allTree chk_41m_sm4 0 0 = true := by decide
private lemma dr_41m_sm4_c_1 : allTree chk_41m_sm4 0 1 = true := by decide
private lemma dr_41m_sm4_chunks_ok : allTree chk_41m_sm4 1 0 = true := by
  have n_d1_0 : allTree chk_41m_sm4 1 0 = true := allTree_succ_intro dr_41m_sm4_c_0 dr_41m_sm4_c_1
  exact n_d1_0

private def ksB_41m_sm5 : List (ℕ × ℕ) := [(162, 7), (163, 21), (164, 10), (165, 6), (166, 17), (167, 9), (168, 87), (169, 14), (170, 8), (171, 43), (172, 13), (173, 8), (174, 29), (175, 11), (176, 7), (177, 22), (178, 10), (180, 18), (181, 9), (182, 87), (183, 15), (184, 9), (185, 45), (186, 13), (187, 8), (188, 31), (189, 12), (190, 8), (191, 23), (192, 11), (194, 19), (195, 10)]
private lemma ksB_41m_sm5_sort : strictSorted (ksB_41m_sm5.map Prod.fst) = true := by decide
private lemma ksB_41m_sm5_ok : ksB_41m_sm5.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 1 * 2 ^ 5)) &&
    checkBmin2048 41 false kb.2 kb.1) = true := by decide

private def chk_41m_sm5 (j : ℕ) : Bool := checkDRChunk 41 false mac_41m ksB_41m_sm5 16 5 (j * 2 ^ 5)
private lemma dr_41m_sm5_c_0 : allTree chk_41m_sm5 0 0 = true := by decide
private lemma dr_41m_sm5_c_1 : allTree chk_41m_sm5 0 1 = true := by decide
private lemma dr_41m_sm5_chunks_ok : allTree chk_41m_sm5 1 0 = true := by
  have n_d1_0 : allTree chk_41m_sm5 1 0 = true := allTree_succ_intro dr_41m_sm5_c_0 dr_41m_sm5_c_1
  exact n_d1_0

private def ksB_41m_sm6 : List (ℕ × ℕ) := [(196, 87), (197, 16), (198, 9), (199, 46), (200, 14), (201, 9), (202, 32), (203, 13), (204, 8), (205, 25), (206, 12), (208, 20), (209, 11), (210, 87), (211, 17), (212, 10), (213, 48), (214, 15), (215, 9), (216, 33), (217, 13), (218, 9), (219, 26), (220, 12), (221, 410), (222, 21), (223, 11), (224, 87), (225, 18), (226, 10), (227, 49), (228, 16)]
private lemma ksB_41m_sm6_sort : strictSorted (ksB_41m_sm6.map Prod.fst) = true := by decide
private lemma ksB_41m_sm6_ok : ksB_41m_sm6.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 41 false kb.2 kb.1) = true := by decide

private def chk_41m_sm6 (j : ℕ) : Bool := checkDRChunk 41 false mac_41m ksB_41m_sm6 16 5 (j * 2 ^ 5)
private lemma dr_41m_sm6_c_0 : allTree chk_41m_sm6 0 0 = true := by decide
private lemma dr_41m_sm6_c_1 : allTree chk_41m_sm6 0 1 = true := by decide
private lemma dr_41m_sm6_c_2 : allTree chk_41m_sm6 0 2 = true := by decide
private lemma dr_41m_sm6_c_3 : allTree chk_41m_sm6 0 3 = true := by decide
private lemma dr_41m_sm6_c_4 : allTree chk_41m_sm6 0 4 = true := by decide
private lemma dr_41m_sm6_c_5 : allTree chk_41m_sm6 0 5 = true := by decide
private lemma dr_41m_sm6_c_6 : allTree chk_41m_sm6 0 6 = true := by decide
private lemma dr_41m_sm6_emp_d0_7 : allTree chk_41m_sm6 0 7 = true := by decide
private lemma dr_41m_sm6_chunks_ok : allTree chk_41m_sm6 3 0 = true := by
  have n_d1_0 : allTree chk_41m_sm6 1 0 = true := allTree_succ_intro dr_41m_sm6_c_0 dr_41m_sm6_c_1
  have n_d1_2 : allTree chk_41m_sm6 1 2 = true := allTree_succ_intro dr_41m_sm6_c_2 dr_41m_sm6_c_3
  have n_d2_0 : allTree chk_41m_sm6 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_41m_sm6 1 4 = true := allTree_succ_intro dr_41m_sm6_c_4 dr_41m_sm6_c_5
  have n_d1_6 : allTree chk_41m_sm6 1 6 = true := allTree_succ_intro dr_41m_sm6_c_6 dr_41m_sm6_emp_d0_7
  have n_d2_4 : allTree chk_41m_sm6 2 4 = true := allTree_succ_intro n_d1_4 n_d1_6
  have n_d3_0 : allTree chk_41m_sm6 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  exact n_d3_0

private def ksB_41m_sm7 : List (ℕ × ℕ) := [(229, 10), (230, 35), (231, 14), (232, 9), (233, 27), (234, 13), (235, 335), (236, 22), (237, 12), (238, 87), (239, 19), (240, 11), (241, 50), (242, 17), (243, 10), (244, 36), (245, 15), (246, 10), (247, 28), (248, 13), (249, 288), (250, 23)]
private lemma ksB_41m_sm7_sort : strictSorted (ksB_41m_sm7.map Prod.fst) = true := by decide
private lemma ksB_41m_sm7_ok : ksB_41m_sm7.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 41 false kb.2 kb.1) = true := by decide

private def chk_41m_sm7 (j : ℕ) : Bool := checkDRChunk 41 false mac_41m ksB_41m_sm7 16 5 (j * 2 ^ 5)
private lemma dr_41m_sm7_c_0 : allTree chk_41m_sm7 0 0 = true := by decide
private lemma dr_41m_sm7_c_1 : allTree chk_41m_sm7 0 1 = true := by decide
private lemma dr_41m_sm7_c_2 : allTree chk_41m_sm7 0 2 = true := by decide
private lemma dr_41m_sm7_c_3 : allTree chk_41m_sm7 0 3 = true := by decide
private lemma dr_41m_sm7_c_4 : allTree chk_41m_sm7 0 4 = true := by decide
private lemma dr_41m_sm7_c_5 : allTree chk_41m_sm7 0 5 = true := by decide
private lemma dr_41m_sm7_emp_d1_6 : allTree chk_41m_sm7 1 6 = true := by decide
private lemma dr_41m_sm7_chunks_ok : allTree chk_41m_sm7 3 0 = true := by
  have n_d1_0 : allTree chk_41m_sm7 1 0 = true := allTree_succ_intro dr_41m_sm7_c_0 dr_41m_sm7_c_1
  have n_d1_2 : allTree chk_41m_sm7 1 2 = true := allTree_succ_intro dr_41m_sm7_c_2 dr_41m_sm7_c_3
  have n_d2_0 : allTree chk_41m_sm7 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_41m_sm7 1 4 = true := allTree_succ_intro dr_41m_sm7_c_4 dr_41m_sm7_c_5
  have n_d2_4 : allTree chk_41m_sm7 2 4 = true := allTree_succ_intro n_d1_4 dr_41m_sm7_emp_d1_6
  have n_d3_0 : allTree chk_41m_sm7 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  exact n_d3_0
private def cov_41m_fn : ℕ → Bool := checkKsCover 2 250 [ksB_41m_big, ksB_41m_sm0, ksB_41m_sm1, ksB_41m_sm2, ksB_41m_sm3, ksB_41m_sm4, ksB_41m_sm5, ksB_41m_sm6, ksB_41m_sm7]
private lemma cov_41m_c0 : allTree cov_41m_fn 6 0 = true := by decide
private lemma cov_41m_c1 : allTree cov_41m_fn 6 64 = true := by decide
private lemma cov_41m_c2 : allTree cov_41m_fn 6 128 = true := by decide
private lemma cov_41m_c3 : allTree cov_41m_fn 6 192 = true := by decide
private lemma cov_41m_c4 : allTree cov_41m_fn 6 256 = true := by decide
private lemma cov_41m_c5 : allTree cov_41m_fn 6 320 = true := by decide
private lemma cov_41m_c6 : allTree cov_41m_fn 6 384 = true := by decide
private lemma cov_41m_c7 : allTree cov_41m_fn 6 448 = true := by decide

private lemma cov_41m_ok : allTree cov_41m_fn 9 0 = true := by
  have g0 := allTree_succ_intro cov_41m_c0 cov_41m_c1
  have g1 := allTree_succ_intro cov_41m_c2 cov_41m_c3
  have g2 := allTree_succ_intro cov_41m_c4 cov_41m_c5
  have g3 := allTree_succ_intro cov_41m_c6 cov_41m_c7
  exact allTree_succ_intro (allTree_succ_intro g0 g1) (allTree_succ_intro g2 g3)


private lemma dr_41m_range_empty :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 41 (-1) k → False := by
  intro k hk_lo hk_hi c
  obtain ⟨L, hL_mem, ⟨k', B⟩, hkb_mem, hfst⟩ :=
    checkKsCover_mem (sublists := [ksB_41m_big, ksB_41m_sm0, ksB_41m_sm1, ksB_41m_sm2, ksB_41m_sm3, ksB_41m_sm4, ksB_41m_sm5, ksB_41m_sm6, ksB_41m_sm7]) cov_41m_ok hk_lo hk_hi (by omega)
  dsimp at hfst; subst hfst
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL_mem
  rcases hL_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkDRList_sound (a := 41) (k_hi := 250) (dOdd := 5) (dChunks := 6)
      (b := (-1)) (macT := mac_41m) (ksB := ksB_41m_big) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_41m check_mac_41m ksB_41m_big_sort ksB_41m_big_ok dr_41m_big_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 41) (k_hi := 250) (dOdd := 5) (dChunks := 1)
      (b := (-1)) (macT := mac_41m) (ksB := ksB_41m_sm0) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_41m check_mac_41m ksB_41m_sm0_sort ksB_41m_sm0_ok dr_41m_sm0_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 41) (k_hi := 250) (dOdd := 5) (dChunks := 1)
      (b := (-1)) (macT := mac_41m) (ksB := ksB_41m_sm1) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_41m check_mac_41m ksB_41m_sm1_sort ksB_41m_sm1_ok dr_41m_sm1_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 41) (k_hi := 250) (dOdd := 5) (dChunks := 1)
      (b := (-1)) (macT := mac_41m) (ksB := ksB_41m_sm2) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_41m check_mac_41m ksB_41m_sm2_sort ksB_41m_sm2_ok dr_41m_sm2_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 41) (k_hi := 250) (dOdd := 5) (dChunks := 1)
      (b := (-1)) (macT := mac_41m) (ksB := ksB_41m_sm3) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_41m check_mac_41m ksB_41m_sm3_sort ksB_41m_sm3_ok dr_41m_sm3_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 41) (k_hi := 250) (dOdd := 5) (dChunks := 1)
      (b := (-1)) (macT := mac_41m) (ksB := ksB_41m_sm4) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_41m check_mac_41m ksB_41m_sm4_sort ksB_41m_sm4_ok dr_41m_sm4_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 41) (k_hi := 250) (dOdd := 5) (dChunks := 1)
      (b := (-1)) (macT := mac_41m) (ksB := ksB_41m_sm5) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_41m check_mac_41m ksB_41m_sm5_sort ksB_41m_sm5_ok dr_41m_sm5_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 41) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := (-1)) (macT := mac_41m) (ksB := ksB_41m_sm6) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_41m check_mac_41m ksB_41m_sm6_sort ksB_41m_sm6_ok dr_41m_sm6_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 41) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := (-1)) (macT := mac_41m) (ksB := ksB_41m_sm7) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_41m check_mac_41m ksB_41m_sm7_sort ksB_41m_sm7_ok dr_41m_sm7_chunks_ok hkb_mem c

private def mac_43p (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) ((3, 159014, 637)) ((4, 6837602, 80781))) (cond (Nat.ble r 6) ((3, 159014, 3123)) ((5, 588033772, 16135073)))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) ((4, 6837602, 241069)) ((2, 14792, 637))) (cond (Nat.ble r 14) ((3, 159014, 8095)) ((5, 294016886, 17255567))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) ((4, 27350408, 1818965)) ((3, 159014, 11817))) (cond (Nat.ble r 22) ((4, 6837602, 561645)) ((4, 27350408, 2459869)))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) ((3, 159014, 15545)) ((4, 6837602, 721809))) (cond (Nat.ble r 30) ((3, 159014, 18039)) ((4, 13675204, 1657285)))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) ((5, 294016886, 37929935)) ((4, 27350408, 3741925))) (cond (Nat.ble r 38) ((5, 294016886, 42526549)) ((5, 1176067544, 179278589)))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) ((3, 159014, 25483)) ((3, 159014, 26725))) (cond (Nat.ble r 46) ((2, 7396, 1301)) ((4, 13675204, 2511985))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) ((5, 294016886, 56305985)) ((5, 294016886, 58601755))) (cond (Nat.ble r 54) ((1, 1376, 285)) ((5, 294016886, 63195703)))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) ((4, 6837602, 1523125)) ((3, 159014, 36663))) (cond (Nat.ble r 62) ((1, 172, 41)) ((4, 6837602, 1683343))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) ((3, 318028, 80781)) ((5, 294016886, 76977805))) (cond (Nat.ble r 70) ((3, 318028, 85753)) ((4, 54700816, 15176141)))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) ((5, 294016886, 83870189)) ((4, 6837602, 2003865))) (cond (Nat.ble r 78) ((3, 318028, 95697)) ((5, 588033772, 181519577))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) ((6, 12642726098, 4001498107)) ((3, 318028, 103141))) (cond (Nat.ble r 86) ((3, 159014, 52815)) ((6, 12642726098, 4297755981)))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) ((1, 2752, 957)) ((5, 294016886, 104542009))) (cond (Nat.ble r 94) ((1, 344, 125)) ((4, 6837602, 2538043)))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) ((3, 636056, 241069)) ((6, 12642726098, 4890386367))) (cond (Nat.ble r 102) ((3, 636056, 251013)) ((6, 25285452196, 10175852713)))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) ((3, 318028, 130473)) ((1, 5504, 2301))) (cond (Nat.ble r 110) ((2, 3698, 1575)) ((4, 6837602, 2965393))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) ((3, 1272112, 561645)) ((3, 636056, 285789))) (cond (Nat.ble r 118) ((2, 7396, 3381)) ((3, 2544224, 1182909)))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) ((3, 159014, 75175)) ((3, 318028, 152833))) (cond (Nat.ble r 126) ((0, 256, 125)) ((3, 159014, 78901)))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) ((2, 59168, 29821)) ((3, 1272112, 651085))) (cond (Nat.ble r 134) ((2, 29584, 15373)) ((6, 12642726098, 6668267119)))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) ((3, 636056, 340453)) ((3, 159014, 86355))) (cond (Nat.ble r 142) ((2, 14792, 8149)) ((4, 27350408, 15280373))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) ((5, 294016886, 166562317)) ((2, 59168, 33981))) (cond (Nat.ble r 150) ((3, 318028, 185137)) ((5, 294016886, 173452035)))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) ((2, 7396, 4421)) ((3, 636056, 385173))) (cond (Nat.ble r 158) ((2, 7396, 4537)) ((5, 294016886, 182640071)))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) ((4, 13675204, 8601785)) ((5, 294016886, 187234137))) (cond (Nat.ble r 166) ((4, 13675204, 8815581)) ((6, 12642726098, 8248607881)))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) ((2, 29584, 19533)) ((2, 7396, 4941))) (cond (Nat.ble r 174) ((3, 159014, 107479)) ((5, 294016886, 201016121))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) ((4, 13675204, 9456485)) ((4, 13675204, 9563265))) (cond (Nat.ble r 182) ((2, 3698, 2615)) ((4, 13675204, 9776937)))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) ((3, 318028, 229857)) ((2, 29584, 21613))) (cond (Nat.ble r 190) ((2, 3698, 2731)) ((3, 318028, 237309))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) ((4, 6837602, 5155593)) ((4, 13675204, 10417965))) (cond (Nat.ble r 198) ((4, 6837602, 5262491)) ((5, 294016886, 228580201)))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) ((4, 13675204, 10738541)) ((3, 318028, 252217))) (cond (Nat.ble r 206) ((4, 6837602, 5476287)) ((6, 12642726098, 10224033955))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) ((5, 588033772, 480133077)) ((4, 6837602, 5636333))) (cond (Nat.ble r 214) ((2, 14792, 12309)) ((5, 588033772, 493912513)))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) ((2, 3698, 3135)) ((4, 13675204, 11700021))) (cond (Nat.ble r 222) ((2, 3698, 3193)) ((3, 636056, 554125)))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) ((4, 6837602, 6010293)) ((5, 588033772, 521476717))) (cond (Nat.ble r 230) ((4, 6837602, 6117191)) ((7, 543637222214, 490599444437)))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) ((4, 6837602, 6223971)) ((2, 3698, 3395))) (cond (Nat.ble r 238) ((1, 688, 637)) ((3, 1272112, 1187757))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) ((4, 6837602, 6437643)) ((4, 6837602, 6491033))) (cond (Nat.ble r 246) ((3, 159014, 152199)) ((4, 6837602, 6597869)))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) ((2, 14792, 14389)) ((4, 6837602, 6704711))) (cond (Nat.ble r 254) ((1, 86, 85)) ((2, 118336, 117885))))))))
private lemma check_mac_43p : checkMacTable 43 true mac_43p = true := by decide
private lemma hpow_43p : fastPowR 43 10 250 < (((2 ^ 256) ^ 2) ^ 2) ^ 2 := by decide


private def ksB_43p_big : List (ℕ × ℕ) := [(190, 658)]
private lemma ksB_43p_big_sort : strictSorted (ksB_43p_big.map Prod.fst) = true := by decide
private lemma ksB_43p_big_ok : ksB_43p_big.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 4 * 2 ^ 5)) &&
    checkBmin2048 43 true kb.2 kb.1) = true := by decide

private def chk_43p_big (j : ℕ) : Bool := checkDRChunk 43 true mac_43p ksB_43p_big 16 5 (j * 2 ^ 5)
private lemma dr_43p_big_c_0 : allTree chk_43p_big 0 0 = true := by decide
private lemma dr_43p_big_c_1 : allTree chk_43p_big 0 1 = true := by decide
private lemma dr_43p_big_c_2 : allTree chk_43p_big 0 2 = true := by decide
private lemma dr_43p_big_c_3 : allTree chk_43p_big 0 3 = true := by decide
private lemma dr_43p_big_c_4 : allTree chk_43p_big 0 4 = true := by decide
private lemma dr_43p_big_c_5 : allTree chk_43p_big 0 5 = true := by decide
private lemma dr_43p_big_c_6 : allTree chk_43p_big 0 6 = true := by decide
private lemma dr_43p_big_c_7 : allTree chk_43p_big 0 7 = true := by decide
private lemma dr_43p_big_c_8 : allTree chk_43p_big 0 8 = true := by decide
private lemma dr_43p_big_c_9 : allTree chk_43p_big 0 9 = true := by decide
private lemma dr_43p_big_c_10 : allTree chk_43p_big 0 10 = true := by decide
private lemma dr_43p_big_emp_d0_11 : allTree chk_43p_big 0 11 = true := by decide
private lemma dr_43p_big_emp_d2_12 : allTree chk_43p_big 2 12 = true := by decide
private lemma dr_43p_big_chunks_ok : allTree chk_43p_big 4 0 = true := by
  have n_d1_0 : allTree chk_43p_big 1 0 = true := allTree_succ_intro dr_43p_big_c_0 dr_43p_big_c_1
  have n_d1_2 : allTree chk_43p_big 1 2 = true := allTree_succ_intro dr_43p_big_c_2 dr_43p_big_c_3
  have n_d2_0 : allTree chk_43p_big 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_43p_big 1 4 = true := allTree_succ_intro dr_43p_big_c_4 dr_43p_big_c_5
  have n_d1_6 : allTree chk_43p_big 1 6 = true := allTree_succ_intro dr_43p_big_c_6 dr_43p_big_c_7
  have n_d2_4 : allTree chk_43p_big 2 4 = true := allTree_succ_intro n_d1_4 n_d1_6
  have n_d3_0 : allTree chk_43p_big 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  have n_d1_8 : allTree chk_43p_big 1 8 = true := allTree_succ_intro dr_43p_big_c_8 dr_43p_big_c_9
  have n_d1_10 : allTree chk_43p_big 1 10 = true := allTree_succ_intro dr_43p_big_c_10 dr_43p_big_emp_d0_11
  have n_d2_8 : allTree chk_43p_big 2 8 = true := allTree_succ_intro n_d1_8 n_d1_10
  have n_d3_8 : allTree chk_43p_big 3 8 = true := allTree_succ_intro n_d2_8 dr_43p_big_emp_d2_12
  have n_d4_0 : allTree chk_43p_big 4 0 = true := allTree_succ_intro n_d3_0 n_d3_8
  exact n_d4_0

private def ksB_43p_sm0 : List (ℕ × ℕ) := [(2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 15), (8, 1), (9, 2), (10, 1), (11, 2), (12, 1), (13, 1), (14, 15), (15, 1), (16, 3), (17, 1), (18, 2), (19, 1), (20, 2), (21, 15), (22, 2), (23, 4), (24, 2), (25, 3), (26, 1), (27, 2), (28, 15), (29, 2), (30, 5), (31, 2), (32, 3), (33, 2)]
private lemma ksB_43p_sm0_sort : strictSorted (ksB_43p_sm0.map Prod.fst) = true := by decide
private lemma ksB_43p_sm0_ok : ksB_43p_sm0.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 43 true kb.2 kb.1) = true := by decide

private def chk_43p_sm0 (j : ℕ) : Bool := checkDRChunk 43 true mac_43p ksB_43p_sm0 16 5 (j * 2 ^ 5)
private lemma dr_43p_sm0_ok : allTree chk_43p_sm0 0 0 = true := by decide

private def ksB_43p_sm1 : List (ℕ × ℕ) := [(34, 3), (35, 15), (36, 2), (37, 6), (38, 2), (39, 4), (40, 2), (41, 3), (42, 15), (43, 3), (44, 7), (45, 2), (46, 4), (47, 2), (48, 3), (49, 15), (50, 3), (51, 7), (52, 3), (53, 5), (54, 2), (55, 4), (56, 15), (57, 3), (58, 8), (59, 3), (60, 5), (61, 3), (62, 4), (63, 15), (64, 3), (65, 8)]
private lemma ksB_43p_sm1_sort : strictSorted (ksB_43p_sm1.map Prod.fst) = true := by decide
private lemma ksB_43p_sm1_ok : ksB_43p_sm1.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 43 true kb.2 kb.1) = true := by decide

private def chk_43p_sm1 (j : ℕ) : Bool := checkDRChunk 43 true mac_43p ksB_43p_sm1 16 5 (j * 2 ^ 5)
private lemma dr_43p_sm1_ok : allTree chk_43p_sm1 0 0 = true := by decide

private def ksB_43p_sm2 : List (ℕ × ℕ) := [(66, 3), (67, 6), (68, 163), (69, 4), (70, 15), (71, 4), (72, 8), (73, 3), (74, 6), (75, 84), (76, 5), (77, 15), (78, 4), (79, 9), (80, 3), (81, 6), (82, 60), (83, 5), (84, 15), (85, 4), (86, 9), (87, 4), (88, 7), (89, 48), (90, 5), (91, 15), (92, 4), (93, 9), (94, 4), (95, 7), (96, 41), (97, 5)]
private lemma ksB_43p_sm2_sort : strictSorted (ksB_43p_sm2.map Prod.fst) = true := by decide
private lemma ksB_43p_sm2_ok : ksB_43p_sm2.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 43 true kb.2 kb.1) = true := by decide

private def chk_43p_sm2 (j : ℕ) : Bool := checkDRChunk 43 true mac_43p ksB_43p_sm2 16 5 (j * 2 ^ 5)
private lemma dr_43p_sm2_c_0 : allTree chk_43p_sm2 0 0 = true := by decide
private lemma dr_43p_sm2_c_1 : allTree chk_43p_sm2 0 1 = true := by decide
private lemma dr_43p_sm2_c_2 : allTree chk_43p_sm2 0 2 = true := by decide
private lemma dr_43p_sm2_emp_d0_3 : allTree chk_43p_sm2 0 3 = true := by decide
private lemma dr_43p_sm2_chunks_ok : allTree chk_43p_sm2 2 0 = true := by
  have n_d1_0 : allTree chk_43p_sm2 1 0 = true := allTree_succ_intro dr_43p_sm2_c_0 dr_43p_sm2_c_1
  have n_d1_2 : allTree chk_43p_sm2 1 2 = true := allTree_succ_intro dr_43p_sm2_c_2 dr_43p_sm2_emp_d0_3
  have n_d2_0 : allTree chk_43p_sm2 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0

private def ksB_43p_sm3 : List (ℕ × ℕ) := [(98, 15), (99, 5), (100, 9), (101, 4), (102, 7), (103, 37), (104, 6), (105, 15), (106, 5), (107, 10), (108, 4), (109, 7), (110, 34), (111, 6), (112, 15), (113, 5), (114, 10), (115, 4), (116, 8), (117, 31), (118, 6), (119, 15), (120, 5), (121, 10), (122, 5), (123, 8), (124, 30), (125, 6), (126, 15), (127, 5), (128, 10), (129, 366)]
private lemma ksB_43p_sm3_sort : strictSorted (ksB_43p_sm3.map Prod.fst) = true := by decide
private lemma ksB_43p_sm3_ok : ksB_43p_sm3.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 43 true kb.2 kb.1) = true := by decide

private def chk_43p_sm3 (j : ℕ) : Bool := checkDRChunk 43 true mac_43p ksB_43p_sm3 16 5 (j * 2 ^ 5)
private lemma dr_43p_sm3_c_0 : allTree chk_43p_sm3 0 0 = true := by decide
private lemma dr_43p_sm3_c_1 : allTree chk_43p_sm3 0 1 = true := by decide
private lemma dr_43p_sm3_c_2 : allTree chk_43p_sm3 0 2 = true := by decide
private lemma dr_43p_sm3_c_3 : allTree chk_43p_sm3 0 3 = true := by decide
private lemma dr_43p_sm3_c_4 : allTree chk_43p_sm3 0 4 = true := by decide
private lemma dr_43p_sm3_c_5 : allTree chk_43p_sm3 0 5 = true := by decide
private lemma dr_43p_sm3_emp_d1_6 : allTree chk_43p_sm3 1 6 = true := by decide
private lemma dr_43p_sm3_chunks_ok : allTree chk_43p_sm3 3 0 = true := by
  have n_d1_0 : allTree chk_43p_sm3 1 0 = true := allTree_succ_intro dr_43p_sm3_c_0 dr_43p_sm3_c_1
  have n_d1_2 : allTree chk_43p_sm3 1 2 = true := allTree_succ_intro dr_43p_sm3_c_2 dr_43p_sm3_c_3
  have n_d2_0 : allTree chk_43p_sm3 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_43p_sm3 1 4 = true := allTree_succ_intro dr_43p_sm3_c_4 dr_43p_sm3_c_5
  have n_d2_4 : allTree chk_43p_sm3 2 4 = true := allTree_succ_intro n_d1_4 dr_43p_sm3_emp_d1_6
  have n_d3_0 : allTree chk_43p_sm3 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  exact n_d3_0

private def ksB_43p_sm4 : List (ℕ × ℕ) := [(130, 8), (131, 28), (132, 7), (133, 15), (134, 6), (135, 10), (136, 163), (137, 8), (138, 27), (139, 7), (140, 15), (141, 6), (142, 11), (143, 109), (144, 8), (145, 26), (146, 7), (147, 15), (148, 6), (149, 11), (150, 84), (151, 8), (152, 25), (153, 7), (154, 15), (155, 6), (156, 11), (157, 69), (158, 9), (159, 24), (160, 7), (161, 15)]
private lemma ksB_43p_sm4_sort : strictSorted (ksB_43p_sm4.map Prod.fst) = true := by decide
private lemma ksB_43p_sm4_ok : ksB_43p_sm4.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 43 true kb.2 kb.1) = true := by decide

private def chk_43p_sm4 (j : ℕ) : Bool := checkDRChunk 43 true mac_43p ksB_43p_sm4 16 5 (j * 2 ^ 5)
private lemma dr_43p_sm4_c_0 : allTree chk_43p_sm4 0 0 = true := by decide
private lemma dr_43p_sm4_c_1 : allTree chk_43p_sm4 0 1 = true := by decide
private lemma dr_43p_sm4_c_2 : allTree chk_43p_sm4 0 2 = true := by decide
private lemma dr_43p_sm4_emp_d0_3 : allTree chk_43p_sm4 0 3 = true := by decide
private lemma dr_43p_sm4_chunks_ok : allTree chk_43p_sm4 2 0 = true := by
  have n_d1_0 : allTree chk_43p_sm4 1 0 = true := allTree_succ_intro dr_43p_sm4_c_0 dr_43p_sm4_c_1
  have n_d1_2 : allTree chk_43p_sm4 1 2 = true := allTree_succ_intro dr_43p_sm4_c_2 dr_43p_sm4_emp_d0_3
  have n_d2_0 : allTree chk_43p_sm4 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0

private def ksB_43p_sm5 : List (ℕ × ℕ) := [(162, 6), (163, 11), (164, 60), (165, 9), (166, 24), (167, 7), (168, 15), (169, 6), (170, 11), (171, 53), (172, 9), (173, 23), (174, 8), (175, 15), (176, 7), (177, 11), (178, 48), (179, 9), (180, 23), (181, 8), (182, 15), (183, 7), (184, 11), (185, 45), (186, 9), (187, 22), (188, 8), (189, 15), (191, 11), (192, 41), (193, 9), (194, 22)]
private lemma ksB_43p_sm5_sort : strictSorted (ksB_43p_sm5.map Prod.fst) = true := by decide
private lemma ksB_43p_sm5_ok : ksB_43p_sm5.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 43 true kb.2 kb.1) = true := by decide

private def chk_43p_sm5 (j : ℕ) : Bool := checkDRChunk 43 true mac_43p ksB_43p_sm5 16 5 (j * 2 ^ 5)
private lemma dr_43p_sm5_ok : allTree chk_43p_sm5 0 0 = true := by decide

private def ksB_43p_sm6 : List (ℕ × ℕ) := [(195, 8), (196, 15), (197, 256), (198, 12), (199, 39), (200, 9), (201, 22), (202, 8), (203, 15), (204, 163), (205, 12), (206, 37), (207, 10), (208, 21), (209, 8), (210, 15), (211, 122), (212, 12), (213, 35), (214, 10), (215, 21), (216, 8), (217, 15), (218, 99), (219, 12), (220, 34), (221, 10), (222, 21), (223, 8), (224, 15), (225, 84), (226, 12)]
private lemma ksB_43p_sm6_sort : strictSorted (ksB_43p_sm6.map Prod.fst) = true := by decide
private lemma ksB_43p_sm6_ok : ksB_43p_sm6.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 43 true kb.2 kb.1) = true := by decide

private def chk_43p_sm6 (j : ℕ) : Bool := checkDRChunk 43 true mac_43p ksB_43p_sm6 16 5 (j * 2 ^ 5)
private lemma dr_43p_sm6_c_0 : allTree chk_43p_sm6 0 0 = true := by decide
private lemma dr_43p_sm6_c_1 : allTree chk_43p_sm6 0 1 = true := by decide
private lemma dr_43p_sm6_c_2 : allTree chk_43p_sm6 0 2 = true := by decide
private lemma dr_43p_sm6_c_3 : allTree chk_43p_sm6 0 3 = true := by decide
private lemma dr_43p_sm6_chunks_ok : allTree chk_43p_sm6 2 0 = true := by
  have n_d1_0 : allTree chk_43p_sm6 1 0 = true := allTree_succ_intro dr_43p_sm6_c_0 dr_43p_sm6_c_1
  have n_d1_2 : allTree chk_43p_sm6 1 2 = true := allTree_succ_intro dr_43p_sm6_c_2 dr_43p_sm6_c_3
  have n_d2_0 : allTree chk_43p_sm6 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0

private def ksB_43p_sm7 : List (ℕ × ℕ) := [(227, 33), (228, 10), (229, 20), (230, 9), (231, 15), (232, 74), (233, 12), (234, 31), (235, 10), (236, 20), (237, 9), (238, 15), (239, 66), (240, 12), (241, 30), (242, 10), (243, 20), (244, 9), (245, 15), (246, 60), (247, 12), (248, 30), (249, 10), (250, 20)]
private lemma ksB_43p_sm7_sort : strictSorted (ksB_43p_sm7.map Prod.fst) = true := by decide
private lemma ksB_43p_sm7_ok : ksB_43p_sm7.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 1 * 2 ^ 5)) &&
    checkBmin2048 43 true kb.2 kb.1) = true := by decide

private def chk_43p_sm7 (j : ℕ) : Bool := checkDRChunk 43 true mac_43p ksB_43p_sm7 16 5 (j * 2 ^ 5)
private lemma dr_43p_sm7_c_0 : allTree chk_43p_sm7 0 0 = true := by decide
private lemma dr_43p_sm7_c_1 : allTree chk_43p_sm7 0 1 = true := by decide
private lemma dr_43p_sm7_chunks_ok : allTree chk_43p_sm7 1 0 = true := by
  have n_d1_0 : allTree chk_43p_sm7 1 0 = true := allTree_succ_intro dr_43p_sm7_c_0 dr_43p_sm7_c_1
  exact n_d1_0
private def cov_43p_fn : ℕ → Bool := checkKsCover 2 250 [ksB_43p_big, ksB_43p_sm0, ksB_43p_sm1, ksB_43p_sm2, ksB_43p_sm3, ksB_43p_sm4, ksB_43p_sm5, ksB_43p_sm6, ksB_43p_sm7]
private lemma cov_43p_c0 : allTree cov_43p_fn 6 0 = true := by decide
private lemma cov_43p_c1 : allTree cov_43p_fn 6 64 = true := by decide
private lemma cov_43p_c2 : allTree cov_43p_fn 6 128 = true := by decide
private lemma cov_43p_c3 : allTree cov_43p_fn 6 192 = true := by decide
private lemma cov_43p_c4 : allTree cov_43p_fn 6 256 = true := by decide
private lemma cov_43p_c5 : allTree cov_43p_fn 6 320 = true := by decide
private lemma cov_43p_c6 : allTree cov_43p_fn 6 384 = true := by decide
private lemma cov_43p_c7 : allTree cov_43p_fn 6 448 = true := by decide

private lemma cov_43p_ok : allTree cov_43p_fn 9 0 = true := by
  have g0 := allTree_succ_intro cov_43p_c0 cov_43p_c1
  have g1 := allTree_succ_intro cov_43p_c2 cov_43p_c3
  have g2 := allTree_succ_intro cov_43p_c4 cov_43p_c5
  have g3 := allTree_succ_intro cov_43p_c6 cov_43p_c7
  exact allTree_succ_intro (allTree_succ_intro g0 g1) (allTree_succ_intro g2 g3)


private lemma dr_43p_range_empty :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 43 1 k → False := by
  intro k hk_lo hk_hi c
  obtain ⟨L, hL_mem, ⟨k', B⟩, hkb_mem, hfst⟩ :=
    checkKsCover_mem (sublists := [ksB_43p_big, ksB_43p_sm0, ksB_43p_sm1, ksB_43p_sm2, ksB_43p_sm3, ksB_43p_sm4, ksB_43p_sm5, ksB_43p_sm6, ksB_43p_sm7]) cov_43p_ok hk_lo hk_hi (by omega)
  dsimp at hfst; subst hfst
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL_mem
  rcases hL_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkDRList_sound (a := 43) (k_hi := 250) (dOdd := 5) (dChunks := 4)
      (b := 1) (macT := mac_43p) (ksB := ksB_43p_big) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_43p check_mac_43p ksB_43p_big_sort ksB_43p_big_ok dr_43p_big_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 43) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := 1) (macT := mac_43p) (ksB := ksB_43p_sm0) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_43p check_mac_43p ksB_43p_sm0_sort ksB_43p_sm0_ok dr_43p_sm0_ok hkb_mem c
  · exact checkDRList_sound (a := 43) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := 1) (macT := mac_43p) (ksB := ksB_43p_sm1) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_43p check_mac_43p ksB_43p_sm1_sort ksB_43p_sm1_ok dr_43p_sm1_ok hkb_mem c
  · exact checkDRList_sound (a := 43) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := 1) (macT := mac_43p) (ksB := ksB_43p_sm2) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_43p check_mac_43p ksB_43p_sm2_sort ksB_43p_sm2_ok dr_43p_sm2_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 43) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := 1) (macT := mac_43p) (ksB := ksB_43p_sm3) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_43p check_mac_43p ksB_43p_sm3_sort ksB_43p_sm3_ok dr_43p_sm3_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 43) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := 1) (macT := mac_43p) (ksB := ksB_43p_sm4) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_43p check_mac_43p ksB_43p_sm4_sort ksB_43p_sm4_ok dr_43p_sm4_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 43) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := 1) (macT := mac_43p) (ksB := ksB_43p_sm5) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_43p check_mac_43p ksB_43p_sm5_sort ksB_43p_sm5_ok dr_43p_sm5_ok hkb_mem c
  · exact checkDRList_sound (a := 43) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := 1) (macT := mac_43p) (ksB := ksB_43p_sm6) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_43p check_mac_43p ksB_43p_sm6_sort ksB_43p_sm6_ok dr_43p_sm6_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 43) (k_hi := 250) (dOdd := 5) (dChunks := 1)
      (b := 1) (macT := mac_43p) (ksB := ksB_43p_sm7) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_43p check_mac_43p ksB_43p_sm7_sort ksB_43p_sm7_ok dr_43p_sm7_chunks_ok hkb_mem c

private def mac_43m (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) ((2, 118336, 451)) ((1, 86, 1))) (cond (Nat.ble r 6) ((4, 6837602, 132891)) ((2, 14792, 403)))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) ((4, 6837602, 239733)) ((3, 159014, 6815))) (cond (Nat.ble r 14) ((4, 6837602, 346569)) ((4, 6837602, 399959))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) ((3, 1272112, 84355)) ((1, 688, 51))) (cond (Nat.ble r 22) ((2, 3698, 303)) ((4, 6837602, 613631)))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) ((7, 543637222214, 53037777777)) ((4, 6837602, 720411))) (cond (Nat.ble r 30) ((5, 588033772, 66557055)) ((4, 6837602, 827309)))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) ((3, 636056, 81931)) ((2, 3698, 505))) (cond (Nat.ble r 38) ((4, 13675204, 1975183)) ((2, 3698, 563)))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) ((5, 588033772, 94121259)) ((2, 14792, 2483))) (cond (Nat.ble r 46) ((4, 6837602, 1201269)) ((5, 588033772, 107900695))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) ((6, 12642726098, 2418692143)) ((4, 6837602, 1361315))) (cond (Nat.ble r 54) ((3, 318028, 65811)) ((4, 13675204, 2936663)))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) ((5, 294016886, 65436685)) ((4, 6837602, 1575111))) (cond (Nat.ble r 62) ((4, 13675204, 3257239)) ((4, 6837602, 1682009))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) ((3, 318028, 80719)) ((2, 3698, 967))) (cond (Nat.ble r 70) ((2, 29584, 7971)) ((3, 318028, 88171)))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) ((4, 13675204, 3898267)) ((2, 3698, 1083))) (cond (Nat.ble r 78) ((4, 13675204, 4111939)) ((4, 13675204, 4218719))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) ((5, 294016886, 93000765)) ((3, 159014, 51535))) (cond (Nat.ble r 86) ((2, 7396, 2455)) ((2, 29584, 10051)))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) ((6, 12642726098, 4394118217)) ((4, 13675204, 4859623))) (cond (Nat.ble r 94) ((5, 294016886, 106782749)) ((4, 13675204, 5073419)))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) ((5, 294016886, 111376815)) ((2, 7396, 2859))) (cond (Nat.ble r 102) ((3, 636056, 250883)) ((2, 7396, 2975)))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) ((5, 294016886, 120564851)) ((3, 318028, 132891))) (cond (Nat.ble r 110) ((2, 59168, 25187)) ((5, 294016886, 127454569))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) ((4, 27350408, 12070035)) ((2, 14792, 6643))) (cond (Nat.ble r 118) ((3, 159014, 72659)) ((3, 636056, 295603)))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) ((6, 12642726098, 5974458979)) ((2, 29584, 14211))) (cond (Nat.ble r 126) ((3, 1272112, 621027)) ((2, 59168, 29347)))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) ((3, 159014, 80113)) ((0, 256, 131))) (cond (Nat.ble r 134) ((3, 318028, 165195)) ((3, 159014, 83839)))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) ((3, 2544224, 1361315)) ((2, 7396, 4015))) (cond (Nat.ble r 142) ((3, 636056, 350267)) ((3, 1272112, 710467))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) ((4, 6837602, 3872209)) ((2, 3698, 2123))) (cond (Nat.ble r 150) ((1, 5504, 3203)) ((3, 318028, 187555)))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) ((6, 25285452196, 15109599483)) ((3, 636056, 385043))) (cond (Nat.ble r 158) ((6, 12642726098, 7752339731)) ((3, 636056, 394987)))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) ((4, 6837602, 4299559)) ((1, 344, 219))) (cond (Nat.ble r 166) ((5, 294016886, 189474877)) ((1, 2752, 1795)))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) ((6, 12642726098, 8344970117)) ((3, 159014, 106199))) (cond (Nat.ble r 174) ((3, 318028, 214887)) ((6, 12642726098, 8641227991))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) ((5, 588033772, 406514195)) ((3, 318028, 222331))) (cond (Nat.ble r 182) ((4, 6837602, 4833737)) ((5, 294016886, 210146697)))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) ((4, 54700816, 39524675)) ((3, 318028, 232275))) (cond (Nat.ble r 190) ((5, 294016886, 217039081)) ((3, 318028, 237247))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) ((4, 6837602, 5154259)) ((1, 172, 131))) (cond (Nat.ble r 198) ((3, 159014, 122351)) ((4, 6837602, 5314477)))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) ((5, 294016886, 230821183)) ((1, 1376, 1091))) (cond (Nat.ble r 206) ((5, 294016886, 235415131)) ((5, 294016886, 237710901))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) ((4, 13675204, 11163219)) ((2, 7396, 6095))) (cond (Nat.ble r 214) ((3, 159014, 132289)) ((3, 159014, 133531)))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) ((5, 1176067544, 996788955)) ((5, 294016886, 251490337))) (cond (Nat.ble r 222) ((4, 27350408, 23608483)) ((5, 294016886, 256086951)))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) ((4, 13675204, 12017919)) ((3, 159014, 140975))) (cond (Nat.ble r 230) ((4, 6837602, 6115793)) ((3, 159014, 143469)))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) ((4, 27350408, 24890539)) ((4, 6837602, 6275957))) (cond (Nat.ble r 238) ((3, 159014, 147197)) ((4, 27350408, 25531443))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) ((5, 294016886, 276761319)) ((3, 159014, 150919))) (cond (Nat.ble r 246) ((2, 14792, 14155)) ((4, 6837602, 6596533)))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) ((5, 588033772, 571898699)) ((3, 159014, 155891))) (cond (Nat.ble r 254) ((4, 6837602, 6756821)) ((3, 159014, 158377))))))))
private lemma check_mac_43m : checkMacTable 43 false mac_43m = true := by decide
private lemma hpow_43m : fastPowR 43 10 250 < (((2 ^ 256) ^ 2) ^ 2) ^ 2 := by decide


private def ksB_43m_big : List (ℕ × ℕ) := [(61, 952), (122, 952), (183, 952), (244, 952)]
private lemma ksB_43m_big_sort : strictSorted (ksB_43m_big.map Prod.fst) = true := by decide
private lemma ksB_43m_big_ok : ksB_43m_big.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 4 * 2 ^ 5)) &&
    checkBmin2048 43 false kb.2 kb.1) = true := by decide

private def chk_43m_big (j : ℕ) : Bool := checkDRChunk 43 false mac_43m ksB_43m_big 16 5 (j * 2 ^ 5)
private lemma dr_43m_big_c_0 : allTree chk_43m_big 0 0 = true := by decide
private lemma dr_43m_big_c_1 : allTree chk_43m_big 0 1 = true := by decide
private lemma dr_43m_big_c_2 : allTree chk_43m_big 0 2 = true := by decide
private lemma dr_43m_big_c_3 : allTree chk_43m_big 0 3 = true := by decide
private lemma dr_43m_big_c_4 : allTree chk_43m_big 0 4 = true := by decide
private lemma dr_43m_big_c_5 : allTree chk_43m_big 0 5 = true := by decide
private lemma dr_43m_big_c_6 : allTree chk_43m_big 0 6 = true := by decide
private lemma dr_43m_big_c_7 : allTree chk_43m_big 0 7 = true := by decide
private lemma dr_43m_big_c_8 : allTree chk_43m_big 0 8 = true := by decide
private lemma dr_43m_big_c_9 : allTree chk_43m_big 0 9 = true := by decide
private lemma dr_43m_big_c_10 : allTree chk_43m_big 0 10 = true := by decide
private lemma dr_43m_big_c_11 : allTree chk_43m_big 0 11 = true := by decide
private lemma dr_43m_big_c_12 : allTree chk_43m_big 0 12 = true := by decide
private lemma dr_43m_big_c_13 : allTree chk_43m_big 0 13 = true := by decide
private lemma dr_43m_big_c_14 : allTree chk_43m_big 0 14 = true := by decide
private lemma dr_43m_big_emp_d0_15 : allTree chk_43m_big 0 15 = true := by decide
private lemma dr_43m_big_chunks_ok : allTree chk_43m_big 4 0 = true := by
  have n_d1_0 : allTree chk_43m_big 1 0 = true := allTree_succ_intro dr_43m_big_c_0 dr_43m_big_c_1
  have n_d1_2 : allTree chk_43m_big 1 2 = true := allTree_succ_intro dr_43m_big_c_2 dr_43m_big_c_3
  have n_d2_0 : allTree chk_43m_big 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_43m_big 1 4 = true := allTree_succ_intro dr_43m_big_c_4 dr_43m_big_c_5
  have n_d1_6 : allTree chk_43m_big 1 6 = true := allTree_succ_intro dr_43m_big_c_6 dr_43m_big_c_7
  have n_d2_4 : allTree chk_43m_big 2 4 = true := allTree_succ_intro n_d1_4 n_d1_6
  have n_d3_0 : allTree chk_43m_big 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  have n_d1_8 : allTree chk_43m_big 1 8 = true := allTree_succ_intro dr_43m_big_c_8 dr_43m_big_c_9
  have n_d1_10 : allTree chk_43m_big 1 10 = true := allTree_succ_intro dr_43m_big_c_10 dr_43m_big_c_11
  have n_d2_8 : allTree chk_43m_big 2 8 = true := allTree_succ_intro n_d1_8 n_d1_10
  have n_d1_12 : allTree chk_43m_big 1 12 = true := allTree_succ_intro dr_43m_big_c_12 dr_43m_big_c_13
  have n_d1_14 : allTree chk_43m_big 1 14 = true := allTree_succ_intro dr_43m_big_c_14 dr_43m_big_emp_d0_15
  have n_d2_12 : allTree chk_43m_big 2 12 = true := allTree_succ_intro n_d1_12 n_d1_14
  have n_d3_8 : allTree chk_43m_big 3 8 = true := allTree_succ_intro n_d2_8 n_d2_12
  have n_d4_0 : allTree chk_43m_big 4 0 = true := allTree_succ_intro n_d3_0 n_d3_8
  exact n_d4_0

private def ksB_43m_sm0 : List (ℕ × ℕ) := [(2, 1), (3, 1), (4, 1), (5, 2), (6, 1), (7, 1), (8, 1), (9, 1), (10, 2), (11, 1), (12, 4), (13, 1), (14, 1), (15, 2), (16, 1), (17, 3), (18, 1), (19, 7), (20, 2), (21, 1), (22, 2), (23, 1), (24, 4), (25, 2), (26, 11), (27, 2), (28, 2), (29, 3), (30, 2), (31, 5), (32, 2), (33, 17)]
private lemma ksB_43m_sm0_sort : strictSorted (ksB_43m_sm0.map Prod.fst) = true := by decide
private lemma ksB_43m_sm0_ok : ksB_43m_sm0.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 43 false kb.2 kb.1) = true := by decide

private def chk_43m_sm0 (j : ℕ) : Bool := checkDRChunk 43 false mac_43m ksB_43m_sm0 16 5 (j * 2 ^ 5)
private lemma dr_43m_sm0_ok : allTree chk_43m_sm0 0 0 = true := by decide

private def ksB_43m_sm1 : List (ℕ × ℕ) := [(34, 3), (35, 2), (36, 4), (37, 2), (38, 7), (39, 3), (40, 27), (41, 3), (42, 2), (43, 5), (44, 2), (45, 9), (46, 3), (47, 46), (48, 4), (49, 2), (50, 6), (51, 3), (52, 11), (53, 4), (54, 100), (55, 5), (56, 3), (57, 7), (58, 3), (59, 14), (60, 4), (62, 5), (63, 3), (64, 8), (65, 4), (66, 17)]
private lemma ksB_43m_sm1_sort : strictSorted (ksB_43m_sm1.map Prod.fst) = true := by decide
private lemma ksB_43m_sm1_ok : ksB_43m_sm1.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 1 * 2 ^ 5)) &&
    checkBmin2048 43 false kb.2 kb.1) = true := by decide

private def chk_43m_sm1 (j : ℕ) : Bool := checkDRChunk 43 false mac_43m ksB_43m_sm1 16 5 (j * 2 ^ 5)
private lemma dr_43m_sm1_c_0 : allTree chk_43m_sm1 0 0 = true := by decide
private lemma dr_43m_sm1_c_1 : allTree chk_43m_sm1 0 1 = true := by decide
private lemma dr_43m_sm1_chunks_ok : allTree chk_43m_sm1 1 0 = true := by
  have n_d1_0 : allTree chk_43m_sm1 1 0 = true := allTree_succ_intro dr_43m_sm1_c_0 dr_43m_sm1_c_1
  exact n_d1_0

private def ksB_43m_sm2 : List (ℕ × ℕ) := [(67, 5), (68, 3), (69, 6), (70, 3), (71, 10), (72, 4), (73, 21), (74, 5), (75, 3), (76, 7), (77, 4), (78, 11), (79, 4), (80, 27), (81, 6), (82, 3), (83, 8), (84, 4), (85, 13), (86, 5), (87, 35), (88, 6), (89, 4), (90, 9), (91, 4), (92, 15), (93, 5), (94, 46), (95, 7), (96, 4), (97, 10), (98, 5)]
private lemma ksB_43m_sm2_sort : strictSorted (ksB_43m_sm2.map Prod.fst) = true := by decide
private lemma ksB_43m_sm2_ok : ksB_43m_sm2.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 43 false kb.2 kb.1) = true := by decide

private def chk_43m_sm2 (j : ℕ) : Bool := checkDRChunk 43 false mac_43m ksB_43m_sm2 16 5 (j * 2 ^ 5)
private lemma dr_43m_sm2_ok : allTree chk_43m_sm2 0 0 = true := by decide

private def ksB_43m_sm3 : List (ℕ × ℕ) := [(99, 17), (100, 6), (101, 65), (102, 8), (103, 4), (104, 11), (105, 5), (106, 20), (107, 6), (108, 100), (109, 8), (110, 5), (111, 12), (112, 6), (113, 23), (114, 7), (115, 189), (116, 9), (117, 5), (118, 14), (119, 6), (120, 27), (121, 8), (123, 10), (124, 5), (125, 15), (126, 6), (127, 32), (128, 8), (129, 5), (130, 11), (131, 6)]
private lemma ksB_43m_sm3_sort : strictSorted (ksB_43m_sm3.map Prod.fst) = true := by decide
private lemma ksB_43m_sm3_ok : ksB_43m_sm3.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 43 false kb.2 kb.1) = true := by decide

private def chk_43m_sm3 (j : ℕ) : Bool := checkDRChunk 43 false mac_43m ksB_43m_sm3 16 5 (j * 2 ^ 5)
private lemma dr_43m_sm3_c_0 : allTree chk_43m_sm3 0 0 = true := by decide
private lemma dr_43m_sm3_c_1 : allTree chk_43m_sm3 0 1 = true := by decide
private lemma dr_43m_sm3_c_2 : allTree chk_43m_sm3 0 2 = true := by decide
private lemma dr_43m_sm3_emp_d0_3 : allTree chk_43m_sm3 0 3 = true := by decide
private lemma dr_43m_sm3_chunks_ok : allTree chk_43m_sm3 2 0 = true := by
  have n_d1_0 : allTree chk_43m_sm3 1 0 = true := allTree_succ_intro dr_43m_sm3_c_0 dr_43m_sm3_c_1
  have n_d1_2 : allTree chk_43m_sm3 1 2 = true := allTree_succ_intro dr_43m_sm3_c_2 dr_43m_sm3_emp_d0_3
  have n_d2_0 : allTree chk_43m_sm3 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0

private def ksB_43m_sm4 : List (ℕ × ℕ) := [(132, 17), (133, 7), (134, 38), (135, 9), (136, 5), (137, 12), (138, 6), (139, 19), (140, 7), (141, 46), (142, 10), (143, 6), (144, 13), (145, 7), (146, 21), (147, 8), (148, 57), (149, 10), (150, 6), (151, 14), (152, 7), (153, 24), (154, 9), (155, 74), (156, 11), (157, 6), (158, 16), (159, 7), (160, 27), (161, 9), (162, 100), (163, 12)]
private lemma ksB_43m_sm4_sort : strictSorted (ksB_43m_sm4.map Prod.fst) = true := by decide
private lemma ksB_43m_sm4_ok : ksB_43m_sm4.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 1 * 2 ^ 5)) &&
    checkBmin2048 43 false kb.2 kb.1) = true := by decide

private def chk_43m_sm4 (j : ℕ) : Bool := checkDRChunk 43 false mac_43m ksB_43m_sm4 16 5 (j * 2 ^ 5)
private lemma dr_43m_sm4_c_0 : allTree chk_43m_sm4 0 0 = true := by decide
private lemma dr_43m_sm4_c_1 : allTree chk_43m_sm4 0 1 = true := by decide
private lemma dr_43m_sm4_chunks_ok : allTree chk_43m_sm4 1 0 = true := by
  have n_d1_0 : allTree chk_43m_sm4 1 0 = true := allTree_succ_intro dr_43m_sm4_c_0 dr_43m_sm4_c_1
  exact n_d1_0

private def ksB_43m_sm5 : List (ℕ × ℕ) := [(164, 7), (165, 17), (166, 8), (167, 31), (168, 10), (169, 147), (170, 13), (171, 7), (172, 19), (173, 8), (174, 35), (175, 10), (176, 262), (177, 14), (178, 7), (179, 20), (180, 9), (181, 40), (182, 11), (184, 15), (185, 8), (186, 22), (187, 9), (188, 46), (189, 12), (190, 7), (191, 16), (192, 8), (193, 25), (194, 10), (195, 54), (196, 13)]
private lemma ksB_43m_sm5_sort : strictSorted (ksB_43m_sm5.map Prod.fst) = true := by decide
private lemma ksB_43m_sm5_ok : ksB_43m_sm5.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 43 false kb.2 kb.1) = true := by decide

private def chk_43m_sm5 (j : ℕ) : Bool := checkDRChunk 43 false mac_43m ksB_43m_sm5 16 5 (j * 2 ^ 5)
private lemma dr_43m_sm5_c_0 : allTree chk_43m_sm5 0 0 = true := by decide
private lemma dr_43m_sm5_c_1 : allTree chk_43m_sm5 0 1 = true := by decide
private lemma dr_43m_sm5_c_2 : allTree chk_43m_sm5 0 2 = true := by decide
private lemma dr_43m_sm5_c_3 : allTree chk_43m_sm5 0 3 = true := by decide
private lemma dr_43m_sm5_c_4 : allTree chk_43m_sm5 0 4 = true := by decide
private lemma dr_43m_sm5_emp_d0_5 : allTree chk_43m_sm5 0 5 = true := by decide
private lemma dr_43m_sm5_emp_d1_6 : allTree chk_43m_sm5 1 6 = true := by decide
private lemma dr_43m_sm5_chunks_ok : allTree chk_43m_sm5 3 0 = true := by
  have n_d1_0 : allTree chk_43m_sm5 1 0 = true := allTree_succ_intro dr_43m_sm5_c_0 dr_43m_sm5_c_1
  have n_d1_2 : allTree chk_43m_sm5 1 2 = true := allTree_succ_intro dr_43m_sm5_c_2 dr_43m_sm5_c_3
  have n_d2_0 : allTree chk_43m_sm5 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_43m_sm5 1 4 = true := allTree_succ_intro dr_43m_sm5_c_4 dr_43m_sm5_emp_d0_5
  have n_d2_4 : allTree chk_43m_sm5 2 4 = true := allTree_succ_intro n_d1_4 dr_43m_sm5_emp_d1_6
  have n_d3_0 : allTree chk_43m_sm5 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  exact n_d3_0

private def ksB_43m_sm6 : List (ℕ × ℕ) := [(197, 7), (198, 17), (199, 9), (200, 27), (201, 10), (202, 65), (203, 13), (204, 8), (205, 18), (206, 9), (207, 30), (208, 11), (209, 79), (210, 14), (211, 8), (212, 20), (213, 10), (214, 33), (215, 12), (216, 100), (217, 15), (218, 8), (219, 21), (220, 10), (221, 37), (222, 12), (223, 132), (224, 16), (225, 9), (226, 23), (227, 11), (228, 41)]
private lemma ksB_43m_sm6_sort : strictSorted (ksB_43m_sm6.map Prod.fst) = true := by decide
private lemma ksB_43m_sm6_ok : ksB_43m_sm6.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 43 false kb.2 kb.1) = true := by decide

private def chk_43m_sm6 (j : ℕ) : Bool := checkDRChunk 43 false mac_43m ksB_43m_sm6 16 5 (j * 2 ^ 5)
private lemma dr_43m_sm6_c_0 : allTree chk_43m_sm6 0 0 = true := by decide
private lemma dr_43m_sm6_c_1 : allTree chk_43m_sm6 0 1 = true := by decide
private lemma dr_43m_sm6_c_2 : allTree chk_43m_sm6 0 2 = true := by decide
private lemma dr_43m_sm6_emp_d0_3 : allTree chk_43m_sm6 0 3 = true := by decide
private lemma dr_43m_sm6_chunks_ok : allTree chk_43m_sm6 2 0 = true := by
  have n_d1_0 : allTree chk_43m_sm6 1 0 = true := allTree_succ_intro dr_43m_sm6_c_0 dr_43m_sm6_c_1
  have n_d1_2 : allTree chk_43m_sm6 1 2 = true := allTree_succ_intro dr_43m_sm6_c_2 dr_43m_sm6_emp_d0_3
  have n_d2_0 : allTree chk_43m_sm6 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0

private def ksB_43m_sm7 : List (ℕ × ℕ) := [(229, 13), (230, 189), (231, 17), (232, 9), (233, 25), (234, 11), (235, 46), (236, 14), (237, 322), (238, 18), (239, 10), (240, 27), (241, 12), (242, 53), (243, 15), (245, 19), (246, 10), (247, 29), (248, 12), (249, 60), (250, 15)]
private lemma ksB_43m_sm7_sort : strictSorted (ksB_43m_sm7.map Prod.fst) = true := by decide
private lemma ksB_43m_sm7_ok : ksB_43m_sm7.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 43 false kb.2 kb.1) = true := by decide

private def chk_43m_sm7 (j : ℕ) : Bool := checkDRChunk 43 false mac_43m ksB_43m_sm7 16 5 (j * 2 ^ 5)
private lemma dr_43m_sm7_c_0 : allTree chk_43m_sm7 0 0 = true := by decide
private lemma dr_43m_sm7_c_1 : allTree chk_43m_sm7 0 1 = true := by decide
private lemma dr_43m_sm7_c_2 : allTree chk_43m_sm7 0 2 = true := by decide
private lemma dr_43m_sm7_c_3 : allTree chk_43m_sm7 0 3 = true := by decide
private lemma dr_43m_sm7_c_4 : allTree chk_43m_sm7 0 4 = true := by decide
private lemma dr_43m_sm7_c_5 : allTree chk_43m_sm7 0 5 = true := by decide
private lemma dr_43m_sm7_emp_d1_6 : allTree chk_43m_sm7 1 6 = true := by decide
private lemma dr_43m_sm7_chunks_ok : allTree chk_43m_sm7 3 0 = true := by
  have n_d1_0 : allTree chk_43m_sm7 1 0 = true := allTree_succ_intro dr_43m_sm7_c_0 dr_43m_sm7_c_1
  have n_d1_2 : allTree chk_43m_sm7 1 2 = true := allTree_succ_intro dr_43m_sm7_c_2 dr_43m_sm7_c_3
  have n_d2_0 : allTree chk_43m_sm7 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_43m_sm7 1 4 = true := allTree_succ_intro dr_43m_sm7_c_4 dr_43m_sm7_c_5
  have n_d2_4 : allTree chk_43m_sm7 2 4 = true := allTree_succ_intro n_d1_4 dr_43m_sm7_emp_d1_6
  have n_d3_0 : allTree chk_43m_sm7 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  exact n_d3_0
private def cov_43m_fn : ℕ → Bool := checkKsCover 2 250 [ksB_43m_big, ksB_43m_sm0, ksB_43m_sm1, ksB_43m_sm2, ksB_43m_sm3, ksB_43m_sm4, ksB_43m_sm5, ksB_43m_sm6, ksB_43m_sm7]
private lemma cov_43m_c0 : allTree cov_43m_fn 6 0 = true := by decide
private lemma cov_43m_c1 : allTree cov_43m_fn 6 64 = true := by decide
private lemma cov_43m_c2 : allTree cov_43m_fn 6 128 = true := by decide
private lemma cov_43m_c3 : allTree cov_43m_fn 6 192 = true := by decide
private lemma cov_43m_c4 : allTree cov_43m_fn 6 256 = true := by decide
private lemma cov_43m_c5 : allTree cov_43m_fn 6 320 = true := by decide
private lemma cov_43m_c6 : allTree cov_43m_fn 6 384 = true := by decide
private lemma cov_43m_c7 : allTree cov_43m_fn 6 448 = true := by decide

private lemma cov_43m_ok : allTree cov_43m_fn 9 0 = true := by
  have g0 := allTree_succ_intro cov_43m_c0 cov_43m_c1
  have g1 := allTree_succ_intro cov_43m_c2 cov_43m_c3
  have g2 := allTree_succ_intro cov_43m_c4 cov_43m_c5
  have g3 := allTree_succ_intro cov_43m_c6 cov_43m_c7
  exact allTree_succ_intro (allTree_succ_intro g0 g1) (allTree_succ_intro g2 g3)


private lemma dr_43m_range_empty :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 43 (-1) k → False := by
  intro k hk_lo hk_hi c
  obtain ⟨L, hL_mem, ⟨k', B⟩, hkb_mem, hfst⟩ :=
    checkKsCover_mem (sublists := [ksB_43m_big, ksB_43m_sm0, ksB_43m_sm1, ksB_43m_sm2, ksB_43m_sm3, ksB_43m_sm4, ksB_43m_sm5, ksB_43m_sm6, ksB_43m_sm7]) cov_43m_ok hk_lo hk_hi (by omega)
  dsimp at hfst; subst hfst
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL_mem
  rcases hL_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkDRList_sound (a := 43) (k_hi := 250) (dOdd := 5) (dChunks := 4)
      (b := (-1)) (macT := mac_43m) (ksB := ksB_43m_big) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_43m check_mac_43m ksB_43m_big_sort ksB_43m_big_ok dr_43m_big_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 43) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := (-1)) (macT := mac_43m) (ksB := ksB_43m_sm0) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_43m check_mac_43m ksB_43m_sm0_sort ksB_43m_sm0_ok dr_43m_sm0_ok hkb_mem c
  · exact checkDRList_sound (a := 43) (k_hi := 250) (dOdd := 5) (dChunks := 1)
      (b := (-1)) (macT := mac_43m) (ksB := ksB_43m_sm1) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_43m check_mac_43m ksB_43m_sm1_sort ksB_43m_sm1_ok dr_43m_sm1_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 43) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := (-1)) (macT := mac_43m) (ksB := ksB_43m_sm2) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_43m check_mac_43m ksB_43m_sm2_sort ksB_43m_sm2_ok dr_43m_sm2_ok hkb_mem c
  · exact checkDRList_sound (a := 43) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := (-1)) (macT := mac_43m) (ksB := ksB_43m_sm3) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_43m check_mac_43m ksB_43m_sm3_sort ksB_43m_sm3_ok dr_43m_sm3_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 43) (k_hi := 250) (dOdd := 5) (dChunks := 1)
      (b := (-1)) (macT := mac_43m) (ksB := ksB_43m_sm4) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_43m check_mac_43m ksB_43m_sm4_sort ksB_43m_sm4_ok dr_43m_sm4_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 43) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := (-1)) (macT := mac_43m) (ksB := ksB_43m_sm5) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_43m check_mac_43m ksB_43m_sm5_sort ksB_43m_sm5_ok dr_43m_sm5_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 43) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := (-1)) (macT := mac_43m) (ksB := ksB_43m_sm6) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_43m check_mac_43m ksB_43m_sm6_sort ksB_43m_sm6_ok dr_43m_sm6_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 43) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := (-1)) (macT := mac_43m) (ksB := ksB_43m_sm7) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_43m check_mac_43m ksB_43m_sm7_sort ksB_43m_sm7_ok dr_43m_sm7_chunks_ok hkb_mem c

private def mac_45p (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) ((4, 8201250, 32783)) ((4, 8201250, 96953))) (cond (Nat.ble r 6) ((5, 369056250, 7241659)) ((3, 729000, 20003)))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) ((2, 16200, 571)) ((3, 182250, 7853))) (cond (Nat.ble r 14) ((4, 32805000, 1668859)) ((2, 64800, 3803))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) ((4, 32805000, 2181443)) ((2, 4050, 301))) (cond (Nat.ble r 22) ((3, 729000, 59867)) ((3, 364500, 32783)))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) ((4, 8201250, 801653)) ((1, 180, 19))) (cond (Nat.ble r 30) ((5, 738112500, 83681359)) ((5, 738112500, 89450843)))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) ((4, 8201250, 1057939)) ((4, 8201250, 1122109))) (cond (Nat.ble r 38) ((3, 1458000, 210859)) ((2, 32400, 4939)))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) ((2, 4050, 649)) ((2, 16200, 2723))) (cond (Nat.ble r 46) ((4, 8201250, 1442371)) ((5, 369056250, 67791443))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) ((4, 8201250, 1570517)) ((4, 8201250, 1634693))) (cond (Nat.ble r 54) ((2, 129600, 26843)) ((3, 182250, 39173)))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) ((4, 8201250, 1826809)) ((1, 360, 83))) (cond (Nat.ble r 62) ((5, 1476225000, 351890843)) ((5, 369056250, 90857453))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) ((3, 182250, 46291)) ((3, 182250, 47717))) (cond (Nat.ble r 70) ((5, 738112500, 199011443)) ((5, 369056250, 102390593)))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) ((4, 8201250, 2339393)) ((2, 4050, 1187))) (cond (Nat.ble r 78) ((6, 16607531250, 4996742693)) ((4, 8201250, 2531633))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) ((6, 16607531250, 5256238343)) ((2, 8100, 2627))) (cond (Nat.ble r 86) ((5, 369056250, 122571743)) ((2, 16200, 5507)))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) ((3, 182250, 63377)) ((0, 256, 91))) (cond (Nat.ble r 94) ((4, 65610000, 23840843)) ((4, 32805000, 12176843)))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) ((4, 16402500, 6216503)) ((4, 16402500, 6344843))) (cond (Nat.ble r 102) ((5, 369056250, 145637753)) ((4, 8201250, 3300503)))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) ((2, 8100, 3323)) ((4, 8201250, 3428843))) (cond (Nat.ble r 110) ((4, 16402500, 6985367)) ((4, 8201250, 3556789))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) ((4, 16402500, 7241659)) ((3, 182250, 81889))) (cond (Nat.ble r 118) ((4, 8201250, 3748973)) ((2, 4050, 1883)))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) ((4, 16402500, 7754243)) ((3, 182250, 87593))) (cond (Nat.ble r 126) ((7, 747338906250, 364979465843)) ((4, 8201250, 4069367)))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) ((3, 364500, 183707)) ((3, 364500, 186559))) (cond (Nat.ble r 134) ((4, 32805000, 17046203)) ((4, 8201250, 4325659)))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) ((3, 182250, 97549)) ((2, 8100, 4399))) (cond (Nat.ble r 142) ((5, 369056250, 203302789)) ((3, 182250, 101821))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) ((5, 369056250, 209069359)) ((1, 1440, 827))) (cond (Nat.ble r 150) ((4, 8201250, 4774129)) ((4, 8201250, 4838243)))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) ((3, 364500, 217879)) ((2, 4050, 2453))) (cond (Nat.ble r 158) ((6, 16607531250, 10186596203)) ((6, 16607531250, 10316409593)))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) ((3, 729000, 458539)) ((3, 729000, 464243))) (cond (Nat.ble r 166) ((4, 8201250, 5286707)) ((3, 182250, 118907)))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) ((1, 5760, 3803)) ((3, 182250, 121759))) (cond (Nat.ble r 174) ((3, 2916000, 1970843)) ((4, 16402500, 11214203))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) ((3, 1458000, 1008203)) ((3, 364500, 254903))) (cond (Nat.ble r 182) ((3, 182250, 128873)) ((2, 8100, 5791)))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) ((3, 729000, 526883)) ((2, 4050, 2959))) (cond (Nat.ble r 190) ((6, 16607531250, 12262537609)) ((4, 16402500, 12239359))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) ((2, 64800, 48859)) ((2, 32400, 24683))) (cond (Nat.ble r 198) ((6, 16607531250, 12781523093)) ((4, 16402500, 12751943)))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) ((3, 364500, 286223)) ((1, 720, 571))) (cond (Nat.ble r 206) ((5, 738112500, 591133703)) ((3, 364500, 294767))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) ((5, 738112500, 602666843)) ((3, 182250, 150233))) (cond (Nat.ble r 214) ((4, 16402500, 13648883)) ((3, 182250, 153079)))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) ((2, 32400, 27467)) ((1, 90, 77))) (cond (Nat.ble r 222) ((5, 369056250, 318632867)) ((5, 369056250, 321517609)))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) ((5, 369056250, 324399443)) ((5, 369056250, 327287093))) (cond (Nat.ble r 230) ((4, 16402500, 14674039)) ((3, 364500, 328939)))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) ((3, 182250, 165893)) ((3, 364500, 334643))) (cond (Nat.ble r 238) ((5, 369056250, 341698883)) ((3, 729000, 680659))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) ((5, 369056250, 347465453)) ((2, 16200, 15379))) (cond (Nat.ble r 246) ((3, 364500, 348871)) ((1, 2880, 2779)))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) ((5, 369056250, 358998593)) ((2, 8100, 7943))) (cond (Nat.ble r 254) ((6, 33215062500, 32828840843)) ((3, 1458000, 1452443))))))))
private lemma check_mac_45p : checkMacTable 45 true mac_45p = true := by decide
private lemma hpow_45p : fastPowR 45 10 250 < (((2 ^ 256) ^ 2) ^ 2) ^ 2 := by decide


private def ksB_45p_big : List (ℕ × ℕ) := [(185, 827), (246, 1906)]
private lemma ksB_45p_big_sort : strictSorted (ksB_45p_big.map Prod.fst) = true := by decide
private lemma ksB_45p_big_ok : ksB_45p_big.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 5 * 2 ^ 5)) &&
    checkBmin2048 45 true kb.2 kb.1) = true := by decide

private def chk_45p_big (j : ℕ) : Bool := checkDRChunk 45 true mac_45p ksB_45p_big 16 5 (j * 2 ^ 5)
private lemma dr_45p_big_c_0 : allTree chk_45p_big 0 0 = true := by decide
private lemma dr_45p_big_c_1 : allTree chk_45p_big 0 1 = true := by decide
private lemma dr_45p_big_c_2 : allTree chk_45p_big 0 2 = true := by decide
private lemma dr_45p_big_c_3 : allTree chk_45p_big 0 3 = true := by decide
private lemma dr_45p_big_c_4 : allTree chk_45p_big 0 4 = true := by decide
private lemma dr_45p_big_c_5 : allTree chk_45p_big 0 5 = true := by decide
private lemma dr_45p_big_c_6 : allTree chk_45p_big 0 6 = true := by decide
private lemma dr_45p_big_c_7 : allTree chk_45p_big 0 7 = true := by decide
private lemma dr_45p_big_c_8 : allTree chk_45p_big 0 8 = true := by decide
private lemma dr_45p_big_c_9 : allTree chk_45p_big 0 9 = true := by decide
private lemma dr_45p_big_c_10 : allTree chk_45p_big 0 10 = true := by decide
private lemma dr_45p_big_c_11 : allTree chk_45p_big 0 11 = true := by decide
private lemma dr_45p_big_c_12 : allTree chk_45p_big 0 12 = true := by decide
private lemma dr_45p_big_c_13 : allTree chk_45p_big 0 13 = true := by decide
private lemma dr_45p_big_c_14 : allTree chk_45p_big 0 14 = true := by decide
private lemma dr_45p_big_c_15 : allTree chk_45p_big 0 15 = true := by decide
private lemma dr_45p_big_c_16 : allTree chk_45p_big 0 16 = true := by decide
private lemma dr_45p_big_c_17 : allTree chk_45p_big 0 17 = true := by decide
private lemma dr_45p_big_c_18 : allTree chk_45p_big 0 18 = true := by decide
private lemma dr_45p_big_c_19 : allTree chk_45p_big 0 19 = true := by decide
private lemma dr_45p_big_c_20 : allTree chk_45p_big 0 20 = true := by decide
private lemma dr_45p_big_c_21 : allTree chk_45p_big 0 21 = true := by decide
private lemma dr_45p_big_c_22 : allTree chk_45p_big 0 22 = true := by decide
private lemma dr_45p_big_c_23 : allTree chk_45p_big 0 23 = true := by decide
private lemma dr_45p_big_c_24 : allTree chk_45p_big 0 24 = true := by decide
private lemma dr_45p_big_c_25 : allTree chk_45p_big 0 25 = true := by decide
private lemma dr_45p_big_c_26 : allTree chk_45p_big 0 26 = true := by decide
private lemma dr_45p_big_c_27 : allTree chk_45p_big 0 27 = true := by decide
private lemma dr_45p_big_c_28 : allTree chk_45p_big 0 28 = true := by decide
private lemma dr_45p_big_c_29 : allTree chk_45p_big 0 29 = true := by decide
private lemma dr_45p_big_emp_d1_30 : allTree chk_45p_big 1 30 = true := by decide
private lemma dr_45p_big_chunks_ok : allTree chk_45p_big 5 0 = true := by
  have n_d1_0 : allTree chk_45p_big 1 0 = true := allTree_succ_intro dr_45p_big_c_0 dr_45p_big_c_1
  have n_d1_2 : allTree chk_45p_big 1 2 = true := allTree_succ_intro dr_45p_big_c_2 dr_45p_big_c_3
  have n_d2_0 : allTree chk_45p_big 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_45p_big 1 4 = true := allTree_succ_intro dr_45p_big_c_4 dr_45p_big_c_5
  have n_d1_6 : allTree chk_45p_big 1 6 = true := allTree_succ_intro dr_45p_big_c_6 dr_45p_big_c_7
  have n_d2_4 : allTree chk_45p_big 2 4 = true := allTree_succ_intro n_d1_4 n_d1_6
  have n_d3_0 : allTree chk_45p_big 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  have n_d1_8 : allTree chk_45p_big 1 8 = true := allTree_succ_intro dr_45p_big_c_8 dr_45p_big_c_9
  have n_d1_10 : allTree chk_45p_big 1 10 = true := allTree_succ_intro dr_45p_big_c_10 dr_45p_big_c_11
  have n_d2_8 : allTree chk_45p_big 2 8 = true := allTree_succ_intro n_d1_8 n_d1_10
  have n_d1_12 : allTree chk_45p_big 1 12 = true := allTree_succ_intro dr_45p_big_c_12 dr_45p_big_c_13
  have n_d1_14 : allTree chk_45p_big 1 14 = true := allTree_succ_intro dr_45p_big_c_14 dr_45p_big_c_15
  have n_d2_12 : allTree chk_45p_big 2 12 = true := allTree_succ_intro n_d1_12 n_d1_14
  have n_d3_8 : allTree chk_45p_big 3 8 = true := allTree_succ_intro n_d2_8 n_d2_12
  have n_d4_0 : allTree chk_45p_big 4 0 = true := allTree_succ_intro n_d3_0 n_d3_8
  have n_d1_16 : allTree chk_45p_big 1 16 = true := allTree_succ_intro dr_45p_big_c_16 dr_45p_big_c_17
  have n_d1_18 : allTree chk_45p_big 1 18 = true := allTree_succ_intro dr_45p_big_c_18 dr_45p_big_c_19
  have n_d2_16 : allTree chk_45p_big 2 16 = true := allTree_succ_intro n_d1_16 n_d1_18
  have n_d1_20 : allTree chk_45p_big 1 20 = true := allTree_succ_intro dr_45p_big_c_20 dr_45p_big_c_21
  have n_d1_22 : allTree chk_45p_big 1 22 = true := allTree_succ_intro dr_45p_big_c_22 dr_45p_big_c_23
  have n_d2_20 : allTree chk_45p_big 2 20 = true := allTree_succ_intro n_d1_20 n_d1_22
  have n_d3_16 : allTree chk_45p_big 3 16 = true := allTree_succ_intro n_d2_16 n_d2_20
  have n_d1_24 : allTree chk_45p_big 1 24 = true := allTree_succ_intro dr_45p_big_c_24 dr_45p_big_c_25
  have n_d1_26 : allTree chk_45p_big 1 26 = true := allTree_succ_intro dr_45p_big_c_26 dr_45p_big_c_27
  have n_d2_24 : allTree chk_45p_big 2 24 = true := allTree_succ_intro n_d1_24 n_d1_26
  have n_d1_28 : allTree chk_45p_big 1 28 = true := allTree_succ_intro dr_45p_big_c_28 dr_45p_big_c_29
  have n_d2_28 : allTree chk_45p_big 2 28 = true := allTree_succ_intro n_d1_28 dr_45p_big_emp_d1_30
  have n_d3_24 : allTree chk_45p_big 3 24 = true := allTree_succ_intro n_d2_24 n_d2_28
  have n_d4_16 : allTree chk_45p_big 4 16 = true := allTree_succ_intro n_d3_16 n_d3_24
  have n_d5_0 : allTree chk_45p_big 5 0 = true := allTree_succ_intro n_d4_0 n_d4_16
  exact n_d5_0

private def ksB_45p_sm0 : List (ℕ × ℕ) := [(2, 4), (3, 1), (4, 4), (5, 1), (6, 4), (7, 1), (8, 4), (9, 1), (10, 4), (11, 1), (12, 4), (13, 1), (14, 4), (15, 1), (16, 4), (17, 1), (18, 4), (19, 1), (20, 4), (21, 1), (22, 4), (23, 2), (24, 4), (25, 2), (26, 4), (27, 2), (28, 4), (29, 2), (30, 4), (31, 2), (32, 4), (33, 2)]
private lemma ksB_45p_sm0_sort : strictSorted (ksB_45p_sm0.map Prod.fst) = true := by decide
private lemma ksB_45p_sm0_ok : ksB_45p_sm0.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 45 true kb.2 kb.1) = true := by decide

private def chk_45p_sm0 (j : ℕ) : Bool := checkDRChunk 45 true mac_45p ksB_45p_sm0 16 5 (j * 2 ^ 5)
private lemma dr_45p_sm0_ok : allTree chk_45p_sm0 0 0 = true := by decide

private def ksB_45p_sm1 : List (ℕ × ℕ) := [(34, 4), (35, 2), (36, 4), (37, 2), (38, 4), (39, 2), (40, 4), (41, 2), (42, 4), (43, 2), (44, 4), (45, 2), (46, 4), (47, 2), (48, 4), (49, 2), (50, 4), (51, 2), (52, 4), (53, 2), (54, 4), (55, 2), (56, 4), (57, 2), (58, 4), (59, 2), (60, 4), (61, 2), (62, 4), (63, 153), (64, 4), (65, 71)]
private lemma ksB_45p_sm1_sort : strictSorted (ksB_45p_sm1.map Prod.fst) = true := by decide
private lemma ksB_45p_sm1_ok : ksB_45p_sm1.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 45 true kb.2 kb.1) = true := by decide

private def chk_45p_sm1 (j : ℕ) : Bool := checkDRChunk 45 true mac_45p ksB_45p_sm1 16 5 (j * 2 ^ 5)
private lemma dr_45p_sm1_c_0 : allTree chk_45p_sm1 0 0 = true := by decide
private lemma dr_45p_sm1_c_1 : allTree chk_45p_sm1 0 1 = true := by decide
private lemma dr_45p_sm1_c_2 : allTree chk_45p_sm1 0 2 = true := by decide
private lemma dr_45p_sm1_emp_d0_3 : allTree chk_45p_sm1 0 3 = true := by decide
private lemma dr_45p_sm1_chunks_ok : allTree chk_45p_sm1 2 0 = true := by
  have n_d1_0 : allTree chk_45p_sm1 1 0 = true := allTree_succ_intro dr_45p_sm1_c_0 dr_45p_sm1_c_1
  have n_d1_2 : allTree chk_45p_sm1 1 2 = true := allTree_succ_intro dr_45p_sm1_c_2 dr_45p_sm1_emp_d0_3
  have n_d2_0 : allTree chk_45p_sm1 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0

private def ksB_45p_sm2 : List (ℕ × ℕ) := [(66, 4), (67, 47), (68, 4), (69, 36), (70, 4), (71, 30), (72, 4), (73, 25), (74, 4), (75, 22), (76, 4), (77, 20), (78, 4), (79, 18), (80, 4), (81, 17), (82, 4), (83, 16), (84, 4), (85, 15), (86, 4), (87, 14), (88, 4), (89, 13), (90, 4), (91, 13), (92, 4), (93, 12), (94, 4), (95, 12), (96, 4), (97, 11)]
private lemma ksB_45p_sm2_sort : strictSorted (ksB_45p_sm2.map Prod.fst) = true := by decide
private lemma ksB_45p_sm2_ok : ksB_45p_sm2.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 45 true kb.2 kb.1) = true := by decide

private def chk_45p_sm2 (j : ℕ) : Bool := checkDRChunk 45 true mac_45p ksB_45p_sm2 16 5 (j * 2 ^ 5)
private lemma dr_45p_sm2_ok : allTree chk_45p_sm2 0 0 = true := by decide

private def ksB_45p_sm3 : List (ℕ × ℕ) := [(98, 4), (99, 11), (100, 4), (101, 11), (102, 4), (103, 10), (104, 4), (105, 10), (106, 4), (107, 10), (108, 4), (109, 9), (110, 4), (111, 9), (112, 4), (113, 9), (114, 4), (115, 9), (116, 4), (117, 9), (118, 4), (119, 9), (120, 4), (121, 8), (122, 4), (123, 8), (124, 390), (125, 8), (126, 153), (127, 8), (128, 96), (129, 8)]
private lemma ksB_45p_sm3_sort : strictSorted (ksB_45p_sm3.map Prod.fst) = true := by decide
private lemma ksB_45p_sm3_ok : ksB_45p_sm3.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 45 true kb.2 kb.1) = true := by decide

private def chk_45p_sm3 (j : ℕ) : Bool := checkDRChunk 45 true mac_45p ksB_45p_sm3 16 5 (j * 2 ^ 5)
private lemma dr_45p_sm3_c_0 : allTree chk_45p_sm3 0 0 = true := by decide
private lemma dr_45p_sm3_c_1 : allTree chk_45p_sm3 0 1 = true := by decide
private lemma dr_45p_sm3_c_2 : allTree chk_45p_sm3 0 2 = true := by decide
private lemma dr_45p_sm3_c_3 : allTree chk_45p_sm3 0 3 = true := by decide
private lemma dr_45p_sm3_c_4 : allTree chk_45p_sm3 0 4 = true := by decide
private lemma dr_45p_sm3_c_5 : allTree chk_45p_sm3 0 5 = true := by decide
private lemma dr_45p_sm3_c_6 : allTree chk_45p_sm3 0 6 = true := by decide
private lemma dr_45p_sm3_emp_d0_7 : allTree chk_45p_sm3 0 7 = true := by decide
private lemma dr_45p_sm3_chunks_ok : allTree chk_45p_sm3 3 0 = true := by
  have n_d1_0 : allTree chk_45p_sm3 1 0 = true := allTree_succ_intro dr_45p_sm3_c_0 dr_45p_sm3_c_1
  have n_d1_2 : allTree chk_45p_sm3 1 2 = true := allTree_succ_intro dr_45p_sm3_c_2 dr_45p_sm3_c_3
  have n_d2_0 : allTree chk_45p_sm3 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_45p_sm3 1 4 = true := allTree_succ_intro dr_45p_sm3_c_4 dr_45p_sm3_c_5
  have n_d1_6 : allTree chk_45p_sm3 1 6 = true := allTree_succ_intro dr_45p_sm3_c_6 dr_45p_sm3_emp_d0_7
  have n_d2_4 : allTree chk_45p_sm3 2 4 = true := allTree_succ_intro n_d1_4 n_d1_6
  have n_d3_0 : allTree chk_45p_sm3 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  exact n_d3_0

private def ksB_45p_sm4 : List (ℕ × ℕ) := [(130, 71), (131, 8), (132, 57), (133, 8), (134, 47), (135, 8), (136, 41), (137, 8), (138, 36), (139, 8), (140, 32), (141, 7), (142, 30), (143, 7), (144, 27), (145, 7), (146, 25), (147, 7), (148, 24), (149, 7), (150, 22), (151, 7), (152, 21), (153, 7), (154, 20), (155, 7), (156, 19), (157, 7), (158, 18), (159, 7), (160, 17), (161, 7)]
private lemma ksB_45p_sm4_sort : strictSorted (ksB_45p_sm4.map Prod.fst) = true := by decide
private lemma ksB_45p_sm4_ok : ksB_45p_sm4.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 1 * 2 ^ 5)) &&
    checkBmin2048 45 true kb.2 kb.1) = true := by decide

private def chk_45p_sm4 (j : ℕ) : Bool := checkDRChunk 45 true mac_45p ksB_45p_sm4 16 5 (j * 2 ^ 5)
private lemma dr_45p_sm4_c_0 : allTree chk_45p_sm4 0 0 = true := by decide
private lemma dr_45p_sm4_c_1 : allTree chk_45p_sm4 0 1 = true := by decide
private lemma dr_45p_sm4_chunks_ok : allTree chk_45p_sm4 1 0 = true := by
  have n_d1_0 : allTree chk_45p_sm4 1 0 = true := allTree_succ_intro dr_45p_sm4_c_0 dr_45p_sm4_c_1
  exact n_d1_0

private def ksB_45p_sm5 : List (ℕ × ℕ) := [(162, 17), (163, 7), (164, 16), (165, 7), (166, 16), (167, 7), (168, 15), (169, 7), (170, 15), (171, 7), (172, 14), (173, 7), (174, 14), (175, 7), (176, 13), (177, 7), (178, 13), (179, 6), (180, 13), (181, 6), (182, 13), (183, 6), (184, 12), (186, 12), (187, 256), (188, 12), (189, 153), (190, 12), (191, 110), (192, 11), (193, 86), (194, 11)]
private lemma ksB_45p_sm5_sort : strictSorted (ksB_45p_sm5.map Prod.fst) = true := by decide
private lemma ksB_45p_sm5_ok : ksB_45p_sm5.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 45 true kb.2 kb.1) = true := by decide

private def chk_45p_sm5 (j : ℕ) : Bool := checkDRChunk 45 true mac_45p ksB_45p_sm5 16 5 (j * 2 ^ 5)
private lemma dr_45p_sm5_c_0 : allTree chk_45p_sm5 0 0 = true := by decide
private lemma dr_45p_sm5_c_1 : allTree chk_45p_sm5 0 1 = true := by decide
private lemma dr_45p_sm5_c_2 : allTree chk_45p_sm5 0 2 = true := by decide
private lemma dr_45p_sm5_c_3 : allTree chk_45p_sm5 0 3 = true := by decide
private lemma dr_45p_sm5_chunks_ok : allTree chk_45p_sm5 2 0 = true := by
  have n_d1_0 : allTree chk_45p_sm5 1 0 = true := allTree_succ_intro dr_45p_sm5_c_0 dr_45p_sm5_c_1
  have n_d1_2 : allTree chk_45p_sm5 1 2 = true := allTree_succ_intro dr_45p_sm5_c_2 dr_45p_sm5_c_3
  have n_d2_0 : allTree chk_45p_sm5 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0

private def ksB_45p_sm6 : List (ℕ × ℕ) := [(195, 71), (196, 11), (197, 61), (198, 11), (199, 53), (200, 11), (201, 47), (202, 11), (203, 43), (204, 10), (205, 39), (206, 10), (207, 36), (208, 10), (209, 34), (210, 10), (211, 31), (212, 10), (213, 30), (214, 10), (215, 28), (216, 10), (217, 26), (218, 9), (219, 25), (220, 9), (221, 24), (222, 9), (223, 23), (224, 9), (225, 22), (226, 9)]
private lemma ksB_45p_sm6_sort : strictSorted (ksB_45p_sm6.map Prod.fst) = true := by decide
private lemma ksB_45p_sm6_ok : ksB_45p_sm6.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 1 * 2 ^ 5)) &&
    checkBmin2048 45 true kb.2 kb.1) = true := by decide

private def chk_45p_sm6 (j : ℕ) : Bool := checkDRChunk 45 true mac_45p ksB_45p_sm6 16 5 (j * 2 ^ 5)
private lemma dr_45p_sm6_c_0 : allTree chk_45p_sm6 0 0 = true := by decide
private lemma dr_45p_sm6_c_1 : allTree chk_45p_sm6 0 1 = true := by decide
private lemma dr_45p_sm6_chunks_ok : allTree chk_45p_sm6 1 0 = true := by
  have n_d1_0 : allTree chk_45p_sm6 1 0 = true := allTree_succ_intro dr_45p_sm6_c_0 dr_45p_sm6_c_1
  exact n_d1_0

private def ksB_45p_sm7 : List (ℕ × ℕ) := [(227, 21), (228, 9), (229, 21), (230, 9), (231, 20), (232, 9), (233, 19), (234, 9), (235, 19), (236, 9), (237, 18), (238, 9), (239, 18), (240, 9), (241, 17), (242, 8), (243, 17), (244, 8), (245, 16), (247, 16), (248, 390), (249, 16), (250, 219)]
private lemma ksB_45p_sm7_sort : strictSorted (ksB_45p_sm7.map Prod.fst) = true := by decide
private lemma ksB_45p_sm7_ok : ksB_45p_sm7.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 45 true kb.2 kb.1) = true := by decide

private def chk_45p_sm7 (j : ℕ) : Bool := checkDRChunk 45 true mac_45p ksB_45p_sm7 16 5 (j * 2 ^ 5)
private lemma dr_45p_sm7_c_0 : allTree chk_45p_sm7 0 0 = true := by decide
private lemma dr_45p_sm7_c_1 : allTree chk_45p_sm7 0 1 = true := by decide
private lemma dr_45p_sm7_c_2 : allTree chk_45p_sm7 0 2 = true := by decide
private lemma dr_45p_sm7_c_3 : allTree chk_45p_sm7 0 3 = true := by decide
private lemma dr_45p_sm7_c_4 : allTree chk_45p_sm7 0 4 = true := by decide
private lemma dr_45p_sm7_c_5 : allTree chk_45p_sm7 0 5 = true := by decide
private lemma dr_45p_sm7_c_6 : allTree chk_45p_sm7 0 6 = true := by decide
private lemma dr_45p_sm7_emp_d0_7 : allTree chk_45p_sm7 0 7 = true := by decide
private lemma dr_45p_sm7_chunks_ok : allTree chk_45p_sm7 3 0 = true := by
  have n_d1_0 : allTree chk_45p_sm7 1 0 = true := allTree_succ_intro dr_45p_sm7_c_0 dr_45p_sm7_c_1
  have n_d1_2 : allTree chk_45p_sm7 1 2 = true := allTree_succ_intro dr_45p_sm7_c_2 dr_45p_sm7_c_3
  have n_d2_0 : allTree chk_45p_sm7 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_45p_sm7 1 4 = true := allTree_succ_intro dr_45p_sm7_c_4 dr_45p_sm7_c_5
  have n_d1_6 : allTree chk_45p_sm7 1 6 = true := allTree_succ_intro dr_45p_sm7_c_6 dr_45p_sm7_emp_d0_7
  have n_d2_4 : allTree chk_45p_sm7 2 4 = true := allTree_succ_intro n_d1_4 n_d1_6
  have n_d3_0 : allTree chk_45p_sm7 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  exact n_d3_0
private def cov_45p_fn : ℕ → Bool := checkKsCover 2 250 [ksB_45p_big, ksB_45p_sm0, ksB_45p_sm1, ksB_45p_sm2, ksB_45p_sm3, ksB_45p_sm4, ksB_45p_sm5, ksB_45p_sm6, ksB_45p_sm7]
private lemma cov_45p_c0 : allTree cov_45p_fn 6 0 = true := by decide
private lemma cov_45p_c1 : allTree cov_45p_fn 6 64 = true := by decide
private lemma cov_45p_c2 : allTree cov_45p_fn 6 128 = true := by decide
private lemma cov_45p_c3 : allTree cov_45p_fn 6 192 = true := by decide
private lemma cov_45p_c4 : allTree cov_45p_fn 6 256 = true := by decide
private lemma cov_45p_c5 : allTree cov_45p_fn 6 320 = true := by decide
private lemma cov_45p_c6 : allTree cov_45p_fn 6 384 = true := by decide
private lemma cov_45p_c7 : allTree cov_45p_fn 6 448 = true := by decide

private lemma cov_45p_ok : allTree cov_45p_fn 9 0 = true := by
  have g0 := allTree_succ_intro cov_45p_c0 cov_45p_c1
  have g1 := allTree_succ_intro cov_45p_c2 cov_45p_c3
  have g2 := allTree_succ_intro cov_45p_c4 cov_45p_c5
  have g3 := allTree_succ_intro cov_45p_c6 cov_45p_c7
  exact allTree_succ_intro (allTree_succ_intro g0 g1) (allTree_succ_intro g2 g3)


private lemma dr_45p_range_empty :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 45 1 k → False := by
  intro k hk_lo hk_hi c
  obtain ⟨L, hL_mem, ⟨k', B⟩, hkb_mem, hfst⟩ :=
    checkKsCover_mem (sublists := [ksB_45p_big, ksB_45p_sm0, ksB_45p_sm1, ksB_45p_sm2, ksB_45p_sm3, ksB_45p_sm4, ksB_45p_sm5, ksB_45p_sm6, ksB_45p_sm7]) cov_45p_ok hk_lo hk_hi (by omega)
  dsimp at hfst; subst hfst
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL_mem
  rcases hL_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkDRList_sound (a := 45) (k_hi := 250) (dOdd := 5) (dChunks := 5)
      (b := 1) (macT := mac_45p) (ksB := ksB_45p_big) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_45p check_mac_45p ksB_45p_big_sort ksB_45p_big_ok dr_45p_big_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 45) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := 1) (macT := mac_45p) (ksB := ksB_45p_sm0) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_45p check_mac_45p ksB_45p_sm0_sort ksB_45p_sm0_ok dr_45p_sm0_ok hkb_mem c
  · exact checkDRList_sound (a := 45) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := 1) (macT := mac_45p) (ksB := ksB_45p_sm1) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_45p check_mac_45p ksB_45p_sm1_sort ksB_45p_sm1_ok dr_45p_sm1_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 45) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := 1) (macT := mac_45p) (ksB := ksB_45p_sm2) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_45p check_mac_45p ksB_45p_sm2_sort ksB_45p_sm2_ok dr_45p_sm2_ok hkb_mem c
  · exact checkDRList_sound (a := 45) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := 1) (macT := mac_45p) (ksB := ksB_45p_sm3) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_45p check_mac_45p ksB_45p_sm3_sort ksB_45p_sm3_ok dr_45p_sm3_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 45) (k_hi := 250) (dOdd := 5) (dChunks := 1)
      (b := 1) (macT := mac_45p) (ksB := ksB_45p_sm4) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_45p check_mac_45p ksB_45p_sm4_sort ksB_45p_sm4_ok dr_45p_sm4_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 45) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := 1) (macT := mac_45p) (ksB := ksB_45p_sm5) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_45p check_mac_45p ksB_45p_sm5_sort ksB_45p_sm5_ok dr_45p_sm5_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 45) (k_hi := 250) (dOdd := 5) (dChunks := 1)
      (b := 1) (macT := mac_45p) (ksB := ksB_45p_sm6) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_45p check_mac_45p ksB_45p_sm6_sort ksB_45p_sm6_ok dr_45p_sm6_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 45) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := 1) (macT := mac_45p) (ksB := ksB_45p_sm7) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_45p check_mac_45p ksB_45p_sm7_sort ksB_45p_sm7_ok dr_45p_sm7_chunks_ok hkb_mem c

private def mac_45m (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) ((3, 1458000, 5557)) ((6, 33215062500, 386221657))) (cond (Nat.ble r 6) ((2, 8100, 157)) ((5, 369056250, 10057657)))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) ((1, 2880, 101)) ((3, 364500, 15629))) (cond (Nat.ble r 14) ((2, 16200, 821)) ((5, 369056250, 21590797))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) ((3, 729000, 48341)) ((5, 369056250, 27357367))) (cond (Nat.ble r 22) ((3, 364500, 29857)) ((3, 182250, 16357)))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) ((3, 364500, 35561)) ((4, 16402500, 1728461))) (cond (Nat.ble r 30) ((5, 369056250, 41769157)) ((5, 369056250, 44656807)))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) ((5, 369056250, 47538641)) ((5, 369056250, 50423383))) (cond (Nat.ble r 38) ((1, 90, 13)) ((2, 32400, 4933)))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) ((3, 182250, 29171)) ((4, 16402500, 2753617))) (cond (Nat.ble r 46) ((3, 182250, 32017)) ((5, 738112500, 135445657))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) ((3, 364500, 69733)) ((5, 738112500, 146978797))) (cond (Nat.ble r 54) ((1, 720, 149)) ((3, 364500, 78277)))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) ((4, 16402500, 3650557)) ((6, 16607531250, 3826008157))) (cond (Nat.ble r 62) ((2, 32400, 7717)) ((2, 64800, 15941))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) ((4, 16402500, 4163141)) ((6, 16607531250, 4344993641))) (cond (Nat.ble r 70) ((2, 4050, 1091)) ((3, 729000, 202117)))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) ((2, 8100, 2309)) ((3, 182250, 53377))) (cond (Nat.ble r 78) ((3, 364500, 109597)) ((3, 1458000, 449797))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) ((4, 16402500, 5188297)) ((3, 2916000, 945157))) (cond (Nat.ble r 86) ((3, 182250, 60491)) ((1, 5760, 1957)))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) ((3, 182250, 63343)) ((4, 8201250, 2914543))) (cond (Nat.ble r 94) ((3, 729000, 264757)) ((3, 729000, 270461)))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) ((6, 16607531250, 6291121657)) ((6, 16607531250, 6420935047))) (cond (Nat.ble r 102) ((2, 4050, 1597)) ((3, 364500, 146621)))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) ((4, 8201250, 3363007)) ((4, 8201250, 3427121))) (cond (Nat.ble r 110) ((1, 1440, 613)) ((5, 369056250, 159986891))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) ((3, 182250, 80429)) ((5, 369056250, 165753461))) (cond (Nat.ble r 118) ((2, 8100, 3701)) ((3, 182250, 84701)))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) ((4, 8201250, 3875591)) ((4, 32805000, 15758797))) (cond (Nat.ble r 126) ((3, 364500, 177941)) ((3, 364500, 180793)))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) ((4, 8201250, 4131883)) ((7, 747338906250, 382359440407))) (cond (Nat.ble r 134) ((3, 182250, 94657)) ((4, 16402500, 8648257)))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) ((2, 4050, 2167)) ((4, 8201250, 4452277))) (cond (Nat.ble r 142) ((3, 182250, 100361)) ((4, 16402500, 9160841))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) ((4, 8201250, 4644461)) ((4, 16402500, 9417133))) (cond (Nat.ble r 150) ((4, 8201250, 4772407)) ((2, 8100, 4777)))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) ((4, 8201250, 4900747)) ((5, 369056250, 223418497))) (cond (Nat.ble r 158) ((4, 16402500, 10057657)) ((4, 16402500, 10185997)))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) ((4, 32805000, 20628157)) ((4, 65610000, 41769157))) (cond (Nat.ble r 166) ((0, 256, 165)) ((3, 182250, 118873)))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) ((2, 16200, 10693)) ((5, 369056250, 246484507))) (cond (Nat.ble r 174) ((2, 8100, 5473)) ((6, 16607531250, 11351292907))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) ((4, 8201250, 5669617)) ((6, 16607531250, 11610788557))) (cond (Nat.ble r 182) ((2, 4050, 2863)) ((4, 8201250, 5861857)))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) ((5, 369056250, 266665657)) ((5, 738112500, 539101057))) (cond (Nat.ble r 190) ((3, 182250, 134533)) ((3, 182250, 135959))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) ((5, 369056250, 278198797)) ((5, 1476225000, 1124334157))) (cond (Nat.ble r 198) ((1, 360, 277)) ((4, 8201250, 6374441)))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) ((3, 182250, 143077)) ((2, 129600, 102757))) (cond (Nat.ble r 206) ((4, 8201250, 6566557)) ((4, 8201250, 6630733))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) ((5, 369056250, 301264807)) ((4, 8201250, 6758879))) (cond (Nat.ble r 214) ((2, 16200, 13477)) ((2, 4050, 3401)))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) ((2, 32400, 27461)) ((3, 1458000, 1247141))) (cond (Nat.ble r 222) ((4, 8201250, 7079141)) ((4, 8201250, 7143311)))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) ((5, 738112500, 648661657)) ((5, 738112500, 654431141))) (cond (Nat.ble r 230) ((1, 180, 161)) ((4, 8201250, 7399597)))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) ((3, 364500, 331717)) ((3, 729000, 669133))) (cond (Nat.ble r 238) ((2, 4050, 3749)) ((4, 32805000, 30623557))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) ((2, 64800, 60997)) ((4, 32805000, 31136141))) (cond (Nat.ble r 246) ((3, 182250, 174397)) ((2, 16200, 15629)))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) ((3, 729000, 708997)) ((5, 369056250, 361814591))) (cond (Nat.ble r 254) ((4, 8201250, 8104297)) ((4, 8201250, 8168467))))))))
private lemma check_mac_45m : checkMacTable 45 false mac_45m = true := by decide
private lemma hpow_45m : fastPowR 45 10 250 < (((2 ^ 256) ^ 2) ^ 2) ^ 2 := by decide


private def ksB_45m_big : List (ℕ × ℕ) := [(61, 644), (122, 644), (183, 644), (244, 644)]
private lemma ksB_45m_big_sort : strictSorted (ksB_45m_big.map Prod.fst) = true := by decide
private lemma ksB_45m_big_ok : ksB_45m_big.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 4 * 2 ^ 5)) &&
    checkBmin2048 45 false kb.2 kb.1) = true := by decide

private def chk_45m_big (j : ℕ) : Bool := checkDRChunk 45 false mac_45m ksB_45m_big 16 5 (j * 2 ^ 5)
private lemma dr_45m_big_c_0 : allTree chk_45m_big 0 0 = true := by decide
private lemma dr_45m_big_c_1 : allTree chk_45m_big 0 1 = true := by decide
private lemma dr_45m_big_c_2 : allTree chk_45m_big 0 2 = true := by decide
private lemma dr_45m_big_c_3 : allTree chk_45m_big 0 3 = true := by decide
private lemma dr_45m_big_c_4 : allTree chk_45m_big 0 4 = true := by decide
private lemma dr_45m_big_c_5 : allTree chk_45m_big 0 5 = true := by decide
private lemma dr_45m_big_c_6 : allTree chk_45m_big 0 6 = true := by decide
private lemma dr_45m_big_c_7 : allTree chk_45m_big 0 7 = true := by decide
private lemma dr_45m_big_c_8 : allTree chk_45m_big 0 8 = true := by decide
private lemma dr_45m_big_c_9 : allTree chk_45m_big 0 9 = true := by decide
private lemma dr_45m_big_c_10 : allTree chk_45m_big 0 10 = true := by decide
private lemma dr_45m_big_emp_d0_11 : allTree chk_45m_big 0 11 = true := by decide
private lemma dr_45m_big_emp_d2_12 : allTree chk_45m_big 2 12 = true := by decide
private lemma dr_45m_big_chunks_ok : allTree chk_45m_big 4 0 = true := by
  have n_d1_0 : allTree chk_45m_big 1 0 = true := allTree_succ_intro dr_45m_big_c_0 dr_45m_big_c_1
  have n_d1_2 : allTree chk_45m_big 1 2 = true := allTree_succ_intro dr_45m_big_c_2 dr_45m_big_c_3
  have n_d2_0 : allTree chk_45m_big 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_45m_big 1 4 = true := allTree_succ_intro dr_45m_big_c_4 dr_45m_big_c_5
  have n_d1_6 : allTree chk_45m_big 1 6 = true := allTree_succ_intro dr_45m_big_c_6 dr_45m_big_c_7
  have n_d2_4 : allTree chk_45m_big 2 4 = true := allTree_succ_intro n_d1_4 n_d1_6
  have n_d3_0 : allTree chk_45m_big 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  have n_d1_8 : allTree chk_45m_big 1 8 = true := allTree_succ_intro dr_45m_big_c_8 dr_45m_big_c_9
  have n_d1_10 : allTree chk_45m_big 1 10 = true := allTree_succ_intro dr_45m_big_c_10 dr_45m_big_emp_d0_11
  have n_d2_8 : allTree chk_45m_big 2 8 = true := allTree_succ_intro n_d1_8 n_d1_10
  have n_d3_8 : allTree chk_45m_big 3 8 = true := allTree_succ_intro n_d2_8 dr_45m_big_emp_d2_12
  have n_d4_0 : allTree chk_45m_big 4 0 = true := allTree_succ_intro n_d3_0 n_d3_8
  exact n_d4_0

private def ksB_45m_sm0 : List (ℕ × ℕ) := [(2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (9, 1), (10, 1), (11, 1), (12, 1), (13, 2), (14, 1), (15, 2), (16, 1), (17, 2), (18, 1), (19, 2), (20, 1), (21, 3), (22, 1), (23, 3), (24, 1), (25, 3), (26, 2), (27, 4), (28, 2), (29, 4), (30, 2), (31, 5), (32, 2), (33, 5)]
private lemma ksB_45m_sm0_sort : strictSorted (ksB_45m_sm0.map Prod.fst) = true := by decide
private lemma ksB_45m_sm0_ok : ksB_45m_sm0.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 45 false kb.2 kb.1) = true := by decide

private def chk_45m_sm0 (j : ℕ) : Bool := checkDRChunk 45 false mac_45m ksB_45m_sm0 16 5 (j * 2 ^ 5)
private lemma dr_45m_sm0_ok : allTree chk_45m_sm0 0 0 = true := by decide

private def ksB_45m_sm1 : List (ℕ × ℕ) := [(34, 2), (35, 6), (36, 2), (37, 6), (38, 2), (39, 7), (40, 2), (41, 8), (42, 3), (43, 10), (44, 3), (45, 11), (46, 3), (47, 13), (48, 3), (49, 16), (50, 3), (51, 20), (52, 3), (53, 25), (54, 4), (55, 34), (56, 4), (57, 52), (58, 4), (59, 98), (60, 4), (62, 5), (63, 3), (64, 5), (65, 3), (66, 5)]
private lemma ksB_45m_sm1_sort : strictSorted (ksB_45m_sm1.map Prod.fst) = true := by decide
private lemma ksB_45m_sm1_ok : ksB_45m_sm1.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 1 * 2 ^ 5)) &&
    checkBmin2048 45 false kb.2 kb.1) = true := by decide

private def chk_45m_sm1 (j : ℕ) : Bool := checkDRChunk 45 false mac_45m ksB_45m_sm1 16 5 (j * 2 ^ 5)
private lemma dr_45m_sm1_c_0 : allTree chk_45m_sm1 0 0 = true := by decide
private lemma dr_45m_sm1_c_1 : allTree chk_45m_sm1 0 1 = true := by decide
private lemma dr_45m_sm1_chunks_ok : allTree chk_45m_sm1 1 0 = true := by
  have n_d1_0 : allTree chk_45m_sm1 1 0 = true := allTree_succ_intro dr_45m_sm1_c_0 dr_45m_sm1_c_1
  exact n_d1_0

private def ksB_45m_sm2 : List (ℕ × ℕ) := [(67, 3), (68, 5), (69, 3), (70, 6), (71, 3), (72, 6), (73, 3), (74, 6), (75, 3), (76, 7), (77, 3), (78, 7), (79, 3), (80, 8), (81, 4), (82, 8), (83, 4), (84, 9), (85, 4), (86, 10), (87, 4), (88, 10), (89, 4), (90, 11), (91, 4), (92, 12), (93, 5), (94, 13), (95, 5), (96, 15), (97, 5), (98, 16)]
private lemma ksB_45m_sm2_sort : strictSorted (ksB_45m_sm2.map Prod.fst) = true := by decide
private lemma ksB_45m_sm2_ok : ksB_45m_sm2.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 45 false kb.2 kb.1) = true := by decide

private def chk_45m_sm2 (j : ℕ) : Bool := checkDRChunk 45 false mac_45m ksB_45m_sm2 16 5 (j * 2 ^ 5)
private lemma dr_45m_sm2_ok : allTree chk_45m_sm2 0 0 = true := by decide

private def ksB_45m_sm3 : List (ℕ × ℕ) := [(99, 5), (100, 18), (101, 5), (102, 20), (103, 6), (104, 22), (105, 6), (106, 25), (107, 6), (108, 29), (109, 6), (110, 34), (111, 6), (112, 42), (113, 7), (114, 52), (115, 7), (116, 68), (117, 7), (118, 98), (119, 8), (120, 172), (121, 8), (123, 8), (124, 5), (125, 9), (126, 5), (127, 9), (128, 5), (129, 10), (130, 5), (131, 10)]
private lemma ksB_45m_sm3_sort : strictSorted (ksB_45m_sm3.map Prod.fst) = true := by decide
private lemma ksB_45m_sm3_ok : ksB_45m_sm3.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 45 false kb.2 kb.1) = true := by decide

private def chk_45m_sm3 (j : ℕ) : Bool := checkDRChunk 45 false mac_45m ksB_45m_sm3 16 5 (j * 2 ^ 5)
private lemma dr_45m_sm3_c_0 : allTree chk_45m_sm3 0 0 = true := by decide
private lemma dr_45m_sm3_c_1 : allTree chk_45m_sm3 0 1 = true := by decide
private lemma dr_45m_sm3_c_2 : allTree chk_45m_sm3 0 2 = true := by decide
private lemma dr_45m_sm3_emp_d0_3 : allTree chk_45m_sm3 0 3 = true := by decide
private lemma dr_45m_sm3_chunks_ok : allTree chk_45m_sm3 2 0 = true := by
  have n_d1_0 : allTree chk_45m_sm3 1 0 = true := allTree_succ_intro dr_45m_sm3_c_0 dr_45m_sm3_c_1
  have n_d1_2 : allTree chk_45m_sm3 1 2 = true := allTree_succ_intro dr_45m_sm3_c_2 dr_45m_sm3_emp_d0_3
  have n_d2_0 : allTree chk_45m_sm3 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0

private def ksB_45m_sm4 : List (ℕ × ℕ) := [(132, 5), (133, 11), (134, 5), (135, 11), (136, 5), (137, 12), (138, 6), (139, 13), (140, 6), (141, 13), (142, 6), (143, 14), (144, 6), (145, 15), (146, 6), (147, 16), (148, 6), (149, 17), (150, 7), (151, 18), (152, 7), (153, 20), (154, 7), (155, 21), (156, 7), (157, 23), (158, 8), (159, 25), (160, 8), (161, 28), (162, 8), (163, 31)]
private lemma ksB_45m_sm4_sort : strictSorted (ksB_45m_sm4.map Prod.fst) = true := by decide
private lemma ksB_45m_sm4_ok : ksB_45m_sm4.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 45 false kb.2 kb.1) = true := by decide

private def chk_45m_sm4 (j : ℕ) : Bool := checkDRChunk 45 false mac_45m ksB_45m_sm4 16 5 (j * 2 ^ 5)
private lemma dr_45m_sm4_ok : allTree chk_45m_sm4 0 0 = true := by decide

private def ksB_45m_sm5 : List (ℕ × ℕ) := [(164, 8), (165, 34), (166, 9), (167, 39), (168, 9), (169, 44), (170, 9), (171, 52), (172, 10), (173, 62), (174, 10), (175, 76), (176, 10), (177, 98), (178, 11), (179, 138), (180, 11), (181, 229), (182, 12), (184, 12), (185, 6), (186, 13), (187, 7), (188, 13), (189, 7), (190, 14), (191, 7), (192, 15), (193, 7), (194, 15), (195, 7), (196, 16)]
private lemma ksB_45m_sm5_sort : strictSorted (ksB_45m_sm5.map Prod.fst) = true := by decide
private lemma ksB_45m_sm5_ok : ksB_45m_sm5.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 45 false kb.2 kb.1) = true := by decide

private def chk_45m_sm5 (j : ℕ) : Bool := checkDRChunk 45 false mac_45m ksB_45m_sm5 16 5 (j * 2 ^ 5)
private lemma dr_45m_sm5_c_0 : allTree chk_45m_sm5 0 0 = true := by decide
private lemma dr_45m_sm5_c_1 : allTree chk_45m_sm5 0 1 = true := by decide
private lemma dr_45m_sm5_c_2 : allTree chk_45m_sm5 0 2 = true := by decide
private lemma dr_45m_sm5_c_3 : allTree chk_45m_sm5 0 3 = true := by decide
private lemma dr_45m_sm5_chunks_ok : allTree chk_45m_sm5 2 0 = true := by
  have n_d1_0 : allTree chk_45m_sm5 1 0 = true := allTree_succ_intro dr_45m_sm5_c_0 dr_45m_sm5_c_1
  have n_d1_2 : allTree chk_45m_sm5 1 2 = true := allTree_succ_intro dr_45m_sm5_c_2 dr_45m_sm5_c_3
  have n_d2_0 : allTree chk_45m_sm5 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0

private def ksB_45m_sm6 : List (ℕ × ℕ) := [(197, 8), (198, 17), (199, 8), (200, 18), (201, 8), (202, 19), (203, 8), (204, 20), (205, 8), (206, 21), (207, 9), (208, 22), (209, 9), (210, 24), (211, 9), (212, 25), (213, 9), (214, 27), (215, 10), (216, 29), (217, 10), (218, 32), (219, 10), (220, 34), (221, 11), (222, 38), (223, 11), (224, 42), (225, 11), (226, 46), (227, 12), (228, 52)]
private lemma ksB_45m_sm6_sort : strictSorted (ksB_45m_sm6.map Prod.fst) = true := by decide
private lemma ksB_45m_sm6_ok : ksB_45m_sm6.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 45 false kb.2 kb.1) = true := by decide

private def chk_45m_sm6 (j : ℕ) : Bool := checkDRChunk 45 false mac_45m ksB_45m_sm6 16 5 (j * 2 ^ 5)
private lemma dr_45m_sm6_ok : allTree chk_45m_sm6 0 0 = true := by decide

private def ksB_45m_sm7 : List (ℕ × ℕ) := [(229, 12), (230, 59), (231, 12), (232, 68), (233, 13), (234, 81), (235, 13), (236, 98), (237, 14), (238, 126), (239, 14), (240, 172), (241, 15), (242, 273), (243, 15), (245, 16), (246, 8), (247, 17), (248, 9), (249, 17), (250, 9)]
private lemma ksB_45m_sm7_sort : strictSorted (ksB_45m_sm7.map Prod.fst) = true := by decide
private lemma ksB_45m_sm7_ok : ksB_45m_sm7.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 45 false kb.2 kb.1) = true := by decide

private def chk_45m_sm7 (j : ℕ) : Bool := checkDRChunk 45 false mac_45m ksB_45m_sm7 16 5 (j * 2 ^ 5)
private lemma dr_45m_sm7_c_0 : allTree chk_45m_sm7 0 0 = true := by decide
private lemma dr_45m_sm7_c_1 : allTree chk_45m_sm7 0 1 = true := by decide
private lemma dr_45m_sm7_c_2 : allTree chk_45m_sm7 0 2 = true := by decide
private lemma dr_45m_sm7_c_3 : allTree chk_45m_sm7 0 3 = true := by decide
private lemma dr_45m_sm7_c_4 : allTree chk_45m_sm7 0 4 = true := by decide
private lemma dr_45m_sm7_emp_d0_5 : allTree chk_45m_sm7 0 5 = true := by decide
private lemma dr_45m_sm7_emp_d1_6 : allTree chk_45m_sm7 1 6 = true := by decide
private lemma dr_45m_sm7_chunks_ok : allTree chk_45m_sm7 3 0 = true := by
  have n_d1_0 : allTree chk_45m_sm7 1 0 = true := allTree_succ_intro dr_45m_sm7_c_0 dr_45m_sm7_c_1
  have n_d1_2 : allTree chk_45m_sm7 1 2 = true := allTree_succ_intro dr_45m_sm7_c_2 dr_45m_sm7_c_3
  have n_d2_0 : allTree chk_45m_sm7 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_45m_sm7 1 4 = true := allTree_succ_intro dr_45m_sm7_c_4 dr_45m_sm7_emp_d0_5
  have n_d2_4 : allTree chk_45m_sm7 2 4 = true := allTree_succ_intro n_d1_4 dr_45m_sm7_emp_d1_6
  have n_d3_0 : allTree chk_45m_sm7 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  exact n_d3_0
private def cov_45m_fn : ℕ → Bool := checkKsCover 2 250 [ksB_45m_big, ksB_45m_sm0, ksB_45m_sm1, ksB_45m_sm2, ksB_45m_sm3, ksB_45m_sm4, ksB_45m_sm5, ksB_45m_sm6, ksB_45m_sm7]
private lemma cov_45m_c0 : allTree cov_45m_fn 6 0 = true := by decide
private lemma cov_45m_c1 : allTree cov_45m_fn 6 64 = true := by decide
private lemma cov_45m_c2 : allTree cov_45m_fn 6 128 = true := by decide
private lemma cov_45m_c3 : allTree cov_45m_fn 6 192 = true := by decide
private lemma cov_45m_c4 : allTree cov_45m_fn 6 256 = true := by decide
private lemma cov_45m_c5 : allTree cov_45m_fn 6 320 = true := by decide
private lemma cov_45m_c6 : allTree cov_45m_fn 6 384 = true := by decide
private lemma cov_45m_c7 : allTree cov_45m_fn 6 448 = true := by decide

private lemma cov_45m_ok : allTree cov_45m_fn 9 0 = true := by
  have g0 := allTree_succ_intro cov_45m_c0 cov_45m_c1
  have g1 := allTree_succ_intro cov_45m_c2 cov_45m_c3
  have g2 := allTree_succ_intro cov_45m_c4 cov_45m_c5
  have g3 := allTree_succ_intro cov_45m_c6 cov_45m_c7
  exact allTree_succ_intro (allTree_succ_intro g0 g1) (allTree_succ_intro g2 g3)


private lemma dr_45m_range_empty :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 45 (-1) k → False := by
  intro k hk_lo hk_hi c
  obtain ⟨L, hL_mem, ⟨k', B⟩, hkb_mem, hfst⟩ :=
    checkKsCover_mem (sublists := [ksB_45m_big, ksB_45m_sm0, ksB_45m_sm1, ksB_45m_sm2, ksB_45m_sm3, ksB_45m_sm4, ksB_45m_sm5, ksB_45m_sm6, ksB_45m_sm7]) cov_45m_ok hk_lo hk_hi (by omega)
  dsimp at hfst; subst hfst
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL_mem
  rcases hL_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkDRList_sound (a := 45) (k_hi := 250) (dOdd := 5) (dChunks := 4)
      (b := (-1)) (macT := mac_45m) (ksB := ksB_45m_big) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_45m check_mac_45m ksB_45m_big_sort ksB_45m_big_ok dr_45m_big_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 45) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := (-1)) (macT := mac_45m) (ksB := ksB_45m_sm0) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_45m check_mac_45m ksB_45m_sm0_sort ksB_45m_sm0_ok dr_45m_sm0_ok hkb_mem c
  · exact checkDRList_sound (a := 45) (k_hi := 250) (dOdd := 5) (dChunks := 1)
      (b := (-1)) (macT := mac_45m) (ksB := ksB_45m_sm1) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_45m check_mac_45m ksB_45m_sm1_sort ksB_45m_sm1_ok dr_45m_sm1_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 45) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := (-1)) (macT := mac_45m) (ksB := ksB_45m_sm2) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_45m check_mac_45m ksB_45m_sm2_sort ksB_45m_sm2_ok dr_45m_sm2_ok hkb_mem c
  · exact checkDRList_sound (a := 45) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := (-1)) (macT := mac_45m) (ksB := ksB_45m_sm3) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_45m check_mac_45m ksB_45m_sm3_sort ksB_45m_sm3_ok dr_45m_sm3_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 45) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := (-1)) (macT := mac_45m) (ksB := ksB_45m_sm4) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_45m check_mac_45m ksB_45m_sm4_sort ksB_45m_sm4_ok dr_45m_sm4_ok hkb_mem c
  · exact checkDRList_sound (a := 45) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := (-1)) (macT := mac_45m) (ksB := ksB_45m_sm5) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_45m check_mac_45m ksB_45m_sm5_sort ksB_45m_sm5_ok dr_45m_sm5_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 45) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := (-1)) (macT := mac_45m) (ksB := ksB_45m_sm6) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_45m check_mac_45m ksB_45m_sm6_sort ksB_45m_sm6_ok dr_45m_sm6_ok hkb_mem c
  · exact checkDRList_sound (a := 45) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := (-1)) (macT := mac_45m) (ksB := ksB_45m_sm7) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_45m check_mac_45m ksB_45m_sm7_sort ksB_45m_sm7_ok dr_45m_sm7_chunks_ok hkb_mem c

private def mac_47p (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) ((3, 415292, 1669)) ((6, 21558430658, 254509395))) (cond (Nat.ble r 6) ((5, 917380028, 18000601)) ((4, 39037448, 1070825)))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) ((3, 415292, 14641)) ((6, 21558430658, 928210215))) (cond (Nat.ble r 14) ((4, 9759362, 496485)) ((3, 207646, 12185))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) ((1, 376, 25)) ((4, 9759362, 725175))) (cond (Nat.ble r 22) ((3, 830584, 68209)) ((4, 19518724, 1755333)))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) ((3, 830584, 81193)) ((6, 21558430658, 2275612125))) (cond (Nat.ble r 30) ((4, 9759362, 1106439)) ((5, 458690014, 55584527)))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) ((1, 752, 97)) ((4, 9759362, 1335135))) (cond (Nat.ble r 38) ((3, 1661168, 240241)) ((4, 19518724, 2975253)))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) ((1, 1504, 241)) ((4, 9759362, 1640115))) (cond (Nat.ble r 46) ((2, 4418, 777)) ((3, 207646, 38141))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) ((0, 256, 49)) ((3, 207646, 41385))) (cond (Nat.ble r 54) ((2, 70688, 14641)) ((4, 9759362, 2097587)))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) ((2, 35344, 7873)) ((5, 458690014, 105753531))) (cond (Nat.ble r 62) ((3, 207646, 49497)) ((3, 415292, 102237))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) ((2, 17672, 4489)) ((5, 458690014, 120087597))) (cond (Nat.ble r 70) ((4, 39037448, 10525345)) ((6, 21558430658, 5980970783)))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) ((2, 17672, 5041)) ((5, 458690014, 134421657))) (cond (Nat.ble r 78) ((3, 207646, 62475)) ((3, 415292, 128193))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) ((2, 8836, 2797)) ((5, 458690014, 148755729))) (cond (Nat.ble r 86) ((4, 19518724, 6482593)) ((4, 9759362, 3317507)))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) ((4, 19518724, 6787717)) ((7, 1013246240926, 360265330107))) (cond (Nat.ble r 94) ((5, 458690014, 166675137)) ((3, 830584, 308297)))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) ((2, 8836, 3349)) ((5, 458690014, 177423849))) (cond (Nat.ble r 102) ((4, 19518724, 7702513)) ((4, 9759362, 3927467)))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) ((2, 8836, 3625)) ((5, 458690014, 191757909))) (cond (Nat.ble r 110) ((3, 207646, 88431)) ((1, 6016, 2609))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) ((2, 4418, 1951)) ((3, 415292, 186593))) (cond (Nat.ble r 118) ((4, 9759362, 4461217)) ((3, 207646, 96541)))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) ((4, 9759362, 4613779)) ((5, 917380028, 440852069))) (cond (Nat.ble r 126) ((3, 415292, 202817)) ((2, 35344, 17537)))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) ((4, 9759362, 4918903)) ((5, 917380028, 469520201))) (cond (Nat.ble r 134) ((6, 21558430658, 11202229453)) ((5, 458690014, 241927201)))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) ((4, 9759362, 5223745)) ((5, 917380028, 498188321))) (cond (Nat.ble r 142) ((3, 415292, 228773)) ((2, 17672, 9873))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) ((2, 4418, 2503)) ((3, 830584, 477009))) (cond (Nat.ble r 150) ((4, 9759362, 5681137)) ((5, 458690014, 270595333)))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) ((4, 9759362, 5833699)) ((5, 1834760056, 1111049145))) (cond (Nat.ble r 158) ((3, 830584, 509457)) ((4, 19518724, 12124661)))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) ((2, 4418, 2779)) ((3, 1661168, 1057841))) (cond (Nat.ble r 166) ((4, 9759362, 6291097)) ((5, 458690014, 299263453)))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) ((2, 4418, 2917)) ((3, 3322336, 2219505))) (cond (Nat.ble r 174) ((1, 3008, 2033)) ((2, 8836, 6041))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) ((1, 94, 65)) ((2, 141376, 98865))) (cond (Nat.ble r 182) ((3, 207646, 146831)) ((3, 415292, 296905)))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) ((3, 207646, 150077)) ((4, 78074896, 57038049))) (cond (Nat.ble r 190) ((2, 35344, 26097)) ((4, 9759362, 7282251))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) ((3, 207646, 156569)) ((4, 39037448, 29738945))) (cond (Nat.ble r 198) ((5, 458690014, 353017811)) ((5, 917380028, 713199409)))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) ((3, 207646, 163055)) ((4, 39037448, 30958865))) (cond (Nat.ble r 206) ((2, 17672, 14153)) ((4, 9759362, 7892217))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) ((3, 207646, 169553)) ((4, 19518724, 16089393))) (cond (Nat.ble r 214) ((5, 458690014, 381685943)) ((3, 830584, 697633)))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) ((5, 458690014, 388856357)) ((6, 43116861316, 36888870237))) (cond (Nat.ble r 222) ((4, 19518724, 16851921)) ((4, 9759362, 8502171)))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) ((3, 207646, 182525)) ((4, 19518724, 17309313))) (cond (Nat.ble r 230) ((5, 458690014, 410354063)) ((3, 1661168, 1499089)))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) ((3, 207646, 189011)) ((4, 19518724, 17919273))) (cond (Nat.ble r 238) ((2, 8836, 8181)) ((2, 4418, 4125))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) ((1, 188, 177)) ((4, 9759362, 9264617))) (cond (Nat.ble r 246) ((3, 415292, 397485)) ((2, 70688, 68209)))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) ((3, 415292, 403977)) ((6, 21558430658, 21139238951))) (cond (Nat.ble r 254) ((4, 9759362, 9645881)) ((3, 207646, 206853))))))))
private lemma check_mac_47p : checkMacTable 47 true mac_47p = true := by decide
private lemma hpow_47p : fastPowR 47 10 250 < (((2 ^ 256) ^ 2) ^ 2) ^ 2 := by decide


private def ksB_47p_big : List (ℕ × ℕ) := [(119, 931), (238, 931)]
private lemma ksB_47p_big_sort : strictSorted (ksB_47p_big.map Prod.fst) = true := by decide
private lemma ksB_47p_big_ok : ksB_47p_big.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 4 * 2 ^ 5)) &&
    checkBmin2048 47 true kb.2 kb.1) = true := by decide

private def chk_47p_big (j : ℕ) : Bool := checkDRChunk 47 true mac_47p ksB_47p_big 16 5 (j * 2 ^ 5)
private lemma dr_47p_big_c_0 : allTree chk_47p_big 0 0 = true := by decide
private lemma dr_47p_big_c_1 : allTree chk_47p_big 0 1 = true := by decide
private lemma dr_47p_big_c_2 : allTree chk_47p_big 0 2 = true := by decide
private lemma dr_47p_big_c_3 : allTree chk_47p_big 0 3 = true := by decide
private lemma dr_47p_big_c_4 : allTree chk_47p_big 0 4 = true := by decide
private lemma dr_47p_big_c_5 : allTree chk_47p_big 0 5 = true := by decide
private lemma dr_47p_big_c_6 : allTree chk_47p_big 0 6 = true := by decide
private lemma dr_47p_big_c_7 : allTree chk_47p_big 0 7 = true := by decide
private lemma dr_47p_big_c_8 : allTree chk_47p_big 0 8 = true := by decide
private lemma dr_47p_big_c_9 : allTree chk_47p_big 0 9 = true := by decide
private lemma dr_47p_big_c_10 : allTree chk_47p_big 0 10 = true := by decide
private lemma dr_47p_big_c_11 : allTree chk_47p_big 0 11 = true := by decide
private lemma dr_47p_big_c_12 : allTree chk_47p_big 0 12 = true := by decide
private lemma dr_47p_big_c_13 : allTree chk_47p_big 0 13 = true := by decide
private lemma dr_47p_big_c_14 : allTree chk_47p_big 0 14 = true := by decide
private lemma dr_47p_big_emp_d0_15 : allTree chk_47p_big 0 15 = true := by decide
private lemma dr_47p_big_chunks_ok : allTree chk_47p_big 4 0 = true := by
  have n_d1_0 : allTree chk_47p_big 1 0 = true := allTree_succ_intro dr_47p_big_c_0 dr_47p_big_c_1
  have n_d1_2 : allTree chk_47p_big 1 2 = true := allTree_succ_intro dr_47p_big_c_2 dr_47p_big_c_3
  have n_d2_0 : allTree chk_47p_big 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_47p_big 1 4 = true := allTree_succ_intro dr_47p_big_c_4 dr_47p_big_c_5
  have n_d1_6 : allTree chk_47p_big 1 6 = true := allTree_succ_intro dr_47p_big_c_6 dr_47p_big_c_7
  have n_d2_4 : allTree chk_47p_big 2 4 = true := allTree_succ_intro n_d1_4 n_d1_6
  have n_d3_0 : allTree chk_47p_big 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  have n_d1_8 : allTree chk_47p_big 1 8 = true := allTree_succ_intro dr_47p_big_c_8 dr_47p_big_c_9
  have n_d1_10 : allTree chk_47p_big 1 10 = true := allTree_succ_intro dr_47p_big_c_10 dr_47p_big_c_11
  have n_d2_8 : allTree chk_47p_big 2 8 = true := allTree_succ_intro n_d1_8 n_d1_10
  have n_d1_12 : allTree chk_47p_big 1 12 = true := allTree_succ_intro dr_47p_big_c_12 dr_47p_big_c_13
  have n_d1_14 : allTree chk_47p_big 1 14 = true := allTree_succ_intro dr_47p_big_c_14 dr_47p_big_emp_d0_15
  have n_d2_12 : allTree chk_47p_big 2 12 = true := allTree_succ_intro n_d1_12 n_d1_14
  have n_d3_8 : allTree chk_47p_big 3 8 = true := allTree_succ_intro n_d2_8 n_d2_12
  have n_d4_0 : allTree chk_47p_big 4 0 = true := allTree_succ_intro n_d3_0 n_d3_8
  exact n_d4_0

private def ksB_47p_sm0 : List (ℕ × ℕ) := [(2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 2), (8, 1), (9, 32), (10, 1), (11, 1), (12, 2), (13, 1), (14, 2), (15, 1), (16, 4), (17, 1), (18, 32), (19, 2), (20, 1), (21, 2), (22, 1), (23, 3), (24, 2), (25, 6), (26, 2), (27, 32), (28, 2), (29, 1), (30, 3), (31, 2), (32, 4), (33, 2)]
private lemma ksB_47p_sm0_sort : strictSorted (ksB_47p_sm0.map Prod.fst) = true := by decide
private lemma ksB_47p_sm0_ok : ksB_47p_sm0.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 47 true kb.2 kb.1) = true := by decide

private def chk_47p_sm0 (j : ℕ) : Bool := checkDRChunk 47 true mac_47p ksB_47p_sm0 16 5 (j * 2 ^ 5)
private lemma dr_47p_sm0_ok : allTree chk_47p_sm0 0 0 = true := by decide

private def ksB_47p_sm1 : List (ℕ × ℕ) := [(34, 8), (35, 2), (36, 32), (37, 3), (38, 2), (39, 4), (40, 2), (41, 5), (42, 2), (43, 9), (44, 3), (45, 32), (46, 3), (47, 2), (48, 4), (49, 2), (50, 6), (51, 3), (52, 10), (53, 3), (54, 32), (55, 4), (56, 2), (57, 5), (58, 3), (59, 7), (60, 3), (61, 11), (62, 4), (63, 32), (64, 4), (65, 3)]
private lemma ksB_47p_sm1_sort : strictSorted (ksB_47p_sm1.map Prod.fst) = true := by decide
private lemma ksB_47p_sm1_ok : ksB_47p_sm1.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 47 true kb.2 kb.1) = true := by decide

private def chk_47p_sm1 (j : ℕ) : Bool := checkDRChunk 47 true mac_47p ksB_47p_sm1 16 5 (j * 2 ^ 5)
private lemma dr_47p_sm1_ok : allTree chk_47p_sm1 0 0 = true := by decide

private def ksB_47p_sm2 : List (ℕ × ℕ) := [(66, 6), (67, 3), (68, 8), (69, 3), (70, 13), (71, 4), (72, 32), (73, 5), (74, 3), (75, 6), (76, 3), (77, 8), (78, 4), (79, 13), (80, 4), (81, 32), (82, 5), (83, 3), (84, 7), (85, 4), (86, 9), (87, 4), (88, 14), (89, 5), (90, 32), (91, 6), (92, 3), (93, 7), (94, 4), (95, 10), (96, 4), (97, 15)]
private lemma ksB_47p_sm2_sort : strictSorted (ksB_47p_sm2.map Prod.fst) = true := by decide
private lemma ksB_47p_sm2_ok : ksB_47p_sm2.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 47 true kb.2 kb.1) = true := by decide

private def chk_47p_sm2 (j : ℕ) : Bool := checkDRChunk 47 true mac_47p ksB_47p_sm2 16 5 (j * 2 ^ 5)
private lemma dr_47p_sm2_ok : allTree chk_47p_sm2 0 0 = true := by decide

private def ksB_47p_sm3 : List (ℕ × ℕ) := [(98, 5), (99, 32), (100, 6), (101, 4), (102, 8), (103, 4), (104, 10), (105, 5), (106, 16), (107, 5), (108, 32), (109, 7), (110, 4), (111, 8), (112, 4), (113, 11), (114, 5), (115, 16), (116, 6), (117, 32), (118, 7), (120, 9), (121, 5), (122, 11), (123, 5), (124, 17), (125, 6), (126, 32), (127, 7), (128, 312), (129, 9), (130, 5)]
private lemma ksB_47p_sm3_sort : strictSorted (ksB_47p_sm3.map Prod.fst) = true := by decide
private lemma ksB_47p_sm3_ok : ksB_47p_sm3.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 47 true kb.2 kb.1) = true := by decide

private def chk_47p_sm3 (j : ℕ) : Bool := checkDRChunk 47 true mac_47p ksB_47p_sm3 16 5 (j * 2 ^ 5)
private lemma dr_47p_sm3_c_0 : allTree chk_47p_sm3 0 0 = true := by decide
private lemma dr_47p_sm3_c_1 : allTree chk_47p_sm3 0 1 = true := by decide
private lemma dr_47p_sm3_c_2 : allTree chk_47p_sm3 0 2 = true := by decide
private lemma dr_47p_sm3_c_3 : allTree chk_47p_sm3 0 3 = true := by decide
private lemma dr_47p_sm3_c_4 : allTree chk_47p_sm3 0 4 = true := by decide
private lemma dr_47p_sm3_emp_d0_5 : allTree chk_47p_sm3 0 5 = true := by decide
private lemma dr_47p_sm3_emp_d1_6 : allTree chk_47p_sm3 1 6 = true := by decide
private lemma dr_47p_sm3_chunks_ok : allTree chk_47p_sm3 3 0 = true := by
  have n_d1_0 : allTree chk_47p_sm3 1 0 = true := allTree_succ_intro dr_47p_sm3_c_0 dr_47p_sm3_c_1
  have n_d1_2 : allTree chk_47p_sm3 1 2 = true := allTree_succ_intro dr_47p_sm3_c_2 dr_47p_sm3_c_3
  have n_d2_0 : allTree chk_47p_sm3 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_47p_sm3 1 4 = true := allTree_succ_intro dr_47p_sm3_c_4 dr_47p_sm3_emp_d0_5
  have n_d2_4 : allTree chk_47p_sm3 2 4 = true := allTree_succ_intro n_d1_4 dr_47p_sm3_emp_d1_6
  have n_d3_0 : allTree chk_47p_sm3 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  exact n_d3_0

private def ksB_47p_sm4 : List (ℕ × ℕ) := [(131, 12), (132, 6), (133, 18), (134, 6), (135, 32), (136, 8), (137, 198), (138, 10), (139, 5), (140, 13), (141, 6), (142, 18), (143, 7), (144, 32), (145, 8), (146, 150), (147, 10), (148, 5), (149, 13), (150, 6), (151, 19), (152, 7), (153, 32), (154, 8), (155, 123), (156, 10), (157, 6), (158, 13), (159, 6), (160, 19), (161, 7), (162, 32)]
private lemma ksB_47p_sm4_sort : strictSorted (ksB_47p_sm4.map Prod.fst) = true := by decide
private lemma ksB_47p_sm4_ok : ksB_47p_sm4.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 47 true kb.2 kb.1) = true := by decide

private def chk_47p_sm4 (j : ℕ) : Bool := checkDRChunk 47 true mac_47p ksB_47p_sm4 16 5 (j * 2 ^ 5)
private lemma dr_47p_sm4_c_0 : allTree chk_47p_sm4 0 0 = true := by decide
private lemma dr_47p_sm4_c_1 : allTree chk_47p_sm4 0 1 = true := by decide
private lemma dr_47p_sm4_c_2 : allTree chk_47p_sm4 0 2 = true := by decide
private lemma dr_47p_sm4_c_3 : allTree chk_47p_sm4 0 3 = true := by decide
private lemma dr_47p_sm4_chunks_ok : allTree chk_47p_sm4 2 0 = true := by
  have n_d1_0 : allTree chk_47p_sm4 1 0 = true := allTree_succ_intro dr_47p_sm4_c_0 dr_47p_sm4_c_1
  have n_d1_2 : allTree chk_47p_sm4 1 2 = true := allTree_succ_intro dr_47p_sm4_c_2 dr_47p_sm4_c_3
  have n_d2_0 : allTree chk_47p_sm4 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0

private def ksB_47p_sm5 : List (ℕ × ℕ) := [(163, 9), (164, 107), (165, 11), (166, 6), (167, 14), (168, 7), (169, 19), (170, 8), (171, 32), (172, 9), (173, 95), (174, 11), (175, 6), (176, 14), (177, 7), (178, 20), (179, 8), (180, 32), (181, 9), (182, 87), (183, 11), (184, 6), (185, 15), (186, 7), (187, 20), (188, 8), (189, 32), (190, 10), (191, 80), (192, 12), (193, 7), (194, 15)]
private lemma ksB_47p_sm5_sort : strictSorted (ksB_47p_sm5.map Prod.fst) = true := by decide
private lemma ksB_47p_sm5_ok : ksB_47p_sm5.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 1 * 2 ^ 5)) &&
    checkBmin2048 47 true kb.2 kb.1) = true := by decide

private def chk_47p_sm5 (j : ℕ) : Bool := checkDRChunk 47 true mac_47p ksB_47p_sm5 16 5 (j * 2 ^ 5)
private lemma dr_47p_sm5_c_0 : allTree chk_47p_sm5 0 0 = true := by decide
private lemma dr_47p_sm5_c_1 : allTree chk_47p_sm5 0 1 = true := by decide
private lemma dr_47p_sm5_chunks_ok : allTree chk_47p_sm5 1 0 = true := by
  have n_d1_0 : allTree chk_47p_sm5 1 0 = true := allTree_succ_intro dr_47p_sm5_c_0 dr_47p_sm5_c_1
  exact n_d1_0

private def ksB_47p_sm6 : List (ℕ × ℕ) := [(195, 7), (196, 21), (197, 9), (198, 32), (199, 10), (200, 75), (201, 12), (202, 7), (203, 15), (204, 8), (205, 21), (206, 9), (207, 32), (208, 10), (209, 71), (210, 13), (211, 7), (212, 16), (213, 8), (214, 21), (215, 9), (216, 32), (217, 11), (218, 68), (219, 13), (220, 7), (221, 16), (222, 8), (223, 21), (224, 9), (225, 32), (226, 11)]
private lemma ksB_47p_sm6_sort : strictSorted (ksB_47p_sm6.map Prod.fst) = true := by decide
private lemma ksB_47p_sm6_ok : ksB_47p_sm6.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 1 * 2 ^ 5)) &&
    checkBmin2048 47 true kb.2 kb.1) = true := by decide

private def chk_47p_sm6 (j : ℕ) : Bool := checkDRChunk 47 true mac_47p ksB_47p_sm6 16 5 (j * 2 ^ 5)
private lemma dr_47p_sm6_c_0 : allTree chk_47p_sm6 0 0 = true := by decide
private lemma dr_47p_sm6_c_1 : allTree chk_47p_sm6 0 1 = true := by decide
private lemma dr_47p_sm6_chunks_ok : allTree chk_47p_sm6 1 0 = true := by
  have n_d1_0 : allTree chk_47p_sm6 1 0 = true := allTree_succ_intro dr_47p_sm6_c_0 dr_47p_sm6_c_1
  exact n_d1_0

private def ksB_47p_sm7 : List (ℕ × ℕ) := [(227, 65), (228, 13), (229, 8), (230, 16), (231, 8), (232, 22), (233, 10), (234, 32), (235, 11), (236, 62), (237, 13), (239, 17), (240, 9), (241, 22), (242, 10), (243, 32), (244, 11), (245, 60), (246, 14), (247, 459), (248, 17), (249, 9), (250, 22)]
private lemma ksB_47p_sm7_sort : strictSorted (ksB_47p_sm7.map Prod.fst) = true := by decide
private lemma ksB_47p_sm7_ok : ksB_47p_sm7.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 47 true kb.2 kb.1) = true := by decide

private def chk_47p_sm7 (j : ℕ) : Bool := checkDRChunk 47 true mac_47p ksB_47p_sm7 16 5 (j * 2 ^ 5)
private lemma dr_47p_sm7_c_0 : allTree chk_47p_sm7 0 0 = true := by decide
private lemma dr_47p_sm7_c_1 : allTree chk_47p_sm7 0 1 = true := by decide
private lemma dr_47p_sm7_c_2 : allTree chk_47p_sm7 0 2 = true := by decide
private lemma dr_47p_sm7_c_3 : allTree chk_47p_sm7 0 3 = true := by decide
private lemma dr_47p_sm7_c_4 : allTree chk_47p_sm7 0 4 = true := by decide
private lemma dr_47p_sm7_c_5 : allTree chk_47p_sm7 0 5 = true := by decide
private lemma dr_47p_sm7_c_6 : allTree chk_47p_sm7 0 6 = true := by decide
private lemma dr_47p_sm7_c_7 : allTree chk_47p_sm7 0 7 = true := by decide
private lemma dr_47p_sm7_chunks_ok : allTree chk_47p_sm7 3 0 = true := by
  have n_d1_0 : allTree chk_47p_sm7 1 0 = true := allTree_succ_intro dr_47p_sm7_c_0 dr_47p_sm7_c_1
  have n_d1_2 : allTree chk_47p_sm7 1 2 = true := allTree_succ_intro dr_47p_sm7_c_2 dr_47p_sm7_c_3
  have n_d2_0 : allTree chk_47p_sm7 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_47p_sm7 1 4 = true := allTree_succ_intro dr_47p_sm7_c_4 dr_47p_sm7_c_5
  have n_d1_6 : allTree chk_47p_sm7 1 6 = true := allTree_succ_intro dr_47p_sm7_c_6 dr_47p_sm7_c_7
  have n_d2_4 : allTree chk_47p_sm7 2 4 = true := allTree_succ_intro n_d1_4 n_d1_6
  have n_d3_0 : allTree chk_47p_sm7 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  exact n_d3_0
private def cov_47p_fn : ℕ → Bool := checkKsCover 2 250 [ksB_47p_big, ksB_47p_sm0, ksB_47p_sm1, ksB_47p_sm2, ksB_47p_sm3, ksB_47p_sm4, ksB_47p_sm5, ksB_47p_sm6, ksB_47p_sm7]
private lemma cov_47p_c0 : allTree cov_47p_fn 6 0 = true := by decide
private lemma cov_47p_c1 : allTree cov_47p_fn 6 64 = true := by decide
private lemma cov_47p_c2 : allTree cov_47p_fn 6 128 = true := by decide
private lemma cov_47p_c3 : allTree cov_47p_fn 6 192 = true := by decide
private lemma cov_47p_c4 : allTree cov_47p_fn 6 256 = true := by decide
private lemma cov_47p_c5 : allTree cov_47p_fn 6 320 = true := by decide
private lemma cov_47p_c6 : allTree cov_47p_fn 6 384 = true := by decide
private lemma cov_47p_c7 : allTree cov_47p_fn 6 448 = true := by decide

private lemma cov_47p_ok : allTree cov_47p_fn 9 0 = true := by
  have g0 := allTree_succ_intro cov_47p_c0 cov_47p_c1
  have g1 := allTree_succ_intro cov_47p_c2 cov_47p_c3
  have g2 := allTree_succ_intro cov_47p_c4 cov_47p_c5
  have g3 := allTree_succ_intro cov_47p_c6 cov_47p_c7
  exact allTree_succ_intro (allTree_succ_intro g0 g1) (allTree_succ_intro g2 g3)


private lemma dr_47p_range_empty :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 47 1 k → False := by
  intro k hk_lo hk_hi c
  obtain ⟨L, hL_mem, ⟨k', B⟩, hkb_mem, hfst⟩ :=
    checkKsCover_mem (sublists := [ksB_47p_big, ksB_47p_sm0, ksB_47p_sm1, ksB_47p_sm2, ksB_47p_sm3, ksB_47p_sm4, ksB_47p_sm5, ksB_47p_sm6, ksB_47p_sm7]) cov_47p_ok hk_lo hk_hi (by omega)
  dsimp at hfst; subst hfst
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL_mem
  rcases hL_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkDRList_sound (a := 47) (k_hi := 250) (dOdd := 5) (dChunks := 4)
      (b := 1) (macT := mac_47p) (ksB := ksB_47p_big) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_47p check_mac_47p ksB_47p_big_sort ksB_47p_big_ok dr_47p_big_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 47) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := 1) (macT := mac_47p) (ksB := ksB_47p_sm0) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_47p check_mac_47p ksB_47p_sm0_sort ksB_47p_sm0_ok dr_47p_sm0_ok hkb_mem c
  · exact checkDRList_sound (a := 47) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := 1) (macT := mac_47p) (ksB := ksB_47p_sm1) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_47p check_mac_47p ksB_47p_sm1_sort ksB_47p_sm1_ok dr_47p_sm1_ok hkb_mem c
  · exact checkDRList_sound (a := 47) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := 1) (macT := mac_47p) (ksB := ksB_47p_sm2) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_47p check_mac_47p ksB_47p_sm2_sort ksB_47p_sm2_ok dr_47p_sm2_ok hkb_mem c
  · exact checkDRList_sound (a := 47) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := 1) (macT := mac_47p) (ksB := ksB_47p_sm3) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_47p check_mac_47p ksB_47p_sm3_sort ksB_47p_sm3_ok dr_47p_sm3_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 47) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := 1) (macT := mac_47p) (ksB := ksB_47p_sm4) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_47p check_mac_47p ksB_47p_sm4_sort ksB_47p_sm4_ok dr_47p_sm4_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 47) (k_hi := 250) (dOdd := 5) (dChunks := 1)
      (b := 1) (macT := mac_47p) (ksB := ksB_47p_sm5) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_47p check_mac_47p ksB_47p_sm5_sort ksB_47p_sm5_ok dr_47p_sm5_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 47) (k_hi := 250) (dOdd := 5) (dChunks := 1)
      (b := 1) (macT := mac_47p) (ksB := ksB_47p_sm6) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_47p check_mac_47p ksB_47p_sm6_sort ksB_47p_sm6_ok dr_47p_sm6_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 47) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := 1) (macT := mac_47p) (ksB := ksB_47p_sm7) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_47p check_mac_47p ksB_47p_sm7_sort ksB_47p_sm7_ok dr_47p_sm7_chunks_ok hkb_mem c

private def mac_47m (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) ((3, 207646, 793)) ((4, 9759362, 113481))) (cond (Nat.ble r 6) ((6, 21558430658, 419191707)) ((3, 415292, 11315)))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) ((2, 70688, 2479)) ((3, 415292, 17807))) (cond (Nat.ble r 14) ((4, 9759362, 494745)) ((1, 188, 11))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) ((2, 4418, 293)) ((2, 8836, 655))) (cond (Nat.ble r 22) ((4, 19518724, 1599451)) ((3, 207646, 18635)))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) ((3, 1661168, 162079)) ((5, 458690014, 48335951))) (cond (Nat.ble r 30) ((4, 19518724, 2209411)) ((3, 207646, 25121)))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) ((4, 9759362, 1257191)) ((4, 19518724, 2666803))) (cond (Nat.ble r 38) ((6, 43116861316, 6227991079)) ((5, 458690014, 69833657)))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) ((3, 830584, 132951)) ((5, 458690014, 77004071))) (cond (Nat.ble r 46) ((4, 19518724, 3429331)) ((3, 207646, 38093))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) ((4, 9759362, 1867145)) ((2, 17672, 3519))) (cond (Nat.ble r 54) ((4, 39037448, 8078583)) ((3, 207646, 44591)))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) ((5, 917380028, 204180619)) ((5, 458690014, 105672203))) (cond (Nat.ble r 62) ((4, 39037448, 9298503)) ((3, 207646, 51077))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) ((4, 9759362, 2477111)) ((2, 35344, 9247))) (cond (Nat.ble r 70) ((4, 78074896, 21036847)) ((3, 207646, 57569)))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) ((3, 415292, 118387)) ((3, 207646, 60815))) (cond (Nat.ble r 78) ((2, 141376, 42511)) ((1, 94, 29))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) ((2, 8836, 2795)) ((1, 3008, 975))) (cond (Nat.ble r 86) ((3, 3322336, 1102831)) ((2, 4418, 1501)))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) ((5, 458690014, 159426561)) ((4, 9759362, 3468265))) (cond (Nat.ble r 94) ((3, 1661168, 603327)) ((2, 4418, 1639)))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) ((4, 19518724, 7394063)) ((3, 830584, 321127))) (cond (Nat.ble r 102) ((5, 1834760056, 723710911)) ((4, 9759362, 3925663)))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) ((5, 458690014, 188094681)) ((4, 9759362, 4078225))) (cond (Nat.ble r 110) ((3, 830584, 353575)) ((2, 4418, 1915))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) ((2, 17672, 7799)) ((3, 415292, 186519))) (cond (Nat.ble r 118) ((5, 917380028, 419191707)) ((4, 9759362, 4535617)))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) ((5, 458690014, 216762813)) ((6, 21558430658, 10356201205))) (cond (Nat.ble r 126) ((5, 917380028, 447859827)) ((4, 9759362, 4840459)))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) ((2, 35344, 17807)) ((3, 415292, 212475))) (cond (Nat.ble r 134) ((5, 917380028, 476527959)) ((4, 9759362, 5145583)))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) ((3, 207646, 111105)) ((4, 9759362, 5298145))) (cond (Nat.ble r 142) ((3, 415292, 228699)) ((2, 4418, 2467))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) ((1, 6016, 3407)) ((3, 207646, 119215))) (cond (Nat.ble r 150) ((5, 458690014, 266932105)) ((2, 8836, 5211)))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) ((4, 9759362, 5831895)) ((4, 19518724, 11816211))) (cond (Nat.ble r 158) ((5, 458690014, 281266165)) ((2, 8836, 5487)))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) ((3, 830584, 522287)) ((5, 458690014, 292014877))) (cond (Nat.ble r 166) ((7, 1013246240926, 652980910819)) ((4, 19518724, 12731007)))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) ((4, 9759362, 6441855)) ((4, 19518724, 13036131))) (cond (Nat.ble r 174) ((5, 458690014, 309934285)) ((2, 8836, 6039))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) ((3, 415292, 287099)) ((3, 207646, 145171))) (cond (Nat.ble r 182) ((5, 458690014, 324268357)) ((2, 17672, 12631)))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) ((6, 21558430658, 15577459875)) ((4, 39037448, 28512103))) (cond (Nat.ble r 190) ((5, 458690014, 338602417)) ((2, 17672, 13183))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) ((3, 415292, 313055)) ((3, 207646, 158149))) (cond (Nat.ble r 198) ((5, 458690014, 352936483)) ((2, 35344, 27471)))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) ((4, 9759362, 7661775)) ((2, 70688, 56047))) (cond (Nat.ble r 206) ((3, 207646, 166261)) ((0, 256, 207))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) ((3, 207646, 169505)) ((2, 4418, 3641))) (cond (Nat.ble r 214) ((4, 9759362, 8119247)) ((1, 1504, 1263)))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) ((4, 19518724, 16543471)) ((3, 1661168, 1420927))) (cond (Nat.ble r 222) ((4, 9759362, 8424227)) ((1, 752, 655)))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) ((5, 458690014, 403105487)) ((4, 9759362, 8652923))) (cond (Nat.ble r 230) ((6, 21558430658, 19282818533)) ((3, 830584, 749391)))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) ((4, 19518724, 17763391)) ((3, 830584, 762375))) (cond (Nat.ble r 238) ((4, 9759362, 9034187)) ((1, 376, 351))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) ((3, 207646, 195461)) ((4, 9759362, 9262877))) (cond (Nat.ble r 246) ((6, 21558430658, 20630220443)) ((3, 415292, 400651)))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) ((4, 39037448, 37966623)) ((5, 917380028, 899379427))) (cond (Nat.ble r 254) ((6, 21558430658, 21303921263)) ((3, 415292, 413623))))))))
private lemma check_mac_47m : checkMacTable 47 false mac_47m = true := by decide
private lemma hpow_47m : fastPowR 47 10 250 < (((2 ^ 256) ^ 2) ^ 2) ^ 2 := by decide


private def ksB_47m_big : List (ℕ × ℕ) := [(110, 708), (220, 708), (229, 8299)]
private lemma ksB_47m_big_sort : strictSorted (ksB_47m_big.map Prod.fst) = true := by decide
private lemma ksB_47m_big_ok : ksB_47m_big.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 8 * 2 ^ 5)) &&
    checkBmin2048 47 false kb.2 kb.1) = true := by decide

private def chk_47m_big (j : ℕ) : Bool := checkDRChunk 47 false mac_47m ksB_47m_big 16 5 (j * 2 ^ 5)
private lemma dr_47m_big_c_0 : allTree chk_47m_big 0 0 = true := by decide
private lemma dr_47m_big_c_1 : allTree chk_47m_big 0 1 = true := by decide
private lemma dr_47m_big_c_2 : allTree chk_47m_big 0 2 = true := by decide
private lemma dr_47m_big_c_3 : allTree chk_47m_big 0 3 = true := by decide
private lemma dr_47m_big_c_4 : allTree chk_47m_big 0 4 = true := by decide
private lemma dr_47m_big_c_5 : allTree chk_47m_big 0 5 = true := by decide
private lemma dr_47m_big_c_6 : allTree chk_47m_big 0 6 = true := by decide
private lemma dr_47m_big_c_7 : allTree chk_47m_big 0 7 = true := by decide
private lemma dr_47m_big_c_8 : allTree chk_47m_big 0 8 = true := by decide
private lemma dr_47m_big_c_9 : allTree chk_47m_big 0 9 = true := by decide
private lemma dr_47m_big_c_10 : allTree chk_47m_big 0 10 = true := by decide
private lemma dr_47m_big_c_11 : allTree chk_47m_big 0 11 = true := by decide
private lemma dr_47m_big_c_12 : allTree chk_47m_big 0 12 = true := by decide
private lemma dr_47m_big_c_13 : allTree chk_47m_big 0 13 = true := by decide
private lemma dr_47m_big_c_14 : allTree chk_47m_big 0 14 = true := by decide
private lemma dr_47m_big_c_15 : allTree chk_47m_big 0 15 = true := by decide
private lemma dr_47m_big_c_16 : allTree chk_47m_big 0 16 = true := by decide
private lemma dr_47m_big_c_17 : allTree chk_47m_big 0 17 = true := by decide
private lemma dr_47m_big_c_18 : allTree chk_47m_big 0 18 = true := by decide
private lemma dr_47m_big_c_19 : allTree chk_47m_big 0 19 = true := by decide
private lemma dr_47m_big_c_20 : allTree chk_47m_big 0 20 = true := by decide
private lemma dr_47m_big_c_21 : allTree chk_47m_big 0 21 = true := by decide
private lemma dr_47m_big_c_22 : allTree chk_47m_big 0 22 = true := by decide
private lemma dr_47m_big_c_23 : allTree chk_47m_big 0 23 = true := by decide
private lemma dr_47m_big_c_24 : allTree chk_47m_big 0 24 = true := by decide
private lemma dr_47m_big_c_25 : allTree chk_47m_big 0 25 = true := by decide
private lemma dr_47m_big_c_26 : allTree chk_47m_big 0 26 = true := by decide
private lemma dr_47m_big_c_27 : allTree chk_47m_big 0 27 = true := by decide
private lemma dr_47m_big_c_28 : allTree chk_47m_big 0 28 = true := by decide
private lemma dr_47m_big_c_29 : allTree chk_47m_big 0 29 = true := by decide
private lemma dr_47m_big_c_30 : allTree chk_47m_big 0 30 = true := by decide
private lemma dr_47m_big_c_31 : allTree chk_47m_big 0 31 = true := by decide
private lemma dr_47m_big_c_32 : allTree chk_47m_big 0 32 = true := by decide
private lemma dr_47m_big_c_33 : allTree chk_47m_big 0 33 = true := by decide
private lemma dr_47m_big_c_34 : allTree chk_47m_big 0 34 = true := by decide
private lemma dr_47m_big_c_35 : allTree chk_47m_big 0 35 = true := by decide
private lemma dr_47m_big_c_36 : allTree chk_47m_big 0 36 = true := by decide
private lemma dr_47m_big_c_37 : allTree chk_47m_big 0 37 = true := by decide
private lemma dr_47m_big_c_38 : allTree chk_47m_big 0 38 = true := by decide
private lemma dr_47m_big_c_39 : allTree chk_47m_big 0 39 = true := by decide
private lemma dr_47m_big_c_40 : allTree chk_47m_big 0 40 = true := by decide
private lemma dr_47m_big_c_41 : allTree chk_47m_big 0 41 = true := by decide
private lemma dr_47m_big_c_42 : allTree chk_47m_big 0 42 = true := by decide
private lemma dr_47m_big_c_43 : allTree chk_47m_big 0 43 = true := by decide
private lemma dr_47m_big_c_44 : allTree chk_47m_big 0 44 = true := by decide
private lemma dr_47m_big_c_45 : allTree chk_47m_big 0 45 = true := by decide
private lemma dr_47m_big_c_46 : allTree chk_47m_big 0 46 = true := by decide
private lemma dr_47m_big_c_47 : allTree chk_47m_big 0 47 = true := by decide
private lemma dr_47m_big_c_48 : allTree chk_47m_big 0 48 = true := by decide
private lemma dr_47m_big_c_49 : allTree chk_47m_big 0 49 = true := by decide
private lemma dr_47m_big_c_50 : allTree chk_47m_big 0 50 = true := by decide
private lemma dr_47m_big_c_51 : allTree chk_47m_big 0 51 = true := by decide
private lemma dr_47m_big_c_52 : allTree chk_47m_big 0 52 = true := by decide
private lemma dr_47m_big_c_53 : allTree chk_47m_big 0 53 = true := by decide
private lemma dr_47m_big_c_54 : allTree chk_47m_big 0 54 = true := by decide
private lemma dr_47m_big_c_55 : allTree chk_47m_big 0 55 = true := by decide
private lemma dr_47m_big_c_56 : allTree chk_47m_big 0 56 = true := by decide
private lemma dr_47m_big_c_57 : allTree chk_47m_big 0 57 = true := by decide
private lemma dr_47m_big_c_58 : allTree chk_47m_big 0 58 = true := by decide
private lemma dr_47m_big_c_59 : allTree chk_47m_big 0 59 = true := by decide
private lemma dr_47m_big_c_60 : allTree chk_47m_big 0 60 = true := by decide
private lemma dr_47m_big_c_61 : allTree chk_47m_big 0 61 = true := by decide
private lemma dr_47m_big_c_62 : allTree chk_47m_big 0 62 = true := by decide
private lemma dr_47m_big_c_63 : allTree chk_47m_big 0 63 = true := by decide
private lemma dr_47m_big_c_64 : allTree chk_47m_big 0 64 = true := by decide
private lemma dr_47m_big_c_65 : allTree chk_47m_big 0 65 = true := by decide
private lemma dr_47m_big_c_66 : allTree chk_47m_big 0 66 = true := by decide
private lemma dr_47m_big_c_67 : allTree chk_47m_big 0 67 = true := by decide
private lemma dr_47m_big_c_68 : allTree chk_47m_big 0 68 = true := by decide
private lemma dr_47m_big_c_69 : allTree chk_47m_big 0 69 = true := by decide
private lemma dr_47m_big_c_70 : allTree chk_47m_big 0 70 = true := by decide
private lemma dr_47m_big_c_71 : allTree chk_47m_big 0 71 = true := by decide
private lemma dr_47m_big_c_72 : allTree chk_47m_big 0 72 = true := by decide
private lemma dr_47m_big_c_73 : allTree chk_47m_big 0 73 = true := by decide
private lemma dr_47m_big_c_74 : allTree chk_47m_big 0 74 = true := by decide
private lemma dr_47m_big_c_75 : allTree chk_47m_big 0 75 = true := by decide
private lemma dr_47m_big_c_76 : allTree chk_47m_big 0 76 = true := by decide
private lemma dr_47m_big_c_77 : allTree chk_47m_big 0 77 = true := by decide
private lemma dr_47m_big_c_78 : allTree chk_47m_big 0 78 = true := by decide
private lemma dr_47m_big_c_79 : allTree chk_47m_big 0 79 = true := by decide
private lemma dr_47m_big_c_80 : allTree chk_47m_big 0 80 = true := by decide
private lemma dr_47m_big_c_81 : allTree chk_47m_big 0 81 = true := by decide
private lemma dr_47m_big_c_82 : allTree chk_47m_big 0 82 = true := by decide
private lemma dr_47m_big_c_83 : allTree chk_47m_big 0 83 = true := by decide
private lemma dr_47m_big_c_84 : allTree chk_47m_big 0 84 = true := by decide
private lemma dr_47m_big_c_85 : allTree chk_47m_big 0 85 = true := by decide
private lemma dr_47m_big_c_86 : allTree chk_47m_big 0 86 = true := by decide
private lemma dr_47m_big_c_87 : allTree chk_47m_big 0 87 = true := by decide
private lemma dr_47m_big_c_88 : allTree chk_47m_big 0 88 = true := by decide
private lemma dr_47m_big_c_89 : allTree chk_47m_big 0 89 = true := by decide
private lemma dr_47m_big_c_90 : allTree chk_47m_big 0 90 = true := by decide
private lemma dr_47m_big_c_91 : allTree chk_47m_big 0 91 = true := by decide
private lemma dr_47m_big_c_92 : allTree chk_47m_big 0 92 = true := by decide
private lemma dr_47m_big_c_93 : allTree chk_47m_big 0 93 = true := by decide
private lemma dr_47m_big_c_94 : allTree chk_47m_big 0 94 = true := by decide
private lemma dr_47m_big_c_95 : allTree chk_47m_big 0 95 = true := by decide
private lemma dr_47m_big_c_96 : allTree chk_47m_big 0 96 = true := by decide
private lemma dr_47m_big_c_97 : allTree chk_47m_big 0 97 = true := by decide
private lemma dr_47m_big_c_98 : allTree chk_47m_big 0 98 = true := by decide
private lemma dr_47m_big_c_99 : allTree chk_47m_big 0 99 = true := by decide
private lemma dr_47m_big_c_100 : allTree chk_47m_big 0 100 = true := by decide
private lemma dr_47m_big_c_101 : allTree chk_47m_big 0 101 = true := by decide
private lemma dr_47m_big_c_102 : allTree chk_47m_big 0 102 = true := by decide
private lemma dr_47m_big_c_103 : allTree chk_47m_big 0 103 = true := by decide
private lemma dr_47m_big_c_104 : allTree chk_47m_big 0 104 = true := by decide
private lemma dr_47m_big_c_105 : allTree chk_47m_big 0 105 = true := by decide
private lemma dr_47m_big_c_106 : allTree chk_47m_big 0 106 = true := by decide
private lemma dr_47m_big_c_107 : allTree chk_47m_big 0 107 = true := by decide
private lemma dr_47m_big_c_108 : allTree chk_47m_big 0 108 = true := by decide
private lemma dr_47m_big_c_109 : allTree chk_47m_big 0 109 = true := by decide
private lemma dr_47m_big_c_110 : allTree chk_47m_big 0 110 = true := by decide
private lemma dr_47m_big_c_111 : allTree chk_47m_big 0 111 = true := by decide
private lemma dr_47m_big_c_112 : allTree chk_47m_big 0 112 = true := by decide
private lemma dr_47m_big_c_113 : allTree chk_47m_big 0 113 = true := by decide
private lemma dr_47m_big_c_114 : allTree chk_47m_big 0 114 = true := by decide
private lemma dr_47m_big_c_115 : allTree chk_47m_big 0 115 = true := by decide
private lemma dr_47m_big_c_116 : allTree chk_47m_big 0 116 = true := by decide
private lemma dr_47m_big_c_117 : allTree chk_47m_big 0 117 = true := by decide
private lemma dr_47m_big_c_118 : allTree chk_47m_big 0 118 = true := by decide
private lemma dr_47m_big_c_119 : allTree chk_47m_big 0 119 = true := by decide
private lemma dr_47m_big_c_120 : allTree chk_47m_big 0 120 = true := by decide
private lemma dr_47m_big_c_121 : allTree chk_47m_big 0 121 = true := by decide
private lemma dr_47m_big_c_122 : allTree chk_47m_big 0 122 = true := by decide
private lemma dr_47m_big_c_123 : allTree chk_47m_big 0 123 = true := by decide
private lemma dr_47m_big_c_124 : allTree chk_47m_big 0 124 = true := by decide
private lemma dr_47m_big_c_125 : allTree chk_47m_big 0 125 = true := by decide
private lemma dr_47m_big_c_126 : allTree chk_47m_big 0 126 = true := by decide
private lemma dr_47m_big_c_127 : allTree chk_47m_big 0 127 = true := by decide
private lemma dr_47m_big_c_128 : allTree chk_47m_big 0 128 = true := by decide
private lemma dr_47m_big_c_129 : allTree chk_47m_big 0 129 = true := by decide
private lemma dr_47m_big_emp_d1_130 : allTree chk_47m_big 1 130 = true := by decide
private lemma dr_47m_big_emp_d2_132 : allTree chk_47m_big 2 132 = true := by decide
private lemma dr_47m_big_emp_d3_136 : allTree chk_47m_big 3 136 = true := by decide
private lemma dr_47m_big_emp_d4_144 : allTree chk_47m_big 4 144 = true := by decide
private lemma dr_47m_big_emp_d5_160 : allTree chk_47m_big 5 160 = true := by decide
private lemma dr_47m_big_emp_d6_192 : allTree chk_47m_big 6 192 = true := by decide
private lemma dr_47m_big_chunks_ok : allTree chk_47m_big 8 0 = true := by
  have n_d1_0 : allTree chk_47m_big 1 0 = true := allTree_succ_intro dr_47m_big_c_0 dr_47m_big_c_1
  have n_d1_2 : allTree chk_47m_big 1 2 = true := allTree_succ_intro dr_47m_big_c_2 dr_47m_big_c_3
  have n_d2_0 : allTree chk_47m_big 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_47m_big 1 4 = true := allTree_succ_intro dr_47m_big_c_4 dr_47m_big_c_5
  have n_d1_6 : allTree chk_47m_big 1 6 = true := allTree_succ_intro dr_47m_big_c_6 dr_47m_big_c_7
  have n_d2_4 : allTree chk_47m_big 2 4 = true := allTree_succ_intro n_d1_4 n_d1_6
  have n_d3_0 : allTree chk_47m_big 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  have n_d1_8 : allTree chk_47m_big 1 8 = true := allTree_succ_intro dr_47m_big_c_8 dr_47m_big_c_9
  have n_d1_10 : allTree chk_47m_big 1 10 = true := allTree_succ_intro dr_47m_big_c_10 dr_47m_big_c_11
  have n_d2_8 : allTree chk_47m_big 2 8 = true := allTree_succ_intro n_d1_8 n_d1_10
  have n_d1_12 : allTree chk_47m_big 1 12 = true := allTree_succ_intro dr_47m_big_c_12 dr_47m_big_c_13
  have n_d1_14 : allTree chk_47m_big 1 14 = true := allTree_succ_intro dr_47m_big_c_14 dr_47m_big_c_15
  have n_d2_12 : allTree chk_47m_big 2 12 = true := allTree_succ_intro n_d1_12 n_d1_14
  have n_d3_8 : allTree chk_47m_big 3 8 = true := allTree_succ_intro n_d2_8 n_d2_12
  have n_d4_0 : allTree chk_47m_big 4 0 = true := allTree_succ_intro n_d3_0 n_d3_8
  have n_d1_16 : allTree chk_47m_big 1 16 = true := allTree_succ_intro dr_47m_big_c_16 dr_47m_big_c_17
  have n_d1_18 : allTree chk_47m_big 1 18 = true := allTree_succ_intro dr_47m_big_c_18 dr_47m_big_c_19
  have n_d2_16 : allTree chk_47m_big 2 16 = true := allTree_succ_intro n_d1_16 n_d1_18
  have n_d1_20 : allTree chk_47m_big 1 20 = true := allTree_succ_intro dr_47m_big_c_20 dr_47m_big_c_21
  have n_d1_22 : allTree chk_47m_big 1 22 = true := allTree_succ_intro dr_47m_big_c_22 dr_47m_big_c_23
  have n_d2_20 : allTree chk_47m_big 2 20 = true := allTree_succ_intro n_d1_20 n_d1_22
  have n_d3_16 : allTree chk_47m_big 3 16 = true := allTree_succ_intro n_d2_16 n_d2_20
  have n_d1_24 : allTree chk_47m_big 1 24 = true := allTree_succ_intro dr_47m_big_c_24 dr_47m_big_c_25
  have n_d1_26 : allTree chk_47m_big 1 26 = true := allTree_succ_intro dr_47m_big_c_26 dr_47m_big_c_27
  have n_d2_24 : allTree chk_47m_big 2 24 = true := allTree_succ_intro n_d1_24 n_d1_26
  have n_d1_28 : allTree chk_47m_big 1 28 = true := allTree_succ_intro dr_47m_big_c_28 dr_47m_big_c_29
  have n_d1_30 : allTree chk_47m_big 1 30 = true := allTree_succ_intro dr_47m_big_c_30 dr_47m_big_c_31
  have n_d2_28 : allTree chk_47m_big 2 28 = true := allTree_succ_intro n_d1_28 n_d1_30
  have n_d3_24 : allTree chk_47m_big 3 24 = true := allTree_succ_intro n_d2_24 n_d2_28
  have n_d4_16 : allTree chk_47m_big 4 16 = true := allTree_succ_intro n_d3_16 n_d3_24
  have n_d5_0 : allTree chk_47m_big 5 0 = true := allTree_succ_intro n_d4_0 n_d4_16
  have n_d1_32 : allTree chk_47m_big 1 32 = true := allTree_succ_intro dr_47m_big_c_32 dr_47m_big_c_33
  have n_d1_34 : allTree chk_47m_big 1 34 = true := allTree_succ_intro dr_47m_big_c_34 dr_47m_big_c_35
  have n_d2_32 : allTree chk_47m_big 2 32 = true := allTree_succ_intro n_d1_32 n_d1_34
  have n_d1_36 : allTree chk_47m_big 1 36 = true := allTree_succ_intro dr_47m_big_c_36 dr_47m_big_c_37
  have n_d1_38 : allTree chk_47m_big 1 38 = true := allTree_succ_intro dr_47m_big_c_38 dr_47m_big_c_39
  have n_d2_36 : allTree chk_47m_big 2 36 = true := allTree_succ_intro n_d1_36 n_d1_38
  have n_d3_32 : allTree chk_47m_big 3 32 = true := allTree_succ_intro n_d2_32 n_d2_36
  have n_d1_40 : allTree chk_47m_big 1 40 = true := allTree_succ_intro dr_47m_big_c_40 dr_47m_big_c_41
  have n_d1_42 : allTree chk_47m_big 1 42 = true := allTree_succ_intro dr_47m_big_c_42 dr_47m_big_c_43
  have n_d2_40 : allTree chk_47m_big 2 40 = true := allTree_succ_intro n_d1_40 n_d1_42
  have n_d1_44 : allTree chk_47m_big 1 44 = true := allTree_succ_intro dr_47m_big_c_44 dr_47m_big_c_45
  have n_d1_46 : allTree chk_47m_big 1 46 = true := allTree_succ_intro dr_47m_big_c_46 dr_47m_big_c_47
  have n_d2_44 : allTree chk_47m_big 2 44 = true := allTree_succ_intro n_d1_44 n_d1_46
  have n_d3_40 : allTree chk_47m_big 3 40 = true := allTree_succ_intro n_d2_40 n_d2_44
  have n_d4_32 : allTree chk_47m_big 4 32 = true := allTree_succ_intro n_d3_32 n_d3_40
  have n_d1_48 : allTree chk_47m_big 1 48 = true := allTree_succ_intro dr_47m_big_c_48 dr_47m_big_c_49
  have n_d1_50 : allTree chk_47m_big 1 50 = true := allTree_succ_intro dr_47m_big_c_50 dr_47m_big_c_51
  have n_d2_48 : allTree chk_47m_big 2 48 = true := allTree_succ_intro n_d1_48 n_d1_50
  have n_d1_52 : allTree chk_47m_big 1 52 = true := allTree_succ_intro dr_47m_big_c_52 dr_47m_big_c_53
  have n_d1_54 : allTree chk_47m_big 1 54 = true := allTree_succ_intro dr_47m_big_c_54 dr_47m_big_c_55
  have n_d2_52 : allTree chk_47m_big 2 52 = true := allTree_succ_intro n_d1_52 n_d1_54
  have n_d3_48 : allTree chk_47m_big 3 48 = true := allTree_succ_intro n_d2_48 n_d2_52
  have n_d1_56 : allTree chk_47m_big 1 56 = true := allTree_succ_intro dr_47m_big_c_56 dr_47m_big_c_57
  have n_d1_58 : allTree chk_47m_big 1 58 = true := allTree_succ_intro dr_47m_big_c_58 dr_47m_big_c_59
  have n_d2_56 : allTree chk_47m_big 2 56 = true := allTree_succ_intro n_d1_56 n_d1_58
  have n_d1_60 : allTree chk_47m_big 1 60 = true := allTree_succ_intro dr_47m_big_c_60 dr_47m_big_c_61
  have n_d1_62 : allTree chk_47m_big 1 62 = true := allTree_succ_intro dr_47m_big_c_62 dr_47m_big_c_63
  have n_d2_60 : allTree chk_47m_big 2 60 = true := allTree_succ_intro n_d1_60 n_d1_62
  have n_d3_56 : allTree chk_47m_big 3 56 = true := allTree_succ_intro n_d2_56 n_d2_60
  have n_d4_48 : allTree chk_47m_big 4 48 = true := allTree_succ_intro n_d3_48 n_d3_56
  have n_d5_32 : allTree chk_47m_big 5 32 = true := allTree_succ_intro n_d4_32 n_d4_48
  have n_d6_0 : allTree chk_47m_big 6 0 = true := allTree_succ_intro n_d5_0 n_d5_32
  have n_d1_64 : allTree chk_47m_big 1 64 = true := allTree_succ_intro dr_47m_big_c_64 dr_47m_big_c_65
  have n_d1_66 : allTree chk_47m_big 1 66 = true := allTree_succ_intro dr_47m_big_c_66 dr_47m_big_c_67
  have n_d2_64 : allTree chk_47m_big 2 64 = true := allTree_succ_intro n_d1_64 n_d1_66
  have n_d1_68 : allTree chk_47m_big 1 68 = true := allTree_succ_intro dr_47m_big_c_68 dr_47m_big_c_69
  have n_d1_70 : allTree chk_47m_big 1 70 = true := allTree_succ_intro dr_47m_big_c_70 dr_47m_big_c_71
  have n_d2_68 : allTree chk_47m_big 2 68 = true := allTree_succ_intro n_d1_68 n_d1_70
  have n_d3_64 : allTree chk_47m_big 3 64 = true := allTree_succ_intro n_d2_64 n_d2_68
  have n_d1_72 : allTree chk_47m_big 1 72 = true := allTree_succ_intro dr_47m_big_c_72 dr_47m_big_c_73
  have n_d1_74 : allTree chk_47m_big 1 74 = true := allTree_succ_intro dr_47m_big_c_74 dr_47m_big_c_75
  have n_d2_72 : allTree chk_47m_big 2 72 = true := allTree_succ_intro n_d1_72 n_d1_74
  have n_d1_76 : allTree chk_47m_big 1 76 = true := allTree_succ_intro dr_47m_big_c_76 dr_47m_big_c_77
  have n_d1_78 : allTree chk_47m_big 1 78 = true := allTree_succ_intro dr_47m_big_c_78 dr_47m_big_c_79
  have n_d2_76 : allTree chk_47m_big 2 76 = true := allTree_succ_intro n_d1_76 n_d1_78
  have n_d3_72 : allTree chk_47m_big 3 72 = true := allTree_succ_intro n_d2_72 n_d2_76
  have n_d4_64 : allTree chk_47m_big 4 64 = true := allTree_succ_intro n_d3_64 n_d3_72
  have n_d1_80 : allTree chk_47m_big 1 80 = true := allTree_succ_intro dr_47m_big_c_80 dr_47m_big_c_81
  have n_d1_82 : allTree chk_47m_big 1 82 = true := allTree_succ_intro dr_47m_big_c_82 dr_47m_big_c_83
  have n_d2_80 : allTree chk_47m_big 2 80 = true := allTree_succ_intro n_d1_80 n_d1_82
  have n_d1_84 : allTree chk_47m_big 1 84 = true := allTree_succ_intro dr_47m_big_c_84 dr_47m_big_c_85
  have n_d1_86 : allTree chk_47m_big 1 86 = true := allTree_succ_intro dr_47m_big_c_86 dr_47m_big_c_87
  have n_d2_84 : allTree chk_47m_big 2 84 = true := allTree_succ_intro n_d1_84 n_d1_86
  have n_d3_80 : allTree chk_47m_big 3 80 = true := allTree_succ_intro n_d2_80 n_d2_84
  have n_d1_88 : allTree chk_47m_big 1 88 = true := allTree_succ_intro dr_47m_big_c_88 dr_47m_big_c_89
  have n_d1_90 : allTree chk_47m_big 1 90 = true := allTree_succ_intro dr_47m_big_c_90 dr_47m_big_c_91
  have n_d2_88 : allTree chk_47m_big 2 88 = true := allTree_succ_intro n_d1_88 n_d1_90
  have n_d1_92 : allTree chk_47m_big 1 92 = true := allTree_succ_intro dr_47m_big_c_92 dr_47m_big_c_93
  have n_d1_94 : allTree chk_47m_big 1 94 = true := allTree_succ_intro dr_47m_big_c_94 dr_47m_big_c_95
  have n_d2_92 : allTree chk_47m_big 2 92 = true := allTree_succ_intro n_d1_92 n_d1_94
  have n_d3_88 : allTree chk_47m_big 3 88 = true := allTree_succ_intro n_d2_88 n_d2_92
  have n_d4_80 : allTree chk_47m_big 4 80 = true := allTree_succ_intro n_d3_80 n_d3_88
  have n_d5_64 : allTree chk_47m_big 5 64 = true := allTree_succ_intro n_d4_64 n_d4_80
  have n_d1_96 : allTree chk_47m_big 1 96 = true := allTree_succ_intro dr_47m_big_c_96 dr_47m_big_c_97
  have n_d1_98 : allTree chk_47m_big 1 98 = true := allTree_succ_intro dr_47m_big_c_98 dr_47m_big_c_99
  have n_d2_96 : allTree chk_47m_big 2 96 = true := allTree_succ_intro n_d1_96 n_d1_98
  have n_d1_100 : allTree chk_47m_big 1 100 = true := allTree_succ_intro dr_47m_big_c_100 dr_47m_big_c_101
  have n_d1_102 : allTree chk_47m_big 1 102 = true := allTree_succ_intro dr_47m_big_c_102 dr_47m_big_c_103
  have n_d2_100 : allTree chk_47m_big 2 100 = true := allTree_succ_intro n_d1_100 n_d1_102
  have n_d3_96 : allTree chk_47m_big 3 96 = true := allTree_succ_intro n_d2_96 n_d2_100
  have n_d1_104 : allTree chk_47m_big 1 104 = true := allTree_succ_intro dr_47m_big_c_104 dr_47m_big_c_105
  have n_d1_106 : allTree chk_47m_big 1 106 = true := allTree_succ_intro dr_47m_big_c_106 dr_47m_big_c_107
  have n_d2_104 : allTree chk_47m_big 2 104 = true := allTree_succ_intro n_d1_104 n_d1_106
  have n_d1_108 : allTree chk_47m_big 1 108 = true := allTree_succ_intro dr_47m_big_c_108 dr_47m_big_c_109
  have n_d1_110 : allTree chk_47m_big 1 110 = true := allTree_succ_intro dr_47m_big_c_110 dr_47m_big_c_111
  have n_d2_108 : allTree chk_47m_big 2 108 = true := allTree_succ_intro n_d1_108 n_d1_110
  have n_d3_104 : allTree chk_47m_big 3 104 = true := allTree_succ_intro n_d2_104 n_d2_108
  have n_d4_96 : allTree chk_47m_big 4 96 = true := allTree_succ_intro n_d3_96 n_d3_104
  have n_d1_112 : allTree chk_47m_big 1 112 = true := allTree_succ_intro dr_47m_big_c_112 dr_47m_big_c_113
  have n_d1_114 : allTree chk_47m_big 1 114 = true := allTree_succ_intro dr_47m_big_c_114 dr_47m_big_c_115
  have n_d2_112 : allTree chk_47m_big 2 112 = true := allTree_succ_intro n_d1_112 n_d1_114
  have n_d1_116 : allTree chk_47m_big 1 116 = true := allTree_succ_intro dr_47m_big_c_116 dr_47m_big_c_117
  have n_d1_118 : allTree chk_47m_big 1 118 = true := allTree_succ_intro dr_47m_big_c_118 dr_47m_big_c_119
  have n_d2_116 : allTree chk_47m_big 2 116 = true := allTree_succ_intro n_d1_116 n_d1_118
  have n_d3_112 : allTree chk_47m_big 3 112 = true := allTree_succ_intro n_d2_112 n_d2_116
  have n_d1_120 : allTree chk_47m_big 1 120 = true := allTree_succ_intro dr_47m_big_c_120 dr_47m_big_c_121
  have n_d1_122 : allTree chk_47m_big 1 122 = true := allTree_succ_intro dr_47m_big_c_122 dr_47m_big_c_123
  have n_d2_120 : allTree chk_47m_big 2 120 = true := allTree_succ_intro n_d1_120 n_d1_122
  have n_d1_124 : allTree chk_47m_big 1 124 = true := allTree_succ_intro dr_47m_big_c_124 dr_47m_big_c_125
  have n_d1_126 : allTree chk_47m_big 1 126 = true := allTree_succ_intro dr_47m_big_c_126 dr_47m_big_c_127
  have n_d2_124 : allTree chk_47m_big 2 124 = true := allTree_succ_intro n_d1_124 n_d1_126
  have n_d3_120 : allTree chk_47m_big 3 120 = true := allTree_succ_intro n_d2_120 n_d2_124
  have n_d4_112 : allTree chk_47m_big 4 112 = true := allTree_succ_intro n_d3_112 n_d3_120
  have n_d5_96 : allTree chk_47m_big 5 96 = true := allTree_succ_intro n_d4_96 n_d4_112
  have n_d6_64 : allTree chk_47m_big 6 64 = true := allTree_succ_intro n_d5_64 n_d5_96
  have n_d7_0 : allTree chk_47m_big 7 0 = true := allTree_succ_intro n_d6_0 n_d6_64
  have n_d1_128 : allTree chk_47m_big 1 128 = true := allTree_succ_intro dr_47m_big_c_128 dr_47m_big_c_129
  have n_d2_128 : allTree chk_47m_big 2 128 = true := allTree_succ_intro n_d1_128 dr_47m_big_emp_d1_130
  have n_d3_128 : allTree chk_47m_big 3 128 = true := allTree_succ_intro n_d2_128 dr_47m_big_emp_d2_132
  have n_d4_128 : allTree chk_47m_big 4 128 = true := allTree_succ_intro n_d3_128 dr_47m_big_emp_d3_136
  have n_d5_128 : allTree chk_47m_big 5 128 = true := allTree_succ_intro n_d4_128 dr_47m_big_emp_d4_144
  have n_d6_128 : allTree chk_47m_big 6 128 = true := allTree_succ_intro n_d5_128 dr_47m_big_emp_d5_160
  have n_d7_128 : allTree chk_47m_big 7 128 = true := allTree_succ_intro n_d6_128 dr_47m_big_emp_d6_192
  have n_d8_0 : allTree chk_47m_big 8 0 = true := allTree_succ_intro n_d7_0 n_d7_128
  exact n_d8_0

private def ksB_47m_sm0 : List (ℕ × ℕ) := [(2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (9, 1), (10, 1), (11, 4), (12, 1), (13, 2), (14, 1), (15, 2), (16, 1), (17, 2), (18, 1), (19, 2), (20, 7), (21, 2), (22, 4), (23, 1), (24, 3), (25, 1), (26, 2), (27, 1), (28, 2), (29, 11), (30, 2), (31, 5), (32, 2), (33, 4)]
private lemma ksB_47m_sm0_sort : strictSorted (ksB_47m_sm0.map Prod.fst) = true := by decide
private lemma ksB_47m_sm0_ok : ksB_47m_sm0.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 47 false kb.2 kb.1) = true := by decide

private def chk_47m_sm0 (j : ℕ) : Bool := checkDRChunk 47 false mac_47m ksB_47m_sm0 16 5 (j * 2 ^ 5)
private lemma dr_47m_sm0_ok : allTree chk_47m_sm0 0 0 = true := by decide

private def ksB_47m_sm1 : List (ℕ × ℕ) := [(34, 2), (35, 3), (36, 2), (37, 3), (38, 16), (39, 2), (40, 7), (41, 2), (42, 5), (43, 2), (44, 4), (45, 2), (46, 3), (47, 22), (48, 3), (49, 9), (50, 3), (51, 6), (52, 2), (53, 5), (54, 2), (55, 4), (56, 31), (57, 3), (58, 11), (59, 3), (60, 7), (61, 3), (62, 5), (63, 3), (64, 4), (65, 42)]
private lemma ksB_47m_sm1_sort : strictSorted (ksB_47m_sm1.map Prod.fst) = true := by decide
private lemma ksB_47m_sm1_ok : ksB_47m_sm1.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 47 false kb.2 kb.1) = true := by decide

private def chk_47m_sm1 (j : ℕ) : Bool := checkDRChunk 47 false mac_47m ksB_47m_sm1 16 5 (j * 2 ^ 5)
private lemma dr_47m_sm1_ok : allTree chk_47m_sm1 0 0 = true := by decide

private def ksB_47m_sm2 : List (ℕ × ℕ) := [(66, 4), (67, 14), (68, 3), (69, 8), (70, 3), (71, 6), (72, 3), (73, 5), (74, 58), (75, 4), (76, 16), (77, 4), (78, 10), (79, 3), (80, 7), (81, 3), (82, 6), (83, 83), (84, 5), (85, 19), (86, 4), (87, 11), (88, 4), (89, 8), (90, 4), (91, 6), (92, 128), (93, 5), (94, 22), (95, 5), (96, 13), (97, 4)]
private lemma ksB_47m_sm2_sort : strictSorted (ksB_47m_sm2.map Prod.fst) = true := by decide
private lemma ksB_47m_sm2_ok : ksB_47m_sm2.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 1 * 2 ^ 5)) &&
    checkBmin2048 47 false kb.2 kb.1) = true := by decide

private def chk_47m_sm2 (j : ℕ) : Bool := checkDRChunk 47 false mac_47m ksB_47m_sm2 16 5 (j * 2 ^ 5)
private lemma dr_47m_sm2_c_0 : allTree chk_47m_sm2 0 0 = true := by decide
private lemma dr_47m_sm2_c_1 : allTree chk_47m_sm2 0 1 = true := by decide
private lemma dr_47m_sm2_chunks_ok : allTree chk_47m_sm2 1 0 = true := by
  have n_d1_0 : allTree chk_47m_sm2 1 0 = true := allTree_succ_intro dr_47m_sm2_c_0 dr_47m_sm2_c_1
  exact n_d1_0

private def ksB_47m_sm3 : List (ℕ × ℕ) := [(98, 9), (99, 4), (100, 7), (101, 231), (102, 6), (103, 26), (104, 5), (105, 14), (106, 5), (107, 10), (108, 4), (109, 8), (111, 7), (112, 31), (113, 6), (114, 16), (115, 5), (116, 11), (117, 5), (118, 9), (119, 4), (120, 7), (121, 36), (122, 6), (123, 18), (124, 5), (125, 12), (126, 5), (127, 10), (128, 4), (129, 8), (130, 42)]
private lemma ksB_47m_sm3_sort : strictSorted (ksB_47m_sm3.map Prod.fst) = true := by decide
private lemma ksB_47m_sm3_ok : ksB_47m_sm3.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 47 false kb.2 kb.1) = true := by decide

private def chk_47m_sm3 (j : ℕ) : Bool := checkDRChunk 47 false mac_47m ksB_47m_sm3 16 5 (j * 2 ^ 5)
private lemma dr_47m_sm3_c_0 : allTree chk_47m_sm3 0 0 = true := by decide
private lemma dr_47m_sm3_c_1 : allTree chk_47m_sm3 0 1 = true := by decide
private lemma dr_47m_sm3_c_2 : allTree chk_47m_sm3 0 2 = true := by decide
private lemma dr_47m_sm3_c_3 : allTree chk_47m_sm3 0 3 = true := by decide
private lemma dr_47m_sm3_chunks_ok : allTree chk_47m_sm3 2 0 = true := by
  have n_d1_0 : allTree chk_47m_sm3 1 0 = true := allTree_succ_intro dr_47m_sm3_c_0 dr_47m_sm3_c_1
  have n_d1_2 : allTree chk_47m_sm3 1 2 = true := allTree_succ_intro dr_47m_sm3_c_2 dr_47m_sm3_c_3
  have n_d2_0 : allTree chk_47m_sm3 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0

private def ksB_47m_sm4 : List (ℕ × ℕ) := [(131, 7), (132, 20), (133, 6), (134, 14), (135, 5), (136, 10), (137, 5), (138, 8), (139, 49), (140, 7), (141, 22), (142, 6), (143, 15), (144, 6), (145, 11), (146, 5), (147, 9), (148, 58), (149, 8), (150, 25), (151, 7), (152, 16), (153, 6), (154, 12), (155, 5), (156, 10), (157, 69), (158, 8), (159, 28), (160, 7), (161, 18), (162, 6)]
private lemma ksB_47m_sm4_sort : strictSorted (ksB_47m_sm4.map Prod.fst) = true := by decide
private lemma ksB_47m_sm4_ok : ksB_47m_sm4.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 1 * 2 ^ 5)) &&
    checkBmin2048 47 false kb.2 kb.1) = true := by decide

private def chk_47m_sm4 (j : ℕ) : Bool := checkDRChunk 47 false mac_47m ksB_47m_sm4 16 5 (j * 2 ^ 5)
private lemma dr_47m_sm4_c_0 : allTree chk_47m_sm4 0 0 = true := by decide
private lemma dr_47m_sm4_c_1 : allTree chk_47m_sm4 0 1 = true := by decide
private lemma dr_47m_sm4_chunks_ok : allTree chk_47m_sm4 1 0 = true := by
  have n_d1_0 : allTree chk_47m_sm4 1 0 = true := allTree_succ_intro dr_47m_sm4_c_0 dr_47m_sm4_c_1
  exact n_d1_0

private def ksB_47m_sm5 : List (ℕ × ℕ) := [(163, 13), (164, 6), (165, 10), (166, 83), (167, 9), (168, 31), (169, 8), (170, 19), (171, 7), (172, 14), (173, 6), (174, 11), (175, 102), (176, 9), (177, 34), (178, 8), (179, 21), (180, 7), (181, 15), (182, 6), (183, 12), (184, 128), (185, 10), (186, 38), (187, 9), (188, 22), (189, 8), (190, 16), (191, 7), (192, 13), (193, 167), (194, 11)]
private lemma ksB_47m_sm5_sort : strictSorted (ksB_47m_sm5.map Prod.fst) = true := by decide
private lemma ksB_47m_sm5_ok : ksB_47m_sm5.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 47 false kb.2 kb.1) = true := by decide

private def chk_47m_sm5 (j : ℕ) : Bool := checkDRChunk 47 false mac_47m ksB_47m_sm5 16 5 (j * 2 ^ 5)
private lemma dr_47m_sm5_c_0 : allTree chk_47m_sm5 0 0 = true := by decide
private lemma dr_47m_sm5_c_1 : allTree chk_47m_sm5 0 1 = true := by decide
private lemma dr_47m_sm5_c_2 : allTree chk_47m_sm5 0 2 = true := by decide
private lemma dr_47m_sm5_emp_d0_3 : allTree chk_47m_sm5 0 3 = true := by decide
private lemma dr_47m_sm5_chunks_ok : allTree chk_47m_sm5 2 0 = true := by
  have n_d1_0 : allTree chk_47m_sm5 1 0 = true := allTree_succ_intro dr_47m_sm5_c_0 dr_47m_sm5_c_1
  have n_d1_2 : allTree chk_47m_sm5 1 2 = true := allTree_succ_intro dr_47m_sm5_c_2 dr_47m_sm5_emp_d0_3
  have n_d2_0 : allTree chk_47m_sm5 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0

private def ksB_47m_sm6 : List (ℕ × ℕ) := [(195, 42), (196, 9), (197, 24), (198, 8), (199, 17), (200, 7), (201, 14), (202, 231), (203, 11), (204, 47), (205, 10), (206, 26), (207, 8), (208, 19), (209, 8), (210, 14), (211, 355), (212, 12), (213, 52), (214, 10), (215, 28), (216, 9), (217, 20), (218, 8), (219, 15), (221, 13), (222, 58), (223, 11), (224, 31), (225, 9), (226, 21), (227, 8)]
private lemma ksB_47m_sm6_sort : strictSorted (ksB_47m_sm6.map Prod.fst) = true := by decide
private lemma ksB_47m_sm6_ok : ksB_47m_sm6.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 47 false kb.2 kb.1) = true := by decide

private def chk_47m_sm6 (j : ℕ) : Bool := checkDRChunk 47 false mac_47m ksB_47m_sm6 16 5 (j * 2 ^ 5)
private lemma dr_47m_sm6_c_0 : allTree chk_47m_sm6 0 0 = true := by decide
private lemma dr_47m_sm6_c_1 : allTree chk_47m_sm6 0 1 = true := by decide
private lemma dr_47m_sm6_c_2 : allTree chk_47m_sm6 0 2 = true := by decide
private lemma dr_47m_sm6_c_3 : allTree chk_47m_sm6 0 3 = true := by decide
private lemma dr_47m_sm6_c_4 : allTree chk_47m_sm6 0 4 = true := by decide
private lemma dr_47m_sm6_c_5 : allTree chk_47m_sm6 0 5 = true := by decide
private lemma dr_47m_sm6_emp_d1_6 : allTree chk_47m_sm6 1 6 = true := by decide
private lemma dr_47m_sm6_chunks_ok : allTree chk_47m_sm6 3 0 = true := by
  have n_d1_0 : allTree chk_47m_sm6 1 0 = true := allTree_succ_intro dr_47m_sm6_c_0 dr_47m_sm6_c_1
  have n_d1_2 : allTree chk_47m_sm6 1 2 = true := allTree_succ_intro dr_47m_sm6_c_2 dr_47m_sm6_c_3
  have n_d2_0 : allTree chk_47m_sm6 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_47m_sm6 1 4 = true := allTree_succ_intro dr_47m_sm6_c_4 dr_47m_sm6_c_5
  have n_d2_4 : allTree chk_47m_sm6 2 4 = true := allTree_succ_intro n_d1_4 dr_47m_sm6_emp_d1_6
  have n_d3_0 : allTree chk_47m_sm6 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  exact n_d3_0

private def ksB_47m_sm7 : List (ℕ × ℕ) := [(228, 16), (230, 13), (231, 65), (232, 11), (233, 33), (234, 10), (235, 22), (236, 9), (237, 17), (238, 8), (239, 14), (240, 73), (241, 12), (242, 36), (243, 10), (244, 24), (245, 9), (246, 18), (247, 8), (248, 15), (249, 83), (250, 12)]
private lemma ksB_47m_sm7_sort : strictSorted (ksB_47m_sm7.map Prod.fst) = true := by decide
private lemma ksB_47m_sm7_ok : ksB_47m_sm7.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 1 * 2 ^ 5)) &&
    checkBmin2048 47 false kb.2 kb.1) = true := by decide

private def chk_47m_sm7 (j : ℕ) : Bool := checkDRChunk 47 false mac_47m ksB_47m_sm7 16 5 (j * 2 ^ 5)
private lemma dr_47m_sm7_c_0 : allTree chk_47m_sm7 0 0 = true := by decide
private lemma dr_47m_sm7_c_1 : allTree chk_47m_sm7 0 1 = true := by decide
private lemma dr_47m_sm7_chunks_ok : allTree chk_47m_sm7 1 0 = true := by
  have n_d1_0 : allTree chk_47m_sm7 1 0 = true := allTree_succ_intro dr_47m_sm7_c_0 dr_47m_sm7_c_1
  exact n_d1_0
private def cov_47m_fn : ℕ → Bool := checkKsCover 2 250 [ksB_47m_big, ksB_47m_sm0, ksB_47m_sm1, ksB_47m_sm2, ksB_47m_sm3, ksB_47m_sm4, ksB_47m_sm5, ksB_47m_sm6, ksB_47m_sm7]
private lemma cov_47m_c0 : allTree cov_47m_fn 6 0 = true := by decide
private lemma cov_47m_c1 : allTree cov_47m_fn 6 64 = true := by decide
private lemma cov_47m_c2 : allTree cov_47m_fn 6 128 = true := by decide
private lemma cov_47m_c3 : allTree cov_47m_fn 6 192 = true := by decide
private lemma cov_47m_c4 : allTree cov_47m_fn 6 256 = true := by decide
private lemma cov_47m_c5 : allTree cov_47m_fn 6 320 = true := by decide
private lemma cov_47m_c6 : allTree cov_47m_fn 6 384 = true := by decide
private lemma cov_47m_c7 : allTree cov_47m_fn 6 448 = true := by decide

private lemma cov_47m_ok : allTree cov_47m_fn 9 0 = true := by
  have g0 := allTree_succ_intro cov_47m_c0 cov_47m_c1
  have g1 := allTree_succ_intro cov_47m_c2 cov_47m_c3
  have g2 := allTree_succ_intro cov_47m_c4 cov_47m_c5
  have g3 := allTree_succ_intro cov_47m_c6 cov_47m_c7
  exact allTree_succ_intro (allTree_succ_intro g0 g1) (allTree_succ_intro g2 g3)


private lemma dr_47m_range_empty :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 47 (-1) k → False := by
  intro k hk_lo hk_hi c
  obtain ⟨L, hL_mem, ⟨k', B⟩, hkb_mem, hfst⟩ :=
    checkKsCover_mem (sublists := [ksB_47m_big, ksB_47m_sm0, ksB_47m_sm1, ksB_47m_sm2, ksB_47m_sm3, ksB_47m_sm4, ksB_47m_sm5, ksB_47m_sm6, ksB_47m_sm7]) cov_47m_ok hk_lo hk_hi (by omega)
  dsimp at hfst; subst hfst
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL_mem
  rcases hL_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkDRList_sound (a := 47) (k_hi := 250) (dOdd := 5) (dChunks := 8)
      (b := (-1)) (macT := mac_47m) (ksB := ksB_47m_big) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_47m check_mac_47m ksB_47m_big_sort ksB_47m_big_ok dr_47m_big_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 47) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := (-1)) (macT := mac_47m) (ksB := ksB_47m_sm0) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_47m check_mac_47m ksB_47m_sm0_sort ksB_47m_sm0_ok dr_47m_sm0_ok hkb_mem c
  · exact checkDRList_sound (a := 47) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := (-1)) (macT := mac_47m) (ksB := ksB_47m_sm1) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_47m check_mac_47m ksB_47m_sm1_sort ksB_47m_sm1_ok dr_47m_sm1_ok hkb_mem c
  · exact checkDRList_sound (a := 47) (k_hi := 250) (dOdd := 5) (dChunks := 1)
      (b := (-1)) (macT := mac_47m) (ksB := ksB_47m_sm2) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_47m check_mac_47m ksB_47m_sm2_sort ksB_47m_sm2_ok dr_47m_sm2_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 47) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := (-1)) (macT := mac_47m) (ksB := ksB_47m_sm3) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_47m check_mac_47m ksB_47m_sm3_sort ksB_47m_sm3_ok dr_47m_sm3_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 47) (k_hi := 250) (dOdd := 5) (dChunks := 1)
      (b := (-1)) (macT := mac_47m) (ksB := ksB_47m_sm4) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_47m check_mac_47m ksB_47m_sm4_sort ksB_47m_sm4_ok dr_47m_sm4_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 47) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := (-1)) (macT := mac_47m) (ksB := ksB_47m_sm5) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_47m check_mac_47m ksB_47m_sm5_sort ksB_47m_sm5_ok dr_47m_sm5_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 47) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := (-1)) (macT := mac_47m) (ksB := ksB_47m_sm6) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_47m check_mac_47m ksB_47m_sm6_sort ksB_47m_sm6_ok dr_47m_sm6_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 47) (k_hi := 250) (dOdd := 5) (dChunks := 1)
      (b := (-1)) (macT := mac_47m) (ksB := ksB_47m_sm7) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_47m check_mac_47m ksB_47m_sm7_sort ksB_47m_sm7_ok dr_47m_sm7_chunks_ok hkb_mem c

private def mac_49p (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) ((4, 46118408, 183983)) ((3, 941192, 11111))) (cond (Nat.ble r 6) ((4, 23059204, 452295)) ((2, 19208, 527)))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) ((3, 941192, 33167)) ((3, 235298, 10131))) (cond (Nat.ble r 14) ((4, 11529602, 586457)) ((1, 392, 23))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) ((4, 92236816, 6132767)) ((3, 1882384, 139871))) (cond (Nat.ble r 22) ((4, 23059204, 1893495)) ((2, 38416, 3455)))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) ((3, 1882384, 183983)) ((3, 235298, 24837))) (cond (Nat.ble r 30) ((4, 11529602, 1307051)) ((1, 784, 95)))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) ((3, 3764768, 485615)) ((2, 76832, 10511))) (cond (Nat.ble r 38) ((3, 470596, 68055)) ((1, 1568, 239)))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) ((2, 153664, 24623)) ((2, 4802, 807))) (cond (Nat.ble r 46) ((3, 235298, 41381)) ((0, 256, 47))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) ((7, 1356446145698, 259745006623)) ((6, 27682574402, 5517282523))) (cond (Nat.ble r 54) ((4, 46118408, 9551791)) ((5, 564950498, 121428787)))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) ((6, 27682574402, 6165999109)) ((4, 23059204, 5316427))) (cond (Nat.ble r 62) ((4, 11529602, 2748251)) ((4, 11529602, 2838595))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) ((6, 27682574402, 7031079409)) ((5, 564950498, 147907015))) (cond (Nat.ble r 70) ((3, 941192, 253759)) ((4, 11529602, 3198745)))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) ((5, 564950498, 161146129)) ((3, 470596, 137911))) (cond (Nat.ble r 78) ((3, 235298, 70793)) ((3, 235298, 72643))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) ((6, 27682574402, 8761240303)) ((5, 564950498, 183216415))) (cond (Nat.ble r 86) ((3, 1882384, 625167)) ((4, 11529602, 3919339)))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) ((5, 564950498, 196455529)) ((3, 470596, 167323))) (cond (Nat.ble r 94) ((3, 235298, 85499)) ((3, 235298, 87343)))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) ((5, 564950498, 214110229)) ((4, 11529602, 4459711))) (cond (Nat.ble r 102) ((2, 76832, 30319)) ((3, 235298, 94693)))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) ((4, 11529602, 4729897)) ((2, 9604, 4015))) (cond (Nat.ble r 110) ((2, 4802, 2045)) ((2, 4802, 2083))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) ((6, 27682574402, 12221562103)) ((5, 564950498, 253835227))) (cond (Nat.ble r 118) ((6, 27682574402, 12654106161)) ((4, 11529602, 5360539)))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) ((5, 564950498, 267074341)) ((3, 941192, 452295))) (cond (Nat.ble r 126) ((4, 23059204, 11261303)) ((3, 235298, 116755)))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) ((5, 564950498, 284729041)) ((4, 11529602, 5900911))) (cond (Nat.ble r 134) ((5, 564950498, 293556477)) ((3, 235298, 124105)))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) ((4, 11529602, 6171097)) ((2, 19208, 10431))) (cond (Nat.ble r 142) ((3, 470596, 259235)) ((2, 4802, 2683))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) ((5, 564950498, 320038447)) ((4, 11529602, 6621511))) (cond (Nat.ble r 150) ((5, 564950498, 328865877)) ((3, 235298, 138811)))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) ((4, 11529602, 6891697)) ((2, 38416, 23263))) (cond (Nat.ble r 158) ((3, 470596, 288647)) ((2, 4802, 2983)))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) ((4, 11529602, 7251997)) ((3, 235298, 149839))) (cond (Nat.ble r 166) ((4, 11529602, 7432149)) ((2, 4802, 3133)))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) ((3, 235298, 155353)) ((1, 3136, 2095))) (cond (Nat.ble r 174) ((2, 9604, 6491)) ((1, 98, 67))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) ((6, 55365148804, 38284411407)) ((5, 1129900996, 790145703))) (cond (Nat.ble r 182) ((5, 564950498, 399484689)) ((4, 23059204, 16485879)))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) ((5, 1129900996, 816623931)) ((5, 564950498, 412727711))) (cond (Nat.ble r 190) ((3, 941192, 694943)) ((3, 470596, 351159))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) ((5, 1129900996, 851933331)) ((4, 23059204, 17566623))) (cond (Nat.ble r 198) ((4, 11529602, 8873349)) ((3, 470596, 365859)))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) ((4, 23059204, 18106995)) ((4, 11529602, 9143621))) (cond (Nat.ble r 206) ((2, 19208, 15383)) ((2, 9604, 7767))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) ((5, 1129900996, 922552143)) ((4, 23059204, 19007823))) (cond (Nat.ble r 214) ((4, 11529602, 9593949)) ((3, 470596, 395271)))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) ((4, 23059204, 19548195)) ((4, 11529602, 9864215))) (cond (Nat.ble r 222) ((2, 38416, 33167)) ((2, 9604, 8367)))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) ((4, 23059204, 20268795)) ((3, 470596, 417327))) (cond (Nat.ble r 230) ((3, 235298, 210501)) ((2, 9604, 8667)))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) ((3, 470596, 428355)) ((3, 235298, 216017))) (cond (Nat.ble r 238) ((1, 6272, 5807)) ((1, 196, 183))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) ((5, 2259801992, 2127579535)) ((4, 46118408, 43780447))) (cond (Nat.ble r 246) ((5, 1129900996, 1081444627)) ((3, 941192, 908191)))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) ((4, 46118408, 44861191)) ((4, 11529602, 11305415))) (cond (Nat.ble r 254) ((5, 564950498, 558377173)) ((2, 19208, 19135))))))))
private lemma check_mac_49p : checkMacTable 49 true mac_49p = true := by decide
private lemma hpow_49p : fastPowR 49 10 250 < (((2 ^ 256) ^ 2) ^ 2) ^ 2 := by decide


private def ksB_49p_big : List (ℕ × ℕ) := [(122, 666), (231, 3357), (244, 666)]
private lemma ksB_49p_big_sort : strictSorted (ksB_49p_big.map Prod.fst) = true := by decide
private lemma ksB_49p_big_ok : ksB_49p_big.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 6 * 2 ^ 5)) &&
    checkBmin2048 49 true kb.2 kb.1) = true := by decide

private def chk_49p_big (j : ℕ) : Bool := checkDRChunk 49 true mac_49p ksB_49p_big 16 5 (j * 2 ^ 5)
private lemma dr_49p_big_c_0 : allTree chk_49p_big 0 0 = true := by decide
private lemma dr_49p_big_c_1 : allTree chk_49p_big 0 1 = true := by decide
private lemma dr_49p_big_c_2 : allTree chk_49p_big 0 2 = true := by decide
private lemma dr_49p_big_c_3 : allTree chk_49p_big 0 3 = true := by decide
private lemma dr_49p_big_c_4 : allTree chk_49p_big 0 4 = true := by decide
private lemma dr_49p_big_c_5 : allTree chk_49p_big 0 5 = true := by decide
private lemma dr_49p_big_c_6 : allTree chk_49p_big 0 6 = true := by decide
private lemma dr_49p_big_c_7 : allTree chk_49p_big 0 7 = true := by decide
private lemma dr_49p_big_c_8 : allTree chk_49p_big 0 8 = true := by decide
private lemma dr_49p_big_c_9 : allTree chk_49p_big 0 9 = true := by decide
private lemma dr_49p_big_c_10 : allTree chk_49p_big 0 10 = true := by decide
private lemma dr_49p_big_c_11 : allTree chk_49p_big 0 11 = true := by decide
private lemma dr_49p_big_c_12 : allTree chk_49p_big 0 12 = true := by decide
private lemma dr_49p_big_c_13 : allTree chk_49p_big 0 13 = true := by decide
private lemma dr_49p_big_c_14 : allTree chk_49p_big 0 14 = true := by decide
private lemma dr_49p_big_c_15 : allTree chk_49p_big 0 15 = true := by decide
private lemma dr_49p_big_c_16 : allTree chk_49p_big 0 16 = true := by decide
private lemma dr_49p_big_c_17 : allTree chk_49p_big 0 17 = true := by decide
private lemma dr_49p_big_c_18 : allTree chk_49p_big 0 18 = true := by decide
private lemma dr_49p_big_c_19 : allTree chk_49p_big 0 19 = true := by decide
private lemma dr_49p_big_c_20 : allTree chk_49p_big 0 20 = true := by decide
private lemma dr_49p_big_c_21 : allTree chk_49p_big 0 21 = true := by decide
private lemma dr_49p_big_c_22 : allTree chk_49p_big 0 22 = true := by decide
private lemma dr_49p_big_c_23 : allTree chk_49p_big 0 23 = true := by decide
private lemma dr_49p_big_c_24 : allTree chk_49p_big 0 24 = true := by decide
private lemma dr_49p_big_c_25 : allTree chk_49p_big 0 25 = true := by decide
private lemma dr_49p_big_c_26 : allTree chk_49p_big 0 26 = true := by decide
private lemma dr_49p_big_c_27 : allTree chk_49p_big 0 27 = true := by decide
private lemma dr_49p_big_c_28 : allTree chk_49p_big 0 28 = true := by decide
private lemma dr_49p_big_c_29 : allTree chk_49p_big 0 29 = true := by decide
private lemma dr_49p_big_c_30 : allTree chk_49p_big 0 30 = true := by decide
private lemma dr_49p_big_c_31 : allTree chk_49p_big 0 31 = true := by decide
private lemma dr_49p_big_c_32 : allTree chk_49p_big 0 32 = true := by decide
private lemma dr_49p_big_c_33 : allTree chk_49p_big 0 33 = true := by decide
private lemma dr_49p_big_c_34 : allTree chk_49p_big 0 34 = true := by decide
private lemma dr_49p_big_c_35 : allTree chk_49p_big 0 35 = true := by decide
private lemma dr_49p_big_c_36 : allTree chk_49p_big 0 36 = true := by decide
private lemma dr_49p_big_c_37 : allTree chk_49p_big 0 37 = true := by decide
private lemma dr_49p_big_c_38 : allTree chk_49p_big 0 38 = true := by decide
private lemma dr_49p_big_c_39 : allTree chk_49p_big 0 39 = true := by decide
private lemma dr_49p_big_c_40 : allTree chk_49p_big 0 40 = true := by decide
private lemma dr_49p_big_c_41 : allTree chk_49p_big 0 41 = true := by decide
private lemma dr_49p_big_c_42 : allTree chk_49p_big 0 42 = true := by decide
private lemma dr_49p_big_c_43 : allTree chk_49p_big 0 43 = true := by decide
private lemma dr_49p_big_c_44 : allTree chk_49p_big 0 44 = true := by decide
private lemma dr_49p_big_c_45 : allTree chk_49p_big 0 45 = true := by decide
private lemma dr_49p_big_c_46 : allTree chk_49p_big 0 46 = true := by decide
private lemma dr_49p_big_c_47 : allTree chk_49p_big 0 47 = true := by decide
private lemma dr_49p_big_c_48 : allTree chk_49p_big 0 48 = true := by decide
private lemma dr_49p_big_c_49 : allTree chk_49p_big 0 49 = true := by decide
private lemma dr_49p_big_c_50 : allTree chk_49p_big 0 50 = true := by decide
private lemma dr_49p_big_c_51 : allTree chk_49p_big 0 51 = true := by decide
private lemma dr_49p_big_c_52 : allTree chk_49p_big 0 52 = true := by decide
private lemma dr_49p_big_emp_d0_53 : allTree chk_49p_big 0 53 = true := by decide
private lemma dr_49p_big_emp_d1_54 : allTree chk_49p_big 1 54 = true := by decide
private lemma dr_49p_big_emp_d3_56 : allTree chk_49p_big 3 56 = true := by decide
private lemma dr_49p_big_chunks_ok : allTree chk_49p_big 6 0 = true := by
  have n_d1_0 : allTree chk_49p_big 1 0 = true := allTree_succ_intro dr_49p_big_c_0 dr_49p_big_c_1
  have n_d1_2 : allTree chk_49p_big 1 2 = true := allTree_succ_intro dr_49p_big_c_2 dr_49p_big_c_3
  have n_d2_0 : allTree chk_49p_big 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_49p_big 1 4 = true := allTree_succ_intro dr_49p_big_c_4 dr_49p_big_c_5
  have n_d1_6 : allTree chk_49p_big 1 6 = true := allTree_succ_intro dr_49p_big_c_6 dr_49p_big_c_7
  have n_d2_4 : allTree chk_49p_big 2 4 = true := allTree_succ_intro n_d1_4 n_d1_6
  have n_d3_0 : allTree chk_49p_big 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  have n_d1_8 : allTree chk_49p_big 1 8 = true := allTree_succ_intro dr_49p_big_c_8 dr_49p_big_c_9
  have n_d1_10 : allTree chk_49p_big 1 10 = true := allTree_succ_intro dr_49p_big_c_10 dr_49p_big_c_11
  have n_d2_8 : allTree chk_49p_big 2 8 = true := allTree_succ_intro n_d1_8 n_d1_10
  have n_d1_12 : allTree chk_49p_big 1 12 = true := allTree_succ_intro dr_49p_big_c_12 dr_49p_big_c_13
  have n_d1_14 : allTree chk_49p_big 1 14 = true := allTree_succ_intro dr_49p_big_c_14 dr_49p_big_c_15
  have n_d2_12 : allTree chk_49p_big 2 12 = true := allTree_succ_intro n_d1_12 n_d1_14
  have n_d3_8 : allTree chk_49p_big 3 8 = true := allTree_succ_intro n_d2_8 n_d2_12
  have n_d4_0 : allTree chk_49p_big 4 0 = true := allTree_succ_intro n_d3_0 n_d3_8
  have n_d1_16 : allTree chk_49p_big 1 16 = true := allTree_succ_intro dr_49p_big_c_16 dr_49p_big_c_17
  have n_d1_18 : allTree chk_49p_big 1 18 = true := allTree_succ_intro dr_49p_big_c_18 dr_49p_big_c_19
  have n_d2_16 : allTree chk_49p_big 2 16 = true := allTree_succ_intro n_d1_16 n_d1_18
  have n_d1_20 : allTree chk_49p_big 1 20 = true := allTree_succ_intro dr_49p_big_c_20 dr_49p_big_c_21
  have n_d1_22 : allTree chk_49p_big 1 22 = true := allTree_succ_intro dr_49p_big_c_22 dr_49p_big_c_23
  have n_d2_20 : allTree chk_49p_big 2 20 = true := allTree_succ_intro n_d1_20 n_d1_22
  have n_d3_16 : allTree chk_49p_big 3 16 = true := allTree_succ_intro n_d2_16 n_d2_20
  have n_d1_24 : allTree chk_49p_big 1 24 = true := allTree_succ_intro dr_49p_big_c_24 dr_49p_big_c_25
  have n_d1_26 : allTree chk_49p_big 1 26 = true := allTree_succ_intro dr_49p_big_c_26 dr_49p_big_c_27
  have n_d2_24 : allTree chk_49p_big 2 24 = true := allTree_succ_intro n_d1_24 n_d1_26
  have n_d1_28 : allTree chk_49p_big 1 28 = true := allTree_succ_intro dr_49p_big_c_28 dr_49p_big_c_29
  have n_d1_30 : allTree chk_49p_big 1 30 = true := allTree_succ_intro dr_49p_big_c_30 dr_49p_big_c_31
  have n_d2_28 : allTree chk_49p_big 2 28 = true := allTree_succ_intro n_d1_28 n_d1_30
  have n_d3_24 : allTree chk_49p_big 3 24 = true := allTree_succ_intro n_d2_24 n_d2_28
  have n_d4_16 : allTree chk_49p_big 4 16 = true := allTree_succ_intro n_d3_16 n_d3_24
  have n_d5_0 : allTree chk_49p_big 5 0 = true := allTree_succ_intro n_d4_0 n_d4_16
  have n_d1_32 : allTree chk_49p_big 1 32 = true := allTree_succ_intro dr_49p_big_c_32 dr_49p_big_c_33
  have n_d1_34 : allTree chk_49p_big 1 34 = true := allTree_succ_intro dr_49p_big_c_34 dr_49p_big_c_35
  have n_d2_32 : allTree chk_49p_big 2 32 = true := allTree_succ_intro n_d1_32 n_d1_34
  have n_d1_36 : allTree chk_49p_big 1 36 = true := allTree_succ_intro dr_49p_big_c_36 dr_49p_big_c_37
  have n_d1_38 : allTree chk_49p_big 1 38 = true := allTree_succ_intro dr_49p_big_c_38 dr_49p_big_c_39
  have n_d2_36 : allTree chk_49p_big 2 36 = true := allTree_succ_intro n_d1_36 n_d1_38
  have n_d3_32 : allTree chk_49p_big 3 32 = true := allTree_succ_intro n_d2_32 n_d2_36
  have n_d1_40 : allTree chk_49p_big 1 40 = true := allTree_succ_intro dr_49p_big_c_40 dr_49p_big_c_41
  have n_d1_42 : allTree chk_49p_big 1 42 = true := allTree_succ_intro dr_49p_big_c_42 dr_49p_big_c_43
  have n_d2_40 : allTree chk_49p_big 2 40 = true := allTree_succ_intro n_d1_40 n_d1_42
  have n_d1_44 : allTree chk_49p_big 1 44 = true := allTree_succ_intro dr_49p_big_c_44 dr_49p_big_c_45
  have n_d1_46 : allTree chk_49p_big 1 46 = true := allTree_succ_intro dr_49p_big_c_46 dr_49p_big_c_47
  have n_d2_44 : allTree chk_49p_big 2 44 = true := allTree_succ_intro n_d1_44 n_d1_46
  have n_d3_40 : allTree chk_49p_big 3 40 = true := allTree_succ_intro n_d2_40 n_d2_44
  have n_d4_32 : allTree chk_49p_big 4 32 = true := allTree_succ_intro n_d3_32 n_d3_40
  have n_d1_48 : allTree chk_49p_big 1 48 = true := allTree_succ_intro dr_49p_big_c_48 dr_49p_big_c_49
  have n_d1_50 : allTree chk_49p_big 1 50 = true := allTree_succ_intro dr_49p_big_c_50 dr_49p_big_c_51
  have n_d2_48 : allTree chk_49p_big 2 48 = true := allTree_succ_intro n_d1_48 n_d1_50
  have n_d1_52 : allTree chk_49p_big 1 52 = true := allTree_succ_intro dr_49p_big_c_52 dr_49p_big_emp_d0_53
  have n_d2_52 : allTree chk_49p_big 2 52 = true := allTree_succ_intro n_d1_52 dr_49p_big_emp_d1_54
  have n_d3_48 : allTree chk_49p_big 3 48 = true := allTree_succ_intro n_d2_48 n_d2_52
  have n_d4_48 : allTree chk_49p_big 4 48 = true := allTree_succ_intro n_d3_48 dr_49p_big_emp_d3_56
  have n_d5_32 : allTree chk_49p_big 5 32 = true := allTree_succ_intro n_d4_32 n_d4_48
  have n_d6_0 : allTree chk_49p_big 6 0 = true := allTree_succ_intro n_d5_0 n_d5_32
  exact n_d6_0

private def ksB_49p_sm0 : List (ℕ × ℕ) := [(2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 3), (9, 1), (10, 1), (11, 2), (12, 1), (13, 44), (14, 2), (15, 1), (16, 3), (17, 1), (18, 1), (19, 2), (20, 1), (21, 7), (22, 2), (23, 1), (24, 3), (25, 2), (26, 44), (27, 2), (28, 2), (29, 5), (30, 2), (31, 1), (32, 3), (33, 2)]
private lemma ksB_49p_sm0_sort : strictSorted (ksB_49p_sm0.map Prod.fst) = true := by decide
private lemma ksB_49p_sm0_ok : ksB_49p_sm0.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 49 true kb.2 kb.1) = true := by decide

private def chk_49p_sm0 (j : ℕ) : Bool := checkDRChunk 49 true mac_49p ksB_49p_sm0 16 5 (j * 2 ^ 5)
private lemma dr_49p_sm0_ok : allTree chk_49p_sm0 0 0 = true := by decide

private def ksB_49p_sm1 : List (ℕ × ℕ) := [(34, 11), (35, 3), (36, 2), (37, 5), (38, 2), (39, 44), (40, 3), (41, 2), (42, 7), (43, 3), (44, 2), (45, 4), (46, 2), (47, 13), (48, 3), (49, 2), (50, 6), (51, 3), (52, 44), (53, 4), (54, 2), (55, 9), (56, 3), (57, 2), (58, 5), (59, 3), (60, 16), (61, 4), (62, 3), (63, 7), (64, 3), (65, 44)]
private lemma ksB_49p_sm1_sort : strictSorted (ksB_49p_sm1.map Prod.fst) = true := by decide
private lemma ksB_49p_sm1_ok : ksB_49p_sm1.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 49 true kb.2 kb.1) = true := by decide

private def chk_49p_sm1 (j : ℕ) : Bool := checkDRChunk 49 true mac_49p ksB_49p_sm1 16 5 (j * 2 ^ 5)
private lemma dr_49p_sm1_ok : allTree chk_49p_sm1 0 0 = true := by decide

private def ksB_49p_sm2 : List (ℕ × ℕ) := [(66, 5), (67, 3), (68, 11), (69, 4), (70, 3), (71, 6), (72, 3), (73, 18), (74, 5), (75, 3), (76, 8), (77, 4), (78, 44), (79, 6), (80, 3), (81, 12), (82, 5), (83, 3), (84, 7), (85, 4), (86, 19), (87, 5), (88, 3), (89, 10), (90, 4), (91, 44), (92, 7), (93, 4), (94, 13), (95, 5), (96, 3), (97, 8)]
private lemma ksB_49p_sm2_sort : strictSorted (ksB_49p_sm2.map Prod.fst) = true := by decide
private lemma ksB_49p_sm2_ok : ksB_49p_sm2.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 49 true kb.2 kb.1) = true := by decide

private def chk_49p_sm2 (j : ℕ) : Bool := checkDRChunk 49 true mac_49p ksB_49p_sm2 16 5 (j * 2 ^ 5)
private lemma dr_49p_sm2_ok : allTree chk_49p_sm2 0 0 = true := by decide

private def ksB_49p_sm3 : List (ℕ × ℕ) := [(98, 4), (99, 21), (100, 6), (101, 4), (102, 11), (103, 5), (104, 44), (105, 7), (106, 4), (107, 14), (108, 6), (109, 4), (110, 9), (111, 5), (112, 22), (113, 7), (114, 4), (115, 11), (116, 5), (117, 44), (118, 8), (119, 5), (120, 16), (121, 6), (123, 10), (124, 5), (125, 23), (126, 7), (127, 5), (128, 12), (129, 6), (130, 44)]
private lemma ksB_49p_sm3_sort : strictSorted (ksB_49p_sm3.map Prod.fst) = true := by decide
private lemma ksB_49p_sm3_ok : ksB_49p_sm3.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 49 true kb.2 kb.1) = true := by decide

private def chk_49p_sm3 (j : ℕ) : Bool := checkDRChunk 49 true mac_49p ksB_49p_sm3 16 5 (j * 2 ^ 5)
private lemma dr_49p_sm3_ok : allTree chk_49p_sm3 0 0 = true := by decide

private def ksB_49p_sm4 : List (ℕ × ℕ) := [(131, 9), (132, 5), (133, 17), (134, 7), (135, 281), (136, 11), (137, 6), (138, 24), (139, 8), (140, 5), (141, 13), (142, 6), (143, 44), (144, 9), (145, 5), (146, 18), (147, 7), (148, 190), (149, 11), (150, 6), (151, 25), (152, 8), (153, 5), (154, 14), (155, 7), (156, 44), (157, 10), (158, 6), (159, 18), (160, 8), (161, 150), (162, 12)]
private lemma ksB_49p_sm4_sort : strictSorted (ksB_49p_sm4.map Prod.fst) = true := by decide
private lemma ksB_49p_sm4_ok : ksB_49p_sm4.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 49 true kb.2 kb.1) = true := by decide

private def chk_49p_sm4 (j : ℕ) : Bool := checkDRChunk 49 true mac_49p ksB_49p_sm4 16 5 (j * 2 ^ 5)
private lemma dr_49p_sm4_c_0 : allTree chk_49p_sm4 0 0 = true := by decide
private lemma dr_49p_sm4_c_1 : allTree chk_49p_sm4 0 1 = true := by decide
private lemma dr_49p_sm4_c_2 : allTree chk_49p_sm4 0 2 = true := by decide
private lemma dr_49p_sm4_c_3 : allTree chk_49p_sm4 0 3 = true := by decide
private lemma dr_49p_sm4_c_4 : allTree chk_49p_sm4 0 4 = true := by decide
private lemma dr_49p_sm4_emp_d0_5 : allTree chk_49p_sm4 0 5 = true := by decide
private lemma dr_49p_sm4_emp_d1_6 : allTree chk_49p_sm4 1 6 = true := by decide
private lemma dr_49p_sm4_chunks_ok : allTree chk_49p_sm4 3 0 = true := by
  have n_d1_0 : allTree chk_49p_sm4 1 0 = true := allTree_succ_intro dr_49p_sm4_c_0 dr_49p_sm4_c_1
  have n_d1_2 : allTree chk_49p_sm4 1 2 = true := allTree_succ_intro dr_49p_sm4_c_2 dr_49p_sm4_c_3
  have n_d2_0 : allTree chk_49p_sm4 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_49p_sm4 1 4 = true := allTree_succ_intro dr_49p_sm4_c_4 dr_49p_sm4_emp_d0_5
  have n_d2_4 : allTree chk_49p_sm4 2 4 = true := allTree_succ_intro n_d1_4 dr_49p_sm4_emp_d1_6
  have n_d3_0 : allTree chk_49p_sm4 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  exact n_d3_0

private def ksB_49p_sm5 : List (ℕ × ℕ) := [(163, 6), (164, 26), (165, 9), (166, 6), (167, 15), (168, 7), (169, 44), (170, 11), (171, 6), (172, 19), (173, 8), (174, 127), (175, 13), (176, 7), (177, 27), (178, 10), (179, 6), (180, 16), (181, 8), (182, 44), (183, 11), (184, 7), (185, 20), (186, 9), (187, 112), (188, 13), (189, 7), (190, 28), (191, 10), (192, 6), (193, 16), (194, 8)]
private lemma ksB_49p_sm5_sort : strictSorted (ksB_49p_sm5.map Prod.fst) = true := by decide
private lemma ksB_49p_sm5_ok : ksB_49p_sm5.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 1 * 2 ^ 5)) &&
    checkBmin2048 49 true kb.2 kb.1) = true := by decide

private def chk_49p_sm5 (j : ℕ) : Bool := checkDRChunk 49 true mac_49p ksB_49p_sm5 16 5 (j * 2 ^ 5)
private lemma dr_49p_sm5_c_0 : allTree chk_49p_sm5 0 0 = true := by decide
private lemma dr_49p_sm5_c_1 : allTree chk_49p_sm5 0 1 = true := by decide
private lemma dr_49p_sm5_chunks_ok : allTree chk_49p_sm5 1 0 = true := by
  have n_d1_0 : allTree chk_49p_sm5 1 0 = true := allTree_succ_intro dr_49p_sm5_c_0 dr_49p_sm5_c_1
  exact n_d1_0

private def ksB_49p_sm6 : List (ℕ × ℕ) := [(195, 44), (196, 12), (197, 7), (198, 21), (199, 9), (200, 102), (201, 14), (202, 8), (203, 28), (204, 11), (205, 7), (206, 17), (207, 9), (208, 44), (209, 12), (210, 7), (211, 21), (212, 10), (213, 94), (214, 14), (215, 8), (216, 29), (217, 11), (218, 7), (219, 18), (220, 9), (221, 44), (222, 13), (223, 8), (224, 22), (225, 10), (226, 89)]
private lemma ksB_49p_sm6_sort : strictSorted (ksB_49p_sm6.map Prod.fst) = true := by decide
private lemma ksB_49p_sm6_ok : ksB_49p_sm6.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 1 * 2 ^ 5)) &&
    checkBmin2048 49 true kb.2 kb.1) = true := by decide

private def chk_49p_sm6 (j : ℕ) : Bool := checkDRChunk 49 true mac_49p ksB_49p_sm6 16 5 (j * 2 ^ 5)
private lemma dr_49p_sm6_c_0 : allTree chk_49p_sm6 0 0 = true := by decide
private lemma dr_49p_sm6_c_1 : allTree chk_49p_sm6 0 1 = true := by decide
private lemma dr_49p_sm6_chunks_ok : allTree chk_49p_sm6 1 0 = true := by
  have n_d1_0 : allTree chk_49p_sm6 1 0 = true := allTree_succ_intro dr_49p_sm6_c_0 dr_49p_sm6_c_1
  exact n_d1_0

private def ksB_49p_sm7 : List (ℕ × ℕ) := [(227, 15), (228, 8), (229, 30), (230, 11), (232, 18), (233, 9), (234, 44), (235, 13), (236, 8), (237, 23), (238, 11), (239, 84), (240, 16), (241, 9), (242, 30), (243, 12), (245, 19), (246, 10), (247, 44), (248, 14), (249, 8), (250, 23)]
private lemma ksB_49p_sm7_sort : strictSorted (ksB_49p_sm7.map Prod.fst) = true := by decide
private lemma ksB_49p_sm7_ok : ksB_49p_sm7.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 1 * 2 ^ 5)) &&
    checkBmin2048 49 true kb.2 kb.1) = true := by decide

private def chk_49p_sm7 (j : ℕ) : Bool := checkDRChunk 49 true mac_49p ksB_49p_sm7 16 5 (j * 2 ^ 5)
private lemma dr_49p_sm7_c_0 : allTree chk_49p_sm7 0 0 = true := by decide
private lemma dr_49p_sm7_c_1 : allTree chk_49p_sm7 0 1 = true := by decide
private lemma dr_49p_sm7_chunks_ok : allTree chk_49p_sm7 1 0 = true := by
  have n_d1_0 : allTree chk_49p_sm7 1 0 = true := allTree_succ_intro dr_49p_sm7_c_0 dr_49p_sm7_c_1
  exact n_d1_0
private def cov_49p_fn : ℕ → Bool := checkKsCover 2 250 [ksB_49p_big, ksB_49p_sm0, ksB_49p_sm1, ksB_49p_sm2, ksB_49p_sm3, ksB_49p_sm4, ksB_49p_sm5, ksB_49p_sm6, ksB_49p_sm7]
private lemma cov_49p_c0 : allTree cov_49p_fn 6 0 = true := by decide
private lemma cov_49p_c1 : allTree cov_49p_fn 6 64 = true := by decide
private lemma cov_49p_c2 : allTree cov_49p_fn 6 128 = true := by decide
private lemma cov_49p_c3 : allTree cov_49p_fn 6 192 = true := by decide
private lemma cov_49p_c4 : allTree cov_49p_fn 6 256 = true := by decide
private lemma cov_49p_c5 : allTree cov_49p_fn 6 320 = true := by decide
private lemma cov_49p_c6 : allTree cov_49p_fn 6 384 = true := by decide
private lemma cov_49p_c7 : allTree cov_49p_fn 6 448 = true := by decide

private lemma cov_49p_ok : allTree cov_49p_fn 9 0 = true := by
  have g0 := allTree_succ_intro cov_49p_c0 cov_49p_c1
  have g1 := allTree_succ_intro cov_49p_c2 cov_49p_c3
  have g2 := allTree_succ_intro cov_49p_c4 cov_49p_c5
  have g3 := allTree_succ_intro cov_49p_c6 cov_49p_c7
  exact allTree_succ_intro (allTree_succ_intro g0 g1) (allTree_succ_intro g2 g3)


private lemma dr_49p_range_empty :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 49 1 k → False := by
  intro k hk_lo hk_hi c
  obtain ⟨L, hL_mem, ⟨k', B⟩, hkb_mem, hfst⟩ :=
    checkKsCover_mem (sublists := [ksB_49p_big, ksB_49p_sm0, ksB_49p_sm1, ksB_49p_sm2, ksB_49p_sm3, ksB_49p_sm4, ksB_49p_sm5, ksB_49p_sm6, ksB_49p_sm7]) cov_49p_ok hk_lo hk_hi (by omega)
  dsimp at hfst; subst hfst
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL_mem
  rcases hL_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkDRList_sound (a := 49) (k_hi := 250) (dOdd := 5) (dChunks := 6)
      (b := 1) (macT := mac_49p) (ksB := ksB_49p_big) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_49p check_mac_49p ksB_49p_big_sort ksB_49p_big_ok dr_49p_big_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 49) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := 1) (macT := mac_49p) (ksB := ksB_49p_sm0) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_49p check_mac_49p ksB_49p_sm0_sort ksB_49p_sm0_ok dr_49p_sm0_ok hkb_mem c
  · exact checkDRList_sound (a := 49) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := 1) (macT := mac_49p) (ksB := ksB_49p_sm1) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_49p check_mac_49p ksB_49p_sm1_sort ksB_49p_sm1_ok dr_49p_sm1_ok hkb_mem c
  · exact checkDRList_sound (a := 49) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := 1) (macT := mac_49p) (ksB := ksB_49p_sm2) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_49p check_mac_49p ksB_49p_sm2_sort ksB_49p_sm2_ok dr_49p_sm2_ok hkb_mem c
  · exact checkDRList_sound (a := 49) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := 1) (macT := mac_49p) (ksB := ksB_49p_sm3) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_49p check_mac_49p ksB_49p_sm3_sort ksB_49p_sm3_ok dr_49p_sm3_ok hkb_mem c
  · exact checkDRList_sound (a := 49) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := 1) (macT := mac_49p) (ksB := ksB_49p_sm4) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_49p check_mac_49p ksB_49p_sm4_sort ksB_49p_sm4_ok dr_49p_sm4_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 49) (k_hi := 250) (dOdd := 5) (dChunks := 1)
      (b := 1) (macT := mac_49p) (ksB := ksB_49p_sm5) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_49p check_mac_49p ksB_49p_sm5_sort ksB_49p_sm5_ok dr_49p_sm5_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 49) (k_hi := 250) (dOdd := 5) (dChunks := 1)
      (b := 1) (macT := mac_49p) (ksB := ksB_49p_sm6) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_49p check_mac_49p ksB_49p_sm6_sort ksB_49p_sm6_ok dr_49p_sm6_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 49) (k_hi := 250) (dOdd := 5) (dChunks := 1)
      (b := 1) (macT := mac_49p) (ksB := ksB_49p_sm7) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_49p check_mac_49p ksB_49p_sm7_sort ksB_49p_sm7_ok dr_49p_sm7_chunks_ok hkb_mem c

private def mac_49m (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) ((2, 19208, 73)) ((5, 564950498, 6573325))) (cond (Nat.ble r 6) ((4, 11529602, 224187)) ((4, 46118408, 1257217)))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) ((3, 941192, 33001)) ((5, 1129900996, 48456369))) (cond (Nat.ble r 14) ((4, 46118408, 2337961)) ((5, 2259801992, 132222457))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) ((1, 196, 13)) ((1, 6272, 465))) (cond (Nat.ble r 22) ((3, 235298, 19281)) ((3, 470596, 42241)))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) ((2, 9604, 937)) ((3, 235298, 24797))) (cond (Nat.ble r 30) ((3, 470596, 53269)) ((4, 23059204, 2790409)))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) ((2, 9604, 1237)) ((2, 38416, 5249))) (cond (Nat.ble r 38) ((4, 11529602, 1665387)) ((4, 23059204, 3511009)))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) ((3, 470596, 75325)) ((4, 11529602, 1935653))) (cond (Nat.ble r 46) ((4, 23059204, 4051381)) ((5, 1129900996, 207348853))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) ((2, 9604, 1837)) ((2, 19208, 3825))) (cond (Nat.ble r 54) ((4, 11529602, 2385981)) ((4, 23059204, 4952209)))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) ((3, 470596, 104737)) ((4, 11529602, 2656253))) (cond (Nat.ble r 62) ((4, 23059204, 5492581)) ((5, 1129900996, 277967665))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) ((3, 470596, 119437)) ((3, 941192, 246249))) (cond (Nat.ble r 70) ((5, 564950498, 152222787)) ((5, 1129900996, 313277065)))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) ((4, 23059204, 6573325)) ((5, 564950498, 165465809))) (cond (Nat.ble r 78) ((5, 1129900996, 339755293)) ((6, 55365148804, 17080737397))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) ((1, 98, 31)) ((2, 9604, 3113))) (cond (Nat.ble r 86) ((1, 3136, 1041)) ((3, 235298, 79945)))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) ((2, 4802, 1669)) ((4, 11529602, 4097453))) (cond (Nat.ble r 94) ((3, 235298, 85459)) ((4, 11529602, 4277605)))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) ((2, 4802, 1819)) ((3, 470596, 181949))) (cond (Nat.ble r 102) ((2, 38416, 15153)) ((4, 11529602, 4637905)))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) ((3, 235298, 96487)) ((5, 564950498, 236084621))) (cond (Nat.ble r 110) ((4, 11529602, 4908091)) ((5, 564950498, 244912051))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) ((2, 4802, 2119)) ((3, 470596, 211361))) (cond (Nat.ble r 118) ((2, 19208, 8777)) ((4, 11529602, 5358505)))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) ((3, 235298, 111193)) ((5, 564950498, 271394021))) (cond (Nat.ble r 126) ((4, 11529602, 5628691)) ((5, 564950498, 280221457)))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) ((3, 235298, 118543)) ((4, 23059204, 11797901))) (cond (Nat.ble r 134) ((3, 941192, 488897)) ((5, 564950498, 297876157)))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) ((4, 11529602, 6169063)) ((6, 27682574402, 15028468241))) (cond (Nat.ble r 142) ((5, 564950498, 311115271)) ((6, 27682574402, 15461012299))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) ((2, 4802, 2719)) ((2, 4802, 2757))) (cond (Nat.ble r 150) ((2, 9604, 5589)) ((4, 11529602, 6799705)))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) ((3, 235298, 140605)) ((2, 76832, 46513))) (cond (Nat.ble r 158) ((4, 11529602, 7069891)) ((5, 564950498, 350840269)))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) ((3, 235298, 147955)) ((3, 235298, 149799))) (cond (Nat.ble r 166) ((3, 470596, 303273)) ((5, 564950498, 368494969)))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) ((4, 11529602, 7610263)) ((3, 1882384, 1257217))) (cond (Nat.ble r 174) ((5, 564950498, 381734083)) ((6, 27682574402, 18921334099))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) ((3, 235298, 162655)) ((3, 235298, 164505))) (cond (Nat.ble r 182) ((3, 470596, 332685)) ((5, 564950498, 403804369)))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) ((4, 11529602, 8330857)) ((3, 941192, 687433))) (cond (Nat.ble r 190) ((5, 564950498, 417043483)) ((6, 27682574402, 20651494993))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) ((4, 11529602, 8691007)) ((4, 11529602, 8781351))) (cond (Nat.ble r 198) ((4, 23059204, 17742777)) ((6, 27682574402, 21516575293)))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) ((5, 564950498, 443521711)) ((4, 46118408, 36566617))) (cond (Nat.ble r 206) ((6, 27682574402, 22165291879)) ((7, 1356446145698, 1096701139075))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) ((0, 256, 209)) ((3, 235298, 193917))) (cond (Nat.ble r 214) ((2, 4802, 3995)) ((2, 153664, 129041)))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) ((1, 1568, 1329)) ((3, 470596, 402541))) (cond (Nat.ble r 222) ((2, 76832, 66321)) ((3, 3764768, 3279153)))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) ((1, 784, 689)) ((4, 11529602, 10222551))) (cond (Nat.ble r 230) ((3, 235298, 210461)) ((3, 1882384, 1698401)))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) ((2, 38416, 34961)) ((4, 23059204, 21165709))) (cond (Nat.ble r 238) ((3, 1882384, 1742513)) ((4, 92236816, 86104049))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) ((1, 392, 369)) ((4, 11529602, 10943145))) (cond (Nat.ble r 246) ((3, 235298, 225167)) ((3, 941192, 908025)))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) ((2, 19208, 18681)) ((4, 23059204, 22606909))) (cond (Nat.ble r 254) ((3, 941192, 930081)) ((4, 46118408, 45934425))))))))
private lemma check_mac_49m : checkMacTable 49 false mac_49m = true := by decide
private lemma hpow_49m : fastPowR 49 10 250 < (((2 ^ 256) ^ 2) ^ 2) ^ 2 := by decide


private def ksB_49m_big : List (ℕ × ℕ) := [(109, 952), (218, 952)]
private lemma ksB_49m_big_sort : strictSorted (ksB_49m_big.map Prod.fst) = true := by decide
private lemma ksB_49m_big_ok : ksB_49m_big.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 4 * 2 ^ 5)) &&
    checkBmin2048 49 false kb.2 kb.1) = true := by decide

private def chk_49m_big (j : ℕ) : Bool := checkDRChunk 49 false mac_49m ksB_49m_big 16 5 (j * 2 ^ 5)
private lemma dr_49m_big_c_0 : allTree chk_49m_big 0 0 = true := by decide
private lemma dr_49m_big_c_1 : allTree chk_49m_big 0 1 = true := by decide
private lemma dr_49m_big_c_2 : allTree chk_49m_big 0 2 = true := by decide
private lemma dr_49m_big_c_3 : allTree chk_49m_big 0 3 = true := by decide
private lemma dr_49m_big_c_4 : allTree chk_49m_big 0 4 = true := by decide
private lemma dr_49m_big_c_5 : allTree chk_49m_big 0 5 = true := by decide
private lemma dr_49m_big_c_6 : allTree chk_49m_big 0 6 = true := by decide
private lemma dr_49m_big_c_7 : allTree chk_49m_big 0 7 = true := by decide
private lemma dr_49m_big_c_8 : allTree chk_49m_big 0 8 = true := by decide
private lemma dr_49m_big_c_9 : allTree chk_49m_big 0 9 = true := by decide
private lemma dr_49m_big_c_10 : allTree chk_49m_big 0 10 = true := by decide
private lemma dr_49m_big_c_11 : allTree chk_49m_big 0 11 = true := by decide
private lemma dr_49m_big_c_12 : allTree chk_49m_big 0 12 = true := by decide
private lemma dr_49m_big_c_13 : allTree chk_49m_big 0 13 = true := by decide
private lemma dr_49m_big_c_14 : allTree chk_49m_big 0 14 = true := by decide
private lemma dr_49m_big_emp_d0_15 : allTree chk_49m_big 0 15 = true := by decide
private lemma dr_49m_big_chunks_ok : allTree chk_49m_big 4 0 = true := by
  have n_d1_0 : allTree chk_49m_big 1 0 = true := allTree_succ_intro dr_49m_big_c_0 dr_49m_big_c_1
  have n_d1_2 : allTree chk_49m_big 1 2 = true := allTree_succ_intro dr_49m_big_c_2 dr_49m_big_c_3
  have n_d2_0 : allTree chk_49m_big 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_49m_big 1 4 = true := allTree_succ_intro dr_49m_big_c_4 dr_49m_big_c_5
  have n_d1_6 : allTree chk_49m_big 1 6 = true := allTree_succ_intro dr_49m_big_c_6 dr_49m_big_c_7
  have n_d2_4 : allTree chk_49m_big 2 4 = true := allTree_succ_intro n_d1_4 n_d1_6
  have n_d3_0 : allTree chk_49m_big 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  have n_d1_8 : allTree chk_49m_big 1 8 = true := allTree_succ_intro dr_49m_big_c_8 dr_49m_big_c_9
  have n_d1_10 : allTree chk_49m_big 1 10 = true := allTree_succ_intro dr_49m_big_c_10 dr_49m_big_c_11
  have n_d2_8 : allTree chk_49m_big 2 8 = true := allTree_succ_intro n_d1_8 n_d1_10
  have n_d1_12 : allTree chk_49m_big 1 12 = true := allTree_succ_intro dr_49m_big_c_12 dr_49m_big_c_13
  have n_d1_14 : allTree chk_49m_big 1 14 = true := allTree_succ_intro dr_49m_big_c_14 dr_49m_big_emp_d0_15
  have n_d2_12 : allTree chk_49m_big 2 12 = true := allTree_succ_intro n_d1_12 n_d1_14
  have n_d3_8 : allTree chk_49m_big 3 8 = true := allTree_succ_intro n_d2_8 n_d2_12
  have n_d4_0 : allTree chk_49m_big 4 0 = true := allTree_succ_intro n_d3_0 n_d3_8
  exact n_d4_0

private def ksB_49m_sm0 : List (ℕ × ℕ) := [(2, 1), (3, 1), (4, 1), (5, 3), (6, 1), (7, 1), (8, 1), (9, 1), (10, 3), (11, 1), (12, 1), (13, 1), (14, 1), (15, 3), (16, 1), (17, 2), (18, 9), (19, 1), (20, 3), (21, 1), (22, 2), (23, 5), (24, 1), (25, 3), (26, 1), (27, 2), (28, 4), (29, 2), (30, 3), (31, 17), (32, 2), (33, 4)]
private lemma ksB_49m_sm0_sort : strictSorted (ksB_49m_sm0.map Prod.fst) = true := by decide
private lemma ksB_49m_sm0_ok : ksB_49m_sm0.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 49 false kb.2 kb.1) = true := by decide

private def chk_49m_sm0 (j : ℕ) : Bool := checkDRChunk 49 false mac_49m ksB_49m_sm0 16 5 (j * 2 ^ 5)
private lemma dr_49m_sm0_ok : allTree chk_49m_sm0 0 0 = true := by decide

private def ksB_49m_sm1 : List (ℕ × ℕ) := [(34, 2), (35, 3), (36, 9), (37, 2), (38, 4), (39, 2), (40, 3), (41, 6), (42, 2), (43, 3), (44, 28), (45, 3), (46, 5), (47, 2), (48, 3), (49, 12), (50, 3), (51, 5), (52, 2), (53, 3), (54, 9), (55, 3), (56, 4), (57, 44), (58, 3), (59, 7), (60, 3), (61, 4), (62, 17), (63, 3), (64, 6), (65, 3)]
private lemma ksB_49m_sm1_sort : strictSorted (ksB_49m_sm1.map Prod.fst) = true := by decide
private lemma ksB_49m_sm1_ok : ksB_49m_sm1.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 49 false kb.2 kb.1) = true := by decide

private def chk_49m_sm1 (j : ℕ) : Bool := checkDRChunk 49 false mac_49m ksB_49m_sm1 16 5 (j * 2 ^ 5)
private lemma dr_49m_sm1_ok : allTree chk_49m_sm1 0 0 = true := by decide

private def ksB_49m_sm2 : List (ℕ × ℕ) := [(66, 4), (67, 11), (68, 3), (69, 5), (70, 70), (71, 4), (72, 9), (73, 3), (74, 5), (75, 22), (76, 4), (77, 7), (78, 3), (79, 5), (80, 14), (81, 4), (82, 6), (83, 117), (84, 4), (85, 11), (86, 3), (87, 6), (88, 28), (89, 4), (90, 9), (91, 3), (92, 5), (93, 17), (94, 4), (95, 8), (96, 233), (97, 5)]
private lemma ksB_49m_sm2_sort : strictSorted (ksB_49m_sm2.map Prod.fst) = true := by decide
private lemma ksB_49m_sm2_ok : ksB_49m_sm2.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 49 false kb.2 kb.1) = true := by decide

private def chk_49m_sm2 (j : ℕ) : Bool := checkDRChunk 49 false mac_49m ksB_49m_sm2 16 5 (j * 2 ^ 5)
private lemma dr_49m_sm2_c_0 : allTree chk_49m_sm2 0 0 = true := by decide
private lemma dr_49m_sm2_c_1 : allTree chk_49m_sm2 0 1 = true := by decide
private lemma dr_49m_sm2_c_2 : allTree chk_49m_sm2 0 2 = true := by decide
private lemma dr_49m_sm2_c_3 : allTree chk_49m_sm2 0 3 = true := by decide
private lemma dr_49m_sm2_chunks_ok : allTree chk_49m_sm2 2 0 = true := by
  have n_d1_0 : allTree chk_49m_sm2 1 0 = true := allTree_succ_intro dr_49m_sm2_c_0 dr_49m_sm2_c_1
  have n_d1_2 : allTree chk_49m_sm2 1 2 = true := allTree_succ_intro dr_49m_sm2_c_2 dr_49m_sm2_c_3
  have n_d2_0 : allTree chk_49m_sm2 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0

private def ksB_49m_sm3 : List (ℕ × ℕ) := [(98, 12), (99, 4), (100, 7), (101, 35), (102, 5), (103, 10), (104, 4), (105, 6), (106, 20), (107, 5), (108, 9), (110, 6), (111, 15), (112, 4), (113, 8), (114, 44), (115, 5), (116, 12), (117, 4), (118, 7), (119, 24), (120, 5), (121, 10), (122, 4), (123, 6), (124, 17), (125, 5), (126, 9), (127, 55), (128, 6), (129, 13), (130, 5)]
private lemma ksB_49m_sm3_sort : strictSorted (ksB_49m_sm3.map Prod.fst) = true := by decide
private lemma ksB_49m_sm3_ok : ksB_49m_sm3.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 49 false kb.2 kb.1) = true := by decide

private def chk_49m_sm3 (j : ℕ) : Bool := checkDRChunk 49 false mac_49m ksB_49m_sm3 16 5 (j * 2 ^ 5)
private lemma dr_49m_sm3_ok : allTree chk_49m_sm3 0 0 = true := by decide

private def ksB_49m_sm4 : List (ℕ × ℕ) := [(131, 8), (132, 28), (133, 6), (134, 11), (135, 5), (136, 7), (137, 19), (138, 5), (139, 10), (140, 70), (141, 7), (142, 15), (143, 5), (144, 9), (145, 33), (146, 6), (147, 12), (148, 5), (149, 8), (150, 22), (151, 6), (152, 11), (153, 90), (154, 7), (155, 17), (156, 6), (157, 10), (158, 38), (159, 7), (160, 14), (161, 5), (162, 9)]
private lemma ksB_49m_sm4_sort : strictSorted (ksB_49m_sm4.map Prod.fst) = true := by decide
private lemma ksB_49m_sm4_ok : ksB_49m_sm4.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 1 * 2 ^ 5)) &&
    checkBmin2048 49 false kb.2 kb.1) = true := by decide

private def chk_49m_sm4 (j : ℕ) : Bool := checkDRChunk 49 false mac_49m ksB_49m_sm4 16 5 (j * 2 ^ 5)
private lemma dr_49m_sm4_c_0 : allTree chk_49m_sm4 0 0 = true := by decide
private lemma dr_49m_sm4_c_1 : allTree chk_49m_sm4 0 1 = true := by decide
private lemma dr_49m_sm4_chunks_ok : allTree chk_49m_sm4 1 0 = true := by
  have n_d1_0 : allTree chk_49m_sm4 1 0 = true := allTree_succ_intro dr_49m_sm4_c_0 dr_49m_sm4_c_1
  exact n_d1_0

private def ksB_49m_sm5 : List (ℕ × ℕ) := [(163, 25), (164, 6), (165, 12), (166, 117), (167, 8), (168, 19), (169, 6), (170, 11), (171, 44), (172, 7), (173, 15), (174, 6), (175, 9), (176, 28), (177, 7), (178, 13), (179, 160), (180, 9), (181, 21), (182, 7), (183, 11), (184, 51), (185, 8), (186, 17), (187, 6), (188, 10), (189, 31), (190, 8), (191, 14), (192, 233), (193, 9), (194, 23)]
private lemma ksB_49m_sm5_sort : strictSorted (ksB_49m_sm5.map Prod.fst) = true := by decide
private lemma ksB_49m_sm5_ok : ksB_49m_sm5.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 49 false kb.2 kb.1) = true := by decide

private def chk_49m_sm5 (j : ℕ) : Bool := checkDRChunk 49 false mac_49m ksB_49m_sm5 16 5 (j * 2 ^ 5)
private lemma dr_49m_sm5_c_0 : allTree chk_49m_sm5 0 0 = true := by decide
private lemma dr_49m_sm5_c_1 : allTree chk_49m_sm5 0 1 = true := by decide
private lemma dr_49m_sm5_c_2 : allTree chk_49m_sm5 0 2 = true := by decide
private lemma dr_49m_sm5_c_3 : allTree chk_49m_sm5 0 3 = true := by decide
private lemma dr_49m_sm5_chunks_ok : allTree chk_49m_sm5 2 0 = true := by
  have n_d1_0 : allTree chk_49m_sm5 1 0 = true := allTree_succ_intro dr_49m_sm5_c_0 dr_49m_sm5_c_1
  have n_d1_2 : allTree chk_49m_sm5 1 2 = true := allTree_succ_intro dr_49m_sm5_c_2 dr_49m_sm5_c_3
  have n_d2_0 : allTree chk_49m_sm5 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0

private def ksB_49m_sm6 : List (ℕ × ℕ) := [(195, 7), (196, 12), (197, 60), (198, 9), (199, 18), (200, 7), (201, 11), (202, 35), (203, 8), (204, 15), (205, 389), (206, 10), (207, 25), (208, 8), (209, 13), (210, 70), (211, 9), (212, 20), (213, 7), (214, 12), (215, 39), (216, 9), (217, 17), (219, 11), (220, 28), (221, 8), (222, 15), (223, 82), (224, 10), (225, 22), (226, 8), (227, 13)]
private lemma ksB_49m_sm6_sort : strictSorted (ksB_49m_sm6.map Prod.fst) = true := by decide
private lemma ksB_49m_sm6_ok : ksB_49m_sm6.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 49 false kb.2 kb.1) = true := by decide

private def chk_49m_sm6 (j : ℕ) : Bool := checkDRChunk 49 false mac_49m ksB_49m_sm6 16 5 (j * 2 ^ 5)
private lemma dr_49m_sm6_c_0 : allTree chk_49m_sm6 0 0 = true := by decide
private lemma dr_49m_sm6_c_1 : allTree chk_49m_sm6 0 1 = true := by decide
private lemma dr_49m_sm6_c_2 : allTree chk_49m_sm6 0 2 = true := by decide
private lemma dr_49m_sm6_c_3 : allTree chk_49m_sm6 0 3 = true := by decide
private lemma dr_49m_sm6_c_4 : allTree chk_49m_sm6 0 4 = true := by decide
private lemma dr_49m_sm6_c_5 : allTree chk_49m_sm6 0 5 = true := by decide
private lemma dr_49m_sm6_c_6 : allTree chk_49m_sm6 0 6 = true := by decide
private lemma dr_49m_sm6_emp_d0_7 : allTree chk_49m_sm6 0 7 = true := by decide
private lemma dr_49m_sm6_chunks_ok : allTree chk_49m_sm6 3 0 = true := by
  have n_d1_0 : allTree chk_49m_sm6 1 0 = true := allTree_succ_intro dr_49m_sm6_c_0 dr_49m_sm6_c_1
  have n_d1_2 : allTree chk_49m_sm6 1 2 = true := allTree_succ_intro dr_49m_sm6_c_2 dr_49m_sm6_c_3
  have n_d2_0 : allTree chk_49m_sm6 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_49m_sm6 1 4 = true := allTree_succ_intro dr_49m_sm6_c_4 dr_49m_sm6_c_5
  have n_d1_6 : allTree chk_49m_sm6 1 6 = true := allTree_succ_intro dr_49m_sm6_c_6 dr_49m_sm6_emp_d0_7
  have n_d2_4 : allTree chk_49m_sm6 2 4 = true := allTree_succ_intro n_d1_4 n_d1_6
  have n_d3_0 : allTree chk_49m_sm6 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  exact n_d3_0

private def ksB_49m_sm7 : List (ℕ × ℕ) := [(228, 44), (229, 9), (230, 18), (231, 7), (232, 12), (233, 31), (234, 9), (235, 16), (236, 98), (237, 11), (238, 24), (239, 8), (240, 14), (241, 49), (242, 10), (243, 20), (244, 8), (245, 12), (246, 34), (247, 9), (248, 17), (249, 117), (250, 11)]
private lemma ksB_49m_sm7_sort : strictSorted (ksB_49m_sm7.map Prod.fst) = true := by decide
private lemma ksB_49m_sm7_ok : ksB_49m_sm7.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 1 * 2 ^ 5)) &&
    checkBmin2048 49 false kb.2 kb.1) = true := by decide

private def chk_49m_sm7 (j : ℕ) : Bool := checkDRChunk 49 false mac_49m ksB_49m_sm7 16 5 (j * 2 ^ 5)
private lemma dr_49m_sm7_c_0 : allTree chk_49m_sm7 0 0 = true := by decide
private lemma dr_49m_sm7_c_1 : allTree chk_49m_sm7 0 1 = true := by decide
private lemma dr_49m_sm7_chunks_ok : allTree chk_49m_sm7 1 0 = true := by
  have n_d1_0 : allTree chk_49m_sm7 1 0 = true := allTree_succ_intro dr_49m_sm7_c_0 dr_49m_sm7_c_1
  exact n_d1_0
private def cov_49m_fn : ℕ → Bool := checkKsCover 2 250 [ksB_49m_big, ksB_49m_sm0, ksB_49m_sm1, ksB_49m_sm2, ksB_49m_sm3, ksB_49m_sm4, ksB_49m_sm5, ksB_49m_sm6, ksB_49m_sm7]
private lemma cov_49m_c0 : allTree cov_49m_fn 6 0 = true := by decide
private lemma cov_49m_c1 : allTree cov_49m_fn 6 64 = true := by decide
private lemma cov_49m_c2 : allTree cov_49m_fn 6 128 = true := by decide
private lemma cov_49m_c3 : allTree cov_49m_fn 6 192 = true := by decide
private lemma cov_49m_c4 : allTree cov_49m_fn 6 256 = true := by decide
private lemma cov_49m_c5 : allTree cov_49m_fn 6 320 = true := by decide
private lemma cov_49m_c6 : allTree cov_49m_fn 6 384 = true := by decide
private lemma cov_49m_c7 : allTree cov_49m_fn 6 448 = true := by decide

private lemma cov_49m_ok : allTree cov_49m_fn 9 0 = true := by
  have g0 := allTree_succ_intro cov_49m_c0 cov_49m_c1
  have g1 := allTree_succ_intro cov_49m_c2 cov_49m_c3
  have g2 := allTree_succ_intro cov_49m_c4 cov_49m_c5
  have g3 := allTree_succ_intro cov_49m_c6 cov_49m_c7
  exact allTree_succ_intro (allTree_succ_intro g0 g1) (allTree_succ_intro g2 g3)


private lemma dr_49m_range_empty :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 49 (-1) k → False := by
  intro k hk_lo hk_hi c
  obtain ⟨L, hL_mem, ⟨k', B⟩, hkb_mem, hfst⟩ :=
    checkKsCover_mem (sublists := [ksB_49m_big, ksB_49m_sm0, ksB_49m_sm1, ksB_49m_sm2, ksB_49m_sm3, ksB_49m_sm4, ksB_49m_sm5, ksB_49m_sm6, ksB_49m_sm7]) cov_49m_ok hk_lo hk_hi (by omega)
  dsimp at hfst; subst hfst
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL_mem
  rcases hL_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkDRList_sound (a := 49) (k_hi := 250) (dOdd := 5) (dChunks := 4)
      (b := (-1)) (macT := mac_49m) (ksB := ksB_49m_big) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_49m check_mac_49m ksB_49m_big_sort ksB_49m_big_ok dr_49m_big_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 49) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := (-1)) (macT := mac_49m) (ksB := ksB_49m_sm0) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_49m check_mac_49m ksB_49m_sm0_sort ksB_49m_sm0_ok dr_49m_sm0_ok hkb_mem c
  · exact checkDRList_sound (a := 49) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := (-1)) (macT := mac_49m) (ksB := ksB_49m_sm1) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_49m check_mac_49m ksB_49m_sm1_sort ksB_49m_sm1_ok dr_49m_sm1_ok hkb_mem c
  · exact checkDRList_sound (a := 49) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := (-1)) (macT := mac_49m) (ksB := ksB_49m_sm2) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_49m check_mac_49m ksB_49m_sm2_sort ksB_49m_sm2_ok dr_49m_sm2_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 49) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := (-1)) (macT := mac_49m) (ksB := ksB_49m_sm3) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_49m check_mac_49m ksB_49m_sm3_sort ksB_49m_sm3_ok dr_49m_sm3_ok hkb_mem c
  · exact checkDRList_sound (a := 49) (k_hi := 250) (dOdd := 5) (dChunks := 1)
      (b := (-1)) (macT := mac_49m) (ksB := ksB_49m_sm4) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_49m check_mac_49m ksB_49m_sm4_sort ksB_49m_sm4_ok dr_49m_sm4_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 49) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := (-1)) (macT := mac_49m) (ksB := ksB_49m_sm5) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_49m check_mac_49m ksB_49m_sm5_sort ksB_49m_sm5_ok dr_49m_sm5_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 49) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := (-1)) (macT := mac_49m) (ksB := ksB_49m_sm6) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_49m check_mac_49m ksB_49m_sm6_sort ksB_49m_sm6_ok dr_49m_sm6_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 49) (k_hi := 250) (dOdd := 5) (dChunks := 1)
      (b := (-1)) (macT := mac_49m) (ksB := ksB_49m_sm7) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_49m check_mac_49m ksB_49m_sm7_sort ksB_49m_sm7_ok dr_49m_sm7_chunks_ok hkb_mem c

private def mac_51p (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) ((3, 530604, 2117)) ((4, 13530402, 159643))) (cond (Nat.ble r 6) ((0, 256, 5)) ((4, 13530402, 371051)))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) ((3, 265302, 9349)) ((5, 1380101004, 59411405))) (cond (Nat.ble r 14) ((2, 41616, 2117)) ((5, 690050502, 40487657))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) ((5, 690050502, 45881003)) ((2, 10404, 773))) (cond (Nat.ble r 22) ((2, 20808, 1709)) ((5, 1380101004, 124103477)))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) ((4, 54121608, 5289797)) ((4, 13530402, 1428115))) (cond (Nat.ble r 30) ((4, 13530402, 1533953)) ((6, 35192575602, 4264406489)))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) ((2, 5202, 671)) ((3, 265302, 36293))) (cond (Nat.ble r 38) ((2, 10404, 1505)) ((4, 13530402, 2062351)))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) ((5, 690050502, 110573075)) ((4, 13530402, 2273765))) (cond (Nat.ble r 46) ((4, 27060804, 4759193)) ((7, 1794821355702, 329661065333))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) ((3, 530604, 101605)) ((3, 530604, 105749))) (cond (Nat.ble r 54) ((3, 265302, 54953)) ((4, 13530402, 2908001)))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) ((5, 690050502, 153701225)) ((3, 265302, 61165))) (cond (Nat.ble r 62) ((1, 1632, 389)) ((3, 4244832, 1044965))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) ((2, 20808, 5285)) ((5, 690050502, 180654419))) (cond (Nat.ble r 70) ((2, 5202, 1403)) ((3, 265302, 73601)))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) ((3, 530604, 151349)) ((4, 54121608, 15860261))) (cond (Nat.ble r 78) ((4, 13530402, 4070897)) ((5, 1380101004, 426000565))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) ((3, 1061208, 335861)) ((2, 5202, 1687))) (cond (Nat.ble r 86) ((4, 13530402, 4493891)) ((4, 54121608, 18397205)))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) ((6, 35192575602, 12237834413)) ((5, 690050502, 245346491))) (cond (Nat.ble r 94) ((3, 265302, 96403)) ((5, 690050502, 256128439)))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) ((3, 265302, 100547)) ((3, 530604, 205237))) (cond (Nat.ble r 102) ((2, 5202, 2053)) ((5, 690050502, 277692527)))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) ((3, 1061208, 435349)) ((5, 690050502, 288474641))) (cond (Nat.ble r 110) ((4, 13530402, 5762197)) ((5, 2760202008, 1197026381))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) ((2, 41616, 18373)) ((2, 20808, 9349))) (cond (Nat.ble r 118) ((1, 816, 373)) ((5, 690050502, 320820677)))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) ((3, 2122416, 1003349)) ((3, 530604, 254981))) (cond (Nat.ble r 126) ((2, 10404, 5081)) ((4, 27060804, 13426853)))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) ((4, 13530402, 6819185)) ((3, 1061208, 543125))) (cond (Nat.ble r 134) ((1, 102, 53)) ((3, 530604, 279853)))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) ((2, 83232, 44549)) ((6, 35192575602, 19111278629))) (cond (Nat.ble r 142) ((3, 265302, 146147)) ((4, 108243216, 60472613))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) ((4, 27060804, 15329657)) ((3, 265302, 152363))) (cond (Nat.ble r 150) ((3, 265302, 154441)) ((6, 35192575602, 20760926465)))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) ((5, 690050502, 412470163)) ((3, 1061208, 642613))) (cond (Nat.ble r 158) ((3, 530604, 325457)) ((5, 1380101004, 857282129)))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) ((1, 3264, 2053)) ((2, 41616, 26501))) (cond (Nat.ble r 166) ((3, 265302, 171029)) ((3, 1061208, 692357)))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) ((4, 27060804, 17866601)) ((3, 2122416, 1417877))) (cond (Nat.ble r 174) ((5, 690050502, 466384673)) ((6, 70385151204, 48120460517))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) ((4, 13530402, 9356129)) ((4, 13530402, 9461801))) (cond (Nat.ble r 182) ((2, 10404, 7357)) ((3, 2122416, 1517365)))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) ((4, 27060804, 19557901)) ((2, 83232, 60805))) (cond (Nat.ble r 190) ((2, 5202, 3841)) ((4, 13530402, 10096027))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) ((3, 265302, 200035)) ((4, 27060804, 20614889))) (cond (Nat.ble r 198) ((1, 204, 157)) ((2, 166464, 129413)))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) ((4, 13530402, 10624601)) ((5, 690050502, 547243579))) (cond (Nat.ble r 206) ((3, 530604, 424945)) ((6, 35192575602, 28459302209))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) ((4, 13530402, 11047429)) ((1, 6528, 5381))) (cond (Nat.ble r 214) ((3, 530604, 441533)) ((5, 690050502, 579589615)))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) ((5, 1380101004, 1169965577)) ((4, 27060804, 23151833))) (cond (Nat.ble r 222) ((2, 20808, 17965)) ((4, 54121608, 47149309)))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) ((2, 10404, 9145)) ((4, 13530402, 11998745))) (cond (Nat.ble r 230) ((1, 408, 365)) ((4, 27060804, 24420305)))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) ((4, 13530402, 12315901)) ((4, 27060804, 24843133))) (cond (Nat.ble r 238) ((3, 1061208, 982541)) ((6, 35192575602, 32858374159))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) ((3, 265302, 249779)) ((3, 265302, 251851))) (cond (Nat.ble r 246) ((2, 5202, 4979)) ((4, 27060804, 26111605)))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) ((4, 13530402, 13161551)) ((4, 13530402, 13267217))) (cond (Nat.ble r 254) ((3, 265302, 262217)) ((5, 690050502, 687410003))))))))
private lemma check_mac_51p : checkMacTable 51 true mac_51p = true := by decide
private lemma hpow_51p : fastPowR 51 10 250 < (((2 ^ 256) ^ 2) ^ 2) ^ 2 := by decide


private def ksB_51p_sm0 : List (ℕ × ℕ) := [(2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (9, 1), (10, 2), (11, 1), (12, 1), (13, 2), (14, 1), (15, 1), (16, 2), (17, 1), (18, 1), (19, 3), (20, 2), (21, 1), (22, 4), (23, 2), (24, 1), (25, 4), (26, 2), (27, 1), (28, 5), (29, 2), (30, 2), (31, 6), (32, 2), (33, 2)]
private lemma ksB_51p_sm0_sort : strictSorted (ksB_51p_sm0.map Prod.fst) = true := by decide
private lemma ksB_51p_sm0_ok : ksB_51p_sm0.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 51 true kb.2 kb.1) = true := by decide

private def chk_51p_sm0 (j : ℕ) : Bool := checkDRChunk 51 true mac_51p ksB_51p_sm0 16 5 (j * 2 ^ 5)
private lemma dr_51p_sm0_ok : allTree chk_51p_sm0 0 0 = true := by decide

private def ksB_51p_sm1 : List (ℕ × ℕ) := [(34, 7), (35, 3), (36, 2), (37, 9), (38, 3), (39, 2), (40, 11), (41, 3), (42, 2), (43, 15), (44, 4), (45, 2), (46, 20), (47, 4), (48, 2), (49, 28), (50, 4), (51, 3), (52, 44), (53, 5), (54, 3), (55, 94), (56, 5), (57, 3), (58, 2), (59, 6), (60, 3), (61, 2), (62, 6), (63, 3), (64, 2), (65, 7)]
private lemma ksB_51p_sm1_sort : strictSorted (ksB_51p_sm1.map Prod.fst) = true := by decide
private lemma ksB_51p_sm1_ok : ksB_51p_sm1.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 1 * 2 ^ 5)) &&
    checkBmin2048 51 true kb.2 kb.1) = true := by decide

private def chk_51p_sm1 (j : ℕ) : Bool := checkDRChunk 51 true mac_51p ksB_51p_sm1 16 5 (j * 2 ^ 5)
private lemma dr_51p_sm1_c_0 : allTree chk_51p_sm1 0 0 = true := by decide
private lemma dr_51p_sm1_c_1 : allTree chk_51p_sm1 0 1 = true := by decide
private lemma dr_51p_sm1_chunks_ok : allTree chk_51p_sm1 1 0 = true := by
  have n_d1_0 : allTree chk_51p_sm1 1 0 = true := allTree_succ_intro dr_51p_sm1_c_0 dr_51p_sm1_c_1
  exact n_d1_0

private def ksB_51p_sm2 : List (ℕ × ℕ) := [(66, 4), (67, 2), (68, 7), (69, 4), (70, 3), (71, 8), (72, 4), (73, 3), (74, 9), (75, 4), (76, 3), (77, 10), (78, 4), (79, 3), (80, 11), (81, 5), (82, 3), (83, 13), (84, 5), (85, 3), (86, 15), (87, 5), (88, 4), (89, 17), (90, 6), (91, 4), (92, 20), (93, 6), (94, 4), (95, 23), (96, 7), (97, 4)]
private lemma ksB_51p_sm2_sort : strictSorted (ksB_51p_sm2.map Prod.fst) = true := by decide
private lemma ksB_51p_sm2_ok : ksB_51p_sm2.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 51 true kb.2 kb.1) = true := by decide

private def chk_51p_sm2 (j : ℕ) : Bool := checkDRChunk 51 true mac_51p ksB_51p_sm2 16 5 (j * 2 ^ 5)
private lemma dr_51p_sm2_ok : allTree chk_51p_sm2 0 0 = true := by decide

private def ksB_51p_sm3 : List (ℕ × ℕ) := [(98, 28), (99, 7), (100, 4), (101, 34), (102, 7), (103, 4), (104, 44), (105, 8), (106, 5), (107, 60), (108, 9), (109, 5), (110, 94), (111, 9), (112, 5), (113, 201), (114, 10), (115, 5), (116, 4), (117, 11), (118, 6), (119, 4), (120, 11), (121, 6), (122, 4), (123, 12), (124, 6), (125, 4), (126, 13), (127, 6), (128, 4), (129, 15)]
private lemma ksB_51p_sm3_sort : strictSorted (ksB_51p_sm3.map Prod.fst) = true := by decide
private lemma ksB_51p_sm3_ok : ksB_51p_sm3.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 51 true kb.2 kb.1) = true := by decide

private def chk_51p_sm3 (j : ℕ) : Bool := checkDRChunk 51 true mac_51p ksB_51p_sm3 16 5 (j * 2 ^ 5)
private lemma dr_51p_sm3_c_0 : allTree chk_51p_sm3 0 0 = true := by decide
private lemma dr_51p_sm3_c_1 : allTree chk_51p_sm3 0 1 = true := by decide
private lemma dr_51p_sm3_c_2 : allTree chk_51p_sm3 0 2 = true := by decide
private lemma dr_51p_sm3_c_3 : allTree chk_51p_sm3 0 3 = true := by decide
private lemma dr_51p_sm3_chunks_ok : allTree chk_51p_sm3 2 0 = true := by
  have n_d1_0 : allTree chk_51p_sm3 1 0 = true := allTree_succ_intro dr_51p_sm3_c_0 dr_51p_sm3_c_1
  have n_d1_2 : allTree chk_51p_sm3 1 2 = true := allTree_succ_intro dr_51p_sm3_c_2 dr_51p_sm3_c_3
  have n_d2_0 : allTree chk_51p_sm3 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0

private def ksB_51p_sm4 : List (ℕ × ℕ) := [(130, 7), (131, 5), (132, 16), (133, 7), (134, 5), (135, 18), (136, 7), (137, 5), (138, 20), (139, 8), (140, 5), (141, 22), (142, 8), (143, 5), (144, 24), (145, 9), (146, 5), (147, 28), (148, 9), (149, 6), (150, 32), (151, 10), (152, 6), (153, 37), (154, 10), (155, 6), (156, 44), (157, 11), (158, 6), (159, 54), (160, 11), (161, 7)]
private lemma ksB_51p_sm4_sort : strictSorted (ksB_51p_sm4.map Prod.fst) = true := by decide
private lemma ksB_51p_sm4_ok : ksB_51p_sm4.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 51 true kb.2 kb.1) = true := by decide

private def chk_51p_sm4 (j : ℕ) : Bool := checkDRChunk 51 true mac_51p ksB_51p_sm4 16 5 (j * 2 ^ 5)
private lemma dr_51p_sm4_ok : allTree chk_51p_sm4 0 0 = true := by decide

private def ksB_51p_sm5 : List (ℕ × ℕ) := [(162, 69), (163, 12), (164, 7), (165, 94), (166, 13), (167, 7), (168, 147), (169, 14), (170, 7), (171, 317), (172, 15), (173, 8), (174, 5), (175, 16), (176, 8), (177, 6), (178, 17), (179, 8), (180, 6), (181, 18), (182, 9), (183, 6), (184, 20), (185, 9), (186, 6), (187, 21), (188, 10), (189, 6), (190, 23), (191, 10), (192, 7), (193, 25)]
private lemma ksB_51p_sm5_sort : strictSorted (ksB_51p_sm5.map Prod.fst) = true := by decide
private lemma ksB_51p_sm5_ok : ksB_51p_sm5.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 51 true kb.2 kb.1) = true := by decide

private def chk_51p_sm5 (j : ℕ) : Bool := checkDRChunk 51 true mac_51p ksB_51p_sm5 16 5 (j * 2 ^ 5)
private lemma dr_51p_sm5_c_0 : allTree chk_51p_sm5 0 0 = true := by decide
private lemma dr_51p_sm5_c_1 : allTree chk_51p_sm5 0 1 = true := by decide
private lemma dr_51p_sm5_c_2 : allTree chk_51p_sm5 0 2 = true := by decide
private lemma dr_51p_sm5_c_3 : allTree chk_51p_sm5 0 3 = true := by decide
private lemma dr_51p_sm5_c_4 : allTree chk_51p_sm5 0 4 = true := by decide
private lemma dr_51p_sm5_emp_d0_5 : allTree chk_51p_sm5 0 5 = true := by decide
private lemma dr_51p_sm5_emp_d1_6 : allTree chk_51p_sm5 1 6 = true := by decide
private lemma dr_51p_sm5_chunks_ok : allTree chk_51p_sm5 3 0 = true := by
  have n_d1_0 : allTree chk_51p_sm5 1 0 = true := allTree_succ_intro dr_51p_sm5_c_0 dr_51p_sm5_c_1
  have n_d1_2 : allTree chk_51p_sm5 1 2 = true := allTree_succ_intro dr_51p_sm5_c_2 dr_51p_sm5_c_3
  have n_d2_0 : allTree chk_51p_sm5 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_51p_sm5 1 4 = true := allTree_succ_intro dr_51p_sm5_c_4 dr_51p_sm5_emp_d0_5
  have n_d2_4 : allTree chk_51p_sm5 2 4 = true := allTree_succ_intro n_d1_4 dr_51p_sm5_emp_d1_6
  have n_d3_0 : allTree chk_51p_sm5 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  exact n_d3_0

private def ksB_51p_sm6 : List (ℕ × ℕ) := [(194, 10), (195, 7), (196, 28), (197, 11), (198, 7), (199, 31), (200, 11), (201, 7), (202, 34), (203, 12), (204, 7), (205, 38), (206, 13), (207, 8), (208, 44), (209, 13), (210, 8), (211, 51), (212, 14), (213, 8), (214, 60), (215, 15), (216, 9), (217, 74), (218, 15), (219, 9), (220, 94), (221, 16), (222, 9), (223, 129), (224, 17), (225, 10)]
private lemma ksB_51p_sm6_sort : strictSorted (ksB_51p_sm6.map Prod.fst) = true := by decide
private lemma ksB_51p_sm6_ok : ksB_51p_sm6.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 51 true kb.2 kb.1) = true := by decide

private def chk_51p_sm6 (j : ℕ) : Bool := checkDRChunk 51 true mac_51p ksB_51p_sm6 16 5 (j * 2 ^ 5)
private lemma dr_51p_sm6_c_0 : allTree chk_51p_sm6 0 0 = true := by decide
private lemma dr_51p_sm6_c_1 : allTree chk_51p_sm6 0 1 = true := by decide
private lemma dr_51p_sm6_c_2 : allTree chk_51p_sm6 0 2 = true := by decide
private lemma dr_51p_sm6_emp_d0_3 : allTree chk_51p_sm6 0 3 = true := by decide
private lemma dr_51p_sm6_chunks_ok : allTree chk_51p_sm6 2 0 = true := by
  have n_d1_0 : allTree chk_51p_sm6 1 0 = true := allTree_succ_intro dr_51p_sm6_c_0 dr_51p_sm6_c_1
  have n_d1_2 : allTree chk_51p_sm6 1 2 = true := allTree_succ_intro dr_51p_sm6_c_2 dr_51p_sm6_emp_d0_3
  have n_d2_0 : allTree chk_51p_sm6 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0

private def ksB_51p_sm7 : List (ℕ × ℕ) := [(226, 201), (227, 18), (228, 10), (229, 444), (230, 20), (231, 10), (232, 7), (233, 21), (234, 11), (235, 7), (236, 22), (237, 11), (238, 7), (239, 24), (240, 11), (241, 8), (242, 26), (243, 12), (244, 8), (245, 28), (246, 12), (247, 8), (248, 30), (249, 13), (250, 8)]
private lemma ksB_51p_sm7_sort : strictSorted (ksB_51p_sm7.map Prod.fst) = true := by decide
private lemma ksB_51p_sm7_ok : ksB_51p_sm7.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 51 true kb.2 kb.1) = true := by decide

private def chk_51p_sm7 (j : ℕ) : Bool := checkDRChunk 51 true mac_51p ksB_51p_sm7 16 5 (j * 2 ^ 5)
private lemma dr_51p_sm7_c_0 : allTree chk_51p_sm7 0 0 = true := by decide
private lemma dr_51p_sm7_c_1 : allTree chk_51p_sm7 0 1 = true := by decide
private lemma dr_51p_sm7_c_2 : allTree chk_51p_sm7 0 2 = true := by decide
private lemma dr_51p_sm7_c_3 : allTree chk_51p_sm7 0 3 = true := by decide
private lemma dr_51p_sm7_c_4 : allTree chk_51p_sm7 0 4 = true := by decide
private lemma dr_51p_sm7_c_5 : allTree chk_51p_sm7 0 5 = true := by decide
private lemma dr_51p_sm7_c_6 : allTree chk_51p_sm7 0 6 = true := by decide
private lemma dr_51p_sm7_emp_d0_7 : allTree chk_51p_sm7 0 7 = true := by decide
private lemma dr_51p_sm7_chunks_ok : allTree chk_51p_sm7 3 0 = true := by
  have n_d1_0 : allTree chk_51p_sm7 1 0 = true := allTree_succ_intro dr_51p_sm7_c_0 dr_51p_sm7_c_1
  have n_d1_2 : allTree chk_51p_sm7 1 2 = true := allTree_succ_intro dr_51p_sm7_c_2 dr_51p_sm7_c_3
  have n_d2_0 : allTree chk_51p_sm7 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_51p_sm7 1 4 = true := allTree_succ_intro dr_51p_sm7_c_4 dr_51p_sm7_c_5
  have n_d1_6 : allTree chk_51p_sm7 1 6 = true := allTree_succ_intro dr_51p_sm7_c_6 dr_51p_sm7_emp_d0_7
  have n_d2_4 : allTree chk_51p_sm7 2 4 = true := allTree_succ_intro n_d1_4 n_d1_6
  have n_d3_0 : allTree chk_51p_sm7 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  exact n_d3_0
private def cov_51p_fn : ℕ → Bool := checkKsCover 2 250 [ksB_51p_sm0, ksB_51p_sm1, ksB_51p_sm2, ksB_51p_sm3, ksB_51p_sm4, ksB_51p_sm5, ksB_51p_sm6, ksB_51p_sm7]
private lemma cov_51p_c0 : allTree cov_51p_fn 6 0 = true := by decide
private lemma cov_51p_c1 : allTree cov_51p_fn 6 64 = true := by decide
private lemma cov_51p_c2 : allTree cov_51p_fn 6 128 = true := by decide
private lemma cov_51p_c3 : allTree cov_51p_fn 6 192 = true := by decide
private lemma cov_51p_c4 : allTree cov_51p_fn 6 256 = true := by decide
private lemma cov_51p_c5 : allTree cov_51p_fn 6 320 = true := by decide
private lemma cov_51p_c6 : allTree cov_51p_fn 6 384 = true := by decide
private lemma cov_51p_c7 : allTree cov_51p_fn 6 448 = true := by decide

private lemma cov_51p_ok : allTree cov_51p_fn 9 0 = true := by
  have g0 := allTree_succ_intro cov_51p_c0 cov_51p_c1
  have g1 := allTree_succ_intro cov_51p_c2 cov_51p_c3
  have g2 := allTree_succ_intro cov_51p_c4 cov_51p_c5
  have g3 := allTree_succ_intro cov_51p_c6 cov_51p_c7
  exact allTree_succ_intro (allTree_succ_intro g0 g1) (allTree_succ_intro g2 g3)


private lemma dr_51p_range_empty :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 51 1 k → False := by
  intro k hk_lo hk_hi c
  obtain ⟨L, hL_mem, ⟨k', B⟩, hkb_mem, hfst⟩ :=
    checkKsCover_mem (sublists := [ksB_51p_sm0, ksB_51p_sm1, ksB_51p_sm2, ksB_51p_sm3, ksB_51p_sm4, ksB_51p_sm5, ksB_51p_sm6, ksB_51p_sm7]) cov_51p_ok hk_lo hk_hi (by omega)
  dsimp at hfst; subst hfst
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL_mem
  rcases hL_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkDRList_sound (a := 51) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := 1) (macT := mac_51p) (ksB := ksB_51p_sm0) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_51p check_mac_51p ksB_51p_sm0_sort ksB_51p_sm0_ok dr_51p_sm0_ok hkb_mem c
  · exact checkDRList_sound (a := 51) (k_hi := 250) (dOdd := 5) (dChunks := 1)
      (b := 1) (macT := mac_51p) (ksB := ksB_51p_sm1) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_51p check_mac_51p ksB_51p_sm1_sort ksB_51p_sm1_ok dr_51p_sm1_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 51) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := 1) (macT := mac_51p) (ksB := ksB_51p_sm2) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_51p check_mac_51p ksB_51p_sm2_sort ksB_51p_sm2_ok dr_51p_sm2_ok hkb_mem c
  · exact checkDRList_sound (a := 51) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := 1) (macT := mac_51p) (ksB := ksB_51p_sm3) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_51p check_mac_51p ksB_51p_sm3_sort ksB_51p_sm3_ok dr_51p_sm3_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 51) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := 1) (macT := mac_51p) (ksB := ksB_51p_sm4) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_51p check_mac_51p ksB_51p_sm4_sort ksB_51p_sm4_ok dr_51p_sm4_ok hkb_mem c
  · exact checkDRList_sound (a := 51) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := 1) (macT := mac_51p) (ksB := ksB_51p_sm5) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_51p check_mac_51p ksB_51p_sm5_sort ksB_51p_sm5_ok dr_51p_sm5_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 51) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := 1) (macT := mac_51p) (ksB := ksB_51p_sm6) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_51p check_mac_51p ksB_51p_sm6_sort ksB_51p_sm6_ok dr_51p_sm6_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 51) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := 1) (macT := mac_51p) (ksB := ksB_51p_sm7) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_51p check_mac_51p ksB_51p_sm7_sort ksB_51p_sm7_ok dr_51p_sm7_chunks_ok hkb_mem c

private def mac_51m (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) ((5, 690050502, 2640499)) ((3, 265302, 3085))) (cond (Nat.ble r 6) ((4, 13530402, 263185)) ((4, 13530402, 368851)))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) ((4, 27060804, 949199)) ((2, 5202, 223))) (cond (Nat.ble r 14) ((3, 265302, 13451)) ((3, 265302, 15523))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) ((6, 35192575602, 2334201443)) ((3, 1061208, 78667))) (cond (Nat.ble r 22) ((4, 27060804, 2217671)) ((4, 13530402, 1214501)))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) ((4, 27060804, 2640499)) ((1, 408, 43))) (cond (Nat.ble r 30) ((4, 13530402, 1531657)) ((2, 10404, 1259)))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) ((4, 54121608, 6972299)) ((2, 20808, 2843))) (cond (Nat.ble r 38) ((4, 27060804, 3908971)) ((5, 1380101004, 210135427)))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) ((5, 690050502, 110460887)) ((3, 530604, 89071))) (cond (Nat.ble r 46) ((1, 6528, 1147)) ((4, 13530402, 2482973))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) ((6, 35192575602, 6733273393)) ((3, 530604, 105659))) (cond (Nat.ble r 54) ((5, 690050502, 142806923)) ((4, 13530402, 2905801)))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) ((2, 166464, 37051)) ((1, 204, 47))) (cond (Nat.ble r 62) ((4, 27060804, 6445915)) ((3, 265302, 65267))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) ((4, 13530402, 3434375)) ((2, 5202, 1361))) (cond (Nat.ble r 70) ((2, 83232, 22427)) ((4, 27060804, 7502903)))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) ((3, 2122416, 605051)) ((2, 10404, 3047))) (cond (Nat.ble r 78) ((4, 13530402, 4068601)) ((4, 13530402, 4174273))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) ((6, 70385151204, 22264690687)) ((5, 690050502, 223665829))) (cond (Nat.ble r 86) ((3, 2122416, 704539)) ((4, 27060804, 9194203)))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) ((3, 1061208, 368851)) ((3, 265302, 94273))) (cond (Nat.ble r 94) ((2, 41616, 15115)) ((1, 3264, 1211)))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) ((5, 1380101004, 522818875)) ((3, 530604, 205147))) (cond (Nat.ble r 102) ((3, 1061208, 418595)) ((5, 690050502, 277580339)))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) ((6, 35192575602, 14431649137)) ((3, 265302, 110861))) (cond (Nat.ble r 110) ((3, 265302, 112939)) ((4, 27060804, 11731147))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) ((4, 108243216, 47770603)) ((3, 265302, 119155))) (cond (Nat.ble r 118) ((6, 35192575602, 16081296973)) ((2, 83232, 38683)))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) ((3, 530604, 250751)) ((1, 102, 49))) (cond (Nat.ble r 126) ((3, 1061208, 518083)) ((4, 13530402, 6711217)))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) ((4, 27060804, 13633951)) ((2, 10404, 5323))) (cond (Nat.ble r 134) ((3, 530604, 275623)) ((3, 2122416, 1119067)))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) ((5, 690050502, 369229825)) ((1, 816, 443))) (cond (Nat.ble r 142) ((2, 20808, 11459)) ((2, 41616, 23243))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) ((5, 2760202008, 1563175627)) ((4, 13530402, 7768205))) (cond (Nat.ble r 150) ((5, 690050502, 401575861)) ((3, 1061208, 625859)))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) ((5, 690050502, 412357975)) ((2, 5202, 3149))) (cond (Nat.ble r 158) ((3, 530604, 325367)) ((3, 265302, 164755)))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) ((5, 690050502, 433922063)) ((3, 265302, 168899))) (cond (Nat.ble r 166) ((5, 690050502, 444704011)) ((6, 35192575602, 22954741189)))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) ((4, 54121608, 35724403)) ((4, 13530402, 9036511))) (cond (Nat.ble r 174) ((2, 5202, 3515)) ((3, 1061208, 725347))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) ((5, 1380101004, 954100439)) ((4, 13530402, 9459505))) (cond (Nat.ble r 182) ((4, 54121608, 38261347)) ((3, 530604, 379255)))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) ((3, 265302, 191701)) ((2, 5202, 3799))) (cond (Nat.ble r 190) ((5, 690050502, 509396083)) ((2, 20808, 15523))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) ((3, 4244832, 3199867)) ((1, 1632, 1243))) (cond (Nat.ble r 198) ((3, 265302, 204137)) ((5, 690050502, 536349277)))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) ((4, 13530402, 10622401)) ((3, 265302, 210349))) (cond (Nat.ble r 206) ((3, 530604, 424855)) ((3, 530604, 428999))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) ((7, 1794821355702, 1465160290369)) ((4, 27060804, 22301611))) (cond (Nat.ble r 214) ((4, 13530402, 11256637)) ((5, 690050502, 579477427)))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) ((4, 13530402, 11468051)) ((2, 10404, 8899))) (cond (Nat.ble r 222) ((3, 265302, 229009)) ((2, 5202, 4531)))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) ((6, 35192575602, 30928169113)) ((4, 13530402, 11996449))) (cond (Nat.ble r 230) ((4, 13530402, 12102287)) ((4, 54121608, 48831811)))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) ((5, 1380101004, 1255997527)) ((2, 20808, 19099))) (cond (Nat.ble r 238) ((2, 10404, 9631)) ((5, 690050502, 644169499))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) ((5, 690050502, 649562845)) ((2, 41616, 39499))) (cond (Nat.ble r 246) ((5, 1380101004, 1320689599)) ((3, 265302, 255953)))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) ((4, 13530402, 13159351)) ((0, 256, 251))) (cond (Nat.ble r 254) ((4, 13530402, 13370759)) ((3, 530604, 528487))))))))
private lemma check_mac_51m : checkMacTable 51 false mac_51m = true := by decide
private lemma hpow_51m : fastPowR 51 10 250 < (((2 ^ 256) ^ 2) ^ 2) ^ 2 := by decide


private def ksB_51m_big : List (ℕ × ℕ) := [(58, 2450), (116, 2450), (174, 2450), (232, 2450)]
private lemma ksB_51m_big_sort : strictSorted (ksB_51m_big.map Prod.fst) = true := by decide
private lemma ksB_51m_big_ok : ksB_51m_big.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 6 * 2 ^ 5)) &&
    checkBmin2048 51 false kb.2 kb.1) = true := by decide

private def chk_51m_big (j : ℕ) : Bool := checkDRChunk 51 false mac_51m ksB_51m_big 16 5 (j * 2 ^ 5)
private lemma dr_51m_big_c_0 : allTree chk_51m_big 0 0 = true := by decide
private lemma dr_51m_big_c_1 : allTree chk_51m_big 0 1 = true := by decide
private lemma dr_51m_big_c_2 : allTree chk_51m_big 0 2 = true := by decide
private lemma dr_51m_big_c_3 : allTree chk_51m_big 0 3 = true := by decide
private lemma dr_51m_big_c_4 : allTree chk_51m_big 0 4 = true := by decide
private lemma dr_51m_big_c_5 : allTree chk_51m_big 0 5 = true := by decide
private lemma dr_51m_big_c_6 : allTree chk_51m_big 0 6 = true := by decide
private lemma dr_51m_big_c_7 : allTree chk_51m_big 0 7 = true := by decide
private lemma dr_51m_big_c_8 : allTree chk_51m_big 0 8 = true := by decide
private lemma dr_51m_big_c_9 : allTree chk_51m_big 0 9 = true := by decide
private lemma dr_51m_big_c_10 : allTree chk_51m_big 0 10 = true := by decide
private lemma dr_51m_big_c_11 : allTree chk_51m_big 0 11 = true := by decide
private lemma dr_51m_big_c_12 : allTree chk_51m_big 0 12 = true := by decide
private lemma dr_51m_big_c_13 : allTree chk_51m_big 0 13 = true := by decide
private lemma dr_51m_big_c_14 : allTree chk_51m_big 0 14 = true := by decide
private lemma dr_51m_big_c_15 : allTree chk_51m_big 0 15 = true := by decide
private lemma dr_51m_big_c_16 : allTree chk_51m_big 0 16 = true := by decide
private lemma dr_51m_big_c_17 : allTree chk_51m_big 0 17 = true := by decide
private lemma dr_51m_big_c_18 : allTree chk_51m_big 0 18 = true := by decide
private lemma dr_51m_big_c_19 : allTree chk_51m_big 0 19 = true := by decide
private lemma dr_51m_big_c_20 : allTree chk_51m_big 0 20 = true := by decide
private lemma dr_51m_big_c_21 : allTree chk_51m_big 0 21 = true := by decide
private lemma dr_51m_big_c_22 : allTree chk_51m_big 0 22 = true := by decide
private lemma dr_51m_big_c_23 : allTree chk_51m_big 0 23 = true := by decide
private lemma dr_51m_big_c_24 : allTree chk_51m_big 0 24 = true := by decide
private lemma dr_51m_big_c_25 : allTree chk_51m_big 0 25 = true := by decide
private lemma dr_51m_big_c_26 : allTree chk_51m_big 0 26 = true := by decide
private lemma dr_51m_big_c_27 : allTree chk_51m_big 0 27 = true := by decide
private lemma dr_51m_big_c_28 : allTree chk_51m_big 0 28 = true := by decide
private lemma dr_51m_big_c_29 : allTree chk_51m_big 0 29 = true := by decide
private lemma dr_51m_big_c_30 : allTree chk_51m_big 0 30 = true := by decide
private lemma dr_51m_big_c_31 : allTree chk_51m_big 0 31 = true := by decide
private lemma dr_51m_big_c_32 : allTree chk_51m_big 0 32 = true := by decide
private lemma dr_51m_big_c_33 : allTree chk_51m_big 0 33 = true := by decide
private lemma dr_51m_big_c_34 : allTree chk_51m_big 0 34 = true := by decide
private lemma dr_51m_big_c_35 : allTree chk_51m_big 0 35 = true := by decide
private lemma dr_51m_big_c_36 : allTree chk_51m_big 0 36 = true := by decide
private lemma dr_51m_big_c_37 : allTree chk_51m_big 0 37 = true := by decide
private lemma dr_51m_big_c_38 : allTree chk_51m_big 0 38 = true := by decide
private lemma dr_51m_big_emp_d0_39 : allTree chk_51m_big 0 39 = true := by decide
private lemma dr_51m_big_emp_d3_40 : allTree chk_51m_big 3 40 = true := by decide
private lemma dr_51m_big_emp_d4_48 : allTree chk_51m_big 4 48 = true := by decide
private lemma dr_51m_big_chunks_ok : allTree chk_51m_big 6 0 = true := by
  have n_d1_0 : allTree chk_51m_big 1 0 = true := allTree_succ_intro dr_51m_big_c_0 dr_51m_big_c_1
  have n_d1_2 : allTree chk_51m_big 1 2 = true := allTree_succ_intro dr_51m_big_c_2 dr_51m_big_c_3
  have n_d2_0 : allTree chk_51m_big 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_51m_big 1 4 = true := allTree_succ_intro dr_51m_big_c_4 dr_51m_big_c_5
  have n_d1_6 : allTree chk_51m_big 1 6 = true := allTree_succ_intro dr_51m_big_c_6 dr_51m_big_c_7
  have n_d2_4 : allTree chk_51m_big 2 4 = true := allTree_succ_intro n_d1_4 n_d1_6
  have n_d3_0 : allTree chk_51m_big 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  have n_d1_8 : allTree chk_51m_big 1 8 = true := allTree_succ_intro dr_51m_big_c_8 dr_51m_big_c_9
  have n_d1_10 : allTree chk_51m_big 1 10 = true := allTree_succ_intro dr_51m_big_c_10 dr_51m_big_c_11
  have n_d2_8 : allTree chk_51m_big 2 8 = true := allTree_succ_intro n_d1_8 n_d1_10
  have n_d1_12 : allTree chk_51m_big 1 12 = true := allTree_succ_intro dr_51m_big_c_12 dr_51m_big_c_13
  have n_d1_14 : allTree chk_51m_big 1 14 = true := allTree_succ_intro dr_51m_big_c_14 dr_51m_big_c_15
  have n_d2_12 : allTree chk_51m_big 2 12 = true := allTree_succ_intro n_d1_12 n_d1_14
  have n_d3_8 : allTree chk_51m_big 3 8 = true := allTree_succ_intro n_d2_8 n_d2_12
  have n_d4_0 : allTree chk_51m_big 4 0 = true := allTree_succ_intro n_d3_0 n_d3_8
  have n_d1_16 : allTree chk_51m_big 1 16 = true := allTree_succ_intro dr_51m_big_c_16 dr_51m_big_c_17
  have n_d1_18 : allTree chk_51m_big 1 18 = true := allTree_succ_intro dr_51m_big_c_18 dr_51m_big_c_19
  have n_d2_16 : allTree chk_51m_big 2 16 = true := allTree_succ_intro n_d1_16 n_d1_18
  have n_d1_20 : allTree chk_51m_big 1 20 = true := allTree_succ_intro dr_51m_big_c_20 dr_51m_big_c_21
  have n_d1_22 : allTree chk_51m_big 1 22 = true := allTree_succ_intro dr_51m_big_c_22 dr_51m_big_c_23
  have n_d2_20 : allTree chk_51m_big 2 20 = true := allTree_succ_intro n_d1_20 n_d1_22
  have n_d3_16 : allTree chk_51m_big 3 16 = true := allTree_succ_intro n_d2_16 n_d2_20
  have n_d1_24 : allTree chk_51m_big 1 24 = true := allTree_succ_intro dr_51m_big_c_24 dr_51m_big_c_25
  have n_d1_26 : allTree chk_51m_big 1 26 = true := allTree_succ_intro dr_51m_big_c_26 dr_51m_big_c_27
  have n_d2_24 : allTree chk_51m_big 2 24 = true := allTree_succ_intro n_d1_24 n_d1_26
  have n_d1_28 : allTree chk_51m_big 1 28 = true := allTree_succ_intro dr_51m_big_c_28 dr_51m_big_c_29
  have n_d1_30 : allTree chk_51m_big 1 30 = true := allTree_succ_intro dr_51m_big_c_30 dr_51m_big_c_31
  have n_d2_28 : allTree chk_51m_big 2 28 = true := allTree_succ_intro n_d1_28 n_d1_30
  have n_d3_24 : allTree chk_51m_big 3 24 = true := allTree_succ_intro n_d2_24 n_d2_28
  have n_d4_16 : allTree chk_51m_big 4 16 = true := allTree_succ_intro n_d3_16 n_d3_24
  have n_d5_0 : allTree chk_51m_big 5 0 = true := allTree_succ_intro n_d4_0 n_d4_16
  have n_d1_32 : allTree chk_51m_big 1 32 = true := allTree_succ_intro dr_51m_big_c_32 dr_51m_big_c_33
  have n_d1_34 : allTree chk_51m_big 1 34 = true := allTree_succ_intro dr_51m_big_c_34 dr_51m_big_c_35
  have n_d2_32 : allTree chk_51m_big 2 32 = true := allTree_succ_intro n_d1_32 n_d1_34
  have n_d1_36 : allTree chk_51m_big 1 36 = true := allTree_succ_intro dr_51m_big_c_36 dr_51m_big_c_37
  have n_d1_38 : allTree chk_51m_big 1 38 = true := allTree_succ_intro dr_51m_big_c_38 dr_51m_big_emp_d0_39
  have n_d2_36 : allTree chk_51m_big 2 36 = true := allTree_succ_intro n_d1_36 n_d1_38
  have n_d3_32 : allTree chk_51m_big 3 32 = true := allTree_succ_intro n_d2_32 n_d2_36
  have n_d4_32 : allTree chk_51m_big 4 32 = true := allTree_succ_intro n_d3_32 dr_51m_big_emp_d3_40
  have n_d5_32 : allTree chk_51m_big 5 32 = true := allTree_succ_intro n_d4_32 dr_51m_big_emp_d4_48
  have n_d6_0 : allTree chk_51m_big 6 0 = true := allTree_succ_intro n_d5_0 n_d5_32
  exact n_d6_0

private def ksB_51m_sm0 : List (ℕ × ℕ) := [(2, 1), (3, 5), (4, 1), (5, 1), (6, 5), (7, 1), (8, 1), (9, 5), (10, 1), (11, 1), (12, 5), (13, 1), (14, 1), (15, 5), (16, 1), (17, 2), (18, 5), (19, 1), (20, 2), (21, 5), (22, 1), (23, 2), (24, 5), (25, 1), (26, 2), (27, 5), (28, 1), (29, 2), (30, 5), (31, 2), (32, 2), (33, 5)]
private lemma ksB_51m_sm0_sort : strictSorted (ksB_51m_sm0.map Prod.fst) = true := by decide
private lemma ksB_51m_sm0_ok : ksB_51m_sm0.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 51 false kb.2 kb.1) = true := by decide

private def chk_51m_sm0 (j : ℕ) : Bool := checkDRChunk 51 false mac_51m ksB_51m_sm0 16 5 (j * 2 ^ 5)
private lemma dr_51m_sm0_ok : allTree chk_51m_sm0 0 0 = true := by decide

private def ksB_51m_sm1 : List (ℕ × ℕ) := [(34, 2), (35, 2), (36, 5), (37, 2), (38, 2), (39, 5), (40, 2), (41, 3), (42, 5), (43, 2), (44, 3), (45, 5), (46, 2), (47, 3), (48, 5), (49, 2), (50, 3), (51, 5), (52, 2), (53, 3), (54, 5), (55, 2), (56, 3), (57, 5), (59, 3), (60, 5), (61, 97), (62, 3), (63, 5), (64, 52), (65, 3), (66, 5)]
private lemma ksB_51m_sm1_sort : strictSorted (ksB_51m_sm1.map Prod.fst) = true := by decide
private lemma ksB_51m_sm1_ok : ksB_51m_sm1.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 1 * 2 ^ 5)) &&
    checkBmin2048 51 false kb.2 kb.1) = true := by decide

private def chk_51m_sm1 (j : ℕ) : Bool := checkDRChunk 51 false mac_51m ksB_51m_sm1 16 5 (j * 2 ^ 5)
private lemma dr_51m_sm1_c_0 : allTree chk_51m_sm1 0 0 = true := by decide
private lemma dr_51m_sm1_c_1 : allTree chk_51m_sm1 0 1 = true := by decide
private lemma dr_51m_sm1_chunks_ok : allTree chk_51m_sm1 1 0 = true := by
  have n_d1_0 : allTree chk_51m_sm1 1 0 = true := allTree_succ_intro dr_51m_sm1_c_0 dr_51m_sm1_c_1
  exact n_d1_0

private def ksB_51m_sm2 : List (ℕ × ℕ) := [(67, 37), (68, 3), (69, 5), (70, 29), (71, 3), (72, 5), (73, 24), (74, 3), (75, 5), (76, 21), (77, 3), (78, 5), (79, 19), (80, 3), (81, 5), (82, 17), (83, 3), (84, 5), (85, 16), (86, 3), (87, 5), (88, 15), (89, 3), (90, 5), (91, 14), (92, 4), (93, 5), (94, 13), (95, 4), (96, 5), (97, 13), (98, 4)]
private lemma ksB_51m_sm2_sort : strictSorted (ksB_51m_sm2.map Prod.fst) = true := by decide
private lemma ksB_51m_sm2_ok : ksB_51m_sm2.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 51 false kb.2 kb.1) = true := by decide

private def chk_51m_sm2 (j : ℕ) : Bool := checkDRChunk 51 false mac_51m ksB_51m_sm2 16 5 (j * 2 ^ 5)
private lemma dr_51m_sm2_ok : allTree chk_51m_sm2 0 0 = true := by decide

private def ksB_51m_sm3 : List (ℕ × ℕ) := [(99, 5), (100, 12), (101, 4), (102, 5), (103, 12), (104, 4), (105, 5), (106, 11), (107, 4), (108, 5), (109, 11), (110, 4), (111, 5), (112, 11), (113, 4), (114, 5), (115, 10), (117, 5), (118, 10), (119, 181), (120, 5), (121, 10), (122, 97), (123, 5), (124, 10), (125, 67), (126, 5), (127, 10), (128, 52), (129, 5), (130, 9), (131, 43)]
private lemma ksB_51m_sm3_sort : strictSorted (ksB_51m_sm3.map Prod.fst) = true := by decide
private lemma ksB_51m_sm3_ok : ksB_51m_sm3.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 51 false kb.2 kb.1) = true := by decide

private def chk_51m_sm3 (j : ℕ) : Bool := checkDRChunk 51 false mac_51m ksB_51m_sm3 16 5 (j * 2 ^ 5)
private lemma dr_51m_sm3_c_0 : allTree chk_51m_sm3 0 0 = true := by decide
private lemma dr_51m_sm3_c_1 : allTree chk_51m_sm3 0 1 = true := by decide
private lemma dr_51m_sm3_c_2 : allTree chk_51m_sm3 0 2 = true := by decide
private lemma dr_51m_sm3_emp_d0_3 : allTree chk_51m_sm3 0 3 = true := by decide
private lemma dr_51m_sm3_chunks_ok : allTree chk_51m_sm3 2 0 = true := by
  have n_d1_0 : allTree chk_51m_sm3 1 0 = true := allTree_succ_intro dr_51m_sm3_c_0 dr_51m_sm3_c_1
  have n_d1_2 : allTree chk_51m_sm3 1 2 = true := allTree_succ_intro dr_51m_sm3_c_2 dr_51m_sm3_emp_d0_3
  have n_d2_0 : allTree chk_51m_sm3 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0

private def ksB_51m_sm4 : List (ℕ × ℕ) := [(132, 5), (133, 9), (134, 37), (135, 5), (136, 9), (137, 32), (138, 5), (139, 9), (140, 29), (141, 5), (142, 9), (143, 26), (144, 5), (145, 9), (146, 24), (147, 5), (148, 9), (149, 23), (150, 5), (151, 8), (152, 21), (153, 5), (154, 8), (155, 20), (156, 5), (157, 8), (158, 19), (159, 5), (160, 8), (161, 18), (162, 5), (163, 8)]
private lemma ksB_51m_sm4_sort : strictSorted (ksB_51m_sm4.map Prod.fst) = true := by decide
private lemma ksB_51m_sm4_ok : ksB_51m_sm4.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 51 false kb.2 kb.1) = true := by decide

private def chk_51m_sm4 (j : ℕ) : Bool := checkDRChunk 51 false mac_51m ksB_51m_sm4 16 5 (j * 2 ^ 5)
private lemma dr_51m_sm4_ok : allTree chk_51m_sm4 0 0 = true := by decide

private def ksB_51m_sm5 : List (ℕ × ℕ) := [(164, 17), (165, 5), (166, 8), (167, 17), (168, 5), (169, 8), (170, 16), (171, 5), (172, 8), (173, 15), (175, 8), (176, 15), (177, 260), (178, 8), (179, 14), (180, 140), (181, 8), (182, 14), (183, 97), (184, 8), (185, 14), (186, 74), (187, 8), (188, 13), (189, 61), (190, 8), (191, 13), (192, 52), (193, 8), (194, 13), (195, 45), (196, 7)]
private lemma ksB_51m_sm5_sort : strictSorted (ksB_51m_sm5.map Prod.fst) = true := by decide
private lemma ksB_51m_sm5_ok : ksB_51m_sm5.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 51 false kb.2 kb.1) = true := by decide

private def chk_51m_sm5 (j : ℕ) : Bool := checkDRChunk 51 false mac_51m ksB_51m_sm5 16 5 (j * 2 ^ 5)
private lemma dr_51m_sm5_c_0 : allTree chk_51m_sm5 0 0 = true := by decide
private lemma dr_51m_sm5_c_1 : allTree chk_51m_sm5 0 1 = true := by decide
private lemma dr_51m_sm5_c_2 : allTree chk_51m_sm5 0 2 = true := by decide
private lemma dr_51m_sm5_c_3 : allTree chk_51m_sm5 0 3 = true := by decide
private lemma dr_51m_sm5_c_4 : allTree chk_51m_sm5 0 4 = true := by decide
private lemma dr_51m_sm5_emp_d0_5 : allTree chk_51m_sm5 0 5 = true := by decide
private lemma dr_51m_sm5_emp_d1_6 : allTree chk_51m_sm5 1 6 = true := by decide
private lemma dr_51m_sm5_chunks_ok : allTree chk_51m_sm5 3 0 = true := by
  have n_d1_0 : allTree chk_51m_sm5 1 0 = true := allTree_succ_intro dr_51m_sm5_c_0 dr_51m_sm5_c_1
  have n_d1_2 : allTree chk_51m_sm5 1 2 = true := allTree_succ_intro dr_51m_sm5_c_2 dr_51m_sm5_c_3
  have n_d2_0 : allTree chk_51m_sm5 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_51m_sm5 1 4 = true := allTree_succ_intro dr_51m_sm5_c_4 dr_51m_sm5_emp_d0_5
  have n_d2_4 : allTree chk_51m_sm5 2 4 = true := allTree_succ_intro n_d1_4 dr_51m_sm5_emp_d1_6
  have n_d3_0 : allTree chk_51m_sm5 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  exact n_d3_0

private def ksB_51m_sm6 : List (ℕ × ℕ) := [(197, 12), (198, 40), (199, 7), (200, 12), (201, 37), (202, 7), (203, 12), (204, 34), (205, 7), (206, 12), (207, 31), (208, 7), (209, 12), (210, 29), (211, 7), (212, 11), (213, 27), (214, 7), (215, 11), (216, 26), (217, 7), (218, 11), (219, 24), (220, 7), (221, 11), (222, 23), (223, 7), (224, 11), (225, 22), (226, 7), (227, 11), (228, 21)]
private lemma ksB_51m_sm6_sort : strictSorted (ksB_51m_sm6.map Prod.fst) = true := by decide
private lemma ksB_51m_sm6_ok : ksB_51m_sm6.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 51 false kb.2 kb.1) = true := by decide

private def chk_51m_sm6 (j : ℕ) : Bool := checkDRChunk 51 false mac_51m ksB_51m_sm6 16 5 (j * 2 ^ 5)
private lemma dr_51m_sm6_ok : allTree chk_51m_sm6 0 0 = true := by decide

private def ksB_51m_sm7 : List (ℕ × ℕ) := [(229, 7), (230, 10), (231, 20), (233, 10), (234, 20), (235, 334), (236, 10), (237, 19), (238, 181), (239, 10), (240, 18), (241, 126), (242, 10), (243, 18), (244, 97), (245, 10), (246, 17), (247, 79), (248, 10), (249, 17), (250, 67)]
private lemma ksB_51m_sm7_sort : strictSorted (ksB_51m_sm7.map Prod.fst) = true := by decide
private lemma ksB_51m_sm7_ok : ksB_51m_sm7.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 51 false kb.2 kb.1) = true := by decide

private def chk_51m_sm7 (j : ℕ) : Bool := checkDRChunk 51 false mac_51m ksB_51m_sm7 16 5 (j * 2 ^ 5)
private lemma dr_51m_sm7_c_0 : allTree chk_51m_sm7 0 0 = true := by decide
private lemma dr_51m_sm7_c_1 : allTree chk_51m_sm7 0 1 = true := by decide
private lemma dr_51m_sm7_c_2 : allTree chk_51m_sm7 0 2 = true := by decide
private lemma dr_51m_sm7_c_3 : allTree chk_51m_sm7 0 3 = true := by decide
private lemma dr_51m_sm7_c_4 : allTree chk_51m_sm7 0 4 = true := by decide
private lemma dr_51m_sm7_c_5 : allTree chk_51m_sm7 0 5 = true := by decide
private lemma dr_51m_sm7_emp_d1_6 : allTree chk_51m_sm7 1 6 = true := by decide
private lemma dr_51m_sm7_chunks_ok : allTree chk_51m_sm7 3 0 = true := by
  have n_d1_0 : allTree chk_51m_sm7 1 0 = true := allTree_succ_intro dr_51m_sm7_c_0 dr_51m_sm7_c_1
  have n_d1_2 : allTree chk_51m_sm7 1 2 = true := allTree_succ_intro dr_51m_sm7_c_2 dr_51m_sm7_c_3
  have n_d2_0 : allTree chk_51m_sm7 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_51m_sm7 1 4 = true := allTree_succ_intro dr_51m_sm7_c_4 dr_51m_sm7_c_5
  have n_d2_4 : allTree chk_51m_sm7 2 4 = true := allTree_succ_intro n_d1_4 dr_51m_sm7_emp_d1_6
  have n_d3_0 : allTree chk_51m_sm7 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  exact n_d3_0
private def cov_51m_fn : ℕ → Bool := checkKsCover 2 250 [ksB_51m_big, ksB_51m_sm0, ksB_51m_sm1, ksB_51m_sm2, ksB_51m_sm3, ksB_51m_sm4, ksB_51m_sm5, ksB_51m_sm6, ksB_51m_sm7]
private lemma cov_51m_c0 : allTree cov_51m_fn 6 0 = true := by decide
private lemma cov_51m_c1 : allTree cov_51m_fn 6 64 = true := by decide
private lemma cov_51m_c2 : allTree cov_51m_fn 6 128 = true := by decide
private lemma cov_51m_c3 : allTree cov_51m_fn 6 192 = true := by decide
private lemma cov_51m_c4 : allTree cov_51m_fn 6 256 = true := by decide
private lemma cov_51m_c5 : allTree cov_51m_fn 6 320 = true := by decide
private lemma cov_51m_c6 : allTree cov_51m_fn 6 384 = true := by decide
private lemma cov_51m_c7 : allTree cov_51m_fn 6 448 = true := by decide

private lemma cov_51m_ok : allTree cov_51m_fn 9 0 = true := by
  have g0 := allTree_succ_intro cov_51m_c0 cov_51m_c1
  have g1 := allTree_succ_intro cov_51m_c2 cov_51m_c3
  have g2 := allTree_succ_intro cov_51m_c4 cov_51m_c5
  have g3 := allTree_succ_intro cov_51m_c6 cov_51m_c7
  exact allTree_succ_intro (allTree_succ_intro g0 g1) (allTree_succ_intro g2 g3)


private lemma dr_51m_range_empty :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 51 (-1) k → False := by
  intro k hk_lo hk_hi c
  obtain ⟨L, hL_mem, ⟨k', B⟩, hkb_mem, hfst⟩ :=
    checkKsCover_mem (sublists := [ksB_51m_big, ksB_51m_sm0, ksB_51m_sm1, ksB_51m_sm2, ksB_51m_sm3, ksB_51m_sm4, ksB_51m_sm5, ksB_51m_sm6, ksB_51m_sm7]) cov_51m_ok hk_lo hk_hi (by omega)
  dsimp at hfst; subst hfst
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL_mem
  rcases hL_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkDRList_sound (a := 51) (k_hi := 250) (dOdd := 5) (dChunks := 6)
      (b := (-1)) (macT := mac_51m) (ksB := ksB_51m_big) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_51m check_mac_51m ksB_51m_big_sort ksB_51m_big_ok dr_51m_big_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 51) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := (-1)) (macT := mac_51m) (ksB := ksB_51m_sm0) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_51m check_mac_51m ksB_51m_sm0_sort ksB_51m_sm0_ok dr_51m_sm0_ok hkb_mem c
  · exact checkDRList_sound (a := 51) (k_hi := 250) (dOdd := 5) (dChunks := 1)
      (b := (-1)) (macT := mac_51m) (ksB := ksB_51m_sm1) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_51m check_mac_51m ksB_51m_sm1_sort ksB_51m_sm1_ok dr_51m_sm1_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 51) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := (-1)) (macT := mac_51m) (ksB := ksB_51m_sm2) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_51m check_mac_51m ksB_51m_sm2_sort ksB_51m_sm2_ok dr_51m_sm2_ok hkb_mem c
  · exact checkDRList_sound (a := 51) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := (-1)) (macT := mac_51m) (ksB := ksB_51m_sm3) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_51m check_mac_51m ksB_51m_sm3_sort ksB_51m_sm3_ok dr_51m_sm3_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 51) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := (-1)) (macT := mac_51m) (ksB := ksB_51m_sm4) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_51m check_mac_51m ksB_51m_sm4_sort ksB_51m_sm4_ok dr_51m_sm4_ok hkb_mem c
  · exact checkDRList_sound (a := 51) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := (-1)) (macT := mac_51m) (ksB := ksB_51m_sm5) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_51m check_mac_51m ksB_51m_sm5_sort ksB_51m_sm5_ok dr_51m_sm5_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 51) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := (-1)) (macT := mac_51m) (ksB := ksB_51m_sm6) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_51m check_mac_51m ksB_51m_sm6_sort ksB_51m_sm6_ok dr_51m_sm6_ok hkb_mem c
  · exact checkDRList_sound (a := 51) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := (-1)) (macT := mac_51m) (ksB := ksB_51m_sm7) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_51m check_mac_51m ksB_51m_sm7_sort ksB_51m_sm7_ok dr_51m_sm7_chunks_ok hkb_mem c

private def mac_53p (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) ((2, 44944, 179)) ((3, 297754, 3525))) (cond (Nat.ble r 6) ((7, 2349422279674, 46067103523)) ((4, 15780962, 432765)))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) ((3, 1191016, 41963)) ((3, 595508, 25639))) (cond (Nat.ble r 14) ((5, 836390986, 42537045)) ((4, 31561924, 1851847))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) ((2, 11236, 747)) ((2, 11236, 835))) (cond (Nat.ble r 22) ((4, 63123848, 5182963)) ((3, 297754, 26775)))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) ((3, 2382032, 232803)) ((2, 5618, 593))) (cond (Nat.ble r 30) ((3, 1191016, 135011)) ((2, 22472, 2723)))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) ((5, 836390986, 107880361)) ((2, 5618, 769))) (cond (Nat.ble r 38) ((6, 44328722258, 6410280915)) ((6, 44328722258, 6756727181)))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) ((2, 89888, 14403)) ((3, 1191016, 200155))) (cond (Nat.ble r 46) ((3, 2382032, 418899)) ((3, 595508, 109379))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) ((3, 297754, 57015)) ((3, 297754, 59347))) (cond (Nat.ble r 54) ((4, 15780962, 3268361)) ((4, 31561924, 6783391)))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) ((5, 1672781972, 372583667)) ((4, 15780962, 3638371))) (cond (Nat.ble r 62) ((2, 179776, 42851)) ((2, 5618, 1383))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) ((4, 15780962, 4008099)) ((2, 5618, 1471))) (cond (Nat.ble r 70) ((6, 44328722258, 11951371197)) ((4, 31561924, 8756011)))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) ((5, 836390986, 238566277)) ((2, 44944, 13171))) (cond (Nat.ble r 78) ((5, 1672781972, 503269583)) ((3, 1191016, 367635))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) ((1, 6784, 2147)) ((1, 848, 275))) (cond (Nat.ble r 86) ((6, 44328722258, 14721916345)) ((3, 595508, 202427)))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) ((5, 836390986, 290840707)) ((2, 11236, 3995))) (cond (Nat.ble r 94) ((5, 836390986, 303909235)) ((4, 15780962, 5857481)))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) ((4, 15780962, 5980719)) ((1, 106, 41))) (cond (Nat.ble r 102) ((5, 836390986, 330046443)) ((5, 836390986, 336583165)))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) ((4, 15780962, 6473871)) ((5, 836390986, 349656609))) (cond (Nat.ble r 110) ((5, 836390986, 356183665)) ((2, 44944, 19491))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) ((3, 595508, 262907)) ((3, 595508, 267571))) (cond (Nat.ble r 118) ((4, 31561924, 14427203)) ((3, 1191016, 553731)))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) ((4, 63123848, 29840723)) ((3, 297754, 143087))) (cond (Nat.ble r 126) ((4, 15780962, 7706757)) ((2, 11236, 5575)))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) ((3, 297754, 150063)) ((2, 11236, 5751))) (cond (Nat.ble r 134) ((6, 88657444516, 46067103523)) ((3, 2382032, 1256339)))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) ((4, 15780962, 8446491)) ((4, 15780962, 8569915))) (cond (Nat.ble r 142) ((4, 63123848, 34772267)) ((5, 836390986, 467269439))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) ((3, 297754, 168673)) ((3, 297754, 171005))) (cond (Nat.ble r 150) ((5, 836390986, 486869753)) ((2, 89888, 53027)))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) ((4, 15780962, 9432801)) ((1, 1696, 1027))) (cond (Nat.ble r 158) ((4, 15780962, 9679377)) ((3, 297754, 184957)))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) ((4, 31561924, 19851919)) ((1, 212, 135))) (cond (Nat.ble r 166) ((5, 1672781972, 1078288379)) ((5, 1672781972, 1091361823)))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) ((3, 297754, 196587)) ((4, 15780962, 10542535))) (cond (Nat.ble r 174) ((4, 15780962, 10665687)) ((4, 15780962, 10789025))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) ((2, 22472, 15539)) ((2, 22472, 15715))) (cond (Nat.ble r 182) ((3, 4764064, 3368707)) ((5, 836390986, 597955355)))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) ((6, 44328722258, 32037828305)) ((3, 595508, 435051))) (cond (Nat.ble r 190) ((3, 297754, 219849)) ((1, 3392, 2531))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) ((3, 595508, 449003)) ((1, 424, 323))) (cond (Nat.ble r 198) ((5, 3345563944, 2574772251)) ((5, 836390986, 650229785)))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) ((4, 31561924, 24783463)) ((3, 297754, 236135))) (cond (Nat.ble r 206) ((6, 44328722258, 35501005079)) ((4, 15780962, 12761645))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) ((2, 5618, 4587)) ((2, 5618, 4631))) (cond (Nat.ble r 214) ((5, 1672781972, 1391934999)) ((4, 15780962, 13254797)))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) ((4, 31561924, 26756083)) ((3, 297754, 254745))) (cond (Nat.ble r 222) ((4, 31561924, 27249235)) ((3, 595508, 518791)))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) ((3, 1191016, 1046883)) ((0, 256, 227))) (cond (Nat.ble r 230) ((4, 126247696, 112942179)) ((4, 63123848, 56964427)))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) ((3, 595508, 542051)) ((4, 31561924, 28975551))) (cond (Nat.ble r 238) ((4, 31561924, 29221855)) ((3, 297754, 278005))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) ((4, 15780962, 14857517)) ((4, 15780962, 14981113))) (cond (Nat.ble r 246) ((5, 836390986, 800516373)) ((4, 15780962, 15227417)))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) ((5, 836390986, 813585073)) ((2, 22472, 22035))) (cond (Nat.ble r 254) ((3, 595508, 588575)) ((3, 297754, 296615))))))))
private lemma check_mac_53p : checkMacTable 53 true mac_53p = true := by decide
private lemma hpow_53p : fastPowR 53 10 250 < (((2 ^ 256) ^ 2) ^ 2) ^ 2 := by decide


private def ksB_53p_big : List (ℕ × ℕ) := [(136, 1314)]
private lemma ksB_53p_big_sort : strictSorted (ksB_53p_big.map Prod.fst) = true := by decide
private lemma ksB_53p_big_ok : ksB_53p_big.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 5 * 2 ^ 5)) &&
    checkBmin2048 53 true kb.2 kb.1) = true := by decide

private def chk_53p_big (j : ℕ) : Bool := checkDRChunk 53 true mac_53p ksB_53p_big 16 5 (j * 2 ^ 5)
private lemma dr_53p_big_c_0 : allTree chk_53p_big 0 0 = true := by decide
private lemma dr_53p_big_c_1 : allTree chk_53p_big 0 1 = true := by decide
private lemma dr_53p_big_c_2 : allTree chk_53p_big 0 2 = true := by decide
private lemma dr_53p_big_c_3 : allTree chk_53p_big 0 3 = true := by decide
private lemma dr_53p_big_c_4 : allTree chk_53p_big 0 4 = true := by decide
private lemma dr_53p_big_c_5 : allTree chk_53p_big 0 5 = true := by decide
private lemma dr_53p_big_c_6 : allTree chk_53p_big 0 6 = true := by decide
private lemma dr_53p_big_c_7 : allTree chk_53p_big 0 7 = true := by decide
private lemma dr_53p_big_c_8 : allTree chk_53p_big 0 8 = true := by decide
private lemma dr_53p_big_c_9 : allTree chk_53p_big 0 9 = true := by decide
private lemma dr_53p_big_c_10 : allTree chk_53p_big 0 10 = true := by decide
private lemma dr_53p_big_c_11 : allTree chk_53p_big 0 11 = true := by decide
private lemma dr_53p_big_c_12 : allTree chk_53p_big 0 12 = true := by decide
private lemma dr_53p_big_c_13 : allTree chk_53p_big 0 13 = true := by decide
private lemma dr_53p_big_c_14 : allTree chk_53p_big 0 14 = true := by decide
private lemma dr_53p_big_c_15 : allTree chk_53p_big 0 15 = true := by decide
private lemma dr_53p_big_c_16 : allTree chk_53p_big 0 16 = true := by decide
private lemma dr_53p_big_c_17 : allTree chk_53p_big 0 17 = true := by decide
private lemma dr_53p_big_c_18 : allTree chk_53p_big 0 18 = true := by decide
private lemma dr_53p_big_c_19 : allTree chk_53p_big 0 19 = true := by decide
private lemma dr_53p_big_c_20 : allTree chk_53p_big 0 20 = true := by decide
private lemma dr_53p_big_emp_d0_21 : allTree chk_53p_big 0 21 = true := by decide
private lemma dr_53p_big_emp_d1_22 : allTree chk_53p_big 1 22 = true := by decide
private lemma dr_53p_big_emp_d3_24 : allTree chk_53p_big 3 24 = true := by decide
private lemma dr_53p_big_chunks_ok : allTree chk_53p_big 5 0 = true := by
  have n_d1_0 : allTree chk_53p_big 1 0 = true := allTree_succ_intro dr_53p_big_c_0 dr_53p_big_c_1
  have n_d1_2 : allTree chk_53p_big 1 2 = true := allTree_succ_intro dr_53p_big_c_2 dr_53p_big_c_3
  have n_d2_0 : allTree chk_53p_big 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_53p_big 1 4 = true := allTree_succ_intro dr_53p_big_c_4 dr_53p_big_c_5
  have n_d1_6 : allTree chk_53p_big 1 6 = true := allTree_succ_intro dr_53p_big_c_6 dr_53p_big_c_7
  have n_d2_4 : allTree chk_53p_big 2 4 = true := allTree_succ_intro n_d1_4 n_d1_6
  have n_d3_0 : allTree chk_53p_big 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  have n_d1_8 : allTree chk_53p_big 1 8 = true := allTree_succ_intro dr_53p_big_c_8 dr_53p_big_c_9
  have n_d1_10 : allTree chk_53p_big 1 10 = true := allTree_succ_intro dr_53p_big_c_10 dr_53p_big_c_11
  have n_d2_8 : allTree chk_53p_big 2 8 = true := allTree_succ_intro n_d1_8 n_d1_10
  have n_d1_12 : allTree chk_53p_big 1 12 = true := allTree_succ_intro dr_53p_big_c_12 dr_53p_big_c_13
  have n_d1_14 : allTree chk_53p_big 1 14 = true := allTree_succ_intro dr_53p_big_c_14 dr_53p_big_c_15
  have n_d2_12 : allTree chk_53p_big 2 12 = true := allTree_succ_intro n_d1_12 n_d1_14
  have n_d3_8 : allTree chk_53p_big 3 8 = true := allTree_succ_intro n_d2_8 n_d2_12
  have n_d4_0 : allTree chk_53p_big 4 0 = true := allTree_succ_intro n_d3_0 n_d3_8
  have n_d1_16 : allTree chk_53p_big 1 16 = true := allTree_succ_intro dr_53p_big_c_16 dr_53p_big_c_17
  have n_d1_18 : allTree chk_53p_big 1 18 = true := allTree_succ_intro dr_53p_big_c_18 dr_53p_big_c_19
  have n_d2_16 : allTree chk_53p_big 2 16 = true := allTree_succ_intro n_d1_16 n_d1_18
  have n_d1_20 : allTree chk_53p_big 1 20 = true := allTree_succ_intro dr_53p_big_c_20 dr_53p_big_emp_d0_21
  have n_d2_20 : allTree chk_53p_big 2 20 = true := allTree_succ_intro n_d1_20 dr_53p_big_emp_d1_22
  have n_d3_16 : allTree chk_53p_big 3 16 = true := allTree_succ_intro n_d2_16 n_d2_20
  have n_d4_16 : allTree chk_53p_big 4 16 = true := allTree_succ_intro n_d3_16 dr_53p_big_emp_d3_24
  have n_d5_0 : allTree chk_53p_big 5 0 = true := allTree_succ_intro n_d4_0 n_d4_16
  exact n_d5_0

private def ksB_53p_sm0 : List (ℕ × ℕ) := [(2, 1), (3, 1), (4, 2), (5, 1), (6, 1), (7, 1), (8, 2), (9, 1), (10, 1), (11, 1), (12, 2), (13, 1), (14, 1), (15, 6), (16, 2), (17, 1), (18, 1), (19, 4), (20, 2), (21, 1), (22, 1), (23, 3), (24, 2), (25, 1), (26, 10), (27, 3), (28, 2), (29, 1), (30, 6), (31, 2), (32, 2), (33, 1)]
private lemma ksB_53p_sm0_sort : strictSorted (ksB_53p_sm0.map Prod.fst) = true := by decide
private lemma ksB_53p_sm0_ok : ksB_53p_sm0.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 53 true kb.2 kb.1) = true := by decide

private def chk_53p_sm0 (j : ℕ) : Bool := checkDRChunk 53 true mac_53p ksB_53p_sm0 16 5 (j * 2 ^ 5)
private lemma dr_53p_sm0_ok : allTree chk_53p_sm0 0 0 = true := by decide

private def ksB_53p_sm1 : List (ℕ × ℕ) := [(34, 4), (35, 2), (36, 2), (37, 16), (38, 4), (39, 2), (40, 2), (41, 8), (42, 3), (43, 2), (44, 2), (45, 6), (46, 3), (47, 2), (48, 22), (49, 5), (50, 3), (51, 2), (52, 10), (53, 4), (54, 3), (55, 2), (56, 7), (57, 4), (58, 3), (59, 31), (60, 6), (61, 3), (62, 2), (63, 13), (64, 5), (65, 3)]
private lemma ksB_53p_sm1_sort : strictSorted (ksB_53p_sm1.map Prod.fst) = true := by decide
private lemma ksB_53p_sm1_ok : ksB_53p_sm1.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 53 true kb.2 kb.1) = true := by decide

private def chk_53p_sm1 (j : ℕ) : Bool := checkDRChunk 53 true mac_53p ksB_53p_sm1 16 5 (j * 2 ^ 5)
private lemma dr_53p_sm1_ok : allTree chk_53p_sm1 0 0 = true := by decide

private def ksB_53p_sm2 : List (ℕ × ℕ) := [(66, 2), (67, 8), (68, 4), (69, 3), (70, 42), (71, 7), (72, 4), (73, 3), (74, 16), (75, 6), (76, 4), (77, 3), (78, 10), (79, 5), (80, 3), (81, 58), (82, 8), (83, 4), (84, 3), (85, 19), (86, 6), (87, 4), (88, 3), (89, 12), (90, 6), (91, 4), (92, 80), (93, 9), (94, 5), (95, 4), (96, 22), (97, 7)]
private lemma ksB_53p_sm2_sort : strictSorted (ksB_53p_sm2.map Prod.fst) = true := by decide
private lemma ksB_53p_sm2_ok : ksB_53p_sm2.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 1 * 2 ^ 5)) &&
    checkBmin2048 53 true kb.2 kb.1) = true := by decide

private def chk_53p_sm2 (j : ℕ) : Bool := checkDRChunk 53 true mac_53p ksB_53p_sm2 16 5 (j * 2 ^ 5)
private lemma dr_53p_sm2_c_0 : allTree chk_53p_sm2 0 0 = true := by decide
private lemma dr_53p_sm2_c_1 : allTree chk_53p_sm2 0 1 = true := by decide
private lemma dr_53p_sm2_chunks_ok : allTree chk_53p_sm2 1 0 = true := by
  have n_d1_0 : allTree chk_53p_sm2 1 0 = true := allTree_succ_intro dr_53p_sm2_c_0 dr_53p_sm2_c_1
  exact n_d1_0

private def ksB_53p_sm3 : List (ℕ × ℕ) := [(98, 5), (99, 3), (100, 14), (101, 6), (102, 4), (103, 116), (104, 10), (105, 6), (106, 4), (107, 26), (108, 8), (109, 5), (110, 4), (111, 16), (112, 7), (113, 5), (114, 182), (115, 11), (116, 6), (117, 4), (118, 31), (119, 9), (120, 6), (121, 4), (122, 18), (123, 8), (124, 5), (125, 343), (126, 13), (127, 7), (128, 5), (129, 36)]
private lemma ksB_53p_sm3_sort : strictSorted (ksB_53p_sm3.map Prod.fst) = true := by decide
private lemma ksB_53p_sm3_ok : ksB_53p_sm3.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 53 true kb.2 kb.1) = true := by decide

private def chk_53p_sm3 (j : ℕ) : Bool := checkDRChunk 53 true mac_53p ksB_53p_sm3 16 5 (j * 2 ^ 5)
private lemma dr_53p_sm3_c_0 : allTree chk_53p_sm3 0 0 = true := by decide
private lemma dr_53p_sm3_c_1 : allTree chk_53p_sm3 0 1 = true := by decide
private lemma dr_53p_sm3_c_2 : allTree chk_53p_sm3 0 2 = true := by decide
private lemma dr_53p_sm3_c_3 : allTree chk_53p_sm3 0 3 = true := by decide
private lemma dr_53p_sm3_c_4 : allTree chk_53p_sm3 0 4 = true := by decide
private lemma dr_53p_sm3_c_5 : allTree chk_53p_sm3 0 5 = true := by decide
private lemma dr_53p_sm3_emp_d1_6 : allTree chk_53p_sm3 1 6 = true := by decide
private lemma dr_53p_sm3_chunks_ok : allTree chk_53p_sm3 3 0 = true := by
  have n_d1_0 : allTree chk_53p_sm3 1 0 = true := allTree_succ_intro dr_53p_sm3_c_0 dr_53p_sm3_c_1
  have n_d1_2 : allTree chk_53p_sm3 1 2 = true := allTree_succ_intro dr_53p_sm3_c_2 dr_53p_sm3_c_3
  have n_d2_0 : allTree chk_53p_sm3 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_53p_sm3 1 4 = true := allTree_succ_intro dr_53p_sm3_c_4 dr_53p_sm3_c_5
  have n_d2_4 : allTree chk_53p_sm3 2 4 = true := allTree_succ_intro n_d1_4 dr_53p_sm3_emp_d1_6
  have n_d3_0 : allTree chk_53p_sm3 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  exact n_d3_0

private def ksB_53p_sm4 : List (ℕ × ℕ) := [(130, 10), (131, 6), (132, 4), (133, 20), (134, 8), (135, 6), (137, 14), (138, 7), (139, 5), (140, 42), (141, 11), (142, 7), (143, 5), (144, 22), (145, 9), (146, 6), (147, 5), (148, 16), (149, 8), (150, 6), (151, 49), (152, 12), (153, 7), (154, 5), (155, 25), (156, 10), (157, 6), (158, 5), (159, 17), (160, 9), (161, 6), (162, 58)]
private lemma ksB_53p_sm4_sort : strictSorted (ksB_53p_sm4.map Prod.fst) = true := by decide
private lemma ksB_53p_sm4_ok : ksB_53p_sm4.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 53 true kb.2 kb.1) = true := by decide

private def chk_53p_sm4 (j : ℕ) : Bool := checkDRChunk 53 true mac_53p ksB_53p_sm4 16 5 (j * 2 ^ 5)
private lemma dr_53p_sm4_ok : allTree chk_53p_sm4 0 0 = true := by decide

private def ksB_53p_sm5 : List (ℕ × ℕ) := [(163, 13), (164, 8), (165, 6), (166, 28), (167, 11), (168, 7), (169, 5), (170, 19), (171, 9), (172, 6), (173, 68), (174, 14), (175, 8), (176, 6), (177, 31), (178, 12), (179, 7), (180, 6), (181, 20), (182, 10), (183, 7), (184, 80), (185, 16), (186, 9), (187, 6), (188, 34), (189, 13), (190, 8), (191, 6), (192, 22), (193, 11), (194, 7)]
private lemma ksB_53p_sm5_sort : strictSorted (ksB_53p_sm5.map Prod.fst) = true := by decide
private lemma ksB_53p_sm5_ok : ksB_53p_sm5.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 1 * 2 ^ 5)) &&
    checkBmin2048 53 true kb.2 kb.1) = true := by decide

private def chk_53p_sm5 (j : ℕ) : Bool := checkDRChunk 53 true mac_53p ksB_53p_sm5 16 5 (j * 2 ^ 5)
private lemma dr_53p_sm5_c_0 : allTree chk_53p_sm5 0 0 = true := by decide
private lemma dr_53p_sm5_c_1 : allTree chk_53p_sm5 0 1 = true := by decide
private lemma dr_53p_sm5_chunks_ok : allTree chk_53p_sm5 1 0 = true := by
  have n_d1_0 : allTree chk_53p_sm5 1 0 = true := allTree_succ_intro dr_53p_sm5_c_0 dr_53p_sm5_c_1
  exact n_d1_0

private def ksB_53p_sm6 : List (ℕ × ℕ) := [(195, 96), (196, 17), (197, 9), (198, 7), (199, 38), (200, 14), (201, 8), (202, 6), (203, 24), (204, 12), (205, 8), (206, 116), (207, 18), (208, 10), (209, 7), (210, 42), (211, 15), (212, 9), (213, 7), (214, 26), (215, 12), (216, 8), (217, 144), (218, 19), (219, 11), (220, 7), (221, 47), (222, 16), (223, 10), (224, 7), (225, 29), (226, 13)]
private lemma ksB_53p_sm6_sort : strictSorted (ksB_53p_sm6.map Prod.fst) = true := by decide
private lemma ksB_53p_sm6_ok : ksB_53p_sm6.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 53 true kb.2 kb.1) = true := by decide

private def chk_53p_sm6 (j : ℕ) : Bool := checkDRChunk 53 true mac_53p ksB_53p_sm6 16 5 (j * 2 ^ 5)
private lemma dr_53p_sm6_c_0 : allTree chk_53p_sm6 0 0 = true := by decide
private lemma dr_53p_sm6_c_1 : allTree chk_53p_sm6 0 1 = true := by decide
private lemma dr_53p_sm6_c_2 : allTree chk_53p_sm6 0 2 = true := by decide
private lemma dr_53p_sm6_emp_d0_3 : allTree chk_53p_sm6 0 3 = true := by decide
private lemma dr_53p_sm6_chunks_ok : allTree chk_53p_sm6 2 0 = true := by
  have n_d1_0 : allTree chk_53p_sm6 1 0 = true := allTree_succ_intro dr_53p_sm6_c_0 dr_53p_sm6_c_1
  have n_d1_2 : allTree chk_53p_sm6 1 2 = true := allTree_succ_intro dr_53p_sm6_c_2 dr_53p_sm6_emp_d0_3
  have n_d2_0 : allTree chk_53p_sm6 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0

private def ksB_53p_sm7 : List (ℕ × ℕ) := [(227, 9), (228, 182), (229, 21), (230, 11), (231, 8), (232, 52), (233, 17), (234, 10), (235, 7), (236, 31), (237, 14), (238, 9), (239, 241), (240, 22), (241, 12), (242, 8), (243, 58), (244, 18), (245, 11), (246, 8), (247, 34), (248, 15), (249, 10), (250, 343)]
private lemma ksB_53p_sm7_sort : strictSorted (ksB_53p_sm7.map Prod.fst) = true := by decide
private lemma ksB_53p_sm7_ok : ksB_53p_sm7.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 53 true kb.2 kb.1) = true := by decide

private def chk_53p_sm7 (j : ℕ) : Bool := checkDRChunk 53 true mac_53p ksB_53p_sm7 16 5 (j * 2 ^ 5)
private lemma dr_53p_sm7_c_0 : allTree chk_53p_sm7 0 0 = true := by decide
private lemma dr_53p_sm7_c_1 : allTree chk_53p_sm7 0 1 = true := by decide
private lemma dr_53p_sm7_c_2 : allTree chk_53p_sm7 0 2 = true := by decide
private lemma dr_53p_sm7_c_3 : allTree chk_53p_sm7 0 3 = true := by decide
private lemma dr_53p_sm7_c_4 : allTree chk_53p_sm7 0 4 = true := by decide
private lemma dr_53p_sm7_c_5 : allTree chk_53p_sm7 0 5 = true := by decide
private lemma dr_53p_sm7_emp_d1_6 : allTree chk_53p_sm7 1 6 = true := by decide
private lemma dr_53p_sm7_chunks_ok : allTree chk_53p_sm7 3 0 = true := by
  have n_d1_0 : allTree chk_53p_sm7 1 0 = true := allTree_succ_intro dr_53p_sm7_c_0 dr_53p_sm7_c_1
  have n_d1_2 : allTree chk_53p_sm7 1 2 = true := allTree_succ_intro dr_53p_sm7_c_2 dr_53p_sm7_c_3
  have n_d2_0 : allTree chk_53p_sm7 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_53p_sm7 1 4 = true := allTree_succ_intro dr_53p_sm7_c_4 dr_53p_sm7_c_5
  have n_d2_4 : allTree chk_53p_sm7 2 4 = true := allTree_succ_intro n_d1_4 dr_53p_sm7_emp_d1_6
  have n_d3_0 : allTree chk_53p_sm7 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  exact n_d3_0
private def cov_53p_fn : ℕ → Bool := checkKsCover 2 250 [ksB_53p_big, ksB_53p_sm0, ksB_53p_sm1, ksB_53p_sm2, ksB_53p_sm3, ksB_53p_sm4, ksB_53p_sm5, ksB_53p_sm6, ksB_53p_sm7]
private lemma cov_53p_c0 : allTree cov_53p_fn 6 0 = true := by decide
private lemma cov_53p_c1 : allTree cov_53p_fn 6 64 = true := by decide
private lemma cov_53p_c2 : allTree cov_53p_fn 6 128 = true := by decide
private lemma cov_53p_c3 : allTree cov_53p_fn 6 192 = true := by decide
private lemma cov_53p_c4 : allTree cov_53p_fn 6 256 = true := by decide
private lemma cov_53p_c5 : allTree cov_53p_fn 6 320 = true := by decide
private lemma cov_53p_c6 : allTree cov_53p_fn 6 384 = true := by decide
private lemma cov_53p_c7 : allTree cov_53p_fn 6 448 = true := by decide

private lemma cov_53p_ok : allTree cov_53p_fn 9 0 = true := by
  have g0 := allTree_succ_intro cov_53p_c0 cov_53p_c1
  have g1 := allTree_succ_intro cov_53p_c2 cov_53p_c3
  have g2 := allTree_succ_intro cov_53p_c4 cov_53p_c5
  have g3 := allTree_succ_intro cov_53p_c6 cov_53p_c7
  exact allTree_succ_intro (allTree_succ_intro g0 g1) (allTree_succ_intro g2 g3)


private lemma dr_53p_range_empty :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 53 1 k → False := by
  intro k hk_lo hk_hi c
  obtain ⟨L, hL_mem, ⟨k', B⟩, hkb_mem, hfst⟩ :=
    checkKsCover_mem (sublists := [ksB_53p_big, ksB_53p_sm0, ksB_53p_sm1, ksB_53p_sm2, ksB_53p_sm3, ksB_53p_sm4, ksB_53p_sm5, ksB_53p_sm6, ksB_53p_sm7]) cov_53p_ok hk_lo hk_hi (by omega)
  dsimp at hfst; subst hfst
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL_mem
  rcases hL_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkDRList_sound (a := 53) (k_hi := 250) (dOdd := 5) (dChunks := 5)
      (b := 1) (macT := mac_53p) (ksB := ksB_53p_big) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_53p check_mac_53p ksB_53p_big_sort ksB_53p_big_ok dr_53p_big_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 53) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := 1) (macT := mac_53p) (ksB := ksB_53p_sm0) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_53p check_mac_53p ksB_53p_sm0_sort ksB_53p_sm0_ok dr_53p_sm0_ok hkb_mem c
  · exact checkDRList_sound (a := 53) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := 1) (macT := mac_53p) (ksB := ksB_53p_sm1) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_53p check_mac_53p ksB_53p_sm1_sort ksB_53p_sm1_ok dr_53p_sm1_ok hkb_mem c
  · exact checkDRList_sound (a := 53) (k_hi := 250) (dOdd := 5) (dChunks := 1)
      (b := 1) (macT := mac_53p) (ksB := ksB_53p_sm2) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_53p check_mac_53p ksB_53p_sm2_sort ksB_53p_sm2_ok dr_53p_sm2_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 53) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := 1) (macT := mac_53p) (ksB := ksB_53p_sm3) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_53p check_mac_53p ksB_53p_sm3_sort ksB_53p_sm3_ok dr_53p_sm3_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 53) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := 1) (macT := mac_53p) (ksB := ksB_53p_sm4) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_53p check_mac_53p ksB_53p_sm4_sort ksB_53p_sm4_ok dr_53p_sm4_ok hkb_mem c
  · exact checkDRList_sound (a := 53) (k_hi := 250) (dOdd := 5) (dChunks := 1)
      (b := 1) (macT := mac_53p) (ksB := ksB_53p_sm5) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_53p check_mac_53p ksB_53p_sm5_sort ksB_53p_sm5_ok dr_53p_sm5_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 53) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := 1) (macT := mac_53p) (ksB := ksB_53p_sm6) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_53p check_mac_53p ksB_53p_sm6_sort ksB_53p_sm6_ok dr_53p_sm6_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 53) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := 1) (macT := mac_53p) (ksB := ksB_53p_sm7) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_53p check_mac_53p ksB_53p_sm7_sort ksB_53p_sm7_ok dr_53p_sm7_chunks_ok hkb_mem c

private def mac_53m (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) ((3, 297754, 1139)) ((3, 595508, 6933))) (cond (Nat.ble r 6) ((2, 22472, 437)) ((5, 836390986, 22805913)))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) ((4, 15780962, 553545)) ((5, 836390986, 35874613))) (cond (Nat.ble r 14) ((4, 15780962, 799849)) ((4, 15780962, 923445))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) ((3, 297754, 19749)) ((4, 31561924, 2340069))) (cond (Nat.ble r 22) ((4, 31561924, 2586373)) ((3, 595508, 53457)))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) ((4, 63123848, 6159421)) ((4, 126247696, 13305517))) (cond (Nat.ble r 30) ((0, 256, 29)) ((3, 1191016, 144133)))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) ((3, 595508, 76717)) ((4, 31561924, 4312689))) (cond (Nat.ble r 38) ((3, 297754, 43009)) ((4, 31561924, 4805841)))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) ((4, 15780962, 2526165)) ((5, 1672781972, 280846973))) (cond (Nat.ble r 46) ((2, 5618, 987)) ((2, 5618, 1031))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) ((4, 15780962, 3019317)) ((6, 44328722258, 8827717179))) (cond (Nat.ble r 54) ((3, 297754, 61619)) ((4, 31561924, 6778461)))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) ((5, 836390986, 186161201)) ((5, 3345563944, 770791693))) (cond (Nat.ble r 62) ((1, 424, 101)) ((3, 595508, 146505))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) ((1, 3392, 861)) ((3, 297754, 77905))) (cond (Nat.ble r 70) ((3, 595508, 160457)) ((6, 44328722258, 12290893953)))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) ((5, 836390986, 238435631)) ((3, 4764064, 1395357))) (cond (Nat.ble r 78) ((2, 22472, 6757)) ((2, 22472, 6933))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) ((4, 15780962, 4991937)) ((4, 15780962, 5115275))) (cond (Nat.ble r 86) ((4, 15780962, 5238427)) ((3, 297754, 101167)))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) ((5, 1672781972, 581420149)) ((5, 1672781972, 594493593))) (cond (Nat.ble r 94) ((1, 212, 77)) ((4, 31561924, 11710005)))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) ((3, 297754, 112797)) ((4, 15780962, 6101585))) (cond (Nat.ble r 102) ((1, 1696, 669)) ((4, 15780962, 6348161)))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) ((2, 89888, 36861)) ((5, 836390986, 349521233))) (cond (Nat.ble r 110) ((3, 297754, 126749)) ((3, 297754, 129081))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) ((5, 836390986, 369121547)) ((4, 63123848, 28351581))) (cond (Nat.ble r 118) ((4, 15780962, 7211047)) ((4, 15780962, 7334471)))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) ((3, 2382032, 1125693)) ((6, 88657444516, 42590340993))) (cond (Nat.ble r 126) ((2, 11236, 5485)) ((3, 297754, 147691)))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) ((2, 11236, 5661)) ((4, 15780962, 8074205))) (cond (Nat.ble r 134) ((3, 297754, 154667)) ((4, 63123848, 33283125)))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) ((3, 1191016, 637285)) ((4, 31561924, 17134721))) (cond (Nat.ble r 142) ((3, 595508, 327937)) ((3, 595508, 332601))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) ((2, 44944, 25453)) ((5, 836390986, 480207321))) (cond (Nat.ble r 150) ((5, 836390986, 486734377)) ((4, 15780962, 9307091)))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) ((5, 836390986, 499807821)) ((5, 836390986, 506344543))) (cond (Nat.ble r 158) ((1, 106, 65)) ((4, 15780962, 9800243)))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) ((4, 15780962, 9923481)) ((5, 836390986, 532481751))) (cond (Nat.ble r 166) ((2, 11236, 7241)) ((5, 836390986, 545550279)))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) ((3, 595508, 393081)) ((6, 44328722258, 29606805913))) (cond (Nat.ble r 174) ((1, 848, 573)) ((1, 6784, 4637))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) ((3, 1191016, 823381)) ((5, 1672781972, 1169512389))) (cond (Nat.ble r 182) ((2, 44944, 31773)) ((5, 836390986, 597824709)))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) ((4, 31561924, 22805913)) ((6, 44328722258, 32377351061))) (cond (Nat.ble r 190) ((2, 5618, 4147)) ((4, 15780962, 11772863))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) ((2, 5618, 4235)) ((2, 179776, 136925))) (cond (Nat.ble r 198) ((4, 15780962, 12142591)) ((5, 1672781972, 1300198305)))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) ((4, 31561924, 24778533)) ((4, 15780962, 12512601))) (cond (Nat.ble r 206) ((3, 297754, 238407)) ((3, 297754, 240739))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) ((3, 595508, 486129)) ((3, 2382032, 1963133))) (cond (Nat.ble r 214) ((3, 1191016, 990861)) ((2, 89888, 75485)))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) ((6, 44328722258, 37571995077)) ((6, 44328722258, 37918441343))) (cond (Nat.ble r 222) ((2, 5618, 4849)) ((5, 836390986, 728510625)))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) ((2, 22472, 19749)) ((3, 1191016, 1056005))) (cond (Nat.ble r 230) ((2, 5618, 5025)) ((3, 2382032, 2149229)))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) ((3, 297754, 270979)) ((4, 63123848, 57940885))) (cond (Nat.ble r 238) ((2, 11236, 10401)) ((2, 11236, 10489))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) ((4, 31561924, 29710077)) ((5, 836390986, 793853941))) (cond (Nat.ble r 246) ((3, 595508, 569869)) ((3, 1191016, 1149053)))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) ((4, 15780962, 15348197)) ((7, 2349422279674, 2303355176151))) (cond (Nat.ble r 254) ((3, 297754, 294229)) ((2, 44944, 44765))))))))
private lemma check_mac_53m : checkMacTable 53 false mac_53m = true := by decide
private lemma hpow_53m : fastPowR 53 10 250 < (((2 ^ 256) ^ 2) ^ 2) ^ 2 := by decide


private def ksB_53m_big : List (ℕ × ℕ) := [(147, 930)]
private lemma ksB_53m_big_sort : strictSorted (ksB_53m_big.map Prod.fst) = true := by decide
private lemma ksB_53m_big_ok : ksB_53m_big.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 4 * 2 ^ 5)) &&
    checkBmin2048 53 false kb.2 kb.1) = true := by decide

private def chk_53m_big (j : ℕ) : Bool := checkDRChunk 53 false mac_53m ksB_53m_big 16 5 (j * 2 ^ 5)
private lemma dr_53m_big_c_0 : allTree chk_53m_big 0 0 = true := by decide
private lemma dr_53m_big_c_1 : allTree chk_53m_big 0 1 = true := by decide
private lemma dr_53m_big_c_2 : allTree chk_53m_big 0 2 = true := by decide
private lemma dr_53m_big_c_3 : allTree chk_53m_big 0 3 = true := by decide
private lemma dr_53m_big_c_4 : allTree chk_53m_big 0 4 = true := by decide
private lemma dr_53m_big_c_5 : allTree chk_53m_big 0 5 = true := by decide
private lemma dr_53m_big_c_6 : allTree chk_53m_big 0 6 = true := by decide
private lemma dr_53m_big_c_7 : allTree chk_53m_big 0 7 = true := by decide
private lemma dr_53m_big_c_8 : allTree chk_53m_big 0 8 = true := by decide
private lemma dr_53m_big_c_9 : allTree chk_53m_big 0 9 = true := by decide
private lemma dr_53m_big_c_10 : allTree chk_53m_big 0 10 = true := by decide
private lemma dr_53m_big_c_11 : allTree chk_53m_big 0 11 = true := by decide
private lemma dr_53m_big_c_12 : allTree chk_53m_big 0 12 = true := by decide
private lemma dr_53m_big_c_13 : allTree chk_53m_big 0 13 = true := by decide
private lemma dr_53m_big_c_14 : allTree chk_53m_big 0 14 = true := by decide
private lemma dr_53m_big_emp_d0_15 : allTree chk_53m_big 0 15 = true := by decide
private lemma dr_53m_big_chunks_ok : allTree chk_53m_big 4 0 = true := by
  have n_d1_0 : allTree chk_53m_big 1 0 = true := allTree_succ_intro dr_53m_big_c_0 dr_53m_big_c_1
  have n_d1_2 : allTree chk_53m_big 1 2 = true := allTree_succ_intro dr_53m_big_c_2 dr_53m_big_c_3
  have n_d2_0 : allTree chk_53m_big 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_53m_big 1 4 = true := allTree_succ_intro dr_53m_big_c_4 dr_53m_big_c_5
  have n_d1_6 : allTree chk_53m_big 1 6 = true := allTree_succ_intro dr_53m_big_c_6 dr_53m_big_c_7
  have n_d2_4 : allTree chk_53m_big 2 4 = true := allTree_succ_intro n_d1_4 n_d1_6
  have n_d3_0 : allTree chk_53m_big 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  have n_d1_8 : allTree chk_53m_big 1 8 = true := allTree_succ_intro dr_53m_big_c_8 dr_53m_big_c_9
  have n_d1_10 : allTree chk_53m_big 1 10 = true := allTree_succ_intro dr_53m_big_c_10 dr_53m_big_c_11
  have n_d2_8 : allTree chk_53m_big 2 8 = true := allTree_succ_intro n_d1_8 n_d1_10
  have n_d1_12 : allTree chk_53m_big 1 12 = true := allTree_succ_intro dr_53m_big_c_12 dr_53m_big_c_13
  have n_d1_14 : allTree chk_53m_big 1 14 = true := allTree_succ_intro dr_53m_big_c_14 dr_53m_big_emp_d0_15
  have n_d2_12 : allTree chk_53m_big 2 12 = true := allTree_succ_intro n_d1_12 n_d1_14
  have n_d3_8 : allTree chk_53m_big 3 8 = true := allTree_succ_intro n_d2_8 n_d2_12
  have n_d4_0 : allTree chk_53m_big 4 0 = true := allTree_succ_intro n_d3_0 n_d3_8
  exact n_d4_0

private def ksB_53m_sm0 : List (ℕ × ℕ) := [(2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 3), (8, 1), (9, 1), (10, 1), (11, 43), (12, 1), (13, 1), (14, 3), (15, 1), (16, 1), (17, 2), (18, 5), (19, 1), (20, 1), (21, 3), (22, 43), (23, 1), (24, 2), (25, 4), (26, 1), (27, 2), (28, 3), (29, 8), (30, 1), (31, 2), (32, 3), (33, 43)]
private lemma ksB_53m_sm0_sort : strictSorted (ksB_53m_sm0.map Prod.fst) = true := by decide
private lemma ksB_53m_sm0_ok : ksB_53m_sm0.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 53 false kb.2 kb.1) = true := by decide

private def chk_53m_sm0 (j : ℕ) : Bool := checkDRChunk 53 false mac_53m ksB_53m_sm0 16 5 (j * 2 ^ 5)
private lemma dr_53m_sm0_ok : allTree chk_53m_sm0 0 0 = true := by decide

private def ksB_53m_sm1 : List (ℕ × ℕ) := [(34, 2), (35, 3), (36, 5), (37, 2), (38, 2), (39, 3), (40, 10), (41, 2), (42, 3), (43, 4), (44, 43), (45, 2), (46, 3), (47, 7), (48, 2), (49, 3), (50, 4), (51, 12), (52, 2), (53, 3), (54, 5), (55, 43), (56, 3), (57, 4), (58, 8), (59, 2), (60, 3), (61, 5), (62, 13), (63, 3), (64, 3), (65, 6)]
private lemma ksB_53m_sm1_sort : strictSorted (ksB_53m_sm1.map Prod.fst) = true := by decide
private lemma ksB_53m_sm1_ok : ksB_53m_sm1.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 53 false kb.2 kb.1) = true := by decide

private def chk_53m_sm1 (j : ℕ) : Bool := checkDRChunk 53 false mac_53m ksB_53m_sm1 16 5 (j * 2 ^ 5)
private lemma dr_53m_sm1_ok : allTree chk_53m_sm1 0 0 = true := by decide

private def ksB_53m_sm2 : List (ℕ × ℕ) := [(66, 43), (67, 3), (68, 4), (69, 9), (70, 3), (71, 3), (72, 5), (73, 15), (74, 3), (75, 4), (76, 7), (77, 43), (78, 3), (79, 5), (80, 10), (81, 3), (82, 4), (83, 6), (84, 16), (85, 3), (86, 4), (87, 8), (88, 43), (89, 4), (90, 5), (91, 11), (92, 3), (93, 4), (94, 7), (95, 17), (96, 3), (97, 5)]
private lemma ksB_53m_sm2_sort : strictSorted (ksB_53m_sm2.map Prod.fst) = true := by decide
private lemma ksB_53m_sm2_ok : ksB_53m_sm2.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 53 false kb.2 kb.1) = true := by decide

private def chk_53m_sm2 (j : ℕ) : Bool := checkDRChunk 53 false mac_53m ksB_53m_sm2 16 5 (j * 2 ^ 5)
private lemma dr_53m_sm2_ok : allTree chk_53m_sm2 0 0 = true := by decide

private def ksB_53m_sm3 : List (ℕ × ℕ) := [(98, 8), (99, 43), (100, 4), (101, 6), (102, 12), (103, 3), (104, 5), (105, 7), (106, 19), (107, 4), (108, 5), (109, 9), (110, 43), (111, 4), (112, 6), (113, 13), (114, 4), (115, 5), (116, 8), (117, 20), (118, 4), (119, 6), (120, 10), (121, 43), (122, 5), (123, 7), (124, 13), (125, 4), (126, 5), (127, 8), (128, 21), (129, 4)]
private lemma ksB_53m_sm3_sort : strictSorted (ksB_53m_sm3.map Prod.fst) = true := by decide
private lemma ksB_53m_sm3_ok : ksB_53m_sm3.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 53 false kb.2 kb.1) = true := by decide

private def chk_53m_sm3 (j : ℕ) : Bool := checkDRChunk 53 false mac_53m ksB_53m_sm3 16 5 (j * 2 ^ 5)
private lemma dr_53m_sm3_ok : allTree chk_53m_sm3 0 0 = true := by decide

private def ksB_53m_sm4 : List (ℕ × ℕ) := [(130, 6), (131, 10), (132, 43), (133, 5), (134, 7), (135, 14), (136, 4), (137, 6), (138, 9), (139, 21), (140, 5), (141, 7), (142, 11), (143, 43), (144, 5), (145, 8), (146, 15), (148, 6), (149, 9), (150, 22), (151, 5), (152, 7), (153, 12), (154, 43), (155, 6), (156, 8), (157, 16), (158, 377), (159, 6), (160, 10), (161, 23), (162, 5)]
private lemma ksB_53m_sm4_sort : strictSorted (ksB_53m_sm4.map Prod.fst) = true := by decide
private lemma ksB_53m_sm4_ok : ksB_53m_sm4.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 53 false kb.2 kb.1) = true := by decide

private def chk_53m_sm4 (j : ℕ) : Bool := checkDRChunk 53 false mac_53m ksB_53m_sm4 16 5 (j * 2 ^ 5)
private lemma dr_53m_sm4_c_0 : allTree chk_53m_sm4 0 0 = true := by decide
private lemma dr_53m_sm4_c_1 : allTree chk_53m_sm4 0 1 = true := by decide
private lemma dr_53m_sm4_c_2 : allTree chk_53m_sm4 0 2 = true := by decide
private lemma dr_53m_sm4_c_3 : allTree chk_53m_sm4 0 3 = true := by decide
private lemma dr_53m_sm4_c_4 : allTree chk_53m_sm4 0 4 = true := by decide
private lemma dr_53m_sm4_c_5 : allTree chk_53m_sm4 0 5 = true := by decide
private lemma dr_53m_sm4_emp_d1_6 : allTree chk_53m_sm4 1 6 = true := by decide
private lemma dr_53m_sm4_chunks_ok : allTree chk_53m_sm4 3 0 = true := by
  have n_d1_0 : allTree chk_53m_sm4 1 0 = true := allTree_succ_intro dr_53m_sm4_c_0 dr_53m_sm4_c_1
  have n_d1_2 : allTree chk_53m_sm4 1 2 = true := allTree_succ_intro dr_53m_sm4_c_2 dr_53m_sm4_c_3
  have n_d2_0 : allTree chk_53m_sm4 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_53m_sm4 1 4 = true := allTree_succ_intro dr_53m_sm4_c_4 dr_53m_sm4_c_5
  have n_d2_4 : allTree chk_53m_sm4 2 4 = true := allTree_succ_intro n_d1_4 dr_53m_sm4_emp_d1_6
  have n_d3_0 : allTree chk_53m_sm4 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  exact n_d3_0

private def ksB_53m_sm5 : List (ℕ × ℕ) := [(163, 7), (164, 12), (165, 43), (166, 6), (167, 9), (168, 16), (169, 248), (170, 7), (171, 10), (172, 24), (173, 6), (174, 8), (175, 13), (176, 43), (177, 6), (178, 9), (179, 17), (180, 191), (181, 7), (182, 11), (183, 24), (184, 6), (185, 8), (186, 13), (187, 43), (188, 7), (189, 9), (190, 17), (191, 159), (192, 7), (193, 11), (194, 25)]
private lemma ksB_53m_sm5_sort : strictSorted (ksB_53m_sm5.map Prod.fst) = true := by decide
private lemma ksB_53m_sm5_ok : ksB_53m_sm5.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 53 false kb.2 kb.1) = true := by decide

private def chk_53m_sm5 (j : ℕ) : Bool := checkDRChunk 53 false mac_53m ksB_53m_sm5 16 5 (j * 2 ^ 5)
private lemma dr_53m_sm5_c_0 : allTree chk_53m_sm5 0 0 = true := by decide
private lemma dr_53m_sm5_c_1 : allTree chk_53m_sm5 0 1 = true := by decide
private lemma dr_53m_sm5_c_2 : allTree chk_53m_sm5 0 2 = true := by decide
private lemma dr_53m_sm5_c_3 : allTree chk_53m_sm5 0 3 = true := by decide
private lemma dr_53m_sm5_chunks_ok : allTree chk_53m_sm5 2 0 = true := by
  have n_d1_0 : allTree chk_53m_sm5 1 0 = true := allTree_succ_intro dr_53m_sm5_c_0 dr_53m_sm5_c_1
  have n_d1_2 : allTree chk_53m_sm5 1 2 = true := allTree_succ_intro dr_53m_sm5_c_2 dr_53m_sm5_c_3
  have n_d2_0 : allTree chk_53m_sm5 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0

private def ksB_53m_sm6 : List (ℕ × ℕ) := [(195, 6), (196, 8), (197, 14), (198, 43), (199, 7), (200, 10), (201, 18), (202, 138), (203, 8), (204, 12), (205, 25), (206, 6), (207, 9), (208, 14), (209, 43), (210, 7), (211, 10), (212, 19), (213, 124), (214, 8), (215, 12), (216, 26), (217, 7), (218, 9), (219, 15), (220, 43), (221, 7), (222, 11), (223, 19), (224, 113), (225, 8), (226, 13)]
private lemma ksB_53m_sm6_sort : strictSorted (ksB_53m_sm6.map Prod.fst) = true := by decide
private lemma ksB_53m_sm6_ok : ksB_53m_sm6.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 53 false kb.2 kb.1) = true := by decide

private def chk_53m_sm6 (j : ℕ) : Bool := checkDRChunk 53 false mac_53m ksB_53m_sm6 16 5 (j * 2 ^ 5)
private lemma dr_53m_sm6_c_0 : allTree chk_53m_sm6 0 0 = true := by decide
private lemma dr_53m_sm6_c_1 : allTree chk_53m_sm6 0 1 = true := by decide
private lemma dr_53m_sm6_c_2 : allTree chk_53m_sm6 0 2 = true := by decide
private lemma dr_53m_sm6_emp_d0_3 : allTree chk_53m_sm6 0 3 = true := by decide
private lemma dr_53m_sm6_chunks_ok : allTree chk_53m_sm6 2 0 = true := by
  have n_d1_0 : allTree chk_53m_sm6 1 0 = true := allTree_succ_intro dr_53m_sm6_c_0 dr_53m_sm6_c_1
  have n_d1_2 : allTree chk_53m_sm6 1 2 = true := allTree_succ_intro dr_53m_sm6_c_2 dr_53m_sm6_emp_d0_3
  have n_d2_0 : allTree chk_53m_sm6 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0

private def ksB_53m_sm7 : List (ℕ × ℕ) := [(227, 26), (228, 7), (229, 9), (230, 15), (231, 43), (232, 8), (233, 11), (234, 20), (235, 105), (236, 9), (237, 13), (238, 27), (239, 7), (240, 10), (241, 16), (242, 43), (243, 8), (244, 11), (245, 20), (246, 98), (247, 9), (248, 13), (249, 27), (250, 7)]
private lemma ksB_53m_sm7_sort : strictSorted (ksB_53m_sm7.map Prod.fst) = true := by decide
private lemma ksB_53m_sm7_ok : ksB_53m_sm7.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 1 * 2 ^ 5)) &&
    checkBmin2048 53 false kb.2 kb.1) = true := by decide

private def chk_53m_sm7 (j : ℕ) : Bool := checkDRChunk 53 false mac_53m ksB_53m_sm7 16 5 (j * 2 ^ 5)
private lemma dr_53m_sm7_c_0 : allTree chk_53m_sm7 0 0 = true := by decide
private lemma dr_53m_sm7_c_1 : allTree chk_53m_sm7 0 1 = true := by decide
private lemma dr_53m_sm7_chunks_ok : allTree chk_53m_sm7 1 0 = true := by
  have n_d1_0 : allTree chk_53m_sm7 1 0 = true := allTree_succ_intro dr_53m_sm7_c_0 dr_53m_sm7_c_1
  exact n_d1_0
private def cov_53m_fn : ℕ → Bool := checkKsCover 2 250 [ksB_53m_big, ksB_53m_sm0, ksB_53m_sm1, ksB_53m_sm2, ksB_53m_sm3, ksB_53m_sm4, ksB_53m_sm5, ksB_53m_sm6, ksB_53m_sm7]
private lemma cov_53m_c0 : allTree cov_53m_fn 6 0 = true := by decide
private lemma cov_53m_c1 : allTree cov_53m_fn 6 64 = true := by decide
private lemma cov_53m_c2 : allTree cov_53m_fn 6 128 = true := by decide
private lemma cov_53m_c3 : allTree cov_53m_fn 6 192 = true := by decide
private lemma cov_53m_c4 : allTree cov_53m_fn 6 256 = true := by decide
private lemma cov_53m_c5 : allTree cov_53m_fn 6 320 = true := by decide
private lemma cov_53m_c6 : allTree cov_53m_fn 6 384 = true := by decide
private lemma cov_53m_c7 : allTree cov_53m_fn 6 448 = true := by decide

private lemma cov_53m_ok : allTree cov_53m_fn 9 0 = true := by
  have g0 := allTree_succ_intro cov_53m_c0 cov_53m_c1
  have g1 := allTree_succ_intro cov_53m_c2 cov_53m_c3
  have g2 := allTree_succ_intro cov_53m_c4 cov_53m_c5
  have g3 := allTree_succ_intro cov_53m_c6 cov_53m_c7
  exact allTree_succ_intro (allTree_succ_intro g0 g1) (allTree_succ_intro g2 g3)


private lemma dr_53m_range_empty :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 53 (-1) k → False := by
  intro k hk_lo hk_hi c
  obtain ⟨L, hL_mem, ⟨k', B⟩, hkb_mem, hfst⟩ :=
    checkKsCover_mem (sublists := [ksB_53m_big, ksB_53m_sm0, ksB_53m_sm1, ksB_53m_sm2, ksB_53m_sm3, ksB_53m_sm4, ksB_53m_sm5, ksB_53m_sm6, ksB_53m_sm7]) cov_53m_ok hk_lo hk_hi (by omega)
  dsimp at hfst; subst hfst
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL_mem
  rcases hL_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkDRList_sound (a := 53) (k_hi := 250) (dOdd := 5) (dChunks := 4)
      (b := (-1)) (macT := mac_53m) (ksB := ksB_53m_big) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_53m check_mac_53m ksB_53m_big_sort ksB_53m_big_ok dr_53m_big_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 53) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := (-1)) (macT := mac_53m) (ksB := ksB_53m_sm0) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_53m check_mac_53m ksB_53m_sm0_sort ksB_53m_sm0_ok dr_53m_sm0_ok hkb_mem c
  · exact checkDRList_sound (a := 53) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := (-1)) (macT := mac_53m) (ksB := ksB_53m_sm1) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_53m check_mac_53m ksB_53m_sm1_sort ksB_53m_sm1_ok dr_53m_sm1_ok hkb_mem c
  · exact checkDRList_sound (a := 53) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := (-1)) (macT := mac_53m) (ksB := ksB_53m_sm2) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_53m check_mac_53m ksB_53m_sm2_sort ksB_53m_sm2_ok dr_53m_sm2_ok hkb_mem c
  · exact checkDRList_sound (a := 53) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := (-1)) (macT := mac_53m) (ksB := ksB_53m_sm3) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_53m check_mac_53m ksB_53m_sm3_sort ksB_53m_sm3_ok dr_53m_sm3_ok hkb_mem c
  · exact checkDRList_sound (a := 53) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := (-1)) (macT := mac_53m) (ksB := ksB_53m_sm4) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_53m check_mac_53m ksB_53m_sm4_sort ksB_53m_sm4_ok dr_53m_sm4_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 53) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := (-1)) (macT := mac_53m) (ksB := ksB_53m_sm5) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_53m check_mac_53m ksB_53m_sm5_sort ksB_53m_sm5_ok dr_53m_sm5_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 53) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := (-1)) (macT := mac_53m) (ksB := ksB_53m_sm6) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_53m check_mac_53m ksB_53m_sm6_sort ksB_53m_sm6_ok dr_53m_sm6_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 53) (k_hi := 250) (dOdd := 5) (dChunks := 1)
      (b := (-1)) (macT := mac_53m) (ksB := ksB_53m_sm7) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_53m check_mac_53m ksB_53m_sm7_sort ksB_53m_sm7_ok dr_53m_sm7_chunks_ok hkb_mem c

private def mac_55p (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) ((3, 332750, 1327)) ((5, 2013137500, 23739829))) (cond (Nat.ble r 6) ((3, 665500, 13049)) ((4, 18301250, 501779)))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) ((3, 332750, 11729)) ((6, 55361281250, 2382885533))) (cond (Nat.ble r 14) ((4, 73205000, 3723033)) ((5, 1006568750, 59052923))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) ((2, 24200, 1609)) ((6, 55361281250, 4112925383))) (cond (Nat.ble r 22) ((4, 18301250, 1502683)) ((1, 7040, 633)))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) ((3, 332750, 32533)) ((4, 18301250, 1931559))) (cond (Nat.ble r 30) ((4, 36602500, 4149173)) ((3, 665500, 80637)))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) ((5, 1006568750, 129835283)) ((5, 4026275000, 550764033))) (cond (Nat.ble r 38) ((3, 1331000, 192473)) ((3, 332750, 50717)))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) ((3, 332750, 53323)) ((4, 18301250, 3075387))) (cond (Nat.ble r 46) ((4, 36602500, 6436829)) ((5, 2013137500, 369748033))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) ((2, 12100, 2317)) ((4, 18301250, 3647301))) (cond (Nat.ble r 54) ((2, 6050, 1253)) ((2, 24200, 5201)))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) ((1, 220, 49)) ((3, 332750, 76713))) (cond (Nat.ble r 62) ((4, 18301250, 4362243)) ((3, 1331000, 327649))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) ((3, 665500, 169029)) ((4, 146410000, 38329033))) (cond (Nat.ble r 70) ((2, 48400, 13049)) ((5, 1006568750, 279240033)))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) ((3, 665500, 189833)) ((5, 1006568750, 294967379))) (cond (Nat.ble r 78) ((6, 55361281250, 16655864033)) ((3, 2662000, 821673))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) ((4, 18301250, 5792133)) ((5, 1006568750, 326422649))) (cond (Nat.ble r 86) ((3, 332750, 110509)) ((2, 12100, 4113)))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) ((1, 440, 153)) ((5, 1006568750, 357877933))) (cond (Nat.ble r 94) ((4, 18301250, 6649899)) ((2, 96800, 35929)))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) ((3, 1331000, 504433)) ((6, 110722562500, 42826651533))) (cond (Nat.ble r 102) ((4, 36602500, 14443633)) ((3, 665500, 267809)))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) ((1, 880, 361)) ((5, 1006568750, 420788473))) (cond (Nat.ble r 110) ((4, 18301250, 7793727)) ((4, 73205000, 31746633))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) ((2, 6050, 2671)) ((5, 1006568750, 452243743))) (cond (Nat.ble r 118) ((3, 332750, 152103)) ((4, 18301250, 8508583)))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) ((0, 256, 121)) ((3, 665500, 319801))) (cond (Nat.ble r 126) ((3, 332750, 162501)) ((4, 36602500, 18160973)))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) ((2, 48400, 24393)) ((6, 55361281250, 28333485923))) (cond (Nat.ble r 134) ((4, 18301250, 9509473)) ((3, 1331000, 701993)))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) ((2, 24200, 12953)) ((5, 2013137500, 1093219133))) (cond (Nat.ble r 142) ((5, 1006568750, 554476079)) ((4, 36602500, 20448629))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) ((3, 332750, 188499)) ((5, 2013137500, 1156129673))) (cond (Nat.ble r 150) ((3, 665500, 387393)) ((2, 6050, 3569)))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) ((2, 12100, 7233)) ((3, 1331000, 805977))) (cond (Nat.ble r 158) ((5, 1006568750, 617386633)) ((4, 18301250, 11368143)))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) ((4, 36602500, 23022533)) ((6, 55361281250, 35253646079))) (cond (Nat.ble r 166) ((4, 18301250, 11797129)) ((2, 48400, 31577)))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) ((2, 12100, 7989)) ((3, 2662000, 1778329))) (cond (Nat.ble r 174) ((5, 1006568750, 680297173)) ((6, 55361281250, 37848711533))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) ((3, 332750, 230093)) ((3, 5324000, 3723033))) (cond (Nat.ble r 182) ((1, 3520, 2489)) ((3, 332750, 237889)))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) ((2, 6050, 4373)) ((2, 193600, 141433))) (cond (Nat.ble r 190) ((3, 665500, 491377)) ((4, 18301250, 13655799))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) ((4, 18301250, 13798923)) ((5, 1006568750, 766796477))) (cond (Nat.ble r 198) ((3, 332750, 256087)) ((4, 36602500, 28455433)))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) ((4, 18301250, 14371033)) ((4, 73205000, 58054673))) (cond (Nat.ble r 206) ((5, 2013137500, 1612236533)) ((4, 18301250, 14799627))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) ((3, 665500, 543373)) ((4, 73205000, 60342329))) (cond (Nat.ble r 214) ((2, 24200, 20137)) ((3, 332750, 279483)))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) ((2, 6050, 5129)) ((4, 36602500, 31314993))) (cond (Nat.ble r 222) ((3, 1331000, 1149129)) ((3, 332750, 289881)))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) ((4, 18301250, 16086579)) ((7, 3044870468750, 2700168151533))) (cond (Nat.ble r 230) ((5, 1006568750, 900484283)) ((4, 18301250, 16515373)))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) ((2, 6050, 5507)) ((4, 36602500, 33602649))) (cond (Nat.ble r 238) ((3, 2662000, 2464633)) ((5, 1006568750, 939800579))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) ((1, 1760, 1657)) ((4, 36602500, 34746477))) (cond (Nat.ble r 246) ((2, 12100, 11581)) ((3, 665500, 642153)))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) ((1, 110, 107)) ((4, 18301250, 17945153))) (cond (Nat.ble r 254) ((2, 96800, 95673)) ((5, 1006568750, 1002711133))))))))
private lemma check_mac_55p : checkMacTable 55 true mac_55p = true := by decide
private lemma hpow_55p : fastPowR 55 10 250 < (((2 ^ 256) ^ 2) ^ 2) ^ 2 := by decide


private def ksB_55p_big : List (ℕ × ℕ) := [(215, 737), (247, 1561)]
private lemma ksB_55p_big_sort : strictSorted (ksB_55p_big.map Prod.fst) = true := by decide
private lemma ksB_55p_big_ok : ksB_55p_big.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 5 * 2 ^ 5)) &&
    checkBmin2048 55 true kb.2 kb.1) = true := by decide

private def chk_55p_big (j : ℕ) : Bool := checkDRChunk 55 true mac_55p ksB_55p_big 16 5 (j * 2 ^ 5)
private lemma dr_55p_big_c_0 : allTree chk_55p_big 0 0 = true := by decide
private lemma dr_55p_big_c_1 : allTree chk_55p_big 0 1 = true := by decide
private lemma dr_55p_big_c_2 : allTree chk_55p_big 0 2 = true := by decide
private lemma dr_55p_big_c_3 : allTree chk_55p_big 0 3 = true := by decide
private lemma dr_55p_big_c_4 : allTree chk_55p_big 0 4 = true := by decide
private lemma dr_55p_big_c_5 : allTree chk_55p_big 0 5 = true := by decide
private lemma dr_55p_big_c_6 : allTree chk_55p_big 0 6 = true := by decide
private lemma dr_55p_big_c_7 : allTree chk_55p_big 0 7 = true := by decide
private lemma dr_55p_big_c_8 : allTree chk_55p_big 0 8 = true := by decide
private lemma dr_55p_big_c_9 : allTree chk_55p_big 0 9 = true := by decide
private lemma dr_55p_big_c_10 : allTree chk_55p_big 0 10 = true := by decide
private lemma dr_55p_big_c_11 : allTree chk_55p_big 0 11 = true := by decide
private lemma dr_55p_big_c_12 : allTree chk_55p_big 0 12 = true := by decide
private lemma dr_55p_big_c_13 : allTree chk_55p_big 0 13 = true := by decide
private lemma dr_55p_big_c_14 : allTree chk_55p_big 0 14 = true := by decide
private lemma dr_55p_big_c_15 : allTree chk_55p_big 0 15 = true := by decide
private lemma dr_55p_big_c_16 : allTree chk_55p_big 0 16 = true := by decide
private lemma dr_55p_big_c_17 : allTree chk_55p_big 0 17 = true := by decide
private lemma dr_55p_big_c_18 : allTree chk_55p_big 0 18 = true := by decide
private lemma dr_55p_big_c_19 : allTree chk_55p_big 0 19 = true := by decide
private lemma dr_55p_big_c_20 : allTree chk_55p_big 0 20 = true := by decide
private lemma dr_55p_big_c_21 : allTree chk_55p_big 0 21 = true := by decide
private lemma dr_55p_big_c_22 : allTree chk_55p_big 0 22 = true := by decide
private lemma dr_55p_big_c_23 : allTree chk_55p_big 0 23 = true := by decide
private lemma dr_55p_big_c_24 : allTree chk_55p_big 0 24 = true := by decide
private lemma dr_55p_big_emp_d0_25 : allTree chk_55p_big 0 25 = true := by decide
private lemma dr_55p_big_emp_d1_26 : allTree chk_55p_big 1 26 = true := by decide
private lemma dr_55p_big_emp_d2_28 : allTree chk_55p_big 2 28 = true := by decide
private lemma dr_55p_big_chunks_ok : allTree chk_55p_big 5 0 = true := by
  have n_d1_0 : allTree chk_55p_big 1 0 = true := allTree_succ_intro dr_55p_big_c_0 dr_55p_big_c_1
  have n_d1_2 : allTree chk_55p_big 1 2 = true := allTree_succ_intro dr_55p_big_c_2 dr_55p_big_c_3
  have n_d2_0 : allTree chk_55p_big 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_55p_big 1 4 = true := allTree_succ_intro dr_55p_big_c_4 dr_55p_big_c_5
  have n_d1_6 : allTree chk_55p_big 1 6 = true := allTree_succ_intro dr_55p_big_c_6 dr_55p_big_c_7
  have n_d2_4 : allTree chk_55p_big 2 4 = true := allTree_succ_intro n_d1_4 n_d1_6
  have n_d3_0 : allTree chk_55p_big 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  have n_d1_8 : allTree chk_55p_big 1 8 = true := allTree_succ_intro dr_55p_big_c_8 dr_55p_big_c_9
  have n_d1_10 : allTree chk_55p_big 1 10 = true := allTree_succ_intro dr_55p_big_c_10 dr_55p_big_c_11
  have n_d2_8 : allTree chk_55p_big 2 8 = true := allTree_succ_intro n_d1_8 n_d1_10
  have n_d1_12 : allTree chk_55p_big 1 12 = true := allTree_succ_intro dr_55p_big_c_12 dr_55p_big_c_13
  have n_d1_14 : allTree chk_55p_big 1 14 = true := allTree_succ_intro dr_55p_big_c_14 dr_55p_big_c_15
  have n_d2_12 : allTree chk_55p_big 2 12 = true := allTree_succ_intro n_d1_12 n_d1_14
  have n_d3_8 : allTree chk_55p_big 3 8 = true := allTree_succ_intro n_d2_8 n_d2_12
  have n_d4_0 : allTree chk_55p_big 4 0 = true := allTree_succ_intro n_d3_0 n_d3_8
  have n_d1_16 : allTree chk_55p_big 1 16 = true := allTree_succ_intro dr_55p_big_c_16 dr_55p_big_c_17
  have n_d1_18 : allTree chk_55p_big 1 18 = true := allTree_succ_intro dr_55p_big_c_18 dr_55p_big_c_19
  have n_d2_16 : allTree chk_55p_big 2 16 = true := allTree_succ_intro n_d1_16 n_d1_18
  have n_d1_20 : allTree chk_55p_big 1 20 = true := allTree_succ_intro dr_55p_big_c_20 dr_55p_big_c_21
  have n_d1_22 : allTree chk_55p_big 1 22 = true := allTree_succ_intro dr_55p_big_c_22 dr_55p_big_c_23
  have n_d2_20 : allTree chk_55p_big 2 20 = true := allTree_succ_intro n_d1_20 n_d1_22
  have n_d3_16 : allTree chk_55p_big 3 16 = true := allTree_succ_intro n_d2_16 n_d2_20
  have n_d1_24 : allTree chk_55p_big 1 24 = true := allTree_succ_intro dr_55p_big_c_24 dr_55p_big_emp_d0_25
  have n_d2_24 : allTree chk_55p_big 2 24 = true := allTree_succ_intro n_d1_24 dr_55p_big_emp_d1_26
  have n_d3_24 : allTree chk_55p_big 3 24 = true := allTree_succ_intro n_d2_24 dr_55p_big_emp_d2_28
  have n_d4_16 : allTree chk_55p_big 4 16 = true := allTree_succ_intro n_d3_16 n_d3_24
  have n_d5_0 : allTree chk_55p_big 5 0 = true := allTree_succ_intro n_d4_0 n_d4_16
  exact n_d5_0

private def ksB_55p_sm0 : List (ℕ × ℕ) := [(2, 1), (3, 1), (4, 1), (5, 2), (6, 1), (7, 1), (8, 1), (9, 1), (10, 2), (11, 1), (12, 1), (13, 1), (14, 7), (15, 2), (16, 1), (17, 1), (18, 1), (19, 4), (20, 2), (21, 1), (22, 1), (23, 21), (24, 3), (25, 2), (26, 1), (27, 1), (28, 7), (29, 3), (30, 2), (31, 2), (32, 1), (33, 5)]
private lemma ksB_55p_sm0_sort : strictSorted (ksB_55p_sm0.map Prod.fst) = true := by decide
private lemma ksB_55p_sm0_ok : ksB_55p_sm0.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 55 true kb.2 kb.1) = true := by decide

private def chk_55p_sm0 (j : ℕ) : Bool := checkDRChunk 55 true mac_55p ksB_55p_sm0 16 5 (j * 2 ^ 5)
private lemma dr_55p_sm0_ok : allTree chk_55p_sm0 0 0 = true := by decide

private def ksB_55p_sm1 : List (ℕ × ℕ) := [(34, 3), (35, 2), (36, 2), (37, 11), (38, 4), (39, 2), (40, 2), (41, 2), (42, 7), (43, 3), (44, 2), (45, 2), (46, 21), (47, 5), (48, 3), (49, 2), (50, 2), (51, 9), (52, 4), (53, 3), (54, 2), (55, 58), (56, 7), (57, 4), (58, 3), (59, 2), (60, 14), (61, 5), (62, 3), (63, 3), (64, 2), (65, 9)]
private lemma ksB_55p_sm1_sort : strictSorted (ksB_55p_sm1.map Prod.fst) = true := by decide
private lemma ksB_55p_sm1_ok : ksB_55p_sm1.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 55 true kb.2 kb.1) = true := by decide

private def chk_55p_sm1 (j : ℕ) : Bool := checkDRChunk 55 true mac_55p ksB_55p_sm1 16 5 (j * 2 ^ 5)
private lemma dr_55p_sm1_ok : allTree chk_55p_sm1 0 0 = true := by decide

private def ksB_55p_sm2 : List (ℕ × ℕ) := [(66, 5), (67, 3), (68, 3), (69, 21), (70, 7), (71, 4), (72, 3), (73, 2), (74, 11), (75, 5), (76, 4), (77, 3), (78, 38), (79, 8), (80, 5), (81, 3), (82, 3), (83, 15), (84, 7), (85, 4), (86, 3), (87, 106), (88, 10), (89, 6), (90, 4), (91, 3), (92, 21), (93, 8), (94, 5), (95, 4), (96, 3), (97, 13)]
private lemma ksB_55p_sm2_sort : strictSorted (ksB_55p_sm2.map Prod.fst) = true := by decide
private lemma ksB_55p_sm2_ok : ksB_55p_sm2.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 1 * 2 ^ 5)) &&
    checkBmin2048 55 true kb.2 kb.1) = true := by decide

private def chk_55p_sm2 (j : ℕ) : Bool := checkDRChunk 55 true mac_55p ksB_55p_sm2 16 5 (j * 2 ^ 5)
private lemma dr_55p_sm2_c_0 : allTree chk_55p_sm2 0 0 = true := by decide
private lemma dr_55p_sm2_c_1 : allTree chk_55p_sm2 0 1 = true := by decide
private lemma dr_55p_sm2_chunks_ok : allTree chk_55p_sm2 1 0 = true := by
  have n_d1_0 : allTree chk_55p_sm2 1 0 = true := allTree_succ_intro dr_55p_sm2_c_0 dr_55p_sm2_c_1
  exact n_d1_0

private def ksB_55p_sm3 : List (ℕ × ℕ) := [(98, 7), (99, 5), (100, 4), (101, 33), (102, 9), (103, 6), (104, 4), (105, 3), (106, 16), (107, 8), (108, 5), (109, 4), (110, 58), (111, 11), (112, 7), (113, 5), (114, 4), (115, 21), (116, 9), (117, 6), (118, 4), (119, 172), (120, 14), (121, 7), (122, 5), (123, 4), (124, 30), (125, 10), (126, 7), (127, 5), (128, 4), (129, 17)]
private lemma ksB_55p_sm3_sort : strictSorted (ksB_55p_sm3.map Prod.fst) = true := by decide
private lemma ksB_55p_sm3_ok : ksB_55p_sm3.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 55 true kb.2 kb.1) = true := by decide

private def chk_55p_sm3 (j : ℕ) : Bool := checkDRChunk 55 true mac_55p ksB_55p_sm3 16 5 (j * 2 ^ 5)
private lemma dr_55p_sm3_c_0 : allTree chk_55p_sm3 0 0 = true := by decide
private lemma dr_55p_sm3_c_1 : allTree chk_55p_sm3 0 1 = true := by decide
private lemma dr_55p_sm3_c_2 : allTree chk_55p_sm3 0 2 = true := by decide
private lemma dr_55p_sm3_emp_d0_3 : allTree chk_55p_sm3 0 3 = true := by decide
private lemma dr_55p_sm3_chunks_ok : allTree chk_55p_sm3 2 0 = true := by
  have n_d1_0 : allTree chk_55p_sm3 1 0 = true := allTree_succ_intro dr_55p_sm3_c_0 dr_55p_sm3_c_1
  have n_d1_2 : allTree chk_55p_sm3 1 2 = true := allTree_succ_intro dr_55p_sm3_c_2 dr_55p_sm3_emp_d0_3
  have n_d2_0 : allTree chk_55p_sm3 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0

private def ksB_55p_sm4 : List (ℕ × ℕ) := [(130, 9), (131, 6), (132, 5), (133, 45), (134, 12), (135, 7), (136, 5), (137, 4), (138, 21), (139, 10), (140, 7), (141, 5), (142, 80), (143, 15), (144, 8), (145, 6), (146, 5), (147, 28), (148, 11), (149, 7), (150, 5), (151, 270), (152, 18), (153, 9), (154, 7), (155, 5), (156, 38), (157, 13), (158, 8), (159, 6), (160, 5), (161, 21)]
private lemma ksB_55p_sm4_sort : strictSorted (ksB_55p_sm4.map Prod.fst) = true := by decide
private lemma ksB_55p_sm4_ok : ksB_55p_sm4.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 55 true kb.2 kb.1) = true := by decide

private def chk_55p_sm4 (j : ℕ) : Bool := checkDRChunk 55 true mac_55p ksB_55p_sm4 16 5 (j * 2 ^ 5)
private lemma dr_55p_sm4_c_0 : allTree chk_55p_sm4 0 0 = true := by decide
private lemma dr_55p_sm4_c_1 : allTree chk_55p_sm4 0 1 = true := by decide
private lemma dr_55p_sm4_c_2 : allTree chk_55p_sm4 0 2 = true := by decide
private lemma dr_55p_sm4_c_3 : allTree chk_55p_sm4 0 3 = true := by decide
private lemma dr_55p_sm4_c_4 : allTree chk_55p_sm4 0 4 = true := by decide
private lemma dr_55p_sm4_emp_d0_5 : allTree chk_55p_sm4 0 5 = true := by decide
private lemma dr_55p_sm4_emp_d1_6 : allTree chk_55p_sm4 1 6 = true := by decide
private lemma dr_55p_sm4_chunks_ok : allTree chk_55p_sm4 3 0 = true := by
  have n_d1_0 : allTree chk_55p_sm4 1 0 = true := allTree_succ_intro dr_55p_sm4_c_0 dr_55p_sm4_c_1
  have n_d1_2 : allTree chk_55p_sm4 1 2 = true := allTree_succ_intro dr_55p_sm4_c_2 dr_55p_sm4_c_3
  have n_d2_0 : allTree chk_55p_sm4 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_55p_sm4 1 4 = true := allTree_succ_intro dr_55p_sm4_c_4 dr_55p_sm4_emp_d0_5
  have n_d2_4 : allTree chk_55p_sm4 2 4 = true := allTree_succ_intro n_d1_4 dr_55p_sm4_emp_d1_6
  have n_d3_0 : allTree chk_55p_sm4 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  exact n_d3_0

private def ksB_55p_sm5 : List (ℕ × ℕ) := [(162, 11), (163, 7), (164, 6), (165, 58), (166, 15), (167, 9), (168, 7), (169, 5), (170, 27), (171, 12), (172, 8), (173, 6), (174, 106), (175, 18), (176, 10), (177, 7), (178, 6), (179, 35), (180, 14), (181, 9), (182, 7), (183, 430), (184, 21), (185, 11), (186, 8), (187, 6), (188, 48), (189, 16), (190, 10), (191, 7), (192, 6), (193, 26)]
private lemma ksB_55p_sm5_sort : strictSorted (ksB_55p_sm5.map Prod.fst) = true := by decide
private lemma ksB_55p_sm5_ok : ksB_55p_sm5.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 55 true kb.2 kb.1) = true := by decide

private def chk_55p_sm5 (j : ℕ) : Bool := checkDRChunk 55 true mac_55p ksB_55p_sm5 16 5 (j * 2 ^ 5)
private lemma dr_55p_sm5_c_0 : allTree chk_55p_sm5 0 0 = true := by decide
private lemma dr_55p_sm5_c_1 : allTree chk_55p_sm5 0 1 = true := by decide
private lemma dr_55p_sm5_c_2 : allTree chk_55p_sm5 0 2 = true := by decide
private lemma dr_55p_sm5_c_3 : allTree chk_55p_sm5 0 3 = true := by decide
private lemma dr_55p_sm5_c_4 : allTree chk_55p_sm5 0 4 = true := by decide
private lemma dr_55p_sm5_c_5 : allTree chk_55p_sm5 0 5 = true := by decide
private lemma dr_55p_sm5_c_6 : allTree chk_55p_sm5 0 6 = true := by decide
private lemma dr_55p_sm5_emp_d0_7 : allTree chk_55p_sm5 0 7 = true := by decide
private lemma dr_55p_sm5_chunks_ok : allTree chk_55p_sm5 3 0 = true := by
  have n_d1_0 : allTree chk_55p_sm5 1 0 = true := allTree_succ_intro dr_55p_sm5_c_0 dr_55p_sm5_c_1
  have n_d1_2 : allTree chk_55p_sm5 1 2 = true := allTree_succ_intro dr_55p_sm5_c_2 dr_55p_sm5_c_3
  have n_d2_0 : allTree chk_55p_sm5 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_55p_sm5 1 4 = true := allTree_succ_intro dr_55p_sm5_c_4 dr_55p_sm5_c_5
  have n_d1_6 : allTree chk_55p_sm5 1 6 = true := allTree_succ_intro dr_55p_sm5_c_6 dr_55p_sm5_emp_d0_7
  have n_d2_4 : allTree chk_55p_sm5 2 4 = true := allTree_succ_intro n_d1_4 n_d1_6
  have n_d3_0 : allTree chk_55p_sm5 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  exact n_d3_0

private def ksB_55p_sm6 : List (ℕ × ℕ) := [(194, 13), (195, 9), (196, 7), (197, 72), (198, 18), (199, 11), (200, 8), (201, 6), (202, 33), (203, 14), (204, 9), (205, 7), (206, 136), (207, 21), (208, 12), (209, 8), (210, 7), (211, 42), (212, 16), (213, 10), (214, 8), (216, 26), (217, 13), (218, 9), (219, 7), (220, 58), (221, 19), (222, 11), (223, 8), (224, 7), (225, 31), (226, 15)]
private lemma ksB_55p_sm6_sort : strictSorted (ksB_55p_sm6.map Prod.fst) = true := by decide
private lemma ksB_55p_sm6_ok : ksB_55p_sm6.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 55 true kb.2 kb.1) = true := by decide

private def chk_55p_sm6 (j : ℕ) : Bool := checkDRChunk 55 true mac_55p ksB_55p_sm6 16 5 (j * 2 ^ 5)
private lemma dr_55p_sm6_c_0 : allTree chk_55p_sm6 0 0 = true := by decide
private lemma dr_55p_sm6_c_1 : allTree chk_55p_sm6 0 1 = true := by decide
private lemma dr_55p_sm6_c_2 : allTree chk_55p_sm6 0 2 = true := by decide
private lemma dr_55p_sm6_emp_d0_3 : allTree chk_55p_sm6 0 3 = true := by decide
private lemma dr_55p_sm6_chunks_ok : allTree chk_55p_sm6 2 0 = true := by
  have n_d1_0 : allTree chk_55p_sm6 1 0 = true := allTree_succ_intro dr_55p_sm6_c_0 dr_55p_sm6_c_1
  have n_d1_2 : allTree chk_55p_sm6 1 2 = true := allTree_succ_intro dr_55p_sm6_c_2 dr_55p_sm6_emp_d0_3
  have n_d2_0 : allTree chk_55p_sm6 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0

private def ksB_55p_sm7 : List (ℕ × ℕ) := [(227, 10), (228, 8), (229, 88), (230, 21), (231, 12), (232, 9), (233, 7), (234, 38), (235, 17), (236, 11), (237, 8), (238, 172), (239, 25), (240, 14), (241, 10), (242, 7), (243, 50), (244, 19), (245, 12), (246, 9), (248, 30), (249, 15), (250, 10)]
private lemma ksB_55p_sm7_sort : strictSorted (ksB_55p_sm7.map Prod.fst) = true := by decide
private lemma ksB_55p_sm7_ok : ksB_55p_sm7.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 55 true kb.2 kb.1) = true := by decide

private def chk_55p_sm7 (j : ℕ) : Bool := checkDRChunk 55 true mac_55p ksB_55p_sm7 16 5 (j * 2 ^ 5)
private lemma dr_55p_sm7_c_0 : allTree chk_55p_sm7 0 0 = true := by decide
private lemma dr_55p_sm7_c_1 : allTree chk_55p_sm7 0 1 = true := by decide
private lemma dr_55p_sm7_c_2 : allTree chk_55p_sm7 0 2 = true := by decide
private lemma dr_55p_sm7_emp_d0_3 : allTree chk_55p_sm7 0 3 = true := by decide
private lemma dr_55p_sm7_chunks_ok : allTree chk_55p_sm7 2 0 = true := by
  have n_d1_0 : allTree chk_55p_sm7 1 0 = true := allTree_succ_intro dr_55p_sm7_c_0 dr_55p_sm7_c_1
  have n_d1_2 : allTree chk_55p_sm7 1 2 = true := allTree_succ_intro dr_55p_sm7_c_2 dr_55p_sm7_emp_d0_3
  have n_d2_0 : allTree chk_55p_sm7 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0
private def cov_55p_fn : ℕ → Bool := checkKsCover 2 250 [ksB_55p_big, ksB_55p_sm0, ksB_55p_sm1, ksB_55p_sm2, ksB_55p_sm3, ksB_55p_sm4, ksB_55p_sm5, ksB_55p_sm6, ksB_55p_sm7]
private lemma cov_55p_c0 : allTree cov_55p_fn 6 0 = true := by decide
private lemma cov_55p_c1 : allTree cov_55p_fn 6 64 = true := by decide
private lemma cov_55p_c2 : allTree cov_55p_fn 6 128 = true := by decide
private lemma cov_55p_c3 : allTree cov_55p_fn 6 192 = true := by decide
private lemma cov_55p_c4 : allTree cov_55p_fn 6 256 = true := by decide
private lemma cov_55p_c5 : allTree cov_55p_fn 6 320 = true := by decide
private lemma cov_55p_c6 : allTree cov_55p_fn 6 384 = true := by decide
private lemma cov_55p_c7 : allTree cov_55p_fn 6 448 = true := by decide

private lemma cov_55p_ok : allTree cov_55p_fn 9 0 = true := by
  have g0 := allTree_succ_intro cov_55p_c0 cov_55p_c1
  have g1 := allTree_succ_intro cov_55p_c2 cov_55p_c3
  have g2 := allTree_succ_intro cov_55p_c4 cov_55p_c5
  have g3 := allTree_succ_intro cov_55p_c6 cov_55p_c7
  exact allTree_succ_intro (allTree_succ_intro g0 g1) (allTree_succ_intro g2 g3)


private lemma dr_55p_range_empty :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 55 1 k → False := by
  intro k hk_lo hk_hi c
  obtain ⟨L, hL_mem, ⟨k', B⟩, hkb_mem, hfst⟩ :=
    checkKsCover_mem (sublists := [ksB_55p_big, ksB_55p_sm0, ksB_55p_sm1, ksB_55p_sm2, ksB_55p_sm3, ksB_55p_sm4, ksB_55p_sm5, ksB_55p_sm6, ksB_55p_sm7]) cov_55p_ok hk_lo hk_hi (by omega)
  dsimp at hfst; subst hfst
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL_mem
  rcases hL_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkDRList_sound (a := 55) (k_hi := 250) (dOdd := 5) (dChunks := 5)
      (b := 1) (macT := mac_55p) (ksB := ksB_55p_big) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_55p check_mac_55p ksB_55p_big_sort ksB_55p_big_ok dr_55p_big_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 55) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := 1) (macT := mac_55p) (ksB := ksB_55p_sm0) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_55p check_mac_55p ksB_55p_sm0_sort ksB_55p_sm0_ok dr_55p_sm0_ok hkb_mem c
  · exact checkDRList_sound (a := 55) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := 1) (macT := mac_55p) (ksB := ksB_55p_sm1) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_55p check_mac_55p ksB_55p_sm1_sort ksB_55p_sm1_ok dr_55p_sm1_ok hkb_mem c
  · exact checkDRList_sound (a := 55) (k_hi := 250) (dOdd := 5) (dChunks := 1)
      (b := 1) (macT := mac_55p) (ksB := ksB_55p_sm2) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_55p check_mac_55p ksB_55p_sm2_sort ksB_55p_sm2_ok dr_55p_sm2_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 55) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := 1) (macT := mac_55p) (ksB := ksB_55p_sm3) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_55p check_mac_55p ksB_55p_sm3_sort ksB_55p_sm3_ok dr_55p_sm3_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 55) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := 1) (macT := mac_55p) (ksB := ksB_55p_sm4) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_55p check_mac_55p ksB_55p_sm4_sort ksB_55p_sm4_ok dr_55p_sm4_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 55) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := 1) (macT := mac_55p) (ksB := ksB_55p_sm5) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_55p check_mac_55p ksB_55p_sm5_sort ksB_55p_sm5_ok dr_55p_sm5_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 55) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := 1) (macT := mac_55p) (ksB := ksB_55p_sm6) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_55p check_mac_55p ksB_55p_sm6_sort ksB_55p_sm6_ok dr_55p_sm6_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 55) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := 1) (macT := mac_55p) (ksB := ksB_55p_sm7) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_55p check_mac_55p ksB_55p_sm7_sort ksB_55p_sm7_ok dr_55p_sm7_chunks_ok hkb_mem c

private def mac_55m (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) ((5, 1006568750, 3857617)) ((2, 96800, 1127))) (cond (Nat.ble r 6) ((4, 18301250, 356097)) ((1, 110, 3)))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) ((3, 665500, 23347)) ((2, 12100, 519))) (cond (Nat.ble r 14) ((4, 36602500, 1856023)) ((1, 1760, 103))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) ((5, 1006568750, 66768171)) ((3, 2662000, 197367))) (cond (Nat.ble r 22) ((4, 36602500, 2999851)) ((2, 6050, 543)))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) ((4, 18301250, 1785877)) ((5, 1006568750, 106084467))) (cond (Nat.ble r 30) ((7, 3044870468750, 344702317217)) ((4, 18301250, 2214671)))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) ((3, 332750, 42869)) ((3, 1331000, 181871))) (cond (Nat.ble r 38) ((4, 36602500, 5287507)) ((2, 6050, 921)))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) ((3, 332750, 53267)) ((2, 24200, 4063))) (cond (Nat.ble r 46) ((4, 73205000, 12862671)) ((3, 665500, 122127))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) ((4, 18301250, 3501623)) ((5, 2013137500, 400900967))) (cond (Nat.ble r 54) ((4, 73205000, 15150327)) ((4, 18301250, 3930217)))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) ((4, 36602500, 8147067)) ((3, 332750, 76663))) (cond (Nat.ble r 62) ((5, 1006568750, 239772273)) ((4, 18301250, 4502327))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) ((4, 18301250, 4645451)) ((3, 665500, 174123))) (cond (Nat.ble r 70) ((2, 193600, 52167)) ((2, 6050, 1677)))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) ((3, 332750, 94861)) ((1, 3520, 1031))) (cond (Nat.ble r 78) ((3, 5324000, 1600967)) ((3, 332750, 102657))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) ((6, 55361281250, 17512569717)) ((5, 1006568750, 326271577))) (cond (Nat.ble r 86) ((3, 2662000, 883671)) ((2, 12100, 4111)))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) ((2, 48400, 16823)) ((4, 18301250, 6504121))) (cond (Nat.ble r 94) ((6, 55361281250, 20107635171)) ((4, 36602500, 13579967)))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) ((4, 18301250, 6933107)) ((5, 1006568750, 389182117))) (cond (Nat.ble r 102) ((3, 1331000, 525023)) ((2, 12100, 4867)))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) ((2, 6050, 2481)) ((3, 665500, 278107))) (cond (Nat.ble r 110) ((5, 2013137500, 857007827)) ((3, 332750, 144251))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) ((4, 36602500, 16153871)) ((5, 1006568750, 452092671))) (cond (Nat.ble r 118) ((5, 2013137500, 919918367)) ((2, 24200, 11247)))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) ((3, 1331000, 629007)) ((4, 18301250, 8791777))) (cond (Nat.ble r 126) ((6, 55361281250, 27027795327)) ((2, 48400, 24007)))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) ((4, 36602500, 18441527)) ((3, 332750, 170249))) (cond (Nat.ble r 134) ((3, 665500, 345699)) ((0, 256, 135)))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) ((4, 18301250, 9792667)) ((3, 332750, 180647))) (cond (Nat.ble r 142) ((5, 1006568750, 554325007)) ((2, 6050, 3379))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) ((4, 73205000, 41458367)) ((4, 18301250, 10507523))) (cond (Nat.ble r 150) ((5, 1006568750, 585780277)) ((1, 880, 519)))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) ((3, 665500, 397691)) ((4, 36602500, 22158867))) (cond (Nat.ble r 158) ((6, 110722562500, 67895910967)) ((3, 1331000, 826567)))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) ((2, 96800, 60871)) ((4, 18301250, 11651351))) (cond (Nat.ble r 166) ((5, 1006568750, 648690817)) ((1, 440, 287)))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) ((2, 12100, 7987)) ((3, 332750, 222241))) (cond (Nat.ble r 174) ((5, 1006568750, 680146101)) ((4, 18301250, 12509117))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) ((3, 2662000, 1840327)) ((6, 55361281250, 38705417217))) (cond (Nat.ble r 182) ((5, 1006568750, 711601371)) ((3, 665500, 475667)))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) ((5, 1006568750, 727328717)) ((2, 48400, 35351))) (cond (Nat.ble r 190) ((4, 146410000, 108080967)) ((3, 665500, 496471))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) ((3, 1331000, 1003351)) ((4, 18301250, 13939007))) (cond (Nat.ble r 198) ((3, 332750, 256037)) ((1, 220, 171)))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) ((2, 24200, 18999)) ((2, 6050, 4797))) (cond (Nat.ble r 206) ((4, 18301250, 14653949)) ((2, 12100, 9783))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) ((5, 2013137500, 1643389467)) ((4, 36602500, 30165671))) (cond (Nat.ble r 214) ((4, 18301250, 15225863)) ((3, 332750, 279427)))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) ((3, 332750, 282033)) ((3, 1331000, 1138527))) (cond (Nat.ble r 222) ((5, 4026275000, 3475510967)) ((5, 1006568750, 876733467)))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) ((3, 665500, 584863)) ((4, 36602500, 32453327))) (cond (Nat.ble r 230) ((4, 18301250, 16369691)) ((3, 332750, 300217)))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) ((1, 7040, 6407)) ((4, 18301250, 16798567))) (cond (Nat.ble r 238) ((6, 55361281250, 51248355867)) ((2, 24200, 22591))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) ((5, 1006568750, 947515827)) ((4, 73205000, 69481967))) (cond (Nat.ble r 246) ((6, 55361281250, 52978395717)) ((3, 332750, 321021)))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) ((4, 18301250, 17799471)) ((3, 665500, 652451))) (cond (Nat.ble r 254) ((5, 2013137500, 1989397671)) ((3, 332750, 331423))))))))
private lemma check_mac_55m : checkMacTable 55 false mac_55m = true := by decide
private lemma hpow_55m : fastPowR 55 10 250 < (((2 ^ 256) ^ 2) ^ 2) ^ 2 := by decide


private def ksB_55m_sm0 : List (ℕ × ℕ) := [(2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (9, 8), (10, 1), (11, 1), (12, 1), (13, 3), (14, 1), (15, 1), (16, 1), (17, 2), (18, 8), (19, 1), (20, 1), (21, 2), (22, 4), (23, 1), (24, 1), (25, 2), (26, 3), (27, 8), (28, 1), (29, 2), (30, 2), (31, 4), (32, 240), (33, 2)]
private lemma ksB_55m_sm0_sort : strictSorted (ksB_55m_sm0.map Prod.fst) = true := by decide
private lemma ksB_55m_sm0_ok : ksB_55m_sm0.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 55 false kb.2 kb.1) = true := by decide

private def chk_55m_sm0 (j : ℕ) : Bool := checkDRChunk 55 false mac_55m ksB_55m_sm0 16 5 (j * 2 ^ 5)
private lemma dr_55m_sm0_c_0 : allTree chk_55m_sm0 0 0 = true := by decide
private lemma dr_55m_sm0_c_1 : allTree chk_55m_sm0 0 1 = true := by decide
private lemma dr_55m_sm0_c_2 : allTree chk_55m_sm0 0 2 = true := by decide
private lemma dr_55m_sm0_c_3 : allTree chk_55m_sm0 0 3 = true := by decide
private lemma dr_55m_sm0_chunks_ok : allTree chk_55m_sm0 2 0 = true := by
  have n_d1_0 : allTree chk_55m_sm0 1 0 = true := allTree_succ_intro dr_55m_sm0_c_0 dr_55m_sm0_c_1
  have n_d1_2 : allTree chk_55m_sm0 1 2 = true := allTree_succ_intro dr_55m_sm0_c_2 dr_55m_sm0_c_3
  have n_d2_0 : allTree chk_55m_sm0 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0

private def ksB_55m_sm1 : List (ℕ × ℕ) := [(34, 2), (35, 3), (36, 8), (37, 2), (38, 2), (39, 3), (40, 5), (41, 31), (42, 2), (43, 2), (44, 4), (45, 8), (46, 2), (47, 2), (48, 3), (49, 5), (50, 20), (51, 2), (52, 3), (53, 4), (54, 8), (55, 2), (56, 2), (57, 3), (58, 5), (59, 16), (60, 2), (61, 3), (62, 4), (63, 8), (64, 240), (65, 3)]
private lemma ksB_55m_sm1_sort : strictSorted (ksB_55m_sm1.map Prod.fst) = true := by decide
private lemma ksB_55m_sm1_ok : ksB_55m_sm1.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 55 false kb.2 kb.1) = true := by decide

private def chk_55m_sm1 (j : ℕ) : Bool := checkDRChunk 55 false mac_55m ksB_55m_sm1 16 5 (j * 2 ^ 5)
private lemma dr_55m_sm1_c_0 : allTree chk_55m_sm1 0 0 = true := by decide
private lemma dr_55m_sm1_c_1 : allTree chk_55m_sm1 0 1 = true := by decide
private lemma dr_55m_sm1_c_2 : allTree chk_55m_sm1 0 2 = true := by decide
private lemma dr_55m_sm1_c_3 : allTree chk_55m_sm1 0 3 = true := by decide
private lemma dr_55m_sm1_chunks_ok : allTree chk_55m_sm1 2 0 = true := by
  have n_d1_0 : allTree chk_55m_sm1 1 0 = true := allTree_succ_intro dr_55m_sm1_c_0 dr_55m_sm1_c_1
  have n_d1_2 : allTree chk_55m_sm1 1 2 = true := allTree_succ_intro dr_55m_sm1_c_2 dr_55m_sm1_c_3
  have n_d2_0 : allTree chk_55m_sm1 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0

private def ksB_55m_sm2 : List (ℕ × ℕ) := [(66, 4), (67, 6), (68, 14), (69, 2), (70, 3), (71, 4), (72, 8), (73, 49), (74, 3), (75, 4), (76, 6), (77, 13), (78, 3), (79, 3), (80, 5), (81, 8), (82, 31), (83, 3), (84, 4), (85, 6), (86, 12), (87, 3), (88, 4), (89, 5), (90, 8), (91, 24), (92, 3), (93, 4), (94, 6), (95, 11), (96, 240), (97, 4)]
private lemma ksB_55m_sm2_sort : strictSorted (ksB_55m_sm2.map Prod.fst) = true := by decide
private lemma ksB_55m_sm2_ok : ksB_55m_sm2.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 55 false kb.2 kb.1) = true := by decide

private def chk_55m_sm2 (j : ℕ) : Bool := checkDRChunk 55 false mac_55m ksB_55m_sm2 16 5 (j * 2 ^ 5)
private lemma dr_55m_sm2_c_0 : allTree chk_55m_sm2 0 0 = true := by decide
private lemma dr_55m_sm2_c_1 : allTree chk_55m_sm2 0 1 = true := by decide
private lemma dr_55m_sm2_c_2 : allTree chk_55m_sm2 0 2 = true := by decide
private lemma dr_55m_sm2_c_3 : allTree chk_55m_sm2 0 3 = true := by decide
private lemma dr_55m_sm2_chunks_ok : allTree chk_55m_sm2 2 0 = true := by
  have n_d1_0 : allTree chk_55m_sm2 1 0 = true := allTree_succ_intro dr_55m_sm2_c_0 dr_55m_sm2_c_1
  have n_d1_2 : allTree chk_55m_sm2 1 2 = true := allTree_succ_intro dr_55m_sm2_c_2 dr_55m_sm2_c_3
  have n_d2_0 : allTree chk_55m_sm2 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0

private def ksB_55m_sm3 : List (ℕ × ℕ) := [(98, 5), (99, 8), (100, 20), (101, 3), (102, 4), (103, 6), (104, 11), (105, 65), (106, 4), (107, 5), (108, 8), (109, 18), (110, 4), (111, 4), (112, 6), (113, 11), (114, 40), (115, 4), (116, 5), (117, 8), (118, 16), (119, 4), (120, 5), (121, 6), (122, 10), (123, 31), (124, 4), (125, 5), (126, 8), (127, 15), (128, 240), (129, 5)]
private lemma ksB_55m_sm3_sort : strictSorted (ksB_55m_sm3.map Prod.fst) = true := by decide
private lemma ksB_55m_sm3_ok : ksB_55m_sm3.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 55 false kb.2 kb.1) = true := by decide

private def chk_55m_sm3 (j : ℕ) : Bool := checkDRChunk 55 false mac_55m ksB_55m_sm3 16 5 (j * 2 ^ 5)
private lemma dr_55m_sm3_c_0 : allTree chk_55m_sm3 0 0 = true := by decide
private lemma dr_55m_sm3_c_1 : allTree chk_55m_sm3 0 1 = true := by decide
private lemma dr_55m_sm3_c_2 : allTree chk_55m_sm3 0 2 = true := by decide
private lemma dr_55m_sm3_c_3 : allTree chk_55m_sm3 0 3 = true := by decide
private lemma dr_55m_sm3_chunks_ok : allTree chk_55m_sm3 2 0 = true := by
  have n_d1_0 : allTree chk_55m_sm3 1 0 = true := allTree_succ_intro dr_55m_sm3_c_0 dr_55m_sm3_c_1
  have n_d1_2 : allTree chk_55m_sm3 1 2 = true := allTree_succ_intro dr_55m_sm3_c_2 dr_55m_sm3_c_3
  have n_d2_0 : allTree chk_55m_sm3 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0

private def ksB_55m_sm4 : List (ℕ × ℕ) := [(130, 6), (131, 10), (132, 25), (133, 4), (134, 6), (135, 8), (136, 14), (137, 78), (138, 5), (139, 6), (140, 10), (141, 22), (142, 4), (143, 6), (144, 8), (145, 13), (146, 49), (147, 5), (148, 7), (149, 10), (150, 20), (151, 5), (152, 6), (153, 8), (154, 13), (155, 37), (156, 5), (157, 7), (158, 10), (159, 18), (160, 240), (161, 6)]
private lemma ksB_55m_sm4_sort : strictSorted (ksB_55m_sm4.map Prod.fst) = true := by decide
private lemma ksB_55m_sm4_ok : ksB_55m_sm4.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 55 false kb.2 kb.1) = true := by decide

private def chk_55m_sm4 (j : ℕ) : Bool := checkDRChunk 55 false mac_55m ksB_55m_sm4 16 5 (j * 2 ^ 5)
private lemma dr_55m_sm4_c_0 : allTree chk_55m_sm4 0 0 = true := by decide
private lemma dr_55m_sm4_c_1 : allTree chk_55m_sm4 0 1 = true := by decide
private lemma dr_55m_sm4_c_2 : allTree chk_55m_sm4 0 2 = true := by decide
private lemma dr_55m_sm4_c_3 : allTree chk_55m_sm4 0 3 = true := by decide
private lemma dr_55m_sm4_chunks_ok : allTree chk_55m_sm4 2 0 = true := by
  have n_d1_0 : allTree chk_55m_sm4 1 0 = true := allTree_succ_intro dr_55m_sm4_c_0 dr_55m_sm4_c_1
  have n_d1_2 : allTree chk_55m_sm4 1 2 = true := allTree_succ_intro dr_55m_sm4_c_2 dr_55m_sm4_c_3
  have n_d2_0 : allTree chk_55m_sm4 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0

private def ksB_55m_sm5 : List (ℕ × ℕ) := [(162, 8), (163, 12), (164, 31), (165, 5), (166, 7), (167, 10), (168, 17), (169, 90), (170, 6), (171, 8), (172, 12), (173, 26), (174, 5), (175, 7), (176, 9), (177, 16), (178, 57), (179, 6), (180, 8), (181, 12), (182, 24), (183, 5), (184, 7), (185, 9), (186, 15), (187, 43), (188, 6), (189, 8), (190, 11), (191, 21), (192, 240), (193, 7)]
private lemma ksB_55m_sm5_sort : strictSorted (ksB_55m_sm5.map Prod.fst) = true := by decide
private lemma ksB_55m_sm5_ok : ksB_55m_sm5.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 55 false kb.2 kb.1) = true := by decide

private def chk_55m_sm5 (j : ℕ) : Bool := checkDRChunk 55 false mac_55m ksB_55m_sm5 16 5 (j * 2 ^ 5)
private lemma dr_55m_sm5_c_0 : allTree chk_55m_sm5 0 0 = true := by decide
private lemma dr_55m_sm5_c_1 : allTree chk_55m_sm5 0 1 = true := by decide
private lemma dr_55m_sm5_c_2 : allTree chk_55m_sm5 0 2 = true := by decide
private lemma dr_55m_sm5_c_3 : allTree chk_55m_sm5 0 3 = true := by decide
private lemma dr_55m_sm5_chunks_ok : allTree chk_55m_sm5 2 0 = true := by
  have n_d1_0 : allTree chk_55m_sm5 1 0 = true := allTree_succ_intro dr_55m_sm5_c_0 dr_55m_sm5_c_1
  have n_d1_2 : allTree chk_55m_sm5 1 2 = true := allTree_succ_intro dr_55m_sm5_c_2 dr_55m_sm5_c_3
  have n_d2_0 : allTree chk_55m_sm5 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0

private def ksB_55m_sm6 : List (ℕ × ℕ) := [(194, 9), (195, 15), (196, 36), (197, 6), (198, 8), (199, 11), (200, 20), (201, 99), (202, 7), (203, 9), (204, 14), (205, 31), (206, 6), (207, 8), (208, 11), (209, 19), (210, 65), (211, 7), (212, 9), (213, 14), (214, 27), (215, 6), (216, 8), (217, 11), (218, 18), (219, 49), (220, 7), (221, 9), (222, 13), (223, 25), (224, 240), (225, 8)]
private lemma ksB_55m_sm6_sort : strictSorted (ksB_55m_sm6.map Prod.fst) = true := by decide
private lemma ksB_55m_sm6_ok : ksB_55m_sm6.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 55 false kb.2 kb.1) = true := by decide

private def chk_55m_sm6 (j : ℕ) : Bool := checkDRChunk 55 false mac_55m ksB_55m_sm6 16 5 (j * 2 ^ 5)
private lemma dr_55m_sm6_c_0 : allTree chk_55m_sm6 0 0 = true := by decide
private lemma dr_55m_sm6_c_1 : allTree chk_55m_sm6 0 1 = true := by decide
private lemma dr_55m_sm6_c_2 : allTree chk_55m_sm6 0 2 = true := by decide
private lemma dr_55m_sm6_c_3 : allTree chk_55m_sm6 0 3 = true := by decide
private lemma dr_55m_sm6_chunks_ok : allTree chk_55m_sm6 2 0 = true := by
  have n_d1_0 : allTree chk_55m_sm6 1 0 = true := allTree_succ_intro dr_55m_sm6_c_0 dr_55m_sm6_c_1
  have n_d1_2 : allTree chk_55m_sm6 1 2 = true := allTree_succ_intro dr_55m_sm6_c_2 dr_55m_sm6_c_3
  have n_d2_0 : allTree chk_55m_sm6 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0

private def ksB_55m_sm7 : List (ℕ × ℕ) := [(226, 11), (227, 17), (228, 40), (229, 7), (230, 9), (231, 13), (232, 23), (233, 108), (234, 8), (235, 10), (236, 16), (237, 35), (238, 7), (239, 9), (240, 12), (241, 21), (242, 72), (243, 8), (244, 10), (245, 15), (246, 31), (247, 7), (248, 9), (249, 12), (250, 20)]
private lemma ksB_55m_sm7_sort : strictSorted (ksB_55m_sm7.map Prod.fst) = true := by decide
private lemma ksB_55m_sm7_ok : ksB_55m_sm7.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 1 * 2 ^ 5)) &&
    checkBmin2048 55 false kb.2 kb.1) = true := by decide

private def chk_55m_sm7 (j : ℕ) : Bool := checkDRChunk 55 false mac_55m ksB_55m_sm7 16 5 (j * 2 ^ 5)
private lemma dr_55m_sm7_c_0 : allTree chk_55m_sm7 0 0 = true := by decide
private lemma dr_55m_sm7_c_1 : allTree chk_55m_sm7 0 1 = true := by decide
private lemma dr_55m_sm7_chunks_ok : allTree chk_55m_sm7 1 0 = true := by
  have n_d1_0 : allTree chk_55m_sm7 1 0 = true := allTree_succ_intro dr_55m_sm7_c_0 dr_55m_sm7_c_1
  exact n_d1_0
private def cov_55m_fn : ℕ → Bool := checkKsCover 2 250 [ksB_55m_sm0, ksB_55m_sm1, ksB_55m_sm2, ksB_55m_sm3, ksB_55m_sm4, ksB_55m_sm5, ksB_55m_sm6, ksB_55m_sm7]
private lemma cov_55m_c0 : allTree cov_55m_fn 6 0 = true := by decide
private lemma cov_55m_c1 : allTree cov_55m_fn 6 64 = true := by decide
private lemma cov_55m_c2 : allTree cov_55m_fn 6 128 = true := by decide
private lemma cov_55m_c3 : allTree cov_55m_fn 6 192 = true := by decide
private lemma cov_55m_c4 : allTree cov_55m_fn 6 256 = true := by decide
private lemma cov_55m_c5 : allTree cov_55m_fn 6 320 = true := by decide
private lemma cov_55m_c6 : allTree cov_55m_fn 6 384 = true := by decide
private lemma cov_55m_c7 : allTree cov_55m_fn 6 448 = true := by decide

private lemma cov_55m_ok : allTree cov_55m_fn 9 0 = true := by
  have g0 := allTree_succ_intro cov_55m_c0 cov_55m_c1
  have g1 := allTree_succ_intro cov_55m_c2 cov_55m_c3
  have g2 := allTree_succ_intro cov_55m_c4 cov_55m_c5
  have g3 := allTree_succ_intro cov_55m_c6 cov_55m_c7
  exact allTree_succ_intro (allTree_succ_intro g0 g1) (allTree_succ_intro g2 g3)


private lemma dr_55m_range_empty :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 55 (-1) k → False := by
  intro k hk_lo hk_hi c
  obtain ⟨L, hL_mem, ⟨k', B⟩, hkb_mem, hfst⟩ :=
    checkKsCover_mem (sublists := [ksB_55m_sm0, ksB_55m_sm1, ksB_55m_sm2, ksB_55m_sm3, ksB_55m_sm4, ksB_55m_sm5, ksB_55m_sm6, ksB_55m_sm7]) cov_55m_ok hk_lo hk_hi (by omega)
  dsimp at hfst; subst hfst
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL_mem
  rcases hL_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkDRList_sound (a := 55) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := (-1)) (macT := mac_55m) (ksB := ksB_55m_sm0) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_55m check_mac_55m ksB_55m_sm0_sort ksB_55m_sm0_ok dr_55m_sm0_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 55) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := (-1)) (macT := mac_55m) (ksB := ksB_55m_sm1) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_55m check_mac_55m ksB_55m_sm1_sort ksB_55m_sm1_ok dr_55m_sm1_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 55) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := (-1)) (macT := mac_55m) (ksB := ksB_55m_sm2) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_55m check_mac_55m ksB_55m_sm2_sort ksB_55m_sm2_ok dr_55m_sm2_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 55) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := (-1)) (macT := mac_55m) (ksB := ksB_55m_sm3) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_55m check_mac_55m ksB_55m_sm3_sort ksB_55m_sm3_ok dr_55m_sm3_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 55) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := (-1)) (macT := mac_55m) (ksB := ksB_55m_sm4) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_55m check_mac_55m ksB_55m_sm4_sort ksB_55m_sm4_ok dr_55m_sm4_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 55) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := (-1)) (macT := mac_55m) (ksB := ksB_55m_sm5) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_55m check_mac_55m ksB_55m_sm5_sort ksB_55m_sm5_ok dr_55m_sm5_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 55) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := (-1)) (macT := mac_55m) (ksB := ksB_55m_sm6) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_55m check_mac_55m ksB_55m_sm6_sort ksB_55m_sm6_ok dr_55m_sm6_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 55) (k_hi := 250) (dOdd := 5) (dChunks := 1)
      (b := (-1)) (macT := mac_55m) (ksB := ksB_55m_sm7) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_55m check_mac_55m ksB_55m_sm7_sort ksB_55m_sm7_ok dr_55m_sm7_chunks_ok hkb_mem c

private def mac_57p (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) ((6, 68592894498, 272812859)) ((3, 1481544, 17471))) (cond (Nat.ble r 6) ((4, 21112002, 413849)) ((4, 21112002, 579149)))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) ((6, 68592894498, 2416340609)) ((5, 1203384114, 51796385))) (cond (Nat.ble r 14) ((3, 370386, 18835)) ((3, 740772, 43463))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) ((5, 1203384114, 79997705)) ((3, 370386, 27517))) (cond (Nat.ble r 22) ((2, 12996, 1067)) ((3, 370386, 33317)))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) ((5, 2406768228, 235206895)) ((5, 1203384114, 127007885))) (cond (Nat.ble r 30) ((5, 2406768228, 272812859)) ((4, 21112002, 2558189)))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) ((5, 1203384114, 155209205)) ((2, 51984, 7111))) (cond (Nat.ble r 38) ((4, 21112002, 3052849)) ((3, 370386, 56459)))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) ((5, 1203384114, 192814955)) ((4, 21112002, 3547709))) (cond (Nat.ble r 46) ((4, 42224004, 7425191)) ((2, 12996, 2387))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) ((4, 21112002, 4042469)) ((2, 6498, 1295))) (cond (Nat.ble r 54) ((2, 25992, 5383)) ((2, 6498, 1397)))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) ((5, 4813536456, 1072105847)) ((5, 1203384114, 277430899))) (cond (Nat.ble r 62) ((4, 42224004, 10064191)) ((4, 21112002, 5197189))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) ((5, 1203384114, 305632219)) ((5, 1203384114, 315036863))) (cond (Nat.ble r 70) ((3, 370386, 99857)) ((3, 370386, 102757)))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) ((5, 1203384114, 343237969)) ((4, 21112002, 6186709))) (cond (Nat.ble r 78) ((3, 740772, 222863)) ((2, 25992, 8023))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) ((4, 21112002, 6681469)) ((3, 740772, 240227))) (cond (Nat.ble r 86) ((1, 7296, 2423)) ((2, 6498, 2209)))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) ((4, 168896016, 58729751)) ((4, 21112002, 7506209))) (cond (Nat.ble r 94) ((4, 84448008, 30684383)) ((3, 370386, 137477)))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) ((4, 21112002, 8000969)) ((4, 21112002, 8165963))) (cond (Nat.ble r 102) ((4, 42224004, 16661699)) ((2, 6498, 2615)))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) ((4, 21112002, 8660719)) ((3, 370386, 154837))) (cond (Nat.ble r 110) ((3, 1481544, 630919)) ((1, 1824, 791))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) ((3, 370386, 163517)) ((2, 12996, 5839))) (cond (Nat.ble r 118) ((4, 21112002, 9650357)) ((1, 114, 53)))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) ((7, 3909794986386, 1848266720837)) ((5, 2406768228, 1156553855))) (cond (Nat.ble r 126) ((3, 2963088, 1447031)) ((4, 42224004, 20950379)))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) ((5, 2406768228, 1212956495)) ((4, 21112002, 10804963))) (cond (Nat.ble r 134) ((3, 740772, 384907)) ((3, 740772, 390707)))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) ((5, 2406768228, 1288167995)) ((4, 42224004, 22929419))) (cond (Nat.ble r 142) ((2, 103968, 57271)) ((4, 21112002, 11794697))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) ((4, 42224004, 23918939)) ((2, 25992, 14927))) (cond (Nat.ble r 150) ((3, 370386, 215603)) ((2, 12996, 7667)))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) ((6, 68592894498, 40999843757)) ((4, 42224004, 25568419))) (cond (Nat.ble r 158) ((6, 68592894498, 42071613731)) ((3, 740772, 460147)))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) ((4, 42224004, 26557939)) ((3, 370386, 235859))) (cond (Nat.ble r 166) ((3, 1481544, 955007)) ((2, 12996, 8479)))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) ((4, 42224004, 27877439)) ((3, 740772, 494867))) (cond (Nat.ble r 174) ((5, 1203384114, 813310001)) ((3, 370386, 253223))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) ((3, 740772, 512227)) ((1, 3648, 2551))) (cond (Nat.ble r 182) ((3, 370386, 261901)) ((1, 228, 163)))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) ((6, 68592894498, 49573955569)) ((4, 84448008, 61692839))) (cond (Nat.ble r 190) ((5, 1203384114, 888521501)) ((3, 1481544, 1105487))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) ((4, 84448008, 63671879)) ((4, 42224004, 32165927))) (cond (Nat.ble r 198) ((2, 51984, 40007)) ((2, 25992, 20207)))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) ((4, 84448008, 66310879)) ((3, 1481544, 1174927))) (cond (Nat.ble r 206) ((4, 21112002, 16907597)) ((3, 370386, 299521))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) ((3, 1481544, 1209647)) ((4, 21112002, 17402471))) (cond (Nat.ble r 214) ((2, 6498, 5407)) ((1, 456, 383)))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) ((5, 1203384114, 1020141533)) ((3, 2963088, 2535047))) (cond (Nat.ble r 222) ((5, 1203384114, 1038944515)) ((2, 51984, 45287)))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) ((3, 2963088, 2604487)) ((3, 740772, 656911))) (cond (Nat.ble r 230) ((5, 1203384114, 1076550479)) ((1, 912, 823)))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) ((3, 5926176, 5394167)) ((2, 103968, 95447))) (cond (Nat.ble r 238) ((4, 21112002, 19546597)) ((2, 6498, 6067))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) ((2, 207936, 195767)) ((3, 370386, 351605))) (cond (Nat.ble r 246) ((3, 740772, 708995)) ((0, 256, 247)))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) ((6, 137185788996, 133444358387)) ((6, 68592894498, 67258232117))) (cond (Nat.ble r 254) ((4, 21112002, 20866097)) ((5, 1203384114, 1198777859))))))))
private lemma check_mac_57p : checkMacTable 57 true mac_57p = true := by decide
private lemma hpow_57p : fastPowR 57 10 250 < (((2 ^ 256) ^ 2) ^ 2) ^ 2 := by decide


private def ksB_57p_sm0 : List (ℕ × ℕ) := [(2, 1), (3, 1), (4, 1), (5, 1), (6, 58), (7, 2), (8, 1), (9, 1), (10, 1), (11, 1), (12, 58), (13, 2), (14, 2), (15, 1), (16, 1), (17, 1), (18, 58), (19, 3), (20, 2), (21, 2), (22, 1), (23, 1), (24, 58), (25, 4), (26, 2), (27, 2), (28, 2), (29, 1), (30, 58), (31, 5), (32, 3), (33, 2)]
private lemma ksB_57p_sm0_sort : strictSorted (ksB_57p_sm0.map Prod.fst) = true := by decide
private lemma ksB_57p_sm0_ok : ksB_57p_sm0.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 57 true kb.2 kb.1) = true := by decide

private def chk_57p_sm0 (j : ℕ) : Bool := checkDRChunk 57 true mac_57p ksB_57p_sm0 16 5 (j * 2 ^ 5)
private lemma dr_57p_sm0_ok : allTree chk_57p_sm0 0 0 = true := by decide

private def ksB_57p_sm1 : List (ℕ × ℕ) := [(34, 2), (35, 2), (36, 58), (37, 6), (38, 3), (39, 2), (40, 2), (41, 2), (42, 58), (43, 6), (44, 4), (45, 3), (46, 2), (47, 2), (48, 58), (49, 7), (50, 4), (51, 3), (52, 2), (53, 2), (54, 58), (55, 8), (56, 4), (57, 3), (58, 3), (59, 2), (60, 58), (61, 8), (62, 5), (63, 4), (64, 3), (65, 2)]
private lemma ksB_57p_sm1_sort : strictSorted (ksB_57p_sm1.map Prod.fst) = true := by decide
private lemma ksB_57p_sm1_ok : ksB_57p_sm1.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 57 true kb.2 kb.1) = true := by decide

private def chk_57p_sm1 (j : ℕ) : Bool := checkDRChunk 57 true mac_57p ksB_57p_sm1 16 5 (j * 2 ^ 5)
private lemma dr_57p_sm1_ok : allTree chk_57p_sm1 0 0 = true := by decide

private def ksB_57p_sm2 : List (ℕ × ℕ) := [(66, 58), (67, 9), (68, 5), (69, 4), (70, 3), (71, 3), (72, 58), (73, 10), (74, 6), (75, 4), (76, 3), (77, 3), (78, 58), (79, 10), (80, 6), (81, 4), (82, 3), (83, 3), (84, 58), (85, 11), (86, 6), (87, 5), (88, 4), (89, 3), (90, 58), (91, 12), (92, 7), (93, 5), (94, 4), (95, 3), (96, 58), (97, 12)]
private lemma ksB_57p_sm2_sort : strictSorted (ksB_57p_sm2.map Prod.fst) = true := by decide
private lemma ksB_57p_sm2_ok : ksB_57p_sm2.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 57 true kb.2 kb.1) = true := by decide

private def chk_57p_sm2 (j : ℕ) : Bool := checkDRChunk 57 true mac_57p ksB_57p_sm2 16 5 (j * 2 ^ 5)
private lemma dr_57p_sm2_ok : allTree chk_57p_sm2 0 0 = true := by decide

private def ksB_57p_sm3 : List (ℕ × ℕ) := [(98, 7), (99, 5), (100, 4), (101, 3), (102, 58), (103, 13), (104, 7), (105, 5), (106, 4), (107, 4), (108, 58), (109, 13), (110, 8), (111, 6), (112, 4), (113, 4), (114, 58), (115, 14), (116, 8), (117, 6), (118, 5), (119, 4), (120, 58), (121, 14), (122, 8), (123, 6), (124, 5), (125, 4), (126, 58), (127, 15), (128, 9), (129, 6)]
private lemma ksB_57p_sm3_sort : strictSorted (ksB_57p_sm3.map Prod.fst) = true := by decide
private lemma ksB_57p_sm3_ok : ksB_57p_sm3.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 57 true kb.2 kb.1) = true := by decide

private def chk_57p_sm3 (j : ℕ) : Bool := checkDRChunk 57 true mac_57p ksB_57p_sm3 16 5 (j * 2 ^ 5)
private lemma dr_57p_sm3_ok : allTree chk_57p_sm3 0 0 = true := by decide

private def ksB_57p_sm4 : List (ℕ × ℕ) := [(130, 5), (131, 4), (132, 58), (133, 15), (134, 9), (135, 7), (136, 5), (137, 4), (138, 58), (139, 16), (140, 9), (141, 7), (142, 5), (143, 5), (144, 58), (145, 16), (146, 10), (147, 7), (148, 6), (149, 5), (150, 58), (151, 17), (152, 10), (153, 7), (154, 6), (155, 5), (156, 58), (157, 17), (158, 10), (159, 8), (160, 6), (161, 5)]
private lemma ksB_57p_sm4_sort : strictSorted (ksB_57p_sm4.map Prod.fst) = true := by decide
private lemma ksB_57p_sm4_ok : ksB_57p_sm4.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 57 true kb.2 kb.1) = true := by decide

private def chk_57p_sm4 (j : ℕ) : Bool := checkDRChunk 57 true mac_57p ksB_57p_sm4 16 5 (j * 2 ^ 5)
private lemma dr_57p_sm4_ok : allTree chk_57p_sm4 0 0 = true := by decide

private def ksB_57p_sm5 : List (ℕ × ℕ) := [(162, 58), (163, 18), (164, 11), (165, 8), (166, 6), (167, 5), (168, 58), (169, 18), (170, 11), (171, 8), (172, 6), (173, 5), (174, 58), (175, 19), (176, 11), (177, 8), (178, 7), (179, 5), (180, 58), (181, 19), (182, 12), (183, 8), (184, 7), (185, 6), (186, 58), (187, 19), (188, 12), (189, 9), (190, 7), (191, 6), (192, 58), (193, 20)]
private lemma ksB_57p_sm5_sort : strictSorted (ksB_57p_sm5.map Prod.fst) = true := by decide
private lemma ksB_57p_sm5_ok : ksB_57p_sm5.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 57 true kb.2 kb.1) = true := by decide

private def chk_57p_sm5 (j : ℕ) : Bool := checkDRChunk 57 true mac_57p ksB_57p_sm5 16 5 (j * 2 ^ 5)
private lemma dr_57p_sm5_ok : allTree chk_57p_sm5 0 0 = true := by decide

private def ksB_57p_sm6 : List (ℕ × ℕ) := [(194, 12), (195, 9), (196, 7), (197, 6), (198, 58), (199, 20), (200, 12), (201, 9), (202, 7), (203, 6), (204, 58), (205, 21), (206, 13), (207, 9), (208, 7), (209, 6), (210, 58), (211, 21), (212, 13), (213, 10), (214, 8), (215, 6), (216, 58), (217, 21), (218, 13), (219, 10), (220, 8), (221, 6), (222, 58), (223, 22), (224, 14), (225, 10)]
private lemma ksB_57p_sm6_sort : strictSorted (ksB_57p_sm6.map Prod.fst) = true := by decide
private lemma ksB_57p_sm6_ok : ksB_57p_sm6.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 57 true kb.2 kb.1) = true := by decide

private def chk_57p_sm6 (j : ℕ) : Bool := checkDRChunk 57 true mac_57p ksB_57p_sm6 16 5 (j * 2 ^ 5)
private lemma dr_57p_sm6_ok : allTree chk_57p_sm6 0 0 = true := by decide

private def ksB_57p_sm7 : List (ℕ × ℕ) := [(226, 8), (227, 7), (228, 58), (229, 22), (230, 14), (231, 10), (232, 8), (233, 7), (234, 58), (235, 22), (236, 14), (237, 10), (238, 8), (239, 7), (240, 58), (241, 23), (242, 14), (243, 11), (244, 8), (245, 7), (246, 58), (247, 23), (248, 15), (249, 11), (250, 9)]
private lemma ksB_57p_sm7_sort : strictSorted (ksB_57p_sm7.map Prod.fst) = true := by decide
private lemma ksB_57p_sm7_ok : ksB_57p_sm7.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 57 true kb.2 kb.1) = true := by decide

private def chk_57p_sm7 (j : ℕ) : Bool := checkDRChunk 57 true mac_57p ksB_57p_sm7 16 5 (j * 2 ^ 5)
private lemma dr_57p_sm7_ok : allTree chk_57p_sm7 0 0 = true := by decide
private def cov_57p_fn : ℕ → Bool := checkKsCover 2 250 [ksB_57p_sm0, ksB_57p_sm1, ksB_57p_sm2, ksB_57p_sm3, ksB_57p_sm4, ksB_57p_sm5, ksB_57p_sm6, ksB_57p_sm7]
private lemma cov_57p_c0 : allTree cov_57p_fn 6 0 = true := by decide
private lemma cov_57p_c1 : allTree cov_57p_fn 6 64 = true := by decide
private lemma cov_57p_c2 : allTree cov_57p_fn 6 128 = true := by decide
private lemma cov_57p_c3 : allTree cov_57p_fn 6 192 = true := by decide
private lemma cov_57p_c4 : allTree cov_57p_fn 6 256 = true := by decide
private lemma cov_57p_c5 : allTree cov_57p_fn 6 320 = true := by decide
private lemma cov_57p_c6 : allTree cov_57p_fn 6 384 = true := by decide
private lemma cov_57p_c7 : allTree cov_57p_fn 6 448 = true := by decide

private lemma cov_57p_ok : allTree cov_57p_fn 9 0 = true := by
  have g0 := allTree_succ_intro cov_57p_c0 cov_57p_c1
  have g1 := allTree_succ_intro cov_57p_c2 cov_57p_c3
  have g2 := allTree_succ_intro cov_57p_c4 cov_57p_c5
  have g3 := allTree_succ_intro cov_57p_c6 cov_57p_c7
  exact allTree_succ_intro (allTree_succ_intro g0 g1) (allTree_succ_intro g2 g3)


private lemma dr_57p_range_empty :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 57 1 k → False := by
  intro k hk_lo hk_hi c
  obtain ⟨L, hL_mem, ⟨k', B⟩, hkb_mem, hfst⟩ :=
    checkKsCover_mem (sublists := [ksB_57p_sm0, ksB_57p_sm1, ksB_57p_sm2, ksB_57p_sm3, ksB_57p_sm4, ksB_57p_sm5, ksB_57p_sm6, ksB_57p_sm7]) cov_57p_ok hk_lo hk_hi (by omega)
  dsimp at hfst; subst hfst
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL_mem
  rcases hL_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkDRList_sound (a := 57) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := 1) (macT := mac_57p) (ksB := ksB_57p_sm0) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_57p check_mac_57p ksB_57p_sm0_sort ksB_57p_sm0_ok dr_57p_sm0_ok hkb_mem c
  · exact checkDRList_sound (a := 57) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := 1) (macT := mac_57p) (ksB := ksB_57p_sm1) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_57p check_mac_57p ksB_57p_sm1_sort ksB_57p_sm1_ok dr_57p_sm1_ok hkb_mem c
  · exact checkDRList_sound (a := 57) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := 1) (macT := mac_57p) (ksB := ksB_57p_sm2) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_57p check_mac_57p ksB_57p_sm2_sort ksB_57p_sm2_ok dr_57p_sm2_ok hkb_mem c
  · exact checkDRList_sound (a := 57) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := 1) (macT := mac_57p) (ksB := ksB_57p_sm3) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_57p check_mac_57p ksB_57p_sm3_sort ksB_57p_sm3_ok dr_57p_sm3_ok hkb_mem c
  · exact checkDRList_sound (a := 57) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := 1) (macT := mac_57p) (ksB := ksB_57p_sm4) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_57p check_mac_57p ksB_57p_sm4_sort ksB_57p_sm4_ok dr_57p_sm4_ok hkb_mem c
  · exact checkDRList_sound (a := 57) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := 1) (macT := mac_57p) (ksB := ksB_57p_sm5) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_57p check_mac_57p ksB_57p_sm5_sort ksB_57p_sm5_ok dr_57p_sm5_ok hkb_mem c
  · exact checkDRList_sound (a := 57) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := 1) (macT := mac_57p) (ksB := ksB_57p_sm6) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_57p check_mac_57p ksB_57p_sm6_sort ksB_57p_sm6_ok dr_57p_sm6_ok hkb_mem c
  · exact checkDRList_sound (a := 57) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := 1) (macT := mac_57p) (ksB := ksB_57p_sm7) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_57p check_mac_57p ksB_57p_sm7_sort ksB_57p_sm7_ok dr_57p_sm7_ok hkb_mem c

private def mac_57m (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) ((5, 1203384114, 4606255)) ((4, 21112002, 245905))) (cond (Nat.ble r 6) ((6, 68592894498, 1334662381)) ((6, 137185788996, 3741430609)))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) ((0, 256, 9)) ((3, 740772, 31777))) (cond (Nat.ble r 14) ((3, 370386, 18781)) ((2, 207936, 12169))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) ((2, 6498, 431)) ((4, 21112002, 1565405))) (cond (Nat.ble r 22) ((2, 103968, 8521)) ((3, 5926176, 532009)))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) ((1, 912, 89)) ((5, 1203384114, 126833635))) (cond (Nat.ble r 30) ((3, 740772, 83861)) ((3, 2963088, 358601)))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) ((2, 51984, 6697)) ((5, 1203384114, 164439599))) (cond (Nat.ble r 38) ((3, 2963088, 428041)) ((5, 1203384114, 183242581)))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) ((1, 456, 73)) ((2, 6498, 1091))) (cond (Nat.ble r 46) ((4, 21112002, 3709531)) ((3, 1481544, 271897))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) ((3, 370386, 70865)) ((4, 21112002, 4204405))) (cond (Nat.ble r 54) ((3, 1481544, 306617)) ((4, 84448008, 18137129)))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) ((2, 25992, 5785)) ((2, 51984, 11977))) (cond (Nat.ble r 62) ((4, 42224004, 10058077)) ((4, 84448008, 20776129))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) ((3, 1481544, 376057)) ((5, 1203384114, 314862613))) (cond (Nat.ble r 70) ((4, 84448008, 22755169)) ((6, 68592894498, 19018938929)))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) ((1, 228, 65)) ((3, 370386, 108485))) (cond (Nat.ble r 78) ((1, 3648, 1097)) ((3, 740772, 228545))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) ((3, 370386, 117163)) ((5, 1203384114, 390074113))) (cond (Nat.ble r 86) ((3, 740772, 245905)) ((4, 42224004, 14346565)))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) ((2, 12996, 4517)) ((3, 1481544, 526537))) (cond (Nat.ble r 94) ((3, 370386, 134527)) ((4, 42224004, 15666065)))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) ((3, 740772, 280625)) ((6, 68592894498, 26521280767))) (cond (Nat.ble r 102) ((4, 42224004, 16655585)) ((6, 68592894498, 27593050741)))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) ((2, 12996, 5329)) ((3, 370386, 154783))) (cond (Nat.ble r 110) ((2, 25992, 11065)) ((4, 42224004, 18305065))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) ((4, 21112002, 9317305)) ((2, 103968, 46697))) (cond (Nat.ble r 118) ((4, 42224004, 19294585)) ((5, 2406768228, 1118600233)))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) ((3, 740772, 350065)) ((3, 740772, 355865))) (cond (Nat.ble r 126) ((4, 21112002, 10307039)) ((5, 2406768228, 1193811733)))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) ((4, 42224004, 21273625)) ((3, 2963088, 1516057))) (cond (Nat.ble r 134) ((5, 2406768228, 1250214373)) ((7, 3909794986386, 2061528265549)))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) ((1, 114, 61)) ((4, 21112002, 11461645))) (cond (Nat.ble r 142) ((2, 12996, 7157)) ((3, 370386, 206869))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) ((1, 1824, 1033)) ((3, 1481544, 850625))) (cond (Nat.ble r 150) ((3, 370386, 215549)) ((4, 21112002, 12451283)))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) ((2, 6498, 3883)) ((4, 42224004, 25562305))) (cond (Nat.ble r 158) ((4, 21112002, 12946039)) ((4, 21112002, 13111033)))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) ((3, 370386, 232909)) ((4, 84448008, 53763625))) (cond (Nat.ble r 166) ((4, 21112002, 13605793)) ((4, 168896016, 110166265)))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) ((2, 6498, 4289)) ((1, 7296, 4873))) (cond (Nat.ble r 174) ((3, 740772, 500545)) ((4, 21112002, 14430533))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) ((2, 25992, 17969)) ((3, 740772, 517909))) (cond (Nat.ble r 182) ((4, 21112002, 14925293)) ((5, 1203384114, 860146145)))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) ((3, 370386, 267629)) ((3, 370386, 270529))) (cond (Nat.ble r 190) ((5, 1203384114, 888347251)) ((5, 1203384114, 897751895))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) ((4, 21112002, 15914813)) ((4, 42224004, 32159813))) (cond (Nat.ble r 198) ((5, 1203384114, 925953215)) ((5, 4813536456, 3741430609)))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) ((2, 6498, 5101)) ((2, 25992, 20609))) (cond (Nat.ble r 206) ((2, 6498, 5203)) ((4, 21112002, 17069533))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) ((2, 12996, 10609)) ((4, 42224004, 34798813))) (cond (Nat.ble r 214) ((4, 21112002, 17564293)) ((5, 1203384114, 1010569159)))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) ((3, 370386, 313927)) ((4, 21112002, 18059153))) (cond (Nat.ble r 222) ((2, 51984, 44873)) ((5, 1203384114, 1048174909)))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) ((4, 21112002, 18553813)) ((5, 2406768228, 2133955369))) (cond (Nat.ble r 230) ((5, 1203384114, 1076376229)) ((5, 2406768228, 2171561333)))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) ((3, 370386, 337069)) ((2, 12996, 11929))) (cond (Nat.ble r 238) ((3, 370386, 342869)) ((5, 1203384114, 1123386409))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) ((3, 740772, 697309)) ((3, 370386, 351551))) (cond (Nat.ble r 246) ((5, 1203384114, 1151587729)) ((6, 68592894498, 66176553889)))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) ((4, 21112002, 20532853)) ((4, 21112002, 20698153))) (cond (Nat.ble r 254) ((3, 1481544, 1464073)) ((6, 68592894498, 68320081639))))))))
private lemma check_mac_57m : checkMacTable 57 false mac_57m = true := by decide
private lemma hpow_57m : fastPowR 57 10 250 < (((2 ^ 256) ^ 2) ^ 2) ^ 2 := by decide


private def ksB_57m_sm0 : List (ℕ × ℕ) := [(2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (9, 1), (10, 1), (11, 2), (12, 1), (13, 1), (14, 1), (15, 1), (16, 2), (17, 3), (18, 1), (19, 1), (20, 1), (21, 2), (22, 2), (23, 4), (24, 1), (25, 1), (26, 2), (27, 2), (28, 3), (29, 5), (30, 1), (31, 1), (32, 2), (33, 2)]
private lemma ksB_57m_sm0_sort : strictSorted (ksB_57m_sm0.map Prod.fst) = true := by decide
private lemma ksB_57m_sm0_ok : ksB_57m_sm0.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 57 false kb.2 kb.1) = true := by decide

private def chk_57m_sm0 (j : ℕ) : Bool := checkDRChunk 57 false mac_57m ksB_57m_sm0 16 5 (j * 2 ^ 5)
private lemma dr_57m_sm0_ok : allTree chk_57m_sm0 0 0 = true := by decide

private def ksB_57m_sm1 : List (ℕ × ℕ) := [(34, 3), (35, 6), (36, 1), (37, 2), (38, 2), (39, 3), (40, 4), (41, 7), (42, 2), (43, 2), (44, 2), (45, 3), (46, 4), (47, 9), (48, 2), (49, 2), (50, 2), (51, 3), (52, 5), (53, 10), (54, 2), (55, 2), (56, 3), (57, 4), (58, 5), (59, 11), (60, 2), (61, 2), (62, 3), (63, 4), (64, 6), (65, 12)]
private lemma ksB_57m_sm1_sort : strictSorted (ksB_57m_sm1.map Prod.fst) = true := by decide
private lemma ksB_57m_sm1_ok : ksB_57m_sm1.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 57 false kb.2 kb.1) = true := by decide

private def chk_57m_sm1 (j : ℕ) : Bool := checkDRChunk 57 false mac_57m ksB_57m_sm1 16 5 (j * 2 ^ 5)
private lemma dr_57m_sm1_ok : allTree chk_57m_sm1 0 0 = true := by decide

private def ksB_57m_sm2 : List (ℕ × ℕ) := [(66, 2), (67, 3), (68, 3), (69, 4), (70, 6), (71, 14), (72, 2), (73, 3), (74, 3), (75, 5), (76, 7), (77, 15), (78, 3), (79, 3), (80, 4), (81, 5), (82, 7), (83, 17), (84, 3), (85, 3), (86, 4), (87, 5), (88, 8), (89, 18), (90, 3), (91, 3), (92, 4), (93, 6), (94, 9), (95, 20), (96, 3), (97, 4)]
private lemma ksB_57m_sm2_sort : strictSorted (ksB_57m_sm2.map Prod.fst) = true := by decide
private lemma ksB_57m_sm2_ok : ksB_57m_sm2.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 57 false kb.2 kb.1) = true := by decide

private def chk_57m_sm2 (j : ℕ) : Bool := checkDRChunk 57 false mac_57m ksB_57m_sm2 16 5 (j * 2 ^ 5)
private lemma dr_57m_sm2_ok : allTree chk_57m_sm2 0 0 = true := by decide

private def ksB_57m_sm3 : List (ℕ × ℕ) := [(98, 4), (99, 6), (100, 9), (101, 21), (102, 3), (103, 4), (104, 5), (105, 6), (106, 10), (107, 23), (108, 3), (109, 4), (110, 5), (111, 7), (112, 11), (113, 25), (114, 4), (115, 4), (116, 5), (117, 7), (118, 11), (119, 27), (120, 4), (121, 4), (122, 6), (123, 7), (124, 12), (125, 29), (126, 4), (127, 5), (128, 6), (129, 8)]
private lemma ksB_57m_sm3_sort : strictSorted (ksB_57m_sm3.map Prod.fst) = true := by decide
private lemma ksB_57m_sm3_ok : ksB_57m_sm3.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 57 false kb.2 kb.1) = true := by decide

private def chk_57m_sm3 (j : ℕ) : Bool := checkDRChunk 57 false mac_57m ksB_57m_sm3 16 5 (j * 2 ^ 5)
private lemma dr_57m_sm3_ok : allTree chk_57m_sm3 0 0 = true := by decide

private def ksB_57m_sm4 : List (ℕ × ℕ) := [(130, 12), (131, 31), (132, 4), (133, 5), (134, 6), (135, 8), (136, 13), (137, 33), (138, 4), (139, 5), (140, 6), (141, 9), (142, 14), (143, 36), (144, 4), (145, 5), (146, 7), (147, 9), (148, 15), (149, 38), (150, 5), (151, 5), (152, 7), (153, 9), (154, 15), (155, 41), (156, 5), (157, 6), (158, 7), (159, 10), (160, 16), (161, 43)]
private lemma ksB_57m_sm4_sort : strictSorted (ksB_57m_sm4.map Prod.fst) = true := by decide
private lemma ksB_57m_sm4_ok : ksB_57m_sm4.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 57 false kb.2 kb.1) = true := by decide

private def chk_57m_sm4 (j : ℕ) : Bool := checkDRChunk 57 false mac_57m ksB_57m_sm4 16 5 (j * 2 ^ 5)
private lemma dr_57m_sm4_ok : allTree chk_57m_sm4 0 0 = true := by decide

private def ksB_57m_sm5 : List (ℕ × ℕ) := [(162, 5), (163, 6), (164, 7), (165, 10), (166, 17), (167, 46), (168, 5), (169, 6), (170, 8), (171, 11), (172, 17), (173, 49), (174, 5), (175, 6), (176, 8), (177, 11), (178, 18), (179, 52), (180, 5), (181, 7), (182, 8), (183, 12), (184, 19), (185, 56), (186, 6), (187, 7), (188, 9), (189, 12), (190, 20), (191, 59), (192, 6), (193, 7)]
private lemma ksB_57m_sm5_sort : strictSorted (ksB_57m_sm5.map Prod.fst) = true := by decide
private lemma ksB_57m_sm5_ok : ksB_57m_sm5.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 57 false kb.2 kb.1) = true := by decide

private def chk_57m_sm5 (j : ℕ) : Bool := checkDRChunk 57 false mac_57m ksB_57m_sm5 16 5 (j * 2 ^ 5)
private lemma dr_57m_sm5_ok : allTree chk_57m_sm5 0 0 = true := by decide

private def ksB_57m_sm6 : List (ℕ × ℕ) := [(194, 9), (195, 12), (196, 21), (197, 63), (198, 6), (199, 7), (200, 9), (201, 13), (202, 21), (203, 68), (204, 6), (205, 7), (206, 10), (207, 13), (208, 22), (209, 72), (210, 6), (211, 8), (212, 10), (213, 14), (214, 23), (215, 77), (216, 7), (217, 8), (218, 10), (219, 14), (220, 24), (221, 82), (222, 7), (223, 8), (224, 11), (225, 15)]
private lemma ksB_57m_sm6_sort : strictSorted (ksB_57m_sm6.map Prod.fst) = true := by decide
private lemma ksB_57m_sm6_ok : ksB_57m_sm6.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 1 * 2 ^ 5)) &&
    checkBmin2048 57 false kb.2 kb.1) = true := by decide

private def chk_57m_sm6 (j : ℕ) : Bool := checkDRChunk 57 false mac_57m ksB_57m_sm6 16 5 (j * 2 ^ 5)
private lemma dr_57m_sm6_c_0 : allTree chk_57m_sm6 0 0 = true := by decide
private lemma dr_57m_sm6_c_1 : allTree chk_57m_sm6 0 1 = true := by decide
private lemma dr_57m_sm6_chunks_ok : allTree chk_57m_sm6 1 0 = true := by
  have n_d1_0 : allTree chk_57m_sm6 1 0 = true := allTree_succ_intro dr_57m_sm6_c_0 dr_57m_sm6_c_1
  exact n_d1_0

private def ksB_57m_sm7 : List (ℕ × ℕ) := [(226, 25), (227, 88), (228, 7), (229, 8), (230, 11), (231, 15), (232, 26), (233, 94), (234, 7), (235, 9), (236, 11), (237, 16), (238, 27), (239, 100), (240, 7), (241, 9), (242, 11), (243, 16), (244, 28), (245, 107), (246, 7), (247, 9), (248, 12), (249, 17), (250, 29)]
private lemma ksB_57m_sm7_sort : strictSorted (ksB_57m_sm7.map Prod.fst) = true := by decide
private lemma ksB_57m_sm7_ok : ksB_57m_sm7.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 1 * 2 ^ 5)) &&
    checkBmin2048 57 false kb.2 kb.1) = true := by decide

private def chk_57m_sm7 (j : ℕ) : Bool := checkDRChunk 57 false mac_57m ksB_57m_sm7 16 5 (j * 2 ^ 5)
private lemma dr_57m_sm7_c_0 : allTree chk_57m_sm7 0 0 = true := by decide
private lemma dr_57m_sm7_c_1 : allTree chk_57m_sm7 0 1 = true := by decide
private lemma dr_57m_sm7_chunks_ok : allTree chk_57m_sm7 1 0 = true := by
  have n_d1_0 : allTree chk_57m_sm7 1 0 = true := allTree_succ_intro dr_57m_sm7_c_0 dr_57m_sm7_c_1
  exact n_d1_0
private def cov_57m_fn : ℕ → Bool := checkKsCover 2 250 [ksB_57m_sm0, ksB_57m_sm1, ksB_57m_sm2, ksB_57m_sm3, ksB_57m_sm4, ksB_57m_sm5, ksB_57m_sm6, ksB_57m_sm7]
private lemma cov_57m_c0 : allTree cov_57m_fn 6 0 = true := by decide
private lemma cov_57m_c1 : allTree cov_57m_fn 6 64 = true := by decide
private lemma cov_57m_c2 : allTree cov_57m_fn 6 128 = true := by decide
private lemma cov_57m_c3 : allTree cov_57m_fn 6 192 = true := by decide
private lemma cov_57m_c4 : allTree cov_57m_fn 6 256 = true := by decide
private lemma cov_57m_c5 : allTree cov_57m_fn 6 320 = true := by decide
private lemma cov_57m_c6 : allTree cov_57m_fn 6 384 = true := by decide
private lemma cov_57m_c7 : allTree cov_57m_fn 6 448 = true := by decide

private lemma cov_57m_ok : allTree cov_57m_fn 9 0 = true := by
  have g0 := allTree_succ_intro cov_57m_c0 cov_57m_c1
  have g1 := allTree_succ_intro cov_57m_c2 cov_57m_c3
  have g2 := allTree_succ_intro cov_57m_c4 cov_57m_c5
  have g3 := allTree_succ_intro cov_57m_c6 cov_57m_c7
  exact allTree_succ_intro (allTree_succ_intro g0 g1) (allTree_succ_intro g2 g3)


private lemma dr_57m_range_empty :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 57 (-1) k → False := by
  intro k hk_lo hk_hi c
  obtain ⟨L, hL_mem, ⟨k', B⟩, hkb_mem, hfst⟩ :=
    checkKsCover_mem (sublists := [ksB_57m_sm0, ksB_57m_sm1, ksB_57m_sm2, ksB_57m_sm3, ksB_57m_sm4, ksB_57m_sm5, ksB_57m_sm6, ksB_57m_sm7]) cov_57m_ok hk_lo hk_hi (by omega)
  dsimp at hfst; subst hfst
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL_mem
  rcases hL_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkDRList_sound (a := 57) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := (-1)) (macT := mac_57m) (ksB := ksB_57m_sm0) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_57m check_mac_57m ksB_57m_sm0_sort ksB_57m_sm0_ok dr_57m_sm0_ok hkb_mem c
  · exact checkDRList_sound (a := 57) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := (-1)) (macT := mac_57m) (ksB := ksB_57m_sm1) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_57m check_mac_57m ksB_57m_sm1_sort ksB_57m_sm1_ok dr_57m_sm1_ok hkb_mem c
  · exact checkDRList_sound (a := 57) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := (-1)) (macT := mac_57m) (ksB := ksB_57m_sm2) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_57m check_mac_57m ksB_57m_sm2_sort ksB_57m_sm2_ok dr_57m_sm2_ok hkb_mem c
  · exact checkDRList_sound (a := 57) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := (-1)) (macT := mac_57m) (ksB := ksB_57m_sm3) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_57m check_mac_57m ksB_57m_sm3_sort ksB_57m_sm3_ok dr_57m_sm3_ok hkb_mem c
  · exact checkDRList_sound (a := 57) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := (-1)) (macT := mac_57m) (ksB := ksB_57m_sm4) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_57m check_mac_57m ksB_57m_sm4_sort ksB_57m_sm4_ok dr_57m_sm4_ok hkb_mem c
  · exact checkDRList_sound (a := 57) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := (-1)) (macT := mac_57m) (ksB := ksB_57m_sm5) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_57m check_mac_57m ksB_57m_sm5_sort ksB_57m_sm5_ok dr_57m_sm5_ok hkb_mem c
  · exact checkDRList_sound (a := 57) (k_hi := 250) (dOdd := 5) (dChunks := 1)
      (b := (-1)) (macT := mac_57m) (ksB := ksB_57m_sm6) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_57m check_mac_57m ksB_57m_sm6_sort ksB_57m_sm6_ok dr_57m_sm6_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 57) (k_hi := 250) (dOdd := 5) (dChunks := 1)
      (b := (-1)) (macT := mac_57m) (ksB := ksB_57m_sm7) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_57m check_mac_57m ksB_57m_sm7_sort ksB_57m_sm7_ok dr_57m_sm7_chunks_ok hkb_mem c

private def mac_59p (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) ((3, 3286064, 13069)) ((5, 1429848598, 16854147))) (cond (Nat.ble r 6) ((2, 13924, 273)) ((4, 24234722, 664329)))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) ((2, 27848, 981)) ((2, 55696, 2397))) (cond (Nat.ble r 14) ((0, 256, 13)) ((2, 222784, 13069))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) ((2, 111392, 7405)) ((5, 1429848598, 106219677))) (cond (Nat.ble r 22) ((2, 55696, 4573)) ((5, 2859697196, 257121897)))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) ((4, 24234722, 2368393)) ((3, 821516, 86701))) (cond (Nat.ble r 30) ((2, 27848, 3157)) ((5, 1429848598, 173243721)))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) ((5, 1429848598, 184417731)) ((3, 821516, 112373))) (cond (Nat.ble r 38) ((3, 821516, 118797)) ((4, 96938888, 14774677)))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) ((3, 410758, 65815)) ((4, 48469444, 8144685))) (cond (Nat.ble r 46) ((2, 13924, 2449)) ((4, 48469444, 8902009))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) ((4, 48469444, 9280789)) ((6, 84361067282, 16812094339))) (cond (Nat.ble r 54) ((4, 48469444, 10038349)) ((5, 5719394392, 1229168093)))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) ((3, 410758, 91487)) ((2, 6962, 1605))) (cond (Nat.ble r 62) ((3, 410758, 97911)) ((4, 48469444, 11931349))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) ((4, 48469444, 12310129)) ((3, 1643032, 430125))) (cond (Nat.ble r 70) ((2, 6962, 1877)) ((5, 1429848598, 396657561)))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) ((4, 24234722, 6912411)) ((4, 24234722, 7101683))) (cond (Nat.ble r 78) ((2, 6962, 2095)) ((4, 24234722, 7480345))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) ((4, 24234722, 7669735)) ((3, 3286064, 1065629))) (cond (Nat.ble r 86) ((4, 24234722, 8048515)) ((4, 193877776, 65901437)))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) ((5, 1429848598, 497197337)) ((2, 27848, 9901))) (cond (Nat.ble r 94) ((4, 24234722, 8806075)) ((5, 2859697196, 1061411741)))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) ((5, 2859697196, 1083759761)) ((2, 111392, 43085))) (cond (Nat.ble r 102) ((2, 27848, 10989)) ((6, 84361067282, 33947929495)))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) ((1, 3776, 1549)) ((4, 24234722, 10131023))) (cond (Nat.ble r 110) ((2, 6962, 2965)) ((4, 24234722, 10509685))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) ((4, 24234722, 10699075)) ((5, 1429848598, 642412901))) (cond (Nat.ble r 118) ((4, 24234722, 11077855)) ((6, 168722134564, 78440992385)))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) ((3, 821516, 388353)) ((3, 410758, 197385))) (cond (Nat.ble r 126) ((1, 944, 461)) ((4, 24234722, 12024355)))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) ((4, 24234722, 12213745)) ((4, 48469444, 24806049))) (cond (Nat.ble r 134) ((3, 410758, 213433)) ((3, 6572128, 3466221)))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) ((3, 410758, 219849)) ((3, 410758, 223057))) (cond (Nat.ble r 142) ((1, 118, 65)) ((3, 410758, 229475))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) ((3, 410758, 232685)) ((4, 48469444, 27835389))) (cond (Nat.ble r 150) ((3, 410758, 239105)) ((6, 84361067282, 49765629603)))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) ((3, 1643032, 982085)) ((4, 24234722, 14675041))) (cond (Nat.ble r 158) ((3, 410758, 251945)) ((4, 96938888, 60214781)))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) ((4, 96938888, 60972341)) ((4, 24234722, 15432365))) (cond (Nat.ble r 166) ((4, 24234722, 15621873)) ((5, 1429848598, 932850785)))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) ((2, 13924, 9193)) ((5, 1429848598, 955192507))) (cond (Nat.ble r 174) ((3, 410758, 277625)) ((5, 1429848598, 977533565))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) ((5, 1429848598, 988707575)) ((5, 2859697196, 1999750101))) (cond (Nat.ble r 182) ((5, 1429848598, 1011055595)) ((6, 84361067282, 60310763013)))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) ((2, 55696, 40253)) ((1, 7552, 5517))) (cond (Nat.ble r 190) ((2, 13924, 10281)) ((5, 1429848598, 1066899095))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) ((5, 1429848598, 1078073105)) ((4, 24234722, 18461705))) (cond (Nat.ble r 198) ((1, 1888, 1453)) ((4, 48469444, 37680741)))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) ((3, 821516, 645077)) ((3, 821516, 651493))) (cond (Nat.ble r 206) ((1, 236, 189)) ((3, 821516, 664329))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) ((3, 821516, 670749)) ((4, 24234722, 19976375))) (cond (Nat.ble r 214) ((3, 821516, 683589)) ((5, 1429848598, 1200947397)))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) ((4, 48469444, 41088869)) ((3, 410758, 351419))) (cond (Nat.ble r 222) ((3, 821516, 709269)) ((6, 84361067282, 73492180001)))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) ((6, 84361067282, 74151446591)) ((3, 410758, 364255))) (cond (Nat.ble r 230) ((3, 410758, 367467)) ((5, 2859697196, 2580625869)))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) ((2, 6962, 6337)) ((3, 1643032, 1508365))) (cond (Nat.ble r 238) ((1, 472, 437)) ((3, 1643032, 1534037))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) ((3, 1643032, 1546877)) ((4, 96938888, 92022861))) (cond (Nat.ble r 246) ((3, 1643032, 1572557)) ((7, 4977302969638, 4802660760177)))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) ((4, 24234722, 23573775)) ((2, 13924, 13653))) (cond (Nat.ble r 254) ((2, 6962, 6881)) ((3, 3286064, 3273453))))))))
private lemma check_mac_59p : checkMacTable 59 true mac_59p = true := by decide
private lemma hpow_59p : fastPowR 59 10 250 < (((2 ^ 256) ^ 2) ^ 2) ^ 2 := by decide


private def ksB_59p_big : List (ℕ × ℕ) := [(179, 635), (196, 2443)]
private lemma ksB_59p_big_sort : strictSorted (ksB_59p_big.map Prod.fst) = true := by decide
private lemma ksB_59p_big_ok : ksB_59p_big.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 6 * 2 ^ 5)) &&
    checkBmin2048 59 true kb.2 kb.1) = true := by decide

private def chk_59p_big (j : ℕ) : Bool := checkDRChunk 59 true mac_59p ksB_59p_big 16 5 (j * 2 ^ 5)
private lemma dr_59p_big_c_0 : allTree chk_59p_big 0 0 = true := by decide
private lemma dr_59p_big_c_1 : allTree chk_59p_big 0 1 = true := by decide
private lemma dr_59p_big_c_2 : allTree chk_59p_big 0 2 = true := by decide
private lemma dr_59p_big_c_3 : allTree chk_59p_big 0 3 = true := by decide
private lemma dr_59p_big_c_4 : allTree chk_59p_big 0 4 = true := by decide
private lemma dr_59p_big_c_5 : allTree chk_59p_big 0 5 = true := by decide
private lemma dr_59p_big_c_6 : allTree chk_59p_big 0 6 = true := by decide
private lemma dr_59p_big_c_7 : allTree chk_59p_big 0 7 = true := by decide
private lemma dr_59p_big_c_8 : allTree chk_59p_big 0 8 = true := by decide
private lemma dr_59p_big_c_9 : allTree chk_59p_big 0 9 = true := by decide
private lemma dr_59p_big_c_10 : allTree chk_59p_big 0 10 = true := by decide
private lemma dr_59p_big_c_11 : allTree chk_59p_big 0 11 = true := by decide
private lemma dr_59p_big_c_12 : allTree chk_59p_big 0 12 = true := by decide
private lemma dr_59p_big_c_13 : allTree chk_59p_big 0 13 = true := by decide
private lemma dr_59p_big_c_14 : allTree chk_59p_big 0 14 = true := by decide
private lemma dr_59p_big_c_15 : allTree chk_59p_big 0 15 = true := by decide
private lemma dr_59p_big_c_16 : allTree chk_59p_big 0 16 = true := by decide
private lemma dr_59p_big_c_17 : allTree chk_59p_big 0 17 = true := by decide
private lemma dr_59p_big_c_18 : allTree chk_59p_big 0 18 = true := by decide
private lemma dr_59p_big_c_19 : allTree chk_59p_big 0 19 = true := by decide
private lemma dr_59p_big_c_20 : allTree chk_59p_big 0 20 = true := by decide
private lemma dr_59p_big_c_21 : allTree chk_59p_big 0 21 = true := by decide
private lemma dr_59p_big_c_22 : allTree chk_59p_big 0 22 = true := by decide
private lemma dr_59p_big_c_23 : allTree chk_59p_big 0 23 = true := by decide
private lemma dr_59p_big_c_24 : allTree chk_59p_big 0 24 = true := by decide
private lemma dr_59p_big_c_25 : allTree chk_59p_big 0 25 = true := by decide
private lemma dr_59p_big_c_26 : allTree chk_59p_big 0 26 = true := by decide
private lemma dr_59p_big_c_27 : allTree chk_59p_big 0 27 = true := by decide
private lemma dr_59p_big_c_28 : allTree chk_59p_big 0 28 = true := by decide
private lemma dr_59p_big_c_29 : allTree chk_59p_big 0 29 = true := by decide
private lemma dr_59p_big_c_30 : allTree chk_59p_big 0 30 = true := by decide
private lemma dr_59p_big_c_31 : allTree chk_59p_big 0 31 = true := by decide
private lemma dr_59p_big_c_32 : allTree chk_59p_big 0 32 = true := by decide
private lemma dr_59p_big_c_33 : allTree chk_59p_big 0 33 = true := by decide
private lemma dr_59p_big_c_34 : allTree chk_59p_big 0 34 = true := by decide
private lemma dr_59p_big_c_35 : allTree chk_59p_big 0 35 = true := by decide
private lemma dr_59p_big_c_36 : allTree chk_59p_big 0 36 = true := by decide
private lemma dr_59p_big_c_37 : allTree chk_59p_big 0 37 = true := by decide
private lemma dr_59p_big_c_38 : allTree chk_59p_big 0 38 = true := by decide
private lemma dr_59p_big_emp_d0_39 : allTree chk_59p_big 0 39 = true := by decide
private lemma dr_59p_big_emp_d3_40 : allTree chk_59p_big 3 40 = true := by decide
private lemma dr_59p_big_emp_d4_48 : allTree chk_59p_big 4 48 = true := by decide
private lemma dr_59p_big_chunks_ok : allTree chk_59p_big 6 0 = true := by
  have n_d1_0 : allTree chk_59p_big 1 0 = true := allTree_succ_intro dr_59p_big_c_0 dr_59p_big_c_1
  have n_d1_2 : allTree chk_59p_big 1 2 = true := allTree_succ_intro dr_59p_big_c_2 dr_59p_big_c_3
  have n_d2_0 : allTree chk_59p_big 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_59p_big 1 4 = true := allTree_succ_intro dr_59p_big_c_4 dr_59p_big_c_5
  have n_d1_6 : allTree chk_59p_big 1 6 = true := allTree_succ_intro dr_59p_big_c_6 dr_59p_big_c_7
  have n_d2_4 : allTree chk_59p_big 2 4 = true := allTree_succ_intro n_d1_4 n_d1_6
  have n_d3_0 : allTree chk_59p_big 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  have n_d1_8 : allTree chk_59p_big 1 8 = true := allTree_succ_intro dr_59p_big_c_8 dr_59p_big_c_9
  have n_d1_10 : allTree chk_59p_big 1 10 = true := allTree_succ_intro dr_59p_big_c_10 dr_59p_big_c_11
  have n_d2_8 : allTree chk_59p_big 2 8 = true := allTree_succ_intro n_d1_8 n_d1_10
  have n_d1_12 : allTree chk_59p_big 1 12 = true := allTree_succ_intro dr_59p_big_c_12 dr_59p_big_c_13
  have n_d1_14 : allTree chk_59p_big 1 14 = true := allTree_succ_intro dr_59p_big_c_14 dr_59p_big_c_15
  have n_d2_12 : allTree chk_59p_big 2 12 = true := allTree_succ_intro n_d1_12 n_d1_14
  have n_d3_8 : allTree chk_59p_big 3 8 = true := allTree_succ_intro n_d2_8 n_d2_12
  have n_d4_0 : allTree chk_59p_big 4 0 = true := allTree_succ_intro n_d3_0 n_d3_8
  have n_d1_16 : allTree chk_59p_big 1 16 = true := allTree_succ_intro dr_59p_big_c_16 dr_59p_big_c_17
  have n_d1_18 : allTree chk_59p_big 1 18 = true := allTree_succ_intro dr_59p_big_c_18 dr_59p_big_c_19
  have n_d2_16 : allTree chk_59p_big 2 16 = true := allTree_succ_intro n_d1_16 n_d1_18
  have n_d1_20 : allTree chk_59p_big 1 20 = true := allTree_succ_intro dr_59p_big_c_20 dr_59p_big_c_21
  have n_d1_22 : allTree chk_59p_big 1 22 = true := allTree_succ_intro dr_59p_big_c_22 dr_59p_big_c_23
  have n_d2_20 : allTree chk_59p_big 2 20 = true := allTree_succ_intro n_d1_20 n_d1_22
  have n_d3_16 : allTree chk_59p_big 3 16 = true := allTree_succ_intro n_d2_16 n_d2_20
  have n_d1_24 : allTree chk_59p_big 1 24 = true := allTree_succ_intro dr_59p_big_c_24 dr_59p_big_c_25
  have n_d1_26 : allTree chk_59p_big 1 26 = true := allTree_succ_intro dr_59p_big_c_26 dr_59p_big_c_27
  have n_d2_24 : allTree chk_59p_big 2 24 = true := allTree_succ_intro n_d1_24 n_d1_26
  have n_d1_28 : allTree chk_59p_big 1 28 = true := allTree_succ_intro dr_59p_big_c_28 dr_59p_big_c_29
  have n_d1_30 : allTree chk_59p_big 1 30 = true := allTree_succ_intro dr_59p_big_c_30 dr_59p_big_c_31
  have n_d2_28 : allTree chk_59p_big 2 28 = true := allTree_succ_intro n_d1_28 n_d1_30
  have n_d3_24 : allTree chk_59p_big 3 24 = true := allTree_succ_intro n_d2_24 n_d2_28
  have n_d4_16 : allTree chk_59p_big 4 16 = true := allTree_succ_intro n_d3_16 n_d3_24
  have n_d5_0 : allTree chk_59p_big 5 0 = true := allTree_succ_intro n_d4_0 n_d4_16
  have n_d1_32 : allTree chk_59p_big 1 32 = true := allTree_succ_intro dr_59p_big_c_32 dr_59p_big_c_33
  have n_d1_34 : allTree chk_59p_big 1 34 = true := allTree_succ_intro dr_59p_big_c_34 dr_59p_big_c_35
  have n_d2_32 : allTree chk_59p_big 2 32 = true := allTree_succ_intro n_d1_32 n_d1_34
  have n_d1_36 : allTree chk_59p_big 1 36 = true := allTree_succ_intro dr_59p_big_c_36 dr_59p_big_c_37
  have n_d1_38 : allTree chk_59p_big 1 38 = true := allTree_succ_intro dr_59p_big_c_38 dr_59p_big_emp_d0_39
  have n_d2_36 : allTree chk_59p_big 2 36 = true := allTree_succ_intro n_d1_36 n_d1_38
  have n_d3_32 : allTree chk_59p_big 3 32 = true := allTree_succ_intro n_d2_32 n_d2_36
  have n_d4_32 : allTree chk_59p_big 4 32 = true := allTree_succ_intro n_d3_32 dr_59p_big_emp_d3_40
  have n_d5_32 : allTree chk_59p_big 5 32 = true := allTree_succ_intro n_d4_32 dr_59p_big_emp_d4_48
  have n_d6_0 : allTree chk_59p_big 6 0 = true := allTree_succ_intro n_d5_0 n_d5_32
  exact n_d6_0

private def ksB_59p_sm0 : List (ℕ × ℕ) := [(2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (9, 4), (10, 2), (11, 1), (12, 1), (13, 1), (14, 1), (15, 1), (16, 1), (17, 1), (18, 4), (19, 3), (20, 2), (21, 2), (22, 1), (23, 1), (24, 1), (25, 1), (26, 13), (27, 4), (28, 3), (29, 2), (30, 2), (31, 2), (32, 2), (33, 1)]
private lemma ksB_59p_sm0_sort : strictSorted (ksB_59p_sm0.map Prod.fst) = true := by decide
private lemma ksB_59p_sm0_ok : ksB_59p_sm0.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 59 true kb.2 kb.1) = true := by decide

private def chk_59p_sm0 (j : ℕ) : Bool := checkDRChunk 59 true mac_59p ksB_59p_sm0 16 5 (j * 2 ^ 5)
private lemma dr_59p_sm0_ok : allTree chk_59p_sm0 0 0 = true := by decide

private def ksB_59p_sm1 : List (ℕ × ℕ) := [(34, 1), (35, 8), (36, 4), (37, 3), (38, 3), (39, 2), (40, 2), (41, 2), (42, 2), (43, 23), (44, 7), (45, 4), (46, 3), (47, 3), (48, 2), (49, 2), (50, 2), (51, 2), (52, 13), (53, 6), (54, 4), (55, 3), (56, 3), (57, 3), (58, 2), (59, 2), (60, 36), (61, 10), (62, 6), (63, 4), (64, 4), (65, 3)]
private lemma ksB_59p_sm1_sort : strictSorted (ksB_59p_sm1.map Prod.fst) = true := by decide
private lemma ksB_59p_sm1_ok : ksB_59p_sm1.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 0 * 2 ^ 5)) &&
    checkBmin2048 59 true kb.2 kb.1) = true := by decide

private def chk_59p_sm1 (j : ℕ) : Bool := checkDRChunk 59 true mac_59p ksB_59p_sm1 16 5 (j * 2 ^ 5)
private lemma dr_59p_sm1_ok : allTree chk_59p_sm1 0 0 = true := by decide

private def ksB_59p_sm2 : List (ℕ × ℕ) := [(66, 3), (67, 2), (68, 2), (69, 18), (70, 8), (71, 6), (72, 4), (73, 4), (74, 3), (75, 3), (76, 3), (77, 52), (78, 13), (79, 8), (80, 6), (81, 4), (82, 4), (83, 3), (84, 3), (85, 3), (86, 23), (87, 11), (88, 7), (89, 5), (90, 4), (91, 4), (92, 3), (93, 3), (94, 73), (95, 16), (96, 9), (97, 7)]
private lemma ksB_59p_sm2_sort : strictSorted (ksB_59p_sm2.map Prod.fst) = true := by decide
private lemma ksB_59p_sm2_ok : ksB_59p_sm2.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 1 * 2 ^ 5)) &&
    checkBmin2048 59 true kb.2 kb.1) = true := by decide

private def chk_59p_sm2 (j : ℕ) : Bool := checkDRChunk 59 true mac_59p ksB_59p_sm2 16 5 (j * 2 ^ 5)
private lemma dr_59p_sm2_c_0 : allTree chk_59p_sm2 0 0 = true := by decide
private lemma dr_59p_sm2_c_1 : allTree chk_59p_sm2 0 1 = true := by decide
private lemma dr_59p_sm2_chunks_ok : allTree chk_59p_sm2 1 0 = true := by
  have n_d1_0 : allTree chk_59p_sm2 1 0 = true := allTree_succ_intro dr_59p_sm2_c_0 dr_59p_sm2_c_1
  exact n_d1_0

private def ksB_59p_sm3 : List (ℕ × ℕ) := [(98, 5), (99, 4), (100, 4), (101, 3), (102, 3), (103, 29), (104, 13), (105, 8), (106, 6), (107, 5), (108, 4), (109, 4), (110, 3), (111, 102), (112, 20), (113, 11), (114, 8), (115, 6), (116, 5), (117, 4), (118, 4), (119, 4), (120, 36), (121, 15), (122, 10), (123, 7), (124, 6), (125, 5), (126, 4), (127, 4), (128, 145), (129, 23)]
private lemma ksB_59p_sm3_sort : strictSorted (ksB_59p_sm3.map Prod.fst) = true := by decide
private lemma ksB_59p_sm3_ok : ksB_59p_sm3.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 59 true kb.2 kb.1) = true := by decide

private def chk_59p_sm3 (j : ℕ) : Bool := checkDRChunk 59 true mac_59p ksB_59p_sm3 16 5 (j * 2 ^ 5)
private lemma dr_59p_sm3_c_0 : allTree chk_59p_sm3 0 0 = true := by decide
private lemma dr_59p_sm3_c_1 : allTree chk_59p_sm3 0 1 = true := by decide
private lemma dr_59p_sm3_c_2 : allTree chk_59p_sm3 0 2 = true := by decide
private lemma dr_59p_sm3_emp_d0_3 : allTree chk_59p_sm3 0 3 = true := by decide
private lemma dr_59p_sm3_chunks_ok : allTree chk_59p_sm3 2 0 = true := by
  have n_d1_0 : allTree chk_59p_sm3 1 0 = true := allTree_succ_intro dr_59p_sm3_c_0 dr_59p_sm3_c_1
  have n_d1_2 : allTree chk_59p_sm3 1 2 = true := allTree_succ_intro dr_59p_sm3_c_2 dr_59p_sm3_emp_d0_3
  have n_d2_0 : allTree chk_59p_sm3 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0

private def ksB_59p_sm4 : List (ℕ × ℕ) := [(130, 13), (131, 9), (132, 7), (133, 6), (134, 5), (135, 4), (136, 4), (137, 43), (138, 18), (139, 11), (140, 8), (141, 7), (142, 6), (143, 5), (144, 4), (145, 212), (146, 27), (147, 15), (148, 10), (149, 8), (150, 7), (151, 6), (152, 5), (153, 4), (154, 52), (155, 20), (156, 13), (157, 10), (158, 8), (159, 6), (160, 6), (161, 5)]
private lemma ksB_59p_sm4_sort : strictSorted (ksB_59p_sm4.map Prod.fst) = true := by decide
private lemma ksB_59p_sm4_ok : ksB_59p_sm4.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 2 * 2 ^ 5)) &&
    checkBmin2048 59 true kb.2 kb.1) = true := by decide

private def chk_59p_sm4 (j : ℕ) : Bool := checkDRChunk 59 true mac_59p ksB_59p_sm4 16 5 (j * 2 ^ 5)
private lemma dr_59p_sm4_c_0 : allTree chk_59p_sm4 0 0 = true := by decide
private lemma dr_59p_sm4_c_1 : allTree chk_59p_sm4 0 1 = true := by decide
private lemma dr_59p_sm4_c_2 : allTree chk_59p_sm4 0 2 = true := by decide
private lemma dr_59p_sm4_c_3 : allTree chk_59p_sm4 0 3 = true := by decide
private lemma dr_59p_sm4_chunks_ok : allTree chk_59p_sm4 2 0 = true := by
  have n_d1_0 : allTree chk_59p_sm4 1 0 = true := allTree_succ_intro dr_59p_sm4_c_0 dr_59p_sm4_c_1
  have n_d1_2 : allTree chk_59p_sm4 1 2 = true := allTree_succ_intro dr_59p_sm4_c_2 dr_59p_sm4_c_3
  have n_d2_0 : allTree chk_59p_sm4 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  exact n_d2_0

private def ksB_59p_sm5 : List (ℕ × ℕ) := [(162, 335), (163, 31), (164, 17), (165, 12), (166, 9), (167, 7), (168, 6), (169, 5), (170, 5), (171, 62), (172, 23), (173, 14), (174, 11), (175, 8), (176, 7), (177, 6), (178, 5), (180, 36), (181, 19), (182, 13), (183, 10), (184, 8), (185, 7), (186, 6), (187, 5), (188, 73), (189, 26), (190, 16), (191, 12), (192, 9), (193, 8), (194, 7)]
private lemma ksB_59p_sm5_sort : strictSorted (ksB_59p_sm5.map Prod.fst) = true := by decide
private lemma ksB_59p_sm5_ok : ksB_59p_sm5.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 59 true kb.2 kb.1) = true := by decide

private def chk_59p_sm5 (j : ℕ) : Bool := checkDRChunk 59 true mac_59p ksB_59p_sm5 16 5 (j * 2 ^ 5)
private lemma dr_59p_sm5_c_0 : allTree chk_59p_sm5 0 0 = true := by decide
private lemma dr_59p_sm5_c_1 : allTree chk_59p_sm5 0 1 = true := by decide
private lemma dr_59p_sm5_c_2 : allTree chk_59p_sm5 0 2 = true := by decide
private lemma dr_59p_sm5_c_3 : allTree chk_59p_sm5 0 3 = true := by decide
private lemma dr_59p_sm5_c_4 : allTree chk_59p_sm5 0 4 = true := by decide
private lemma dr_59p_sm5_c_5 : allTree chk_59p_sm5 0 5 = true := by decide
private lemma dr_59p_sm5_emp_d1_6 : allTree chk_59p_sm5 1 6 = true := by decide
private lemma dr_59p_sm5_chunks_ok : allTree chk_59p_sm5 3 0 = true := by
  have n_d1_0 : allTree chk_59p_sm5 1 0 = true := allTree_succ_intro dr_59p_sm5_c_0 dr_59p_sm5_c_1
  have n_d1_2 : allTree chk_59p_sm5 1 2 = true := allTree_succ_intro dr_59p_sm5_c_2 dr_59p_sm5_c_3
  have n_d2_0 : allTree chk_59p_sm5 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_59p_sm5 1 4 = true := allTree_succ_intro dr_59p_sm5_c_4 dr_59p_sm5_c_5
  have n_d2_4 : allTree chk_59p_sm5 2 4 = true := allTree_succ_intro n_d1_4 dr_59p_sm5_emp_d1_6
  have n_d3_0 : allTree chk_59p_sm5 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  exact n_d3_0

private def ksB_59p_sm6 : List (ℕ × ℕ) := [(195, 6), (197, 41), (198, 21), (199, 14), (200, 11), (201, 9), (202, 7), (203, 7), (204, 6), (205, 87), (206, 29), (207, 18), (208, 13), (209, 10), (210, 8), (211, 7), (212, 6), (213, 6), (214, 46), (215, 23), (216, 16), (217, 12), (218, 10), (219, 8), (220, 7), (221, 6), (222, 102), (223, 32), (224, 20), (225, 14), (226, 11), (227, 9)]
private lemma ksB_59p_sm6_sort : strictSorted (ksB_59p_sm6.map Prod.fst) = true := by decide
private lemma ksB_59p_sm6_ok : ksB_59p_sm6.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 1 * 2 ^ 5)) &&
    checkBmin2048 59 true kb.2 kb.1) = true := by decide

private def chk_59p_sm6 (j : ℕ) : Bool := checkDRChunk 59 true mac_59p ksB_59p_sm6 16 5 (j * 2 ^ 5)
private lemma dr_59p_sm6_c_0 : allTree chk_59p_sm6 0 0 = true := by decide
private lemma dr_59p_sm6_c_1 : allTree chk_59p_sm6 0 1 = true := by decide
private lemma dr_59p_sm6_chunks_ok : allTree chk_59p_sm6 1 0 = true := by
  have n_d1_0 : allTree chk_59p_sm6 1 0 = true := allTree_succ_intro dr_59p_sm6_c_0 dr_59p_sm6_c_1
  exact n_d1_0

private def ksB_59p_sm7 : List (ℕ × ℕ) := [(228, 8), (229, 7), (230, 6), (231, 52), (232, 26), (233, 17), (234, 13), (235, 10), (236, 9), (237, 8), (238, 7), (239, 121), (240, 36), (241, 21), (242, 15), (243, 12), (244, 10), (245, 8), (246, 7), (247, 7), (248, 59), (249, 28), (250, 19)]
private lemma ksB_59p_sm7_sort : strictSorted (ksB_59p_sm7.map Prod.fst) = true := by decide
private lemma ksB_59p_sm7_ok : ksB_59p_sm7.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 1 * 2 ^ 5)) &&
    checkBmin2048 59 true kb.2 kb.1) = true := by decide

private def chk_59p_sm7 (j : ℕ) : Bool := checkDRChunk 59 true mac_59p ksB_59p_sm7 16 5 (j * 2 ^ 5)
private lemma dr_59p_sm7_c_0 : allTree chk_59p_sm7 0 0 = true := by decide
private lemma dr_59p_sm7_c_1 : allTree chk_59p_sm7 0 1 = true := by decide
private lemma dr_59p_sm7_chunks_ok : allTree chk_59p_sm7 1 0 = true := by
  have n_d1_0 : allTree chk_59p_sm7 1 0 = true := allTree_succ_intro dr_59p_sm7_c_0 dr_59p_sm7_c_1
  exact n_d1_0
private def cov_59p_fn : ℕ → Bool := checkKsCover 2 250 [ksB_59p_big, ksB_59p_sm0, ksB_59p_sm1, ksB_59p_sm2, ksB_59p_sm3, ksB_59p_sm4, ksB_59p_sm5, ksB_59p_sm6, ksB_59p_sm7]
private lemma cov_59p_c0 : allTree cov_59p_fn 6 0 = true := by decide
private lemma cov_59p_c1 : allTree cov_59p_fn 6 64 = true := by decide
private lemma cov_59p_c2 : allTree cov_59p_fn 6 128 = true := by decide
private lemma cov_59p_c3 : allTree cov_59p_fn 6 192 = true := by decide
private lemma cov_59p_c4 : allTree cov_59p_fn 6 256 = true := by decide
private lemma cov_59p_c5 : allTree cov_59p_fn 6 320 = true := by decide
private lemma cov_59p_c6 : allTree cov_59p_fn 6 384 = true := by decide
private lemma cov_59p_c7 : allTree cov_59p_fn 6 448 = true := by decide

private lemma cov_59p_ok : allTree cov_59p_fn 9 0 = true := by
  have g0 := allTree_succ_intro cov_59p_c0 cov_59p_c1
  have g1 := allTree_succ_intro cov_59p_c2 cov_59p_c3
  have g2 := allTree_succ_intro cov_59p_c4 cov_59p_c5
  have g3 := allTree_succ_intro cov_59p_c6 cov_59p_c7
  exact allTree_succ_intro (allTree_succ_intro g0 g1) (allTree_succ_intro g2 g3)


private lemma dr_59p_range_empty :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 59 1 k → False := by
  intro k hk_lo hk_hi c
  obtain ⟨L, hL_mem, ⟨k', B⟩, hkb_mem, hfst⟩ :=
    checkKsCover_mem (sublists := [ksB_59p_big, ksB_59p_sm0, ksB_59p_sm1, ksB_59p_sm2, ksB_59p_sm3, ksB_59p_sm4, ksB_59p_sm5, ksB_59p_sm6, ksB_59p_sm7]) cov_59p_ok hk_lo hk_hi (by omega)
  dsimp at hfst; subst hfst
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL_mem
  rcases hL_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkDRList_sound (a := 59) (k_hi := 250) (dOdd := 5) (dChunks := 6)
      (b := 1) (macT := mac_59p) (ksB := ksB_59p_big) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_59p check_mac_59p ksB_59p_big_sort ksB_59p_big_ok dr_59p_big_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 59) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := 1) (macT := mac_59p) (ksB := ksB_59p_sm0) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_59p check_mac_59p ksB_59p_sm0_sort ksB_59p_sm0_ok dr_59p_sm0_ok hkb_mem c
  · exact checkDRList_sound (a := 59) (k_hi := 250) (dOdd := 5) (dChunks := 0)
      (b := 1) (macT := mac_59p) (ksB := ksB_59p_sm1) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_59p check_mac_59p ksB_59p_sm1_sort ksB_59p_sm1_ok dr_59p_sm1_ok hkb_mem c
  · exact checkDRList_sound (a := 59) (k_hi := 250) (dOdd := 5) (dChunks := 1)
      (b := 1) (macT := mac_59p) (ksB := ksB_59p_sm2) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_59p check_mac_59p ksB_59p_sm2_sort ksB_59p_sm2_ok dr_59p_sm2_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 59) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := 1) (macT := mac_59p) (ksB := ksB_59p_sm3) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_59p check_mac_59p ksB_59p_sm3_sort ksB_59p_sm3_ok dr_59p_sm3_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 59) (k_hi := 250) (dOdd := 5) (dChunks := 2)
      (b := 1) (macT := mac_59p) (ksB := ksB_59p_sm4) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_59p check_mac_59p ksB_59p_sm4_sort ksB_59p_sm4_ok dr_59p_sm4_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 59) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := 1) (macT := mac_59p) (ksB := ksB_59p_sm5) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_59p check_mac_59p ksB_59p_sm5_sort ksB_59p_sm5_ok dr_59p_sm5_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 59) (k_hi := 250) (dOdd := 5) (dChunks := 1)
      (b := 1) (macT := mac_59p) (ksB := ksB_59p_sm6) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_59p check_mac_59p ksB_59p_sm6_sort ksB_59p_sm6_ok dr_59p_sm6_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 59) (k_hi := 250) (dOdd := 5) (dChunks := 1)
      (b := 1) (macT := mac_59p) (ksB := ksB_59p_sm7) (blocks := 16)
      (by decide) (by decide) (Or.inl rfl) (by decide)
      hpow_59p check_mac_59p ksB_59p_sm7_sort ksB_59p_sm7_ok dr_59p_sm7_chunks_ok hkb_mem c

private def mac_59m (r : ℕ) : ℕ × ℕ × ℕ := cond (Nat.ble r 128) (cond (Nat.ble r 64) (cond (Nat.ble r 32) (cond (Nat.ble r 16) (cond (Nat.ble r 8) (cond (Nat.ble r 4) (cond (Nat.ble r 2) ((3, 3286064, 12611)) ((2, 6962, 81))) (cond (Nat.ble r 6) ((2, 13924, 271)) ((4, 24234722, 660947)))) (cond (Nat.ble r 12) (cond (Nat.ble r 10) ((7, 4977302969638, 174642209461)) ((3, 1643032, 70475))) (cond (Nat.ble r 14) ((4, 96938888, 4916027)) ((3, 1643032, 96155))))) (cond (Nat.ble r 24) (cond (Nat.ble r 20) (cond (Nat.ble r 18) ((3, 1643032, 108995)) ((1, 472, 35))) (cond (Nat.ble r 22) ((3, 1643032, 134667)) ((2, 6962, 625)))) (cond (Nat.ble r 28) (cond (Nat.ble r 26) ((5, 2859697196, 279071327)) ((3, 410758, 43291))) (cond (Nat.ble r 30) ((3, 410758, 46503)) ((6, 84361067282, 10209620691)))))) (cond (Nat.ble r 48) (cond (Nat.ble r 40) (cond (Nat.ble r 36) (cond (Nat.ble r 34) ((6, 84361067282, 10868887281)) ((3, 821516, 112247))) (cond (Nat.ble r 38) ((3, 410758, 59339)) ((4, 48469444, 7380575)))) (cond (Nat.ble r 44) (cond (Nat.ble r 42) ((5, 1429848598, 228901201)) ((3, 821516, 137927))) (cond (Nat.ble r 46) ((4, 24234722, 4258347)) ((3, 821516, 150767))))) (cond (Nat.ble r 56) (cond (Nat.ble r 52) (cond (Nat.ble r 50) ((3, 821516, 157187)) ((1, 236, 47))) (cond (Nat.ble r 54) ((3, 821516, 170023)) ((3, 821516, 176439)))) (cond (Nat.ble r 60) (cond (Nat.ble r 58) ((4, 48469444, 10788703)) ((1, 1888, 435))) (cond (Nat.ble r 62) ((4, 24234722, 5773017)) ((5, 1429848598, 351775493))))))) (cond (Nat.ble r 96) (cond (Nat.ble r 80) (cond (Nat.ble r 72) (cond (Nat.ble r 68) (cond (Nat.ble r 66) ((5, 1429848598, 362949503)) ((2, 13924, 3643))) (cond (Nat.ble r 70) ((1, 7552, 2035)) ((2, 55696, 15443)))) (cond (Nat.ble r 76) (cond (Nat.ble r 74) ((6, 84361067282, 24050304269)) ((5, 1429848598, 418793003))) (cond (Nat.ble r 78) ((5, 2859697196, 859947095)) ((5, 1429848598, 441141023))))) (cond (Nat.ble r 88) (cond (Nat.ble r 84) (cond (Nat.ble r 82) ((5, 1429848598, 452315033)) ((3, 410758, 133133))) (cond (Nat.ble r 86) ((5, 1429848598, 474656091)) ((2, 13924, 4731)))) (cond (Nat.ble r 92) (cond (Nat.ble r 90) ((5, 1429848598, 496997813)) ((4, 24234722, 8612849))) (cond (Nat.ble r 94) ((4, 24234722, 8802357)) ((4, 96938888, 35966547)))))) (cond (Nat.ble r 112) (cond (Nat.ble r 104) (cond (Nat.ble r 100) (cond (Nat.ble r 98) ((4, 96938888, 36724107)) ((3, 410758, 158813))) (cond (Nat.ble r 102) ((4, 24234722, 9559681)) ((3, 1643032, 660947)))) (cond (Nat.ble r 108) (cond (Nat.ble r 106) ((6, 84361067282, 34595437679)) ((3, 410758, 171653))) (cond (Nat.ble r 110) ((4, 48469444, 20634055)) ((3, 410758, 178073))))) (cond (Nat.ble r 120) (cond (Nat.ble r 116) (cond (Nat.ble r 114) ((3, 410758, 181283)) ((1, 118, 53))) (cond (Nat.ble r 118) ((3, 410758, 187701)) ((3, 410758, 190909)))) (cond (Nat.ble r 124) (cond (Nat.ble r 122) ((3, 6572128, 3105907)) ((3, 410758, 197325))) (cond (Nat.ble r 126) ((4, 48469444, 23663395)) ((4, 24234722, 12020977)))))))) (cond (Nat.ble r 192) (cond (Nat.ble r 160) (cond (Nat.ble r 144) (cond (Nat.ble r 136) (cond (Nat.ble r 132) (cond (Nat.ble r 130) ((4, 24234722, 12210367)) ((1, 944, 483))) (cond (Nat.ble r 134) ((3, 410758, 213373)) ((3, 821516, 433163)))) (cond (Nat.ble r 140) (cond (Nat.ble r 138) ((6, 168722134564, 90281142179)) ((4, 24234722, 13156867))) (cond (Nat.ble r 142) ((5, 1429848598, 787435697)) ((4, 24234722, 13535647))))) (cond (Nat.ble r 152) (cond (Nat.ble r 148) (cond (Nat.ble r 146) ((4, 24234722, 13725037)) ((2, 6962, 3997))) (cond (Nat.ble r 150) ((4, 24234722, 14103699)) ((1, 3776, 2227)))) (cond (Nat.ble r 156) (cond (Nat.ble r 154) ((6, 84361067282, 50413137787)) ((2, 27848, 16859))) (cond (Nat.ble r 158) ((2, 111392, 68307)) ((5, 2859697196, 1775937435)))))) (cond (Nat.ble r 176) (cond (Nat.ble r 168) (cond (Nat.ble r 164) (cond (Nat.ble r 162) ((5, 2859697196, 1798285455)) ((4, 24234722, 15428647))) (cond (Nat.ble r 166) ((2, 27848, 17947)) ((5, 1429848598, 932651261)))) (cond (Nat.ble r 172) (cond (Nat.ble r 170) ((4, 193877776, 127976339)) ((4, 24234722, 16186207))) (cond (Nat.ble r 174) ((3, 3286064, 2220435)) ((4, 24234722, 16564987))))) (cond (Nat.ble r 184) (cond (Nat.ble r 180) (cond (Nat.ble r 178) ((4, 24234722, 16754377)) ((2, 6962, 4867))) (cond (Nat.ble r 182) ((4, 24234722, 17133039)) ((4, 24234722, 17322311)))) (cond (Nat.ble r 188) (cond (Nat.ble r 186) ((5, 1429848598, 1033191037)) ((2, 6962, 5085))) (cond (Nat.ble r 190) ((3, 1643032, 1212907)) ((4, 48469444, 36159315))))))) (cond (Nat.ble r 224) (cond (Nat.ble r 208) (cond (Nat.ble r 200) (cond (Nat.ble r 196) (cond (Nat.ble r 194) ((4, 48469444, 36538095)) ((3, 410758, 312847))) (cond (Nat.ble r 198) ((2, 6962, 5357)) ((3, 410758, 319271)))) (cond (Nat.ble r 204) (cond (Nat.ble r 202) ((5, 5719394392, 4490226299)) ((4, 48469444, 38431095))) (cond (Nat.ble r 206) ((6, 84361067282, 67548972943)) ((4, 48469444, 39188655))))) (cond (Nat.ble r 216) (cond (Nat.ble r 212) (cond (Nat.ble r 210) ((4, 48469444, 39567435)) ((2, 13924, 11475))) (cond (Nat.ble r 214) ((4, 48469444, 40324759)) ((3, 410758, 344943)))) (cond (Nat.ble r 220) (cond (Nat.ble r 218) ((4, 96938888, 82164211)) ((3, 821516, 702719))) (cond (Nat.ble r 222) ((3, 821516, 709143)) ((5, 1429848598, 1245430867)))))) (cond (Nat.ble r 240) (cond (Nat.ble r 232) (cond (Nat.ble r 228) (cond (Nat.ble r 226) ((5, 1429848598, 1256604877)) ((2, 27848, 24691))) (cond (Nat.ble r 230) ((3, 821516, 734815)) ((4, 24234722, 21866329)))) (cond (Nat.ble r 236) (cond (Nat.ble r 234) ((5, 2859697196, 2602575299)) ((2, 55696, 51123))) (cond (Nat.ble r 238) ((5, 1429848598, 1323628921)) ((2, 111392, 103987))))) (cond (Nat.ble r 248) (cond (Nat.ble r 244) (cond (Nat.ble r 242) ((2, 222784, 209715)) ((0, 256, 243))) (cond (Nat.ble r 246) ((2, 55696, 53299)) ((2, 27848, 26867)))) (cond (Nat.ble r 252) (cond (Nat.ble r 250) ((4, 24234722, 23570393)) ((2, 13924, 13651))) (cond (Nat.ble r 254) ((5, 1429848598, 1412994451)) ((3, 3286064, 3272995))))))))
private lemma check_mac_59m : checkMacTable 59 false mac_59m = true := by decide
private lemma hpow_59m : fastPowR 59 10 250 < (((2 ^ 256) ^ 2) ^ 2) ^ 2 := by decide


private def ksB_59m_big : List (ℕ × ℕ) := [(213, 1754), (230, 712)]
private lemma ksB_59m_big_sort : strictSorted (ksB_59m_big.map Prod.fst) = true := by decide
private lemma ksB_59m_big_ok : ksB_59m_big.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 5 * 2 ^ 5)) &&
    checkBmin2048 59 false kb.2 kb.1) = true := by decide

private def chk_59m_big (j : ℕ) : Bool := checkDRChunk 59 false mac_59m ksB_59m_big 16 5 (j * 2 ^ 5)
private lemma dr_59m_big_c_0 : allTree chk_59m_big 0 0 = true := by decide
private lemma dr_59m_big_c_1 : allTree chk_59m_big 0 1 = true := by decide
private lemma dr_59m_big_c_2 : allTree chk_59m_big 0 2 = true := by decide
private lemma dr_59m_big_c_3 : allTree chk_59m_big 0 3 = true := by decide
private lemma dr_59m_big_c_4 : allTree chk_59m_big 0 4 = true := by decide
private lemma dr_59m_big_c_5 : allTree chk_59m_big 0 5 = true := by decide
private lemma dr_59m_big_c_6 : allTree chk_59m_big 0 6 = true := by decide
private lemma dr_59m_big_c_7 : allTree chk_59m_big 0 7 = true := by decide
private lemma dr_59m_big_c_8 : allTree chk_59m_big 0 8 = true := by decide
private lemma dr_59m_big_c_9 : allTree chk_59m_big 0 9 = true := by decide
private lemma dr_59m_big_c_10 : allTree chk_59m_big 0 10 = true := by decide
private lemma dr_59m_big_c_11 : allTree chk_59m_big 0 11 = true := by decide
private lemma dr_59m_big_c_12 : allTree chk_59m_big 0 12 = true := by decide
private lemma dr_59m_big_c_13 : allTree chk_59m_big 0 13 = true := by decide
private lemma dr_59m_big_c_14 : allTree chk_59m_big 0 14 = true := by decide
private lemma dr_59m_big_c_15 : allTree chk_59m_big 0 15 = true := by decide
private lemma dr_59m_big_c_16 : allTree chk_59m_big 0 16 = true := by decide
private lemma dr_59m_big_c_17 : allTree chk_59m_big 0 17 = true := by decide
private lemma dr_59m_big_c_18 : allTree chk_59m_big 0 18 = true := by decide
private lemma dr_59m_big_c_19 : allTree chk_59m_big 0 19 = true := by decide
private lemma dr_59m_big_c_20 : allTree chk_59m_big 0 20 = true := by decide
private lemma dr_59m_big_c_21 : allTree chk_59m_big 0 21 = true := by decide
private lemma dr_59m_big_c_22 : allTree chk_59m_big 0 22 = true := by decide
private lemma dr_59m_big_c_23 : allTree chk_59m_big 0 23 = true := by decide
private lemma dr_59m_big_c_24 : allTree chk_59m_big 0 24 = true := by decide
private lemma dr_59m_big_c_25 : allTree chk_59m_big 0 25 = true := by decide
private lemma dr_59m_big_c_26 : allTree chk_59m_big 0 26 = true := by decide
private lemma dr_59m_big_c_27 : allTree chk_59m_big 0 27 = true := by decide
private lemma dr_59m_big_emp_d2_28 : allTree chk_59m_big 2 28 = true := by decide
private lemma dr_59m_big_chunks_ok : allTree chk_59m_big 5 0 = true := by
  have n_d1_0 : allTree chk_59m_big 1 0 = true := allTree_succ_intro dr_59m_big_c_0 dr_59m_big_c_1
  have n_d1_2 : allTree chk_59m_big 1 2 = true := allTree_succ_intro dr_59m_big_c_2 dr_59m_big_c_3
  have n_d2_0 : allTree chk_59m_big 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_59m_big 1 4 = true := allTree_succ_intro dr_59m_big_c_4 dr_59m_big_c_5
  have n_d1_6 : allTree chk_59m_big 1 6 = true := allTree_succ_intro dr_59m_big_c_6 dr_59m_big_c_7
  have n_d2_4 : allTree chk_59m_big 2 4 = true := allTree_succ_intro n_d1_4 n_d1_6
  have n_d3_0 : allTree chk_59m_big 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  have n_d1_8 : allTree chk_59m_big 1 8 = true := allTree_succ_intro dr_59m_big_c_8 dr_59m_big_c_9
  have n_d1_10 : allTree chk_59m_big 1 10 = true := allTree_succ_intro dr_59m_big_c_10 dr_59m_big_c_11
  have n_d2_8 : allTree chk_59m_big 2 8 = true := allTree_succ_intro n_d1_8 n_d1_10
  have n_d1_12 : allTree chk_59m_big 1 12 = true := allTree_succ_intro dr_59m_big_c_12 dr_59m_big_c_13
  have n_d1_14 : allTree chk_59m_big 1 14 = true := allTree_succ_intro dr_59m_big_c_14 dr_59m_big_c_15
  have n_d2_12 : allTree chk_59m_big 2 12 = true := allTree_succ_intro n_d1_12 n_d1_14
  have n_d3_8 : allTree chk_59m_big 3 8 = true := allTree_succ_intro n_d2_8 n_d2_12
  have n_d4_0 : allTree chk_59m_big 4 0 = true := allTree_succ_intro n_d3_0 n_d3_8
  have n_d1_16 : allTree chk_59m_big 1 16 = true := allTree_succ_intro dr_59m_big_c_16 dr_59m_big_c_17
  have n_d1_18 : allTree chk_59m_big 1 18 = true := allTree_succ_intro dr_59m_big_c_18 dr_59m_big_c_19
  have n_d2_16 : allTree chk_59m_big 2 16 = true := allTree_succ_intro n_d1_16 n_d1_18
  have n_d1_20 : allTree chk_59m_big 1 20 = true := allTree_succ_intro dr_59m_big_c_20 dr_59m_big_c_21
  have n_d1_22 : allTree chk_59m_big 1 22 = true := allTree_succ_intro dr_59m_big_c_22 dr_59m_big_c_23
  have n_d2_20 : allTree chk_59m_big 2 20 = true := allTree_succ_intro n_d1_20 n_d1_22
  have n_d3_16 : allTree chk_59m_big 3 16 = true := allTree_succ_intro n_d2_16 n_d2_20
  have n_d1_24 : allTree chk_59m_big 1 24 = true := allTree_succ_intro dr_59m_big_c_24 dr_59m_big_c_25
  have n_d1_26 : allTree chk_59m_big 1 26 = true := allTree_succ_intro dr_59m_big_c_26 dr_59m_big_c_27
  have n_d2_24 : allTree chk_59m_big 2 24 = true := allTree_succ_intro n_d1_24 n_d1_26
  have n_d3_24 : allTree chk_59m_big 3 24 = true := allTree_succ_intro n_d2_24 dr_59m_big_emp_d2_28
  have n_d4_16 : allTree chk_59m_big 4 16 = true := allTree_succ_intro n_d3_16 n_d3_24
  have n_d5_0 : allTree chk_59m_big 5 0 = true := allTree_succ_intro n_d4_0 n_d4_16
  exact n_d5_0

private def ksB_59m_sm0 : List (ℕ × ℕ) := [(2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 4), (9, 1), (10, 1), (11, 1), (12, 1), (13, 1), (14, 1), (15, 2), (16, 4), (17, 85), (18, 1), (19, 1), (20, 1), (21, 1), (22, 2), (23, 2), (24, 4), (25, 10), (26, 1), (27, 1), (28, 1), (29, 2), (30, 2), (31, 3), (32, 4), (33, 7)]
private lemma ksB_59m_sm0_sort : strictSorted (ksB_59m_sm0.map Prod.fst) = true := by decide
private lemma ksB_59m_sm0_ok : ksB_59m_sm0.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 1 * 2 ^ 5)) &&
    checkBmin2048 59 false kb.2 kb.1) = true := by decide

private def chk_59m_sm0 (j : ℕ) : Bool := checkDRChunk 59 false mac_59m ksB_59m_sm0 16 5 (j * 2 ^ 5)
private lemma dr_59m_sm0_c_0 : allTree chk_59m_sm0 0 0 = true := by decide
private lemma dr_59m_sm0_c_1 : allTree chk_59m_sm0 0 1 = true := by decide
private lemma dr_59m_sm0_chunks_ok : allTree chk_59m_sm0 1 0 = true := by
  have n_d1_0 : allTree chk_59m_sm0 1 0 = true := allTree_succ_intro dr_59m_sm0_c_0 dr_59m_sm0_c_1
  exact n_d1_0

private def ksB_59m_sm1 : List (ℕ × ℕ) := [(34, 85), (35, 1), (36, 2), (37, 2), (38, 2), (39, 3), (40, 4), (41, 6), (42, 15), (43, 2), (44, 2), (45, 2), (46, 2), (47, 3), (48, 4), (49, 5), (50, 10), (51, 85), (52, 2), (53, 2), (54, 3), (55, 3), (56, 4), (57, 5), (58, 8), (59, 20), (60, 2), (61, 2), (62, 3), (63, 3), (64, 4), (65, 5)]
private lemma ksB_59m_sm1_sort : strictSorted (ksB_59m_sm1.map Prod.fst) = true := by decide
private lemma ksB_59m_sm1_ok : ksB_59m_sm1.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 1 * 2 ^ 5)) &&
    checkBmin2048 59 false kb.2 kb.1) = true := by decide

private def chk_59m_sm1 (j : ℕ) : Bool := checkDRChunk 59 false mac_59m ksB_59m_sm1 16 5 (j * 2 ^ 5)
private lemma dr_59m_sm1_c_0 : allTree chk_59m_sm1 0 0 = true := by decide
private lemma dr_59m_sm1_c_1 : allTree chk_59m_sm1 0 1 = true := by decide
private lemma dr_59m_sm1_chunks_ok : allTree chk_59m_sm1 1 0 = true := by
  have n_d1_0 : allTree chk_59m_sm1 1 0 = true := allTree_succ_intro dr_59m_sm1_c_0 dr_59m_sm1_c_1
  exact n_d1_0

private def ksB_59m_sm2 : List (ℕ × ℕ) := [(66, 7), (67, 12), (68, 85), (69, 2), (70, 3), (71, 3), (72, 4), (73, 5), (74, 6), (75, 10), (76, 23), (77, 2), (78, 3), (79, 3), (80, 4), (81, 5), (82, 6), (83, 8), (84, 15), (85, 85), (86, 3), (87, 3), (88, 4), (89, 4), (90, 6), (91, 7), (92, 12), (93, 27), (94, 3), (95, 3), (96, 4), (97, 4)]
private lemma ksB_59m_sm2_sort : strictSorted (ksB_59m_sm2.map Prod.fst) = true := by decide
private lemma ksB_59m_sm2_ok : ksB_59m_sm2.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 1 * 2 ^ 5)) &&
    checkBmin2048 59 false kb.2 kb.1) = true := by decide

private def chk_59m_sm2 (j : ℕ) : Bool := checkDRChunk 59 false mac_59m ksB_59m_sm2 16 5 (j * 2 ^ 5)
private lemma dr_59m_sm2_c_0 : allTree chk_59m_sm2 0 0 = true := by decide
private lemma dr_59m_sm2_c_1 : allTree chk_59m_sm2 0 1 = true := by decide
private lemma dr_59m_sm2_chunks_ok : allTree chk_59m_sm2 1 0 = true := by
  have n_d1_0 : allTree chk_59m_sm2 1 0 = true := allTree_succ_intro dr_59m_sm2_c_0 dr_59m_sm2_c_1
  exact n_d1_0

private def ksB_59m_sm3 : List (ℕ × ℕ) := [(98, 5), (99, 7), (100, 10), (101, 17), (102, 85), (103, 3), (104, 4), (105, 4), (106, 5), (107, 6), (108, 9), (109, 13), (110, 30), (111, 3), (112, 4), (113, 4), (114, 5), (115, 6), (116, 8), (117, 11), (118, 20), (119, 85), (120, 4), (121, 4), (122, 5), (123, 6), (124, 7), (125, 10), (126, 15), (127, 33), (128, 4), (129, 4)]
private lemma ksB_59m_sm3_sort : strictSorted (ksB_59m_sm3.map Prod.fst) = true := by decide
private lemma ksB_59m_sm3_ok : ksB_59m_sm3.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 1 * 2 ^ 5)) &&
    checkBmin2048 59 false kb.2 kb.1) = true := by decide

private def chk_59m_sm3 (j : ℕ) : Bool := checkDRChunk 59 false mac_59m ksB_59m_sm3 16 5 (j * 2 ^ 5)
private lemma dr_59m_sm3_c_0 : allTree chk_59m_sm3 0 0 = true := by decide
private lemma dr_59m_sm3_c_1 : allTree chk_59m_sm3 0 1 = true := by decide
private lemma dr_59m_sm3_chunks_ok : allTree chk_59m_sm3 1 0 = true := by
  have n_d1_0 : allTree chk_59m_sm3 1 0 = true := allTree_succ_intro dr_59m_sm3_c_0 dr_59m_sm3_c_1
  exact n_d1_0

private def ksB_59m_sm4 : List (ℕ × ℕ) := [(130, 5), (131, 6), (132, 7), (133, 9), (134, 12), (135, 22), (136, 85), (137, 4), (138, 5), (139, 5), (140, 7), (141, 8), (142, 11), (143, 17), (144, 36), (145, 4), (146, 5), (147, 5), (148, 6), (149, 8), (150, 10), (151, 14), (152, 23), (153, 85), (154, 5), (155, 5), (156, 6), (157, 7), (158, 9), (159, 12), (160, 18), (161, 38)]
private lemma ksB_59m_sm4_sort : strictSorted (ksB_59m_sm4.map Prod.fst) = true := by decide
private lemma ksB_59m_sm4_ok : ksB_59m_sm4.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 1 * 2 ^ 5)) &&
    checkBmin2048 59 false kb.2 kb.1) = true := by decide

private def chk_59m_sm4 (j : ℕ) : Bool := checkDRChunk 59 false mac_59m ksB_59m_sm4 16 5 (j * 2 ^ 5)
private lemma dr_59m_sm4_c_0 : allTree chk_59m_sm4 0 0 = true := by decide
private lemma dr_59m_sm4_c_1 : allTree chk_59m_sm4 0 1 = true := by decide
private lemma dr_59m_sm4_chunks_ok : allTree chk_59m_sm4 1 0 = true := by
  have n_d1_0 : allTree chk_59m_sm4 1 0 = true := allTree_succ_intro dr_59m_sm4_c_0 dr_59m_sm4_c_1
  exact n_d1_0

private def ksB_59m_sm5 : List (ℕ × ℕ) := [(162, 5), (163, 5), (164, 6), (165, 7), (166, 8), (167, 11), (168, 15), (169, 25), (170, 85), (171, 5), (172, 6), (173, 7), (174, 8), (175, 10), (176, 13), (177, 20), (178, 40), (179, 5), (180, 6), (181, 6), (182, 7), (183, 9), (184, 12), (185, 16), (186, 27), (187, 85), (188, 5), (189, 6), (190, 7), (191, 8), (192, 11), (193, 14)]
private lemma ksB_59m_sm5_sort : strictSorted (ksB_59m_sm5.map Prod.fst) = true := by decide
private lemma ksB_59m_sm5_ok : ksB_59m_sm5.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 1 * 2 ^ 5)) &&
    checkBmin2048 59 false kb.2 kb.1) = true := by decide

private def chk_59m_sm5 (j : ℕ) : Bool := checkDRChunk 59 false mac_59m ksB_59m_sm5 16 5 (j * 2 ^ 5)
private lemma dr_59m_sm5_c_0 : allTree chk_59m_sm5 0 0 = true := by decide
private lemma dr_59m_sm5_c_1 : allTree chk_59m_sm5 0 1 = true := by decide
private lemma dr_59m_sm5_chunks_ok : allTree chk_59m_sm5 1 0 = true := by
  have n_d1_0 : allTree chk_59m_sm5 1 0 = true := allTree_succ_intro dr_59m_sm5_c_0 dr_59m_sm5_c_1
  exact n_d1_0

private def ksB_59m_sm6 : List (ℕ × ℕ) := [(194, 21), (195, 42), (196, 5), (197, 6), (198, 7), (199, 8), (200, 10), (201, 12), (202, 17), (203, 29), (204, 85), (205, 6), (206, 7), (207, 8), (208, 9), (209, 11), (210, 15), (211, 22), (212, 44), (214, 6), (215, 7), (216, 9), (217, 10), (218, 13), (219, 18), (220, 30), (221, 85), (222, 6), (223, 7), (224, 8), (225, 10), (226, 12)]
private lemma ksB_59m_sm6_sort : strictSorted (ksB_59m_sm6.map Prod.fst) = true := by decide
private lemma ksB_59m_sm6_ok : ksB_59m_sm6.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 1 * 2 ^ 5)) &&
    checkBmin2048 59 false kb.2 kb.1) = true := by decide

private def chk_59m_sm6 (j : ℕ) : Bool := checkDRChunk 59 false mac_59m ksB_59m_sm6 16 5 (j * 2 ^ 5)
private lemma dr_59m_sm6_c_0 : allTree chk_59m_sm6 0 0 = true := by decide
private lemma dr_59m_sm6_c_1 : allTree chk_59m_sm6 0 1 = true := by decide
private lemma dr_59m_sm6_chunks_ok : allTree chk_59m_sm6 1 0 = true := by
  have n_d1_0 : allTree chk_59m_sm6 1 0 = true := allTree_succ_intro dr_59m_sm6_c_0 dr_59m_sm6_c_1
  exact n_d1_0

private def ksB_59m_sm7 : List (ℕ × ℕ) := [(227, 16), (228, 23), (229, 45), (231, 7), (232, 8), (233, 9), (234, 11), (235, 14), (236, 20), (237, 32), (238, 85), (239, 7), (240, 8), (241, 9), (242, 10), (243, 13), (244, 17), (245, 25), (246, 47), (247, 471), (248, 7), (249, 8), (250, 10)]
private lemma ksB_59m_sm7_sort : strictSorted (ksB_59m_sm7.map Prod.fst) = true := by decide
private lemma ksB_59m_sm7_ok : ksB_59m_sm7.all (fun kb =>
    decide (2 ≤ kb.1 ∧ kb.1 ≤ 250 ∧ 1 ≤ kb.2 ∧ kb.2 ≤ 2 * (2 ^ 3 * 2 ^ 5)) &&
    checkBmin2048 59 false kb.2 kb.1) = true := by decide

private def chk_59m_sm7 (j : ℕ) : Bool := checkDRChunk 59 false mac_59m ksB_59m_sm7 16 5 (j * 2 ^ 5)
private lemma dr_59m_sm7_c_0 : allTree chk_59m_sm7 0 0 = true := by decide
private lemma dr_59m_sm7_c_1 : allTree chk_59m_sm7 0 1 = true := by decide
private lemma dr_59m_sm7_c_2 : allTree chk_59m_sm7 0 2 = true := by decide
private lemma dr_59m_sm7_c_3 : allTree chk_59m_sm7 0 3 = true := by decide
private lemma dr_59m_sm7_c_4 : allTree chk_59m_sm7 0 4 = true := by decide
private lemma dr_59m_sm7_c_5 : allTree chk_59m_sm7 0 5 = true := by decide
private lemma dr_59m_sm7_c_6 : allTree chk_59m_sm7 0 6 = true := by decide
private lemma dr_59m_sm7_c_7 : allTree chk_59m_sm7 0 7 = true := by decide
private lemma dr_59m_sm7_chunks_ok : allTree chk_59m_sm7 3 0 = true := by
  have n_d1_0 : allTree chk_59m_sm7 1 0 = true := allTree_succ_intro dr_59m_sm7_c_0 dr_59m_sm7_c_1
  have n_d1_2 : allTree chk_59m_sm7 1 2 = true := allTree_succ_intro dr_59m_sm7_c_2 dr_59m_sm7_c_3
  have n_d2_0 : allTree chk_59m_sm7 2 0 = true := allTree_succ_intro n_d1_0 n_d1_2
  have n_d1_4 : allTree chk_59m_sm7 1 4 = true := allTree_succ_intro dr_59m_sm7_c_4 dr_59m_sm7_c_5
  have n_d1_6 : allTree chk_59m_sm7 1 6 = true := allTree_succ_intro dr_59m_sm7_c_6 dr_59m_sm7_c_7
  have n_d2_4 : allTree chk_59m_sm7 2 4 = true := allTree_succ_intro n_d1_4 n_d1_6
  have n_d3_0 : allTree chk_59m_sm7 3 0 = true := allTree_succ_intro n_d2_0 n_d2_4
  exact n_d3_0
private def cov_59m_fn : ℕ → Bool := checkKsCover 2 250 [ksB_59m_big, ksB_59m_sm0, ksB_59m_sm1, ksB_59m_sm2, ksB_59m_sm3, ksB_59m_sm4, ksB_59m_sm5, ksB_59m_sm6, ksB_59m_sm7]
private lemma cov_59m_c0 : allTree cov_59m_fn 6 0 = true := by decide
private lemma cov_59m_c1 : allTree cov_59m_fn 6 64 = true := by decide
private lemma cov_59m_c2 : allTree cov_59m_fn 6 128 = true := by decide
private lemma cov_59m_c3 : allTree cov_59m_fn 6 192 = true := by decide
private lemma cov_59m_c4 : allTree cov_59m_fn 6 256 = true := by decide
private lemma cov_59m_c5 : allTree cov_59m_fn 6 320 = true := by decide
private lemma cov_59m_c6 : allTree cov_59m_fn 6 384 = true := by decide
private lemma cov_59m_c7 : allTree cov_59m_fn 6 448 = true := by decide

private lemma cov_59m_ok : allTree cov_59m_fn 9 0 = true := by
  have g0 := allTree_succ_intro cov_59m_c0 cov_59m_c1
  have g1 := allTree_succ_intro cov_59m_c2 cov_59m_c3
  have g2 := allTree_succ_intro cov_59m_c4 cov_59m_c5
  have g3 := allTree_succ_intro cov_59m_c6 cov_59m_c7
  exact allTree_succ_intro (allTree_succ_intro g0 g1) (allTree_succ_intro g2 g3)


private lemma dr_59m_range_empty :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 59 (-1) k → False := by
  intro k hk_lo hk_hi c
  obtain ⟨L, hL_mem, ⟨k', B⟩, hkb_mem, hfst⟩ :=
    checkKsCover_mem (sublists := [ksB_59m_big, ksB_59m_sm0, ksB_59m_sm1, ksB_59m_sm2, ksB_59m_sm3, ksB_59m_sm4, ksB_59m_sm5, ksB_59m_sm6, ksB_59m_sm7]) cov_59m_ok hk_lo hk_hi (by omega)
  dsimp at hfst; subst hfst
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL_mem
  rcases hL_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkDRList_sound (a := 59) (k_hi := 250) (dOdd := 5) (dChunks := 5)
      (b := (-1)) (macT := mac_59m) (ksB := ksB_59m_big) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_59m check_mac_59m ksB_59m_big_sort ksB_59m_big_ok dr_59m_big_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 59) (k_hi := 250) (dOdd := 5) (dChunks := 1)
      (b := (-1)) (macT := mac_59m) (ksB := ksB_59m_sm0) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_59m check_mac_59m ksB_59m_sm0_sort ksB_59m_sm0_ok dr_59m_sm0_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 59) (k_hi := 250) (dOdd := 5) (dChunks := 1)
      (b := (-1)) (macT := mac_59m) (ksB := ksB_59m_sm1) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_59m check_mac_59m ksB_59m_sm1_sort ksB_59m_sm1_ok dr_59m_sm1_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 59) (k_hi := 250) (dOdd := 5) (dChunks := 1)
      (b := (-1)) (macT := mac_59m) (ksB := ksB_59m_sm2) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_59m check_mac_59m ksB_59m_sm2_sort ksB_59m_sm2_ok dr_59m_sm2_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 59) (k_hi := 250) (dOdd := 5) (dChunks := 1)
      (b := (-1)) (macT := mac_59m) (ksB := ksB_59m_sm3) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_59m check_mac_59m ksB_59m_sm3_sort ksB_59m_sm3_ok dr_59m_sm3_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 59) (k_hi := 250) (dOdd := 5) (dChunks := 1)
      (b := (-1)) (macT := mac_59m) (ksB := ksB_59m_sm4) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_59m check_mac_59m ksB_59m_sm4_sort ksB_59m_sm4_ok dr_59m_sm4_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 59) (k_hi := 250) (dOdd := 5) (dChunks := 1)
      (b := (-1)) (macT := mac_59m) (ksB := ksB_59m_sm5) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_59m check_mac_59m ksB_59m_sm5_sort ksB_59m_sm5_ok dr_59m_sm5_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 59) (k_hi := 250) (dOdd := 5) (dChunks := 1)
      (b := (-1)) (macT := mac_59m) (ksB := ksB_59m_sm6) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_59m check_mac_59m ksB_59m_sm6_sort ksB_59m_sm6_ok dr_59m_sm6_chunks_ok hkb_mem c
  · exact checkDRList_sound (a := 59) (k_hi := 250) (dOdd := 5) (dChunks := 3)
      (b := (-1)) (macT := mac_59m) (ksB := ksB_59m_sm7) (blocks := 16)
      (by decide) (by decide) (Or.inr rfl) (by decide)
      hpow_59m check_mac_59m ksB_59m_sm7_sort ksB_59m_sm7_ok dr_59m_sm7_chunks_ok hkb_mem c

/-- Exact Direct-Return closure for `31x ± 1` (`1 ≤ C.K ≤ 250`):
`31x + 1` (`B_max = 21,517`) has **ONLY `{1}`** (`k = 1`), `31x - 1` (`B_max = 1,570`) is **EMPTY (`False`)**. -/
theorem thirtyOne_x_pm_one_le_250_complete :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → ∀ c : SyrOddCycleAny 31 1 k, k = 1 ∧ c.x ⟨0, c.hk⟩ = 1) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 31 1 m, 1 ≤ C.K → C.K ≤ 250 → C.t ⟨0, C.hm⟩ = 1) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 31 1 m, 2 ≤ C.K → C.K ≤ 250 →
      (∀ t, 0 < t → t < C.S → compIterPM 31 1 t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) → False) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → SyrOddCycleAny 31 (-1) k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 31 (-1) m, 1 ≤ C.K → C.K ≤ 250 → False) := by
  have hsyr_p : ∀ k : ℕ, 1 ≤ k → k ≤ 250 → ∀ c : SyrOddCycleAny 31 1 k, k = 1 ∧ c.x ⟨0, c.hk⟩ = 1 := by
    intro k hk1 hk250 c
    by_cases hk1_eq : k = 1
    · subst hk1_eq; exact ⟨rfl, (syrOddCycleAny_k1_min_one (by decide) (Or.inl rfl) c).1⟩
    · exact False.elim (dr_31p_range_empty k (by omega) hk250 c)
  have hsyr_m : ∀ k : ℕ, 1 ≤ k → k ≤ 250 → SyrOddCycleAny 31 (-1) k → False := by
    intro k hk1 hk250 c
    by_cases hk1_eq : k = 1
    · subst hk1_eq
      obtain ⟨_, heq⟩ := syrOddCycleAny_k1_min_one (by decide) (Or.inr rfl) c
      let v := c.v ⟨0, c.hk⟩
      change (31 : ℤ) + (-1 : ℤ) = ((2 ^ v : ℕ) : ℤ) at heq
      have hv_lt : v ≤ 5 := by
        by_contra hgt
        have h32 : (32 : ℕ) ≤ 2 ^ v := by
          have h5 : (2 : ℕ) ^ 5 = 32 := by decide
          rw [← h5]; exact Nat.pow_le_pow_right (by decide) (by omega)
        have h32z : (32 : ℤ) ≤ ((2 ^ v : ℕ) : ℤ) := by exact_mod_cast h32
        omega
      interval_cases v <;> simp at heq
    · exact dr_31m_range_empty k (by omega) hk250 c
  refine ⟨hsyr_p, ?_, ?_, hsyr_m, ?_⟩
  · intro m C hK1 hK250
    obtain ⟨K_min, _, hKm1, _, _, hdvd, _, c, hc0⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by decide) (by decide) (Or.inl rfl) C
    obtain ⟨_, hx1⟩ := hsyr_p K_min hKm1 (le_trans (Nat.le_of_dvd (by omega) hdvd) hK250) c
    rw [← hc0, hx1]
  · intro m C hK2 hK250 hmin
    obtain ⟨c, _⟩ := axbMCycle_to_syrOddCycleAny_of_minPeriod (by decide) (by decide) (Or.inl rfl) C hmin
    obtain ⟨hK1, _⟩ := hsyr_p C.K (by omega) hK250 c
    omega
  · intro m C hK1 hK250
    obtain ⟨K_min, _, hKm1, _, _, hdvd, _, c, _⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by decide) (by decide) (Or.inr rfl) C
    exact hsyr_m K_min hKm1 (le_trans (Nat.le_of_dvd (by omega) hdvd) hK250) c

/-- Exact Direct-Return closure for `33x ± 1` (`1 ≤ C.K ≤ 250`):
`33x + 1` (`B_max = 869`) is **EMPTY (`False`)**, `33x - 1` (`B_max = 1,113`) has **ONLY `{1}`** (`k = 1`). -/
theorem thirtyThree_x_pm_one_le_250_complete :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → SyrOddCycleAny 33 1 k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 33 1 m, 1 ≤ C.K → C.K ≤ 250 → False) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → ∀ c : SyrOddCycleAny 33 (-1) k, k = 1 ∧ c.x ⟨0, c.hk⟩ = 1) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 33 (-1) m, 1 ≤ C.K → C.K ≤ 250 → C.t ⟨0, C.hm⟩ = 1) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 33 (-1) m, 2 ≤ C.K → C.K ≤ 250 →
      (∀ t, 0 < t → t < C.S → compIterPM 33 (-1) t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) → False) := by
  have hsyr_p : ∀ k : ℕ, 1 ≤ k → k ≤ 250 → SyrOddCycleAny 33 1 k → False := by
    intro k hk1 hk250 c
    by_cases hk1_eq : k = 1
    · subst hk1_eq
      obtain ⟨_, heq⟩ := syrOddCycleAny_k1_min_one (by decide) (Or.inl rfl) c
      let v := c.v ⟨0, c.hk⟩
      change (33 : ℤ) + 1 = ((2 ^ v : ℕ) : ℤ) at heq
      have hv_lt : v ≤ 6 := by
        by_contra hgt
        have h64 : (64 : ℕ) ≤ 2 ^ v := by
          have h6 : (2 : ℕ) ^ 6 = 64 := by decide
          rw [← h6]; exact Nat.pow_le_pow_right (by decide) (by omega)
        have h64z : (64 : ℤ) ≤ ((2 ^ v : ℕ) : ℤ) := by exact_mod_cast h64
        omega
      interval_cases v <;> simp at heq
    · exact dr_33p_range_empty k (by omega) hk250 c
  have hsyr_m : ∀ k : ℕ, 1 ≤ k → k ≤ 250 → ∀ c : SyrOddCycleAny 33 (-1) k, k = 1 ∧ c.x ⟨0, c.hk⟩ = 1 := by
    intro k hk1 hk250 c
    by_cases hk1_eq : k = 1
    · subst hk1_eq; exact ⟨rfl, (syrOddCycleAny_k1_min_one (by decide) (Or.inr rfl) c).1⟩
    · exact False.elim (dr_33m_range_empty k (by omega) hk250 c)
  refine ⟨hsyr_p, ?_, hsyr_m, ?_, ?_⟩
  · intro m C hK1 hK250
    obtain ⟨K_min, _, hKm1, _, _, hdvd, _, c, _⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by decide) (by decide) (Or.inl rfl) C
    exact hsyr_p K_min hKm1 (le_trans (Nat.le_of_dvd (by omega) hdvd) hK250) c
  · intro m C hK1 hK250
    obtain ⟨K_min, _, hKm1, _, _, hdvd, _, c, hc0⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by decide) (by decide) (Or.inr rfl) C
    obtain ⟨_, hx1⟩ := hsyr_m K_min hKm1 (le_trans (Nat.le_of_dvd (by omega) hdvd) hK250) c
    rw [← hc0, hx1]
  · intro m C hK2 hK250 hmin
    obtain ⟨c, _⟩ := axbMCycle_to_syrOddCycleAny_of_minPeriod (by decide) (by decide) (Or.inr rfl) C hmin
    obtain ⟨hK1, _⟩ := hsyr_m C.K (by omega) hK250 c
    omega


/-- Direct-Return closure for `35x ± 1` (`1 ≤ C.K ≤ 250`): BOTH sign-cases EMPTY! -/
theorem thirtyFive_x_pm_one_le_250_empty :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → ∀ b : ℤ, b = 1 ∨ b = -1 → SyrOddCycleAny 35 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 35 1 m, 1 ≤ C.K → C.K ≤ 250 → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 35 (-1) m, 1 ≤ C.K → C.K ≤ 250 → False) := by
  have hsyr : ∀ k : ℕ, 1 ≤ k → k ≤ 250 → ∀ b : ℤ, b = 1 ∨ b = -1 → SyrOddCycleAny 35 b k → False := by
    intro k hk1 hk250 b hb c
    by_cases hk1_eq : k = 1
    · subst hk1_eq
      obtain ⟨_, heq⟩ := syrOddCycleAny_k1_min_one (by decide) hb c
      let v := c.v ⟨0, c.hk⟩
      change (35 : ℤ) + b = ((2 ^ v : ℕ) : ℤ) at heq
      have hv_lt : v ≤ 6 := by
        by_contra hgt
        have h64 : (64 : ℕ) ≤ 2 ^ v := by
          have h6 : (2 : ℕ) ^ 6 = 64 := by decide
          rw [← h6]; exact Nat.pow_le_pow_right (by decide) (by omega)
        have h64z : (64 : ℤ) ≤ ((2 ^ v : ℕ) : ℤ) := by exact_mod_cast h64
        omega
      rcases hb with rfl | rfl <;> (interval_cases v <;> simp at heq)
    · rcases hb with rfl | rfl
      · exact dr_35p_range_empty k (by omega) hk250 c
      · exact dr_35m_range_empty k (by omega) hk250 c
  refine ⟨hsyr, ?_, ?_⟩
  · intro m C hK1 hK250
    obtain ⟨K_min, _, hKm1, _, _, hdvd, _, c, _⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by decide) (by decide) (Or.inl rfl) C
    exact hsyr K_min hKm1 (le_trans (Nat.le_of_dvd (by omega) hdvd) hK250) 1 (Or.inl rfl) c
  · intro m C hK1 hK250
    obtain ⟨K_min, _, hKm1, _, _, hdvd, _, c, _⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by decide) (by decide) (Or.inr rfl) C
    exact hsyr K_min hKm1 (le_trans (Nat.le_of_dvd (by omega) hdvd) hK250) (-1) (Or.inr rfl) c


/-- Direct-Return closure for `37x ± 1` (`1 ≤ C.K ≤ 250`): BOTH sign-cases EMPTY! -/
theorem thirtySeven_x_pm_one_le_250_empty :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → ∀ b : ℤ, b = 1 ∨ b = -1 → SyrOddCycleAny 37 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 37 1 m, 1 ≤ C.K → C.K ≤ 250 → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 37 (-1) m, 1 ≤ C.K → C.K ≤ 250 → False) := by
  have hsyr : ∀ k : ℕ, 1 ≤ k → k ≤ 250 → ∀ b : ℤ, b = 1 ∨ b = -1 → SyrOddCycleAny 37 b k → False := by
    intro k hk1 hk250 b hb c
    by_cases hk1_eq : k = 1
    · subst hk1_eq
      obtain ⟨_, heq⟩ := syrOddCycleAny_k1_min_one (by decide) hb c
      let v := c.v ⟨0, c.hk⟩
      change (37 : ℤ) + b = ((2 ^ v : ℕ) : ℤ) at heq
      have hv_lt : v ≤ 6 := by
        by_contra hgt
        have h64 : (64 : ℕ) ≤ 2 ^ v := by
          have h6 : (2 : ℕ) ^ 6 = 64 := by decide
          rw [← h6]; exact Nat.pow_le_pow_right (by decide) (by omega)
        have h64z : (64 : ℤ) ≤ ((2 ^ v : ℕ) : ℤ) := by exact_mod_cast h64
        omega
      rcases hb with rfl | rfl <;> (interval_cases v <;> simp at heq)
    · rcases hb with rfl | rfl
      · exact dr_37p_range_empty k (by omega) hk250 c
      · exact dr_37m_range_empty k (by omega) hk250 c
  refine ⟨hsyr, ?_, ?_⟩
  · intro m C hK1 hK250
    obtain ⟨K_min, _, hKm1, _, _, hdvd, _, c, _⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by decide) (by decide) (Or.inl rfl) C
    exact hsyr K_min hKm1 (le_trans (Nat.le_of_dvd (by omega) hdvd) hK250) 1 (Or.inl rfl) c
  · intro m C hK1 hK250
    obtain ⟨K_min, _, hKm1, _, _, hdvd, _, c, _⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by decide) (by decide) (Or.inr rfl) C
    exact hsyr K_min hKm1 (le_trans (Nat.le_of_dvd (by omega) hdvd) hK250) (-1) (Or.inr rfl) c


/-- Direct-Return closure for `39x ± 1` (`1 ≤ C.K ≤ 250`): BOTH sign-cases EMPTY! -/
theorem thirtyNine_x_pm_one_le_250_empty :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → ∀ b : ℤ, b = 1 ∨ b = -1 → SyrOddCycleAny 39 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 39 1 m, 1 ≤ C.K → C.K ≤ 250 → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 39 (-1) m, 1 ≤ C.K → C.K ≤ 250 → False) := by
  have hsyr : ∀ k : ℕ, 1 ≤ k → k ≤ 250 → ∀ b : ℤ, b = 1 ∨ b = -1 → SyrOddCycleAny 39 b k → False := by
    intro k hk1 hk250 b hb c
    by_cases hk1_eq : k = 1
    · subst hk1_eq
      obtain ⟨_, heq⟩ := syrOddCycleAny_k1_min_one (by decide) hb c
      let v := c.v ⟨0, c.hk⟩
      change (39 : ℤ) + b = ((2 ^ v : ℕ) : ℤ) at heq
      have hv_lt : v ≤ 6 := by
        by_contra hgt
        have h64 : (64 : ℕ) ≤ 2 ^ v := by
          have h6 : (2 : ℕ) ^ 6 = 64 := by decide
          rw [← h6]; exact Nat.pow_le_pow_right (by decide) (by omega)
        have h64z : (64 : ℤ) ≤ ((2 ^ v : ℕ) : ℤ) := by exact_mod_cast h64
        omega
      rcases hb with rfl | rfl <;> (interval_cases v <;> simp at heq)
    · rcases hb with rfl | rfl
      · exact dr_39p_range_empty k (by omega) hk250 c
      · exact dr_39m_range_empty k (by omega) hk250 c
  refine ⟨hsyr, ?_, ?_⟩
  · intro m C hK1 hK250
    obtain ⟨K_min, _, hKm1, _, _, hdvd, _, c, _⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by decide) (by decide) (Or.inl rfl) C
    exact hsyr K_min hKm1 (le_trans (Nat.le_of_dvd (by omega) hdvd) hK250) 1 (Or.inl rfl) c
  · intro m C hK1 hK250
    obtain ⟨K_min, _, hKm1, _, _, hdvd, _, c, _⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by decide) (by decide) (Or.inr rfl) C
    exact hsyr K_min hKm1 (le_trans (Nat.le_of_dvd (by omega) hdvd) hK250) (-1) (Or.inr rfl) c


/-- Direct-Return closure for `41x ± 1` (`1 ≤ C.K ≤ 250`): BOTH sign-cases EMPTY! -/
theorem fortyOne_x_pm_one_le_250_empty :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → ∀ b : ℤ, b = 1 ∨ b = -1 → SyrOddCycleAny 41 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 41 1 m, 1 ≤ C.K → C.K ≤ 250 → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 41 (-1) m, 1 ≤ C.K → C.K ≤ 250 → False) := by
  have hsyr : ∀ k : ℕ, 1 ≤ k → k ≤ 250 → ∀ b : ℤ, b = 1 ∨ b = -1 → SyrOddCycleAny 41 b k → False := by
    intro k hk1 hk250 b hb c
    by_cases hk1_eq : k = 1
    · subst hk1_eq
      obtain ⟨_, heq⟩ := syrOddCycleAny_k1_min_one (by decide) hb c
      let v := c.v ⟨0, c.hk⟩
      change (41 : ℤ) + b = ((2 ^ v : ℕ) : ℤ) at heq
      have hv_lt : v ≤ 6 := by
        by_contra hgt
        have h64 : (64 : ℕ) ≤ 2 ^ v := by
          have h6 : (2 : ℕ) ^ 6 = 64 := by decide
          rw [← h6]; exact Nat.pow_le_pow_right (by decide) (by omega)
        have h64z : (64 : ℤ) ≤ ((2 ^ v : ℕ) : ℤ) := by exact_mod_cast h64
        omega
      rcases hb with rfl | rfl <;> (interval_cases v <;> simp at heq)
    · rcases hb with rfl | rfl
      · exact dr_41p_range_empty k (by omega) hk250 c
      · exact dr_41m_range_empty k (by omega) hk250 c
  refine ⟨hsyr, ?_, ?_⟩
  · intro m C hK1 hK250
    obtain ⟨K_min, _, hKm1, _, _, hdvd, _, c, _⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by decide) (by decide) (Or.inl rfl) C
    exact hsyr K_min hKm1 (le_trans (Nat.le_of_dvd (by omega) hdvd) hK250) 1 (Or.inl rfl) c
  · intro m C hK1 hK250
    obtain ⟨K_min, _, hKm1, _, _, hdvd, _, c, _⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by decide) (by decide) (Or.inr rfl) C
    exact hsyr K_min hKm1 (le_trans (Nat.le_of_dvd (by omega) hdvd) hK250) (-1) (Or.inr rfl) c


/-- Direct-Return closure for `43x ± 1` (`1 ≤ C.K ≤ 250`): BOTH sign-cases EMPTY! -/
theorem fortyThree_x_pm_one_le_250_empty :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → ∀ b : ℤ, b = 1 ∨ b = -1 → SyrOddCycleAny 43 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 43 1 m, 1 ≤ C.K → C.K ≤ 250 → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 43 (-1) m, 1 ≤ C.K → C.K ≤ 250 → False) := by
  have hsyr : ∀ k : ℕ, 1 ≤ k → k ≤ 250 → ∀ b : ℤ, b = 1 ∨ b = -1 → SyrOddCycleAny 43 b k → False := by
    intro k hk1 hk250 b hb c
    by_cases hk1_eq : k = 1
    · subst hk1_eq
      obtain ⟨_, heq⟩ := syrOddCycleAny_k1_min_one (by decide) hb c
      let v := c.v ⟨0, c.hk⟩
      change (43 : ℤ) + b = ((2 ^ v : ℕ) : ℤ) at heq
      have hv_lt : v ≤ 6 := by
        by_contra hgt
        have h64 : (64 : ℕ) ≤ 2 ^ v := by
          have h6 : (2 : ℕ) ^ 6 = 64 := by decide
          rw [← h6]; exact Nat.pow_le_pow_right (by decide) (by omega)
        have h64z : (64 : ℤ) ≤ ((2 ^ v : ℕ) : ℤ) := by exact_mod_cast h64
        omega
      rcases hb with rfl | rfl <;> (interval_cases v <;> simp at heq)
    · rcases hb with rfl | rfl
      · exact dr_43p_range_empty k (by omega) hk250 c
      · exact dr_43m_range_empty k (by omega) hk250 c
  refine ⟨hsyr, ?_, ?_⟩
  · intro m C hK1 hK250
    obtain ⟨K_min, _, hKm1, _, _, hdvd, _, c, _⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by decide) (by decide) (Or.inl rfl) C
    exact hsyr K_min hKm1 (le_trans (Nat.le_of_dvd (by omega) hdvd) hK250) 1 (Or.inl rfl) c
  · intro m C hK1 hK250
    obtain ⟨K_min, _, hKm1, _, _, hdvd, _, c, _⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by decide) (by decide) (Or.inr rfl) C
    exact hsyr K_min hKm1 (le_trans (Nat.le_of_dvd (by omega) hdvd) hK250) (-1) (Or.inr rfl) c


/-- Direct-Return closure for `45x ± 1` (`1 ≤ C.K ≤ 250`): BOTH sign-cases EMPTY! -/
theorem fortyFive_x_pm_one_le_250_empty :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → ∀ b : ℤ, b = 1 ∨ b = -1 → SyrOddCycleAny 45 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 45 1 m, 1 ≤ C.K → C.K ≤ 250 → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 45 (-1) m, 1 ≤ C.K → C.K ≤ 250 → False) := by
  have hsyr : ∀ k : ℕ, 1 ≤ k → k ≤ 250 → ∀ b : ℤ, b = 1 ∨ b = -1 → SyrOddCycleAny 45 b k → False := by
    intro k hk1 hk250 b hb c
    by_cases hk1_eq : k = 1
    · subst hk1_eq
      obtain ⟨_, heq⟩ := syrOddCycleAny_k1_min_one (by decide) hb c
      let v := c.v ⟨0, c.hk⟩
      change (45 : ℤ) + b = ((2 ^ v : ℕ) : ℤ) at heq
      have hv_lt : v ≤ 6 := by
        by_contra hgt
        have h64 : (64 : ℕ) ≤ 2 ^ v := by
          have h6 : (2 : ℕ) ^ 6 = 64 := by decide
          rw [← h6]; exact Nat.pow_le_pow_right (by decide) (by omega)
        have h64z : (64 : ℤ) ≤ ((2 ^ v : ℕ) : ℤ) := by exact_mod_cast h64
        omega
      rcases hb with rfl | rfl <;> (interval_cases v <;> simp at heq)
    · rcases hb with rfl | rfl
      · exact dr_45p_range_empty k (by omega) hk250 c
      · exact dr_45m_range_empty k (by omega) hk250 c
  refine ⟨hsyr, ?_, ?_⟩
  · intro m C hK1 hK250
    obtain ⟨K_min, _, hKm1, _, _, hdvd, _, c, _⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by decide) (by decide) (Or.inl rfl) C
    exact hsyr K_min hKm1 (le_trans (Nat.le_of_dvd (by omega) hdvd) hK250) 1 (Or.inl rfl) c
  · intro m C hK1 hK250
    obtain ⟨K_min, _, hKm1, _, _, hdvd, _, c, _⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by decide) (by decide) (Or.inr rfl) C
    exact hsyr K_min hKm1 (le_trans (Nat.le_of_dvd (by omega) hdvd) hK250) (-1) (Or.inr rfl) c


/-- Direct-Return closure for `47x ± 1` (`1 ≤ C.K ≤ 250`): BOTH sign-cases EMPTY! -/
theorem fortySeven_x_pm_one_le_250_empty :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → ∀ b : ℤ, b = 1 ∨ b = -1 → SyrOddCycleAny 47 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 47 1 m, 1 ≤ C.K → C.K ≤ 250 → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 47 (-1) m, 1 ≤ C.K → C.K ≤ 250 → False) := by
  have hsyr : ∀ k : ℕ, 1 ≤ k → k ≤ 250 → ∀ b : ℤ, b = 1 ∨ b = -1 → SyrOddCycleAny 47 b k → False := by
    intro k hk1 hk250 b hb c
    by_cases hk1_eq : k = 1
    · subst hk1_eq
      obtain ⟨_, heq⟩ := syrOddCycleAny_k1_min_one (by decide) hb c
      let v := c.v ⟨0, c.hk⟩
      change (47 : ℤ) + b = ((2 ^ v : ℕ) : ℤ) at heq
      have hv_lt : v ≤ 6 := by
        by_contra hgt
        have h64 : (64 : ℕ) ≤ 2 ^ v := by
          have h6 : (2 : ℕ) ^ 6 = 64 := by decide
          rw [← h6]; exact Nat.pow_le_pow_right (by decide) (by omega)
        have h64z : (64 : ℤ) ≤ ((2 ^ v : ℕ) : ℤ) := by exact_mod_cast h64
        omega
      rcases hb with rfl | rfl <;> (interval_cases v <;> simp at heq)
    · rcases hb with rfl | rfl
      · exact dr_47p_range_empty k (by omega) hk250 c
      · exact dr_47m_range_empty k (by omega) hk250 c
  refine ⟨hsyr, ?_, ?_⟩
  · intro m C hK1 hK250
    obtain ⟨K_min, _, hKm1, _, _, hdvd, _, c, _⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by decide) (by decide) (Or.inl rfl) C
    exact hsyr K_min hKm1 (le_trans (Nat.le_of_dvd (by omega) hdvd) hK250) 1 (Or.inl rfl) c
  · intro m C hK1 hK250
    obtain ⟨K_min, _, hKm1, _, _, hdvd, _, c, _⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by decide) (by decide) (Or.inr rfl) C
    exact hsyr K_min hKm1 (le_trans (Nat.le_of_dvd (by omega) hdvd) hK250) (-1) (Or.inr rfl) c


/-- Direct-Return closure for `49x ± 1` (`1 ≤ C.K ≤ 250`): BOTH sign-cases EMPTY! -/
theorem fortyNine_x_pm_one_le_250_empty :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → ∀ b : ℤ, b = 1 ∨ b = -1 → SyrOddCycleAny 49 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 49 1 m, 1 ≤ C.K → C.K ≤ 250 → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 49 (-1) m, 1 ≤ C.K → C.K ≤ 250 → False) := by
  have hsyr : ∀ k : ℕ, 1 ≤ k → k ≤ 250 → ∀ b : ℤ, b = 1 ∨ b = -1 → SyrOddCycleAny 49 b k → False := by
    intro k hk1 hk250 b hb c
    by_cases hk1_eq : k = 1
    · subst hk1_eq
      obtain ⟨_, heq⟩ := syrOddCycleAny_k1_min_one (by decide) hb c
      let v := c.v ⟨0, c.hk⟩
      change (49 : ℤ) + b = ((2 ^ v : ℕ) : ℤ) at heq
      have hv_lt : v ≤ 6 := by
        by_contra hgt
        have h64 : (64 : ℕ) ≤ 2 ^ v := by
          have h6 : (2 : ℕ) ^ 6 = 64 := by decide
          rw [← h6]; exact Nat.pow_le_pow_right (by decide) (by omega)
        have h64z : (64 : ℤ) ≤ ((2 ^ v : ℕ) : ℤ) := by exact_mod_cast h64
        omega
      rcases hb with rfl | rfl <;> (interval_cases v <;> simp at heq)
    · rcases hb with rfl | rfl
      · exact dr_49p_range_empty k (by omega) hk250 c
      · exact dr_49m_range_empty k (by omega) hk250 c
  refine ⟨hsyr, ?_, ?_⟩
  · intro m C hK1 hK250
    obtain ⟨K_min, _, hKm1, _, _, hdvd, _, c, _⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by decide) (by decide) (Or.inl rfl) C
    exact hsyr K_min hKm1 (le_trans (Nat.le_of_dvd (by omega) hdvd) hK250) 1 (Or.inl rfl) c
  · intro m C hK1 hK250
    obtain ⟨K_min, _, hKm1, _, _, hdvd, _, c, _⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by decide) (by decide) (Or.inr rfl) C
    exact hsyr K_min hKm1 (le_trans (Nat.le_of_dvd (by omega) hdvd) hK250) (-1) (Or.inr rfl) c


/-- Direct-Return closure for `51x ± 1` (`1 ≤ C.K ≤ 250`): BOTH sign-cases EMPTY! -/
theorem fiftyOne_x_pm_one_le_250_empty :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → ∀ b : ℤ, b = 1 ∨ b = -1 → SyrOddCycleAny 51 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 51 1 m, 1 ≤ C.K → C.K ≤ 250 → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 51 (-1) m, 1 ≤ C.K → C.K ≤ 250 → False) := by
  have hsyr : ∀ k : ℕ, 1 ≤ k → k ≤ 250 → ∀ b : ℤ, b = 1 ∨ b = -1 → SyrOddCycleAny 51 b k → False := by
    intro k hk1 hk250 b hb c
    by_cases hk1_eq : k = 1
    · subst hk1_eq
      obtain ⟨_, heq⟩ := syrOddCycleAny_k1_min_one (by decide) hb c
      let v := c.v ⟨0, c.hk⟩
      change (51 : ℤ) + b = ((2 ^ v : ℕ) : ℤ) at heq
      have hv_lt : v ≤ 6 := by
        by_contra hgt
        have h64 : (64 : ℕ) ≤ 2 ^ v := by
          have h6 : (2 : ℕ) ^ 6 = 64 := by decide
          rw [← h6]; exact Nat.pow_le_pow_right (by decide) (by omega)
        have h64z : (64 : ℤ) ≤ ((2 ^ v : ℕ) : ℤ) := by exact_mod_cast h64
        omega
      rcases hb with rfl | rfl <;> (interval_cases v <;> simp at heq)
    · rcases hb with rfl | rfl
      · exact dr_51p_range_empty k (by omega) hk250 c
      · exact dr_51m_range_empty k (by omega) hk250 c
  refine ⟨hsyr, ?_, ?_⟩
  · intro m C hK1 hK250
    obtain ⟨K_min, _, hKm1, _, _, hdvd, _, c, _⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by decide) (by decide) (Or.inl rfl) C
    exact hsyr K_min hKm1 (le_trans (Nat.le_of_dvd (by omega) hdvd) hK250) 1 (Or.inl rfl) c
  · intro m C hK1 hK250
    obtain ⟨K_min, _, hKm1, _, _, hdvd, _, c, _⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by decide) (by decide) (Or.inr rfl) C
    exact hsyr K_min hKm1 (le_trans (Nat.le_of_dvd (by omega) hdvd) hK250) (-1) (Or.inr rfl) c


/-- Direct-Return closure for `53x ± 1` (`1 ≤ C.K ≤ 250`): BOTH sign-cases EMPTY! -/
theorem fiftyThree_x_pm_one_le_250_empty :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → ∀ b : ℤ, b = 1 ∨ b = -1 → SyrOddCycleAny 53 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 53 1 m, 1 ≤ C.K → C.K ≤ 250 → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 53 (-1) m, 1 ≤ C.K → C.K ≤ 250 → False) := by
  have hsyr : ∀ k : ℕ, 1 ≤ k → k ≤ 250 → ∀ b : ℤ, b = 1 ∨ b = -1 → SyrOddCycleAny 53 b k → False := by
    intro k hk1 hk250 b hb c
    by_cases hk1_eq : k = 1
    · subst hk1_eq
      obtain ⟨_, heq⟩ := syrOddCycleAny_k1_min_one (by decide) hb c
      let v := c.v ⟨0, c.hk⟩
      change (53 : ℤ) + b = ((2 ^ v : ℕ) : ℤ) at heq
      have hv_lt : v ≤ 6 := by
        by_contra hgt
        have h64 : (64 : ℕ) ≤ 2 ^ v := by
          have h6 : (2 : ℕ) ^ 6 = 64 := by decide
          rw [← h6]; exact Nat.pow_le_pow_right (by decide) (by omega)
        have h64z : (64 : ℤ) ≤ ((2 ^ v : ℕ) : ℤ) := by exact_mod_cast h64
        omega
      rcases hb with rfl | rfl <;> (interval_cases v <;> simp at heq)
    · rcases hb with rfl | rfl
      · exact dr_53p_range_empty k (by omega) hk250 c
      · exact dr_53m_range_empty k (by omega) hk250 c
  refine ⟨hsyr, ?_, ?_⟩
  · intro m C hK1 hK250
    obtain ⟨K_min, _, hKm1, _, _, hdvd, _, c, _⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by decide) (by decide) (Or.inl rfl) C
    exact hsyr K_min hKm1 (le_trans (Nat.le_of_dvd (by omega) hdvd) hK250) 1 (Or.inl rfl) c
  · intro m C hK1 hK250
    obtain ⟨K_min, _, hKm1, _, _, hdvd, _, c, _⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by decide) (by decide) (Or.inr rfl) C
    exact hsyr K_min hKm1 (le_trans (Nat.le_of_dvd (by omega) hdvd) hK250) (-1) (Or.inr rfl) c


/-- Direct-Return closure for `55x ± 1` (`1 ≤ C.K ≤ 250`): BOTH sign-cases EMPTY! -/
theorem fiftyFive_x_pm_one_le_250_empty :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → ∀ b : ℤ, b = 1 ∨ b = -1 → SyrOddCycleAny 55 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 55 1 m, 1 ≤ C.K → C.K ≤ 250 → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 55 (-1) m, 1 ≤ C.K → C.K ≤ 250 → False) := by
  have hsyr : ∀ k : ℕ, 1 ≤ k → k ≤ 250 → ∀ b : ℤ, b = 1 ∨ b = -1 → SyrOddCycleAny 55 b k → False := by
    intro k hk1 hk250 b hb c
    by_cases hk1_eq : k = 1
    · subst hk1_eq
      obtain ⟨_, heq⟩ := syrOddCycleAny_k1_min_one (by decide) hb c
      let v := c.v ⟨0, c.hk⟩
      change (55 : ℤ) + b = ((2 ^ v : ℕ) : ℤ) at heq
      have hv_lt : v ≤ 6 := by
        by_contra hgt
        have h64 : (64 : ℕ) ≤ 2 ^ v := by
          have h6 : (2 : ℕ) ^ 6 = 64 := by decide
          rw [← h6]; exact Nat.pow_le_pow_right (by decide) (by omega)
        have h64z : (64 : ℤ) ≤ ((2 ^ v : ℕ) : ℤ) := by exact_mod_cast h64
        omega
      rcases hb with rfl | rfl <;> (interval_cases v <;> simp at heq)
    · rcases hb with rfl | rfl
      · exact dr_55p_range_empty k (by omega) hk250 c
      · exact dr_55m_range_empty k (by omega) hk250 c
  refine ⟨hsyr, ?_, ?_⟩
  · intro m C hK1 hK250
    obtain ⟨K_min, _, hKm1, _, _, hdvd, _, c, _⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by decide) (by decide) (Or.inl rfl) C
    exact hsyr K_min hKm1 (le_trans (Nat.le_of_dvd (by omega) hdvd) hK250) 1 (Or.inl rfl) c
  · intro m C hK1 hK250
    obtain ⟨K_min, _, hKm1, _, _, hdvd, _, c, _⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by decide) (by decide) (Or.inr rfl) C
    exact hsyr K_min hKm1 (le_trans (Nat.le_of_dvd (by omega) hdvd) hK250) (-1) (Or.inr rfl) c


/-- Direct-Return closure for `57x ± 1` (`1 ≤ C.K ≤ 250`): BOTH sign-cases EMPTY! -/
theorem fiftySeven_x_pm_one_le_250_empty :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → ∀ b : ℤ, b = 1 ∨ b = -1 → SyrOddCycleAny 57 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 57 1 m, 1 ≤ C.K → C.K ≤ 250 → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 57 (-1) m, 1 ≤ C.K → C.K ≤ 250 → False) := by
  have hsyr : ∀ k : ℕ, 1 ≤ k → k ≤ 250 → ∀ b : ℤ, b = 1 ∨ b = -1 → SyrOddCycleAny 57 b k → False := by
    intro k hk1 hk250 b hb c
    by_cases hk1_eq : k = 1
    · subst hk1_eq
      obtain ⟨_, heq⟩ := syrOddCycleAny_k1_min_one (by decide) hb c
      let v := c.v ⟨0, c.hk⟩
      change (57 : ℤ) + b = ((2 ^ v : ℕ) : ℤ) at heq
      have hv_lt : v ≤ 6 := by
        by_contra hgt
        have h64 : (64 : ℕ) ≤ 2 ^ v := by
          have h6 : (2 : ℕ) ^ 6 = 64 := by decide
          rw [← h6]; exact Nat.pow_le_pow_right (by decide) (by omega)
        have h64z : (64 : ℤ) ≤ ((2 ^ v : ℕ) : ℤ) := by exact_mod_cast h64
        omega
      rcases hb with rfl | rfl <;> (interval_cases v <;> simp at heq)
    · rcases hb with rfl | rfl
      · exact dr_57p_range_empty k (by omega) hk250 c
      · exact dr_57m_range_empty k (by omega) hk250 c
  refine ⟨hsyr, ?_, ?_⟩
  · intro m C hK1 hK250
    obtain ⟨K_min, _, hKm1, _, _, hdvd, _, c, _⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by decide) (by decide) (Or.inl rfl) C
    exact hsyr K_min hKm1 (le_trans (Nat.le_of_dvd (by omega) hdvd) hK250) 1 (Or.inl rfl) c
  · intro m C hK1 hK250
    obtain ⟨K_min, _, hKm1, _, _, hdvd, _, c, _⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by decide) (by decide) (Or.inr rfl) C
    exact hsyr K_min hKm1 (le_trans (Nat.le_of_dvd (by omega) hdvd) hK250) (-1) (Or.inr rfl) c


/-- Direct-Return closure for `59x ± 1` (`1 ≤ C.K ≤ 250`): BOTH sign-cases EMPTY! -/
theorem fiftyNine_x_pm_one_le_250_empty :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → ∀ b : ℤ, b = 1 ∨ b = -1 → SyrOddCycleAny 59 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 59 1 m, 1 ≤ C.K → C.K ≤ 250 → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 59 (-1) m, 1 ≤ C.K → C.K ≤ 250 → False) := by
  have hsyr : ∀ k : ℕ, 1 ≤ k → k ≤ 250 → ∀ b : ℤ, b = 1 ∨ b = -1 → SyrOddCycleAny 59 b k → False := by
    intro k hk1 hk250 b hb c
    by_cases hk1_eq : k = 1
    · subst hk1_eq
      obtain ⟨_, heq⟩ := syrOddCycleAny_k1_min_one (by decide) hb c
      let v := c.v ⟨0, c.hk⟩
      change (59 : ℤ) + b = ((2 ^ v : ℕ) : ℤ) at heq
      have hv_lt : v ≤ 6 := by
        by_contra hgt
        have h64 : (64 : ℕ) ≤ 2 ^ v := by
          have h6 : (2 : ℕ) ^ 6 = 64 := by decide
          rw [← h6]; exact Nat.pow_le_pow_right (by decide) (by omega)
        have h64z : (64 : ℤ) ≤ ((2 ^ v : ℕ) : ℤ) := by exact_mod_cast h64
        omega
      rcases hb with rfl | rfl <;> (interval_cases v <;> simp at heq)
    · rcases hb with rfl | rfl
      · exact dr_59p_range_empty k (by omega) hk250 c
      · exact dr_59m_range_empty k (by omega) hk250 c
  refine ⟨hsyr, ?_, ?_⟩
  · intro m C hK1 hK250
    obtain ⟨K_min, _, hKm1, _, _, hdvd, _, c, _⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by decide) (by decide) (Or.inl rfl) C
    exact hsyr K_min hKm1 (le_trans (Nat.le_of_dvd (by omega) hdvd) hK250) 1 (Or.inl rfl) c
  · intro m C hK1 hK250
    obtain ⟨K_min, _, hKm1, _, _, hdvd, _, c, _⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by decide) (by decide) (Or.inr rfl) C
    exact hsyr K_min hKm1 (le_trans (Nat.le_of_dvd (by omega) hdvd) hK250) (-1) (Or.inr rfl) c


/-- **§2a `[31, 33, 35, 37, 39]x ± 1` Direct-Return Closure (`1 ≤ C.K ≤ 250`)**:
ZERO nontrivial cycles across all `10` sign-cases: `ONLY {1}` at `31x + 1` (`B_max = 21,517`) and `33x - 1` (`B_max = 1,113`);
all remaining `8/10` sign-cases are EMPTY (`False`)! -/
theorem thirtyOne_to_thirtyNine_le_250_complete :
    ∀ a ∈ [31, 33, 35, 37, 39], ∀ b : ℤ, b = 1 ∨ b = -1 →
      (∀ k : ℕ, 1 ≤ k → k ≤ 250 → ∀ c : SyrOddCycleAny a b k,
        k = 1 ∧ c.x ⟨0, c.hk⟩ = 1 ∧ ((a = 31 ∧ b = 1) ∨ (a = 33 ∧ b = -1))) ∧
      (∀ m : ℕ, ∀ C : AxbMCycle a b m, 1 ≤ C.K → C.K ≤ 250 →
        C.t ⟨0, C.hm⟩ = 1 ∧ ((a = 31 ∧ b = 1) ∨ (a = 33 ∧ b = -1))) := by
  intro a ha b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · rcases hb with rfl | rfl
    · exact ⟨fun k hk1 hk250 c => let h := thirtyOne_x_pm_one_le_250_complete.1 k hk1 hk250 c; ⟨h.1, h.2, Or.inl ⟨rfl, rfl⟩⟩,
        fun m C hK1 hK250 => ⟨thirtyOne_x_pm_one_le_250_complete.2.1 m C hK1 hK250, Or.inl ⟨rfl, rfl⟩⟩⟩
    · exact ⟨fun k hk1 hk250 c => False.elim (thirtyOne_x_pm_one_le_250_complete.2.2.2.1 k hk1 hk250 c),
        fun m C hK1 hK250 => False.elim (thirtyOne_x_pm_one_le_250_complete.2.2.2.2 m C hK1 hK250)⟩
  · rcases hb with rfl | rfl
    · exact ⟨fun k hk1 hk250 c => False.elim (thirtyThree_x_pm_one_le_250_complete.1 k hk1 hk250 c),
        fun m C hK1 hK250 => False.elim (thirtyThree_x_pm_one_le_250_complete.2.1 m C hK1 hK250)⟩
    · exact ⟨fun k hk1 hk250 c => let h := thirtyThree_x_pm_one_le_250_complete.2.2.1 k hk1 hk250 c; ⟨h.1, h.2, Or.inr ⟨rfl, rfl⟩⟩,
        fun m C hK1 hK250 => ⟨thirtyThree_x_pm_one_le_250_complete.2.2.2.1 m C hK1 hK250, Or.inr ⟨rfl, rfl⟩⟩⟩
  · rcases hb with rfl | rfl
    · exact ⟨fun k hk1 hk250 c => False.elim (thirtyFive_x_pm_one_le_250_empty.1 k hk1 hk250 1 (Or.inl rfl) c),
        fun m C hK1 hK250 => False.elim (thirtyFive_x_pm_one_le_250_empty.2.1 m C hK1 hK250)⟩
    · exact ⟨fun k hk1 hk250 c => False.elim (thirtyFive_x_pm_one_le_250_empty.1 k hk1 hk250 (-1) (Or.inr rfl) c),
        fun m C hK1 hK250 => False.elim (thirtyFive_x_pm_one_le_250_empty.2.2 m C hK1 hK250)⟩
  · rcases hb with rfl | rfl
    · exact ⟨fun k hk1 hk250 c => False.elim (thirtySeven_x_pm_one_le_250_empty.1 k hk1 hk250 1 (Or.inl rfl) c),
        fun m C hK1 hK250 => False.elim (thirtySeven_x_pm_one_le_250_empty.2.1 m C hK1 hK250)⟩
    · exact ⟨fun k hk1 hk250 c => False.elim (thirtySeven_x_pm_one_le_250_empty.1 k hk1 hk250 (-1) (Or.inr rfl) c),
        fun m C hK1 hK250 => False.elim (thirtySeven_x_pm_one_le_250_empty.2.2 m C hK1 hK250)⟩
  · rcases hb with rfl | rfl
    · exact ⟨fun k hk1 hk250 c => False.elim (thirtyNine_x_pm_one_le_250_empty.1 k hk1 hk250 1 (Or.inl rfl) c),
        fun m C hK1 hK250 => False.elim (thirtyNine_x_pm_one_le_250_empty.2.1 m C hK1 hK250)⟩
    · exact ⟨fun k hk1 hk250 c => False.elim (thirtyNine_x_pm_one_le_250_empty.1 k hk1 hk250 (-1) (Or.inr rfl) c),
        fun m C hK1 hK250 => False.elim (thirtyNine_x_pm_one_le_250_empty.2.2 m C hK1 hK250)⟩

/-- **§2b `[41, 43, 45, 47, 49]x ± 1` Direct-Return Closure (`1 ≤ C.K ≤ 250`, ALL `10/10` Sign-Cases EMPTY)**. -/
theorem fortyOne_to_fortyNine_le_250_empty :
    ∀ a ∈ [41, 43, 45, 47, 49], ∀ b : ℤ, b = 1 ∨ b = -1 →
      (∀ k : ℕ, 1 ≤ k → k ≤ 250 → SyrOddCycleAny a b k → False) ∧
      (∀ m : ℕ, ∀ C : AxbMCycle a b m, 1 ≤ C.K → C.K ≤ 250 → False) := by
  intro a ha b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · refine ⟨fun k hk1 hk250 c => fortyOne_x_pm_one_le_250_empty.1 k hk1 hk250 b hb c, ?_⟩
    rcases hb with rfl | rfl
    · exact fortyOne_x_pm_one_le_250_empty.2.1
    · exact fortyOne_x_pm_one_le_250_empty.2.2
  · refine ⟨fun k hk1 hk250 c => fortyThree_x_pm_one_le_250_empty.1 k hk1 hk250 b hb c, ?_⟩
    rcases hb with rfl | rfl
    · exact fortyThree_x_pm_one_le_250_empty.2.1
    · exact fortyThree_x_pm_one_le_250_empty.2.2
  · refine ⟨fun k hk1 hk250 c => fortyFive_x_pm_one_le_250_empty.1 k hk1 hk250 b hb c, ?_⟩
    rcases hb with rfl | rfl
    · exact fortyFive_x_pm_one_le_250_empty.2.1
    · exact fortyFive_x_pm_one_le_250_empty.2.2
  · refine ⟨fun k hk1 hk250 c => fortySeven_x_pm_one_le_250_empty.1 k hk1 hk250 b hb c, ?_⟩
    rcases hb with rfl | rfl
    · exact fortySeven_x_pm_one_le_250_empty.2.1
    · exact fortySeven_x_pm_one_le_250_empty.2.2
  · refine ⟨fun k hk1 hk250 c => fortyNine_x_pm_one_le_250_empty.1 k hk1 hk250 b hb c, ?_⟩
    rcases hb with rfl | rfl
    · exact fortyNine_x_pm_one_le_250_empty.2.1
    · exact fortyNine_x_pm_one_le_250_empty.2.2

/-- **§2c `[51, 53, 55, 57, 59]x ± 1` Direct-Return Closure (`1 ≤ C.K ≤ 250`, ALL `10/10` Sign-Cases EMPTY)**. -/
theorem fiftyOne_to_fiftyNine_le_250_empty :
    ∀ a ∈ [51, 53, 55, 57, 59], ∀ b : ℤ, b = 1 ∨ b = -1 →
      (∀ k : ℕ, 1 ≤ k → k ≤ 250 → SyrOddCycleAny a b k → False) ∧
      (∀ m : ℕ, ∀ C : AxbMCycle a b m, 1 ≤ C.K → C.K ≤ 250 → False) := by
  intro a ha b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · refine ⟨fun k hk1 hk250 c => fiftyOne_x_pm_one_le_250_empty.1 k hk1 hk250 b hb c, ?_⟩
    rcases hb with rfl | rfl
    · exact fiftyOne_x_pm_one_le_250_empty.2.1
    · exact fiftyOne_x_pm_one_le_250_empty.2.2
  · refine ⟨fun k hk1 hk250 c => fiftyThree_x_pm_one_le_250_empty.1 k hk1 hk250 b hb c, ?_⟩
    rcases hb with rfl | rfl
    · exact fiftyThree_x_pm_one_le_250_empty.2.1
    · exact fiftyThree_x_pm_one_le_250_empty.2.2
  · refine ⟨fun k hk1 hk250 c => fiftyFive_x_pm_one_le_250_empty.1 k hk1 hk250 b hb c, ?_⟩
    rcases hb with rfl | rfl
    · exact fiftyFive_x_pm_one_le_250_empty.2.1
    · exact fiftyFive_x_pm_one_le_250_empty.2.2
  · refine ⟨fun k hk1 hk250 c => fiftySeven_x_pm_one_le_250_empty.1 k hk1 hk250 b hb c, ?_⟩
    rcases hb with rfl | rfl
    · exact fiftySeven_x_pm_one_le_250_empty.2.1
    · exact fiftySeven_x_pm_one_le_250_empty.2.2
  · refine ⟨fun k hk1 hk250 c => fiftyNine_x_pm_one_le_250_empty.1 k hk1 hk250 b hb c, ?_⟩
    rcases hb with rfl | rfl
    · exact fiftyNine_x_pm_one_le_250_empty.2.1
    · exact fiftyNine_x_pm_one_le_250_empty.2.2

/-- **§2 Unified `[31..59]x ± 1` (`30` Sign-Cases, `1 ≤ C.K ≤ 250`) Complete Direct-Return Theorem**. -/
theorem thirtyOne_to_fiftyNine_le_250_complete :
    (∀ a ∈ [31, 33, 35, 37, 39], ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m : ℕ, ∀ C : AxbMCycle a b m, 1 ≤ C.K → C.K ≤ 250 →
        C.t ⟨0, C.hm⟩ = 1 ∧ ((a = 31 ∧ b = 1) ∨ (a = 33 ∧ b = -1))) ∧
    (∀ a ∈ [41, 43, 45, 47, 49], ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m : ℕ, ∀ C : AxbMCycle a b m, 1 ≤ C.K → C.K ≤ 250 → False) ∧
    (∀ a ∈ [51, 53, 55, 57, 59], ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m : ℕ, ∀ C : AxbMCycle a b m, 1 ≤ C.K → C.K ≤ 250 → False) :=
  ⟨fun a ha b hb m C hK1 hK250 => (thirtyOne_to_thirtyNine_le_250_complete a ha b hb).2 m C hK1 hK250,
   fun a ha b hb m C hK1 hK250 => (fortyOne_to_fortyNine_le_250_empty a ha b hb).2 m C hK1 hK250,
   fun a ha b hb m C hK1 hK250 => (fiftyOne_to_fiftyNine_le_250_empty a ha b hb).2 m C hK1 hK250⟩


end HighBaseDirectReturnExtensions


/-!
## §3. Unbounded `C.K = 21..25` Across `[5..31]` (`140` Sign-Cases Total, `ZERO` PNT)
-/

section UnboundedK21To25Closures


def checkK21_5_31 (j : ℕ) : Bool :=
  let a := 2 * j + 5
  if a ≤ 31 then checkFixedKSign a true 21 8 [] && checkFixedKSign a false 21 8 [] else true

private lemma k21_5_31_all_ok : allTree checkK21_5_31 4 0 = true := by decide

/-- Unbounded `C.K = 21` empty across `[5..31]` (`28` sign-cases, ZERO PNT). -/
theorem unbounded_twentyOne_odd_step_5_to_31_complete :
    ∀ a : ℕ, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 21 → False := by
  have hpow : (31 : ℕ) ^ 21 < (2 ^ 256) ^ 2 := by
    calc (31 : ℕ) ^ 21 < (2 ^ 5) ^ 21 := Nat.pow_lt_pow_left (by decide) (by decide)
      _ = 2 ^ 105 := by rw [← pow_mul]
      _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by decide)
      _ ≤ (2 ^ 256) ^ 2 := Nat.le_self_pow (by decide) _
  apply empty_fixedK_of_range 5 31 21 8 (by decide) hpow (by decide) (by decide)
  intro a ha5 ha31 _
  let j := (a - 5) / 2
  have hj : j < 2 ^ 4 := by omega
  have ha_eq : 2 * j + 5 = a := by omega
  have hp := allTree_sound checkK21_5_31 4 0 k21_5_31_all_ok j hj
  rw [zero_add] at hp; dsimp [checkK21_5_31] at hp; rw [ha_eq] at hp; simpa [ha31] using hp


/-- Complete `AxbMCycle a b m` (`C.K = 21`) characterization across `[5..31]` (`28` sign-cases). -/
theorem unbounded_twentyOne_odd_step_axbMCycle_5_to_31 :
    (∀ a, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 21 →
      (∀ t, 0 < t → t < C.S → compIterPM a b t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) →
      False) ∧
    (∀ a, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 21 →
      C.t ⟨0, C.hm⟩ = 1 ∨ (a = 5 ∧ b = 1 ∧ C.t ⟨0, C.hm⟩ ∈ [1, 3, 13, 33, 83, 17, 43, 27])) := by
  refine ⟨?_, ?_⟩
  · intro a ha5 ha31 ha_odd b hb m C hK hmin
    obtain ⟨c, _⟩ := axbMCycle_to_syrOddCycleAny_of_minPeriod (by omega) ha_odd hb C hmin
    rw [hK] at c
    exact unbounded_twentyOne_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · intro a ha5 ha31 ha_odd b hb m C hK
    obtain ⟨K_min, _, _, _, hK_eq, hdvd, _, c, hc0⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by omega) ha_odd hb C
    rw [hK] at hK_eq hdvd
    have hK_le : K_min ≤ 21 := Nat.le_of_dvd (by decide) hdvd
    have hK_cases : K_min = 1 ∨ K_min = 3 ∨ K_min = 7 ∨ K_min = 21 := by
      interval_cases K_min <;> (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr (rfl))) | omega)
    rcases hK_cases with rfl | rfl | rfl | rfl
    · left; rw [← hc0]; exact (syrOddCycleAny_k1_min_one (by omega) hb c).1
    · right
      obtain ⟨rfl, rfl, htri⟩ := UnboundedFourToEightCyclesAndTwoHundredToThreeFiftyZeroPNT.unbounded_k3_3_to_501_complete
        a (by omega) (by omega) ha_odd b hb (toFourEightC c)
      refine ⟨rfl, rfl, ?_⟩; rw [← hc0]
      rcases htri with ⟨i₀, h1, h2, h3⟩ | ⟨i₀, h1, h2, h3⟩ <;>
        [exact k3_mem_local c.hk i₀ h1 h2 h3; exact k3_mem_local2 c.hk i₀ h1 h2 h3]
    · exact False.elim (UnboundedFourToEightCyclesAndTwoHundredToThreeFiftyZeroPNT.unbounded_seven_odd_step_5_to_501_empty
        a ha5 (by omega) ha_odd b hb (toFourEightC c))
    · exact False.elim (unbounded_twentyOne_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c)

def checkK22_5_31 (j : ℕ) : Bool :=
  let a := 2 * j + 5
  if a ≤ 31 then checkFixedKSign a true 22 7 [] && checkFixedKSign a false 22 7 [] else true

private lemma k22_5_31_all_ok : allTree checkK22_5_31 4 0 = true := by decide

/-- Unbounded `C.K = 22` empty across `[5..31]` (`28` sign-cases, ZERO PNT). -/
theorem unbounded_twentyTwo_odd_step_5_to_31_complete :
    ∀ a : ℕ, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 22 → False := by
  have hpow : (31 : ℕ) ^ 22 < (2 ^ 256) ^ 2 := by
    calc (31 : ℕ) ^ 22 < (2 ^ 5) ^ 22 := Nat.pow_lt_pow_left (by decide) (by decide)
      _ = 2 ^ 110 := by rw [← pow_mul]
      _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by decide)
      _ ≤ (2 ^ 256) ^ 2 := Nat.le_self_pow (by decide) _
  apply empty_fixedK_of_range 5 31 22 7 (by decide) hpow (by decide) (by decide)
  intro a ha5 ha31 _
  let j := (a - 5) / 2
  have hj : j < 2 ^ 4 := by omega
  have ha_eq : 2 * j + 5 = a := by omega
  have hp := allTree_sound checkK22_5_31 4 0 k22_5_31_all_ok j hj
  rw [zero_add] at hp; dsimp [checkK22_5_31] at hp; rw [ha_eq] at hp; simpa [ha31] using hp


/-- Complete `AxbMCycle a b m` (`C.K = 22`) characterization across `[5..31]` (`28` sign-cases). -/
theorem unbounded_twentyTwo_odd_step_axbMCycle_5_to_31 :
    (∀ a, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 22 →
      (∀ t, 0 < t → t < C.S → compIterPM a b t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) →
      False) ∧
    (∀ a, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 22 →
      C.t ⟨0, C.hm⟩ = 1 ∨ (a = 5 ∧ b = 1 ∧ (C.t ⟨0, C.hm⟩ = 1 ∨ C.t ⟨0, C.hm⟩ = 3))) := by
  refine ⟨?_, ?_⟩
  · intro a ha5 ha31 ha_odd b hb m C hK hmin
    obtain ⟨c, _⟩ := axbMCycle_to_syrOddCycleAny_of_minPeriod (by omega) ha_odd hb C hmin
    rw [hK] at c
    exact unbounded_twentyTwo_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · intro a ha5 ha31 ha_odd b hb m C hK
    obtain ⟨K_min, _, _, _, hK_eq, hdvd, _, c, hc0⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by omega) ha_odd hb C
    rw [hK] at hK_eq hdvd
    have hK_le : K_min ≤ 22 := Nat.le_of_dvd (by decide) hdvd
    have hK_cases : K_min = 1 ∨ K_min = 2 ∨ K_min = 11 ∨ K_min = 22 := by
      interval_cases K_min <;> (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr (rfl))) | omega)
    rcases hK_cases with rfl | rfl | rfl | rfl
    · left; rw [← hc0]; exact (syrOddCycleAny_k1_min_one (by omega) hb c).1
    · right
      rcases UnboundedFourToEightCyclesAndTwoHundredToThreeFiftyZeroPNT.unbounded_k2_3_to_2001_complete
          a (by omega) (by omega) ha_odd b hb (toFourEightC c) with
        ⟨rfl, _⟩ | ⟨rfl, rfl, i₀, h1, h3⟩ | ⟨rfl, _⟩
      · omega
      · refine ⟨rfl, rfl, ?_⟩
        have hfin : c.x ⟨0, c.hk⟩ = 1 ∨ c.x ⟨0, c.hk⟩ = 3 := k2_pair_local c.hk i₀ h1 h3
        rw [← hc0]; exact hfin
      · omega
    · exact False.elim (unbounded_eleven_odd_step_5_to_101_complete a ha5 (by omega) ha_odd b hb c)
    · exact False.elim (unbounded_twentyTwo_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c)

def checkK23_5_31 (j : ℕ) : Bool :=
  let a := 2 * j + 5
  if a ≤ 31 then checkFixedKSign a true 23 7 [] && checkFixedKSign a false 23 7 [] else true

private lemma k23_5_31_all_ok : allTree checkK23_5_31 4 0 = true := by decide

/-- Unbounded `C.K = 23` empty across `[5..31]` (`28` sign-cases, ZERO PNT). -/
theorem unbounded_twentyThree_odd_step_5_to_31_complete :
    ∀ a : ℕ, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 23 → False := by
  have hpow : (31 : ℕ) ^ 23 < (2 ^ 256) ^ 2 := by
    calc (31 : ℕ) ^ 23 < (2 ^ 5) ^ 23 := Nat.pow_lt_pow_left (by decide) (by decide)
      _ = 2 ^ 115 := by rw [← pow_mul]
      _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by decide)
      _ ≤ (2 ^ 256) ^ 2 := Nat.le_self_pow (by decide) _
  apply empty_fixedK_of_range 5 31 23 7 (by decide) hpow (by decide) (by decide)
  intro a ha5 ha31 _
  let j := (a - 5) / 2
  have hj : j < 2 ^ 4 := by omega
  have ha_eq : 2 * j + 5 = a := by omega
  have hp := allTree_sound checkK23_5_31 4 0 k23_5_31_all_ok j hj
  rw [zero_add] at hp; dsimp [checkK23_5_31] at hp; rw [ha_eq] at hp; simpa [ha31] using hp


/-- Complete `AxbMCycle a b m` (`C.K = 23`) characterization across `[5..31]` (`28` sign-cases). -/
theorem unbounded_twentyThree_odd_step_axbMCycle_5_to_31 :
    (∀ a, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 23 →
      (∀ t, 0 < t → t < C.S → compIterPM a b t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) →
      False) ∧
    (∀ a, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 23 →
      C.t ⟨0, C.hm⟩ = 1) := by
  refine ⟨?_, ?_⟩
  · intro a ha5 ha31 ha_odd b hb m C hK hmin
    obtain ⟨c, _⟩ := axbMCycle_to_syrOddCycleAny_of_minPeriod (by omega) ha_odd hb C hmin
    rw [hK] at c
    exact unbounded_twentyThree_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · intro a ha5 ha31 ha_odd b hb m C hK
    obtain ⟨K_min, _, _, _, hK_eq, hdvd, _, c, hc0⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by omega) ha_odd hb C
    rw [hK] at hK_eq hdvd
    have hK_le : K_min ≤ 23 := Nat.le_of_dvd (by decide) hdvd
    have hK_cases : K_min = 1 ∨ K_min = 23 := by
      interval_cases K_min <;> (first | exact Or.inl rfl | exact Or.inr (rfl) | omega)
    rcases hK_cases with rfl | rfl
    · rw [← hc0]; exact (syrOddCycleAny_k1_min_one (by omega) hb c).1
    · exact False.elim (unbounded_twentyThree_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c)

def checkK24_5_31 (j : ℕ) : Bool :=
  let a := 2 * j + 5
  if a ≤ 31 then checkFixedKSign a true 24 6 [] && checkFixedKSign a false 24 6 [] else true

private lemma k24_5_31_all_ok : allTree checkK24_5_31 4 0 = true := by decide

/-- Unbounded `C.K = 24` empty across `[5..31]` (`28` sign-cases, ZERO PNT). -/
theorem unbounded_twentyFour_odd_step_5_to_31_complete :
    ∀ a : ℕ, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 24 → False := by
  have hpow : (31 : ℕ) ^ 24 < (2 ^ 256) ^ 2 := by
    calc (31 : ℕ) ^ 24 < (2 ^ 5) ^ 24 := Nat.pow_lt_pow_left (by decide) (by decide)
      _ = 2 ^ 120 := by rw [← pow_mul]
      _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by decide)
      _ ≤ (2 ^ 256) ^ 2 := Nat.le_self_pow (by decide) _
  apply empty_fixedK_of_range 5 31 24 6 (by decide) hpow (by decide) (by decide)
  intro a ha5 ha31 _
  let j := (a - 5) / 2
  have hj : j < 2 ^ 4 := by omega
  have ha_eq : 2 * j + 5 = a := by omega
  have hp := allTree_sound checkK24_5_31 4 0 k24_5_31_all_ok j hj
  rw [zero_add] at hp; dsimp [checkK24_5_31] at hp; rw [ha_eq] at hp; simpa [ha31] using hp


/-- Complete `AxbMCycle a b m` (`C.K = 24`) characterization across `[5..31]` (`28` sign-cases). -/
theorem unbounded_twentyFour_odd_step_axbMCycle_5_to_31 :
    (∀ a, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 24 →
      (∀ t, 0 < t → t < C.S → compIterPM a b t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) →
      False) ∧
    (∀ a, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 24 →
      C.t ⟨0, C.hm⟩ = 1 ∨ (a = 5 ∧ b = 1 ∧ C.t ⟨0, C.hm⟩ ∈ [1, 3, 13, 33, 83, 17, 43, 27])) := by
  refine ⟨?_, ?_⟩
  · intro a ha5 ha31 ha_odd b hb m C hK hmin
    obtain ⟨c, _⟩ := axbMCycle_to_syrOddCycleAny_of_minPeriod (by omega) ha_odd hb C hmin
    rw [hK] at c
    exact unbounded_twentyFour_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · intro a ha5 ha31 ha_odd b hb m C hK
    obtain ⟨K_min, _, _, _, hK_eq, hdvd, _, c, hc0⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by omega) ha_odd hb C
    rw [hK] at hK_eq hdvd
    have hK_le : K_min ≤ 24 := Nat.le_of_dvd (by decide) hdvd
    have hK_cases : K_min = 1 ∨ K_min = 2 ∨ K_min = 3 ∨ K_min = 4 ∨ K_min = 6 ∨ K_min = 8 ∨ K_min = 12 ∨ K_min = 24 := by
      interval_cases K_min <;> (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr (Or.inl rfl))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))) | omega)
    rcases hK_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      refine ⟨rfl, rfl, ?_⟩; rw [← hc0]
      rcases htri with ⟨i₀, h1, h2, h3⟩ | ⟨i₀, h1, h2, h3⟩ <;>
        [exact k3_mem_local c.hk i₀ h1 h2 h3; exact k3_mem_local2 c.hk i₀ h1 h2 h3]
    · exact False.elim (UnboundedFourToEightCyclesAndTwoHundredToThreeFiftyZeroPNT.unbounded_four_odd_step_3_to_2001_complete
        a (by omega) (by omega) ha_odd b hb (toFourEightC c))
    · exact False.elim (UnboundedFourToEightCyclesAndTwoHundredToThreeFiftyZeroPNT.unbounded_six_odd_step_3_to_501_complete
        a (by omega) (by omega) ha_odd b hb (toFourEightC c))
    · exact False.elim (UnboundedFourToEightCyclesAndTwoHundredToThreeFiftyZeroPNT.unbounded_eight_odd_step_5_to_101_complete
        a ha5 (by omega) ha_odd b hb (toFourEightC c))
    · exact False.elim (unbounded_twelve_odd_step_5_to_61_complete a ha5 (by omega) ha_odd b hb c)
    · exact False.elim (unbounded_twentyFour_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c)

def checkK25_5_31 (j : ℕ) : Bool :=
  let a := 2 * j + 5
  if a ≤ 31 then checkFixedKSign a true 25 7 [] && checkFixedKSign a false 25 7 [] else true

private lemma k25_5_31_all_ok : allTree checkK25_5_31 4 0 = true := by decide

/-- Unbounded `C.K = 25` empty across `[5..31]` (`28` sign-cases, ZERO PNT). -/
theorem unbounded_twentyFive_odd_step_5_to_31_complete :
    ∀ a : ℕ, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 25 → False := by
  have hpow : (31 : ℕ) ^ 25 < (2 ^ 256) ^ 2 := by
    calc (31 : ℕ) ^ 25 < (2 ^ 5) ^ 25 := Nat.pow_lt_pow_left (by decide) (by decide)
      _ = 2 ^ 125 := by rw [← pow_mul]
      _ ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by decide)
      _ ≤ (2 ^ 256) ^ 2 := Nat.le_self_pow (by decide) _
  apply empty_fixedK_of_range 5 31 25 7 (by decide) hpow (by decide) (by decide)
  intro a ha5 ha31 _
  let j := (a - 5) / 2
  have hj : j < 2 ^ 4 := by omega
  have ha_eq : 2 * j + 5 = a := by omega
  have hp := allTree_sound checkK25_5_31 4 0 k25_5_31_all_ok j hj
  rw [zero_add] at hp; dsimp [checkK25_5_31] at hp; rw [ha_eq] at hp; simpa [ha31] using hp


/-- Complete `AxbMCycle a b m` (`C.K = 25`) characterization across `[5..31]` (`28` sign-cases). -/
theorem unbounded_twentyFive_odd_step_axbMCycle_5_to_31 :
    (∀ a, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 25 →
      (∀ t, 0 < t → t < C.S → compIterPM a b t (C.t ⟨0, C.hm⟩) ≠ C.t ⟨0, C.hm⟩) →
      False) ∧
    (∀ a, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 25 →
      C.t ⟨0, C.hm⟩ = 1) := by
  refine ⟨?_, ?_⟩
  · intro a ha5 ha31 ha_odd b hb m C hK hmin
    obtain ⟨c, _⟩ := axbMCycle_to_syrOddCycleAny_of_minPeriod (by omega) ha_odd hb C hmin
    rw [hK] at c
    exact unbounded_twentyFive_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c
  · intro a ha5 ha31 ha_odd b hb m C hK
    obtain ⟨K_min, _, _, _, hK_eq, hdvd, _, c, hc0⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by omega) ha_odd hb C
    rw [hK] at hK_eq hdvd
    have hK_le : K_min ≤ 25 := Nat.le_of_dvd (by decide) hdvd
    have hK_cases : K_min = 1 ∨ K_min = 5 ∨ K_min = 25 := by
      interval_cases K_min <;> (first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (rfl)) | omega)
    rcases hK_cases with rfl | rfl | rfl
    · rw [← hc0]; exact (syrOddCycleAny_k1_min_one (by omega) hb c).1
    · exact False.elim (UnboundedFourToEightCyclesAndTwoHundredToThreeFiftyZeroPNT.unbounded_five_odd_step_3_to_1001_complete
        a (by omega) (by omega) ha_odd b hb (toFourEightC c))
    · exact False.elim (unbounded_twentyFive_odd_step_5_to_31_complete a ha5 ha31 ha_odd b hb c)

end UnboundedK21To25Closures


/-!
## §4. Master Capstone (`m = 8..10` Censuses, `[31..59]x ± 1` DR, & `C.K = 21..25`)
-/

section UnboundedEightToTenMaster

/-- **Master Unbounded (`K = 8..10`, `21..25`) & High-Base `[31..59]x ± 1` Theorem (`ZERO` PNT)**:
Unifies ALL verified `ZERO`-PNT closures in this module:
1. Unbounded `C.K = 8` across `[3..2,501]` (`2,500` sign-cases -> `0` primitive; full `AxbMCycle`);
2. Unbounded `C.K = 9` across `[3..1,501]` (`1,500` sign-cases -> `0` primitive; full `AxbMCycle`);
3. Unbounded `C.K = 10` across `[3..1,501]` (`1,500` sign-cases -> `0` primitive; full `AxbMCycle`);
4. `[31..39]x ± 1` Direct-Return (`1 ≤ C.K ≤ 250`): `0` nontrivial (`ONLY {1}` at `31x+1`, `33x-1`);
5. `[41..49]x ± 1` & `[51..59]x ± 1` Direct-Return (`1 ≤ C.K ≤ 250`): ALL `20/20` sign-cases EMPTY;
6. Unbounded `C.K = 21..25` across `[5..31]` (`140` sign-cases -> `0` primitive; full `AxbMCycle`). -/
theorem unbounded_eight_to_ten_and_thirty_one_to_fifty_nine_master :
    (∀ a, 3 ≤ a → a ≤ 2501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycleAny a b 8 → False) ∧
    (∀ a, 3 ≤ a → a ≤ 2501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 8 →
      C.t ⟨0, C.hm⟩ = 1 ∨
      (a = 3 ∧ b = -1 ∧ (C.t ⟨0, C.hm⟩ = 5 ∨ C.t ⟨0, C.hm⟩ = 7)) ∨
      (a = 5 ∧ b = 1 ∧ (C.t ⟨0, C.hm⟩ = 1 ∨ C.t ⟨0, C.hm⟩ = 3)) ∨
      (a = 181 ∧ b = 1 ∧
        (C.t ⟨0, C.hm⟩ = 27 ∨ C.t ⟨0, C.hm⟩ = 611 ∨ C.t ⟨0, C.hm⟩ = 35 ∨ C.t ⟨0, C.hm⟩ = 99))) ∧
    (∀ a, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 9 →
      C.t ⟨0, C.hm⟩ = 1 ∨ (a = 5 ∧ b = 1 ∧ C.t ⟨0, C.hm⟩ ∈ [1, 3, 13, 33, 83, 17, 43, 27])) ∧
    (∀ a, 3 ≤ a → a ≤ 1501 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 10 →
      C.t ⟨0, C.hm⟩ = 1 ∨
      (a = 3 ∧ b = -1 ∧ (C.t ⟨0, C.hm⟩ = 5 ∨ C.t ⟨0, C.hm⟩ = 7)) ∨
      (a = 5 ∧ b = 1 ∧ (C.t ⟨0, C.hm⟩ = 1 ∨ C.t ⟨0, C.hm⟩ = 3)) ∨
      (a = 181 ∧ b = 1 ∧
        (C.t ⟨0, C.hm⟩ = 27 ∨ C.t ⟨0, C.hm⟩ = 611 ∨ C.t ⟨0, C.hm⟩ = 35 ∨ C.t ⟨0, C.hm⟩ = 99))) ∧
    (∀ a ∈ [31, 33, 35, 37, 39], ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m : ℕ, ∀ C : AxbMCycle a b m, 1 ≤ C.K → C.K ≤ 250 →
      C.t ⟨0, C.hm⟩ = 1 ∧ ((a = 31 ∧ b = 1) ∨ (a = 33 ∧ b = -1))) ∧
    (∀ a ∈ [41, 43, 45, 47, 49], ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m : ℕ, ∀ C : AxbMCycle a b m, 1 ≤ C.K → C.K ≤ 250 → False) ∧
    (∀ a ∈ [51, 53, 55, 57, 59], ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m : ℕ, ∀ C : AxbMCycle a b m, 1 ≤ C.K → C.K ≤ 250 → False) ∧
    (∀ a, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 21 →
      C.t ⟨0, C.hm⟩ = 1 ∨ (a = 5 ∧ b = 1 ∧ C.t ⟨0, C.hm⟩ ∈ [1, 3, 13, 33, 83, 17, 43, 27])) ∧
    (∀ a, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 22 →
      C.t ⟨0, C.hm⟩ = 1 ∨ (a = 5 ∧ b = 1 ∧ (C.t ⟨0, C.hm⟩ = 1 ∨ C.t ⟨0, C.hm⟩ = 3))) ∧
    (∀ a, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 23 → C.t ⟨0, C.hm⟩ = 1) ∧
    (∀ a, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 24 →
      C.t ⟨0, C.hm⟩ = 1 ∨ (a = 5 ∧ b = 1 ∧ C.t ⟨0, C.hm⟩ ∈ [1, 3, 13, 33, 83, 17, 43, 27])) ∧
    (∀ a, 5 ≤ a → a ≤ 31 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ m, ∀ C : AxbMCycle a b m, C.K = 25 → C.t ⟨0, C.hm⟩ = 1) :=
  ⟨unbounded_eight_odd_step_3_to_2501_complete,
   unbounded_eight_odd_step_axbMCycle_3_to_2501.2,
   unbounded_nine_odd_step_axbMCycle_3_to_1501.2,
   unbounded_ten_odd_step_axbMCycle_3_to_1501.2,
   thirtyOne_to_fiftyNine_le_250_complete.1,
   thirtyOne_to_fiftyNine_le_250_complete.2.1,
   thirtyOne_to_fiftyNine_le_250_complete.2.2,
   unbounded_twentyOne_odd_step_axbMCycle_5_to_31.2,
   unbounded_twentyTwo_odd_step_axbMCycle_5_to_31.2,
   unbounded_twentyThree_odd_step_axbMCycle_5_to_31.2,
   unbounded_twentyFour_odd_step_axbMCycle_5_to_31.2,
   unbounded_twentyFive_odd_step_axbMCycle_5_to_31.2⟩

end UnboundedEightToTenMaster

end UnboundedEightToTenAndThirtyOneToFiftyNineDirectZeroPNT

end
