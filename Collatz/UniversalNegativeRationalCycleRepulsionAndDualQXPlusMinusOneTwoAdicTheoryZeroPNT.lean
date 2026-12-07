module

public import Collatz.UniversalNineFourthsTrailingZerosAndAllOddQCollatzRunEntropyZeroPNT
public import Collatz.UniversalParametricZeroRunCollapseGlobalBitRunsPopcountAndMersenneQEntropyZeroPNT
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify

/-!
# Universal Negative `ℤ_{(2)}` `K₀`-Cycle `2`-Adic Repulsion, Exact `q x + 1 ↔ q x - 1` Duality, & Complete Sub-`log₂ q` Rational-Cycle Repulsion Dichotomy (Zero-PNT / Zero-Baker / Zero-Sieve)

This Phase 25 Pillar 2 module completes the universal `2`-adic Diophantine repulsion theory for ALL
positive and negative `ℤ_{(2)}` rational `K₀`-cycles across ALL odd `q ≥ 3` and ALL cycle lengths
`k ≥ 1` — with **ZERO valley sieves, ZERO `2^{71}`, ZERO Baker/Rhin/PNT, and ZERO `Real.log`**:

1. **Universal Negative `ℤ_{(2)}` `K₀`-Cycle `2`-Adic Repulsion for `q x + 1` (`§1`, `2^{S₀} < q^{K₀}`)**:
   For EVERY odd `q ≥ 3`, `K₀ ≥ 1`, odd `d ≥ 1`, negative `ℤ_{(2)}` `K₀`-cycle `x*_i = -r i / d`
   (`2 ^ w i * r (i + 1) = q * r i - d`, `r K₀ = r 0`, `S₀ := qShiftSum w K₀`, `∀ i < K₀, r i ≤ R`),
   EVERY positive `k`-step `q x + 1` cycle (`k ≥ 1`), and EVERY node `x j` (`j ≤ k`):
   - **Exact ZERO-CONSTANT bound when `K₀ ∣ k`**: **`K₀ * twoVal (d * x j + r 0) ≤ S₀ * k`**!
   - **Universal ALL-`k` bound**: **`2 ^ (K₀ * twoVal (d * x j + r 0)) ≤ R ^ K₀ * 2 ^ (K₀ * S₀) * 2 ^ (S₀ * k)`**!
   - **Unimprovable Zero-Constant `K₀ = 1` Universal Theorem (`∀ q ≥ 3` odd, `∀ 2^v < q`)**:
     **`twoVal ((q - 2 ^ v) * x j + 1) ≤ v * k`**! (Unifies `3x + 1` `twoVal (x + 1) ≤ k`,
     Fermat-`q` `twoVal (x + 1) ≤ s * k`, `5x + 1` `twoVal (3 x + 1) ≤ k`, `7x + 1`
     `twoVal (5 x + 1) ≤ k` & `twoVal (3 x + 1) ≤ 2 k` — attained with **EXACT EQUALITY** on TWO
     genuine positive `5x + 1` cycles: `1 ∈ {1, 3}` [`k = 2`] and `13 ∈ {13, 33, 83}` [`k = 3`]!)
   - **Concrete `3x + 1` Sub-`log₂ 3` Repulsion Headlines from ALL Known Negative Integral Cycles + `-19/11`**:
     * `{-5, -7}` (`1.500 k < 1.585 k`), `{-17..-91}` (`1.5714 k < 1.585 k`), `-19/11` (`1.3333 k < 1.585 k`)!

2. **Complete Dual `q x - 1` (`PosQSyrMinusChain`) `2`-Adic Repulsion Theory (`§2`)**:
   - **Positive `ℤ_{(2)}` `K₀`-cycles of `q x - 1`** (`2^{S₀} < q^{K₀}`):
     * `K₀ ∣ k → r 0 < d * x j → K₀ * twoVal (d * x j - r 0) ≤ S₀ * k`,
     * ALL `k ≥ 1`, BOTH signs (`d * x j ≠ r 0`): `2 ^ (K₀ * a) ≤ R ^ K₀ * 2 ^ (K₀ * S₀) * 2 ^ (S₀ * k)`,
     * Zero-constant `K₀ = 1` (`∀ 2^v < q`, `(q - 2^v) * x j > 1`): **`twoVal ((q - 2 ^ v) * x j - 1) ≤ v * k`**
       (attained with EXACT EQUALITY at `x = 5` in `3x - 1` `{5, 7}`: `twoVal (5 - 1) = 2 = k`!).
   - **Negative `ℤ_{(2)}` `K₀`-cycles of `q x - 1`** (`2^{S₀} > q^{K₀}`, e.g. `-1`, `-1/5`, `-5/7`):
     Because `q x - 1` satisfies strict zero-constant upper telescoping `2 ^ t * x (m + t) < q ^ t * x m`,
     `r 0` and `d` cancel completely, giving the **CLEAN CONSTANT-`1` TELESCOPING BOUND**:
     **`2 ^ (S₀ * k) * (2 ^ twoVal (d * x j + r 0)) ^ (S₀ - K₀) < R ^ (S₀ - K₀) * 2 ^ (S₀ * (S₀ - K₀)) * q ^ (S₀ * k)`**!
     (At `x* = -1/5`: **`8 ^ k * 4 ^ twoVal (5 * x j + 1) < 64 * 27 ^ k`**!)

3. **Grand Pure-`ℕ` Positive/Negative `ℤ_{(2)}` Sub-`log₂ q` Slope Dichotomy (`§3`)**:
   Proves unconditionally that `RationalQMinusCycle` forces **`2 ^ S₀ < q ^ K₀`** (slope `S₀ / K₀ < log₂ q`)
   and `RationalQPlusCycle` forces **`q ^ K₀ < 2 ^ S₀`** (slope `(S₀ / (S₀ - K₀)) (log₂ q - 1) < log₂ q`) —
   confirming EVERY `ℤ_{(2)}` rational `K₀`-cycle (positive OR negative) repels integral cycles strictly
   below the `log₂ q` entropy barrier!

4. **Mandatory Triple Falsification & Exact Sharpness Attainments (`§4`)**:
   - `3x - 1` `{5, 7}` attains `twoVal (5 - 1) = 2 = k` while breaking `3x + 1`'s `twoVal (7 + 1) ≤ k`!
   - Genuine `5x + 1` cycles `{1, 3}` (`x = 1`, `twoVal (3·1 + 1) = 2 = k`) AND `{13, 33, 83}` (`x = 13`,
     `twoVal (3·13 + 1) = 3 = k`) attain **EXACT EQUALITY** in `twoVal ((q - 2^v) * x j + 1) ≤ v * k`!
   - Exact `RationalQMinusCycle` certificates for `-1`, `{-5, -7}`, `{-17..-91}`, `-19/11`, `-1/3`, `-1/5`!
-/

@[expose] public section

namespace UniversalNegativeRationalRepulsionAndDualQXTheory

open UniversalNineFourthsAndAllOddQEntropy
open UniversalParametricZeroRunCollapseAndGlobalEntropy

/-! ## §0. Shared Definitions & Cyclic Rotation Helpers -/

/-- A negative `ℤ_{(2)}` rational `K₀`-cycle `-r i / d` of `q x + 1` (equivalently, a positive
`ℤ_{(2)}` rational `K₀`-cycle `+r i / d` of `q x - 1`), with odd denominator `d`:
`2 ^ w i * r (i + 1) = q * r i - d` (`0 ≤ i < K₀`, `d < q * r i`), `r K₀ = r 0`. -/
def RationalQMinusCycle (q K₀ d : ℕ) (r w : ℕ → ℕ) : Prop :=
  (∀ i ≤ K₀, 0 < r i ∧ r i % 2 = 1) ∧
  r K₀ = r 0 ∧
  (∀ i < K₀, 1 ≤ w i ∧ d < q * r i ∧ 2 ^ w i * r (i + 1) = q * r i - d)

/-- A positive `ℤ_{(2)}` rational `K₀`-cycle `+r i / d` of `q x + 1` (equivalently, a negative
`ℤ_{(2)}` rational `K₀`-cycle `-r i / d` of `q x - 1`), with odd denominator `d`:
`2 ^ w i * r (i + 1) = q * r i + d` (`0 ≤ i < K₀`), `r K₀ = r 0`. -/
def RationalQPlusCycle (q K₀ d : ℕ) (r w : ℕ → ℕ) : Prop :=
  (∀ i ≤ K₀, 0 < r i ∧ r i % 2 = 1) ∧
  r K₀ = r 0 ∧
  (∀ i < K₀, 1 ≤ w i ∧ 2 ^ w i * r (i + 1) = q * r i + d)

private theorem qShiftSum_mono_loc (w : ℕ → ℕ) : ∀ {a b : ℕ}, a ≤ b → qShiftSum w a ≤ qShiftSum w b := by
  intro a b hab
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact le_rfl
  | succ b ih =>
    by_cases h : a = b + 1
    · subst h; exact le_rfl
    · have := ih (by omega); simp only [qShiftSum]; omega

private theorem rotate_plus_chain {q k j : ℕ} {x v : ℕ → ℕ}
    (hk : 2 ≤ k) (hjlt : j < k) (hchain : PosQSyrChain q x v k) (hcyc : x k = x 0) :
    let y : ℕ → ℕ := fun i => x ((j + i) % k)
    let u : ℕ → ℕ := fun i => v ((j + i) % k)
    PosQSyrChain q y u k ∧ y k = y 0 ∧ x ((j + 0) % k) = x j := by
  have hk1 : 1 ≤ k := by omega
  dsimp only
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro i _; exact hchain.1 ((j + i) % k) (le_of_lt (Nat.mod_lt _ hk1))
  · intro i hik
    have hlt_m : (j + i) % k < k := Nat.mod_lt _ hk1
    obtain ⟨hv1, hstep⟩ := hchain.2 ((j + i) % k) hlt_m
    refine ⟨hv1, ?_⟩
    have hnext : x ((j + (i + 1)) % k) = x ((j + i) % k + 1) := by
      have h1 : j + (i + 1) = (j + i) + 1 := by omega
      by_cases hwrap : (j + i) % k + 1 = k
      · have hmod0 : (j + (i + 1)) % k = 0 := by
          rw [h1, Nat.add_mod, Nat.mod_eq_of_lt (show 1 < k by omega), hwrap, Nat.mod_self]
        rw [hmod0, hwrap, hcyc]
      · have hlt2 : (j + i) % k + 1 < k := by omega
        rw [h1, Nat.add_mod, Nat.mod_eq_of_lt (show 1 < k by omega), Nat.mod_eq_of_lt hlt2]
    dsimp only; rw [hnext]; exact hstep
  · rw [Nat.add_mod_right, add_zero]
  · rw [add_zero, Nat.mod_eq_of_lt hjlt]

private theorem rotate_minus_chain {q k j : ℕ} {x v : ℕ → ℕ}
    (hk : 2 ≤ k) (hjlt : j < k) (hchain : PosQSyrMinusChain q x v k) (hcyc : x k = x 0) :
    let y : ℕ → ℕ := fun i => x ((j + i) % k)
    let u : ℕ → ℕ := fun i => v ((j + i) % k)
    PosQSyrMinusChain q y u k ∧ y k = y 0 ∧ x ((j + 0) % k) = x j := by
  have hk1 : 1 ≤ k := by omega
  dsimp only
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro i _; exact hchain.1 ((j + i) % k) (le_of_lt (Nat.mod_lt _ hk1))
  · intro i hik
    have hlt_m : (j + i) % k < k := Nat.mod_lt _ hk1
    obtain ⟨hv1, hstep⟩ := hchain.2 ((j + i) % k) hlt_m
    refine ⟨hv1, ?_⟩
    have hnext : x ((j + (i + 1)) % k) = x ((j + i) % k + 1) := by
      have h1 : j + (i + 1) = (j + i) + 1 := by omega
      by_cases hwrap : (j + i) % k + 1 = k
      · have hmod0 : (j + (i + 1)) % k = 0 := by
          rw [h1, Nat.add_mod, Nat.mod_eq_of_lt (show 1 < k by omega), hwrap, Nat.mod_self]
        rw [hmod0, hwrap, hcyc]
      · have hlt2 : (j + i) % k + 1 < k := by omega
        rw [h1, Nat.add_mod, Nat.mod_eq_of_lt (show 1 < k by omega), Nat.mod_eq_of_lt hlt2]
    dsimp only; rw [hnext]; exact hstep
  · rw [Nat.add_mod_right, add_zero]
  · rw [add_zero, Nat.mod_eq_of_lt hjlt]

/-! ## §1. Universal Negative `ℤ_{(2)}` `K₀`-Cycle `2`-Adic Repulsion for `q x + 1` (`2^{S₀} < q^{K₀}`) -/

section NegativeRationalPlusRepulsion

/-- Partial block tracking for `q x + 1` near a negative `ℤ_{(2)}` `K₀`-cycle `-r i / d`:
`d * y j + r 0 = 2 ^ A * B` propagates to `d * y (j + t) + r t = 2 ^ (A - W_t) * (q ^ t * B)`! -/
private theorem neg_rational_plus_partial_block {q K₀ d k j A B : ℕ} {r w y u : ℕ → ℕ}
    (hdpos : 0 < d) (hdodd : d % 2 = 1)
    (hrc : RationalQMinusCycle q K₀ d r w) (hch : PosQSyrChain q y u k)
    (hjA : d * y j + r 0 = 2 ^ A * B) :
    ∀ t ≤ K₀, j + t ≤ k → qShiftSum w t < A →
      d * y (j + t) + r t = 2 ^ (A - qShiftSum w t) * (q ^ t * B) := by
  intro t; induction t with
  | zero => intro _ _ _; simpa [qShiftSum] using hjA
  | succ t ih =>
    intro htK hjk hWtA
    have hWt_lt : qShiftSum w t < A := by
      have := qShiftSum_mono_loc w (show t ≤ t + 1 by omega); omega
    have hprev := ih (by omega) (by omega) hWt_lt
    obtain ⟨_, hstep_y⟩ := hch.2 (j + t) (by omega)
    rw [show j + t + 1 = j + (t + 1) by omega] at hstep_y
    obtain ⟨_, hd_lt, hstep_r⟩ := hrc.2.2 t (by omega)
    have hrt1_odd : r (t + 1) % 2 = 1 := (hrc.1 (t + 1) htK).2
    have hy1_pos : 0 < d * y (j + (t + 1)) := Nat.mul_pos hdpos (hch.1 (j + (t + 1)) hjk).1
    have hy1_odd : (d * y (j + (t + 1))) % 2 = 1 := by
      rw [Nat.mul_mod, hdodd, (hch.1 (j + (t + 1)) hjk).2]
    have hsum_eq : 2 ^ u (j + t) * (d * y (j + (t + 1))) + 2 ^ w t * r (t + 1) =
        2 ^ w t * (2 ^ (A - qShiftSum w (t + 1)) * (q ^ (t + 1) * B)) := by
      have hmul_d : 2 ^ u (j + t) * (d * y (j + (t + 1))) = q * (d * y (j + t)) + d := by
        calc 2 ^ u (j + t) * (d * y (j + (t + 1))) = d * (2 ^ u (j + t) * y (j + (t + 1))) := by ring
          _ = d * (q * y (j + t) + 1) := by rw [hstep_y]
          _ = q * (d * y (j + t)) + d := by ring
      have hcancel : (q * (d * y (j + t)) + d) + (q * r t - d) = q * (d * y (j + t) + r t) := by
        rw [Nat.mul_add]; omega
      have hexp : 2 ^ w t * 2 ^ (A - qShiftSum w (t + 1)) = 2 ^ (A - qShiftSum w t) := by
        rw [← pow_add]; congr 1; simp only [qShiftSum] at hWtA ⊢; omega
      calc 2 ^ u (j + t) * (d * y (j + (t + 1))) + 2 ^ w t * r (t + 1)
          = (q * (d * y (j + t)) + d) + (q * r t - d) := by rw [hmul_d, hstep_r]
        _ = q * (d * y (j + t) + r t) := hcancel
        _ = q * (2 ^ (A - qShiftSum w t) * (q ^ t * B)) := by rw [hprev]
        _ = (2 ^ w t * 2 ^ (A - qShiftSum w (t + 1))) * (q ^ (t + 1) * B) := by rw [hexp, pow_succ']; ring
        _ = 2 ^ w t * (2 ^ (A - qShiftSum w (t + 1)) * (q ^ (t + 1) * B)) := by ring
    have hlt_rt1 : r (t + 1) < 2 ^ (A - qShiftSum w (t + 1)) * (q ^ (t + 1) * B) := by
      have hpos_lhs : 0 < 2 ^ u (j + t) * (d * y (j + (t + 1))) := Nat.mul_pos (Nat.pow_pos (by decide)) hy1_pos
      have : 2 ^ w t * r (t + 1) < 2 ^ w t * (2 ^ (A - qShiftSum w (t + 1)) * (q ^ (t + 1) * B)) := by omega
      exact Nat.lt_of_mul_lt_mul_left this
    set target := 2 ^ (A - qShiftSum w (t + 1)) * (q ^ (t + 1) * B) - r (t + 1)
    have htarget_odd : target % 2 = 1 := by
      dsimp only [target]
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ A - qShiftSum w (t + 1) by omega)
      rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc] at hlt_rt1 ⊢; omega
    have hd_step : 2 ^ u (j + t) * (d * y (j + (t + 1))) = 2 ^ w t * target := by
      dsimp only [target]
      rw [Nat.mul_sub_left_distrib]; omega
    have h1 := twoVal_unique hy1_odd hd_step
    have h2 := twoVal_unique htarget_odd (rfl : 2 ^ w t * target = 2 ^ w t * target)
    have heq : d * y (j + (t + 1)) = target := by rw [← h1.2, h2.2]
    rw [heq]; dsimp only [target]; omega

private theorem neg_rational_plus_full_blocks {q K₀ d k a B₀ : ℕ} {r w y u : ℕ → ℕ}
    (hdpos : 0 < d) (hdodd : d % 2 = 1)
    (hrc : RationalQMinusCycle q K₀ d r w) (hch : PosQSyrChain q y u k)
    (hy0 : d * y 0 + r 0 = 2 ^ a * B₀) :
    ∀ m, m * K₀ ≤ k → m * qShiftSum w K₀ < a →
      d * y (m * K₀) + r 0 = 2 ^ (a - m * qShiftSum w K₀) * (q ^ (m * K₀) * B₀) := by
  set S₀ := qShiftSum w K₀
  intro m; induction m with
  | zero => intro _ _; simpa using hy0
  | succ m ih =>
    intro hmk hma
    have hm1 : m * K₀ ≤ k := by rw [Nat.succ_mul] at hmk; omega
    have hm2 : m * S₀ < a := by rw [Nat.succ_mul] at hma; omega
    have hprev := ih hm1 hm2
    have hstep := neg_rational_plus_partial_block hdpos hdodd hrc hch hprev K₀ le_rfl
      (by rw [Nat.succ_mul] at hmk; omega)
      (by rw [Nat.succ_mul] at hma; omega)
    rw [hrc.2.1, show m * K₀ + K₀ = (m + 1) * K₀ by rw [Nat.succ_mul]] at hstep
    have hpowq : q ^ K₀ * (q ^ (m * K₀) * B₀) = q ^ ((m + 1) * K₀) * B₀ := by
      rw [← mul_assoc, ← pow_add, show K₀ + m * K₀ = (m + 1) * K₀ by rw [Nat.succ_mul]; omega]
    have hsub : a - m * S₀ - S₀ = a - (m + 1) * S₀ := by rw [Nat.succ_mul]; omega
    rw [hpowq, hsub] at hstep; exact hstep

/-- **UNIVERSAL NEGATIVE `ℤ_{(2)}` `K₀`-CYCLE `2`-ADIC REPULSION THEOREM (`∀ q ≥ 3` Odd, `∀ K₀ ≥ 1`, `∀ k ≥ 1`, `∀ j ≤ k`)**:
For EVERY odd `q ≥ 3`, EVERY `K₀ ≥ 1`, EVERY odd `d ≥ 1`, EVERY negative `ℤ_{(2)}` rational `K₀`-cycle
`RationalQMinusCycle q K₀ d r w` (`S₀ := qShiftSum w K₀`, `∀ i < K₀, r i ≤ R`, `1 ≤ R`), EVERY
positive `k`-step `q x + 1` cycle (`k ≥ 1`, `x k = x 0`), and EVERY node `x j` (`j ≤ k`):
1. **Exact ZERO-CONSTANT bound when `K₀ ∣ k`**: **`K₀ * twoVal (d * x j + r 0) ≤ S₀ * k`**!
2. **Universal ALL-`k` bound**: **`2 ^ (K₀ * twoVal (d * x j + r 0)) ≤ R ^ K₀ * 2 ^ (K₀ * S₀) * 2 ^ (S₀ * k)`**! -/
theorem universal_negative_rational_cycle_two_adic_repulsion
    {q K₀ d R k : ℕ} {r w x v : ℕ → ℕ}
    (hqodd : q % 2 = 1) (hK₀ : 1 ≤ K₀) (hdpos : 0 < d) (hdodd : d % 2 = 1)
    (hrc : RationalQMinusCycle q K₀ d r w)
    (hR1 : 1 ≤ R) (hR : ∀ i < K₀, r i ≤ R)
    (hk : 1 ≤ k) (hchain : PosQSyrChain q x v k) (hcyc : x k = x 0)
    {j : ℕ} (hj : j ≤ k) :
    let S₀ := qShiftSum w K₀
    let a := twoVal (d * x j + r 0)
    (K₀ ∣ k → K₀ * a ≤ S₀ * k) ∧
    2 ^ (K₀ * a) ≤ R ^ K₀ * 2 ^ (K₀ * S₀) * 2 ^ (S₀ * k) := by
  set S₀ := qShiftSum w K₀
  have hS₀_pos : 1 ≤ S₀ := by
    have h1 := qShiftSum_mono_loc w hK₀
    have hw0 : 1 ≤ w 0 := (hrc.2.2 0 (by omega)).1
    have : qShiftSum w 1 = w 0 := by simp [qShiftSum]
    omega
  have hzero : ∀ (y u : ℕ → ℕ), PosQSyrChain q y u k → y k = y 0 →
      (K₀ ∣ k → K₀ * twoVal (d * y 0 + r 0) ≤ S₀ * k) ∧
      2 ^ (K₀ * twoVal (d * y 0 + r 0)) ≤ R ^ K₀ * 2 ^ (K₀ * S₀) * 2 ^ (S₀ * k) := by
    intro y u hch hyc
    have hsum_pos : 0 < d * y 0 + r 0 := by have := (hrc.1 0 (Nat.zero_le K₀)).1; omega
    obtain ⟨hpm, hBodd⟩ := twoVal_mul_stripTwos hsum_pos
    set a := twoVal (d * y 0 + r 0)
    set B₀ := stripTwos (d * y 0 + r 0)
    change 2 ^ a * B₀ = d * y 0 + r 0 at hpm
    have hBpos : 0 < B₀ := by omega
    have hy0 : d * y 0 + r 0 = 2 ^ a * B₀ := hpm.symm
    refine ⟨?_, ?_⟩
    · -- Part 1: Exact zero-constant when `K₀ ∣ k`!
      rintro ⟨q₀, hkq⟩
      have hq₀_pos : 1 ≤ q₀ := by
        by_contra h0; have : q₀ = 0 := by omega
        rw [this, mul_zero] at hkq; omega
      by_contra hgt; push Not at hgt
      have hqS_lt : q₀ * S₀ < a := by
        have h1 : K₀ * (q₀ * S₀) < K₀ * a := by rw [hkq] at hgt; linarith [hgt]
        exact Nat.lt_of_mul_lt_mul_left h1
      have hyk := neg_rational_plus_full_blocks hdpos hdodd hrc hch hy0 q₀ (by rw [hkq, Nat.mul_comm]) hqS_lt
      rw [show q₀ * K₀ = k by rw [hkq, Nat.mul_comm], hyc, hy0] at hyk
      have hpow : 2 ^ a = 2 ^ (a - q₀ * S₀) * 2 ^ (q₀ * S₀) := by rw [← pow_add]; congr 1; omega
      have hqeq : q ^ k = 2 ^ (q₀ * S₀) := by
        have h1 : 2 ^ (a - q₀ * S₀) * (2 ^ (q₀ * S₀) * B₀) = 2 ^ (a - q₀ * S₀) * (q ^ k * B₀) := by
          rw [← mul_assoc, ← hpow]; exact hyk
        exact (Nat.eq_of_mul_eq_mul_right hBpos (Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) h1)).symm
      have hodd_q : q ^ k % 2 = 1 := by rw [Nat.pow_mod, hqodd]; simp
      have hqS_pos : 1 ≤ q₀ * S₀ := Nat.mul_pos hq₀_pos hS₀_pos
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hqS_pos
      rw [he, show 1 + e = e + 1 by omega, pow_succ'] at hqeq; omega
    · -- Part 2: Universal ALL-`k` bound!
      set q₀ := k / K₀
      set t₀ := k % K₀
      have hk_eq : k = q₀ * K₀ + t₀ := by rw [Nat.mul_comm]; exact (Nat.div_add_mod k K₀).symm
      have ht₀_lt : t₀ < K₀ := Nat.mod_lt k (by omega)
      set Vk := q₀ * S₀ + qShiftSum w t₀
      have hVk_le : Vk ≤ (q₀ + 1) * S₀ := by
        have hleS : qShiftSum w t₀ ≤ S₀ := qShiftSum_mono_loc w (le_of_lt ht₀_lt)
        rw [Nat.add_mul, one_mul]; omega
      have hKVk_le : K₀ * Vk ≤ K₀ * S₀ + S₀ * k := by
        calc K₀ * Vk ≤ K₀ * ((q₀ + 1) * S₀) := Nat.mul_le_mul_left K₀ hVk_le
          _ = K₀ * S₀ + S₀ * (q₀ * K₀) := by ring
          _ ≤ K₀ * S₀ + S₀ * k := Nat.add_le_add_left (Nat.mul_le_mul_left S₀ (by omega)) _
      have h2KVk : 2 ^ (K₀ * Vk) ≤ 2 ^ (K₀ * S₀) * 2 ^ (S₀ * k) := by
        rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) hKVk_le
      by_cases ha_le : a ≤ Vk
      · calc 2 ^ (K₀ * a) ≤ 2 ^ (K₀ * Vk) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left K₀ ha_le)
          _ ≤ 2 ^ (K₀ * S₀) * 2 ^ (S₀ * k) := h2KVk
          _ ≤ R ^ K₀ * (2 ^ (K₀ * S₀) * 2 ^ (S₀ * k)) := Nat.le_mul_of_pos_left _ (Nat.pow_pos hR1)
          _ = R ^ K₀ * 2 ^ (K₀ * S₀) * 2 ^ (S₀ * k) := by ring
      · have hVk_lt : Vk < a := by omega
        have hqS_lt : q₀ * S₀ < a := by dsimp only [Vk] at hVk_lt; omega
        have hyq := neg_rational_plus_full_blocks hdpos hdodd hrc hch hy0 q₀ (by omega) hqS_lt
        have hyk := neg_rational_plus_partial_block hdpos hdodd hrc hch hyq t₀ (le_of_lt ht₀_lt) (by omega) (by dsimp only [Vk, S₀] at hVk_lt ⊢; omega)
        rw [show q₀ * K₀ + t₀ = k by omega, hyc] at hyk
        have hqpow : q ^ t₀ * (q ^ (q₀ * K₀) * B₀) = q ^ k * B₀ := by
          rw [← mul_assoc, ← pow_add, show t₀ + q₀ * K₀ = k by omega]
        have hsub : a - q₀ * S₀ - qShiftSum w t₀ = a - Vk := by dsimp only [Vk, S₀]; omega
        rw [hqpow, hsub] at hyk
        have hVk_pos : 1 ≤ Vk := by
          by_cases hq0 : q₀ = 0
          · have ht1 : 1 ≤ t₀ := by rw [hq0, zero_mul, zero_add] at hk_eq; omega
            have h1 := qShiftSum_mono_loc w ht1
            have hw0 : 1 ≤ w 0 := (hrc.2.2 0 (by omega)).1
            have : qShiftSum w 1 = w 0 := by simp [qShiftSum]
            dsimp only [Vk]; omega
          · have : 1 ≤ q₀ * S₀ := Nat.mul_pos (Nat.pos_of_ne_zero hq0) hS₀_pos
            dsimp only [Vk]; omega
        -- Subtract `d * y 0 + r 0 = 2 ^ a * B₀` from `d * y 0 + r t₀ = 2 ^ (a - Vk) * (q ^ k * B₀)`!
        have hdiff_z : (2 : ℤ) ^ (a - Vk) * (((q : ℤ) ^ k - (2 : ℤ) ^ Vk) * (B₀ : ℤ)) = (r t₀ : ℤ) - (r 0 : ℤ) := by
          have hpow : (2 : ℤ) ^ (a - Vk) * (2 : ℤ) ^ Vk = (2 : ℤ) ^ a := by
            rw [← pow_add]; congr 1; omega
          have h1 : (d : ℤ) * (y 0 : ℤ) + (r 0 : ℤ) = (2 : ℤ) ^ a * (B₀ : ℤ) := by exact_mod_cast hy0
          have h2 : (d : ℤ) * (y 0 : ℤ) + (r t₀ : ℤ) = (2 : ℤ) ^ (a - Vk) * ((q : ℤ) ^ k * (B₀ : ℤ)) := by exact_mod_cast hyk
          calc (2 : ℤ) ^ (a - Vk) * (((q : ℤ) ^ k - (2 : ℤ) ^ Vk) * (B₀ : ℤ))
              = (2 : ℤ) ^ (a - Vk) * ((q : ℤ) ^ k * (B₀ : ℤ)) - ((2 : ℤ) ^ (a - Vk) * (2 : ℤ) ^ Vk) * (B₀ : ℤ) := by ring
            _ = (2 : ℤ) ^ (a - Vk) * ((q : ℤ) ^ k * (B₀ : ℤ)) - (2 : ℤ) ^ a * (B₀ : ℤ) := by rw [hpow]
            _ = (r t₀ : ℤ) - (r 0 : ℤ) := by linarith
        have hdiff_abs : 2 ^ (a - Vk) * (((q : ℤ) ^ k - (2 : ℤ) ^ Vk).natAbs * B₀) = ((r t₀ : ℤ) - (r 0 : ℤ)).natAbs := by
          have := congrArg Int.natAbs hdiff_z
          rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_mul] at this; simpa using this
        have hqne2 : 1 ≤ ((q : ℤ) ^ k - (2 : ℤ) ^ Vk).natAbs := by
          have hoddq : ((q : ℤ) ^ k) % 2 ≠ 0 := by
            have : q ^ k % 2 = 1 := by rw [Nat.pow_mod, hqodd]; simp
            have : ((q ^ k : ℕ) : ℤ) % 2 = 1 := by exact_mod_cast this
            simpa using (show ((q ^ k : ℕ) : ℤ) % 2 ≠ 0 by omega)
          have hev2 : ((2 : ℤ) ^ Vk) % 2 = 0 := by
            obtain ⟨ev, hev⟩ := Nat.exists_eq_add_of_le hVk_pos
            rw [hev, show 1 + ev = ev + 1 by omega, pow_succ']; omega
          exact Int.natAbs_pos.mpr (by intro h0; omega)
        have h2rem_le : 2 ^ (a - Vk) ≤ R := by
          have hl : 2 ^ (a - Vk) ≤ ((r t₀ : ℤ) - (r 0 : ℤ)).natAbs := by
            rw [← hdiff_abs]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hqne2 hBpos)
          have hr0_le : r 0 ≤ R := hR 0 (by omega)
          have hrt_le : r t₀ ≤ R := hR t₀ ht₀_lt
          omega
        have h2a_le : 2 ^ a ≤ R * 2 ^ Vk := by
          have hpow : 2 ^ a = 2 ^ (a - Vk) * 2 ^ Vk := by rw [← pow_add]; congr 1; omega
          rw [hpow]; exact Nat.mul_le_mul_right _ h2rem_le
        calc 2 ^ (K₀ * a) = (2 ^ a) ^ K₀ := by rw [← pow_mul, Nat.mul_comm]
          _ ≤ (R * 2 ^ Vk) ^ K₀ := Nat.pow_le_pow_left h2a_le K₀
          _ = R ^ K₀ * 2 ^ (K₀ * Vk) := by rw [Nat.mul_pow, ← pow_mul, Nat.mul_comm Vk K₀]
          _ ≤ R ^ K₀ * (2 ^ (K₀ * S₀) * 2 ^ (S₀ * k)) := Nat.mul_le_mul_left _ h2KVk
          _ = R ^ K₀ * 2 ^ (K₀ * S₀) * 2 ^ (S₀ * k) := by ring
  by_cases hjeq : j = k
  · rw [hjeq, hcyc]; exact hzero x v hchain hcyc
  · by_cases hk1 : k = 1
    · have hj0 : j = 0 := by omega
      subst hj0; exact hzero x v hchain hcyc
    · obtain ⟨hrot_ch, hrot_cyc, hrot_0⟩ := rotate_plus_chain (j := j) (by omega) (by omega) hchain hcyc
      have hres := hzero _ _ hrot_ch hrot_cyc
      rw [hrot_0] at hres; exact hres

/-- **UNIMPROVABLE ZERO-CONSTANT `K₀ = 1` UNIVERSAL REPULSION (`∀ q ≥ 3` Odd, `∀ 2^v < q`, `∀ k ≥ 1`, `∀ j ≤ k`)**:
For EVERY odd `q ≥ 3`, EVERY `v ≥ 1` with `2 ^ v < q` (`d := q - 2 ^ v` odd), EVERY positive `k`-step
`q x + 1` cycle, and EVERY node `x j` (`j ≤ k`):
**`twoVal ((q - 2 ^ v) * x j + 1) ≤ v * k`**!
(Generalizes Fermat-`q` `d = 1` to ALL odd `q ≥ 3` & ALL `2^v < q`, attained with EXACT EQUALITY
on `5x + 1` cycles `{1, 3}` and `{13, 33, 83}`!) -/
theorem universal_q_minus_two_pow_v_zero_constant_repulsion {q v k : ℕ} {x u : ℕ → ℕ}
    (hqodd : q % 2 = 1) (hv : 1 ≤ v) (h2v : 2 ^ v < q)
    (hk : 1 ≤ k) (hchain : PosQSyrChain q x u k) (hcyc : x k = x 0) {j : ℕ} (hj : j ≤ k) :
    twoVal ((q - 2 ^ v) * x j + 1) ≤ v * k := by
  set d := q - 2 ^ v
  have hd_pos : 0 < d := by dsimp only [d]; omega
  have hd_odd : d % 2 = 1 := by
    have h2v_ev : 2 ^ v % 2 = 0 := by
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hv
      rw [he, show 1 + e = e + 1 by omega, pow_succ']; omega
    dsimp only [d]; omega
  have h2v_pos : 1 ≤ 2 ^ v := Nat.one_le_pow v 2 (by decide)
  have hrc : RationalQMinusCycle q 1 d (fun _ => 1) (fun _ => v) := by
    refine ⟨fun _ _ => ⟨Nat.succ_pos 0, rfl⟩, rfl, fun _ _ => ⟨by dsimp only; omega, ?_, ?_⟩⟩
    · dsimp only [d]; rw [mul_one]; omega
    · dsimp only [d]; rw [mul_one, mul_one]; omega
  have hS : qShiftSum (fun _ => v) 1 = v := by simp [qShiftSum]
  have h := (universal_negative_rational_cycle_two_adic_repulsion hqodd (by decide : 1 ≤ 1) hd_pos hd_odd hrc
    (R := 1) (by decide) (fun _ _ => le_rfl) hk hchain hcyc hj).1 (one_dvd k)
  rw [hS, one_mul] at h; exact h

/-- **HEADLINE `3x + 1` SUB-`log₂ 3` REPULSION FROM `{-5, -7}` (`K₀ = 2, S₀ = 3`, SLOPE `1.500 k < 1.585 k`!)**: -/
theorem collatz_cycle_repulsion_from_neg_five_and_neg_seven {k : ℕ} {x v : ℕ → ℕ}
    (hk : 1 ≤ k) (hchain : PosQSyrChain 3 x v k) (hcyc : x k = x 0) {j : ℕ} (hj : j ≤ k) :
    ((2 ∣ k → 2 * twoVal (x j + 5) ≤ 3 * k) ∧ 2 ^ (2 * twoVal (x j + 5)) ≤ 7 ^ 2 * 2 ^ 6 * 2 ^ (3 * k)) ∧
    ((2 ∣ k → 2 * twoVal (x j + 7) ≤ 3 * k) ∧ 2 ^ (2 * twoVal (x j + 7)) ≤ 7 ^ 2 * 2 ^ 6 * 2 ^ (3 * k)) := by
  let r5 : ℕ → ℕ := fun i => if i % 2 = 0 then 5 else 7
  let w5 : ℕ → ℕ := fun i => if i % 2 = 0 then 1 else 2
  have hrc5 : RationalQMinusCycle 3 2 1 r5 w5 := by
    refine ⟨?_, by decide, ?_⟩
    · intro i hi; have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    · intro i hi; have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl <;> decide
  have hS5 : qShiftSum w5 2 = 3 := by decide
  have hR5 : ∀ i < 2, r5 i ≤ 7 := by
    intro i hi; have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> decide
  have h5 := universal_negative_rational_cycle_two_adic_repulsion (q := 3) (K₀ := 2) (d := 1) (R := 7)
    (by decide) (by decide) (by decide) (by decide) hrc5 (by decide) hR5 hk hchain hcyc hj
  dsimp only at h5; rw [hS5, one_mul] at h5
  let r7 : ℕ → ℕ := fun i => if i % 2 = 0 then 7 else 5
  let w7 : ℕ → ℕ := fun i => if i % 2 = 0 then 2 else 1
  have hrc7 : RationalQMinusCycle 3 2 1 r7 w7 := by
    refine ⟨?_, by decide, ?_⟩
    · intro i hi; have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    · intro i hi; have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl <;> decide
  have hS7 : qShiftSum w7 2 = 3 := by decide
  have hR7 : ∀ i < 2, r7 i ≤ 7 := by
    intro i hi; have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> decide
  have h7 := universal_negative_rational_cycle_two_adic_repulsion (q := 3) (K₀ := 2) (d := 1) (R := 7)
    (by decide) (by decide) (by decide) (by decide) hrc7 (by decide) hR7 hk hchain hcyc hj
  dsimp only at h7; rw [hS7, one_mul] at h7
  exact ⟨h5, h7⟩

/-- **HEADLINE `3x + 1` SUB-`log₂ 3` REPULSION FROM `{-17..-91}` (`K₀ = 7, S₀ = 11`, SLOPE `1.5714 k < 1.585 k`!)**: -/
theorem collatz_cycle_repulsion_from_neg_seventeen_cycle {k : ℕ} {x v : ℕ → ℕ}
    (hk : 1 ≤ k) (hchain : PosQSyrChain 3 x v k) (hcyc : x k = x 0) {j : ℕ} (hj : j ≤ k) :
    (7 ∣ k → 7 * twoVal (x j + 17) ≤ 11 * k) ∧
    2 ^ (7 * twoVal (x j + 17)) ≤ 91 ^ 7 * 2 ^ 77 * 2 ^ (11 * k) := by
  let r : ℕ → ℕ := fun i => match i % 7 with
    | 0 => 17 | 1 => 25 | 2 => 37 | 3 => 55 | 4 => 41 | 5 => 61 | _ => 91
  let w : ℕ → ℕ := fun i => match i % 7 with
    | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 1 | 5 => 1 | _ => 4
  have hrc : RationalQMinusCycle 3 7 1 r w := by
    refine ⟨?_, by decide, ?_⟩
    · intro i hi
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · intro i hi
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hS : qShiftSum w 7 = 11 := by decide
  have hR : ∀ i < 7, r i ≤ 91 := by
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h := universal_negative_rational_cycle_two_adic_repulsion (q := 3) (K₀ := 7) (d := 1) (R := 91)
    (by decide) (by decide) (by decide) (by decide) hrc (by decide) hR hk hchain hcyc hj
  dsimp only at h; rw [hS, one_mul] at h; exact h

/-- **HEADLINE `3x + 1` SUB-`log₂ 3` REPULSION FROM `-19/11` (`K₀ = 3, S₀ = 4, d = 11`, SLOPE `1.3333 k < 1.585 k`!)**: -/
theorem collatz_cycle_repulsion_from_neg_nineteen_elevenths {k : ℕ} {x v : ℕ → ℕ}
    (hk : 1 ≤ k) (hchain : PosQSyrChain 3 x v k) (hcyc : x k = x 0) {j : ℕ} (hj : j ≤ k) :
    (3 ∣ k → 3 * twoVal (11 * x j + 19) ≤ 4 * k) ∧
    2 ^ (3 * twoVal (11 * x j + 19)) ≤ 29 ^ 3 * 2 ^ 12 * 2 ^ (4 * k) := by
  let r : ℕ → ℕ := fun i => match i % 3 with | 0 => 19 | 1 => 23 | _ => 29
  let w : ℕ → ℕ := fun i => match i % 3 with | 0 => 1 | 1 => 1 | _ => 2
  have hrc : RationalQMinusCycle 3 3 11 r w := by
    refine ⟨?_, by decide, ?_⟩
    · intro i hi; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide
    · intro i hi; have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> decide
  have hS : qShiftSum w 3 = 4 := by decide
  have hR : ∀ i < 3, r i ≤ 29 := by
    intro i hi; have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  have h := universal_negative_rational_cycle_two_adic_repulsion (q := 3) (K₀ := 3) (d := 11) (R := 29)
    (by decide) (by decide) (by decide) (by decide) hrc (by decide) hR hk hchain hcyc hj
  dsimp only at h; rw [hS] at h; exact h

end NegativeRationalPlusRepulsion

/-! ## §2. Complete Dual `q x - 1` (`PosQSyrMinusChain`) `2`-Adic Repulsion Theory (`∀ q ≥ 3` Odd, `∀ K₀ ≥ 1`) -/

section DualQXMinusRepulsionTheory

/-- Strict ZERO-ADDITIVE-CONSTANT upper telescoping along any `t`-step `q x - 1` chain (`t ≥ 1`):
`2 ^ t * x (m + t) < q ^ t * x m`! -/
theorem q_syr_minus_step_upper {q k : ℕ} {x v : ℕ → ℕ}
    (hq : 3 ≤ q) (hchain : PosQSyrMinusChain q x v k) :
    ∀ m t, 1 ≤ t → m + t ≤ k → 2 ^ t * x (m + t) < q ^ t * x m := by
  intro m t; induction t with
  | zero => intro h; omega
  | succ t ih =>
    intro _ hmt
    obtain ⟨hv1, hstep⟩ := hchain.2 (m + t) (by omega)
    have h2le : 2 ≤ 2 ^ v (m + t) := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hv1)
    have hstep2 : 2 * x (m + t + 1) ≤ q * x (m + t) - 1 := by
      have := Nat.mul_le_mul_right (x (m + t + 1)) h2le; omega
    have hpos : 0 < x (m + t) := (hchain.1 (m + t) (by omega)).1
    have hstrict : 2 * x (m + t + 1) < q * x (m + t) := by
      have : 1 ≤ q * x (m + t) := Nat.mul_pos (by omega) hpos; omega
    cases t with
    | zero => simpa using hstrict
    | succ t' =>
      have hprev := ih (by omega) (by omega)
      calc 2 ^ (t' + 1 + 1) * x (m + (t' + 1 + 1))
          = 2 ^ (t' + 1) * (2 * x (m + (t' + 1) + 1)) := by
              rw [show m + (t' + 1 + 1) = m + (t' + 1) + 1 by omega, pow_succ]; ring
        _ < 2 ^ (t' + 1) * (q * x (m + (t' + 1))) :=
              Nat.mul_lt_mul_of_pos_left hstrict (Nat.pow_pos (by decide))
        _ = q * (2 ^ (t' + 1) * x (m + (t' + 1))) := by ring
        _ < q * (q ^ (t' + 1) * x m) := Nat.mul_lt_mul_of_pos_left hprev (by omega)
        _ = q ^ (t' + 1 + 1) * x m := by rw [pow_succ']; ring

private theorem pos_rational_minus_partial_block {q K₀ d k j A B : ℕ} {r w y u : ℕ → ℕ}
    (hdodd : d % 2 = 1)
    (hrc : RationalQMinusCycle q K₀ d r w) (hch : PosQSyrMinusChain q y u k)
    (hjA : d * y j = r 0 + 2 ^ A * B) :
    ∀ t ≤ K₀, j + t ≤ k → qShiftSum w t < A →
      d * y (j + t) = r t + 2 ^ (A - qShiftSum w t) * (q ^ t * B) := by
  intro t; induction t with
  | zero => intro _ _ _; simpa [qShiftSum] using hjA
  | succ t ih =>
    intro htK hjk hWtA
    have hWt_lt : qShiftSum w t < A := by
      have := qShiftSum_mono_loc w (show t ≤ t + 1 by omega); omega
    have hprev := ih (by omega) (by omega) hWt_lt
    obtain ⟨_, hstep_y⟩ := hch.2 (j + t) (by omega)
    rw [show j + t + 1 = j + (t + 1) by omega] at hstep_y
    obtain ⟨_, hd_lt, hstep_r⟩ := hrc.2.2 t (by omega)
    have hrt1_odd : r (t + 1) % 2 = 1 := (hrc.1 (t + 1) htK).2
    have hy1_odd : (d * y (j + (t + 1))) % 2 = 1 := by
      rw [Nat.mul_mod, hdodd, (hch.1 (j + (t + 1)) hjk).2]
    set target := r (t + 1) + 2 ^ (A - qShiftSum w (t + 1)) * (q ^ (t + 1) * B)
    have htarget_odd : target % 2 = 1 := by
      dsimp only [target]
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ A - qShiftSum w (t + 1) by omega)
      rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc]; omega
    have hd_step : 2 ^ u (j + t) * (d * y (j + (t + 1))) = 2 ^ w t * target := by
      have h1le : 1 ≤ q * y (j + t) := by
        have h1 : d < q * (d * y (j + t)) := by rw [hprev, Nat.mul_add]; omega
        by_contra h0
        have hzero_qy : q * y (j + t) = 0 := by omega
        have hzero_qdy : q * (d * y (j + t)) = 0 := by
          calc q * (d * y (j + t)) = d * (q * y (j + t)) := by ring
            _ = d * 0 := by rw [hzero_qy]
            _ = 0 := by ring
        omega
      have hmul_d : 2 ^ u (j + t) * (d * y (j + (t + 1))) = q * (d * y (j + t)) - d := by
        have hsub : d * (q * y (j + t) - 1) = q * (d * y (j + t)) - d := by
          rw [Nat.mul_sub_left_distrib, mul_one]; congr 1; ring
        calc 2 ^ u (j + t) * (d * y (j + (t + 1))) = d * (2 ^ u (j + t) * y (j + (t + 1))) := by ring
          _ = d * (q * y (j + t) - 1) := by rw [hstep_y]
          _ = q * (d * y (j + t)) - d := hsub
      have hexp : 2 ^ w t * 2 ^ (A - qShiftSum w (t + 1)) = 2 ^ (A - qShiftSum w t) := by
        rw [← pow_add]; congr 1; simp only [qShiftSum] at hWtA ⊢; omega
      have hsub_eq : q * (r t + 2 ^ (A - qShiftSum w t) * (q ^ t * B)) - d =
          (q * r t - d) + 2 ^ (A - qShiftSum w t) * (q * (q ^ t * B)) := by
        rw [Nat.mul_add]; have : q * (2 ^ (A - qShiftSum w t) * (q ^ t * B)) = 2 ^ (A - qShiftSum w t) * (q * (q ^ t * B)) := by ring
        omega
      rw [hmul_d, hprev, hsub_eq]
      dsimp only [target]
      calc (q * r t - d) + 2 ^ (A - qShiftSum w t) * (q * (q ^ t * B))
          = 2 ^ w t * r (t + 1) + (2 ^ w t * 2 ^ (A - qShiftSum w (t + 1))) * (q ^ (t + 1) * B) := by
              rw [← hstep_r, hexp, pow_succ']; ring
        _ = 2 ^ w t * (r (t + 1) + 2 ^ (A - qShiftSum w (t + 1)) * (q ^ (t + 1) * B)) := by ring
    have h1 := twoVal_unique hy1_odd hd_step
    have h2 := twoVal_unique htarget_odd (rfl : 2 ^ w t * target = 2 ^ w t * target)
    rw [← h1.2, h2.2]

private theorem pos_rational_minus_full_blocks {q K₀ d k a B₀ : ℕ} {r w y u : ℕ → ℕ}
    (hdodd : d % 2 = 1)
    (hrc : RationalQMinusCycle q K₀ d r w) (hch : PosQSyrMinusChain q y u k)
    (hy0 : d * y 0 = r 0 + 2 ^ a * B₀) :
    ∀ m, m * K₀ ≤ k → m * qShiftSum w K₀ < a →
      d * y (m * K₀) = r 0 + 2 ^ (a - m * qShiftSum w K₀) * (q ^ (m * K₀) * B₀) := by
  set S₀ := qShiftSum w K₀
  intro m; induction m with
  | zero => intro _ _; simpa using hy0
  | succ m ih =>
    intro hmk hma
    have hm1 : m * K₀ ≤ k := by rw [Nat.succ_mul] at hmk; omega
    have hm2 : m * S₀ < a := by rw [Nat.succ_mul] at hma; omega
    have hprev := ih hm1 hm2
    have hstep := pos_rational_minus_partial_block hdodd hrc hch hprev K₀ le_rfl
      (by rw [Nat.succ_mul] at hmk; omega)
      (by rw [Nat.succ_mul] at hma; omega)
    rw [hrc.2.1, show m * K₀ + K₀ = (m + 1) * K₀ by rw [Nat.succ_mul]] at hstep
    have hpowq : q ^ K₀ * (q ^ (m * K₀) * B₀) = q ^ ((m + 1) * K₀) * B₀ := by
      rw [← mul_assoc, ← pow_add, show K₀ + m * K₀ = (m + 1) * K₀ by rw [Nat.succ_mul]; omega]
    have hsub : a - m * S₀ - S₀ = a - (m + 1) * S₀ := by rw [Nat.succ_mul]; omega
    rw [hpowq, hsub] at hstep; exact hstep

/-- **DUAL `q x - 1` POSITIVE `ℤ_{(2)}` `K₀`-CYCLE REPULSION (`∀ q ≥ 3` Odd, `∀ K₀ ≥ 1`, `∀ k ≥ 1`, `∀ j ≤ k`)**:
For EVERY positive `ℤ_{(2)}` `K₀`-cycle `RationalQMinusCycle q K₀ d r w` of `q x - 1` and EVERY
positive `k`-step `q x - 1` cycle (`PosQSyrMinusChain q x v k`, `x k = x 0`), at EVERY node `x j`
with `d * x j ≠ r 0`:
1. `K₀ ∣ k → r 0 < d * x j → K₀ * twoVal (d * x j - r 0) ≤ S₀ * k` (ZERO CONSTANT!),
2. ALL `k ≥ 1`, BOTH SIGNS: `2 ^ (K₀ * twoVal ((d * x j : ℤ) - (r 0 : ℤ)).natAbs) ≤ R ^ K₀ * 2 ^ (K₀ * S₀) * 2 ^ (S₀ * k)`! -/
theorem universal_qx_minus_positive_rational_repulsion
    {q K₀ d R k : ℕ} {r w x v : ℕ → ℕ}
    (hqodd : q % 2 = 1) (hK₀ : 1 ≤ K₀) (hdodd : d % 2 = 1)
    (hrc : RationalQMinusCycle q K₀ d r w)
    (hR1 : 1 ≤ R) (hR : ∀ i < K₀, r i ≤ R)
    (hk : 1 ≤ k) (hchain : PosQSyrMinusChain q x v k) (hcyc : x k = x 0)
    {j : ℕ} (hj : j ≤ k) (hne : d * x j ≠ r 0) :
    let S₀ := qShiftSum w K₀
    let a := twoVal ((d * x j : ℤ) - (r 0 : ℤ)).natAbs
    (K₀ ∣ k → r 0 < d * x j → K₀ * twoVal (d * x j - r 0) ≤ S₀ * k) ∧
    2 ^ (K₀ * a) ≤ R ^ K₀ * 2 ^ (K₀ * S₀) * 2 ^ (S₀ * k) := by
  set S₀ := qShiftSum w K₀
  have hS₀_pos : 1 ≤ S₀ := by
    have h1 := qShiftSum_mono_loc w hK₀
    have hw0 : 1 ≤ w 0 := (hrc.2.2 0 (by omega)).1
    have : qShiftSum w 1 = w 0 := by simp [qShiftSum]
    omega
  have hzero : ∀ (y u : ℕ → ℕ), PosQSyrMinusChain q y u k → y k = y 0 → d * y 0 ≠ r 0 →
      (K₀ ∣ k → r 0 < d * y 0 → K₀ * twoVal (d * y 0 - r 0) ≤ S₀ * k) ∧
      2 ^ (K₀ * twoVal ((d * y 0 : ℤ) - (r 0 : ℤ)).natAbs) ≤ R ^ K₀ * 2 ^ (K₀ * S₀) * 2 ^ (S₀ * k) := by
    intro y u hch hyc hyne
    set diff := ((d * y 0 : ℤ) - (r 0 : ℤ)).natAbs
    set a := twoVal diff
    have hdiff_pos : 0 < diff := Int.natAbs_pos.mpr (by omega)
    obtain ⟨hpm, hBodd⟩ := twoVal_mul_stripTwos hdiff_pos
    set B₀ := stripTwos diff
    change 2 ^ a * B₀ = diff at hpm
    have hBpos : 0 < B₀ := by omega
    refine ⟨?_, ?_⟩
    · rintro ⟨q₀, hkq⟩ hgt_r
      have hdiff_eq : diff = d * y 0 - r 0 := by
        have hz : ((d * y 0 : ℕ) : ℤ) - (r 0 : ℤ) = ((d * y 0 - r 0 : ℕ) : ℤ) := by rw [Nat.cast_sub (le_of_lt hgt_r)]
        dsimp only [diff]; rw [show (d : ℤ) * (y 0 : ℤ) = ((d * y 0 : ℕ) : ℤ) by push_cast; rfl, hz, Int.natAbs_natCast]
      have hy0 : d * y 0 = r 0 + 2 ^ a * B₀ := by omega
      have hq₀_pos : 1 ≤ q₀ := by
        by_contra h0; have : q₀ = 0 := by omega
        rw [this, mul_zero] at hkq; omega
      rw [← hdiff_eq]
      by_contra hgt; push Not at hgt
      have hqS_lt : q₀ * S₀ < a := by
        have h1 : K₀ * (q₀ * S₀) < K₀ * a := by rw [hkq] at hgt; linarith [hgt]
        exact Nat.lt_of_mul_lt_mul_left h1
      have hyk := pos_rational_minus_full_blocks hdodd hrc hch hy0 q₀ (by rw [hkq, Nat.mul_comm]) hqS_lt
      rw [show q₀ * K₀ = k by rw [hkq, Nat.mul_comm], hyc, hy0] at hyk
      have hpow : 2 ^ a = 2 ^ (a - q₀ * S₀) * 2 ^ (q₀ * S₀) := by rw [← pow_add]; congr 1; omega
      have hqeq : q ^ k = 2 ^ (q₀ * S₀) := by
        have h1 : 2 ^ (a - q₀ * S₀) * (2 ^ (q₀ * S₀) * B₀) = 2 ^ (a - q₀ * S₀) * (q ^ k * B₀) := by
          rw [← mul_assoc, ← hpow]; exact Nat.add_left_cancel hyk
        exact (Nat.eq_of_mul_eq_mul_right hBpos (Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) h1)).symm
      have hodd_q : q ^ k % 2 = 1 := by rw [Nat.pow_mod, hqodd]; simp
      have hqS_pos : 1 ≤ q₀ * S₀ := Nat.mul_pos hq₀_pos hS₀_pos
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hqS_pos
      rw [he, show 1 + e = e + 1 by omega, pow_succ'] at hqeq; omega
    · by_cases hlt : d * y 0 < r 0
      · have h2a_le : 2 ^ a ≤ R := by
          have h1 : 2 ^ a ≤ diff := by rw [← hpm]; exact Nat.le_mul_of_pos_right _ hBpos
          have hz : ((d * y 0 : ℕ) : ℤ) - (r 0 : ℤ) = -(((r 0 - d * y 0 : ℕ) : ℤ)) := by
            rw [Nat.cast_sub (le_of_lt hlt)]; ring
          have hd_eq : diff = r 0 - d * y 0 := by
            dsimp only [diff]; rw [show (d : ℤ) * (y 0 : ℤ) = ((d * y 0 : ℕ) : ℤ) by push_cast; rfl, hz, Int.natAbs_neg, Int.natAbs_natCast]
          have hr0_le : r 0 ≤ R := hR 0 (by omega)
          omega
        calc 2 ^ (K₀ * a) = (2 ^ a) ^ K₀ := by rw [← pow_mul, Nat.mul_comm]
          _ ≤ R ^ K₀ := Nat.pow_le_pow_left h2a_le K₀
          _ ≤ R ^ K₀ * (2 ^ (K₀ * S₀) * 2 ^ (S₀ * k)) :=
              Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
          _ = R ^ K₀ * 2 ^ (K₀ * S₀) * 2 ^ (S₀ * k) := by ring
      · have hdiff_eq : diff = d * y 0 - r 0 := by
          have hz : ((d * y 0 : ℕ) : ℤ) - (r 0 : ℤ) = ((d * y 0 - r 0 : ℕ) : ℤ) := by rw [Nat.cast_sub (by omega)]
          dsimp only [diff]; rw [show (d : ℤ) * (y 0 : ℤ) = ((d * y 0 : ℕ) : ℤ) by push_cast; rfl, hz, Int.natAbs_natCast]
        have hy0 : d * y 0 = r 0 + 2 ^ a * B₀ := by omega
        set q₀ := k / K₀
        set t₀ := k % K₀
        have hk_eq : k = q₀ * K₀ + t₀ := by rw [Nat.mul_comm]; exact (Nat.div_add_mod k K₀).symm
        have ht₀_lt : t₀ < K₀ := Nat.mod_lt k (by omega)
        set Vk := q₀ * S₀ + qShiftSum w t₀
        have hVk_le : Vk ≤ (q₀ + 1) * S₀ := by
          have hleS : qShiftSum w t₀ ≤ S₀ := qShiftSum_mono_loc w (le_of_lt ht₀_lt)
          rw [Nat.add_mul, one_mul]; omega
        have hKVk_le : K₀ * Vk ≤ K₀ * S₀ + S₀ * k := by
          calc K₀ * Vk ≤ K₀ * ((q₀ + 1) * S₀) := Nat.mul_le_mul_left K₀ hVk_le
            _ = K₀ * S₀ + S₀ * (q₀ * K₀) := by ring
            _ ≤ K₀ * S₀ + S₀ * k := Nat.add_le_add_left (Nat.mul_le_mul_left S₀ (by omega)) _
        have h2KVk : 2 ^ (K₀ * Vk) ≤ 2 ^ (K₀ * S₀) * 2 ^ (S₀ * k) := by
          rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) hKVk_le
        by_cases ha_le : a ≤ Vk
        · calc 2 ^ (K₀ * a) ≤ 2 ^ (K₀ * Vk) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left K₀ ha_le)
            _ ≤ 2 ^ (K₀ * S₀) * 2 ^ (S₀ * k) := h2KVk
            _ ≤ R ^ K₀ * (2 ^ (K₀ * S₀) * 2 ^ (S₀ * k)) := Nat.le_mul_of_pos_left _ (Nat.pow_pos hR1)
            _ = R ^ K₀ * 2 ^ (K₀ * S₀) * 2 ^ (S₀ * k) := by ring
        · have hVk_lt : Vk < a := by omega
          have hqS_lt : q₀ * S₀ < a := by dsimp only [Vk] at hVk_lt; omega
          have hyq := pos_rational_minus_full_blocks hdodd hrc hch hy0 q₀ (by omega) hqS_lt
          have hyk := pos_rational_minus_partial_block hdodd hrc hch hyq t₀ (le_of_lt ht₀_lt) (by omega) (by dsimp only [Vk, S₀] at hVk_lt ⊢; omega)
          rw [show q₀ * K₀ + t₀ = k by omega, hyc, hy0] at hyk
          have hqpow : q ^ t₀ * (q ^ (q₀ * K₀) * B₀) = q ^ k * B₀ := by
            rw [← mul_assoc, ← pow_add, show t₀ + q₀ * K₀ = k by omega]
          have hsub : a - q₀ * S₀ - qShiftSum w t₀ = a - Vk := by dsimp only [Vk, S₀]; omega
          rw [hqpow, hsub] at hyk
          have hVk_pos : 1 ≤ Vk := by
            by_cases hq0 : q₀ = 0
            · have ht1 : 1 ≤ t₀ := by rw [hq0, zero_mul, zero_add] at hk_eq; omega
              have h1 := qShiftSum_mono_loc w ht1
              have hw0 : 1 ≤ w 0 := (hrc.2.2 0 (by omega)).1
              have : qShiftSum w 1 = w 0 := by simp [qShiftSum]
              dsimp only [Vk]; omega
            · have : 1 ≤ q₀ * S₀ := Nat.mul_pos (Nat.pos_of_ne_zero hq0) hS₀_pos
              dsimp only [Vk]; omega
          have hdiff_z : (2 : ℤ) ^ (a - Vk) * (((q : ℤ) ^ k - (2 : ℤ) ^ Vk) * (B₀ : ℤ)) = (r 0 : ℤ) - (r t₀ : ℤ) := by
            have hpow : (2 : ℤ) ^ (a - Vk) * (2 : ℤ) ^ Vk = (2 : ℤ) ^ a := by
              rw [← pow_add]; congr 1; omega
            have h1 : (r 0 : ℤ) + (2 : ℤ) ^ a * (B₀ : ℤ) =
                (r t₀ : ℤ) + (2 : ℤ) ^ (a - Vk) * ((q : ℤ) ^ k * (B₀ : ℤ)) := by exact_mod_cast hyk
            calc (2 : ℤ) ^ (a - Vk) * (((q : ℤ) ^ k - (2 : ℤ) ^ Vk) * (B₀ : ℤ))
                = (2 : ℤ) ^ (a - Vk) * ((q : ℤ) ^ k * (B₀ : ℤ)) - ((2 : ℤ) ^ (a - Vk) * (2 : ℤ) ^ Vk) * (B₀ : ℤ) := by ring
              _ = (2 : ℤ) ^ (a - Vk) * ((q : ℤ) ^ k * (B₀ : ℤ)) - (2 : ℤ) ^ a * (B₀ : ℤ) := by rw [hpow]
              _ = (r 0 : ℤ) - (r t₀ : ℤ) := by linarith
          have hdiff_abs : 2 ^ (a - Vk) * (((q : ℤ) ^ k - (2 : ℤ) ^ Vk).natAbs * B₀) = ((r 0 : ℤ) - (r t₀ : ℤ)).natAbs := by
            have := congrArg Int.natAbs hdiff_z
            rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_mul] at this; simpa using this
          have hqne2 : 1 ≤ ((q : ℤ) ^ k - (2 : ℤ) ^ Vk).natAbs := by
            have hoddq : ((q : ℤ) ^ k) % 2 ≠ 0 := by
              have : q ^ k % 2 = 1 := by rw [Nat.pow_mod, hqodd]; simp
              have : ((q ^ k : ℕ) : ℤ) % 2 = 1 := by exact_mod_cast this
              simpa using (show ((q ^ k : ℕ) : ℤ) % 2 ≠ 0 by omega)
            have hev2 : ((2 : ℤ) ^ Vk) % 2 = 0 := by
              obtain ⟨ev, hev⟩ := Nat.exists_eq_add_of_le hVk_pos
              rw [hev, show 1 + ev = ev + 1 by omega, pow_succ']; omega
            exact Int.natAbs_pos.mpr (by intro h0; omega)
          have h2rem_le : 2 ^ (a - Vk) ≤ R := by
            have hl : 2 ^ (a - Vk) ≤ ((r 0 : ℤ) - (r t₀ : ℤ)).natAbs := by
              rw [← hdiff_abs]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hqne2 hBpos)
            have hr0_le : r 0 ≤ R := hR 0 (by omega)
            have hrt_le : r t₀ ≤ R := hR t₀ ht₀_lt
            omega
          have h2a_le : 2 ^ a ≤ R * 2 ^ Vk := by
            have hpow : 2 ^ a = 2 ^ (a - Vk) * 2 ^ Vk := by rw [← pow_add]; congr 1; omega
            rw [hpow]; exact Nat.mul_le_mul_right _ h2rem_le
          calc 2 ^ (K₀ * a) = (2 ^ a) ^ K₀ := by rw [← pow_mul, Nat.mul_comm]
            _ ≤ (R * 2 ^ Vk) ^ K₀ := Nat.pow_le_pow_left h2a_le K₀
            _ = R ^ K₀ * 2 ^ (K₀ * Vk) := by rw [Nat.mul_pow, ← pow_mul, Nat.mul_comm Vk K₀]
            _ ≤ R ^ K₀ * (2 ^ (K₀ * S₀) * 2 ^ (S₀ * k)) := Nat.mul_le_mul_left _ h2KVk
            _ = R ^ K₀ * 2 ^ (K₀ * S₀) * 2 ^ (S₀ * k) := by ring
  by_cases hjeq : j = k
  · rw [hjeq, hcyc] at hne ⊢; exact hzero x v hchain hcyc hne
  · by_cases hk1 : k = 1
    · have hj0 : j = 0 := by omega
      subst hj0; exact hzero x v hchain hcyc hne
    · obtain ⟨hrot_ch, hrot_cyc, hrot_0⟩ := rotate_minus_chain (j := j) (by omega) (by omega) hchain hcyc
      have hres := hzero _ _ hrot_ch hrot_cyc (by rw [hrot_0]; exact hne)
      rw [hrot_0] at hres; exact hres

/-- **ZERO-CONSTANT DUAL `q x - 1` `K₀ = 1` REPULSION (`∀ q ≥ 3` Odd, `∀ 2^v < q`, `∀ k ≥ 1`, `∀ j ≤ k`)**:
Whenever `(q - 2 ^ v) * x j > 1`, **`twoVal ((q - 2 ^ v) * x j - 1) ≤ v * k`**!
(At `q = 3, v = 1`: **`twoVal (x j - 1) ≤ k`**, attained with EXACT EQUALITY at `x = 5` in `3x - 1` `{5, 7}`!) -/
theorem universal_qx_minus_q_minus_two_pow_v_repulsion {q v k : ℕ} {x u : ℕ → ℕ}
    (hqodd : q % 2 = 1) (hv : 1 ≤ v) (h2v : 2 ^ v < q)
    (hk : 1 ≤ k) (hchain : PosQSyrMinusChain q x u k) (hcyc : x k = x 0)
    {j : ℕ} (hj : j ≤ k) (hgt : 1 < (q - 2 ^ v) * x j) :
    twoVal ((q - 2 ^ v) * x j - 1) ≤ v * k := by
  set d := q - 2 ^ v
  have hd_odd : d % 2 = 1 := by
    have h2v_ev : 2 ^ v % 2 = 0 := by
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hv
      rw [he, show 1 + e = e + 1 by omega, pow_succ']; omega
    dsimp only [d]; omega
  have h2v_pos : 1 ≤ 2 ^ v := Nat.one_le_pow v 2 (by decide)
  have hrc : RationalQMinusCycle q 1 d (fun _ => 1) (fun _ => v) := by
    refine ⟨fun _ _ => ⟨Nat.succ_pos 0, rfl⟩, rfl, fun _ _ => ⟨by dsimp only; omega, ?_, ?_⟩⟩
    · dsimp only [d]; rw [mul_one]; omega
    · dsimp only [d]; rw [mul_one, mul_one]; omega
  have hS : qShiftSum (fun _ => v) 1 = v := by simp [qShiftSum]
  have h := (universal_qx_minus_positive_rational_repulsion hqodd (by decide : 1 ≤ 1) hd_odd hrc
    (R := 1) (by decide) (fun _ _ => le_rfl) hk hchain hcyc hj (by omega)).1 (one_dvd k) hgt
  rw [hS, one_mul] at h; exact h

private theorem neg_rational_minus_partial_block {q K₀ d k j A B : ℕ} {r w y u : ℕ → ℕ}
    (hq : 3 ≤ q) (hdpos : 0 < d) (hdodd : d % 2 = 1)
    (hrc : RationalQPlusCycle q K₀ d r w) (hch : PosQSyrMinusChain q y u k)
    (hjA : d * y j + r 0 = 2 ^ A * B) :
    ∀ t ≤ K₀, j + t ≤ k → qShiftSum w t < A →
      d * y (j + t) + r t = 2 ^ (A - qShiftSum w t) * (q ^ t * B) := by
  intro t; induction t with
  | zero => intro _ _ _; simpa [qShiftSum] using hjA
  | succ t ih =>
    intro htK hjk hWtA
    have hWt_lt : qShiftSum w t < A := by
      have := qShiftSum_mono_loc w (show t ≤ t + 1 by omega); omega
    have hprev := ih (by omega) (by omega) hWt_lt
    obtain ⟨_, hstep_y⟩ := hch.2 (j + t) (by omega)
    rw [show j + t + 1 = j + (t + 1) by omega] at hstep_y
    obtain ⟨_, hstep_r⟩ := hrc.2.2 t (by omega)
    have hrt1_odd : r (t + 1) % 2 = 1 := (hrc.1 (t + 1) htK).2
    have hy1_pos : 0 < d * y (j + (t + 1)) := Nat.mul_pos hdpos (hch.1 (j + (t + 1)) hjk).1
    have hy1_odd : (d * y (j + (t + 1))) % 2 = 1 := by
      rw [Nat.mul_mod, hdodd, (hch.1 (j + (t + 1)) hjk).2]
    have hsum_eq : 2 ^ u (j + t) * (d * y (j + (t + 1))) + 2 ^ w t * r (t + 1) =
        2 ^ w t * (2 ^ (A - qShiftSum w (t + 1)) * (q ^ (t + 1) * B)) := by
      have h1le : 1 ≤ q * y (j + t) := Nat.mul_pos (by omega) (hch.1 (j + t) (by omega)).1
      have hmul_d : 2 ^ u (j + t) * (d * y (j + (t + 1))) = q * (d * y (j + t)) - d := by
        have hsub : d * (q * y (j + t) - 1) = q * (d * y (j + t)) - d := by
          rw [Nat.mul_sub_left_distrib, mul_one]; congr 1; ring
        calc 2 ^ u (j + t) * (d * y (j + (t + 1))) = d * (2 ^ u (j + t) * y (j + (t + 1))) := by ring
          _ = d * (q * y (j + t) - 1) := by rw [hstep_y]
          _ = q * (d * y (j + t)) - d := hsub
      have hd_le : d ≤ q * (d * y (j + t)) := by
        have : d * 1 ≤ d * (q * y (j + t)) := Nat.mul_le_mul_left d h1le
        linarith [show d * (q * y (j + t)) = q * (d * y (j + t)) by ring]
      have hcancel : (q * (d * y (j + t)) - d) + (q * r t + d) = q * (d * y (j + t) + r t) := by
        rw [Nat.mul_add]; omega
      have hexp : 2 ^ w t * 2 ^ (A - qShiftSum w (t + 1)) = 2 ^ (A - qShiftSum w t) := by
        rw [← pow_add]; congr 1; simp only [qShiftSum] at hWtA ⊢; omega
      calc 2 ^ u (j + t) * (d * y (j + (t + 1))) + 2 ^ w t * r (t + 1)
          = (q * (d * y (j + t)) - d) + (q * r t + d) := by rw [hmul_d, hstep_r]
        _ = q * (d * y (j + t) + r t) := hcancel
        _ = q * (2 ^ (A - qShiftSum w t) * (q ^ t * B)) := by rw [hprev]
        _ = (2 ^ w t * 2 ^ (A - qShiftSum w (t + 1))) * (q ^ (t + 1) * B) := by rw [hexp, pow_succ']; ring
        _ = 2 ^ w t * (2 ^ (A - qShiftSum w (t + 1)) * (q ^ (t + 1) * B)) := by ring
    have hlt_rt1 : r (t + 1) < 2 ^ (A - qShiftSum w (t + 1)) * (q ^ (t + 1) * B) := by
      have hpos_lhs : 0 < 2 ^ u (j + t) * (d * y (j + (t + 1))) := Nat.mul_pos (Nat.pow_pos (by decide)) hy1_pos
      have : 2 ^ w t * r (t + 1) < 2 ^ w t * (2 ^ (A - qShiftSum w (t + 1)) * (q ^ (t + 1) * B)) := by omega
      exact Nat.lt_of_mul_lt_mul_left this
    set target := 2 ^ (A - qShiftSum w (t + 1)) * (q ^ (t + 1) * B) - r (t + 1)
    have htarget_odd : target % 2 = 1 := by
      dsimp only [target]
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ A - qShiftSum w (t + 1) by omega)
      rw [he, show 1 + e = e + 1 by omega, pow_succ', mul_assoc] at hlt_rt1 ⊢; omega
    have hd_step : 2 ^ u (j + t) * (d * y (j + (t + 1))) = 2 ^ w t * target := by
      dsimp only [target]
      rw [Nat.mul_sub_left_distrib]; omega
    have h1 := twoVal_unique hy1_odd hd_step
    have h2 := twoVal_unique htarget_odd (rfl : 2 ^ w t * target = 2 ^ w t * target)
    have heq : d * y (j + (t + 1)) = target := by rw [← h1.2, h2.2]
    rw [heq]; dsimp only [target]; omega

private theorem neg_rational_minus_full_blocks {q K₀ d k a B₀ : ℕ} {r w y u : ℕ → ℕ}
    (hq : 3 ≤ q) (hdpos : 0 < d) (hdodd : d % 2 = 1)
    (hrc : RationalQPlusCycle q K₀ d r w) (hch : PosQSyrMinusChain q y u k)
    (hy0 : d * y 0 + r 0 = 2 ^ a * B₀) :
    ∀ m, m * K₀ ≤ k → m * qShiftSum w K₀ < a →
      d * y (m * K₀) + r 0 = 2 ^ (a - m * qShiftSum w K₀) * (q ^ (m * K₀) * B₀) := by
  set S₀ := qShiftSum w K₀
  intro m; induction m with
  | zero => intro _ _; simpa using hy0
  | succ m ih =>
    intro hmk hma
    have hm1 : m * K₀ ≤ k := by rw [Nat.succ_mul] at hmk; omega
    have hm2 : m * S₀ < a := by rw [Nat.succ_mul] at hma; omega
    have hprev := ih hm1 hm2
    have hstep := neg_rational_minus_partial_block hq hdpos hdodd hrc hch hprev K₀ le_rfl
      (by rw [Nat.succ_mul] at hmk; omega)
      (by rw [Nat.succ_mul] at hma; omega)
    rw [hrc.2.1, show m * K₀ + K₀ = (m + 1) * K₀ by rw [Nat.succ_mul]] at hstep
    have hpowq : q ^ K₀ * (q ^ (m * K₀) * B₀) = q ^ ((m + 1) * K₀) * B₀ := by
      rw [← mul_assoc, ← pow_add, show K₀ + m * K₀ = (m + 1) * K₀ by rw [Nat.succ_mul]; omega]
    have hsub : a - m * S₀ - S₀ = a - (m + 1) * S₀ := by rw [Nat.succ_mul]; omega
    rw [hpowq, hsub] at hstep; exact hstep

/-- **DUAL `q x - 1` NEGATIVE `ℤ_{(2)}` `K₀`-CYCLE CONSTANT-`1` REPULSION (`∀ q ≥ 3` Odd, `∀ K₀ ≥ 1`, `∀ S₀ > K₀`)**:
Because `q x - 1` has strict zero-additive-constant upper telescoping, `r 0` and `d` cancel completely
into `2 ^ (k + m * (S₀ - K₀)) < q ^ k`, yielding:
**`2 ^ (S₀ * k) * (2 ^ twoVal (d * x j + r 0)) ^ (S₀ - K₀) < R ^ (S₀ - K₀) * 2 ^ (S₀ * (S₀ - K₀)) * q ^ (S₀ * k)`**! -/
theorem universal_qx_minus_negative_rational_repulsion
    {q K₀ d R k : ℕ} {r w x v : ℕ → ℕ}
    (hq : 3 ≤ q) (hqodd : q % 2 = 1) (hK₀ : 1 ≤ K₀) (hdpos : 0 < d) (hdodd : d % 2 = 1)
    (hrc : RationalQPlusCycle q K₀ d r w)
    (hS₀_gt : K₀ < qShiftSum w K₀)
    (hR1 : 1 ≤ R) (hR : ∀ i < K₀, r i ≤ R)
    (hk : 1 ≤ k) (hchain : PosQSyrMinusChain q x v k) (hcyc : x k = x 0)
    {j : ℕ} (hj : j ≤ k) :
    let S₀ := qShiftSum w K₀
    let a := twoVal (d * x j + r 0)
    2 ^ (S₀ * k) * (2 ^ a) ^ (S₀ - K₀) < R ^ (S₀ - K₀) * 2 ^ (S₀ * (S₀ - K₀)) * q ^ (S₀ * k) := by
  set S₀ := qShiftSum w K₀
  have hS₀_pos : 1 ≤ S₀ := by omega
  have hzero : ∀ (y u : ℕ → ℕ), PosQSyrMinusChain q y u k → y k = y 0 →
      2 ^ (S₀ * k) * (2 ^ twoVal (d * y 0 + r 0)) ^ (S₀ - K₀) <
        R ^ (S₀ - K₀) * 2 ^ (S₀ * (S₀ - K₀)) * q ^ (S₀ * k) := by
    intro y u hch hyc
    have hsum_pos : 0 < d * y 0 + r 0 := by have := (hrc.1 0 (Nat.zero_le K₀)).1; omega
    obtain ⟨hpm, hBodd⟩ := twoVal_mul_stripTwos hsum_pos
    set a := twoVal (d * y 0 + r 0)
    set B₀ := stripTwos (d * y 0 + r 0)
    change 2 ^ a * B₀ = d * y 0 + r 0 at hpm
    have hBpos : 0 < B₀ := by omega
    have hy0 : d * y 0 + r 0 = 2 ^ a * B₀ := hpm.symm
    have ha1 : 1 ≤ a := by
      have hd_odd_y : (d * y 0) % 2 = 1 := by rw [Nat.mul_mod, hdodd, (hch.1 0 (Nat.zero_le k)).2]
      have hr0_odd : r 0 % 2 = 1 := (hrc.1 0 (Nat.zero_le K₀)).2
      by_contra h0; have ha0 : a = 0 := by omega
      rw [ha0, pow_zero, one_mul] at hpm; omega
    set m := min ((a - 1) / S₀) ((k - 1) / K₀)
    have hmS_lt : m * S₀ < a := by
      have hm_le : m ≤ (a - 1) / S₀ := Nat.min_le_left _ _
      have h1 : m * S₀ ≤ ((a - 1) / S₀) * S₀ := Nat.mul_le_mul_right S₀ hm_le
      have h2 : ((a - 1) / S₀) * S₀ ≤ a - 1 := Nat.div_mul_le_self (a - 1) S₀
      omega
    have hmK_lt : m * K₀ < k := by
      have hm_le : m ≤ (k - 1) / K₀ := Nat.min_le_right _ _
      have h1 : m * K₀ ≤ ((k - 1) / K₀) * K₀ := Nat.mul_le_mul_right K₀ hm_le
      have h2 : ((k - 1) / K₀) * K₀ ≤ k - 1 := Nat.div_mul_le_self (k - 1) K₀
      omega
    have hym := neg_rational_minus_full_blocks hq hdpos hdodd hrc hch hy0 m (le_of_lt hmK_lt) hmS_lt
    set t := k - m * K₀
    set e := a - m * S₀
    have ht1 : 1 ≤ t := by omega
    have he1 : 1 ≤ e := by omega
    have hrem := q_syr_minus_step_upper hq hch (m * K₀) t ht1 (by omega)
    rw [show m * K₀ + t = k by omega, hyc] at hrem
    have hqpow : q ^ t * q ^ (m * K₀) = q ^ k := by rw [← pow_add, show t + m * K₀ = k by omega]
    have h2pow : 2 ^ t * 2 ^ a = 2 ^ e * 2 ^ (k + m * (S₀ - K₀)) := by
      rw [← pow_add, ← pow_add]; congr 1
      have hsub : m * (S₀ - K₀) + m * K₀ = m * S₀ := by
        rw [Nat.mul_sub_left_distrib]
        have : m * K₀ ≤ m * S₀ := Nat.mul_le_mul_left m (by omega); omega
      omega
    -- Constant-`1` base bound `2 ^ (k + m * (S₀ - K₀)) < q ^ k`!
    have hbase_lt : 2 ^ (k + m * (S₀ - K₀)) < q ^ k := by
      have hrem_d : 2 ^ t * (d * y 0) < q ^ t * (d * y (m * K₀)) := by
        have := Nat.mul_lt_mul_of_pos_left hrem hdpos
        linarith [show d * (2 ^ t * y 0) = 2 ^ t * (d * y 0) by ring,
                  show d * (q ^ t * y (m * K₀)) = q ^ t * (d * y (m * K₀)) by ring]
      have h2ltq : 2 ^ t * r 0 ≤ q ^ t * r 0 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) t)
      have hsum_lt : 2 ^ t * (d * y 0 + r 0) < q ^ t * (d * y (m * K₀) + r 0) := by
        rw [Nat.mul_add, Nat.mul_add]; omega
      rw [hy0, hym] at hsum_lt
      have hl1 : 2 ^ t * (2 ^ a * B₀) = (2 ^ e * B₀) * 2 ^ (k + m * (S₀ - K₀)) := by
        rw [← mul_assoc, h2pow]; ring
      have hr1 : q ^ t * (2 ^ e * (q ^ (m * K₀) * B₀)) = (2 ^ e * B₀) * q ^ k := by
        calc q ^ t * (2 ^ e * (q ^ (m * K₀) * B₀)) = (2 ^ e * B₀) * (q ^ t * q ^ (m * K₀)) := by ring
          _ = (2 ^ e * B₀) * q ^ k := by rw [hqpow]
      rw [hl1, hr1] at hsum_lt
      exact Nat.lt_of_mul_lt_mul_left hsum_lt
    -- Uniform upper bound `2 ^ a ≤ R * 2 ^ ((m + 1) * S₀)`!
    have h2a_ub : 2 ^ a ≤ R * 2 ^ ((m + 1) * S₀) := by
      by_cases ha_sm : a ≤ (m + 1) * S₀
      · exact le_trans (Nat.pow_le_pow_right (by decide) ha_sm) (Nat.le_mul_of_pos_left _ hR1)
      · have hm_eq : m = (k - 1) / K₀ := by
          have hlt_a : (k - 1) / K₀ < (a - 1) / S₀ := by
            by_contra hge
            have hme : m = (a - 1) / S₀ := Nat.min_eq_left (by omega)
            have hdiv : a - 1 < ((a - 1) / S₀ + 1) * S₀ := by
              have hmod := Nat.mod_lt (a - 1) (show 0 < S₀ by omega)
              have hdm := Nat.div_add_mod (a - 1) S₀
              rw [Nat.add_mul, one_mul, Nat.mul_comm ((a - 1) / S₀) S₀]; omega
            rw [hme] at ha_sm; omega
          exact Nat.min_eq_right (le_of_lt hlt_a)
        have ht_le_K₀ : t ≤ K₀ := by
          have hdiv : k - 1 < ((k - 1) / K₀ + 1) * K₀ := by
            have hmod := Nat.mod_lt (k - 1) (show 0 < K₀ by omega)
            have hdm := Nat.div_add_mod (k - 1) K₀
            rw [Nat.add_mul, one_mul, Nat.mul_comm ((k - 1) / K₀) K₀]; omega
          rw [← hm_eq, Nat.add_mul, one_mul, Nat.mul_comm m K₀] at hdiv
          have hcomm : K₀ * m = m * K₀ := Nat.mul_comm K₀ m
          omega
        have hWt_lt : qShiftSum w t < e := by
          have hleS : qShiftSum w t ≤ S₀ := qShiftSum_mono_loc w ht_le_K₀
          rw [Nat.succ_mul] at ha_sm; omega
        have hyk := neg_rational_minus_partial_block hq hdpos hdodd hrc hch hym t ht_le_K₀ (by omega) hWt_lt
        rw [show m * K₀ + t = k by omega, hyc] at hyk
        have hqpow' : q ^ t * (q ^ (m * K₀) * B₀) = q ^ k * B₀ := by rw [← mul_assoc, hqpow]
        rw [hqpow'] at hyk
        set Vk := m * S₀ + qShiftSum w t
        have hVk_ge1 : 1 ≤ Vk := by
          have h1 := qShiftSum_mono_loc w ht1
          have hw0 : 1 ≤ w 0 := (hrc.2.2 0 (by omega)).1
          have : qShiftSum w 1 = w 0 := by simp [qShiftSum]
          omega
        have hVk_le : Vk ≤ (m + 1) * S₀ := by
          have hleS : qShiftSum w t ≤ S₀ := qShiftSum_mono_loc w ht_le_K₀
          rw [Nat.succ_mul]; omega
        have hsub_e : e - qShiftSum w t = a - Vk := by omega
        rw [hsub_e] at hyk
        have hdiff_z : (2 : ℤ) ^ (a - Vk) * (((q : ℤ) ^ k - (2 : ℤ) ^ Vk) * (B₀ : ℤ)) = (r t : ℤ) - (r 0 : ℤ) := by
          have hpow : (2 : ℤ) ^ (a - Vk) * (2 : ℤ) ^ Vk = (2 : ℤ) ^ a := by rw [← pow_add]; congr 1; omega
          have h1 : (d : ℤ) * (y 0 : ℤ) + (r 0 : ℤ) = (2 : ℤ) ^ a * (B₀ : ℤ) := by exact_mod_cast hy0
          have h2 : (d : ℤ) * (y 0 : ℤ) + (r t : ℤ) = (2 : ℤ) ^ (a - Vk) * ((q : ℤ) ^ k * (B₀ : ℤ)) := by exact_mod_cast hyk
          calc (2 : ℤ) ^ (a - Vk) * (((q : ℤ) ^ k - (2 : ℤ) ^ Vk) * (B₀ : ℤ))
              = (2 : ℤ) ^ (a - Vk) * ((q : ℤ) ^ k * (B₀ : ℤ)) - ((2 : ℤ) ^ (a - Vk) * (2 : ℤ) ^ Vk) * (B₀ : ℤ) := by ring
            _ = (2 : ℤ) ^ (a - Vk) * ((q : ℤ) ^ k * (B₀ : ℤ)) - (2 : ℤ) ^ a * (B₀ : ℤ) := by rw [hpow]
            _ = (r t : ℤ) - (r 0 : ℤ) := by linarith
        have hdiff_abs : 2 ^ (a - Vk) * (((q : ℤ) ^ k - (2 : ℤ) ^ Vk).natAbs * B₀) = ((r t : ℤ) - (r 0 : ℤ)).natAbs := by
          have := congrArg Int.natAbs hdiff_z
          rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_mul] at this; simpa using this
        have hqne2 : 1 ≤ ((q : ℤ) ^ k - (2 : ℤ) ^ Vk).natAbs := by
          have hoddq : ((q : ℤ) ^ k) % 2 ≠ 0 := by
            have : q ^ k % 2 = 1 := by rw [Nat.pow_mod, hqodd]; simp
            have : ((q ^ k : ℕ) : ℤ) % 2 = 1 := by exact_mod_cast this
            simpa using (show ((q ^ k : ℕ) : ℤ) % 2 ≠ 0 by omega)
          have hev2 : ((2 : ℤ) ^ Vk) % 2 = 0 := by
            obtain ⟨ev, hev⟩ := Nat.exists_eq_add_of_le hVk_ge1
            rw [hev, show 1 + ev = ev + 1 by omega, pow_succ']; omega
          exact Int.natAbs_pos.mpr (by intro h0; omega)
        have h2rem_le : 2 ^ (a - Vk) ≤ R := by
          have hl : 2 ^ (a - Vk) ≤ ((r t : ℤ) - (r 0 : ℤ)).natAbs := by
            rw [← hdiff_abs]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hqne2 hBpos)
          have hr0_le : r 0 ≤ R := hR 0 (by omega)
          have hrt_le : r t ≤ R := by
            by_cases hteq : t = K₀
            · rw [hteq, hrc.2.1]; exact hr0_le
            · exact hR t (by omega)
          omega
        have hpow_a : 2 ^ a = 2 ^ (a - Vk) * 2 ^ Vk := by rw [← pow_add]; congr 1; omega
        rw [hpow_a]; exact Nat.mul_le_mul h2rem_le (Nat.pow_le_pow_right (by decide) hVk_le)
    have hpow_s : (2 ^ (k + m * (S₀ - K₀))) ^ S₀ < (q ^ k) ^ S₀ := Nat.pow_lt_pow_left hbase_lt (by omega)
    have h2a_pow : (2 ^ a) ^ (S₀ - K₀) ≤ R ^ (S₀ - K₀) * (2 ^ ((m + 1) * S₀)) ^ (S₀ - K₀) := by
      calc (2 ^ a) ^ (S₀ - K₀) ≤ (R * 2 ^ ((m + 1) * S₀)) ^ (S₀ - K₀) := Nat.pow_le_pow_left h2a_ub _
        _ = R ^ (S₀ - K₀) * (2 ^ ((m + 1) * S₀)) ^ (S₀ - K₀) := Nat.mul_pow _ _ _
    have hexp_eq : 2 ^ (S₀ * k) * (2 ^ ((m + 1) * S₀)) ^ (S₀ - K₀) =
        2 ^ (S₀ * (S₀ - K₀)) * (2 ^ (k + m * (S₀ - K₀))) ^ S₀ := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
    calc 2 ^ (S₀ * k) * (2 ^ a) ^ (S₀ - K₀)
        ≤ 2 ^ (S₀ * k) * (R ^ (S₀ - K₀) * (2 ^ ((m + 1) * S₀)) ^ (S₀ - K₀)) := Nat.mul_le_mul_left _ h2a_pow
      _ = R ^ (S₀ - K₀) * (2 ^ (S₀ * k) * (2 ^ ((m + 1) * S₀)) ^ (S₀ - K₀)) := by ring
      _ = R ^ (S₀ - K₀) * (2 ^ (S₀ * (S₀ - K₀)) * (2 ^ (k + m * (S₀ - K₀))) ^ S₀) := by rw [hexp_eq]
      _ < R ^ (S₀ - K₀) * (2 ^ (S₀ * (S₀ - K₀)) * (q ^ k) ^ S₀) :=
          Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hpow_s (Nat.pow_pos (by decide))) (Nat.pow_pos hR1)
      _ = R ^ (S₀ - K₀) * 2 ^ (S₀ * (S₀ - K₀)) * q ^ (S₀ * k) := by rw [← pow_mul, Nat.mul_comm k S₀]; ring
  by_cases hjeq : j = k
  · rw [hjeq, hcyc]; exact hzero x v hchain hcyc
  · by_cases hk1 : k = 1
    · have hj0 : j = 0 := by omega
      subst hj0; exact hzero x v hchain hcyc
    · obtain ⟨hrot_ch, hrot_cyc, hrot_0⟩ := rotate_minus_chain (j := j) (by omega) (by omega) hchain hcyc
      have hres := hzero _ _ hrot_ch hrot_cyc
      rw [hrot_0] at hres; exact hres

/-- Clean constant-`64` `3x - 1` repulsion from `x* = -1/5` (`v = 3, d = 5`):
`8 ^ k * 4 ^ twoVal (5 * x j + 1) < 64 * 27 ^ k`! -/
theorem collatz_minus_cycle_repulsion_from_neg_one_fifth {k : ℕ} {x v : ℕ → ℕ}
    (hk : 1 ≤ k) (hchain : PosQSyrMinusChain 3 x v k) (hcyc : x k = x 0) {j : ℕ} (hj : j ≤ k) :
    8 ^ k * 4 ^ twoVal (5 * x j + 1) < 64 * 27 ^ k := by
  have hrc : RationalQPlusCycle 3 1 5 (fun _ => 1) (fun _ => 3) :=
    ⟨fun _ _ => ⟨Nat.succ_pos 0, rfl⟩, rfl, fun _ _ => ⟨by dsimp only; omega, rfl⟩⟩
  have hS : qShiftSum (fun _ => 3) 1 = 3 := by simp [qShiftSum]
  have h := universal_qx_minus_negative_rational_repulsion (q := 3) (K₀ := 1) (d := 5) (R := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide) hrc (by rw [hS]; decide)
    (by decide) (fun _ _ => le_rfl) hk hchain hcyc hj
  dsimp only at h; rw [hS, one_pow, one_mul] at h
  have h8 : 2 ^ (3 * k) = 8 ^ k := by rw [pow_mul]; rfl
  have h4 : (2 ^ twoVal (5 * x j + 1)) ^ (3 - 1) = 4 ^ twoVal (5 * x j + 1) := by
    rw [show 3 - 1 = 2 by rfl, ← pow_mul, Nat.mul_comm, pow_mul]; rfl
  have h27 : 3 ^ (3 * k) = 27 ^ k := by rw [pow_mul]; rfl
  have h64 : 2 ^ (3 * (3 - 1)) = 64 := by decide
  rw [h8, h4, h27, h64] at h; exact h

end DualQXMinusRepulsionTheory

/-! ## §3. Grand Pure-`ℕ` Positive/Negative `ℤ_{(2)}` Sub-`log₂ q` Slope Dichotomy -/

section SubLogTwoQDichotomy

/-- Every `RationalQMinusCycle` (`2^w_i r_{i+1} = q r_i - d`, `d ≥ 1`) automatically satisfies
**`2 ^ qShiftSum w K₀ < q ^ K₀`** (hence repulsion slope `S₀ / K₀ < log₂ q` ALWAYS!). -/
theorem rationalQMinusCycle_two_pow_lt_q_pow {q K₀ d : ℕ} {r w : ℕ → ℕ}
    (hq : 3 ≤ q) (hK₀ : 1 ≤ K₀) (hdpos : 0 < d) (hrc : RationalQMinusCycle q K₀ d r w) :
    2 ^ qShiftSum w K₀ < q ^ K₀ := by
  have hall : ∀ t ≤ K₀, 1 ≤ t → 2 ^ qShiftSum w t * r t < q ^ t * r 0 := by
    intro t; induction t with
    | zero => intro _ h; omega
    | succ t ih =>
      intro htK _
      obtain ⟨_, hd_lt, hstep⟩ := hrc.2.2 t (by omega)
      have h1 : 2 ^ w t * r (t + 1) < q * r t := by omega
      cases t with
      | zero => simpa [qShiftSum] using h1
      | succ t' =>
        have hprev := ih (by omega) (by omega)
        simp only [qShiftSum]
        calc 2 ^ (qShiftSum w (t' + 1) + w (t' + 1)) * r (t' + 1 + 1)
            = 2 ^ qShiftSum w (t' + 1) * (2 ^ w (t' + 1) * r (t' + 1 + 1)) := by rw [pow_add, mul_assoc]
          _ < 2 ^ qShiftSum w (t' + 1) * (q * r (t' + 1)) := Nat.mul_lt_mul_of_pos_left h1 (Nat.pow_pos (by decide))
          _ = q * (2 ^ qShiftSum w (t' + 1) * r (t' + 1)) := by ring
          _ < q * (q ^ (t' + 1) * r 0) := Nat.mul_lt_mul_of_pos_left hprev (by omega)
          _ = q ^ (t' + 1 + 1) * r 0 := by rw [pow_succ']; ring
  have hK := hall K₀ le_rfl hK₀
  rw [hrc.2.1] at hK
  exact Nat.lt_of_mul_lt_mul_right hK

/-- Every `RationalQPlusCycle` (`2^w_i r_{i+1} = q r_i + d`, `d ≥ 1`) automatically satisfies
**`q ^ K₀ < 2 ^ qShiftSum w K₀`** (hence `K₀ < S₀` AND repulsion slope
`(S₀ / (S₀ - K₀)) · (log₂ q - 1) < log₂ q` ALWAYS, since `q ^ S₀ < 2 ^ S₀ * q ^ (S₀ - K₀)`!). -/
theorem rationalQPlusCycle_q_pow_lt_two_pow {q K₀ d : ℕ} {r w : ℕ → ℕ}
    (hq : 3 ≤ q) (hK₀ : 1 ≤ K₀) (hdpos : 0 < d) (hrc : RationalQPlusCycle q K₀ d r w) :
    q ^ K₀ < 2 ^ qShiftSum w K₀ ∧ K₀ < qShiftSum w K₀ ∧
    q ^ qShiftSum w K₀ < 2 ^ qShiftSum w K₀ * q ^ (qShiftSum w K₀ - K₀) := by
  have hall : ∀ t ≤ K₀, 1 ≤ t → q ^ t * r 0 < 2 ^ qShiftSum w t * r t := by
    intro t; induction t with
    | zero => intro _ h; omega
    | succ t ih =>
      intro htK _
      obtain ⟨_, hstep⟩ := hrc.2.2 t (by omega)
      have h1 : q * r t < 2 ^ w t * r (t + 1) := by omega
      cases t with
      | zero => simpa [qShiftSum] using h1
      | succ t' =>
        have hprev := ih (by omega) (by omega)
        simp only [qShiftSum]
        calc q ^ (t' + 1 + 1) * r 0 = q * (q ^ (t' + 1) * r 0) := by rw [pow_succ']; ring
          _ < q * (2 ^ qShiftSum w (t' + 1) * r (t' + 1)) := Nat.mul_lt_mul_of_pos_left hprev (by omega)
          _ = 2 ^ qShiftSum w (t' + 1) * (q * r (t' + 1)) := by ring
          _ < 2 ^ qShiftSum w (t' + 1) * (2 ^ w (t' + 1) * r (t' + 1 + 1)) :=
              Nat.mul_lt_mul_of_pos_left h1 (Nat.pow_pos (by decide))
          _ = 2 ^ (qShiftSum w (t' + 1) + w (t' + 1)) * r (t' + 1 + 1) := by rw [pow_add, mul_assoc]
  have hK := hall K₀ le_rfl hK₀
  rw [hrc.2.1] at hK
  have hq_lt : q ^ K₀ < 2 ^ qShiftSum w K₀ := Nat.lt_of_mul_lt_mul_right hK
  have hK_lt_S : K₀ < qShiftSum w K₀ := by
    by_contra hle
    have h2le : 2 ^ qShiftSum w K₀ ≤ 2 ^ K₀ := Nat.pow_le_pow_right (by decide) (by omega)
    have h2ltq : 2 ^ K₀ < q ^ K₀ := Nat.pow_lt_pow_left (by omega) (by omega)
    omega
  refine ⟨hq_lt, hK_lt_S, ?_⟩
  have hqsplit : q ^ qShiftSum w K₀ = q ^ K₀ * q ^ (qShiftSum w K₀ - K₀) := by
    rw [← pow_add]; congr 1; omega
  rw [hqsplit]
  exact Nat.mul_lt_mul_of_pos_right hq_lt (Nat.pow_pos (by omega))

end SubLogTwoQDichotomy

/-! ## §4. Mandatory Triple Falsification & Exact Sharpness Attainments -/

section TripleFalsificationAndSharpness

/-- **Falsification 1 (`3x - 1` Dual Exact Sharpness & `3x + 1` Separation)**:
1. In `3x - 1` `{5, 7}` (`k = 2`), `5` attains **EXACT EQUALITY** `twoVal (5 - 1) = 2 = k` in
   `universal_qx_minus_q_minus_two_pow_v_repulsion`, while `7` breaks `3x + 1`'s `twoVal (7 + 1) ≤ k`
   (`3 > 2`) and satisfies our constant-`64` `x* = -1/5` repulsion (`64 · 4^2 < 64 · 729`)!
2. In `3x - 1` `{17..91}` (`k = 7`), `17` satisfies `twoVal (17 - 1) = 4 ≤ 7 = k`! -/
theorem falsification_three_x_minus_one_dual_sharpness_and_separation :
    syracuseMinusIter 2 5 = 5 ∧
    twoVal (5 - 1) = 2 ∧
    twoVal (7 + 1) = 3 ∧
    8 ^ 2 * 4 ^ twoVal (5 * 7 + 1) < 64 * 27 ^ 2 ∧
    syracuseMinusIter 7 17 = 17 ∧
    twoVal (17 - 1) = 4 := by
  decide

/-- **Falsification 2 (DOUBLE EXACT EQUALITY ATTAINMENT on Genuine Positive `5x + 1` Cycles!)**:
Proves our zero-constant theorem `twoVal ((q - 2^v) * x j + 1) ≤ v * k` is **LITERALLY UNIMPROVABLE**
by exhibiting TWO distinct genuine positive integral `5x + 1` cycles (`q = 5, v = 1, d = 3`) attaining
EXACT EQUALITY `twoVal (3 * x j + 1) = k`:
1. `x = 1` in `{1, 3}` (`k = 2`): `twoVal (3 * 1 + 1) = twoVal 4 = 2 == 1 * 2`!
2. `x = 13` in `{13, 33, 83}` (`k = 3`): `twoVal (3 * 13 + 1) = twoVal 40 = 3 == 1 * 3`!
Plus `{17, 43, 27}` (`k = 3`, `twoVal (3 * 17 + 1) = 2 ≤ 3`)! -/
theorem falsification_five_x_plus_one_double_exact_equality_sharpness :
    syracuseFiveIter 2 1 = 1 ∧
    twoVal ((5 - 2 ^ 1) * 1 + 1) = 1 * 2 ∧
    syracuseFiveIter 3 13 = 13 ∧
    twoVal ((5 - 2 ^ 1) * 13 + 1) = 1 * 3 ∧
    syracuseFiveIter 3 17 = 17 ∧
    twoVal ((5 - 2 ^ 1) * 17 + 1) = 2 ∧
    twoVal (3 + 1) = 2 ∧ twoVal (83 + 1) = 2 := by
  decide

/-- **Falsification 3 (Exact `RationalQMinusCycle` Certificates Across `q = 3, 5, 7`)**:
Certifies `-1`, `{-5, -7}`, `-19/11` for `3x + 1`, `-1/3` for `5x + 1`, and `-1/5, -1/3` for `7x + 1`! -/
theorem falsification_negative_rational_cycles_exact_certificates :
    RationalQMinusCycle 3 1 1 (fun _ => 1) (fun _ => 1) ∧
    RationalQMinusCycle 3 2 1 (fun i => if i % 2 = 0 then 5 else 7) (fun i => if i % 2 = 0 then 1 else 2) ∧
    RationalQMinusCycle 3 3 11 (fun i => match i % 3 with | 0 => 19 | 1 => 23 | _ => 29)
      (fun i => match i % 3 with | 0 => 1 | 1 => 1 | _ => 2) ∧
    RationalQMinusCycle 5 1 3 (fun _ => 1) (fun _ => 1) ∧
    RationalQMinusCycle 7 1 5 (fun _ => 1) (fun _ => 1) ∧
    RationalQMinusCycle 7 1 3 (fun _ => 1) (fun _ => 2) := by
  refine ⟨⟨fun _ _ => ⟨Nat.succ_pos 0, rfl⟩, rfl, fun _ _ => ⟨le_rfl, by dsimp only; omega, rfl⟩⟩,
    ⟨?_, by decide, ?_⟩, ⟨?_, by decide, ?_⟩,
    ⟨fun _ _ => ⟨Nat.succ_pos 0, rfl⟩, rfl, fun _ _ => ⟨le_rfl, by dsimp only; omega, rfl⟩⟩,
    ⟨fun _ _ => ⟨Nat.succ_pos 0, rfl⟩, rfl, fun _ _ => ⟨le_rfl, by dsimp only; omega, rfl⟩⟩,
    ⟨fun _ _ => ⟨Nat.succ_pos 0, rfl⟩, rfl, fun _ _ => ⟨by dsimp only; omega, by dsimp only; omega, rfl⟩⟩⟩
  · intro i hi; have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  · intro i hi; have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> decide
  · intro i hi; have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  · intro i hi; have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide

end TripleFalsificationAndSharpness

end UniversalNegativeRationalRepulsionAndDualQXTheory
end
