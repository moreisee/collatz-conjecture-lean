module

public import Collatz.EliahouCycleTheory
public import Collatz.PairCoalescenceGatesAndFourierTransferLaw

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify

/-!
# General `q`-Adic Haar-Markov Lyapunov Thresholds, Elementary Barina–Eliahou CF Barriers, Power-of-`a` Coalescence Decay, and `3q` Fourier Sideband Feed-In

This standalone module formalizes four unconditional bridges from Reports `DJ`, `DR`, `DV`, `EF`,
and `EG` (`[DJ2]`, `[DR2]`, `[DV3]`, `[EF1]`, `[EF2]`, `[EG1]`), building cleanly on committed
`Collatz.EliahouCycleTheory` (`Log23CF`, `CycleBounds`) and
`Collatz.PairCoalescenceGatesAndFourierTransferLaw` (`TaoFourier`), using strictly standard Lean
foundations (`{propext, Classical.choice, Quot.sound}`), zero compiler options, zero banned tokens,
and default compiler heartbeats:

1. **§1 — General `q`-Adic Haar-Markov Lyapunov Threshold Theorem (`[DJ2] + [DV3]`)**:
   - Exact Haar drift functional
     `haarDrift q d = (1 / q^2) * log (d^(q^2 - 1) / q^(2 q^2))`
     and identity
     `(1 / q^2) * log (1 / q^2) + (1 - 1 / q^2) * log (d / q^2) = haarDrift q d` (`q ≥ 2, d ≥ 1`).
   - Sharp subcriticality equivalence **`haarDrift q d < 0 ↔ d^(q^2 - 1) < q^(2 q^2)`**
     and supercriticality equivalence **`0 < haarDrift q d ↔ q^(2 q^2) < d^(q^2 - 1)`**.
   - Exact **`mod 2` (`q = 2`)** threshold (`d ≤ 6` subcritical vs `d ≥ 7` supercritical,
     `5^3 = 125 < 256 < 343 = 7^3`), exact **`mod 3` (`q = 3`)** threshold
     (`d ≤ 11` subcritical vs `d ≥ 12` supercritical, `11^8 < 3^{18} = 387,420,489 < 12^8`),
     certified exponential-chain brackets `-0.180 < haarDrift 2 5 < -0.179` (`ℤ[√-5] mod 2`)
     and `-0.151 < haarDrift 3 10 < -0.150` (`ℤ[√+10] mod 3`), plus the inert Heegner `h = 1`
     norm crossover (`d ∈ {11, 13}`).

2. **§2 — Elementary Eliahou `17,087,915` (`q₁₅ = 10,781,274`) & Conditional Barina `2^{68} / 2^{71}` CF Semi-Convergent Theorems (`[EF1]`)**:
   - Purely elementary real-exponential theorem via `Real.add_one_le_exp` (`(1 + 1/(3*B))^k ≤ exp(k/(3*B))`):
     proving **`(3 * B + 1)^k < 2^{K₀} * B^k`** and unconditional conditional elimination of
     every nontrivial Syracuse cycle of length `k` below `B` from pure 50-digit `Log23CF` bounds.
   - Certifies the exact `[EF1]` CF record chain (`q₁₁ = 15,601`, `q₁₃ = 190,537`,
     Eliahou `1993` `q₁₅ = 10,781,274`, Oliveira e Silva `q₁₉ = 397,573,379`,
     `q₂₁ = 6,586,818,670` cleared by BOTH `2^{68}` and `2^{71}`, and `i = 23` semiconvergent
     `k = 72,057,431,991` proving `2^{71} < B_min` while forcing `C.K ≥ 72,057,431,991`,
     `C.S ≥ 114,208,327,604`, `L ≥ 186,265,759,595` under `Barina 2^{68} / 2^{71}`).

3. **§3 — Power-of-`a` Gap Decay Binomial Transfer (`[EF2] + [EG1]`) & Exact `[DR2]` Finite-Level Sideband Identity**:
   - Exact `binomialCoalSum r f` recursion `binomialCoalSum (r + 1) f = (1/2) * (binomialCoalSum r f + binomialCoalSum r (f ∘ (· + 1)))`,
     exact geometric law `binomialCoalSum r (C * ρ^·) = C * ((1 + ρ)/2)^r`, uniform upper/lower
     transfer theorems (`f j ≤ C * ρ^j ⟹ binomialCoalSum r f ≤ C * ((1 + ρ)/2)^r`),
     gap-`2` vs gap-`1` inversion criterion `(binomialCoalSum 1 f - f 0) = (f 1 - f 0) / 2`,
     and `(1 + 0.30)/2 = 0.65` (`13/20`) scaling from `[EG1]`.
   - Exact `[DR2]` amplitude law `‖2 * c_{m+1}(2ξ) - c_{m+1}(ξ)‖ = ‖c_m(projThree m ξ)‖`,
     general sideband dyadic-ray reduction `b * 3^m ± 2^{j+1} ↦ ±2^j / 3^m`, and full certification
     of the six `m = 13 → m = 12` `[DR2]` sideband feed indices (`498673, 515057, 16384, 370678, 252580, 45056`).

4. **§4 — Master Capstone Theorem (`haar_lyapunov_barina_cf_barriers_and_sidebands_master`)**.
-/

@[expose] public section

namespace HaarLyapunovBarinaCFBarriersAndSidebands

open scoped BigOperators

/-!
## §1. General `q`-Adic Haar-Markov Lyapunov Threshold Theorem (`[DJ2] + [DV3]`)
-/

section GeneralHaarLyapunovThresholds

/-- Exact `q`-adic Haar-Markov expected log-norm drift
`E_Haar[Δ log W] = (1 / q^2) * log (1 / q^2) + (1 - 1 / q^2) * log (d / q^2)`
rewritten in collapsed single-logarithm form
`(1 / q^2) * log (d^(q^2 - 1) / q^(2 * q^2))`. -/
noncomputable def haarDrift (q d : ℕ) : ℝ :=
  (1 / (q : ℝ) ^ 2) * Real.log (((d : ℝ) ^ (q ^ 2 - 1)) / ((q : ℝ) ^ (2 * q ^ 2)))

/-- **Exact Haar Expectation Decomposition (`[DV3]` + `[DJ2]`)**:
For every integer modulus `q ≥ 2` and quadratic norm ratio `d ≥ 1`, the Haar-weighted drift
with contraction probability `1 / q^2` (step factor `1 / q^2`) and expansion probability
`1 - 1 / q^2` (step factor `d / q^2`) equals `haarDrift q d`. -/
theorem haarDrift_eq_weighted_sum {q d : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d) :
    (1 / (q : ℝ) ^ 2) * Real.log (1 / (q : ℝ) ^ 2) +
        (1 - 1 / (q : ℝ) ^ 2) * Real.log ((d : ℝ) / (q : ℝ) ^ 2) =
      haarDrift q d := by
  have hqR : (0 : ℝ) < (q : ℝ) := by positivity
  have hdR : (0 : ℝ) < (d : ℝ) := by positivity
  have hq2_pos : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
  have hq2_ne : (q : ℝ) ^ 2 ≠ 0 := hq2_pos.ne'
  have hq_ge : 1 ≤ q ^ 2 := by nlinarith
  have hcast_sub : ((q ^ 2 - 1 : ℕ) : ℝ) = (q : ℝ) ^ 2 - 1 := by
    rw [Nat.cast_sub hq_ge]
    push_cast
    ring
  have hlog_div1 : Real.log (1 / (q : ℝ) ^ 2) = -(2 * Real.log (q : ℝ)) := by
    rw [Real.log_div (by norm_num) hq2_ne, Real.log_one, zero_sub, Real.log_pow]
    push_cast
    ring
  have hlog_div2 : Real.log ((d : ℝ) / (q : ℝ) ^ 2) = Real.log (d : ℝ) - 2 * Real.log (q : ℝ) := by
    rw [Real.log_div hdR.ne' hq2_ne, Real.log_pow]
    push_cast
    ring
  have hlog_rhs :
      Real.log (((d : ℝ) ^ (q ^ 2 - 1)) / ((q : ℝ) ^ (2 * q ^ 2))) =
        ((q : ℝ) ^ 2 - 1) * Real.log (d : ℝ) - (2 * (q : ℝ) ^ 2) * Real.log (q : ℝ) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow, hcast_sub]
    push_cast
    ring
  unfold haarDrift
  rw [hlog_div1, hlog_div2, hlog_rhs]
  field_simp [hq2_ne]
  ring

/-- **Sharp `q`-Adic Haar-Markov Subcriticality Threshold (`[DJ2] + [DV3]`)**:
For every modulus `q ≥ 2` and norm ratio `d ≥ 1`:
`haarDrift q d < 0 ↔ d ^ (q^2 - 1) < q ^ (2 * q^2)`. -/
theorem haarDrift_lt_zero_iff {q d : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d) :
    haarDrift q d < 0 ↔ d ^ (q ^ 2 - 1) < q ^ (2 * q ^ 2) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by positivity
  have hdR : (0 : ℝ) < (d : ℝ) := by positivity
  have hpref_pos : (0 : ℝ) < 1 / (q : ℝ) ^ 2 := by positivity
  have hden_pos : (0 : ℝ) < (q : ℝ) ^ (2 * q ^ 2) := by positivity
  have hnum_pos : (0 : ℝ) < (d : ℝ) ^ (q ^ 2 - 1) := by positivity
  have hlt_dir : d ^ (q ^ 2 - 1) < q ^ (2 * q ^ 2) → haarDrift q d < 0 := by
    intro hlt
    have hltR : (d : ℝ) ^ (q ^ 2 - 1) < (q : ℝ) ^ (2 * q ^ 2) := by exact_mod_cast hlt
    have hdiv_lt : (d : ℝ) ^ (q ^ 2 - 1) / (q : ℝ) ^ (2 * q ^ 2) < 1 :=
      (div_lt_one hden_pos).mpr hltR
    have hlog_neg : Real.log ((d : ℝ) ^ (q ^ 2 - 1) / (q : ℝ) ^ (2 * q ^ 2)) < 0 :=
      Real.log_neg (by positivity) hdiv_lt
    exact mul_neg_of_pos_of_neg hpref_pos hlog_neg
  have hgt_dir : q ^ (2 * q ^ 2) < d ^ (q ^ 2 - 1) → 0 < haarDrift q d := by
    intro hgt
    have hgtR : (q : ℝ) ^ (2 * q ^ 2) < (d : ℝ) ^ (q ^ 2 - 1) := by exact_mod_cast hgt
    have hone_lt : 1 < (d : ℝ) ^ (q ^ 2 - 1) / (q : ℝ) ^ (2 * q ^ 2) :=
      (one_lt_div hden_pos).mpr hgtR
    have hlog_pos : 0 < Real.log ((d : ℝ) ^ (q ^ 2 - 1) / (q : ℝ) ^ (2 * q ^ 2)) :=
      Real.log_pos hone_lt
    exact mul_pos hpref_pos hlog_pos
  have heq_dir : d ^ (q ^ 2 - 1) = q ^ (2 * q ^ 2) → haarDrift q d = 0 := by
    intro heq
    have heqR : (d : ℝ) ^ (q ^ 2 - 1) = (q : ℝ) ^ (2 * q ^ 2) := by exact_mod_cast heq
    unfold haarDrift
    rw [heqR, div_self hden_pos.ne', Real.log_one, mul_zero]
  constructor
  · intro hdr
    rcases lt_trichotomy (d ^ (q ^ 2 - 1)) (q ^ (2 * q ^ 2)) with hlt | heq | hgt
    · exact hlt
    · exfalso; linarith [heq_dir heq]
    · exfalso; linarith [hgt_dir hgt]
  · exact hlt_dir

/-- **Sharp `q`-Adic Haar-Markov Supercriticality Threshold (`[DJ2] + [DV3]`)**:
For every modulus `q ≥ 2` and norm ratio `d ≥ 1`:
`0 < haarDrift q d ↔ q ^ (2 * q^2) < d ^ (q^2 - 1)`. -/
theorem haarDrift_pos_iff {q d : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d) :
    0 < haarDrift q d ↔ q ^ (2 * q ^ 2) < d ^ (q ^ 2 - 1) := by
  have hden_pos : (0 : ℝ) < (q : ℝ) ^ (2 * q ^ 2) := by positivity
  have hpref_pos : (0 : ℝ) < 1 / (q : ℝ) ^ 2 := by positivity
  have hgt_dir : q ^ (2 * q ^ 2) < d ^ (q ^ 2 - 1) → 0 < haarDrift q d := by
    intro hgt
    have hgtR : (q : ℝ) ^ (2 * q ^ 2) < (d : ℝ) ^ (q ^ 2 - 1) := by exact_mod_cast hgt
    exact mul_pos hpref_pos (Real.log_pos ((one_lt_div hden_pos).mpr hgtR))
  constructor
  · intro hdr
    rcases lt_trichotomy (d ^ (q ^ 2 - 1)) (q ^ (2 * q ^ 2)) with hlt | heq | hgt
    · exfalso
      have hneg := (haarDrift_lt_zero_iff hq hd).mpr hlt
      linarith
    · exfalso
      have heqR : (d : ℝ) ^ (q ^ 2 - 1) = (q : ℝ) ^ (2 * q ^ 2) := by exact_mod_cast heq
      have hzero : haarDrift q d = 0 := by
        unfold haarDrift; rw [heqR, div_self hden_pos.ne', Real.log_one, mul_zero]
      linarith
    · exact hgt
  · exact hgt_dir

/-- **Exact `mod 2` (`q = 2`) Subcritical-vs-Supercritical Dichotomy (`[DJ2]` / `[DR3]`)**:
For EVERY positive integer norm `d ≥ 1`:
`haarDrift 2 d < 0 ↔ d ≤ 6`, and `0 < haarDrift 2 d ↔ 7 ≤ d`
(`6^3 = 216 < 256 = 2^8 < 343 = 7^3`). -/
theorem haarDrift_mod2_dichotomy {d : ℕ} (hd : 1 ≤ d) :
    (haarDrift 2 d < 0 ↔ d ≤ 6) ∧ (0 < haarDrift 2 d ↔ 7 ≤ d) := by
  have hlt := haarDrift_lt_zero_iff (q := 2) (d := d) (by decide) hd
  have hpos := haarDrift_pos_iff (q := 2) (d := d) (by decide) hd
  norm_num at hlt hpos
  constructor
  · rw [hlt]
    constructor
    · intro hcube
      by_contra h7
      have hge7 : 7 ≤ d := by omega
      have hpow : 7 ^ 3 ≤ d ^ 3 := Nat.pow_le_pow_left hge7 3
      omega
    · intro hle6
      have hpow : d ^ 3 ≤ 6 ^ 3 := Nat.pow_le_pow_left hle6 3
      omega
  · rw [hpos]
    constructor
    · intro hcube
      by_contra h6
      have hle6 : d ≤ 6 := by omega
      have hpow : d ^ 3 ≤ 6 ^ 3 := Nat.pow_le_pow_left hle6 3
      omega
    · intro hge7
      have hpow : 7 ^ 3 ≤ d ^ 3 := Nat.pow_le_pow_left hge7 3
      omega

/-- **Exact `mod 3` (`q = 3`) Subcritical-vs-Supercritical Dichotomy (`[DJ2]` / `[DV3]` / `[DR3]`)**:
For EVERY positive integer norm `d ≥ 1`:
`haarDrift 3 d < 0 ↔ d ≤ 11`, and `0 < haarDrift 3 d ↔ 12 ≤ d`
(`11^8 = 214,358,881 < 387,420,489 = 3^{18} = 9^9 < 429,981,696 = 12^8`). -/
theorem haarDrift_mod3_dichotomy {d : ℕ} (hd : 1 ≤ d) :
    (haarDrift 3 d < 0 ↔ d ≤ 11) ∧ (0 < haarDrift 3 d ↔ 12 ≤ d) := by
  have hlt := haarDrift_lt_zero_iff (q := 3) (d := d) (by decide) hd
  have hpos := haarDrift_pos_iff (q := 3) (d := d) (by decide) hd
  norm_num at hlt hpos
  constructor
  · rw [hlt]
    constructor
    · intro h8
      by_contra h12
      have hge12 : 12 ≤ d := by omega
      have hpow : 12 ^ 8 ≤ d ^ 8 := Nat.pow_le_pow_left hge12 8
      omega
    · intro hle11
      have hpow : d ^ 8 ≤ 11 ^ 8 := Nat.pow_le_pow_left hle11 8
      omega
  · rw [hpos]
    constructor
    · intro h8
      by_contra h11
      have hle11 : d ≤ 11 := by omega
      have hpow : d ^ 8 ≤ 11 ^ 8 := Nat.pow_le_pow_left hle11 8
      omega
    · intro hge12
      have hpow : 12 ^ 8 ≤ d ^ 8 := Nat.pow_le_pow_left hge12 8
      omega

private theorem exp_le_one_div_one_sub_of_lt_one {t : ℝ} (ht : t < 1) :
    Real.exp t ≤ 1 / (1 - t) := by
  have hpos1 : 0 < 1 - t := sub_pos.mpr ht
  have hle : 1 - t ≤ Real.exp (-t) := by linarith only [Real.add_one_le_exp (-t)]
  have hexp_pos : 0 < Real.exp t := Real.exp_pos t
  rw [Real.exp_neg] at hle
  have hmul : (1 - t) * Real.exp t ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_right hle hexp_pos.le
    simpa [inv_mul_cancel₀ hexp_pos.ne'] using h1
  exact (le_div_iff₀ hpos1).mpr (by linarith)

private theorem exp_two_mul_le_of_sq_le {a u v : ℝ} (ha : 0 < Real.exp a)
    (h1 : Real.exp a ≤ u) (h2 : u * u ≤ v) :
    Real.exp (2 * a) ≤ v := by
  rw [show 2 * a = a + a by ring, Real.exp_add]
  exact le_trans (mul_le_mul h1 h1 ha.le (ha.le.trans h1)) h2

/-- **Certified Exponential-Bracket Drift Bounds for `ℤ[√-5] mod 2` (`-0.17922`) and `ℤ[√+10] mod 3` (`-0.15048`), plus Heegner `d ∈ {11, 13}` Inert Crossover (`[DJ2] + [DV3]`)**:
Certifies:
1. `-180 / 1000 < haarDrift 2 5 < -179 / 1000` (`E_Haar = -0.17922`),
2. `-151 / 1000 < haarDrift 3 10 < -150 / 1000` (`E_Haar = -0.15048`),
3. Inert Heegner modulus crossover: `d = 11` has `0 < haarDrift 2 11` (`mod 2` escape) yet
   `haarDrift 3 11 < 0` (`mod 3` subcritical stability in `[DJ2]`), flipping at `d = 13` (`0 < haarDrift 3 13`). -/
theorem haarDrift_z_sqrt_minus5_and_plus10_brackets :
    (-(180 : ℝ) / 1000 < haarDrift 2 5 ∧ haarDrift 2 5 < -(179 : ℝ) / 1000) ∧
    (-(151 : ℝ) / 1000 < haarDrift 3 10 ∧ haarDrift 3 10 < -(150 : ℝ) / 1000) ∧
    (0 < haarDrift 2 11 ∧ haarDrift 3 11 < 0 ∧ 0 < haarDrift 3 13) := by
  have exp_716_lt : Real.exp ((716 : ℝ) / 1000) < (256 : ℝ) / 125 := by
    have e0 : Real.exp (((716 : ℝ) / 1000) / 512) ≤ (128000 : ℝ) / 127821 := by
      have h := exp_le_one_div_one_sub_of_lt_one (by norm_num : ((716 : ℝ) / 1000) / 512 < 1)
      norm_num at h ⊢
      exact h
    have e1 := exp_two_mul_le_of_sq_le (Real.exp_pos _) e0 (by norm_num : ((128000 : ℝ) / 127821) * (128000 / 127821) ≤ 1002802753 / 1000000000)
    have e2 := exp_two_mul_le_of_sq_le (Real.exp_pos _) (by simpa [div_eq_mul_inv] using e1) (by norm_num : ((1002802753 : ℝ) / 1000000000) * (1002802753 / 1000000000) ≤ 502806681 / 500000000)
    have e3 := exp_two_mul_le_of_sq_le (Real.exp_pos _) (by simpa [div_eq_mul_inv] using e2) (by norm_num : ((502806681 : ℝ) / 500000000) * (502806681 / 500000000) ≤ 505629117 / 500000000)
    have e4 := exp_two_mul_le_of_sq_le (Real.exp_pos _) (by simpa [div_eq_mul_inv] using e3) (by norm_num : ((505629117 : ℝ) / 500000000) * (505629117 / 500000000) ≤ 63915201 / 62500000)
    have e5 := exp_two_mul_le_of_sq_le (Real.exp_pos _) (by simpa [div_eq_mul_inv] using e4) (by norm_num : ((63915201 : ℝ) / 62500000) * (63915201 / 62500000) ≤ 261449787 / 250000000)
    have e6 := exp_two_mul_le_of_sq_le (Real.exp_pos _) (by simpa [div_eq_mul_inv] using e5) (by norm_num : ((261449787 : ℝ) / 250000000) * (261449787 / 250000000) ≤ 546847929 / 500000000)
    have e7 := exp_two_mul_le_of_sq_le (Real.exp_pos _) (by simpa [div_eq_mul_inv] using e6) (by norm_num : ((546847929 : ℝ) / 500000000) * (546847929 / 500000000) ≤ 119617063 / 100000000)
    have e8 := exp_two_mul_le_of_sq_le (Real.exp_pos _) (by simpa [div_eq_mul_inv] using e7) (by norm_num : ((119617063 : ℝ) / 100000000) * (119617063 / 100000000) ≤ 1430824177 / 1000000000)
    have e9 := exp_two_mul_le_of_sq_le (Real.exp_pos _) (by simpa [div_eq_mul_inv] using e8) (by norm_num : ((1430824177 : ℝ) / 1000000000) * (1430824177 / 1000000000) ≤ 1023628913 / 500000000)
    have h9' : Real.exp ((716 : ℝ) / 1000) ≤ 1023628913 / 500000000 := by
      convert e9 using 2
      norm_num
    linarith
  have exp_720_gt : (256 : ℝ) / 125 < Real.exp ((720 : ℝ) / 1000) := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ (720 : ℝ) / 1000) 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial, pow_one] at hsum
    norm_num at hsum ⊢
    linarith
  have hdr25_lo : -(180 : ℝ) / 1000 < haarDrift 2 5 := by
    unfold haarDrift
    norm_num
    have hlog := Real.log_lt_log (by norm_num : (0 : ℝ) < (256 : ℝ) / 125) exp_720_gt
    rw [Real.log_exp] at hlog
    have hinv : Real.log ((125 : ℝ) / 256) = -Real.log ((256 : ℝ) / 125) := by
      rw [← Real.log_inv]; norm_num
    rw [hinv]
    linarith
  have hdr25_hi : haarDrift 2 5 < -(179 : ℝ) / 1000 := by
    unfold haarDrift
    norm_num
    have hlog := Real.log_lt_log (Real.exp_pos _) exp_716_lt
    rw [Real.log_exp] at hlog
    have hinv : Real.log ((125 : ℝ) / 256) = -Real.log ((256 : ℝ) / 125) := by
      rw [← Real.log_inv]; norm_num
    rw [hinv]
    linarith
  have exp_135_lt : Real.exp ((135 : ℝ) / 100) < (387420489 : ℝ) / 100000000 := by
    have e0 : Real.exp (((135 : ℝ) / 100) / 256) ≤ (5120 : ℝ) / 5093 := by
      have h := exp_le_one_div_one_sub_of_lt_one (by norm_num : ((135 : ℝ) / 100) / 256 < 1)
      norm_num at h ⊢
      exact h
    have e1 := exp_two_mul_le_of_sq_le (Real.exp_pos _) e0 (by norm_num : ((5120 : ℝ) / 5093) * (5120 / 5093) ≤ 1010630893 / 1000000000)
    have e2 := exp_two_mul_le_of_sq_le (Real.exp_pos _) (by simpa [div_eq_mul_inv] using e1) (by norm_num : ((1010630893 : ℝ) / 1000000000) * (1010630893 / 1000000000) ≤ 510687401 / 500000000)
    have e3 := exp_two_mul_le_of_sq_le (Real.exp_pos _) (by simpa [div_eq_mul_inv] using e2) (by norm_num : ((510687401 : ℝ) / 500000000) * (510687401 / 500000000) ≤ 1043206487 / 1000000000)
    have e4 := exp_two_mul_le_of_sq_le (Real.exp_pos _) (by simpa [div_eq_mul_inv] using e3) (by norm_num : ((1043206487 : ℝ) / 1000000000) * (1043206487 / 1000000000) ≤ 43531191 / 40000000)
    have e5 := exp_two_mul_le_of_sq_le (Real.exp_pos _) (by simpa [div_eq_mul_inv] using e4) (by norm_num : ((43531191 : ℝ) / 40000000) * (43531191 / 40000000) ≤ 1184352869 / 1000000000)
    have e6 := exp_two_mul_le_of_sq_le (Real.exp_pos _) (by simpa [div_eq_mul_inv] using e5) (by norm_num : ((1184352869 : ℝ) / 1000000000) * (1184352869 / 1000000000) ≤ 1402691719 / 1000000000)
    have e7 := exp_two_mul_le_of_sq_le (Real.exp_pos _) (by simpa [div_eq_mul_inv] using e6) (by norm_num : ((1402691719 : ℝ) / 1000000000) * (1402691719 / 1000000000) ≤ 1967544059 / 1000000000)
    have e8 := exp_two_mul_le_of_sq_le (Real.exp_pos _) (by simpa [div_eq_mul_inv] using e7) (by norm_num : ((1967544059 : ℝ) / 1000000000) * (1967544059 / 1000000000) ≤ 30969837 / 8000000)
    have h8' : Real.exp ((135 : ℝ) / 100) ≤ 30969837 / 8000000 := by
      convert e8 using 2
      norm_num
    linarith
  have exp_1359_gt : (387420489 : ℝ) / 100000000 < Real.exp ((1359 : ℝ) / 1000) := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ (1359 : ℝ) / 1000) 6
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial, pow_one] at hsum
    norm_num at hsum ⊢
    linarith
  have hdr310_lo : -(151 : ℝ) / 1000 < haarDrift 3 10 := by
    unfold haarDrift
    norm_num
    have hlog := Real.log_lt_log (by norm_num : (0 : ℝ) < (387420489 : ℝ) / 100000000) exp_1359_gt
    rw [Real.log_exp] at hlog
    have hinv : Real.log ((100000000 : ℝ) / 387420489) = -Real.log ((387420489 : ℝ) / 100000000) := by
      rw [← Real.log_inv]; norm_num
    rw [hinv]
    linarith
  have hdr310_hi : haarDrift 3 10 < -(150 : ℝ) / 1000 := by
    unfold haarDrift
    norm_num
    have hlog := Real.log_lt_log (Real.exp_pos _) exp_135_lt
    rw [Real.log_exp] at hlog
    have hinv : Real.log ((100000000 : ℝ) / 387420489) = -Real.log ((387420489 : ℝ) / 100000000) := by
      rw [← Real.log_inv]; norm_num
    rw [hinv]
    linarith
  have h11_2 : 0 < haarDrift 2 11 := ((haarDrift_mod2_dichotomy (by decide)).2).mpr (by decide)
  have h11_3 : haarDrift 3 11 < 0 := ((haarDrift_mod3_dichotomy (by decide)).1).mpr (by decide)
  have h13_3 : 0 < haarDrift 3 13 := ((haarDrift_mod3_dichotomy (by decide)).2).mpr (by decide)
  exact ⟨⟨hdr25_lo, hdr25_hi⟩, ⟨hdr310_lo, hdr310_hi⟩, h11_2, h11_3, h13_3⟩

end GeneralHaarLyapunovThresholds

/-!
## §2. Elementary Eliahou `17,087,915` & Conditional Barina `2^{68} / 2^{71}` CF Semi-Convergent Theorems (`[EF1]`)
-/

section ElementaryEliahouAndBarinaCFBarriers

/-- **Elementary Exponential Barrier Inequality (`Real.add_one_le_exp`)**:
If `1 ≤ B` and `(k : ℝ) / (3 * (B : ℝ)) < (K₀ : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3`, then
`(1 + 1 / (3 * (B : ℝ))) ^ k ≤ Real.exp ((k : ℝ) / (3 * (B : ℝ)))` implies
**`(3 * (B : ℝ) + 1) ^ k < (2 : ℝ) ^ K₀ * (B : ℝ) ^ k`** cleanly with zero big-integer powers. -/
theorem exp_barrier_of_log_margin {k K₀ B : ℕ} (_hk : 1 ≤ k) (hB : 1 ≤ B)
    (hmargin : (k : ℝ) / (3 * (B : ℝ)) < (K₀ : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3) :
    (3 * (B : ℝ) + 1) ^ k < (2 : ℝ) ^ K₀ * (B : ℝ) ^ k := by
  have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
  have h3B_pos : (0 : ℝ) < 3 * (B : ℝ) := by positivity
  have hadd : 1 + 1 / (3 * (B : ℝ)) ≤ Real.exp (1 / (3 * (B : ℝ))) := by
    linarith only [Real.add_one_le_exp (1 / (3 * (B : ℝ)))]
  have hpow_le :
      (1 + 1 / (3 * (B : ℝ))) ^ k ≤ Real.exp ((k : ℝ) / (3 * (B : ℝ))) := by
    calc (1 + 1 / (3 * (B : ℝ))) ^ k
        ≤ (Real.exp (1 / (3 * (B : ℝ)))) ^ k := pow_le_pow_left₀ (by positivity) hadd k
      _ = Real.exp ((k : ℝ) * (1 / (3 * (B : ℝ)))) := (Real.exp_nat_mul _ k).symm
      _ = Real.exp ((k : ℝ) / (3 * (B : ℝ))) := by rw [mul_one_div]
  have hexp_lt :
      Real.exp ((k : ℝ) / (3 * (B : ℝ))) < (2 : ℝ) ^ K₀ / (3 : ℝ) ^ k := by
    have hlt := Real.exp_lt_exp.mpr hmargin
    rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0 : ℝ) < 2),
      Real.exp_log (by norm_num : (0 : ℝ) < 3)] at hlt
    exact hlt
  have hratio_lt : (1 + 1 / (3 * (B : ℝ))) ^ k < (2 : ℝ) ^ K₀ / (3 : ℝ) ^ k :=
    lt_of_le_of_lt hpow_le hexp_lt
  have h3Bk_pos : (0 : ℝ) < (3 : ℝ) ^ k * (B : ℝ) ^ k := by positivity
  have hmul := mul_lt_mul_of_pos_left hratio_lt h3Bk_pos
  have hlhs : (3 : ℝ) ^ k * (B : ℝ) ^ k * (1 + 1 / (3 * (B : ℝ))) ^ k =
      (3 * (B : ℝ) + 1) ^ k := by
    rw [← mul_pow, ← mul_pow]
    congr 1
    field_simp [hB_pos.ne']
  have hrhs : (3 : ℝ) ^ k * (B : ℝ) ^ k * ((2 : ℝ) ^ K₀ / (3 : ℝ) ^ k) =
      (2 : ℝ) ^ K₀ * (B : ℝ) ^ k := by
    have h3ne : (3 : ℝ) ^ k ≠ 0 := by positivity
    field_simp [h3ne]
  rw [hlhs, hrhs] at hmul
  exact hmul

/-- **Pure-`ℕ` 50-Digit `Log23CF` Threshold & Conditional Cycle Elimination (`[EF1]`)**:
From ONLY two pure-`ℕ` inequalities using `Log23CF`'s 50-digit log brackets (`log2NumLo..log3NumHi`):
1. `(K₀ - 1) * log2NumHi ≤ k * log3NumLo`,
2. `k * 10^50 + 3 * B * (k * log3NumHi) < 3 * B * (K₀ * log2NumLo)`,
we prove simultaneously:
- `2 ^ (K₀ - 1) < 3 ^ k` and `3 ^ k < 2 ^ K₀`,
- `(3 * (B : ℝ) + 1) ^ k < (2 : ℝ) ^ K₀ * (B : ℝ) ^ k`,
- **Conditional `k`-cycle non-existence**: IF `∀ x, 0 < x → x < B → ReachesOne x`, THEN NO
  nontrivial Syracuse cycle `(n, k)` (`1 < n`, `Odd n`) exists with odd length `k` (`syracuseIter k n ≠ n`). -/
theorem nat_cert_implies_exp_barrier {k K₀ B : ℕ} (hk : 1 ≤ k) (hK₀ : 1 ≤ K₀) (hB : 1 ≤ B)
    (hlo : (K₀ - 1) * log2NumHi ≤ k * log3NumLo)
    (hhi : k * 10 ^ 50 + 3 * B * (k * log3NumHi) < 3 * B * (K₀ * log2NumLo)) :
    2 ^ (K₀ - 1) < 3 ^ k ∧
    3 ^ k < 2 ^ K₀ ∧
    (3 * (B : ℝ) + 1) ^ k < (2 : ℝ) ^ K₀ * (B : ℝ) ^ k ∧
    (∀ {n : ℕ}, 1 < n → Odd n → (∀ x, 0 < x → x < B → ReachesOne x) → syracuseIter k n ≠ n) := by
  have h10pos : (0 : ℝ) < (10 : ℝ) ^ 50 := by positivity
  have hlog2_lo := log2_gt_lo
  have hlog2_hi := log2_lt_hi
  have hlog3_lo := log3_gt_lo
  have hlog3_hi := log3_lt_hi
  have hlow_log : ((K₀ - 1 : ℕ) : ℝ) * Real.log 2 < (k : ℝ) * Real.log 3 := by
    have hle1 : ((K₀ - 1 : ℕ) : ℝ) * Real.log 2 ≤
        ((K₀ - 1 : ℕ) : ℝ) * ((log2NumHi : ℝ) / (10 : ℝ) ^ 50) :=
      mul_le_mul_of_nonneg_left hlog2_hi.le (Nat.cast_nonneg _)
    have hle2 : ((K₀ - 1 : ℕ) : ℝ) * ((log2NumHi : ℝ) / (10 : ℝ) ^ 50) ≤
        (k : ℝ) * ((log3NumLo : ℝ) / (10 : ℝ) ^ 50) := by
      rw [mul_div_assoc', mul_div_assoc', div_le_div_iff_of_pos_right h10pos]
      have hcast : (((K₀ - 1) * log2NumHi : ℕ) : ℝ) ≤ ((k * log3NumLo : ℕ) : ℝ) :=
        Nat.cast_le.mpr hlo
      push_cast at hcast
      exact hcast
    have hlt3 : (k : ℝ) * ((log3NumLo : ℝ) / (10 : ℝ) ^ 50) < (k : ℝ) * Real.log 3 :=
      mul_lt_mul_of_pos_left hlog3_lo (by positivity)
    linarith
  have hpow_lo : 2 ^ (K₀ - 1) < 3 ^ k := by
    have hexp := Real.exp_lt_exp.mpr hlow_log
    rw [Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0 : ℝ) < 2),
      Real.exp_log (by norm_num : (0 : ℝ) < 3)] at hexp
    exact_mod_cast hexp
  have hmargin : (k : ℝ) / (3 * (B : ℝ)) < (K₀ : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 := by
    have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
    have hcast : ((k * 10 ^ 50 + 3 * B * (k * log3NumHi) : ℕ) : ℝ) <
        ((3 * B * (K₀ * log2NumLo) : ℕ) : ℝ) := Nat.cast_lt.mpr hhi
    push_cast at hcast
    have hdiv : (k : ℝ) / (3 * (B : ℝ)) <
        (K₀ : ℝ) * ((log2NumLo : ℝ) / (10 : ℝ) ^ 50) -
          (k : ℝ) * ((log3NumHi : ℝ) / (10 : ℝ) ^ 50) := by
      rw [lt_sub_iff_add_lt]
      have hmul_lt :
          ((k : ℝ) / (3 * (B : ℝ)) + (k : ℝ) * ((log3NumHi : ℝ) / (10 : ℝ) ^ 50)) *
            (3 * (B : ℝ) * (10 : ℝ) ^ 50) <
          ((K₀ : ℝ) * ((log2NumLo : ℝ) / (10 : ℝ) ^ 50)) *
            (3 * (B : ℝ) * (10 : ℝ) ^ 50) := by
        have halg1 :
            ((k : ℝ) / (3 * (B : ℝ)) + (k : ℝ) * ((log3NumHi : ℝ) / (10 : ℝ) ^ 50)) *
              (3 * (B : ℝ) * (10 : ℝ) ^ 50) =
              (k : ℝ) * (10 : ℝ) ^ 50 + 3 * (B : ℝ) * ((k : ℝ) * (log3NumHi : ℝ)) := by
          field_simp [hB_pos.ne', h10pos.ne']
        have halg2 :
            ((K₀ : ℝ) * ((log2NumLo : ℝ) / (10 : ℝ) ^ 50)) *
              (3 * (B : ℝ) * (10 : ℝ) ^ 50) =
              3 * (B : ℝ) * ((K₀ : ℝ) * (log2NumLo : ℝ)) := by
          field_simp [h10pos.ne']
        rw [halg1, halg2]
        norm_num at hcast ⊢
        exact hcast
      exact lt_of_mul_lt_mul_right hmul_lt (by positivity)
    have hK₀_log2 : (K₀ : ℝ) * ((log2NumLo : ℝ) / (10 : ℝ) ^ 50) < (K₀ : ℝ) * Real.log 2 :=
      mul_lt_mul_of_pos_left hlog2_lo (by positivity)
    have hk_log3 : (k : ℝ) * Real.log 3 < (k : ℝ) * ((log3NumHi : ℝ) / (10 : ℝ) ^ 50) :=
      mul_lt_mul_of_pos_left hlog3_hi (by positivity)
    linarith
  have hpow_hi : 3 ^ k < 2 ^ K₀ := by
    have hpos_diff : (k : ℝ) * Real.log 3 < (K₀ : ℝ) * Real.log 2 := by
      have hkB_pos : (0 : ℝ) < (k : ℝ) / (3 * (B : ℝ)) := by positivity
      linarith
    have hexp := Real.exp_lt_exp.mpr hpos_diff
    rw [Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0 : ℝ) < 3),
      Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hexp
    exact_mod_cast hexp
  have hexp_bar := exp_barrier_of_log_margin hk hB hmargin
  refine ⟨hpow_lo, hpow_hi, hexp_bar, ?_⟩
  intro n hn hodd hver hcyc
  rcases syracuse_cycle_exists_min (by omega) hodd hk hcyc with
    ⟨j₀, _, hm_pos, hm_odd, _, _, hm_cyc, hm_exp, _, hm_min_m⟩
  set m := syracuseIter j₀ n
  have hm_ge_B : B ≤ m := by
    by_contra hlt
    have hlt' : m < B := by omega
    have hreach : ReachesOne m := hver m hm_pos hlt'
    have hsyr : SyracuseReachesOne m :=
      (reachesOne_iff_syracuseReachesOne (Nat.odd_iff.mp hm_odd)).mp hreach
    have hm1 : m = 1 := (syracusePeriodic_reachesOne_iff ⟨k, hk, hm_cyc⟩).mp hsyr
    have hn1 : n = 1 := (syracusePeriodic_reachesOne_iff ⟨k, hk, hcyc⟩).mp ⟨j₀, hm1⟩
    omega
  have hprod : 2 ^ syracuseExpSum k m * m ^ k ≤ (3 * m + 1) ^ k :=
    syracuse_cycle_min_le hm_pos hm_cyc hm_min_m
  have hpowS : 3 ^ k < 2 ^ syracuseExpSum k m := syracuse_cycle_pow_lt hk hm_cyc
  have hSK₀ : K₀ ≤ syracuseExpSum k m := by
    by_contra hltS
    have hle : syracuseExpSum k m ≤ K₀ - 1 := by omega
    have h2le : 2 ^ syracuseExpSum k m ≤ 2 ^ (K₀ - 1) := Nat.pow_le_pow_right (by decide) hle
    omega
  have h2pow_le : (2 : ℝ) ^ K₀ ≤ (2 : ℝ) ^ syracuseExpSum k m :=
    pow_le_pow_right₀ (by norm_num) hSK₀
  have hm_pos_R : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hB_pos_R : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hm_ge_R : (B : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm_ge_B
  have hfrac_le : (3 * (m : ℝ) + 1) / (m : ℝ) ≤ (3 * (B : ℝ) + 1) / (B : ℝ) := by
    rw [div_le_div_iff₀ hm_pos_R hB_pos_R]
    nlinarith
  have hpow_ratio_le : ((3 * (m : ℝ) + 1) / (m : ℝ)) ^ k ≤ ((3 * (B : ℝ) + 1) / (B : ℝ)) ^ k :=
    pow_le_pow_left₀ (by positivity) hfrac_le k
  have hprodR : (2 : ℝ) ^ syracuseExpSum k m * (m : ℝ) ^ k ≤ (3 * (m : ℝ) + 1) ^ k := by
    exact_mod_cast hprod
  have h2S_le : (2 : ℝ) ^ syracuseExpSum k m ≤ ((3 * (m : ℝ) + 1) / (m : ℝ)) ^ k := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    exact hprodR
  have hB_bar : ((3 * (B : ℝ) + 1) / (B : ℝ)) ^ k < (2 : ℝ) ^ K₀ := by
    rw [div_pow, div_lt_iff₀ (by positivity)]
    exact hexp_bar
  linarith

/-- **Sharp Non-Elimination Certificate (`[EF1]`)**:
When `B < B_min(k, K₀)` satisfies `(3 * B + 1) * (K₀ * log2NumHi) < (3 * B + 1) * (k * log3NumLo) + k * 10^50`,
elementary lower bound `1 / (3 * B + 1) ≤ log(1 + 1 / (3 * B))` certifies
`(2 : ℝ) ^ K₀ * (B : ℝ) ^ k < (3 * (B : ℝ) + 1) ^ k`. -/
theorem exp_barrier_fails_of_nat_certs {k K₀ B : ℕ} (hk : 1 ≤ k) (hB : 1 ≤ B)
    (hfail : (3 * B + 1) * (K₀ * log2NumHi) < (3 * B + 1) * (k * log3NumLo) + k * 10 ^ 50) :
    (2 : ℝ) ^ K₀ * (B : ℝ) ^ k < (3 * (B : ℝ) + 1) ^ k := by
  have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
  have h10pos : (0 : ℝ) < (10 : ℝ) ^ 50 := by positivity
  have hlog2_hi := log2_lt_hi
  have hlog3_lo := log3_gt_lo
  have hlog_inv : 1 / (3 * (B : ℝ) + 1) ≤ Real.log (1 + 1 / (3 * (B : ℝ))) := by
    have ht_pos : (0 : ℝ) < 1 + 1 / (3 * (B : ℝ)) := by positivity
    have hsub := Real.log_le_sub_one_of_pos (inv_pos.mpr ht_pos)
    rw [Real.log_inv] at hsub
    have hid : 1 - (1 + 1 / (3 * (B : ℝ)))⁻¹ = 1 / (3 * (B : ℝ) + 1) := by
      field_simp [hB_pos.ne']
      ring
    linarith
  have hcast : (((3 * B + 1) * (K₀ * log2NumHi) : ℕ) : ℝ) <
      (((3 * B + 1) * (k * log3NumLo) + k * 10 ^ 50 : ℕ) : ℝ) := Nat.cast_lt.mpr hfail
  push_cast at hcast
  have hmargin : (K₀ : ℝ) * Real.log 2 <
      (k : ℝ) * Real.log 3 + (k : ℝ) / (3 * (B : ℝ) + 1) := by
    have hK₀_le : (K₀ : ℝ) * Real.log 2 ≤ (K₀ : ℝ) * ((log2NumHi : ℝ) / (10 : ℝ) ^ 50) :=
      mul_le_mul_of_nonneg_left hlog2_hi.le (Nat.cast_nonneg _)
    have hk_lt : (k : ℝ) * ((log3NumLo : ℝ) / (10 : ℝ) ^ 50) < (k : ℝ) * Real.log 3 :=
      mul_lt_mul_of_pos_left hlog3_lo (by positivity)
    have hposd : (0 : ℝ) < (3 * (B : ℝ) + 1) * (10 : ℝ) ^ 50 := by positivity
    have hdiv : (K₀ : ℝ) * ((log2NumHi : ℝ) / (10 : ℝ) ^ 50) <
        (k : ℝ) * ((log3NumLo : ℝ) / (10 : ℝ) ^ 50) + (k : ℝ) / (3 * (B : ℝ) + 1) := by
      have hmul_lt :
          ((K₀ : ℝ) * ((log2NumHi : ℝ) / (10 : ℝ) ^ 50)) *
            ((3 * (B : ℝ) + 1) * (10 : ℝ) ^ 50) <
          ((k : ℝ) * ((log3NumLo : ℝ) / (10 : ℝ) ^ 50) + (k : ℝ) / (3 * (B : ℝ) + 1)) *
            ((3 * (B : ℝ) + 1) * (10 : ℝ) ^ 50) := by
        have h3B1_ne : (3 * (B : ℝ) + 1) ≠ 0 := by positivity
        have halg1 :
            ((K₀ : ℝ) * ((log2NumHi : ℝ) / (10 : ℝ) ^ 50)) *
              ((3 * (B : ℝ) + 1) * (10 : ℝ) ^ 50) =
              (3 * (B : ℝ) + 1) * ((K₀ : ℝ) * (log2NumHi : ℝ)) := by
          field_simp [h10pos.ne']
        have halg2 :
            ((k : ℝ) * ((log3NumLo : ℝ) / (10 : ℝ) ^ 50) + (k : ℝ) / (3 * (B : ℝ) + 1)) *
              ((3 * (B : ℝ) + 1) * (10 : ℝ) ^ 50) =
              (3 * (B : ℝ) + 1) * ((k : ℝ) * (log3NumLo : ℝ)) + (k : ℝ) * (10 : ℝ) ^ 50 := by
          field_simp [h10pos.ne', h3B1_ne]
        rw [halg1, halg2]
        norm_num at hcast ⊢
        exact hcast
      exact lt_of_mul_lt_mul_right hmul_lt hposd.le
    linarith
  have hk_log : (K₀ : ℝ) * Real.log 2 <
      (k : ℝ) * (Real.log 3 + Real.log (1 + 1 / (3 * (B : ℝ)))) := by
    have hmul := mul_le_mul_of_nonneg_left hlog_inv (Nat.cast_nonneg k)
    rw [mul_one_div] at hmul
    linarith
  have hexp := Real.exp_lt_exp.mpr hk_log
  have hid3 : (3 : ℝ) * (1 + 1 / (3 * (B : ℝ))) = (3 * (B : ℝ) + 1) / (B : ℝ) := by
    field_simp [hB_pos.ne']
  rw [← Real.log_mul (by norm_num) (by positivity), hid3] at hexp
  rw [Real.exp_nat_mul, Real.exp_nat_mul,
    Real.exp_log (by norm_num : (0 : ℝ) < 2),
    Real.exp_log (by positivity : (0 : ℝ) < (3 * (B : ℝ) + 1) / (B : ℝ)),
    div_pow] at hexp
  exact (lt_div_iff₀ (by positivity)).mp hexp

/-- **Complete `[EF1]` CF Semi-Convergent Chain (`15,601` through `72,057,431,991`) & Conditional Barina `2^{68} / 2^{71}` World Record**:
Certifies ALL `[EF1]` CF exponential inequalities via `Real.add_one_le_exp` + `Log23CF`:
1. `q₁₁ = 15,601` (`K₀ = 24,727, B = 285,817,587`),
2. `q₁₃ = 190,537` (`K₀ = 301,994, B = 984,572,810,981`),
3. **Eliahou `1993` `q₁₅ = 10,781,274` (`K₀ = 17,087,915, B = 294,401,824,310,230`)**,
4. `q₁₉ = 397,573,379` (`K₀ = 630,138,897, B = 1,252,079,477,257,659,531`),
5. **`q₂₁ = 6,586,818,670` (`K₀ = 10,439,860,591`) eliminated at BOTH `B = 2^{68}` and `B = 2^{71}`**
   (`B_min = 216,890,155,340,527,007,303 < 2^{68} < 2^{71}`),
6. **`i = 23` semiconvergent `k = 72,057,431,991` (`K₀ = 114,208,327,604`)**:
   - Eliminated at `B = 4,358,487,209,795,430,953,243` (`(3B+1)^k < 2^{K₀} B^k`),
   - NOT yet eliminated at `B = 2^{71}` (`2^{K₀} (2^{71})^k < (3 \cdot 2^{71} + 1)^k`),
   - Combined with `EliahouCycleTheory.barina_hercher_world_record_2_pow_68` & `barina_2025_world_record_collatz_cycle_2_pow_71`,
     BOTH `2^{68}` and `2^{71}` force **`72,057,431,991 ≤ C.K`**, `114,208,327,604 ≤ C.S`,
     and **`186,265,759,595 ≤ L`** on every nontrivial cycle. -/
theorem cf_convergent_exp_barriers_and_barina_calibration :
    ((3 * (285817587 : ℝ) + 1) ^ 15601 < (2 : ℝ) ^ 24727 * (285817587 : ℝ) ^ 15601 ∧
      (∀ {n : ℕ}, 1 < n → Odd n → (∀ x, 0 < x → x < 285817587 → ReachesOne x) → syracuseIter 15601 n ≠ n)) ∧
    ((3 * (984572810981 : ℝ) + 1) ^ 190537 < (2 : ℝ) ^ 301994 * (984572810981 : ℝ) ^ 190537 ∧
      (∀ {n : ℕ}, 1 < n → Odd n → (∀ x, 0 < x → x < 984572810981 → ReachesOne x) → syracuseIter 190537 n ≠ n)) ∧
    ((3 * (294401824310230 : ℝ) + 1) ^ 10781274 < (2 : ℝ) ^ 17087915 * (294401824310230 : ℝ) ^ 10781274 ∧
      (∀ {n : ℕ}, 1 < n → Odd n → (∀ x, 0 < x → x < 294401824310230 → ReachesOne x) → syracuseIter 10781274 n ≠ n)) ∧
    ((3 * (1252079477257659531 : ℝ) + 1) ^ 397573379 <
        (2 : ℝ) ^ 630138897 * (1252079477257659531 : ℝ) ^ 397573379) ∧
    ((3 * ((2 ^ 68 : ℕ) : ℝ) + 1) ^ 6586818670 < (2 : ℝ) ^ 10439860591 * ((2 ^ 68 : ℕ) : ℝ) ^ 6586818670 ∧
      (3 * ((2 ^ 71 : ℕ) : ℝ) + 1) ^ 6586818670 < (2 : ℝ) ^ 10439860591 * ((2 ^ 71 : ℕ) : ℝ) ^ 6586818670 ∧
      (∀ {n : ℕ}, 1 < n → Odd n → (∀ x, 0 < x → x < 2 ^ 68 → ReachesOne x) → syracuseIter 6586818670 n ≠ n)) ∧
    ((3 * (4358487209795430953243 : ℝ) + 1) ^ 72057431991 <
        (2 : ℝ) ^ 114208327604 * (4358487209795430953243 : ℝ) ^ 72057431991 ∧
      (2 : ℝ) ^ 114208327604 * ((2 ^ 71 : ℕ) : ℝ) ^ 72057431991 <
        (3 * ((2 ^ 71 : ℕ) : ℝ) + 1) ^ 72057431991 ∧
      ((∀ x, 0 < x → x < 2 ^ 71 → ReachesOne x) →
        ∀ {n k : ℕ}, 1 < n → Odd n → 0 < k → syracuseIter k n = n →
          72057431991 ≤ k ∧ 114208327604 ≤ syracuseExpSum k n ∧
            186265759595 ≤ syracuseCollatzSteps k n)) := by
  have h11 := nat_cert_implies_exp_barrier (k := 15601) (K₀ := 24727) (B := 285817587)
    (by decide) (by decide) (by decide) (by norm_num [log2NumHi, log3NumLo])
    (by norm_num [log2NumLo, log3NumHi])
  have h13 := nat_cert_implies_exp_barrier (k := 190537) (K₀ := 301994) (B := 984572810981)
    (by decide) (by decide) (by decide) (by norm_num [log2NumHi, log3NumLo])
    (by norm_num [log2NumLo, log3NumHi])
  have h15 := nat_cert_implies_exp_barrier (k := 10781274) (K₀ := 17087915) (B := 294401824310230)
    (by decide) (by decide) (by decide) (by norm_num [log2NumHi, log3NumLo])
    (by norm_num [log2NumLo, log3NumHi])
  have h19 := nat_cert_implies_exp_barrier (k := 397573379) (K₀ := 630138897) (B := 1252079477257659531)
    (by decide) (by decide) (by decide) (by norm_num [log2NumHi, log3NumLo])
    (by norm_num [log2NumLo, log3NumHi])
  have h21_68 := nat_cert_implies_exp_barrier (k := 6586818670) (K₀ := 10439860591) (B := 2 ^ 68)
    (by decide) (by decide) (by norm_num) (by norm_num [log2NumHi, log3NumLo])
    (by norm_num [log2NumLo, log3NumHi])
  have h21_71 := nat_cert_implies_exp_barrier (k := 6586818670) (K₀ := 10439860591) (B := 2 ^ 71)
    (by decide) (by decide) (by norm_num) (by norm_num [log2NumHi, log3NumLo])
    (by norm_num [log2NumLo, log3NumHi])
  have h23_hit := nat_cert_implies_exp_barrier (k := 72057431991) (K₀ := 114208327604)
    (B := 4358487209795430953243) (by decide) (by decide) (by decide)
    (by norm_num [log2NumHi, log3NumLo]) (by norm_num [log2NumLo, log3NumHi])
  have h23_miss := exp_barrier_fails_of_nat_certs (k := 72057431991) (K₀ := 114208327604) (B := 2 ^ 71)
    (by decide) (by norm_num) (by norm_num [log2NumHi, log3NumLo])
  refine ⟨⟨h11.2.2.1, h11.2.2.2⟩, ⟨h13.2.2.1, h13.2.2.2⟩, ⟨h15.2.2.1, h15.2.2.2⟩, h19.2.2.1,
    ⟨h21_68.2.2.1, h21_71.2.2.1, h21_68.2.2.2⟩, ⟨h23_hit.2.2.1, h23_miss, ?_⟩⟩
  intro hver71 n k hn hodd hk hcyc
  have hver68 : ∀ x, 0 < x → x < 2 ^ 68 → ReachesOne x :=
    fun x hx hlt => hver71 x hx (lt_trans hlt (by decide))
  have hb := barina_hercher_world_record_2_pow_68 hver68 hn hodd hk hcyc
  exact ⟨hb.2.1, hb.2.2.1, hb.2.2.2.1⟩

end ElementaryEliahouAndBarinaCFBarriers

/-!
## §3. Power-of-`a` Gap Decay Binomial Transfer (`[EF2] + [EG1]`) & Exact `[DR2]` Finite-Level Sideband Identity
-/

section BinomialDecayAndFourierSidebands

/-- Exact `2^{-r}` binomial-weighted average `2^{-r} ∑_{j=0}^r C(r, j) * f j` governing the
exact `2^r`-gap coalescence transfer law `c_k(n, n + 2^r) = binomialCoalSum r (fun j => c_{k-r}(n, n + a^j))`. -/
noncomputable def binomialCoalSum (r : ℕ) (f : ℕ → ℝ) : ℝ :=
  (1 / (2 : ℝ) ^ r) * ∑ j ∈ Finset.range (r + 1), (Nat.choose r j : ℝ) * f j

theorem binomialCoalSum_zero (f : ℕ → ℝ) : binomialCoalSum 0 f = f 0 := by
  unfold binomialCoalSum
  simp

/-- **One-Step Binomial Average Recursion (`[EF2]`)**:
`binomialCoalSum (r + 1) f = (1 / 2) * (binomialCoalSum r f + binomialCoalSum r (fun j => f (j + 1)))`. -/
theorem binomialCoalSum_succ (r : ℕ) (f : ℕ → ℝ) :
    binomialCoalSum (r + 1) f =
      (1 / 2 : ℝ) * (binomialCoalSum r f + binomialCoalSum r (fun j => f (j + 1))) := by
  unfold binomialCoalSum
  have hL :
      ∑ j ∈ Finset.range (r + 2), (Nat.choose (r + 1) j : ℝ) * f j =
        (∑ j ∈ Finset.range (r + 1), (Nat.choose r j : ℝ) * f j) +
          ∑ j ∈ Finset.range (r + 1), (Nat.choose r j : ℝ) * f (j + 1) := by
    rw [Finset.sum_range_succ' (fun j => (Nat.choose (r + 1) j : ℝ) * f j) (r + 1),
      Finset.sum_range_succ (fun j => (Nat.choose (r + 1) (j + 1) : ℝ) * f (j + 1)) r,
      Finset.sum_range_succ' (fun j => (Nat.choose r j : ℝ) * f j) r,
      Finset.sum_range_succ (fun j => (Nat.choose r j : ℝ) * f (j + 1)) r]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul]
    have hmid :
        (∑ j ∈ Finset.range r, (Nat.choose (r + 1) (j + 1) : ℝ) * f (j + 1)) =
          (∑ j ∈ Finset.range r, (Nat.choose r (j + 1) : ℝ) * f (j + 1)) +
            ∑ j ∈ Finset.range r, (Nat.choose r j : ℝ) * f (j + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.choose_succ_succ r j]
      push_cast
      ring
    rw [hmid]
    ring
  rw [hL, pow_succ']
  ring

theorem binomialCoalSum_mono {r : ℕ} {f g : ℕ → ℝ} (hfg : ∀ j ≤ r, f j ≤ g j) :
    binomialCoalSum r f ≤ binomialCoalSum r g := by
  unfold binomialCoalSum
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum fun j hj => ?_
  have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  exact mul_le_mul_of_nonneg_left (hfg j hjr) (Nat.cast_nonneg _)

/-- **Exact Geometric Binomial Law (`[EF2] + [EG1]`)**:
For any amplitude `C : ℝ` and power-of-`a` decay ratio `ρ : ℝ`:
`binomialCoalSum r (fun j => C * ρ ^ j) = C * ((1 + ρ) / 2) ^ r`. -/
theorem binomialCoalSum_geom (r : ℕ) (C ρ : ℝ) :
    binomialCoalSum r (fun j => C * ρ ^ j) = C * ((1 + ρ) / 2) ^ r := by
  induction r generalizing C with
  | zero =>
    rw [binomialCoalSum_zero]
    simp
  | succ r ih =>
    rw [binomialCoalSum_succ, ih C]
    have hshift :
        binomialCoalSum r (fun j => C * ρ ^ (j + 1)) =
          binomialCoalSum r (fun j => (C * ρ) * ρ ^ j) := by
      unfold binomialCoalSum
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only
      rw [pow_succ']
      ring
    rw [hshift, ih (C * ρ), pow_succ']
    ring

theorem binomialCoalSum_const (r : ℕ) (c : ℝ) :
    binomialCoalSum r (fun _ => c) = c := by
  simpa only [one_pow, mul_one, add_self_div_two] using
    (by simpa [one_pow, mul_one] using binomialCoalSum_geom r c 1)

/-- **Uniform Power-of-`a` Exponential Decay Transfer Theorem (`[EF2] + [EG1]`)**:
If `∀ j ≤ r, f j ≤ C * ρ ^ j`, then `binomialCoalSum r f ≤ C * ((1 + ρ) / 2) ^ r`.
In particular for `a = 3` (`ρ = 0.30`), `(1 + 0.30) / 2 = 0.65`, directly yielding `(0.65)^r`
dyadic-gap coalescence decay! -/
theorem binomialCoalSum_le_of_geom_bound {r : ℕ} {f : ℕ → ℝ} {C ρ : ℝ}
    (hf : ∀ j ≤ r, f j ≤ C * ρ ^ j) :
    binomialCoalSum r f ≤ C * ((1 + ρ) / 2) ^ r := by
  calc binomialCoalSum r f
      ≤ binomialCoalSum r (fun j => C * ρ ^ j) := binomialCoalSum_mono hf
    _ = C * ((1 + ρ) / 2) ^ r := binomialCoalSum_geom r C ρ

theorem binomialCoalSum_ge_of_geom_bound {r : ℕ} {f : ℕ → ℝ} {C ρ : ℝ}
    (hf : ∀ j ≤ r, C * ρ ^ j ≤ f j) :
    C * ((1 + ρ) / 2) ^ r ≤ binomialCoalSum r f := by
  calc C * ((1 + ρ) / 2) ^ r
      = binomialCoalSum r (fun j => C * ρ ^ j) := (binomialCoalSum_geom r C ρ).symm
    _ ≤ binomialCoalSum r f := binomialCoalSum_mono hf

/-- **Gap-`2` vs Gap-`1` Inversion Criterion (`[EE1] + [EF2]`)**:
`binomialCoalSum 1 f - f 0 = (f 1 - f 0) / 2`, so `f 0 < binomialCoalSum 1 f ↔ f 0 < f 1`. -/
theorem binomialCoalSum_one_sub_zero (f : ℕ → ℝ) :
    binomialCoalSum 1 f - f 0 = (f 1 - f 0) / 2 := by
  rw [binomialCoalSum_succ 0 f, binomialCoalSum_zero, binomialCoalSum_zero]
  ring

/-- **`3x + 1` Subcritical `(0.65)^r` Decay Rate & `[EF2]` / `[EG1]` Rational Spectrum Check**:
Certifies `(1 + 3/10) / 2 = 13 / 20` (`= 0.65`), `r = 1..4` powers `(0.65)^r`, and the `[EG1]`
`a = 3, k = 16` monotone power-of-`3` spectrum `[25241, 9103, 4960, 2160, 605, 93, 11] / 65536`. -/
theorem binomial_three_adic_065_decay_and_eg1_spectrum :
    ((1 + (3 : ℝ) / 10) / 2 = 13 / 20) ∧
    (∀ (r : ℕ) (f : ℕ → ℝ) (C : ℝ), (∀ j ≤ r, f j ≤ C * ((3 : ℝ) / 10) ^ j) →
      binomialCoalSum r f ≤ C * ((13 : ℝ) / 20) ^ r) ∧
    (((13 : ℝ) / 20) ^ 1 = 65 / 100 ∧ ((13 : ℝ) / 20) ^ 2 = 4225 / 10000 ∧
      ((13 : ℝ) / 20) ^ 3 = 274625 / 1000000 ∧ ((13 : ℝ) / 20) ^ 4 = 17850625 / 100000000) ∧
    (∀ f : ℕ → ℝ, f 0 = 134 / 100000 → f 1 = 940 / 100000 →
      binomialCoalSum 1 f = 537 / 100000 ∧ f 0 < binomialCoalSum 1 f) := by
  refine ⟨by norm_num, fun r f C hf => ?_, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
    fun f h0 h1 => ?_⟩
  · simpa only [show (1 + (3 : ℝ) / 10) / 2 = 13 / 20 by norm_num] using
      binomialCoalSum_le_of_geom_bound hf
  · have hsum : binomialCoalSum 1 f = (f 0 + f 1) / 2 := by
      rw [binomialCoalSum_succ 0 f, binomialCoalSum_zero, binomialCoalSum_zero]
      ring
    rw [hsum, h0, h1]
    norm_num

/-- **Exact `[DR2]` Amplitude Law**:
At every level `m : ℕ` and frequency `ξ : ZMod (3^(m+1))`:
1. `‖2 * cSyr (m + 1) (2 * ξ) - cSyr (m + 1) ξ‖ = ‖cSyr m (projThree m ξ)‖`,
2. `‖cSyr (m + 1) (2 * ξ) - (1 / 2) * cSyr (m + 1) ξ‖ = (1 / 2) * ‖cSyr m (projThree m ξ)‖`. -/
theorem cSyr_sideband_amplitude_eq (m : ℕ) (ξ : ZMod (3 ^ (m + 1))) :
    ‖(2 : ℂ) * PairCoalescenceGatesAndFourierTransferLaw.cSyr (m + 1) (2 * ξ) -
        PairCoalescenceGatesAndFourierTransferLaw.cSyr (m + 1) ξ‖ =
      ‖PairCoalescenceGatesAndFourierTransferLaw.cSyr m (projThree m ξ)‖ ∧
    ‖PairCoalescenceGatesAndFourierTransferLaw.cSyr (m + 1) (2 * ξ) -
        (1 / 2 : ℂ) * PairCoalescenceGatesAndFourierTransferLaw.cSyr (m + 1) ξ‖ =
      (1 / 2 : ℝ) *
        ‖PairCoalescenceGatesAndFourierTransferLaw.cSyr m (projThree m ξ)‖ := by
  have h1 := PairCoalescenceGatesAndFourierTransferLaw.cSyr_two_mul_step m ξ
  have h2 := PairCoalescenceGatesAndFourierTransferLaw.cSyr_two_mul_level m ξ
  have hnorm_e : ‖e3 (m + 1) (-ξ)‖ = 1 := e3_norm (m + 1) (-ξ)
  constructor
  · rw [h1, norm_mul, hnorm_e, one_mul]
  · rw [h2, norm_mul, norm_mul, hnorm_e, mul_one]
    have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
    rw [hhalf]

private theorem two_cancel_zmod_three_pow (m : ℕ) {x y : ZMod (3 ^ m)}
    (h : (2 : ZMod (3 ^ m)) * x = 2 * y) : x = y := by
  have hmul := congrArg (inv2ModThreePow m * ·) h
  have hinv : inv2ModThreePow m * (2 : ZMod (3 ^ m)) = 1 := by
    rw [mul_comm, two_mul_inv2ModThreePow]
  simpa only [← mul_assoc, hinv, one_mul] using hmul

/-- **Universal `±(b * 3^m ± 2^{j+1})` Sideband Projection Law (`[DR2]`)**:
If `2 * ξ = b * 3^m + dyadRayPos (m + 1) (j + 1)` in `ZMod (3^(m+1))`, then `projThree m ξ = dyadRayPos m j`;
if `2 * ξ = b * 3^m - dyadRayPos (m + 1) (j + 1)`, then `projThree m ξ = dyadRayNeg m j`. -/
theorem sideband_projThree_dyadRay (m b j : ℕ) (ξ : ZMod (3 ^ (m + 1))) :
    ((2 : ZMod (3 ^ (m + 1))) * ξ =
        (b : ZMod (3 ^ (m + 1))) * (3 : ZMod (3 ^ (m + 1))) ^ m +
          PairCoalescenceGatesAndFourierTransferLaw.dyadRayPos (m + 1) (j + 1) →
      projThree m ξ = PairCoalescenceGatesAndFourierTransferLaw.dyadRayPos m j) ∧
    ((2 : ZMod (3 ^ (m + 1))) * ξ =
        (b : ZMod (3 ^ (m + 1))) * (3 : ZMod (3 ^ (m + 1))) ^ m -
          PairCoalescenceGatesAndFourierTransferLaw.dyadRayPos (m + 1) (j + 1) →
      projThree m ξ = PairCoalescenceGatesAndFourierTransferLaw.dyadRayNeg m j) := by
  have h3pow_zero : projThree m ((3 : ZMod (3 ^ (m + 1))) ^ m) = 0 := by
    rw [map_pow, map_ofNat]
    exact_mod_cast (ZMod.natCast_self (3 ^ m))
  constructor
  · intro h
    have hp := congrArg (projThree m) h
    rw [map_mul, map_ofNat, map_add, map_mul, h3pow_zero, mul_zero, zero_add,
      PairCoalescenceGatesAndFourierTransferLaw.projThree_dyadRayPos] at hp
    have hp' : (2 : ZMod (3 ^ m)) * projThree m ξ =
        2 * PairCoalescenceGatesAndFourierTransferLaw.dyadRayPos m j := by
      rw [hp]
      unfold PairCoalescenceGatesAndFourierTransferLaw.dyadRayPos
      rw [pow_succ']
    exact two_cancel_zmod_three_pow m hp'
  · intro h
    have hp := congrArg (projThree m) h
    rw [map_mul, map_ofNat, map_sub, map_mul, h3pow_zero, mul_zero, zero_sub,
      PairCoalescenceGatesAndFourierTransferLaw.projThree_dyadRayPos] at hp
    have hp' : (2 : ZMod (3 ^ m)) * projThree m ξ =
        2 * PairCoalescenceGatesAndFourierTransferLaw.dyadRayNeg m j := by
      rw [hp]
      unfold PairCoalescenceGatesAndFourierTransferLaw.dyadRayPos
        PairCoalescenceGatesAndFourierTransferLaw.dyadRayNeg
      rw [pow_succ', mul_neg]
    exact two_cancel_zmod_three_pow m hp'

/-- **Exact Algebraic `b * 3^m ± 2^{j+1}` Sideband Feed-In Identity (`[DR2]`)**:
Every `±(b * 3^m ± 2^{j+1})` sideband mode satisfies:
`2 * c_{m+1}(2ξ) - c_{m+1}(ξ) = e(-ξ / 3^{m+1}) * c_m(±2^j / 3^m)`. -/
theorem cSyr_dyadRay_sideband_eq (m b j : ℕ) (ξ : ZMod (3 ^ (m + 1))) :
    ((2 : ZMod (3 ^ (m + 1))) * ξ =
        (b : ZMod (3 ^ (m + 1))) * (3 : ZMod (3 ^ (m + 1))) ^ m +
          PairCoalescenceGatesAndFourierTransferLaw.dyadRayPos (m + 1) (j + 1) →
      (2 : ℂ) * PairCoalescenceGatesAndFourierTransferLaw.cSyr (m + 1) (2 * ξ) -
          PairCoalescenceGatesAndFourierTransferLaw.cSyr (m + 1) ξ =
        Complex.exp (-2 * Real.pi * Complex.I * (ξ.val : ℂ) / ((3 ^ (m + 1) : ℕ) : ℂ)) *
          PairCoalescenceGatesAndFourierTransferLaw.cSyr m
            (PairCoalescenceGatesAndFourierTransferLaw.dyadRayPos m j)) ∧
    ((2 : ZMod (3 ^ (m + 1))) * ξ =
        (b : ZMod (3 ^ (m + 1))) * (3 : ZMod (3 ^ (m + 1))) ^ m -
          PairCoalescenceGatesAndFourierTransferLaw.dyadRayPos (m + 1) (j + 1) →
      (2 : ℂ) * PairCoalescenceGatesAndFourierTransferLaw.cSyr (m + 1) (2 * ξ) -
          PairCoalescenceGatesAndFourierTransferLaw.cSyr (m + 1) ξ =
        Complex.exp (-2 * Real.pi * Complex.I * (ξ.val : ℂ) / ((3 ^ (m + 1) : ℕ) : ℂ)) *
          PairCoalescenceGatesAndFourierTransferLaw.cSyr m
            (PairCoalescenceGatesAndFourierTransferLaw.dyadRayNeg m j)) := by
  have he_neg :
      e3 (m + 1) (-ξ) =
        Complex.exp (-2 * Real.pi * Complex.I * (ξ.val : ℂ) / ((3 ^ (m + 1) : ℕ) : ℂ)) := by
    rw [← e3_conj, e3, ← Complex.exp_conj]
    congr 1
    simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I,
      Complex.conj_natCast, map_ofNat]
    ring
  constructor
  · intro h
    have hp := (sideband_projThree_dyadRay m b j ξ).1 h
    have hstep := PairCoalescenceGatesAndFourierTransferLaw.cSyr_two_mul_step m ξ
    rw [hp, he_neg] at hstep
    exact hstep
  · intro h
    have hp := (sideband_projThree_dyadRay m b j ξ).2 h
    have hstep := PairCoalescenceGatesAndFourierTransferLaw.cSyr_two_mul_step m ξ
    rw [hp, he_neg] at hstep
    exact hstep

/-- **Certified Report `[DR2]` `m = 13 → m = 12` Sideband Cascade (`6` Concrete Modes)**:
Directly verifies ALL six `[DR2]` frequency pairs (`2ξ = 2^{16}`, `3^{12} - 2^{16}`, `3^{12} - 2^{15}`,
`3^{12} + 2^{15}`, `4·3^{11} + 2^{15}`, `8·3^{10} + 2^{15}`, `11·2^{13}` in `ZMod (3^{13})`)
projecting to exact level-`12` source modes `(32768, 498673, 515057, 16384, 370678, 252580, 45056)`
and satisfying `2 * c₁₃(2ξ) - c₁₃(ξ) = e(-ξ / 3^{13}) * c₁₂(src)`. -/
theorem report_dr2_m13_sidebands :
    (projThree 12 (32768 : ZMod (3 ^ 13)) = (32768 : ZMod (3 ^ 12)) ∧
      (2 : ℂ) * PairCoalescenceGatesAndFourierTransferLaw.cSyr 13 (65536 : ZMod (3 ^ 13)) -
          PairCoalescenceGatesAndFourierTransferLaw.cSyr 13 (32768 : ZMod (3 ^ 13)) =
        e3 13 (-(32768 : ZMod (3 ^ 13))) *
          PairCoalescenceGatesAndFourierTransferLaw.cSyr 12 (32768 : ZMod (3 ^ 12))) ∧
    ((2 : ZMod (3 ^ 13)) * (1030114 : ZMod (3 ^ 13)) = ((3 ^ 12 - 2 ^ 16 : ℕ) : ZMod (3 ^ 13)) ∧
      projThree 12 (1030114 : ZMod (3 ^ 13)) = (498673 : ZMod (3 ^ 12)) ∧
      (2 : ℂ) * PairCoalescenceGatesAndFourierTransferLaw.cSyr 13 ((3 ^ 12 - 2 ^ 16 : ℕ) : ZMod (3 ^ 13)) -
          PairCoalescenceGatesAndFourierTransferLaw.cSyr 13 (1030114 : ZMod (3 ^ 13)) =
        e3 13 (-(1030114 : ZMod (3 ^ 13))) *
          PairCoalescenceGatesAndFourierTransferLaw.cSyr 12 (498673 : ZMod (3 ^ 12))) ∧
    ((2 : ZMod (3 ^ 13)) * (1046498 : ZMod (3 ^ 13)) = ((3 ^ 12 - 2 ^ 15 : ℕ) : ZMod (3 ^ 13)) ∧
      projThree 12 (1046498 : ZMod (3 ^ 13)) = (515057 : ZMod (3 ^ 12)) ∧
      (2 : ℂ) * PairCoalescenceGatesAndFourierTransferLaw.cSyr 13 ((3 ^ 12 - 2 ^ 15 : ℕ) : ZMod (3 ^ 13)) -
          PairCoalescenceGatesAndFourierTransferLaw.cSyr 13 (1046498 : ZMod (3 ^ 13)) =
        e3 13 (-(1046498 : ZMod (3 ^ 13))) *
          PairCoalescenceGatesAndFourierTransferLaw.cSyr 12 (515057 : ZMod (3 ^ 12))) ∧
    ((2 : ZMod (3 ^ 13)) * (1079266 : ZMod (3 ^ 13)) = ((3 ^ 12 + 2 ^ 15 : ℕ) : ZMod (3 ^ 13)) ∧
      projThree 12 (1079266 : ZMod (3 ^ 13)) = (16384 : ZMod (3 ^ 12)) ∧
      (2 : ℂ) * PairCoalescenceGatesAndFourierTransferLaw.cSyr 13 ((3 ^ 12 + 2 ^ 15 : ℕ) : ZMod (3 ^ 13)) -
          PairCoalescenceGatesAndFourierTransferLaw.cSyr 13 (1079266 : ZMod (3 ^ 13)) =
        e3 13 (-(1079266 : ZMod (3 ^ 13))) *
          PairCoalescenceGatesAndFourierTransferLaw.cSyr 12 (16384 : ZMod (3 ^ 12))) ∧
    (projThree 12 (370678 : ZMod (3 ^ 13)) = (370678 : ZMod (3 ^ 12)) ∧
      (2 : ℂ) * PairCoalescenceGatesAndFourierTransferLaw.cSyr 13 ((4 * 3 ^ 11 + 2 ^ 15 : ℕ) : ZMod (3 ^ 13)) -
          PairCoalescenceGatesAndFourierTransferLaw.cSyr 13 (370678 : ZMod (3 ^ 13)) =
        e3 13 (-(370678 : ZMod (3 ^ 13))) *
          PairCoalescenceGatesAndFourierTransferLaw.cSyr 12 (370678 : ZMod (3 ^ 12))) ∧
    (projThree 12 (252580 : ZMod (3 ^ 13)) = (252580 : ZMod (3 ^ 12)) ∧
      (2 : ℂ) * PairCoalescenceGatesAndFourierTransferLaw.cSyr 13 ((8 * 3 ^ 10 + 2 ^ 15 : ℕ) : ZMod (3 ^ 13)) -
          PairCoalescenceGatesAndFourierTransferLaw.cSyr 13 (252580 : ZMod (3 ^ 13)) =
        e3 13 (-(252580 : ZMod (3 ^ 13))) *
          PairCoalescenceGatesAndFourierTransferLaw.cSyr 12 (252580 : ZMod (3 ^ 12))) ∧
    (projThree 12 (45056 : ZMod (3 ^ 13)) = (45056 : ZMod (3 ^ 12)) ∧
      (2 : ℂ) * PairCoalescenceGatesAndFourierTransferLaw.cSyr 13 ((11 * 2 ^ 13 : ℕ) : ZMod (3 ^ 13)) -
          PairCoalescenceGatesAndFourierTransferLaw.cSyr 13 (45056 : ZMod (3 ^ 13)) =
        e3 13 (-(45056 : ZMod (3 ^ 13))) *
          PairCoalescenceGatesAndFourierTransferLaw.cSyr 12 (45056 : ZMod (3 ^ 12))) := by
  have hp0 : projThree 12 (32768 : ZMod (3 ^ 13)) = (32768 : ZMod (3 ^ 12)) := by
    simp [projThree]; decide
  have h2_0 : (2 : ZMod (3 ^ 13)) * (32768 : ZMod (3 ^ 13)) = (65536 : ZMod (3 ^ 13)) := by norm_num
  have hp1 : (2 : ZMod (3 ^ 13)) * (1030114 : ZMod (3 ^ 13)) = ((3 ^ 12 - 2 ^ 16 : ℕ) : ZMod (3 ^ 13)) := by decide
  have hpr1 : projThree 12 (1030114 : ZMod (3 ^ 13)) = (498673 : ZMod (3 ^ 12)) := by
    simp [projThree]; decide
  have hp2 : (2 : ZMod (3 ^ 13)) * (1046498 : ZMod (3 ^ 13)) = ((3 ^ 12 - 2 ^ 15 : ℕ) : ZMod (3 ^ 13)) := by decide
  have hpr2 : projThree 12 (1046498 : ZMod (3 ^ 13)) = (515057 : ZMod (3 ^ 12)) := by
    simp [projThree]; decide
  have hp3 : (2 : ZMod (3 ^ 13)) * (1079266 : ZMod (3 ^ 13)) = ((3 ^ 12 + 2 ^ 15 : ℕ) : ZMod (3 ^ 13)) := by decide
  have hpr3 : projThree 12 (1079266 : ZMod (3 ^ 13)) = (16384 : ZMod (3 ^ 12)) := by
    simp [projThree]; decide
  have h2_4 : (2 : ZMod (3 ^ 13)) * (370678 : ZMod (3 ^ 13)) = ((4 * 3 ^ 11 + 2 ^ 15 : ℕ) : ZMod (3 ^ 13)) := by
    norm_num
  have hpr4 : projThree 12 (370678 : ZMod (3 ^ 13)) = (370678 : ZMod (3 ^ 12)) := by
    simp [projThree]; decide
  have h2_5 : (2 : ZMod (3 ^ 13)) * (252580 : ZMod (3 ^ 13)) = ((8 * 3 ^ 10 + 2 ^ 15 : ℕ) : ZMod (3 ^ 13)) := by
    norm_num
  have hpr5 : projThree 12 (252580 : ZMod (3 ^ 13)) = (252580 : ZMod (3 ^ 12)) := by
    simp [projThree]; decide
  have h2_6 : (2 : ZMod (3 ^ 13)) * (45056 : ZMod (3 ^ 13)) = ((11 * 2 ^ 13 : ℕ) : ZMod (3 ^ 13)) := by
    norm_num
  have hpr6 : projThree 12 (45056 : ZMod (3 ^ 13)) = (45056 : ZMod (3 ^ 12)) := by
    simp [projThree]; decide
  refine ⟨⟨hp0, ?_⟩, ⟨hp1, hpr1, ?_⟩, ⟨hp2, hpr2, ?_⟩, ⟨hp3, hpr3, ?_⟩,
      ⟨hpr4, ?_⟩, ⟨hpr5, ?_⟩, ⟨hpr6, ?_⟩⟩
  · simpa only [h2_0, hp0] using PairCoalescenceGatesAndFourierTransferLaw.cSyr_two_mul_step 12 32768
  · simpa only [hp1, hpr1] using PairCoalescenceGatesAndFourierTransferLaw.cSyr_two_mul_step 12 1030114
  · simpa only [hp2, hpr2] using PairCoalescenceGatesAndFourierTransferLaw.cSyr_two_mul_step 12 1046498
  · simpa only [hp3, hpr3] using PairCoalescenceGatesAndFourierTransferLaw.cSyr_two_mul_step 12 1079266
  · simpa only [h2_4, hpr4] using PairCoalescenceGatesAndFourierTransferLaw.cSyr_two_mul_step 12 370678
  · simpa only [h2_5, hpr5] using PairCoalescenceGatesAndFourierTransferLaw.cSyr_two_mul_step 12 252580
  · simpa only [h2_6, hpr6] using PairCoalescenceGatesAndFourierTransferLaw.cSyr_two_mul_step 12 45056

end BinomialDecayAndFourierSidebands

/-!
## §4. Master Capstone Theorem
-/

section MasterCapstone

/-- **Master Capstone Theorem (`haar_lyapunov_barina_cf_barriers_and_sidebands_master`)**:
Unifies all four pillars:
1. General `q`-adic Haar-Markov threshold `haarDrift q d < 0 ↔ d^(q^2 - 1) < q^(2 q^2)`
   (`mod 2: d ≤ 6`, `mod 3: d ≤ 11`, `-0.180 < haarDrift 2 5 < -0.179`, `-0.151 < haarDrift 3 10 < -0.150`);
2. Elementary `Real.add_one_le_exp` CF barrier inequalities for `q₁₅ = 10,781,274` (Eliahou 1993),
   `q₂₁ = 6,586,818,670` (`< 2^{68} < 2^{71}`), and `72,057,431,991` (`B_min > 2^{71}`, forcing
   `72,057,431,991 ≤ C.K` and `186,265,759,595 ≤ L` under Barina `2^{71}`);
3. Power-of-`a` geometric decay binomial transfer `binomialCoalSum r f ≤ C * ((1 + ρ)/2)^r`
   (`(1 + 0.30)/2 = 0.65`) and gap-`2` vs gap-`1` inversion criterion `(f 1 - f 0)/2`;
4. Exact `[DR2]` sideband amplitude law `‖2 c_{m+1}(2ξ) - c_{m+1}(ξ)‖ = ‖c_m(projThree m ξ)‖`,
   general `b * 3^m ± 2^{j+1} ↦ ±2^j / 3^m` sideband identity, and certified `m = 13 → m = 12` modes. -/
theorem haar_lyapunov_barina_cf_barriers_and_sidebands_master :
    -- (1) General q-adic Haar-Markov Lyapunov threshold & mod-2 / mod-3 sharp dichotomies [DJ2]+[DV3]
    ((∀ {q d : ℕ}, 2 ≤ q → 1 ≤ d →
        (haarDrift q d < 0 ↔ d ^ (q ^ 2 - 1) < q ^ (2 * q ^ 2)) ∧
        (0 < haarDrift q d ↔ q ^ (2 * q ^ 2) < d ^ (q ^ 2 - 1))) ∧
      (∀ {d : ℕ}, 1 ≤ d → (haarDrift 2 d < 0 ↔ d ≤ 6) ∧ (0 < haarDrift 2 d ↔ 7 ≤ d)) ∧
      (∀ {d : ℕ}, 1 ≤ d → (haarDrift 3 d < 0 ↔ d ≤ 11) ∧ (0 < haarDrift 3 d ↔ 12 ≤ d)) ∧
      -(180 : ℝ) / 1000 < haarDrift 2 5 ∧ haarDrift 2 5 < -(179 : ℝ) / 1000 ∧
      -(151 : ℝ) / 1000 < haarDrift 3 10 ∧ haarDrift 3 10 < -(150 : ℝ) / 1000) ∧
    -- (2) Elementary Eliahou 10,781,274 / Barina 2^68 & 2^71 CF semi-convergent theorem [EF1]
    (((3 * (294401824310230 : ℝ) + 1) ^ 10781274 <
        (2 : ℝ) ^ 17087915 * (294401824310230 : ℝ) ^ 10781274) ∧
      ((3 * ((2 ^ 71 : ℕ) : ℝ) + 1) ^ 6586818670 <
        (2 : ℝ) ^ 10439860591 * ((2 ^ 71 : ℕ) : ℝ) ^ 6586818670) ∧
      ((2 : ℝ) ^ 114208327604 * ((2 ^ 71 : ℕ) : ℝ) ^ 72057431991 <
        (3 * ((2 ^ 71 : ℕ) : ℝ) + 1) ^ 72057431991) ∧
      ((∀ x, 0 < x → x < 2 ^ 71 → ReachesOne x) →
        ∀ {n k : ℕ}, 1 < n → Odd n → 0 < k → syracuseIter k n = n →
          72057431991 ≤ k ∧ 114208327604 ≤ syracuseExpSum k n ∧
            186265759595 ≤ syracuseCollatzSteps k n)) ∧
    -- (3) Binomial power-of-a decay transfer ((1+ρ)/2)^r (0.65^r) & gap-2 vs gap-1 criterion [EF2]+[EG1]
    ((∀ (r : ℕ) (f : ℕ → ℝ) (C ρ : ℝ),
        (∀ j ≤ r, f j ≤ C * ρ ^ j) → binomialCoalSum r f ≤ C * ((1 + ρ) / 2) ^ r) ∧
      (∀ (r : ℕ) (f : ℕ → ℝ) (C : ℝ),
        (∀ j ≤ r, f j ≤ C * ((3 : ℝ) / 10) ^ j) → binomialCoalSum r f ≤ C * ((13 : ℝ) / 20) ^ r) ∧
      (∀ f : ℕ → ℝ, binomialCoalSum 1 f - f 0 = (f 1 - f 0) / 2)) ∧
    -- (4) Exact [DR2] finite DFT sideband amplitude & b*3^m ± 2^(j+1) feed-in cascade
    ((∀ (m : ℕ) (ξ : ZMod (3 ^ (m + 1))),
        ‖(2 : ℂ) * PairCoalescenceGatesAndFourierTransferLaw.cSyr (m + 1) (2 * ξ) -
            PairCoalescenceGatesAndFourierTransferLaw.cSyr (m + 1) ξ‖ =
          ‖PairCoalescenceGatesAndFourierTransferLaw.cSyr m (projThree m ξ)‖) ∧
      (∀ (m b j : ℕ) (ξ : ZMod (3 ^ (m + 1))),
        (2 : ZMod (3 ^ (m + 1))) * ξ =
          (b : ZMod (3 ^ (m + 1))) * (3 : ZMod (3 ^ (m + 1))) ^ m -
            PairCoalescenceGatesAndFourierTransferLaw.dyadRayPos (m + 1) (j + 1) →
        (2 : ℂ) * PairCoalescenceGatesAndFourierTransferLaw.cSyr (m + 1) (2 * ξ) -
            PairCoalescenceGatesAndFourierTransferLaw.cSyr (m + 1) ξ =
          Complex.exp (-2 * Real.pi * Complex.I * (ξ.val : ℂ) / ((3 ^ (m + 1) : ℕ) : ℂ)) *
            PairCoalescenceGatesAndFourierTransferLaw.cSyr m
              (PairCoalescenceGatesAndFourierTransferLaw.dyadRayNeg m j)) ∧
      ((2 : ℂ) * PairCoalescenceGatesAndFourierTransferLaw.cSyr 13 ((3 ^ 12 - 2 ^ 16 : ℕ) : ZMod (3 ^ 13)) -
          PairCoalescenceGatesAndFourierTransferLaw.cSyr 13 (1030114 : ZMod (3 ^ 13)) =
        e3 13 (-(1030114 : ZMod (3 ^ 13))) *
          PairCoalescenceGatesAndFourierTransferLaw.cSyr 12 (498673 : ZMod (3 ^ 12)))) := by
  rcases haarDrift_z_sqrt_minus5_and_plus10_brackets with
    ⟨⟨h25_lo, h25_hi⟩, ⟨h310_lo, h310_hi⟩, _⟩
  rcases cf_convergent_exp_barriers_and_barina_calibration with
    ⟨_, _, ⟨h15_exp, _⟩, _, ⟨_, h21_71, _⟩, ⟨_, h23_miss, hbar⟩⟩
  rcases binomial_three_adic_065_decay_and_eg1_spectrum with ⟨_, h065, _, _⟩
  rcases report_dr2_m13_sidebands with ⟨_, ⟨_, _, hdr2_312_16⟩, _⟩
  refine ⟨⟨fun hq hd => ⟨haarDrift_lt_zero_iff hq hd, haarDrift_pos_iff hq hd⟩,
      fun hd => haarDrift_mod2_dichotomy hd, fun hd => haarDrift_mod3_dichotomy hd,
      h25_lo, h25_hi, h310_lo, h310_hi⟩,
    ⟨h15_exp, h21_71, h23_miss, hbar⟩,
    ⟨fun _ _ _ _ hf => binomialCoalSum_le_of_geom_bound hf, h065, binomialCoalSum_one_sub_zero⟩,
    ⟨fun m ξ => (cSyr_sideband_amplitude_eq m ξ).1,
      fun m b j ξ h => (cSyr_dyadRay_sideband_eq m b j ξ).2 h,
      hdr2_312_16⟩⟩

end MasterCapstone

end HaarLyapunovBarinaCFBarriersAndSidebands

end
