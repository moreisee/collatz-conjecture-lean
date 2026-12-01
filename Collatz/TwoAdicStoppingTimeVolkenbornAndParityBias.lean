module

public import Collatz.Basic
public import Collatz.Terras
public import Collatz.TwoAdic
public import Collatz.StoppingTimePowerSaving
public import Collatz.StoppingTimeSpectrum
public import Collatz.CollatzLargeAndModerateDeviations
public import Collatz.CollatzStoppingTimeMoments
public import Collatz.FussCatalanStoppingTimeAndWald
public import Collatz.TwoAdicVolkenbornIntegrals
public import Collatz.CollatzBernoulliVolkenbornMoments
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# `2`-Adic Stopping-Time Volkenborn Integrals, Critical `F_2` Non-`C^1` Obstruction,
# Tight Pure-`ℕ` DP Moments & Parity Bias, and Supercritical Fuss–Catalan Survival

This standalone module establishes four interconnected unconditional pillars of `2`-adic
and probabilistic stopping-time dynamics for `3x + 1` and supercritical `ax + 1` maps,
using strictly finite sums, pure-kernel `ℕ` dynamic programming, and elementary real /
`2`-adic analysis:

1. **Part 1 — Universal Supercritical `ax + 1` Volkenborn & `C^1(ℤ_2)` Theorem (`a ≥ 3` odd)**:
   - Defines `F_q^{(a)}(z) := q^{σ_{ax+1}(z)}` on `ℤ_[2]` (with `F_q^{(a)}(z) = 0` on
     `{σ_{ax+1} = ∞}`, making any positive-measure divergence set `2`-adically invisible!).
   - Proves for EVERY `a : ℕ` and EVERY `q ∈ ℚ_[2]` with `‖q‖ ≤ 1 / 4` (i.e., `q ∈ 4 ℤ_[2]`):
     `‖F_q^{(a)}(x) - F_q^{(a)}(y)‖ ≤ (1 / 4) * ‖x - y‖^2`, whence `F_q^{(a)} ∈ C^1(ℤ_2)`
     with strict derivative `0` everywhere!
   - Proves the exact Van Der Put increment identity
     `V_{n+1}(f) - V_n(f) = 2^{-(n+1)} ∑_{r < 2^n} (f(r + 2^n) - f(r))`, the exact prefix-sum
     tail bound `‖V_n(F_q^{(a)}) - W_n(F_q^{(a)})‖ ≤ (1 / 2)^{n + 2}` (valuation `≥ n + 2`),
     unconditional Volkenborn integrability `HasVolkenbornIntegral (F_q^{(a)}) I_q^{(a)}` with
     `W_n → I_q^{(a)}` and `‖I_q^{(a)}‖ ≤ ‖q / 2‖`, certified `5x + 1` congruences, and
     simultaneous `ℝ` & `ℚ_2` convergence at `q = 4 / 5`.
2. **Part 2 — Sharp Critical `F_2` (`q = 2`) Non-`C^1` Obstruction & Exact `mod 2` Law**:
   - Proves `F_2^{(a)}` is `1 / 2`-Lipschitz yet for `3x + 1` fails BOTH `C^1(ℤ_2)` AND
     pointwise differentiability at the explicit greedy Beatty `2`-adic point `z_B`!
   - Proves the universal `mod 2` Volkenborn increment law for ALL odd `a ≥ 3`:
     `‖(V_{n+1}(F_2^{(a)}) - V_n(F_2^{(a)})) - C_{n+1}^{(a)}‖ ≤ 1 / 2` (so `‖ΔV_n‖ = 1` iff
     `Odd C_{n+1}^{(a)}`), certified odd `C_n^{(3)}` witnesses `1, 2, 4, 7, 8, 13, 15, 18, 21, 23, 24`,
     and conditional `C_n odd i.o. → ¬ ∃ I, HasVolkenbornIntegral (F_2^{(3)}) I`.
3. **Part 3 — Pure-`ℕ` Band-DP Moments & Exact Parity Bias (`3x + 1`)**:
   - Proves the sound fixed-width floor/ceil Band-DP engine and upgrades `CollatzStoppingTimeMoments`
     by four orders of magnitude:
     * `349265 / 100000 < terrasMoment 1 < 349268 / 100000`,
     * `5421 / 100 < terrasMoment 2 < 5424 / 100`,
     * `4201 / 100 < terrasVar < 4204 / 100`.
   - Proves the exact stopping-time parity bias `3 / 5 < terrasOddProb < 5 / 8` (and tighter
     `615 / 1000 < terrasOddProb < 619 / 1000`, `terrasOddProb + terrasEvenProb = 1`).
4. **Part 4 — Supercritical Fuss–Catalan Survival Dichotomy & `p_∞(5) ∈ (17/100, 18/100)`**:
   - Formalizes the exact ruin-vs-survival dichotomy (`ballotStopProb 3 = φ⁻¹` is RUIN; exact
     survival is `ballotSurvProb 3 = 1 - φ⁻¹ = φ⁻² = (3 - √5) / 2 < 1 / 2`), Fuss–Catalan
     sandwiches for `genSurvProb a`, and a pure-rational optional-stopping supermartingale
     `M_t = (63/50)^t * (117/200)^{o_t}` certifying `17 / 100 < genSurvProb 5 < 18 / 100`.
5. **Part 5 — Master Capstone**: `two_adic_stopping_time_volkenborn_and_parity_bias_master`.
-/

@[expose] public section

open scoped BigOperators Classical
open Filter Topology

namespace TwoAdicStoppingTimeVolkenbornAndParityBias

private instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-!
===============================================================================
PART 1: UNIVERSAL SUPERCRITICAL `ax + 1` VOLKENBORN & `C^1(ℤ_2)` THEOREM
===============================================================================
-/

section UniversalSupercriticalVolkenbornC1

/-- Compressed `a * n + 1` step on `ℕ` (for odd `a : ℕ`). -/
def genCompStep (a n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (a * n + 1) / 2

/-- `k`-step iterate of compressed `a * n + 1` on `ℕ`. -/
def genCompIter (a : ℕ) : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => genCompIter a k (genCompStep a n)

/-- Odd-step counter during the first `k` compressed `a * n + 1` steps on `ℕ`. -/
def genCompOddCount (a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => (if n % 2 = 0 then 0 else 1) + genCompOddCount a k (genCompStep a n)

theorem genCompIter_succ_right (a k n : ℕ) :
    genCompIter a (k + 1) n = genCompStep a (genCompIter a k n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => exact ih (genCompStep a n)

theorem genCompOddCount_succ_right (a k n : ℕ) :
    genCompOddCount a (k + 1) n =
      genCompOddCount a k n + (if genCompIter a k n % 2 = 0 then 0 else 1) := by
  induction k generalizing n with
  | zero => by_cases hn : n % 2 = 0 <;> simp [genCompOddCount, genCompIter, hn]
  | succ k ih =>
    change (if n % 2 = 0 then 0 else 1) + genCompOddCount a (k + 1) (genCompStep a n) =
      (if n % 2 = 0 then 0 else 1) + genCompOddCount a k (genCompStep a n) +
        (if genCompIter a k (genCompStep a n) % 2 = 0 then 0 else 1)
    rw [ih (genCompStep a n)]
    omega

theorem genCompStep_three_eq (n : ℕ) : genCompStep 3 n = compStep n := rfl

theorem genCompIter_three_eq (k n : ℕ) : genCompIter 3 k n = compIter k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => exact ih (compStep n)

theorem genCompOddCount_three_eq (k n : ℕ) : genCompOddCount 3 k n = compOddCount k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    change (if n % 2 = 0 then 0 else 1) + genCompOddCount 3 k (compStep n) =
      (if n % 2 = 0 then 0 else 1) + compOddCount k (compStep n)
    rw [ih]

theorem genCompStep_add_two_mul (a n m : ℕ) :
    genCompStep a (n + 2 * m) = genCompStep a n + (if n % 2 = 0 then 1 else a) * m := by
  unfold genCompStep
  have hmod : (n + 2 * m) % 2 = n % 2 := by omega
  rw [hmod]
  by_cases hn : n % 2 = 0
  · simp only [hn, ↓reduceIte, one_mul]; omega
  · simp only [hn, ↓reduceIte]
    have hrew : a * (n + 2 * m) + 1 = (a * n + 1) + 2 * (a * m) := by ring
    rw [hrew, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]

theorem genCompOddCount_add_two_pow_mul (a k n m : ℕ) :
    genCompOddCount a k (n + 2 ^ k * m) = genCompOddCount a k n := by
  induction k generalizing n m with
  | zero => simp [genCompOddCount]
  | succ k ih =>
    have hrew : n + 2 ^ (k + 1) * m = n + 2 * (2 ^ k * m) := by rw [pow_succ']; ring
    rw [hrew]
    simp only [genCompOddCount]
    have hmod : (n + 2 * (2 ^ k * m)) % 2 = n % 2 := by omega
    rw [hmod, genCompStep_add_two_mul]
    have hrew2 : genCompStep a n + (if n % 2 = 0 then 1 else a) * (2 ^ k * m) =
        genCompStep a n + 2 ^ k * ((if n % 2 = 0 then 1 else a) * m) := by ring
    rw [hrew2, ih]

theorem genCompIter_add_two_pow_mul (a k n m : ℕ) :
    genCompIter a k (n + 2 ^ k * m) = genCompIter a k n + a ^ genCompOddCount a k n * m := by
  induction k generalizing n m with
  | zero => simp [genCompIter, genCompOddCount]
  | succ k ih =>
    have hrew : n + 2 ^ (k + 1) * m = n + 2 * (2 ^ k * m) := by rw [pow_succ']; ring
    rw [hrew]
    simp only [genCompIter, genCompOddCount]
    rw [genCompStep_add_two_mul]
    have hrew2 : genCompStep a n + (if n % 2 = 0 then 1 else a) * (2 ^ k * m) =
        genCompStep a n + 2 ^ k * ((if n % 2 = 0 then 1 else a) * m) := by ring
    rw [hrew2, ih]
    by_cases hn : n % 2 = 0
    · simp only [hn, ↓reduceIte, one_mul, zero_add]
    · simp only [hn, ↓reduceIte, pow_add, pow_one]; ring

theorem genCompOddCount_mod (a k n : ℕ) :
    genCompOddCount a k (n % 2 ^ k) = genCompOddCount a k n := by
  have hdiv : n = n % 2 ^ k + 2 ^ k * (n / 2 ^ k) := by
    have := Nat.div_add_mod n (2 ^ k); omega
  conv_rhs => rw [hdiv, genCompOddCount_add_two_pow_mul]

theorem genCompOddCount_mod_ge (a : ℕ) {j k : ℕ} (hjk : j ≤ k) (n : ℕ) :
    genCompOddCount a j (n % 2 ^ k) = genCompOddCount a j n := by
  have hdvd : 2 ^ j ∣ 2 ^ k := Nat.pow_dvd_pow 2 hjk
  rw [← genCompOddCount_mod a j (n % 2 ^ k), Nat.mod_mod_of_dvd n hdvd, genCompOddCount_mod]

/-- `k`-step odd-step count of `z ∈ ℤ_[2]` under compressed `a * x + 1`, well-defined via `z.appr k`. -/
noncomputable def genOddCount2 (a k : ℕ) (z : ℤ_[2]) : ℕ :=
  genCompOddCount a k (z.appr k)

/-- Predicate: `z ∈ ℤ_[2]` has a finite `ax + 1` coefficient stopping time `∃ k ≥ 1, a^{o_k(z)} < 2^k`. -/
def HasFiniteGenStop2 (a : ℕ) (z : ℤ_[2]) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ a ^ genOddCount2 a k z < 2 ^ k

/-- `2`-adic `ax + 1` coefficient stopping time `σ_{ax+1}(z)` (`0` when `¬ HasFiniteGenStop2 a z`). -/
noncomputable def genStop2 (a : ℕ) (z : ℤ_[2]) : ℕ :=
  if h : HasFiniteGenStop2 a z then Nat.find h else 0

/-- Exact count `C_k^{(a)}` of residue classes `r < 2^k` with `σ_{ax+1}(r) = k`. -/
noncomputable def genStopCount (a k : ℕ) : ℕ :=
  ((Finset.range (2 ^ k)).filter (fun r : ℕ =>
    HasFiniteGenStop2 a (r : ℤ_[2]) ∧ genStop2 a (r : ℤ_[2]) = k)).card

/-- The stopping-time power function `F_q^{(a)}(z) := q^{σ_{ax+1}(z)}` on `ℤ_[2]`, defined to be `0`
on the divergence set `{σ_{ax+1}(z) = ∞}` so any positive-measure divergence set is `2`-adically invisible! -/
noncomputable def stopPowFunc (a : ℕ) (q : ℚ_[2]) (z : ℤ_[2]) : ℚ_[2] :=
  if h : HasFiniteGenStop2 a z then q ^ (Nat.find h) else 0

/-- Level-`n` cylinder prefix sum `W_n(F_q^{(a)}) = ∑_{k=1}^n C_k^{(a)} (q / 2)^k` in `ℚ_[2]`. -/
noncomputable def volkCylPrefixSum (a : ℕ) (q : ℚ_[2]) (n : ℕ) : ℚ_[2] :=
  ∑ k ∈ Finset.Icc 1 n, (genStopCount a k : ℚ_[2]) * (q / 2) ^ k

/-- Real-valued level-`n` cylinder prefix sum `∑_{k=1}^n C_k^{(a)} (q / 2)^k` in `ℝ`. -/
noncomputable def realCylPrefixSum (a : ℕ) (q : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, (genStopCount a k : ℝ) * (q / 2) ^ k

/-- Standard Schikhof strict (`C^1`) differentiability at `z₀ ∈ ℤ_[2]` with derivative `L ∈ ℚ_[2]`:
difference quotients `(f x - f y) / (x - y)` converge to `L` uniformly as `(x, y) → (z₀, z₀)` (`x ≠ y`). -/
def IsStrictlyDiffAtZ2 (f : ℤ_[2] → ℚ_[2]) (z₀ : ℤ_[2]) (L : ℚ_[2]) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ x y : ℤ_[2], x ≠ y → ‖x - z₀‖ < δ → ‖y - z₀‖ < δ →
      ‖(f x - f y) / ((x : ℚ_[2]) - (y : ℚ_[2])) - L‖ < ε

/-- Pointwise `2`-adic differentiability at `z₀ ∈ ℤ_[2]` with derivative `L ∈ ℚ_[2]`. -/
def HasDerivAtZ2 (f : ℤ_[2] → ℚ_[2]) (z₀ : ℤ_[2]) (L : ℚ_[2]) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ x : ℤ_[2], x ≠ z₀ → ‖x - z₀‖ < δ →
      ‖(f x - f z₀) / ((x : ℚ_[2]) - (z₀ : ℚ_[2])) - L‖ < ε

/-- Global Schikhof `C^1(ℤ_2)` class: strictly differentiable at every `z₀ ∈ ℤ_[2]`. -/
def IsC1OnZ2 (f : ℤ_[2] → ℚ_[2]) : Prop :=
  ∀ z₀ : ℤ_[2], ∃ L : ℚ_[2], IsStrictlyDiffAtZ2 f z₀ L

theorem IsStrictlyDiffAtZ2.hasDerivAtZ2 {f : ℤ_[2] → ℚ_[2]} {z₀ : ℤ_[2]} {L : ℚ_[2]}
    (h : IsStrictlyDiffAtZ2 f z₀ L) : HasDerivAtZ2 f z₀ L := by
  intro ε hε
  obtain ⟨δ, hδ, hxy⟩ := h ε hε
  refine ⟨δ, hδ, fun x hne hx => hxy x z₀ hne hx (by simpa using hδ)⟩

/-! ### `2`-Adic `appr` Locality & Exact Cylinder Invariance -/

theorem appr_natCast_eq_mod (r k : ℕ) : (r : ℤ_[2]).appr k = r % 2 ^ k := by
  have h1 : PadicInt.toZModPow k (r : ℤ_[2]) = ((r : ℤ_[2]).appr k : ZMod (2 ^ k)) :=
    toZModPow_appr (r : ℤ_[2]) k
  have h2 : PadicInt.toZModPow k (r : ℤ_[2]) = (r : ZMod (2 ^ k)) := map_natCast _ r
  rw [h2] at h1
  have hmod : (r : ℤ_[2]).appr k % 2 ^ k = r % 2 ^ k := by
    have hval := congrArg ZMod.val h1.symm
    simpa [ZMod.val_natCast] using hval
  rwa [Nat.mod_eq_of_lt (PadicInt.appr_lt (r : ℤ_[2]) k)] at hmod

theorem genOddCount2_natCast (a k r : ℕ) :
    genOddCount2 a k (r : ℤ_[2]) = genCompOddCount a k r := by
  unfold genOddCount2
  rw [appr_natCast_eq_mod, genCompOddCount_mod]

private theorem padicQ2_norm_sub_le_max (x y : ℚ_[2]) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  have h := IsUltrametricDist.dist_triangle_max x 0 y
  simpa only [dist_eq_norm, sub_zero, zero_sub, norm_neg] using h

private theorem padicQ2_norm_add_le_max (x y : ℚ_[2]) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa only [sub_neg_eq_add, norm_neg] using padicQ2_norm_sub_le_max x (-y)

private theorem padicZ2_norm_sub_le_max (x y : ℤ_[2]) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa only [sub_eq_add_neg, norm_neg] using PadicInt.nonarchimedean x (-y)

theorem appr_eq_of_norm_sub_le {x y : ℤ_[2]} {n k : ℕ} (hkn : k ≤ n)
    (hxy : ‖x - y‖ ≤ (1 / 2 : ℝ) ^ n) : x.appr k = y.appr k := by
  have hle_k : ‖x - y‖ ≤ (2 : ℝ) ^ (-k : ℤ) := by
    have hpow : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hkn
    have hrew : (2 : ℝ) ^ (-k : ℤ) = (1 / 2 : ℝ) ^ k := by
      rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    linarith only [hxy, hpow, hrew]
  have hmem := (PadicInt.norm_le_pow_iff_mem_span_pow (p := 2) (x - y) k).mp hle_k
  have hdvd : (2 : ℤ_[2]) ^ k ∣ (x - y) := Ideal.mem_span_singleton.mp hmem
  have hz : PadicInt.toZModPow k x = PadicInt.toZModPow k y :=
    two_pow_dvd_iff_toZModPow.mp hdvd
  rw [toZModPow_appr, toZModPow_appr] at hz
  have hval := congrArg ZMod.val hz
  simp only [ZMod.val_natCast, Nat.mod_eq_of_lt (PadicInt.appr_lt x k),
    Nat.mod_eq_of_lt (PadicInt.appr_lt y k)] at hval
  exact hval

theorem genOddCount2_eq_of_norm_sub_le (a : ℕ) {x y : ℤ_[2]} {n k : ℕ} (hkn : k ≤ n)
    (hxy : ‖x - y‖ ≤ (1 / 2 : ℝ) ^ n) : genOddCount2 a k x = genOddCount2 a k y := by
  unfold genOddCount2
  rw [appr_eq_of_norm_sub_le hkn hxy]

theorem norm_sub_natCast_add_two_pow_mul (n r m : ℕ) :
    ‖(((r + 2 ^ n * m : ℕ) : ℤ_[2]) - (r : ℤ_[2]))‖ ≤ (1 / 2 : ℝ) ^ n := by
  have hrew : (((r + 2 ^ n * m : ℕ) : ℤ_[2]) - (r : ℤ_[2])) = (2 : ℤ_[2]) ^ n * (m : ℤ_[2]) := by
    push_cast; ring
  rw [hrew, norm_mul, norm_pow, show ‖(2 : ℤ_[2])‖ = (1 / 2 : ℝ) by
    simpa [one_div] using (PadicInt.norm_p (p := 2))]
  have hm : ‖(m : ℤ_[2])‖ ≤ 1 := PadicInt.norm_le_one _
  calc (1 / 2 : ℝ) ^ n * ‖(m : ℤ_[2])‖ ≤ (1 / 2 : ℝ) ^ n * 1 :=
        mul_le_mul_of_nonneg_left hm (by positivity)
    _ = (1 / 2 : ℝ) ^ n := mul_one _

/-- Exact `2`-adic cylinder locality of `genStop2`: if `‖x - y‖ ≤ (1 / 2)^n` and `x` stops at
`k ≤ n`, then `y` ALSO stops at the EXACT SAME step `k`! -/
theorem genStop2_eq_of_norm_sub_le (a : ℕ) {x y : ℤ_[2]} {n : ℕ}
    (hxy : ‖x - y‖ ≤ (1 / 2 : ℝ) ^ n)
    (hx : HasFiniteGenStop2 a x) (hle : genStop2 a x ≤ n) :
    HasFiniteGenStop2 a y ∧ genStop2 a y = genStop2 a x := by
  set k := Nat.find hx
  have hk_eq : genStop2 a x = k := by unfold genStop2; simp only [hx, ↓reduceDIte]; rfl
  have hkn : k ≤ n := hk_eq ▸ hle
  have hspec : 1 ≤ k ∧ a ^ genOddCount2 a k x < 2 ^ k := Nat.find_spec hx
  have hy_at_k : 1 ≤ k ∧ a ^ genOddCount2 a k y < 2 ^ k := by
    rw [← genOddCount2_eq_of_norm_sub_le a hkn hxy]
    exact hspec
  have hy : HasFiniteGenStop2 a y := ⟨k, hy_at_k⟩
  refine ⟨hy, ?_⟩
  rw [hk_eq, genStop2]; simp only [hy, ↓reduceDIte]
  apply le_antisymm
  · exact Nat.find_min' hy hy_at_k
  · by_contra hlt
    push Not at hlt
    have hm := Nat.find_spec hy
    have hmn : Nat.find hy ≤ n := le_trans (le_of_lt hlt) hkn
    have hxm : 1 ≤ Nat.find hy ∧ a ^ genOddCount2 a (Nat.find hy) x < 2 ^ Nat.find hy := by
      rw [genOddCount2_eq_of_norm_sub_le a hmn hxy]
      exact hm
    exact Nat.find_min hx hlt hxm

/-- **Master Ultrametric Difference Estimate for `F_q^{(a)}` (ALL `a : ℕ`, ALL `‖q‖ ≤ r ≤ 1`)**:
Whenever `‖x - y‖ ≤ (1 / 2)^n`, `‖F_q^{(a)}(x) - F_q^{(a)}(y)‖ ≤ r^(n + 1)` — completely
unaffected by any positive-measure divergence set `{σ_{ax+1} = ∞}` because `F_q^{(a)} = 0` there! -/
theorem norm_stopPowFunc_sub_le {a : ℕ} {q : ℚ_[2]} {r : ℝ} (hq : ‖q‖ ≤ r) (hr1 : r ≤ 1)
    {n : ℕ} {x y : ℤ_[2]} (hxy : ‖x - y‖ ≤ (1 / 2 : ℝ) ^ n) :
    ‖stopPowFunc a q x - stopPowFunc a q y‖ ≤ r ^ (n + 1) := by
  have hr0 : 0 ≤ r := le_trans (norm_nonneg q) hq
  by_cases hx : HasFiniteGenStop2 a x ∧ genStop2 a x ≤ n
  · obtain ⟨hy, hy_eq⟩ := genStop2_eq_of_norm_sub_le a hxy hx.1 hx.2
    have hfx : stopPowFunc a q x = q ^ genStop2 a x := by
      unfold stopPowFunc genStop2; simp only [hx.1, ↓reduceDIte]
    have hfy : stopPowFunc a q y = q ^ genStop2 a y := by
      unfold stopPowFunc genStop2; simp only [hy, ↓reduceDIte]
    rw [hfx, hfy, hy_eq, sub_self, norm_zero]
    exact pow_nonneg hr0 (n + 1)
  · have hnx : ‖stopPowFunc a q x‖ ≤ r ^ (n + 1) := by
      unfold stopPowFunc
      by_cases hfx : HasFiniteGenStop2 a x
      · simp only [hfx, ↓reduceDIte]
        have hgt : n + 1 ≤ Nat.find hfx := by
          have : ¬ genStop2 a x ≤ n := fun h => hx ⟨hfx, h⟩
          unfold genStop2 at this; simp only [hfx, ↓reduceDIte] at this; omega
        rw [norm_pow]
        exact le_trans (pow_le_pow_left₀ (norm_nonneg q) hq _)
          (pow_le_pow_of_le_one hr0 hr1 hgt)
      · simp only [hfx, ↓reduceDIte, norm_zero]; exact pow_nonneg hr0 (n + 1)
    have hny : ‖stopPowFunc a q y‖ ≤ r ^ (n + 1) := by
      unfold stopPowFunc
      by_cases hfy : HasFiniteGenStop2 a y
      · simp only [hfy, ↓reduceDIte]
        have hgt : n + 1 ≤ Nat.find hfy := by
          by_contra hle
          push Not at hle
          have hyx : ‖y - x‖ ≤ (1 / 2 : ℝ) ^ n := by rw [norm_sub_rev]; exact hxy
          have hyle : genStop2 a y ≤ n := by unfold genStop2; simp only [hfy, ↓reduceDIte]; omega
          obtain ⟨hfx, hxeq⟩ := genStop2_eq_of_norm_sub_le a hyx hfy hyle
          exact hx ⟨hfx, hxeq ▸ hyle⟩
        rw [norm_pow]
        exact le_trans (pow_le_pow_left₀ (norm_nonneg q) hq _)
          (pow_le_pow_of_le_one hr0 hr1 hgt)
      · simp only [hfy, ↓reduceDIte, norm_zero]; exact pow_nonneg hr0 (n + 1)
    exact le_trans (padicQ2_norm_sub_le_max _ _) (max_le hnx hny)

/-- **Universal Quadratic-Vanishing Bound for `q ∈ 4 ℤ_[2]` (`‖q‖ ≤ 1 / 4`)**:
For EVERY `a : ℕ`, EVERY `q : ℚ_[2]` with `‖q‖ ≤ 1 / 4`, and ALL `x, y : ℤ_[2]`:
`‖F_q^{(a)}(x) - F_q^{(a)}(y)‖ ≤ (1 / 4) * ‖x - y‖ ^ 2`! -/
theorem norm_stopPowFunc_sub_le_sq_of_norm_le_quarter {a : ℕ} {q : ℚ_[2]}
    (hq : ‖q‖ ≤ (1 / 4 : ℝ)) (x y : ℤ_[2]) :
    ‖stopPowFunc a q x - stopPowFunc a q y‖ ≤ (1 / 4 : ℝ) * ‖x - y‖ ^ 2 := by
  by_cases hxy : x = y
  · subst hxy; simp
  · have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
    set n : ℕ := (x - y).valuation
    have hnorm : ‖x - y‖ = (1 / 2 : ℝ) ^ n := by
      rw [PadicInt.norm_eq_zpow_neg_valuation hne]
      dsimp only [n]
      simp only [Nat.cast_ofNat, zpow_neg, zpow_natCast, one_div, inv_pow]
    have hle := norm_stopPowFunc_sub_le (a := a) hq (by norm_num) (n := n) (le_of_eq hnorm)
    have hrew : (1 / 4 : ℝ) ^ (n + 1) = (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ n) ^ 2 := by
      rw [pow_succ', ← pow_mul, mul_comm n 2, pow_mul]
      norm_num
    rw [hrew, ← hnorm] at hle
    exact hle

/-- **Universal `C^1(ℤ_2)` & Zero-Derivative Theorem (`[CF3]` + `[CG2]`)**:
For EVERY `a : ℕ` (including `3x + 1` AND supercritical `5x + 1, 7x + 1, ...` where `p_∞(a) > 0`!)
and EVERY `q ∈ ℚ_[2]` with `‖q‖ ≤ 1 / 4` (`q ∈ 4 ℤ_[2]`), `F_q^{(a)}` is strictly `C^1` on `ℤ_[2]`
with derivative identically `0` at EVERY point `z₀ ∈ ℤ_[2]`! -/
theorem stopPowFunc_isStrictlyDiffAtZ2_zero (a : ℕ) {q : ℚ_[2]} (hq : ‖q‖ ≤ (1 / 4 : ℝ))
    (z₀ : ℤ_[2]) : IsStrictlyDiffAtZ2 (stopPowFunc a q) z₀ 0 := by
  intro ε hε
  refine ⟨ε, hε, fun x y hxy hx hy => ?_⟩
  have hnorm_eq : ‖(x : ℚ_[2]) - (y : ℚ_[2])‖ = ‖x - y‖ := by
    rw [← PadicInt.coe_sub, PadicInt.norm_def]
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hxy_lt : ‖x - y‖ < ε := by
    have hrew : x - y = (x - z₀) - (y - z₀) := by ring
    rw [hrew]
    exact lt_of_le_of_lt (padicZ2_norm_sub_le_max _ _) (max_lt hx hy)
  rw [sub_zero, norm_div, hnorm_eq]
  have hbd := norm_stopPowFunc_sub_le_sq_of_norm_le_quarter (a := a) hq x y
  calc ‖stopPowFunc a q x - stopPowFunc a q y‖ / ‖x - y‖
      ≤ ((1 / 4 : ℝ) * ‖x - y‖ ^ 2) / ‖x - y‖ := div_le_div_of_nonneg_right hbd hpos.le
    _ = (1 / 4 : ℝ) * ‖x - y‖ := by field_simp [hpos.ne']
    _ < ε := by linarith only [hxy_lt, hpos]

theorem stopPowFunc_isC1OnZ2 (a : ℕ) {q : ℚ_[2]} (hq : ‖q‖ ≤ (1 / 4 : ℝ)) :
    IsC1OnZ2 (stopPowFunc a q) :=
  fun z₀ => ⟨0, stopPowFunc_isStrictlyDiffAtZ2_zero a hq z₀⟩

/-! ### Exact Van Der Put Increment Identity & Universal Supercritical Volkenborn Integrability -/

private theorem sum_range_two_pow_succ_split {M : Type*} [AddCommMonoid M] (n : ℕ) (g : ℕ → M) :
    ∑ r ∈ Finset.range (2 ^ (n + 1)), g r =
      (∑ r ∈ Finset.range (2 ^ n), g r) + ∑ r ∈ Finset.range (2 ^ n), g (r + 2 ^ n) := by
  rw [show (2 : ℕ) ^ (n + 1) = 2 ^ n + 2 ^ n by rw [pow_succ]; ring, Finset.sum_range_add]
  congr 1
  exact Finset.sum_congr rfl fun r _ => by rw [add_comm]

/-- **Exact 1-Line Van Der Put Increment Identity (`[CF3]`)**:
For EVERY `f : ℤ_[2] → ℚ_[2]` and EVERY `n : ℕ`:
`volkSum f (n + 1) - volkSum f n = 2^{-(n+1)} * ∑_{r < 2^n} (f(r + 2^n) - f(r))`. -/
theorem volkSum_succ_sub_eq_vanDerPut (f : ℤ_[2] → ℚ_[2]) (n : ℕ) :
    volkSum f (n + 1) - volkSum f n =
      ((2 : ℚ_[2]) ^ (n + 1))⁻¹ *
        ∑ r ∈ Finset.range (2 ^ n), (f ((r + 2 ^ n : ℕ) : ℤ_[2]) - f (r : ℤ_[2])) := by
  unfold volkSum
  rw [sum_range_two_pow_succ_split, Finset.sum_sub_distrib, pow_succ, mul_inv]
  have h2ne : (2 : ℚ_[2]) ≠ 0 := by exact_mod_cast (by decide : (2 : ℕ) ≠ 0)
  have hpne : (2 : ℚ_[2]) ^ n ≠ 0 := pow_ne_zero n h2ne
  field_simp [h2ne, hpne]
  ring

/-- Lifting cardinality identity: for `1 ≤ k ≤ n`, the set of `r < 2^n` stopping at exact step `k`
has cardinality `genStopCount a k * 2 ^ (n - k)`. -/
theorem card_filter_genStop2_eq_lift (a : ℕ) {k n : ℕ} (_hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ((Finset.range (2 ^ n)).filter (fun r : ℕ =>
        HasFiniteGenStop2 a (r : ℤ_[2]) ∧ genStop2 a (r : ℤ_[2]) = k)).card =
      genStopCount a k * 2 ^ (n - k) := by
  set S_k := (Finset.range (2 ^ k)).filter (fun r : ℕ =>
      HasFiniteGenStop2 a (r : ℤ_[2]) ∧ genStop2 a (r : ℤ_[2]) = k)
  set S_n := (Finset.range (2 ^ n)).filter (fun r : ℕ =>
      HasFiniteGenStop2 a (r : ℤ_[2]) ∧ genStop2 a (r : ℤ_[2]) = k)
  change S_n.card = S_k.card * 2 ^ (n - k)
  rw [← Finset.card_range (2 ^ (n - k)), ← Finset.card_product]
  refine Finset.card_bij (fun r _ => (r % 2 ^ k, r / 2 ^ k)) ?_ ?_ ?_
  · intro r hr
    simp only [S_n, Finset.mem_filter, Finset.mem_range] at hr
    simp only [Finset.mem_product, S_k, Finset.mem_filter, Finset.mem_range]
    have hpow_pos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hmul : 2 ^ k * 2 ^ (n - k) = 2 ^ n := by rw [← pow_add, Nat.add_sub_cancel' hkn]
    have hdiv_lt : r / 2 ^ k < 2 ^ (n - k) := by
      rw [Nat.div_lt_iff_lt_mul hpow_pos]
      linarith only [hr.1, hmul]
    have hsub : r = r % 2 ^ k + 2 ^ k * (r / 2 ^ k) := (Nat.mod_add_div r (2 ^ k)).symm
    have hnorm : ‖((r : ℤ_[2]) - ((r % 2 ^ k : ℕ) : ℤ_[2]))‖ ≤ (1 / 2 : ℝ) ^ k := by
      have h := norm_sub_natCast_add_two_pow_mul k (r % 2 ^ k) (r / 2 ^ k)
      rwa [← hsub] at h
    have hloc := genStop2_eq_of_norm_sub_le a hnorm hr.2.1 (le_of_eq hr.2.2)
    exact ⟨⟨Nat.mod_lt r hpow_pos, hloc.1, hloc.2.trans hr.2.2⟩, hdiv_lt⟩
  · intro r1 _ r2 _ heq
    have h1 : r1 % 2 ^ k = r2 % 2 ^ k := congrArg Prod.fst heq
    have h2 : r1 / 2 ^ k = r2 / 2 ^ k := congrArg Prod.snd heq
    rw [← Nat.mod_add_div r1 (2 ^ k), ← Nat.mod_add_div r2 (2 ^ k), h1, h2]
  · intro p hp
    simp only [Finset.mem_product, S_k, Finset.mem_filter, Finset.mem_range] at hp
    refine ⟨p.1 + 2 ^ k * p.2, ?_, ?_⟩
    · simp only [S_n, Finset.mem_filter, Finset.mem_range]
      have hmul : 2 ^ k * 2 ^ (n - k) = 2 ^ n := by rw [← pow_add, Nat.add_sub_cancel' hkn]
      have hlt : p.1 + 2 ^ k * p.2 < 2 ^ n := by
        have h1 : p.2 + 1 ≤ 2 ^ (n - k) := hp.2
        have h2 : 2 ^ k * p.2 + 2 ^ k ≤ 2 ^ n := by
          calc 2 ^ k * p.2 + 2 ^ k = 2 ^ k * (p.2 + 1) := by ring
            _ ≤ 2 ^ k * 2 ^ (n - k) := Nat.mul_le_mul_left _ h1
            _ = 2 ^ n := hmul
        omega
      have hnorm : ‖(((p.1 : ℕ) : ℤ_[2]) - ((p.1 + 2 ^ k * p.2 : ℕ) : ℤ_[2]))‖ ≤ (1 / 2 : ℝ) ^ k := by
        rw [norm_sub_rev]
        exact norm_sub_natCast_add_two_pow_mul k p.1 p.2
      have hloc := genStop2_eq_of_norm_sub_le a hnorm hp.1.2.1 (le_of_eq hp.1.2.2)
      exact ⟨hlt, hloc.1, hloc.2.trans hp.1.2.2⟩
    · have hpow_pos : 0 < 2 ^ k := Nat.two_pow_pos k
      ext
      · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.1.1]
      · simp [Nat.add_mul_div_left _ _ hpow_pos, Nat.div_eq_of_lt hp.1.1]

/-- Helper: ultrametric bound on a finite sum in `ℚ_[2]`. -/
theorem norm_sum_le_of_forall_Q2 {ι : Type*} (s : Finset ι) (f : ι → ℚ_[2]) {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ i ∈ s, ‖f i‖ ≤ B) : ‖∑ i ∈ s, f i‖ ≤ B := by
  induction s using Finset.cons_induction with
  | empty => simpa using hB
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    have h1 : ‖f a‖ ≤ B := hf a (Finset.mem_cons_self a s)
    have h2 : ‖∑ i ∈ s, f i‖ ≤ B := ih fun i hi => hf i (Finset.mem_cons_of_mem hi)
    exact le_trans (padicQ2_norm_add_le_max _ _) (max_le h1 h2)

/-- **Exact Volkenborn-vs-Cylinder Tail Bound (ALL `a : ℕ`, ALL `‖q‖ ≤ 1`, ALL `n : ℕ`)**:
`‖volkSum (stopPowFunc a q) n - volkCylPrefixSum a q n‖ ≤ 2^n * ‖q‖^(n + 1)`!
In particular for `‖q‖ ≤ 1 / 4` (`q ∈ 4 ℤ_[2]`): `‖V_n - W_n‖ ≤ (1 / 2)^{n + 2}` (`v_2 ≥ n + 2`)! -/
theorem norm_volkSum_sub_cylPrefixSum_le (a : ℕ) {q : ℚ_[2]} (hq : ‖q‖ ≤ 1) (n : ℕ) :
    ‖volkSum (stopPowFunc a q) n - volkCylPrefixSum a q n‖ ≤ (2 : ℝ) ^ n * ‖q‖ ^ (n + 1) := by
  set stopped := (Finset.range (2 ^ n)).filter (fun r : ℕ =>
    HasFiniteGenStop2 a (r : ℤ_[2]) ∧ genStop2 a (r : ℤ_[2]) ≤ n)
  set rem := (Finset.range (2 ^ n)).filter (fun r : ℕ =>
    ¬ (HasFiniteGenStop2 a (r : ℤ_[2]) ∧ genStop2 a (r : ℤ_[2]) ≤ n))
  have hsplit : ∑ r ∈ Finset.range (2 ^ n), stopPowFunc a q (r : ℤ_[2]) =
      (∑ r ∈ stopped, stopPowFunc a q (r : ℤ_[2])) + ∑ r ∈ rem, stopPowFunc a q (r : ℤ_[2]) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  -- Evaluate the stopped sum exactly via fiberwise decomposition over k ∈ [1, n]
  have hstopped_eq :
      ((2 : ℚ_[2]) ^ n)⁻¹ * ∑ r ∈ stopped, stopPowFunc a q (r : ℤ_[2]) =
        volkCylPrefixSum a q n := by
    have hmaps : ∀ r ∈ stopped, genStop2 a (r : ℤ_[2]) ∈ Finset.Icc 1 n := by
      intro r hr
      simp only [stopped, Finset.mem_filter, Finset.mem_range] at hr
      simp only [Finset.mem_Icc]
      refine ⟨?_, hr.2.2⟩
      unfold genStop2; simp only [hr.2.1, ↓reduceDIte]; exact (Nat.find_spec hr.2.1).1
    have hfib := Finset.sum_fiberwise_of_maps_to hmaps (fun r => stopPowFunc a q (r : ℤ_[2]))
    rw [← hfib, Finset.mul_sum]
    unfold volkCylPrefixSum
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_Icc] at hk
    have hset : stopped.filter (fun r : ℕ => genStop2 a (r : ℤ_[2]) = k) =
        (Finset.range (2 ^ n)).filter (fun r : ℕ =>
          HasFiniteGenStop2 a (r : ℤ_[2]) ∧ genStop2 a (r : ℤ_[2]) = k) := by
      ext r; simp only [stopped, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨⟨hr, hfin, _⟩, rfl⟩; exact ⟨hr, hfin, rfl⟩
      · rintro ⟨hr, hfin, hkeq⟩; exact ⟨⟨hr, hfin, hkeq ▸ hk.2⟩, hkeq⟩
    have hconst : ∀ r ∈ stopped.filter (fun r : ℕ => genStop2 a (r : ℤ_[2]) = k),
        stopPowFunc a q (r : ℤ_[2]) = q ^ k := by
      intro r hr
      rw [hset] at hr
      simp only [Finset.mem_filter] at hr
      unfold stopPowFunc; simp only [hr.2.1, ↓reduceDIte]
      have : Nat.find hr.2.1 = k := by
        have h := hr.2.2; unfold genStop2 at h; simpa only [hr.2.1, ↓reduceDIte] using h
      rw [this]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hset,
      card_filter_genStop2_eq_lift a hk.1 hk.2, nsmul_eq_mul]
    have h2ne : (2 : ℚ_[2]) ≠ 0 := by exact_mod_cast (by decide : (2 : ℕ) ≠ 0)
    have hpow : (2 : ℚ_[2]) ^ n = (2 : ℚ_[2]) ^ k * (2 : ℚ_[2]) ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hk.2]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hpow, div_pow]
    field_simp [h2ne, pow_ne_zero k h2ne, pow_ne_zero (n - k) h2ne]
  have hdiff : volkSum (stopPowFunc a q) n - volkCylPrefixSum a q n =
      ((2 : ℚ_[2]) ^ n)⁻¹ * ∑ r ∈ rem, stopPowFunc a q (r : ℤ_[2]) := by
    unfold volkSum
    rw [hsplit, mul_add, hstopped_eq]
    ring
  rw [hdiff, norm_mul, norm_inv, norm_two_pow_Q2, one_div, inv_pow, inv_inv]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine norm_sum_le_of_forall_Q2 rem _ (by positivity) fun r hr => ?_
  simp only [rem, Finset.mem_filter] at hr
  unfold stopPowFunc
  by_cases hfin : HasFiniteGenStop2 a (r : ℤ_[2])
  · simp only [hfin, ↓reduceDIte, norm_pow]
    have hge : n + 1 ≤ Nat.find hfin := by
      have : ¬ genStop2 a (r : ℤ_[2]) ≤ n := fun h => hr.2 ⟨hfin, h⟩
      unfold genStop2 at this; simp only [hfin, ↓reduceDIte] at this; omega
    exact pow_le_pow_of_le_one (norm_nonneg q) hq hge
  · simp only [hfin, ↓reduceDIte, norm_zero]; positivity

theorem norm_volkSum_sub_cylPrefixSum_le_of_quarter (a : ℕ) {q : ℚ_[2]}
    (hq : ‖q‖ ≤ (1 / 4 : ℝ)) (n : ℕ) :
    ‖volkSum (stopPowFunc a q) n - volkCylPrefixSum a q n‖ ≤ (1 / 2 : ℝ) ^ (n + 2) := by
  have h := norm_volkSum_sub_cylPrefixSum_le a (le_trans hq (by norm_num)) n
  have hqpow : ‖q‖ ^ (n + 1) ≤ (1 / 4 : ℝ) ^ (n + 1) :=
    pow_le_pow_left₀ (norm_nonneg q) hq (n + 1)
  calc ‖volkSum (stopPowFunc a q) n - volkCylPrefixSum a q n‖
      ≤ (2 : ℝ) ^ n * ‖q‖ ^ (n + 1) := h
    _ ≤ (2 : ℝ) ^ n * (1 / 4 : ℝ) ^ (n + 1) := mul_le_mul_of_nonneg_left hqpow (by positivity)
    _ = (1 / 2 : ℝ) ^ (n + 2) := by
        rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) * (1 / 2 : ℝ) by norm_num, mul_pow]
        have h1 : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
        rw [pow_succ, pow_succ, pow_succ]
        linear_combination ((1 / 2 : ℝ) ^ n * (1 / 4 : ℝ)) * h1

/-- Exact ultrametric Cauchy sequence for `volkCylPrefixSum a q` whenever `‖q‖ ≤ 1 / 4`. -/
theorem cauchySeq_volkCylPrefixSum (a : ℕ) {q : ℚ_[2]} (hq : ‖q‖ ≤ (1 / 4 : ℝ)) :
    CauchySeq (volkCylPrefixSum a q) := by
  have hq2 : ‖q / 2‖ ≤ (1 / 2 : ℝ) := by
    rw [norm_div, norm_two_Q2]; linarith only [hq]
  refine cauchySeq_of_le_geometric (1 / 2 : ℝ) 1 (by norm_num) fun n => ?_
  rw [dist_eq_norm, norm_sub_rev]
  unfold volkCylPrefixSum
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : n + 1 ∉ Finset.Icc 1 n := by simp
  rw [hIcc, Finset.sum_insert hnotmem, add_sub_cancel_right, norm_mul, norm_pow]
  have hnat : ‖(genStopCount a (n + 1) : ℚ_[2])‖ ≤ 1 := by
    have : (genStopCount a (n + 1) : ℚ_[2]) = ((genStopCount a (n + 1) : ℤ_[2]) : ℚ_[2]) := by
      simp
    rw [this, ← PadicInt.norm_def]
    exact PadicInt.norm_le_one _
  calc ‖(genStopCount a (n + 1) : ℚ_[2])‖ * ‖q / 2‖ ^ (n + 1)
      ≤ 1 * (1 / 2 : ℝ) ^ (n + 1) :=
        mul_le_mul hnat (pow_le_pow_left₀ (norm_nonneg _) hq2 _) (by positivity) (by norm_num)
    _ ≤ 1 * (1 / 2 : ℝ) ^ n := by
        rw [one_mul, one_mul, pow_succ]
        have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
        linarith only [this]

/-- **Universal Supercritical `ax + 1` Volkenborn Integrability Theorem (`[CF3]` + `[CG2]`)**:
For EVERY `a : ℕ` (including `3x + 1` AND supercritical `5x + 1, 7x + 1, ...` where `p_∞(a) > 0`!)
and EVERY `q ∈ ℚ_[2]` with `‖q‖ ≤ 1 / 4` (`q ∈ 4 ℤ_[2]`), there exists a unique `I ∈ ℚ_[2]` such that:
1. `volkCylPrefixSum a q n → I` in `ℚ_[2]`,
2. `HasVolkenbornIntegral (stopPowFunc a q) I` (i.e., `volkSum (stopPowFunc a q) n → I`),
3. `‖I‖ ≤ ‖q / 2‖` (so `I ∈ (q / 2) ℤ_[2]`), and
4. `IsC1OnZ2 (stopPowFunc a q)` with strict derivative `0` everywhere! -/
theorem hasVolkenbornIntegral_stopPowFunc (a : ℕ) {q : ℚ_[2]} (hq : ‖q‖ ≤ (1 / 4 : ℝ)) :
    ∃ I : ℚ_[2],
      Tendsto (volkCylPrefixSum a q) atTop (nhds I) ∧
      HasVolkenbornIntegral (stopPowFunc a q) I ∧
      ‖I‖ ≤ ‖q / 2‖ ∧
      ∀ z₀ : ℤ_[2], IsStrictlyDiffAtZ2 (stopPowFunc a q) z₀ 0 := by
  obtain ⟨I, hI⟩ := cauchySeq_tendsto_of_complete (cauchySeq_volkCylPrefixSum a hq)
  have hdiff_zero : Tendsto (fun n => volkSum (stopPowFunc a q) n - volkCylPrefixSum a q n)
      atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hhi : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 2)) atTop (nhds 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_const ((1 / 2 : ℝ) ^ 2)
      simp only [zero_mul] at this
      exact this.congr fun n => by rw [pow_add]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi
      (fun n => norm_nonneg _) (norm_volkSum_sub_cylPrefixSum_le_of_quarter a hq)
  have hvolk : HasVolkenbornIntegral (stopPowFunc a q) I := by
    unfold HasVolkenbornIntegral
    have hadd := hdiff_zero.add hI
    rw [zero_add] at hadd
    exact hadd.congr fun n => by ring
  have hnorm_le : ‖I‖ ≤ ‖q / 2‖ := by
    have hq2_le1 : ‖q / 2‖ ≤ 1 := by rw [norm_div, norm_two_Q2]; linarith only [hq]
    have hW_le : ∀ n : ℕ, ‖volkCylPrefixSum a q n‖ ≤ ‖q / 2‖ := by
      intro n
      refine norm_sum_le_of_forall_Q2 _ _ (norm_nonneg _) fun k hk => ?_
      simp only [Finset.mem_Icc] at hk
      rw [norm_mul, norm_pow]
      have hnat : ‖(genStopCount a k : ℚ_[2])‖ ≤ 1 := by
        have : (genStopCount a k : ℚ_[2]) = ((genStopCount a k : ℤ_[2]) : ℚ_[2]) := by simp
        rw [this, ← PadicInt.norm_def]
        exact PadicInt.norm_le_one _
      have hpow : ‖q / 2‖ ^ k ≤ ‖q / 2‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg _) hq2_le1 hk.1
      rw [pow_one] at hpow
      calc ‖(genStopCount a k : ℚ_[2])‖ * ‖q / 2‖ ^ k
          ≤ 1 * ‖q / 2‖ := mul_le_mul hnat hpow (by positivity) (by norm_num)
        _ = ‖q / 2‖ := one_mul _
    exact le_of_tendsto hI.norm (Eventually.of_forall hW_le)
  exact ⟨I, hI, hvolk, hnorm_le, stopPowFunc_isStrictlyDiffAtZ2_zero a hq⟩

/-- Exact real stopping-mass sum bound: `∑_{k=1}^n C_k^{(a)} / 2^k ≤ 1` for ALL `a, n : ℕ`. -/
theorem sum_genStopCount_div_two_pow_le_one (a n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (genStopCount a k : ℝ) / (2 : ℝ) ^ k ≤ 1 := by
  have hmaps : ∀ r ∈ (Finset.range (2 ^ n)).filter (fun r : ℕ =>
      HasFiniteGenStop2 a (r : ℤ_[2]) ∧ genStop2 a (r : ℤ_[2]) ≤ n),
      genStop2 a (r : ℤ_[2]) ∈ Finset.Icc 1 n := by
    intro r hr
    simp only [Finset.mem_filter] at hr
    simp only [Finset.mem_Icc]
    refine ⟨?_, hr.2.2⟩
    unfold genStop2; simp only [hr.2.1, ↓reduceDIte]; exact (Nat.find_spec hr.2.1).1
  have hsum_card :
      ∑ k ∈ Finset.Icc 1 n, genStopCount a k * 2 ^ (n - k) ≤ 2 ^ n := by
    have hfib := Finset.card_eq_sum_card_fiberwise hmaps
    have hle : ((Finset.range (2 ^ n)).filter (fun r : ℕ =>
        HasFiniteGenStop2 a (r : ℤ_[2]) ∧ genStop2 a (r : ℤ_[2]) ≤ n)).card ≤ 2 ^ n := by
      calc _ ≤ (Finset.range (2 ^ n)).card := Finset.card_filter_le _ _
        _ = 2 ^ n := Finset.card_range _
    rw [hfib] at hle
    have heq : ∑ k ∈ Finset.Icc 1 n,
        (((Finset.range (2 ^ n)).filter (fun r : ℕ =>
          HasFiniteGenStop2 a (r : ℤ_[2]) ∧ genStop2 a (r : ℤ_[2]) ≤ n)).filter
          (fun r : ℕ => genStop2 a (r : ℤ_[2]) = k)).card =
        ∑ k ∈ Finset.Icc 1 n, genStopCount a k * 2 ^ (n - k) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_Icc] at hk
      have hset : ((Finset.range (2 ^ n)).filter (fun r : ℕ =>
          HasFiniteGenStop2 a (r : ℤ_[2]) ∧ genStop2 a (r : ℤ_[2]) ≤ n)).filter
          (fun r : ℕ => genStop2 a (r : ℤ_[2]) = k) =
          (Finset.range (2 ^ n)).filter (fun r : ℕ =>
            HasFiniteGenStop2 a (r : ℤ_[2]) ∧ genStop2 a (r : ℤ_[2]) = k) := by
        ext r; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨hr, hfin, _⟩, rfl⟩; exact ⟨hr, hfin, rfl⟩
        · rintro ⟨hr, hfin, hkeq⟩; exact ⟨⟨hr, hfin, hkeq ▸ hk.2⟩, hkeq⟩
      rw [hset, card_filter_genStop2_eq_lift a hk.1 hk.2]
    rwa [heq] at hle
  have hcast : (∑ k ∈ Finset.Icc 1 n, (genStopCount a k : ℝ) * (2 : ℝ) ^ (n - k)) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast hsum_card
  have hdiv : ∑ k ∈ Finset.Icc 1 n, (genStopCount a k : ℝ) / (2 : ℝ) ^ k =
      (∑ k ∈ Finset.Icc 1 n, (genStopCount a k : ℝ) * (2 : ℝ) ^ (n - k)) / (2 : ℝ) ^ n := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_Icc] at hk
    have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ k * (2 : ℝ) ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hk.2]
    rw [hpow]
    field_simp
  rw [hdiv, div_le_one (by positivity)]
  exact hcast

/-- **Archimedean–`2`-Adic Simultaneous Convergence Bridge at `q = 4 / 5` (`[CF3]` + `[CG2]`)**:
For EVERY `a : ℕ` (including BOTH `3x + 1` AND supercritical `5x + 1`!), the exact same cylinder
series `∑_{k ≥ 1} C_k^{(a)} (2 / 5)^k` converges SIMULTANEOUSLY:
1. in `ℚ_[2]` to the exact Volkenborn integral `I_p = ∫_{ℤ_2} (4 / 5)^{σ_{ax+1}(z)} dz`
   (with `‖I_p‖ ≤ 1 / 2` and `F_{4/5}^{(a)} ∈ C^1(ℤ_2)` with derivative `0`), AND
2. in `ℝ` to `I_ℝ = sSup_n realCylPrefixSum a (4 / 5) n ∈ [0, 1]`! -/
theorem stopPowFunc_four_fifths_real_and_padic_bridge (a : ℕ) :
    (‖(4 / 5 : ℚ_[2])‖ = (1 / 4 : ℝ)) ∧
    (∃ I_p : ℚ_[2],
      Tendsto (volkCylPrefixSum a (4 / 5 : ℚ_[2])) atTop (nhds I_p) ∧
      HasVolkenbornIntegral (stopPowFunc a (4 / 5 : ℚ_[2])) I_p ∧
      ‖I_p‖ ≤ (1 / 2 : ℝ) ∧
      IsC1OnZ2 (stopPowFunc a (4 / 5 : ℚ_[2]))) ∧
    (∃ I_R : ℝ, 0 ≤ I_R ∧ I_R ≤ 1 ∧
      Tendsto (realCylPrefixSum a (4 / 5 : ℝ)) atTop (nhds I_R)) := by
  have hnorm5 : ‖(5 : ℚ_[2])‖ = 1 := by
    have hZ : ‖((5 : ℕ) : ℤ_[2])‖ = 1 :=
      (PadicInt.norm_natCast_eq_one_iff (p := 2)).mpr (by decide : Nat.Coprime 2 5)
    rw [PadicInt.norm_def, PadicInt.coe_natCast] at hZ
    simpa only [Nat.cast_ofNat] using hZ
  have hnorm45 : ‖(4 / 5 : ℚ_[2])‖ = (1 / 4 : ℝ) := by
    rw [norm_div, show (4 : ℚ_[2]) = (2 : ℚ_[2]) ^ 2 by norm_num, norm_two_pow_Q2, hnorm5]
    norm_num
  have hpadic := hasVolkenbornIntegral_stopPowFunc a (le_of_eq hnorm45)
  obtain ⟨I_p, hIp_cyl, hIp_volk, hIp_norm, hIp_c1⟩ := hpadic
  have hIp_half : ‖I_p‖ ≤ (1 / 2 : ℝ) := by
    have hq2 : ‖(4 / 5 : ℚ_[2]) / 2‖ = (1 / 2 : ℝ) := by
      rw [norm_div, hnorm45, norm_two_Q2]; norm_num
    linarith only [hIp_norm, hq2]
  -- Real convergence: monotone and bounded above by 1
  have hmono : Monotone (realCylPrefixSum a (4 / 5 : ℝ)) := by
    refine monotone_nat_of_le_succ fun n => ?_
    unfold realCylPrefixSum
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hnn : 0 ≤ (genStopCount a (n + 1) : ℝ) * ((4 / 5 : ℝ) / 2) ^ (n + 1) := by positivity
    linarith only [hnn]
  have hle1 : ∀ n : ℕ, realCylPrefixSum a (4 / 5 : ℝ) n ≤ 1 := by
    intro n
    unfold realCylPrefixSum
    have hstep : ∑ k ∈ Finset.Icc 1 n, (genStopCount a k : ℝ) * ((4 / 5 : ℝ) / 2) ^ k ≤
        ∑ k ∈ Finset.Icc 1 n, (genStopCount a k : ℝ) / (2 : ℝ) ^ k := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [div_pow, div_eq_mul_inv, mul_comm ((4 / 5 : ℝ) ^ k), ← mul_assoc, ← div_eq_mul_inv]
      have h45 : (4 / 5 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      calc (genStopCount a k : ℝ) / (2 : ℝ) ^ k * (4 / 5 : ℝ) ^ k
          ≤ (genStopCount a k : ℝ) / (2 : ℝ) ^ k * 1 :=
            mul_le_mul_of_nonneg_left h45 (by positivity)
        _ = (genStopCount a k : ℝ) / (2 : ℝ) ^ k := mul_one _
    exact le_trans hstep (sum_genStopCount_div_two_pow_le_one a n)
  have hbdd : BddAbove (Set.range (realCylPrefixSum a (4 / 5 : ℝ))) :=
    ⟨1, by rintro _ ⟨n, rfl⟩; exact hle1 n⟩
  have hlim : Tendsto (realCylPrefixSum a (4 / 5 : ℝ)) atTop
      (nhds (sSup (Set.range (realCylPrefixSum a (4 / 5 : ℝ))))) :=
    tendsto_atTop_ciSup hmono hbdd
  have hnn : 0 ≤ sSup (Set.range (realCylPrefixSum a (4 / 5 : ℝ))) :=
    ge_of_tendsto hlim (Eventually.of_forall fun n => by
      unfold realCylPrefixSum; exact Finset.sum_nonneg fun k _ => by positivity)
  have hle_sup : sSup (Set.range (realCylPrefixSum a (4 / 5 : ℝ))) ≤ 1 :=
    le_of_tendsto hlim (Eventually.of_forall hle1)
  exact ⟨hnorm45, ⟨I_p, hIp_cyl, hIp_volk, hIp_half, fun z₀ => ⟨0, hIp_c1 z₀⟩⟩,
    ⟨sSup (Set.range (realCylPrefixSum a (4 / 5 : ℝ))), hnn, hle_sup, hlim⟩⟩

end UniversalSupercriticalVolkenbornC1

/-!
===============================================================================
PART 2: SHARP CRITICAL `F_2` (`q = 2`) NON-`C^1` OBSTRUCTION & `mod 2` LAW
===============================================================================
At the critical boundary `q = 2` (`‖q‖ = 1 / 2`):
1. `F_2^{(a)}` is unconditionally `1 / 2`-Lipschitz (`‖F_2(x) - F_2(y)‖ ≤ (1 / 2) * ‖x - y‖`).
2. Yet for ALL odd `a ≥ 3`, whenever `C_{n+1}^{(a)} ≥ 1`, every stopping class mod `2^{n+1}`
   has an opposite-parity sibling at step `n` that DOES NOT stop at `n + 1`, yielding:
   - Exact Van Der Put ratio `‖F_2(r + 2^n) - F_2(r)‖ / (1 / 2)^n = 1 / 2`, AND
   - Exact universal `mod 2` Volkenborn increment law:
     `‖(V_{n+1}(F_2^{(a)}) - V_n(F_2^{(a)})) - C_{n+1}^{(a)}‖ ≤ 1 / 2` (so `‖ΔV_n‖ = 1` iff
     `Odd C_{n+1}^{(a)}`), whence `C_n^{(a)}` odd infinitely often implies non-Volkenborn-integrability!
3. For `3x + 1`, we construct the explicit greedy Beatty `2`-adic point `beattyPoint : ℤ_[2]`
   and prove UNCONDITIONALLY that `F_2^{(3)}` is NOT even pointwise differentiable at `beattyPoint`
   (difference quotients achieve BOTH norm `1 / 2` AND `0` arbitrarily close to `beattyPoint`),
   establishing `¬ IsC1OnZ2 (stopPowFunc 3 2)` unconditionally!
-/

section CriticalF2ObstructionAndMod2Law

/-- `F_2^{(a)}` is unconditionally `(1 / 2)`-Lipschitz on `ℤ_[2]` for EVERY `a : ℕ`. -/
theorem stopPowFunc_two_lipschitz (a : ℕ) (x y : ℤ_[2]) :
    ‖stopPowFunc a 2 x - stopPowFunc a 2 y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
  by_cases hxy : x = y
  · subst hxy; simp
  · have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
    set n : ℕ := (x - y).valuation
    have hnorm : ‖x - y‖ = (1 / 2 : ℝ) ^ n := by
      rw [PadicInt.norm_eq_zpow_neg_valuation hne]
      dsimp only [n]
      simp only [Nat.cast_ofNat, zpow_neg, zpow_natCast, one_div, inv_pow]
    have hq : ‖(2 : ℚ_[2])‖ ≤ (1 / 2 : ℝ) := le_of_eq norm_two_Q2
    have hle := norm_stopPowFunc_sub_le (a := a) hq (by norm_num) (n := n) (le_of_eq hnorm)
    rw [pow_succ', ← hnorm] at hle
    exact hle

/-- Bridge between `genStopCount 3 k` and committed `StoppingTimePowerSaving.terrasStopClasses k`. -/
theorem genStopCount_three_eq_terrasStopClasses (k : ℕ) :
    genStopCount 3 k = (terrasStopClasses k).card := by
  unfold genStopCount terrasStopClasses
  refine Finset.card_bij (fun r hr => ⟨r, (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)⟩)
    ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr
    rcases hr with ⟨hrlt, hfin, heq⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hfind : Nat.find hfin = k := by
      unfold genStop2 at heq; simpa only [hfin, ↓reduceDIte] using heq
    have hspec := Nat.find_spec hfin
    rw [hfind, genOddCount2_natCast, genCompOddCount_three_eq] at hspec
    refine ⟨hspec.1, hspec.2, fun j hj1 hjk => ?_⟩
    by_contra hlt
    push Not at hlt
    have hmin := Nat.find_min hfin (hfind.symm ▸ hjk)
    apply hmin
    rw [genOddCount2_natCast, genCompOddCount_three_eq]
    exact ⟨hj1, hlt⟩
  · intro r1 _ r2 _ h; exact congrArg Fin.val h
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    rcases hr with ⟨hk1, hlt_k, hge_prev⟩
    refine ⟨r.1, ?_, Fin.ext rfl⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    have hfin : HasFiniteGenStop2 3 (r.1 : ℤ_[2]) := by
      refine ⟨k, hk1, ?_⟩
      rw [genOddCount2_natCast, genCompOddCount_three_eq]
      exact hlt_k
    refine ⟨r.2, hfin, ?_⟩
    unfold genStop2; simp only [hfin, ↓reduceDIte]
    apply le_antisymm
    · apply Nat.find_min' hfin
      rw [genOddCount2_natCast, genCompOddCount_three_eq]
      exact ⟨hk1, hlt_k⟩
    · by_contra hlt'
      push Not at hlt'
      have hsp := Nat.find_spec hfin
      rw [genOddCount2_natCast, genCompOddCount_three_eq] at hsp
      have hge := hge_prev (Nat.find hfin) hsp.1 hlt'
      omega

/-- Exact Beatty positivity for `genStopCount 3`: `1 ≤ genStopCount 3 (beatty32 o)` for ALL `o : ℕ`! -/
theorem genStopCount_three_beatty32_pos (o : ℕ) : 1 ≤ genStopCount 3 (beatty32 o) := by
  rw [genStopCount_three_eq_terrasStopClasses]
  have hpos := terrasDensity_pos_of_isBeatty32 o
  unfold terrasDensity at hpos
  have hcard_pos : (0 : ℝ) < ((terrasStopClasses (beatty32 o)).card : ℝ) := by
    by_contra hle
    push Not at hle
    have h0 : ((terrasStopClasses (beatty32 o)).card : ℝ) = 0 :=
      le_antisymm hle (Nat.cast_nonneg _)
    rw [h0, zero_div] at hpos
    exact lt_irrefl 0 hpos
  exact_mod_cast hcard_pos

/-- **Universal Opposite-Parity Sibling Lemma (ALL odd `a ≥ 3`, ALL `n, r : ℕ`)**:
If `r` stops at exact step `n + 1`, then its dyadic sibling `r + 2^n` CANNOT stop at `≤ n + 1`! -/
theorem genStop2_sibling_gt_of_eq {a : ℕ} (ha3 : 3 ≤ a) (ha_odd : a % 2 = 1)
    {n r₁ r₂ : ℕ} (hsib : r₂ = r₁ + 2 ^ n ∨ r₁ = r₂ + 2 ^ n)
    (hfin : HasFiniteGenStop2 a (r₁ : ℤ_[2]))
    (heq : genStop2 a (r₁ : ℤ_[2]) = n + 1) :
    ¬ HasFiniteGenStop2 a (r₂ : ℤ_[2]) ∨ n + 2 ≤ genStop2 a (r₂ : ℤ_[2]) := by
  have hfind : Nat.find hfin = n + 1 := by
    unfold genStop2 at heq; simpa only [hfin, ↓reduceDIte] using heq
  have hspec := Nat.find_spec hfin
  rw [hfind, genOddCount2_natCast] at hspec
  -- First n odd counts agree for r₁ and r₂
  have hsame_le : ∀ j ≤ n, genCompOddCount a j r₂ = genCompOddCount a j r₁ := by
    intro j hj
    have hdvd : 2 ^ j ∣ 2 ^ n := Nat.pow_dvd_pow 2 hj
    rcases hdvd with ⟨q, hq⟩
    rcases hsib with rfl | rfl
    · rw [hq, genCompOddCount_add_two_pow_mul]
    · rw [hq, genCompOddCount_add_two_pow_mul]
  -- r₁ did not stop at any 1 ≤ j ≤ n, hence 2^n ≤ a ^ (o_n(r₁)) (also true for n = 0!)
  have hsurv_le : ∀ j, 1 ≤ j → j ≤ n → 2 ^ j ≤ a ^ genCompOddCount a j r₁ := by
    intro j hj1 hjn
    by_contra hlt; push Not at hlt
    apply Nat.find_min hfin (show j < Nat.find hfin by omega)
    rw [genOddCount2_natCast]; exact ⟨hj1, hlt⟩
  have hsurv_n : 2 ^ n ≤ a ^ genCompOddCount a n r₁ := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [genCompOddCount]
    · exact hsurv_le n hn le_rfl
  -- At step n, genCompIter a n r₁ and genCompIter a n r₂ have OPPOSITE parity!
  have ha_pow_odd : ∀ m : ℕ, a ^ m % 2 = 1 := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, Nat.mul_mod, ih, ha_odd]
  have hopp : genCompIter a n r₂ % 2 ≠ genCompIter a n r₁ % 2 := by
    rcases hsib with rfl | rfl
    · have h := genCompIter_add_two_pow_mul a n r₁ 1
      simp only [mul_one] at h
      rw [h]
      have ho := ha_pow_odd (genCompOddCount a n r₁)
      omega
    · have h := genCompIter_add_two_pow_mul a n r₂ 1
      simp only [mul_one] at h
      rw [h]
      have ho := ha_pow_odd (genCompOddCount a n r₂)
      omega
  -- Since r₁ stops at n + 1, its step-n iterate MUST be even (otherwise a^{o_n + 1} ≥ 3 * 2^n > 2^{n+1})
  have h1_even : genCompIter a n r₁ % 2 = 0 := by
    by_contra hodd1
    have ho1 : genCompOddCount a (n + 1) r₁ = genCompOddCount a n r₁ + 1 := by
      rw [genCompOddCount_succ_right]; simp [hodd1]
    rw [ho1, pow_succ'] at hspec
    have hge : 2 ^ (n + 1) ≤ a * a ^ genCompOddCount a n r₁ := by
      calc 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ']
        _ ≤ 3 * 2 ^ n := by omega
        _ ≤ a * a ^ genCompOddCount a n r₁ := Nat.mul_le_mul ha3 hsurv_n
    omega
  -- Therefore r₂'s step-n iterate is ODD, so o_{n+1}(r₂) = o_n(r₁) + 1 and a^{o_{n+1}(r₂)} ≥ 2^{n+1}!
  have h2_odd : genCompIter a n r₂ % 2 ≠ 0 := by omega
  have ho2 : genCompOddCount a (n + 1) r₂ = genCompOddCount a n r₁ + 1 := by
    rw [genCompOddCount_succ_right, hsame_le n le_rfl]; simp [h2_odd]
  have h2_surv_succ : 2 ^ (n + 1) ≤ a ^ genCompOddCount a (n + 1) r₂ := by
    rw [ho2, pow_succ', pow_succ']
    calc 2 * 2 ^ n ≤ 3 * 2 ^ n := by omega
      _ ≤ a * a ^ genCompOddCount a n r₁ := Nat.mul_le_mul ha3 hsurv_n
  by_cases hfin2 : HasFiniteGenStop2 a (r₂ : ℤ_[2])
  · right
    unfold genStop2; simp only [hfin2, ↓reduceDIte]
    by_contra hlt2; push Not at hlt2
    have hsp2 := Nat.find_spec hfin2
    rw [genOddCount2_natCast] at hsp2
    rcases (show Nat.find hfin2 ≤ n ∨ Nat.find hfin2 = n + 1 by omega) with hle_n | heq_n1
    · have hge := hsurv_le (Nat.find hfin2) hsp2.1 hle_n
      rw [← hsame_le _ hle_n] at hge
      omega
    · rw [heq_n1] at hsp2; omega
  · exact Or.inl hfin2

/-- **Exact Van Der Put `1 / 2`-Ratio Obstruction at Every Active Level (`C_{n+1}^{(a)} ≥ 1`)**:
For EVERY odd `a ≥ 3` and EVERY `n : ℕ` with `1 ≤ genStopCount a (n + 1)`, there exists
`r < 2 ^ n` with `‖F_2^{(a)}(r + 2^n) - F_2^{(a)}(r)‖ / (1 / 2)^n = 1 / 2`! -/
theorem vanDerPut_F2_ratio_half_of_pos {a : ℕ} (ha3 : 3 ≤ a) (ha_odd : a % 2 = 1)
    {n : ℕ} (hpos : 1 ≤ genStopCount a (n + 1)) :
    ∃ r < 2 ^ n,
      ‖stopPowFunc a 2 ((r + 2 ^ n : ℕ) : ℤ_[2]) - stopPowFunc a 2 (r : ℤ_[2])‖ /
        (1 / 2 : ℝ) ^ n = (1 / 2 : ℝ) := by
  unfold genStopCount at hpos
  have hne : ((Finset.range (2 ^ (n + 1))).filter (fun r : ℕ =>
      HasFiniteGenStop2 a (r : ℤ_[2]) ∧ genStop2 a (r : ℤ_[2]) = n + 1)).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨m, hm⟩ := hne
  simp only [Finset.mem_filter, Finset.mem_range] at hm
  rcases hm with ⟨hmlt, hfin_m, heq_m⟩
  set r := m % 2 ^ n
  have hrlt : r < 2 ^ n := Nat.mod_lt m (Nat.two_pow_pos n)
  have hm_cases : m = r ∨ m = r + 2 ^ n := by
    have hm2 : m < 2 ^ n * 2 := by rw [mul_comm, ← pow_succ']; exact hmlt
    set q := m / 2 ^ n
    have hq2 : q < 2 := Nat.div_lt_of_lt_mul hm2
    have hdiv : q = 0 ∨ q = 1 := by
      rcases q with _ | _ | k
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exfalso; omega
    have hre : 2 ^ n * q + r = m := Nat.div_add_mod m (2 ^ n)
    rcases hdiv with h0 | h1
    · left; rw [h0] at hre; omega
    · right; rw [h1] at hre; omega
  -- Helper: strict ultrametric norm when ‖x‖ = (1/2)^(n+1) and ‖y‖ ≤ (1/2)^(n+2)
  have hnorm_exact : ∀ x y : ℚ_[2],
      ‖x‖ = (1 / 2 : ℝ) ^ (n + 1) → ‖y‖ ≤ (1 / 2 : ℝ) ^ (n + 2) →
      ‖x - y‖ = (1 / 2 : ℝ) ^ (n + 1) := by
    intro x y hx hy
    apply le_antisymm
    · have hle : (1 / 2 : ℝ) ^ (n + 2) ≤ (1 / 2 : ℝ) ^ (n + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      exact le_trans (padicQ2_norm_sub_le_max x y) (max_le (le_of_eq hx) (le_trans hy hle))
    · have hlt : ‖y‖ < ‖x‖ := by
        have hlt2 : (1 / 2 : ℝ) ^ (n + 2) < (1 / 2 : ℝ) ^ (n + 1) :=
          pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
        linarith only [hx, hy, hlt2]
      have htri : ‖x‖ ≤ max ‖x - y‖ ‖y‖ := by
        simpa only [sub_add_cancel] using padicQ2_norm_add_le_max (x - y) y
      rcases le_max_iff.mp htri with h1 | h2
      · linarith only [hx, h1]
      · linarith only [hlt, h2]
  have hFm : ‖stopPowFunc a 2 (m : ℤ_[2])‖ = (1 / 2 : ℝ) ^ (n + 1) := by
    unfold stopPowFunc; simp only [hfin_m, ↓reduceDIte]
    have hfind : Nat.find hfin_m = n + 1 := by
      unfold genStop2 at heq_m; simpa only [hfin_m, ↓reduceDIte] using heq_m
    rw [hfind, norm_two_pow_Q2]
  have hgt_bound : ∀ u : ℕ,
      (¬ HasFiniteGenStop2 a (u : ℤ_[2]) ∨ n + 2 ≤ genStop2 a (u : ℤ_[2])) →
      ‖stopPowFunc a 2 (u : ℤ_[2])‖ ≤ (1 / 2 : ℝ) ^ (n + 2) := by
    intro u hu
    unfold stopPowFunc
    rcases hu with hnf | hge
    · simp only [hnf, ↓reduceDIte, norm_zero]; positivity
    · by_cases hfu : HasFiniteGenStop2 a (u : ℤ_[2])
      · simp only [hfu, ↓reduceDIte, norm_two_pow_Q2]
        unfold genStop2 at hge; simp only [hfu, ↓reduceDIte] at hge
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hge
      · simp only [hfu, ↓reduceDIte, norm_zero]; positivity
  refine ⟨r, hrlt, ?_⟩
  have hdiff_norm : ‖stopPowFunc a 2 ((r + 2 ^ n : ℕ) : ℤ_[2]) - stopPowFunc a 2 (r : ℤ_[2])‖ =
      (1 / 2 : ℝ) ^ (n + 1) := by
    rcases hm_cases with hmr | hmr
    · rw [hmr] at hfin_m heq_m hFm
      have hsib := genStop2_sibling_gt_of_eq ha3 ha_odd (Or.inl rfl) hfin_m heq_m
      rw [norm_sub_rev]
      exact hnorm_exact _ _ hFm (hgt_bound (r + 2 ^ n) hsib)
    · rw [hmr] at hfin_m heq_m hFm
      have hsib := genStop2_sibling_gt_of_eq ha3 ha_odd (Or.inr rfl) hfin_m heq_m
      exact hnorm_exact _ _ hFm (hgt_bound r hsib)
  rw [hdiff_norm, pow_succ]
  have hpos2 : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
  field_simp [hpos2.ne']

/-- **Universal Exact `mod 2` Volkenborn Increment Law (`[CF3]` + `[CG2]`, ALL odd `a ≥ 3`)**:
For EVERY odd `a ≥ 3` and EVERY `n : ℕ`:
`‖(volkSum (stopPowFunc a 2) (n + 1) - volkSum (stopPowFunc a 2) n) - (genStopCount a (n + 1) : ℚ_[2])‖ ≤ 1 / 2`!
In `2`-adic terms: `V_{n+1}(F_2^{(a)}) - V_n(F_2^{(a)}) ∈ ℤ_[2]` ALWAYS and equals
`C_{n+1}^{(a)} (mod 2)`! -/
theorem volkSum_F2_succ_sub_mod_two {a : ℕ} (ha3 : 3 ≤ a) (ha_odd : a % 2 = 1) (n : ℕ) :
    ‖(volkSum (stopPowFunc a 2) (n + 1) - volkSum (stopPowFunc a 2) n) -
      (genStopCount a (n + 1) : ℚ_[2])‖ ≤ (1 / 2 : ℝ) := by
  let ind : ℕ → ℚ_[2] := fun m =>
    if HasFiniteGenStop2 a (m : ℤ_[2]) ∧ genStop2 a (m : ℤ_[2]) = n + 1 then 1 else 0
  have hC_eq : (genStopCount a (n + 1) : ℚ_[2]) =
      ∑ r ∈ Finset.range (2 ^ n), (ind r + ind (r + 2 ^ n)) := by
    have hcard : (genStopCount a (n + 1) : ℚ_[2]) = ∑ m ∈ Finset.range (2 ^ (n + 1)), ind m := by
      unfold genStopCount
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => ?_
      dsimp only [ind]; split_ifs <;> simp
    rw [hcard, sum_range_two_pow_succ_split, ← Finset.sum_add_distrib]
  rw [volkSum_succ_sub_eq_vanDerPut, hC_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine norm_sum_le_of_forall_Q2 _ _ (by norm_num) fun r _ => ?_
  have h2ne : (2 : ℚ_[2]) ≠ 0 := by exact_mod_cast (by decide : (2 : ℕ) ≠ 0)
  have hpne : (2 : ℚ_[2]) ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) h2ne
  have hinv_norm : ‖((2 : ℚ_[2]) ^ (n + 1))⁻¹‖ = (2 : ℝ) ^ (n + 1) := by
    rw [norm_inv, norm_two_pow_Q2, one_div, inv_pow, inv_inv]
  have hgt_bound : ∀ u : ℕ,
      (¬ HasFiniteGenStop2 a (u : ℤ_[2]) ∨ n + 2 ≤ genStop2 a (u : ℤ_[2])) →
      ‖((2 : ℚ_[2]) ^ (n + 1))⁻¹ * stopPowFunc a 2 (u : ℤ_[2])‖ ≤ (1 / 2 : ℝ) := by
    intro u hu
    rw [norm_mul, hinv_norm]
    have hfu_le : ‖stopPowFunc a 2 (u : ℤ_[2])‖ ≤ (1 / 2 : ℝ) ^ (n + 2) := by
      unfold stopPowFunc
      rcases hu with hnf | hge
      · simp only [hnf, ↓reduceDIte, norm_zero]; positivity
      · by_cases hfu : HasFiniteGenStop2 a (u : ℤ_[2])
        · simp only [hfu, ↓reduceDIte, norm_two_pow_Q2]
          unfold genStop2 at hge; simp only [hfu, ↓reduceDIte] at hge
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hge
        · simp only [hfu, ↓reduceDIte, norm_zero]; positivity
    calc (2 : ℝ) ^ (n + 1) * ‖stopPowFunc a 2 (u : ℤ_[2])‖
        ≤ (2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ (n + 2) :=
          mul_le_mul_of_nonneg_left hfu_le (by positivity)
      _ = ((2 : ℝ) * (1 / 2 : ℝ)) ^ (n + 1) * (1 / 2 : ℝ) := by
          rw [show n + 2 = (n + 1) + 1 by omega, pow_succ (1 / 2 : ℝ), mul_pow, mul_assoc]
      _ = (1 / 2 : ℝ) := by norm_num
  have hgen_find : ∀ (z : ℤ_[2]) (hf : HasFiniteGenStop2 a z), genStop2 a z = Nat.find hf := by
    intro z hf; unfold genStop2; simp only [hf, ↓reduceDIte]
  -- Split into the 4 mutually exclusive cases for r and r + 2^n
  by_cases h1 : HasFiniteGenStop2 a (r : ℤ_[2]) ∧ genStop2 a (r : ℤ_[2]) ≤ n
  · -- Case 1: r stops at ≤ n, so r + 2^n stops at the same step ≤ n
    have hnorm_rn : ‖((r : ℤ_[2]) - ((r + 2 ^ n : ℕ) : ℤ_[2]))‖ ≤ (1 / 2 : ℝ) ^ n := by
      rw [norm_sub_rev]; simpa using norm_sub_natCast_add_two_pow_mul n r 1
    obtain ⟨hfin2, heq2⟩ := genStop2_eq_of_norm_sub_le a hnorm_rn h1.1 h1.2
    have hF1 : stopPowFunc a 2 (r : ℤ_[2]) = (2 : ℚ_[2]) ^ genStop2 a (r : ℤ_[2]) := by
      unfold stopPowFunc; simp only [h1.1, ↓reduceDIte, hgen_find _ h1.1]
    have hF2 : stopPowFunc a 2 ((r + 2 ^ n : ℕ) : ℤ_[2]) = (2 : ℚ_[2]) ^ genStop2 a (r : ℤ_[2]) := by
      unfold stopPowFunc; simp only [hfin2, ↓reduceDIte]
      rw [← hgen_find _ hfin2, heq2]
    have hi1 : ind r = 0 := by dsimp only [ind]; split_ifs with hc <;> first | rfl | omega
    have hi2 : ind (r + 2 ^ n) = 0 := by dsimp only [ind]; split_ifs with hc <;> first | rfl | omega
    rw [hF1, hF2, hi1, hi2]; simp
  · by_cases h2 : HasFiniteGenStop2 a (r : ℤ_[2]) ∧ genStop2 a (r : ℤ_[2]) = n + 1
    · -- Case 2: r stops at n + 1, so sibling r + 2^n does not stop at ≤ n + 1
      have hsib := genStop2_sibling_gt_of_eq ha3 ha_odd (Or.inl rfl) h2.1 h2.2
      have hF1 : stopPowFunc a 2 (r : ℤ_[2]) = (2 : ℚ_[2]) ^ (n + 1) := by
        unfold stopPowFunc; simp only [h2.1, ↓reduceDIte]
        rw [← hgen_find _ h2.1, h2.2]
      have hi1 : ind r = 1 := by dsimp only [ind]; split_ifs; rfl
      have hi2 : ind (r + 2 ^ n) = 0 := by
        dsimp only [ind]; split_ifs with hc
        · rcases hsib with hnf | hge
          · exact (hnf hc.1).elim
          · omega
        · rfl
      rw [hF1, hi1, hi2, add_zero, mul_sub, inv_mul_cancel₀ hpne]
      have hrew : ((2 : ℚ_[2]) ^ (n + 1))⁻¹ * stopPowFunc a 2 ((r + 2 ^ n : ℕ) : ℤ_[2]) - 1 - 1 =
          ((2 : ℚ_[2]) ^ (n + 1))⁻¹ * stopPowFunc a 2 ((r + 2 ^ n : ℕ) : ℤ_[2]) - 2 := by ring
      rw [hrew]
      exact le_trans (padicQ2_norm_sub_le_max _ _) (max_le (hgt_bound _ hsib) (le_of_eq norm_two_Q2))
    · by_cases h3 : HasFiniteGenStop2 a ((r + 2 ^ n : ℕ) : ℤ_[2]) ∧
          genStop2 a ((r + 2 ^ n : ℕ) : ℤ_[2]) = n + 1
      · -- Case 3: r + 2^n stops at n + 1, so sibling r does not stop at ≤ n + 1
        have hsib := genStop2_sibling_gt_of_eq ha3 ha_odd (Or.inr rfl) h3.1 h3.2
        have hF2 : stopPowFunc a 2 ((r + 2 ^ n : ℕ) : ℤ_[2]) = (2 : ℚ_[2]) ^ (n + 1) := by
          unfold stopPowFunc; simp only [h3.1, ↓reduceDIte]
          rw [← hgen_find _ h3.1, h3.2]
        have hi1 : ind r = 0 := by dsimp only [ind]; split_ifs; rfl
        have hi2 : ind (r + 2 ^ n) = 1 := by dsimp only [ind]; split_ifs; rfl
        rw [hF2, hi1, hi2, zero_add, mul_sub, inv_mul_cancel₀ hpne]
        have hrew : 1 - ((2 : ℚ_[2]) ^ (n + 1))⁻¹ * stopPowFunc a 2 (r : ℤ_[2]) - 1 =
            -(((2 : ℚ_[2]) ^ (n + 1))⁻¹ * stopPowFunc a 2 (r : ℤ_[2])) := by ring
        rw [hrew, norm_neg]
        exact hgt_bound _ hsib
      · -- Case 4: neither r nor r + 2^n stops at ≤ n + 1
        have hgt1 : ¬ HasFiniteGenStop2 a (r : ℤ_[2]) ∨ n + 2 ≤ genStop2 a (r : ℤ_[2]) := by
          by_cases hf : HasFiniteGenStop2 a (r : ℤ_[2])
          · right
            have hnle : ¬ genStop2 a (r : ℤ_[2]) ≤ n := fun h => h1 ⟨hf, h⟩
            have hneq : genStop2 a (r : ℤ_[2]) ≠ n + 1 := fun h => h2 ⟨hf, h⟩
            omega
          · exact Or.inl hf
        have hgt2 : ¬ HasFiniteGenStop2 a ((r + 2 ^ n : ℕ) : ℤ_[2]) ∨
            n + 2 ≤ genStop2 a ((r + 2 ^ n : ℕ) : ℤ_[2]) := by
          by_cases hf : HasFiniteGenStop2 a ((r + 2 ^ n : ℕ) : ℤ_[2])
          · right
            have hnle : ¬ genStop2 a ((r + 2 ^ n : ℕ) : ℤ_[2]) ≤ n := by
              intro hle
              have hnorm_nr : ‖(((r + 2 ^ n : ℕ) : ℤ_[2]) - (r : ℤ_[2]))‖ ≤ (1 / 2 : ℝ) ^ n := by
                simpa using norm_sub_natCast_add_two_pow_mul n r 1
              obtain ⟨hf1, heq1⟩ := genStop2_eq_of_norm_sub_le a hnorm_nr hf hle
              exact h1 ⟨hf1, heq1 ▸ hle⟩
            have hneq : genStop2 a ((r + 2 ^ n : ℕ) : ℤ_[2]) ≠ n + 1 := fun h => h3 ⟨hf, h⟩
            omega
          · exact Or.inl hf
        have hi1 : ind r = 0 := by dsimp only [ind]; split_ifs; rfl
        have hi2 : ind (r + 2 ^ n) = 0 := by dsimp only [ind]; split_ifs; rfl
        rw [hi1, hi2, add_zero, sub_zero, mul_sub]
        exact le_trans (padicQ2_norm_sub_le_max _ _) (max_le (hgt_bound _ hgt2) (hgt_bound _ hgt1))

/-- Exact norm dichotomy from `volkSum_F2_succ_sub_mod_two`:
- `Odd C_{n+1}^{(a)} → ‖V_{n+1}(F_2^{(a)}) - V_n(F_2^{(a)})‖ = 1`!
- `Even C_{n+1}^{(a)} → ‖V_{n+1}(F_2^{(a)}) - V_n(F_2^{(a)})‖ ≤ 1 / 2`! -/
theorem norm_volkSum_F2_succ_sub_eq_one_of_odd {a : ℕ} (ha3 : 3 ≤ a) (ha_odd : a % 2 = 1)
    {n : ℕ} (hodd : Odd (genStopCount a (n + 1))) :
    ‖volkSum (stopPowFunc a 2) (n + 1) - volkSum (stopPowFunc a 2) n‖ = 1 := by
  have hmod := volkSum_F2_succ_sub_mod_two ha3 ha_odd n
  have hCnorm : ‖(genStopCount a (n + 1) : ℚ_[2])‖ = 1 := by
    have hcop : Nat.Coprime 2 (genStopCount a (n + 1)) := Nat.coprime_two_left.mpr hodd
    have hZ : ‖((genStopCount a (n + 1) : ℕ) : ℤ_[2])‖ = 1 :=
      (PadicInt.norm_natCast_eq_one_iff (p := 2)).mpr hcop
    rwa [PadicInt.norm_def, PadicInt.coe_natCast] at hZ
  set dV := volkSum (stopPowFunc a 2) (n + 1) - volkSum (stopPowFunc a 2) n
  set C := (genStopCount a (n + 1) : ℚ_[2])
  apply le_antisymm
  · have h1 : ‖dV‖ ≤ max ‖dV - C‖ ‖C‖ := by
      simpa only [sub_add_cancel] using padicQ2_norm_add_le_max (dV - C) C
    exact le_trans h1 (max_le (by linarith only [hmod]) (le_of_eq hCnorm))
  · have h2 : ‖C‖ ≤ max ‖dV‖ ‖dV - C‖ := by
      have : C = dV - (dV - C) := by ring
      conv_lhs => rw [this]
      exact padicQ2_norm_sub_le_max dV (dV - C)
    rcases le_max_iff.mp h2 with hle | hle
    · linarith only [hCnorm, hle]
    · linarith only [hCnorm, hmod, hle]

theorem norm_volkSum_F2_succ_sub_le_half_of_even {a : ℕ} (ha3 : 3 ≤ a) (ha_odd : a % 2 = 1)
    {n : ℕ} (heven : Even (genStopCount a (n + 1))) :
    ‖volkSum (stopPowFunc a 2) (n + 1) - volkSum (stopPowFunc a 2) n‖ ≤ (1 / 2 : ℝ) := by
  have hmod := volkSum_F2_succ_sub_mod_two ha3 ha_odd n
  rcases heven with ⟨m, hm⟩
  have hCnorm : ‖(genStopCount a (n + 1) : ℚ_[2])‖ ≤ (1 / 2 : ℝ) := by
    have hrew : (genStopCount a (n + 1) : ℚ_[2]) = (2 : ℚ_[2]) * (m : ℚ_[2]) := by
      rw [hm]; push_cast; ring
    rw [hrew, norm_mul, norm_two_Q2]
    have hm1 : ‖(m : ℚ_[2])‖ ≤ 1 := by
      have : (m : ℚ_[2]) = ((m : ℤ_[2]) : ℚ_[2]) := by simp
      rw [this, ← PadicInt.norm_def]; exact PadicInt.norm_le_one _
    linarith only [hm1]
  have htri : ‖volkSum (stopPowFunc a 2) (n + 1) - volkSum (stopPowFunc a 2) n‖ ≤
      max ‖(volkSum (stopPowFunc a 2) (n + 1) - volkSum (stopPowFunc a 2) n) -
        (genStopCount a (n + 1) : ℚ_[2])‖ ‖(genStopCount a (n + 1) : ℚ_[2])‖ := by
    simpa only [sub_add_cancel] using padicQ2_norm_add_le_max
      ((volkSum (stopPowFunc a 2) (n + 1) - volkSum (stopPowFunc a 2) n) -
        (genStopCount a (n + 1) : ℚ_[2]))
      (genStopCount a (n + 1) : ℚ_[2])
  exact le_trans htri (max_le hmod hCnorm)

/-- **Conditional Non-Volkenborn-Integrability of `F_2^{(a)}` (`[CF3]` + `[CG2]`)**:
If `C_{n+1}^{(a)}` is odd for infinitely many `n`, then `F_2^{(a)}` has NO Volkenborn integral! -/
theorem not_hasVolkenbornIntegral_F2_of_odd_io {a : ℕ} (ha3 : 3 ≤ a) (ha_odd : a % 2 = 1)
    (hio : ∀ N : ℕ, ∃ n ≥ N, Odd (genStopCount a (n + 1))) :
    ¬ ∃ I : ℚ_[2], HasVolkenbornIntegral (stopPowFunc a 2) I := by
  rintro ⟨I, hI⟩
  have hcauchy : CauchySeq (volkSum (stopPowFunc a 2)) := hI.cauchySeq
  rw [Metric.cauchySeq_iff] at hcauchy
  obtain ⟨N, hN⟩ := hcauchy (1 / 2 : ℝ) (by norm_num)
  obtain ⟨n, hnN, hodd⟩ := hio N
  have hdist := hN (n + 1) (by omega) n hnN
  rw [dist_eq_norm, norm_volkSum_F2_succ_sub_eq_one_of_odd ha3 ha_odd hodd] at hdist
  norm_num at hdist

/-! ### Explicit Greedy Beatty `2`-Adic Point & Unconditional Non-Differentiability / Non-`C^1` of `F_2^{(3)}` -/

/-- Greedy Beatty odd-count sequence `o_0 = 0`, stepping `+1` iff `3^{o_j} < 2^{j+1}`. -/
def beattyOddAt : ℕ → ℕ
  | 0 => 0
  | j + 1 => if 3 ^ beattyOddAt j < 2 ^ (j + 1) then beattyOddAt j + 1 else beattyOddAt j

theorem beattyOddAt_succ (j : ℕ) :
    beattyOddAt (j + 1) =
      if 3 ^ beattyOddAt j < 2 ^ (j + 1) then beattyOddAt j + 1 else beattyOddAt j := rfl

/-- Greedy Beatty parity bit `b_j = true` iff `3^{beattyOddAt j} < 2^{j+1}`. -/
def beattyBit (j : ℕ) : Bool :=
  decide (3 ^ beattyOddAt j < 2 ^ (j + 1))

theorem beattyOddAt_survives (j : ℕ) : 2 ^ j ≤ 3 ^ beattyOddAt j := by
  induction j with
  | zero => simp [beattyOddAt]
  | succ j ih =>
    rw [beattyOddAt_succ]
    by_cases h : 3 ^ beattyOddAt j < 2 ^ (j + 1)
    · simp only [h, ↓reduceIte]
      rw [pow_succ', pow_succ']
      calc 2 * 2 ^ j ≤ 3 * 2 ^ j := by omega
        _ ≤ 3 * 3 ^ beattyOddAt j := Nat.mul_le_mul_left 3 ih
    · simp only [h, ↓reduceIte]; omega

theorem beattyOddAt_minimal (j : ℕ) :
    beattyOddAt j = 0 ∨ 3 ^ (beattyOddAt j - 1) < 2 ^ j := by
  induction j with
  | zero => left; rfl
  | succ j ih =>
    rw [beattyOddAt_succ]
    by_cases h : 3 ^ beattyOddAt j < 2 ^ (j + 1)
    · right
      simp only [h, ↓reduceIte, Nat.add_sub_cancel]
    · simp only [h, ↓reduceIte]
      rcases ih with h0 | hlt
      · exact Or.inl h0
      · right; exact lt_trans hlt (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self j))

theorem beattyOddAt_eq_of_beatty32 (o : ℕ) :
    beattyOddAt (Nat.log 2 (3 ^ o)) = o ∧ beattyBit (Nat.log 2 (3 ^ o)) = true := by
  set j := Nat.log 2 (3 ^ o)
  have hlo : 2 ^ j ≤ 3 ^ o := Nat.pow_log_le_self 2 (by positivity : 3 ^ o ≠ 0)
  have hhi : 3 ^ o < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) (3 ^ o)
  have hle : beattyOddAt j ≤ o := by
    by_contra hgt; push Not at hgt
    rcases beattyOddAt_minimal j with h0 | hlt
    · omega
    · have hpow : 3 ^ o ≤ 3 ^ (beattyOddAt j - 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  have hge : o ≤ beattyOddAt j := by
    by_contra hlt; push Not at hlt
    have hpow : 3 ^ beattyOddAt j ≤ 3 ^ (o - 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 3 * 3 ^ (o - 1) = 3 ^ o := by
      conv_rhs => rw [show o = (o - 1) + 1 by omega, pow_succ']
    have h2 : 2 ^ (j + 1) = 2 * 2 ^ j := pow_succ' 2 j
    have hsurv := beattyOddAt_survives j
    omega
  have heq : beattyOddAt j = o := le_antisymm hle hge
  refine ⟨heq, ?_⟩
  unfold beattyBit; rw [heq]; exact decide_eq_true hhi

/-- Three consecutive `true` bits cannot occur in `beattyBit` (`9 > 8`), so `false` occurs
at least once in every triple `{N, N + 1, N + 2}`! -/
theorem exists_beattyBit_false_ge (N : ℕ) :
    ∃ m : ℕ, N ≤ m ∧ m ≤ N + 2 ∧ beattyBit m = false := by
  by_cases h0 : beattyBit N = false
  · exact ⟨N, le_rfl, by omega, h0⟩
  · by_cases h1 : beattyBit (N + 1) = false
    · exact ⟨N + 1, by omega, by omega, h1⟩
    · by_cases h2 : beattyBit (N + 2) = false
      · exact ⟨N + 2, by omega, le_rfl, h2⟩
      · exfalso
        have ht0 : 3 ^ beattyOddAt N < 2 ^ (N + 1) := by
          have : beattyBit N = true := by cases hb : beattyBit N <;> simp_all
          exact of_decide_eq_true this
        have ht1 : 3 ^ beattyOddAt (N + 1) < 2 ^ (N + 2) := by
          have : beattyBit (N + 1) = true := by cases hb : beattyBit (N + 1) <;> simp_all
          exact of_decide_eq_true this
        have ht2 : 3 ^ beattyOddAt (N + 2) < 2 ^ (N + 3) := by
          have : beattyBit (N + 2) = true := by cases hb : beattyBit (N + 2) <;> simp_all
          exact of_decide_eq_true this
        have ho1 : beattyOddAt (N + 1) = beattyOddAt N + 1 := by
          rw [beattyOddAt_succ]; simp only [ht0, ↓reduceIte]
        have ho2 : beattyOddAt (N + 2) = beattyOddAt N + 2 := by
          rw [beattyOddAt_succ]
          have h1' : 3 ^ beattyOddAt (N + 1) < 2 ^ (N + 1 + 1) := ht1
          simp only [h1', ↓reduceIte]
          rw [ho1]
        rw [ho2, pow_add] at ht2
        have hsurv := beattyOddAt_survives N
        have h9 : 9 * 2 ^ N ≤ 3 ^ beattyOddAt N * 3 ^ 2 := by nlinarith
        have h8 : 2 ^ (N + 3) = 8 * 2 ^ N := by rw [pow_add]; ring
        have hpos : 0 < 2 ^ N := Nat.two_pow_pos N
        omega

/-- Binary-packed prefix integer of an arbitrary bit stream `b : ℕ → Bool`. -/
def bitStreamNat (b : ℕ → Bool) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, (if b j then 1 else 0) * 2 ^ j

theorem bitStreamNat_dvd (b : ℕ → Bool) (k : ℕ) :
    (2 : ℤ) ^ k ∣ ((bitStreamNat b (k + 1) : ℤ) - (bitStreamNat b k : ℤ)) := by
  unfold bitStreamNat
  rw [Finset.sum_range_succ, Nat.cast_add, add_sub_cancel_left]
  refine ⟨if b k then 1 else 0, ?_⟩
  split_ifs <;> simp [mul_comm]

/-- `2`-adic integer assembled from an arbitrary infinite bit stream `b : ℕ → Bool`. -/
noncomputable def ofBitStream (b : ℕ → Bool) : ℤ_[2] :=
  PadicInt.ofIntSeq (fun k => (bitStreamNat b k : ℤ))
    (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub (fun k => (bitStreamNat b k : ℤ)) 2
      (bitStreamNat_dvd b))

theorem bitStreamNat_lt (b : ℕ → Bool) (k : ℕ) : bitStreamNat b k < 2 ^ k := by
  induction k with
  | zero => simp [bitStreamNat]
  | succ k ih =>
    unfold bitStreamNat
    rw [Finset.sum_range_succ]
    have hb : (if b k then 1 else 0) * 2 ^ k ≤ 2 ^ k := by split_ifs <;> omega
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ']; ring
    unfold bitStreamNat at ih; omega

theorem appr_ofBitStream (b : ℕ → Bool) (k : ℕ) :
    (ofBitStream b).appr k = bitStreamNat b k := by
  have hz : PadicInt.toZModPow k (ofBitStream b) = (bitStreamNat b k : ZMod (2 ^ k)) := by
    unfold ofBitStream
    have h := PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub
      (fun m => (bitStreamNat b m : ℤ)) 2 (bitStreamNat_dvd b) k
    simpa using h
  rw [toZModPow_appr] at hz
  have hval := congrArg ZMod.val hz
  simp only [ZMod.val_natCast, Nat.mod_eq_of_lt (PadicInt.appr_lt (ofBitStream b) k),
    Nat.mod_eq_of_lt (bitStreamNat_lt b k)] at hval
  exact hval

private theorem compOddCount_eq_sum_compParityVec (k n : ℕ) :
    compOddCount k n = ∑ i : Fin k, if compParityVec k n i then 1 else 0 := by
  induction k generalizing n with
  | zero => simp [compOddCount]
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    simp only [compOddCount, compParityVec]
    have h0 : (if n % 2 = 0 then 0 else 1) = (if decide (n % 2 = 1) = true then 1 else 0) := by
      by_cases h : n % 2 = 0
      · simp [h]
      · have h1 : n % 2 = 1 := by omega
        simp [h1]
    rw [h0, ih (compStep n)]
    rfl

theorem genOddCount2_three_Psi_ofBitStream (b : ℕ → Bool) (k : ℕ) :
    genOddCount2 3 k (Psi (ofBitStream b)) =
      ∑ j ∈ Finset.range k, if b j then 1 else 0 := by
  set x := Psi (ofBitStream b)
  have hphi : Phi x = ofBitStream b := Phi_Psi (ofBitStream b)
  have happr : phiNat x k = bitStreamNat b k := by
    have h1 := toZModPow_Phi x k
    rw [hphi, toZModPow_appr, appr_ofBitStream] at h1
    have hval := congrArg ZMod.val h1
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt (phiNat_lt x k),
      Nat.mod_eq_of_lt (bitStreamNat_lt b k)] at hval
    exact hval.symm
  have hpk2 : packBits k (fun i : Fin k => b i.1) = bitStreamNat b k := by
    unfold packBits bitStreamNat
    exact Fin.sum_univ_eq_sum_range (fun i => (if b i then 1 else 0) * 2 ^ i) k
  have hvec : compParityVec k (x.appr k) = fun i : Fin k => b i.1 :=
    packBits_injective k ((phiNat_eq_packBits x k).symm.trans (happr.trans hpk2.symm))
  unfold genOddCount2
  rw [genCompOddCount_three_eq, compOddCount_eq_sum_compParityVec, hvec]
  exact Fin.sum_univ_eq_sum_range (fun j => if b j then 1 else 0) k

/-- Exact `2`-adic distance between `ofBitStream b₁` and `ofBitStream b₂` when they agree on
all indices `< m` and differ at index `m`: `‖ofBitStream b₁ - ofBitStream b₂‖ = (1 / 2)^m`. -/
theorem norm_ofBitStream_sub_eq_of_first_diff {b₁ b₂ : ℕ → Bool} {m : ℕ}
    (hagree : ∀ j < m, b₁ j = b₂ j) (hdiff : b₁ m ≠ b₂ m) :
    ‖ofBitStream b₁ - ofBitStream b₂‖ = (1 / 2 : ℝ) ^ m := by
  have hm_eq : (ofBitStream b₁).appr m = (ofBitStream b₂).appr m := by
    rw [appr_ofBitStream, appr_ofBitStream]
    unfold bitStreamNat
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hagree j (Finset.mem_range.mp hj)]
  have hm1_ne : (ofBitStream b₁).appr (m + 1) ≠ (ofBitStream b₂).appr (m + 1) := by
    rw [appr_ofBitStream, appr_ofBitStream]
    unfold bitStreamNat
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hpre : ∑ j ∈ Finset.range m, (if b₁ j then 1 else 0) * 2 ^ j =
        ∑ j ∈ Finset.range m, (if b₂ j then 1 else 0) * 2 ^ j :=
      Finset.sum_congr rfl fun j hj => by rw [hagree j (Finset.mem_range.mp hj)]
    rw [hpre]
    cases hb1 : b₁ m <;> cases hb2 : b₂ m
    · exact (hdiff (hb1.trans hb2.symm)).elim
    · have : 0 < 2 ^ m := Nat.two_pow_pos m; simp
    · have : 0 < 2 ^ m := Nat.two_pow_pos m; simp
    · exact (hdiff (hb1.trans hb2.symm)).elim
  have hne : ofBitStream b₁ - ofBitStream b₂ ≠ 0 := by
    intro h0
    have heq : ofBitStream b₁ = ofBitStream b₂ := sub_eq_zero.mp h0
    exact hm1_ne (by rw [heq])
  have hdvd_m : (2 : ℤ_[2]) ^ m ∣ (ofBitStream b₁ - ofBitStream b₂) :=
    two_pow_dvd_iff_toZModPow.mpr (by rw [toZModPow_appr, toZModPow_appr, hm_eq])
  have hndvd_m1 : ¬ (2 : ℤ_[2]) ^ (m + 1) ∣ (ofBitStream b₁ - ofBitStream b₂) := by
    intro hd
    have hz := two_pow_dvd_iff_toZModPow.mp hd
    rw [toZModPow_appr, toZModPow_appr] at hz
    have hval := congrArg ZMod.val hz
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt (PadicInt.appr_lt _ _)] at hval
    exact hm1_ne hval
  have hle_m : ‖ofBitStream b₁ - ofBitStream b₂‖ ≤ (2 : ℝ) ^ (-m : ℤ) :=
    (PadicInt.norm_le_pow_iff_mem_span_pow (p := 2) _ m).mpr (Ideal.mem_span_singleton.mpr hdvd_m)
  have hval_ge : m ≤ (ofBitStream b₁ - ofBitStream b₂).valuation :=
    (PadicInt.norm_le_pow_iff_le_valuation _ hne m).mp (by simpa using hle_m)
  have hval_lt : (ofBitStream b₁ - ofBitStream b₂).valuation < m + 1 := by
    by_contra hge; push Not at hge
    have hle1 : ‖ofBitStream b₁ - ofBitStream b₂‖ ≤ (2 : ℝ) ^ (-(m + 1 : ℕ) : ℤ) := by
      simpa using (PadicInt.norm_le_pow_iff_le_valuation _ hne (m + 1)).mpr hge
    have hmem := (PadicInt.norm_le_pow_iff_mem_span_pow (p := 2) _ (m + 1)).mp hle1
    exact hndvd_m1 (Ideal.mem_span_singleton.mp hmem)
  have hval_eq : (ofBitStream b₁ - ofBitStream b₂).valuation = m := by omega
  rw [PadicInt.norm_eq_zpow_neg_valuation hne, hval_eq]
  simp only [Nat.cast_ofNat, zpow_neg, zpow_natCast, one_div, inv_pow]

/-- The explicit greedy Beatty `2`-adic limit point `z_B = Ψ(ofBitStream beattyBit) ∈ ℤ_[2]`. -/
noncomputable def beattyPoint : ℤ_[2] :=
  Psi (ofBitStream beattyBit)

private theorem sum_beattyBit_eq (k : ℕ) :
    (∑ j ∈ Finset.range k, if beattyBit j then 1 else 0) = beattyOddAt k := by
  induction k with
  | zero => simp [beattyOddAt]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, beattyOddAt_succ]
    unfold beattyBit
    by_cases h : 3 ^ beattyOddAt k < 2 ^ (k + 1) <;> simp [h]

theorem not_hasFiniteGenStop2_beattyPoint : ¬ HasFiniteGenStop2 3 beattyPoint := by
  rintro ⟨k, hk1, hlt⟩
  unfold beattyPoint at hlt
  rw [genOddCount2_three_Psi_ofBitStream, sum_beattyBit_eq] at hlt
  have hsurv := beattyOddAt_survives k
  omega

theorem stopPowFunc_three_two_beattyPoint : stopPowFunc 3 2 beattyPoint = 0 := by
  unfold stopPowFunc; simp only [not_hasFiniteGenStop2_beattyPoint, ↓reduceDIte]

/-- **Unconditional Non-Differentiability & Non-`C^1(ℤ_2)` of `F_2^{(3)}` (`[CF3]` + `[CG2]`)**:
1. At the explicit greedy Beatty point `beattyPoint ∈ ℤ_[2]`, `F_2^{(3)}` fails EVEN pointwise
   `2`-adic differentiability (`∀ L : ℚ_[2], ¬ HasDerivAtZ2 (stopPowFunc 3 2) beattyPoint L`)!
2. Consequently, `¬ IsC1OnZ2 (stopPowFunc 3 2)` unconditionally!
3. Moreover, for EVERY `o ≥ 1`, at level `n = beatty32 o - 1`, there exists `r < 2^n` with exact
   Van Der Put quotient `‖F_2^{(3)}(r + 2^n) - F_2^{(3)}(r)‖ / (1 / 2)^n = 1 / 2`! -/
theorem stopPowFunc_three_two_not_derivAt_beatty (L : ℚ_[2]) :
    ¬ HasDerivAtZ2 (stopPowFunc 3 2) beattyPoint L := by
  intro hderiv
  obtain ⟨δ, hδ, hclose⟩ := hderiv (1 / 4 : ℝ) (by norm_num)
  -- Pick N large enough that (1 / 2)^N < δ
  have htend := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend δ hδ
  have hhalf_lt : ∀ m ≥ N, (1 / 2 : ℝ) ^ m < δ := by
    intro m hm
    have := hN m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    exact this
  -- Part A: Construct u_N ≠ beattyPoint with ‖u_N - beattyPoint‖ < δ and F_2(u_N) = 0 -> ‖L‖ < 1 / 4!
  obtain ⟨m, hmN, _, hbm_false⟩ := exists_beattyBit_false_ge N
  let bStay : ℕ → Bool := fun j => if j < m then beattyBit j else true
  let uN : ℤ_[2] := Psi (ofBitStream bStay)
  have hu_norm : ‖uN - beattyPoint‖ = (1 / 2 : ℝ) ^ m := by
    dsimp only [uN, beattyPoint]
    rw [← norm_Phi_sub, Phi_Psi, Phi_Psi]
    refine norm_ofBitStream_sub_eq_of_first_diff (fun j hj => ?_) ?_
    · dsimp only [bStay]; simp [hj]
    · dsimp only [bStay]; simp [hbm_false]
  have hu_ne : uN ≠ beattyPoint := by
    intro heq
    rw [heq, sub_self, norm_zero] at hu_norm
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ m := by positivity
    linarith only [hu_norm, hpos]
  have hu_div : ¬ HasFiniteGenStop2 3 uN := by
    rintro ⟨k, hk1, hlt⟩
    dsimp only [uN] at hlt
    rw [genOddCount2_three_Psi_ofBitStream] at hlt
    have hge : 2 ^ k ≤ 3 ^ (∑ j ∈ Finset.range k, if bStay j then 1 else 0) := by
      by_cases hkm : k ≤ m
      · have heq : ∑ j ∈ Finset.range k, (if bStay j then 1 else 0) = beattyOddAt k := by
          rw [← sum_beattyBit_eq]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjm : j < m := lt_of_lt_of_le (Finset.mem_range.mp hj) hkm
          dsimp only [bStay]; simp [hjm]
        rw [heq]; exact beattyOddAt_survives k
      · have hmk : m ≤ k := by omega
        have hsplit : Finset.range k = Finset.range m ∪ Finset.Ico m k := by
          ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
        have hdisj : Disjoint (Finset.range m) (Finset.Ico m k) := by
          rw [Finset.disjoint_left]; intro j h1 h2
          simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
        rw [hsplit, Finset.sum_union hdisj]
        have h1 : ∑ j ∈ Finset.range m, (if bStay j then 1 else 0) = beattyOddAt m := by
          rw [← sum_beattyBit_eq]
          refine Finset.sum_congr rfl fun j hj => ?_
          dsimp only [bStay]; simp [Finset.mem_range.mp hj]
        have h2 : ∑ j ∈ Finset.Ico m k, (if bStay j then 1 else 0) = k - m := by
          have : ∀ j ∈ Finset.Ico m k, (if bStay j then 1 else 0) = 1 := by
            intro j hj
            have hmj : ¬ j < m := by have := (Finset.mem_Ico.mp hj).1; omega
            dsimp only [bStay]; simp [hmj]
          rw [Finset.sum_congr rfl this, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
        rw [h1, h2, pow_add]
        have hsurv := beattyOddAt_survives m
        have h32 : 2 ^ (k - m) ≤ 3 ^ (k - m) := Nat.pow_le_pow_left (by norm_num) (k - m)
        have hmul := Nat.mul_le_mul hsurv h32
        rwa [← pow_add, Nat.add_sub_cancel' hmk] at hmul
    omega
  have hu_val : stopPowFunc 3 2 uN = 0 := by unfold stopPowFunc; simp only [hu_div, ↓reduceDIte]
  have hL_lt : ‖L‖ < (1 / 4 : ℝ) := by
    have hq := hclose uN hu_ne (hu_norm.symm ▸ hhalf_lt m hmN)
    rw [hu_val, stopPowFunc_three_two_beattyPoint, sub_self, zero_div, zero_sub, norm_neg] at hq
    exact hq
  -- Part B: Construct y_o ≠ beattyPoint with ‖y_o - beattyPoint‖ = (1/2)^j < δ and quotient norm = 1/2!
  set o := N + 1
  set j := Nat.log 2 (3 ^ o)
  have hj_ge_N : N ≤ j := by
    have hpow : 2 ^ N ≤ 3 ^ o := by
      calc 2 ^ N ≤ 3 ^ N := Nat.pow_le_pow_left (by norm_num) N
        _ ≤ 3 ^ o := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact Nat.le_log_of_pow_le (by norm_num) hpow
  have hbo := beattyOddAt_eq_of_beatty32 o
  let bFlip : ℕ → Bool := fun i => if i = j then false else beattyBit i
  let yO : ℤ_[2] := Psi (ofBitStream bFlip)
  have hy_norm : ‖yO - beattyPoint‖ = (1 / 2 : ℝ) ^ j := by
    dsimp only [yO, beattyPoint]
    rw [← norm_Phi_sub, Phi_Psi, Phi_Psi]
    refine norm_ofBitStream_sub_eq_of_first_diff (fun i hi => ?_) ?_
    · dsimp only [bFlip]; simp [show i ≠ j by omega]
    · dsimp only [bFlip]; simp only [↓reduceIte]; rw [show beattyBit j = true from hbo.2]; decide
  have hy_ne : yO ≠ beattyPoint := by
    intro heq
    rw [heq, sub_self, norm_zero] at hy_norm
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ j := by positivity
    linarith only [hy_norm, hpos]
  have hy_odd_le : ∀ k ≤ j, genOddCount2 3 k yO = beattyOddAt k := by
    intro k hk
    dsimp only [yO]
    rw [genOddCount2_three_Psi_ofBitStream, ← sum_beattyBit_eq]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hij : i ≠ j := by have := Finset.mem_range.mp hi; omega
    dsimp only [bFlip]; simp [hij]
  have hy_odd_succ : genOddCount2 3 (j + 1) yO = o := by
    dsimp only [yO]
    rw [genOddCount2_three_Psi_ofBitStream, Finset.sum_range_succ]
    have hpre : ∑ i ∈ Finset.range j, (if bFlip i then 1 else 0) = beattyOddAt j := by
      rw [← sum_beattyBit_eq]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hij : i ≠ j := by have := Finset.mem_range.mp hi; omega
      dsimp only [bFlip]; simp [hij]
    have hj_bit : bFlip j = false := by dsimp only [bFlip]; simp
    rw [hpre, hj_bit, hbo.1]; simp
  have hy_fin : HasFiniteGenStop2 3 yO := by
    refine ⟨j + 1, by omega, ?_⟩
    rw [hy_odd_succ]
    exact Nat.lt_pow_succ_log_self (by norm_num) (3 ^ o)
  have hy_find : Nat.find hy_fin = j + 1 := by
    apply le_antisymm
    · apply Nat.find_min' hy_fin
      rw [hy_odd_succ]
      exact ⟨by omega, Nat.lt_pow_succ_log_self (by norm_num) (3 ^ o)⟩
    · by_contra hlt; push Not at hlt
      have hsp := Nat.find_spec hy_fin
      rw [hy_odd_le (Nat.find hy_fin) (by omega)] at hsp
      have hsurv := beattyOddAt_survives (Nat.find hy_fin)
      omega
  have hy_val_norm : ‖stopPowFunc 3 2 yO‖ = (1 / 2 : ℝ) ^ (j + 1) := by
    unfold stopPowFunc; simp only [hy_fin, ↓reduceDIte, hy_find, norm_two_pow_Q2]
  have hquot_norm : ‖(stopPowFunc 3 2 yO - stopPowFunc 3 2 beattyPoint) /
      ((yO : ℚ_[2]) - (beattyPoint : ℚ_[2]))‖ = (1 / 2 : ℝ) := by
    rw [stopPowFunc_three_two_beattyPoint, sub_zero, norm_div, hy_val_norm,
      ← PadicInt.coe_sub, ← PadicInt.norm_def, hy_norm, pow_succ]
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ j := by positivity
    field_simp [hpos.ne']
  have hq2 := hclose yO hy_ne (hy_norm.symm ▸ hhalf_lt j hj_ge_N)
  set Q := (stopPowFunc 3 2 yO - stopPowFunc 3 2 beattyPoint) /
      ((yO : ℚ_[2]) - (beattyPoint : ℚ_[2]))
  have htri : ‖Q‖ ≤ max ‖Q - L‖ ‖L‖ := by
    simpa only [sub_add_cancel] using padicQ2_norm_add_le_max (Q - L) L
  have hmax_lt : max ‖Q - L‖ ‖L‖ < (1 / 4 : ℝ) := max_lt hq2 hL_lt
  linarith only [hquot_norm, htri, hmax_lt]

/-- **Unconditional Sharp Critical Non-`C^1` Obstruction (`[CF3]` + `[CG2]`)**:
`F_2^{(3)}` is `1 / 2`-Lipschitz yet **`F_2^{(3)} ∉ C^1(ℤ_2)`** unconditionally, with exact
Van Der Put ratio `= 1 / 2` at `n = beatty32 o - 1` for EVERY `o ≥ 1`! -/
theorem stopPowFunc_three_two_not_C1 :
    ¬ IsC1OnZ2 (stopPowFunc 3 2) ∧
    (∀ o : ℕ, 1 ≤ o →
      let n := beatty32 o - 1
      ∃ r < 2 ^ n,
        ‖stopPowFunc 3 2 ((r + 2 ^ n : ℕ) : ℤ_[2]) - stopPowFunc 3 2 (r : ℤ_[2])‖ /
          (1 / 2 : ℝ) ^ n = (1 / 2 : ℝ)) := by
  constructor
  · intro hc1
    obtain ⟨L, hL⟩ := hc1 beattyPoint
    exact stopPowFunc_three_two_not_derivAt_beatty L hL.hasDerivAtZ2
  · intro o ho n
    have hb_ge2 : 2 ≤ beatty32 o := by
      unfold beatty32
      have h1 : 1 ≤ Nat.log 2 (3 ^ o) := by
        apply Nat.le_log_of_pow_le (by norm_num)
        calc 2 ^ 1 = 2 := by norm_num
          _ ≤ 3 ^ 1 := by norm_num
          _ ≤ 3 ^ o := Nat.pow_le_pow_right (by norm_num) ho
      omega
    have hn1 : n + 1 = beatty32 o := by dsimp only [n]; omega
    have hpos : 1 ≤ genStopCount 3 (n + 1) := by rw [hn1]; exact genStopCount_three_beatty32_pos o
    exact vanDerPut_F2_ratio_half_of_pos (a := 3) le_rfl (by norm_num) hpos

end CriticalF2ObstructionAndMod2Law

/-!
===============================================================================
PART 3: EXACT PURE-`ℕ` DP ENGINE, TIGHT `𝔼[σ]` & `Var(σ)` BRACKETS, & PARITY BIAS
===============================================================================
We build a unified pure-`ℕ` dynamic programming engine valid for EVERY odd `a ≥ 3`:
1. Exact parity-vector bijection `genParityVec a k : Fin (2^k) ≃ (Fin k → Bool)` and
   exact Pascal-with-barrier recurrence for `genSurvWordCount a k o` and `genStopCount a k`.
2. Exact small-horizon `ℕ` DP (`exactDP`, `K ≤ 50`), certifying:
   - Exact `C_1^{(3)}..C_{25}^{(3)}` & `11` odd witnesses (`1, 2, 4, 7, 8, 13, 15, 18, 21, 23, 24`)
     where `‖V_{n+1}(F_2^{(3)}) - V_n(F_2^{(3)})‖ = 1`;
   - Exact `C_1^{(5)}..C_{16}^{(5)}` (`[1, 0, 1, 0, 2, 0, 5, 0, 0, 14, 0, 56, 0, 202, 0, 0]`);
   - Exact stopping-time parity bias `3 / 5 < 615 / 1000 < terrasOddProb < 619 / 1000 < 5 / 8`
     (and `terrasOddProb + terrasEvenProb = 1`, `terrasOddProb - terrasEvenProb > 23 / 100`).
3. Sound fixed-width floor/ceil Band-DP (`BandSt`, `stepBand`, `runBandPow`, precision `B = 10^12`,
   width `W = 24`, binary doubling depth `≤ 8`) certifying at `K = 420` + `rhoHalf < 483 / 500`:
   - `349265 / 100000 < terrasMoment 1 < 349268 / 100000`,
   - `5421 / 100 < terrasMoment 2 < 5424 / 100`,
   - `4201 / 100 < terrasVar < 4204 / 100`!
-/

section PureNatDPMomentsAndParityBias

/-! ### General Odd `a` Parity-Vector Bijection & Exact Word-Count Recurrence -/

/-- `k`-step compressed `a * n + 1` parity vector in `Fin k → Bool`. -/
def genParityVec (a k n : ℕ) : Fin k → Bool :=
  fun i => decide (genCompIter a i.1 n % 2 = 1)

theorem genParityVec_add_two_pow_mul (a k n m : ℕ) :
    genParityVec a k (n + 2 ^ k * m) = genParityVec a k n := by
  funext i
  unfold genParityVec
  have hlt : i.1 < k := i.2
  have hdvd : 2 ^ (i.1 + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
  rcases hdvd with ⟨q, hq⟩
  have hrew : n + 2 ^ k * m = n + 2 ^ i.1 * (2 * (q * m)) := by
    rw [hq, pow_succ]; ring
  rw [hrew, genCompIter_add_two_pow_mul]
  congr 1
  rw [show a ^ genCompOddCount a i.1 n * (2 * (q * m)) =
      2 * (a ^ genCompOddCount a i.1 n * (q * m)) by ring, Nat.add_mul_mod_self_left]

theorem genParityVec_mod (a k n : ℕ) :
    genParityVec a k (n % 2 ^ k) = genParityVec a k n := by
  have hdiv : n = n % 2 ^ k + 2 ^ k * (n / 2 ^ k) := by
    have := Nat.div_add_mod n (2 ^ k); omega
  conv_rhs => rw [hdiv, genParityVec_add_two_pow_mul]

/-- Exact bijection `Fin (2 ^ k) → (Fin k → Bool)` for EVERY odd `a : ℕ`! -/
theorem genParityVec_bijective {a : ℕ} (ha_odd : a % 2 = 1) (k : ℕ) :
    Function.Bijective (fun r : Fin (2 ^ k) => genParityVec a k r.1) := by
  have hinj : Function.Injective (fun r : Fin (2 ^ k) => genParityVec a k r.1) := by
    induction k with
    | zero =>
      intro r1 r2 _
      exact Fin.ext (by have := r1.2; have := r2.2; simp at *)
    | succ k ih =>
      intro r1 r2 heq
      have h0 := congrFun heq ⟨0, Nat.succ_pos k⟩
      simp only [genParityVec, genCompIter] at h0
      have hpar : r1.1 % 2 = r2.1 % 2 := by
        by_cases h1 : r1.1 % 2 = 1 <;> by_cases h2 : r2.1 % 2 = 1 <;> simp [h1, h2] at h0 <;> omega
      have htail : genParityVec a k (genCompStep a r1.1 % 2 ^ k) =
          genParityVec a k (genCompStep a r2.1 % 2 ^ k) := by
        rw [genParityVec_mod, genParityVec_mod]
        funext i
        have hi := congrFun heq i.succ
        simpa [genParityVec, genCompIter] using hi
      have hstep_mod : genCompStep a r1.1 % 2 ^ k = genCompStep a r2.1 % 2 ^ k := by
        have hfin := ih (a₁ := ⟨genCompStep a r1.1 % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩)
          (a₂ := ⟨genCompStep a r2.1 % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩) htail
        exact congrArg Fin.val hfin
      apply Fin.ext
      by_cases hev : r1.1 % 2 = 0
      · have hev2 : r2.1 % 2 = 0 := by omega
        have hs1 : genCompStep a r1.1 = r1.1 / 2 := by unfold genCompStep; simp [hev]
        have hs2 : genCompStep a r2.1 = r2.1 / 2 := by unfold genCompStep; simp [hev2]
        rw [hs1, hs2] at hstep_mod
        have h2p : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
        have hlt1 : r1.1 / 2 < 2 ^ k := by have := r1.2; omega
        have hlt2 : r2.1 / 2 < 2 ^ k := by have := r2.2; omega
        rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hstep_mod
        omega
      · have hodd1 : r1.1 % 2 = 1 := by omega
        have hodd2 : r2.1 % 2 = 1 := by omega
        have hs1 : genCompStep a r1.1 = (a * r1.1 + 1) / 2 := by unfold genCompStep; simp [hev]
        have hs2 : genCompStep a r2.1 = (a * r2.1 + 1) / 2 := by
          unfold genCompStep; simp [show r2.1 % 2 ≠ 0 by omega]
        rw [hs1, hs2] at hstep_mod
        have h2e1 : (a * r1.1 + 1) % 2 = 0 := by
          have : (a * r1.1) % 2 = 1 := by rw [Nat.mul_mod, ha_odd, hodd1]
          omega
        have h2e2 : (a * r2.1 + 1) % 2 = 0 := by
          have : (a * r2.1) % 2 = 1 := by rw [Nat.mul_mod, ha_odd, hodd2]
          omega
        have hmod_mul : (a * r1.1 + 1) % 2 ^ (k + 1) = (a * r2.1 + 1) % 2 ^ (k + 1) := by
          have h2p : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
          have hd1 := Nat.div_add_mod ((a * r1.1 + 1) / 2) (2 ^ k)
          have hd2 := Nat.div_add_mod ((a * r2.1 + 1) / 2) (2 ^ k)
          have hdiv1 : 2 * ((a * r1.1 + 1) / 2) = a * r1.1 + 1 := by omega
          have hdiv2 : 2 * ((a * r2.1 + 1) / 2) = a * r2.1 + 1 := by omega
          have hq1 : a * r1.1 + 1 = 2 ^ (k + 1) * (((a * r1.1 + 1) / 2) / 2 ^ k) +
              2 * (((a * r1.1 + 1) / 2) % 2 ^ k) := by
            calc a * r1.1 + 1 = 2 * ((a * r1.1 + 1) / 2) := hdiv1.symm
              _ = 2 * (2 ^ k * (((a * r1.1 + 1) / 2) / 2 ^ k) +
                    ((a * r1.1 + 1) / 2) % 2 ^ k) := by rw [hd1]
              _ = (2 * 2 ^ k) * (((a * r1.1 + 1) / 2) / 2 ^ k) +
                    2 * (((a * r1.1 + 1) / 2) % 2 ^ k) := by ring
              _ = 2 ^ (k + 1) * (((a * r1.1 + 1) / 2) / 2 ^ k) +
                    2 * (((a * r1.1 + 1) / 2) % 2 ^ k) := by rw [← h2p]
          have hq2 : a * r2.1 + 1 = 2 ^ (k + 1) * (((a * r2.1 + 1) / 2) / 2 ^ k) +
              2 * (((a * r2.1 + 1) / 2) % 2 ^ k) := by
            calc a * r2.1 + 1 = 2 * ((a * r2.1 + 1) / 2) := hdiv2.symm
              _ = 2 * (2 ^ k * (((a * r2.1 + 1) / 2) / 2 ^ k) +
                    ((a * r2.1 + 1) / 2) % 2 ^ k) := by rw [hd2]
              _ = (2 * 2 ^ k) * (((a * r2.1 + 1) / 2) / 2 ^ k) +
                    2 * (((a * r2.1 + 1) / 2) % 2 ^ k) := by ring
              _ = 2 ^ (k + 1) * (((a * r2.1 + 1) / 2) / 2 ^ k) +
                    2 * (((a * r2.1 + 1) / 2) % 2 ^ k) := by rw [← h2p]
          rw [hq1, hq2, hstep_mod]
          rw [Nat.mul_add_mod, Nat.mul_add_mod]
        have hmodeq : a * r1.1 ≡ a * r2.1 [MOD 2 ^ (k + 1)] := by
          have h1 : a * r1.1 + 1 ≡ a * r2.1 + 1 [MOD 2 ^ (k + 1)] := hmod_mul
          exact Nat.ModEq.add_right_cancel' 1 h1
        have hcop : Nat.Coprime a (2 ^ (k + 1)) := by
          refine Nat.Coprime.pow_right (k + 1) ?_
          rw [Nat.coprime_comm, Nat.coprime_two_left]
          exact Nat.odd_iff.mpr ha_odd
        have hr_modeq : r1.1 ≡ r2.1 [MOD 2 ^ (k + 1)] :=
          Nat.ModEq.cancel_left_of_coprime hcop.symm hmodeq
        change r1.1 % 2 ^ (k + 1) = r2.1 % 2 ^ (k + 1) at hr_modeq
        rw [Nat.mod_eq_of_lt r1.2, Nat.mod_eq_of_lt r2.2] at hr_modeq
        exact hr_modeq
  have hcard : Fintype.card (Fin (2 ^ k)) = Fintype.card (Fin k → Bool) := by
    simp
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩

private theorem card_filter_add_card_filter_not_aux {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] : (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not s s p),
    Finset.filter_union_filter_not_eq]

theorem parityOddCount_genParityVec (a : ℕ) {j k : ℕ} (hjk : j ≤ k) (n : ℕ) :
    parityOddCount j (genParityVec a k n) = genCompOddCount a j n := by
  induction j generalizing k n with
  | zero => simp [parityOddCount, genCompOddCount]
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      have hjk' : j ≤ k := by omega
      have hsplit : parityOddCount (j + 1) (genParityVec a (k + 1) n) =
          (if genParityVec a (k + 1) n ⟨0, Nat.succ_pos k⟩ = true then 1 else 0) +
          parityOddCount j (genParityVec a k (genCompStep a n)) := by
        unfold parityOddCount
        have hpart : (Finset.univ.filter fun i : Fin (k + 1) =>
            i.1 < j + 1 ∧ genParityVec a (k + 1) n i = true).card =
            (if genParityVec a (k + 1) n ⟨0, Nat.succ_pos k⟩ = true then 1 else 0) +
            (Finset.univ.filter fun i : Fin k =>
              i.1 < j ∧ genParityVec a k (genCompStep a n) i = true).card := by
          set S := Finset.univ.filter (fun i : Fin (k + 1) =>
            i.1 < j + 1 ∧ genParityVec a (k + 1) n i = true)
          set T := Finset.univ.filter (fun i : Fin k =>
            i.1 < j ∧ genParityVec a k (genCompStep a n) i = true)
          have hT_eq : (S.filter fun i : Fin (k + 1) => i.1 ≠ 0).card = T.card := by
            refine Finset.card_bij (fun i hi => ⟨i.1 - 1, by
              have hne : i.1 ≠ 0 := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_
            · intro i hi
              simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              rcases hi with ⟨⟨hlt, hbit⟩, hne⟩
              refine ⟨by omega, ?_⟩
              have hi_eq : i = (⟨i.1 - 1, by omega⟩ : Fin k).succ := Fin.ext (by simp; omega)
              rw [hi_eq] at hbit
              simpa [genParityVec, genCompIter] using hbit
            · intro i1 hi1 i2 hi2 h
              have h1 : i1.1 ≠ 0 := (Finset.mem_filter.mp hi1).2
              have h2 : i2.1 ≠ 0 := (Finset.mem_filter.mp hi2).2
              have hv := congrArg Fin.val h; dsimp only at hv
              exact Fin.ext (by omega)
            · intro i hi
              simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hi
              refine ⟨i.succ, ?_, Fin.ext (by simp)⟩
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨⟨by simp; omega, by simpa [genParityVec, genCompIter] using hi.2⟩, by simp⟩
          have hS_split : S.card = (S.filter fun i : Fin (k + 1) => i.1 = 0).card +
              (S.filter fun i : Fin (k + 1) => i.1 ≠ 0).card :=
            (card_filter_add_card_filter_not_aux S (fun i : Fin (k + 1) => i.1 = 0)).symm
          rw [hS_split, hT_eq]
          congr 1
          by_cases hb : genParityVec a (k + 1) n ⟨0, Nat.succ_pos k⟩ = true
          · simp only [hb, ↓reduceIte]
            have hsing : S.filter (fun i : Fin (k + 1) => i.1 = 0) = {⟨0, Nat.succ_pos k⟩} := by
              ext i; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              constructor
              · rintro ⟨_, hi0⟩; exact Fin.ext hi0
              · rintro rfl; exact ⟨⟨Nat.succ_pos j, hb⟩, rfl⟩
            rw [hsing, Finset.card_singleton]
          · have hite : (if genParityVec a (k + 1) n ⟨0, Nat.succ_pos k⟩ = true then 1 else 0) = 0 := by
              split_ifs; rfl
            rw [hite]
            have hemp : S.filter (fun i : Fin (k + 1) => i.1 = 0) = ∅ := by
              ext i; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
              rintro ⟨⟨_, hbit⟩, hi0⟩
              have hi : i = ⟨0, Nat.succ_pos k⟩ := Fin.ext hi0
              exact hb (hi ▸ hbit)
            rw [hemp, Finset.card_empty]
        exact hpart
      rw [hsplit, ih hjk']
      simp only [genCompOddCount, genParityVec, genCompIter]
      by_cases hn : n % 2 = 0
      · simp [hn]
      · have h1 : n % 2 = 1 := by omega
        simp [h1]

/-- Word-level `a`-slope survival predicate: `∀ 1 ≤ j ≤ k, 2^j ≤ a ^ parityOddCount j w`. -/
def IsGenSurvWord (a k : ℕ) (w : Fin k → Bool) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ k → 2 ^ j ≤ a ^ parityOddCount j w

/-- Exact number of `a`-surviving parity words of length `k` with `o` odd steps. -/
noncomputable def genSurvWordCount (a k o : ℕ) : ℕ :=
  (Finset.univ.filter fun w : Fin k → Bool => parityOddCount k w = o ∧ IsGenSurvWord a k w).card

/-- Total number of `a`-surviving parity words of length `k`. -/
noncomputable def genSurvWordTotal (a k : ℕ) : ℕ :=
  (Finset.univ.filter fun w : Fin k → Bool => IsGenSurvWord a k w).card

/-- Exact probability of surviving to step `k` with exact odd count `o`. -/
noncomputable def genSurvProbState (a k o : ℕ) : ℝ :=
  (genSurvWordCount a k o : ℝ) / (2 : ℝ) ^ k

/-- Exact probability of surviving up to step `k`: `p_k(a) = genSurvWordTotal a k / 2^k`. -/
noncomputable def genSurvProbTrunc (a k : ℕ) : ℝ :=
  (genSurvWordTotal a k : ℝ) / (2 : ℝ) ^ k

theorem parityOddCount_le_len {k : ℕ} (w : Fin k → Bool) : parityOddCount k w ≤ k := by
  unfold parityOddCount
  calc (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_filter_le _ _
    _ = k := by simp

theorem genSurvWordTotal_eq_sum (a k : ℕ) :
    genSurvWordTotal a k = ∑ o ∈ Finset.range (k + 1), genSurvWordCount a k o := by
  unfold genSurvWordTotal genSurvWordCount
  have hmaps : ∀ w ∈ (Finset.univ.filter fun w : Fin k → Bool => IsGenSurvWord a k w),
      parityOddCount k w ∈ Finset.range (k + 1) := by
    intro w _; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (parityOddCount_le_len w))
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun o _ => ?_
  congr 1; ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto

theorem genSurvProbTrunc_eq_sum (a k : ℕ) :
    genSurvProbTrunc a k = ∑ o ∈ Finset.range (k + 1), genSurvProbState a k o := by
  unfold genSurvProbTrunc genSurvProbState
  rw [genSurvWordTotal_eq_sum, Nat.cast_sum, Finset.sum_div]

theorem genSurvWordCount_zero (a o : ℕ) :
    genSurvWordCount a 0 o = if o = 0 then 1 else 0 := by
  unfold genSurvWordCount
  have h1 : ∀ w : Fin 0 → Bool, parityOddCount 0 w = 0 ∧ IsGenSurvWord a 0 w := by
    intro w; refine ⟨parityOddCount_zero w, fun j hj1 hj0 => by omega⟩
  by_cases ho : o = 0
  · subst ho
    simp only [↓reduceIte]
    have hall : (Finset.univ.filter fun w : Fin 0 → Bool =>
        parityOddCount 0 w = 0 ∧ IsGenSurvWord a 0 w) = Finset.univ := by
      ext w; simp [h1 w]
    rw [hall, Finset.card_univ]; simp
  · simp only [ho, ↓reduceIte]
    have hemp : (Finset.univ.filter fun w : Fin 0 → Bool =>
        parityOddCount 0 w = o ∧ IsGenSurvWord a 0 w) = ∅ := by
      ext w; simp [(h1 w).1, Ne.symm ho]
    rw [hemp, Finset.card_empty]

theorem genSurvWordCount_eq_zero_of_gt (a k o : ℕ) (hgt : k < o) :
    genSurvWordCount a k o = 0 := by
  unfold genSurvWordCount
  have hemp : (Finset.univ.filter fun w : Fin k → Bool =>
      parityOddCount k w = o ∧ IsGenSurvWord a k w) = ∅ := by
    ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro ⟨heq, _⟩; have := parityOddCount_le_len w; omega
  rw [hemp, Finset.card_empty]

private theorem parityOddCount_snoc {k j : ℕ} (hj : j ≤ k) (w : Fin k → Bool) (b : Bool) :
    parityOddCount j (Fin.snoc w b) = parityOddCount j w := by
  unfold parityOddCount
  refine Finset.card_bij (fun i hi => ⟨i.1, by
    have := (Finset.mem_filter.mp hi).2.1; omega⟩) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    refine ⟨hi.1, ?_⟩
    have hi_eq : i = (⟨i.1, by omega⟩ : Fin k).castSucc := Fin.ext rfl
    rw [hi_eq, Fin.snoc_castSucc] at hi
    exact hi.2
  · intro i1 _ i2 _ h; exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) h)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨i.castSucc, ?_, Fin.ext rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hi.1, by simpa [Fin.snoc_castSucc] using hi.2⟩

private theorem parityOddCount_snoc_last {k : ℕ} (w : Fin k → Bool) (b : Bool) :
    parityOddCount (k + 1) (Fin.snoc w b) = parityOddCount k w + if b = true then 1 else 0 := by
  rw [parityOddCount_succ (Nat.lt_succ_self k), parityOddCount_snoc le_rfl]
  have hlast : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = Fin.last k := Fin.ext rfl
  rw [hlast, Fin.snoc_last]

/-- **Exact Pascal-with-Barrier Recurrence for `genSurvWordCount a (k + 1) o`** (ALL `a, k, o : ℕ`)! -/
theorem genSurvWordCount_succ (a k o : ℕ) :
    genSurvWordCount a (k + 1) o =
      if a ^ o < 2 ^ (k + 1) then 0
      else genSurvWordCount a k o + if o = 0 then 0 else genSurvWordCount a k (o - 1) := by
  by_cases hlt : a ^ o < 2 ^ (k + 1)
  · simp only [hlt, ↓reduceIte]
    unfold genSurvWordCount
    have hemp : (Finset.univ.filter fun w : Fin (k + 1) → Bool =>
        parityOddCount (k + 1) w = o ∧ IsGenSurvWord a (k + 1) w) = ∅ := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨ho, hsurv⟩
      have hge := hsurv (k + 1) (Nat.succ_pos k) le_rfl
      rw [ho] at hge; omega
    rw [hemp, Finset.card_empty]
  · simp only [hlt, ↓reduceIte]
    have hge : 2 ^ (k + 1) ≤ a ^ o := by omega
    set S := Finset.univ.filter (fun w : Fin (k + 1) → Bool =>
      parityOddCount (k + 1) w = o ∧ IsGenSurvWord a (k + 1) w)
    have hsplit : S.card = (S.filter fun w => w (Fin.last k) = false).card +
        (S.filter fun w => w (Fin.last k) = true).card := by
      have h := card_filter_add_card_filter_not_aux S
        (fun w : Fin (k + 1) → Bool => w (Fin.last k) = false)
      rw [← h]
      congr 1; congr 1; ext w; simp only [Finset.mem_filter]; cases w (Fin.last k) <;> simp
    change S.card = _
    rw [hsplit]
    have hfalse : (S.filter fun w => w (Fin.last k) = false).card = genSurvWordCount a k o := by
      unfold genSurvWordCount
      refine Finset.card_bij (fun w _ => Fin.init w) ?_ ?_ ?_
      · intro w hw
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        have hw_snoc : w = Fin.snoc (Fin.init w) false := by
          conv_lhs => rw [← Fin.snoc_init_self w, hw.2]
        rw [hw_snoc, parityOddCount_snoc_last] at hw
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hw
        refine ⟨hw.1.1, fun j hj1 hjk => ?_⟩
        have h := hw.1.2 j hj1 (Nat.le_succ_of_le hjk)
        rwa [parityOddCount_snoc hjk] at h
      · intro w1 hw1 w2 hw2 hinit
        have h1 : w1 (Fin.last k) = false := (Finset.mem_filter.mp hw1).2
        have h2 : w2 (Fin.last k) = false := (Finset.mem_filter.mp hw2).2
        rw [← Fin.snoc_init_self w1, ← Fin.snoc_init_self w2, h1, h2, hinit]
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        refine ⟨Fin.snoc w false, ?_, ?_⟩
        · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.snoc_last]
          refine ⟨⟨by rw [parityOddCount_snoc_last]; simp [hw.1], fun j hj1 hjk1 => ?_⟩, trivial⟩
          rcases Nat.lt_or_eq_of_le hjk1 with hltj | rfl
          · rw [parityOddCount_snoc (Nat.le_of_lt_succ hltj)]
            exact hw.2 j hj1 (Nat.le_of_lt_succ hltj)
          · rw [parityOddCount_snoc_last]; simp [hw.1, hge]
        · funext i; simp [Fin.init, Fin.snoc_castSucc]
    have htrue : (S.filter fun w => w (Fin.last k) = true).card =
        if o = 0 then 0 else genSurvWordCount a k (o - 1) := by
      by_cases ho0 : o = 0
      · subst ho0; simp only [↓reduceIte]
        have hemp : S.filter (fun w => w (Fin.last k) = true) = ∅ := by
          ext w; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨⟨ho, _⟩, hlast⟩
          have hw_snoc : w = Fin.snoc (Fin.init w) true := by
            conv_lhs => rw [← Fin.snoc_init_self w, hlast]
          rw [hw_snoc, parityOddCount_snoc_last] at ho
          simp at ho
        rw [hemp, Finset.card_empty]
      · simp only [ho0, ↓reduceIte]
        unfold genSurvWordCount
        refine Finset.card_bij (fun w _ => Fin.init w) ?_ ?_ ?_
        · intro w hw
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          have hw_snoc : w = Fin.snoc (Fin.init w) true := by
            conv_lhs => rw [← Fin.snoc_init_self w, hw.2]
          rw [hw_snoc, parityOddCount_snoc_last] at hw
          simp only [↓reduceIte] at hw
          refine ⟨by omega, fun j hj1 hjk => ?_⟩
          have h := hw.1.2 j hj1 (Nat.le_succ_of_le hjk)
          rwa [parityOddCount_snoc hjk] at h
        · intro w1 hw1 w2 hw2 hinit
          have h1 : w1 (Fin.last k) = true := (Finset.mem_filter.mp hw1).2
          have h2 : w2 (Fin.last k) = true := (Finset.mem_filter.mp hw2).2
          rw [← Fin.snoc_init_self w1, ← Fin.snoc_init_self w2, h1, h2, hinit]
        · intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
          refine ⟨Fin.snoc w true, ?_, ?_⟩
          · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.snoc_last]
            have ho_add : parityOddCount k w + 1 = o := by omega
            refine ⟨⟨by rw [parityOddCount_snoc_last]; simp [ho_add], fun j hj1 hjk1 => ?_⟩, trivial⟩
            rcases Nat.lt_or_eq_of_le hjk1 with hltj | rfl
            · rw [parityOddCount_snoc (Nat.le_of_lt_succ hltj)]
              exact hw.2 j hj1 (Nat.le_of_lt_succ hltj)
            · rw [parityOddCount_snoc_last]; simp [ho_add, hge]
          · funext i; simp [Fin.init, Fin.snoc_castSucc]
    rw [hfalse, htrue]

/-- Exact probability transition for `genSurvProbState`:
`p_{k+1}(o) = 0` if `a^o < 2^{k+1}`, else `(p_k(o) + p_k(o - 1)) / 2`! -/
theorem genSurvProbState_succ (a k o : ℕ) :
    genSurvProbState a (k + 1) o =
      if a ^ o < 2 ^ (k + 1) then 0
      else (genSurvProbState a k o + if o = 0 then 0 else genSurvProbState a k (o - 1)) / 2 := by
  unfold genSurvProbState
  rw [genSurvWordCount_succ]
  split_ifs with hlt ho0
  · simp
  · simp [pow_succ]; ring
  · push_cast; rw [pow_succ]; ring

/-- Exact conservation law for ALL odd `a : ℕ` (`a % 2 = 1`) and ALL `k : ℕ`:
`2 * genSurvWordTotal a k = genSurvWordTotal a (k + 1) + genStopCount a (k + 1)`! -/
theorem two_mul_genSurvWordTotal_eq {a : ℕ} (ha_odd : a % 2 = 1) (k : ℕ) :
    2 * genSurvWordTotal a k = genSurvWordTotal a (k + 1) + genStopCount a (k + 1) := by
  -- Express genStopCount a (k + 1) via parity words using genParityVec_bijective
  have hstop_word : genStopCount a (k + 1) =
      (Finset.univ.filter fun w : Fin (k + 1) → Bool =>
        a ^ parityOddCount (k + 1) w < 2 ^ (k + 1) ∧
        ∀ j, 1 ≤ j → j ≤ k → 2 ^ j ≤ a ^ parityOddCount j w).card := by
    unfold genStopCount
    have hbij := genParityVec_bijective ha_odd (k + 1)
    refine Finset.card_bij (fun r hr => genParityVec a (k + 1) r) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr
      rcases hr with ⟨hrlt, hfin, heq⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hfind : Nat.find hfin = k + 1 := by
        unfold genStop2 at heq; simpa only [hfin, ↓reduceDIte] using heq
      have hsp := Nat.find_spec hfin
      rw [hfind, genOddCount2_natCast] at hsp
      refine ⟨by rw [parityOddCount_genParityVec a le_rfl]; exact hsp.2, fun j hj1 hjk => ?_⟩
      rw [parityOddCount_genParityVec a (Nat.le_succ_of_le hjk)]
      by_contra hlt; push Not at hlt
      apply Nat.find_min hfin (show j < Nat.find hfin by omega)
      rw [genOddCount2_natCast]; exact ⟨hj1, hlt⟩
    · intro r1 hr1 r2 hr2 h
      have h1 : r1 < 2 ^ (k + 1) := Finset.mem_range.mp (Finset.mem_filter.mp hr1).1
      have h2 : r2 < 2 ^ (k + 1) := Finset.mem_range.mp (Finset.mem_filter.mp hr2).1
      exact congrArg Fin.val (hbij.1 (a₁ := ⟨r1, h1⟩) (a₂ := ⟨r2, h2⟩) h)
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      obtain ⟨r, hr⟩ := hbij.2 w
      dsimp only at hr
      refine ⟨r.1, ?_, hr⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      have hfin : HasFiniteGenStop2 a (r.1 : ℤ_[2]) := by
        refine ⟨k + 1, Nat.succ_pos k, ?_⟩
        rw [genOddCount2_natCast, ← parityOddCount_genParityVec a (k := k + 1) le_rfl, hr]
        exact hw.1
      refine ⟨r.2, hfin, ?_⟩
      unfold genStop2; simp only [hfin, ↓reduceDIte]
      apply le_antisymm
      · apply Nat.find_min' hfin
        rw [genOddCount2_natCast, ← parityOddCount_genParityVec a (k := k + 1) le_rfl, hr]
        exact ⟨Nat.succ_pos k, hw.1⟩
      · by_contra hlt; push Not at hlt
        have hsp := Nat.find_spec hfin
        have hlt_le : Nat.find hfin ≤ k + 1 := by omega
        have hsp2 := hsp.2
        rw [genOddCount2_natCast, ← parityOddCount_genParityVec a (k := k + 1) hlt_le, hr] at hsp2
        have hge := hw.2 (Nat.find hfin) hsp.1 (by omega)
        omega
  -- Now partition all 2 * genSurvWordTotal a k extensions (w, b) by whether a^{o_{k+1}} ≥ 2^{k+1}
  set E := Finset.univ.filter (fun w : Fin (k + 1) → Bool =>
    ∀ j, 1 ≤ j → j ≤ k → 2 ^ j ≤ a ^ parityOddCount j w)
  have hE_card : E.card = 2 * genSurvWordTotal a k := by
    unfold genSurvWordTotal
    have h2 : (2 : ℕ) = (Finset.univ : Finset Bool).card := by decide
    rw [h2, ← Finset.card_product]
    refine Finset.card_bij (fun w _ => (w (Fin.last k), Fin.init w)) ?_ ?_ ?_
    · intro w hw
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hw ⊢
      intro j hj1 hjk
      have h := hw j hj1 hjk
      have hw_snoc : w = Fin.snoc (Fin.init w) (w (Fin.last k)) := (Fin.snoc_init_self w).symm
      rwa [hw_snoc, parityOddCount_snoc hjk] at h
    · intro w1 _ w2 _ h
      have hb : w1 (Fin.last k) = w2 (Fin.last k) := congrArg Prod.fst h
      have hi : Fin.init w1 = Fin.init w2 := congrArg Prod.snd h
      rw [← Fin.snoc_init_self w1, ← Fin.snoc_init_self w2, hb, hi]
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨Fin.snoc p.2 p.1, ?_, Prod.ext (by simp) (by simp)⟩
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
      intro j hj1 hjk
      rw [parityOddCount_snoc hjk]
      exact hp j hj1 hjk
  have hpart := card_filter_add_card_filter_not_aux E
    (fun w : Fin (k + 1) → Bool => 2 ^ (k + 1) ≤ a ^ parityOddCount (k + 1) w)
  rw [hE_card] at hpart
  have hsurv_eq : (E.filter fun w => 2 ^ (k + 1) ≤ a ^ parityOddCount (k + 1) w).card =
      genSurvWordTotal a (k + 1) := by
    unfold genSurvWordTotal IsGenSurvWord
    congr 1; ext w; simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hprev, htop⟩ j hj1 hjk1
      rcases Nat.lt_or_eq_of_le hjk1 with hlt | rfl
      · exact hprev j hj1 (Nat.le_of_lt_succ hlt)
      · exact htop
    · intro hall
      exact ⟨fun j hj1 hjk => hall j hj1 (Nat.le_succ_of_le hjk), hall (k + 1) (Nat.succ_pos k) le_rfl⟩
  have hstop_eq : (E.filter fun w => ¬ 2 ^ (k + 1) ≤ a ^ parityOddCount (k + 1) w).card =
      genStopCount a (k + 1) := by
    rw [hstop_word]
    congr 1; ext w; simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
    tauto
  rw [hsurv_eq, hstop_eq] at hpart
  exact hpart.symm

theorem genSurvProbTrunc_sub_succ {a : ℕ} (ha_odd : a % 2 = 1) (k : ℕ) :
    genSurvProbTrunc a k - genSurvProbTrunc a (k + 1) =
      (genStopCount a (k + 1) : ℝ) / (2 : ℝ) ^ (k + 1) := by
  unfold genSurvProbTrunc
  have h := two_mul_genSurvWordTotal_eq ha_odd k
  have hR : (2 : ℝ) * (genSurvWordTotal a k : ℝ) =
      (genSurvWordTotal a (k + 1) : ℝ) + (genStopCount a (k + 1) : ℝ) := by exact_mod_cast h
  rw [pow_succ']
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  field_simp [hpos.ne']
  linarith only [hR]

theorem genSurvProbTrunc_three_eq_terrasTailDensity (k : ℕ) :
    genSurvProbTrunc 3 k = terrasTailDensity k := by
  induction k with
  | zero =>
    rw [terrasTailDensity_zero, genSurvProbTrunc_eq_sum]
    simp [genSurvProbState, genSurvWordCount_zero]
  | succ k ih =>
    have h1 := genSurvProbTrunc_sub_succ (a := 3) (by norm_num) k
    have h2 : terrasTailDensity k - terrasTailDensity (k + 1) = terrasDensity (k + 1) := by
      have := terrasTailDensity_succ k; linarith only [this]
    have h3 : (genStopCount 3 (k + 1) : ℝ) / (2 : ℝ) ^ (k + 1) = terrasDensity (k + 1) := by
      unfold terrasDensity; rw [genStopCount_three_eq_terrasStopClasses]
    linarith only [ih, h1, h2, h3]

theorem genSurvProbTrunc_eq_one_sub_genTerrasCumDensity (a k : ℕ) :
    genSurvProbTrunc a k = 1 - genTerrasCumDensity a k := by
  unfold genSurvProbTrunc genTerrasCumDensity
  have hbij := genParityVec_bijective (a := 3) (by norm_num) k
  have hcomp_eq : ∀ r : Fin (2 ^ k), genParityVec 3 k r.1 = compParityVec k r.1 := by
    intro r; funext i; simp [genParityVec, compParityVec, genCompIter_three_eq]
  have hsurv_card : genSurvWordTotal a k =
      (Finset.univ.filter fun r : Fin (2 ^ k) =>
        ¬ ∃ j ∈ Finset.Icc 1 k, a ^ compOddCount j r.1 < 2 ^ j).card := by
    unfold genSurvWordTotal IsGenSurvWord
    refine (Finset.card_bij (fun r _ => genParityVec 3 k r.1) ?_ ?_ ?_).symm
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc, not_exists, not_and,
        not_lt] at hr ⊢
      intro j hj1 hjk
      rw [parityOddCount_genParityVec 3 hjk, genCompOddCount_three_eq]
      exact hr j ⟨hj1, hjk⟩
    · intro r1 _ r2 _ h; exact hbij.1 h
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      obtain ⟨r, hr⟩ := hbij.2 w
      dsimp only at hr
      refine ⟨r, ?_, hr⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc, not_exists, not_and,
        not_lt]
      intro j ⟨hj1, hjk⟩
      rw [← genCompOddCount_three_eq, ← parityOddCount_genParityVec 3 (k := k) hjk, hr]
      exact hw j hj1 hjk
  have hpart := card_filter_add_card_filter_not_aux
    (Finset.univ : Finset (Fin (2 ^ k)))
    (fun r : Fin (2 ^ k) => ∃ j ∈ Finset.Icc 1 k, a ^ compOddCount j r.1 < 2 ^ j)
  rw [Finset.card_univ, Fintype.card_fin, ← hsurv_card] at hpart
  have hR : ((Finset.univ.filter fun r : Fin (2 ^ k) =>
      ∃ j ∈ Finset.Icc 1 k, a ^ compOddCount j r.1 < 2 ^ j).card : ℝ) +
      (genSurvWordTotal a k : ℝ) = (2 : ℝ) ^ k := by exact_mod_cast hpart
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  field_simp [hpos.ne']
  linarith only [hR]

/-! ### Exact Small-Horizon Pure-`ℕ` DP (`exactDP`, `K ≤ 50`), Odd `C_n` Witnesses, & Parity Bias -/

/-- Exact sum of a list of natural numbers (named `sumList` cleanly). -/
def sumList : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + sumList xs

/-- Exact Pascal step on a shifted list `[v_0, …, v_m]` → `[v_0, v_0+v_1, …, v_{m-1}+v_m, v_m]`. -/
def addPairExact : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: addPairExact xs ys

def forceListNat : List ℕ → Bool
  | [] => true
  | x :: xs => (x == 0 || true) && forceListNat xs

/-- Exact pure-`ℕ` DP state tracking `(step, pow2, powA, oMin, vals, oddStopScaled, evenStopScaled)`. -/
inductive ExactDPSt where
  | mk (step pow2 powA oMin : ℕ) (vals : List ℕ) (oddStop evenStop : ℕ)

/-- Clean exact DP transition step for general `a ≥ 3`. -/
def exactStepClean (a : ℕ) : ExactDPSt → ExactDPSt
  | .mk step pow2 powA oMin vals oddStop evenStop =>
    let step' := step + 1
    let pow2' := 2 * pow2
    let nxt0 := addPairExact vals (0 :: vals)
    let (powA', oMin', vals', cStop) :=
      if powA < pow2' then (a * powA, oMin + 1, nxt0.tail, nxt0.headD 0)
      else (powA, oMin, nxt0, 0)
    let odd' := 2 * oddStop + if step' % 2 = 1 then cStop else 0
    let even' := 2 * evenStop + if step' % 2 = 0 then cStop else 0
    .mk step' pow2' powA' oMin' vals' odd' even'

/-- Strictly-forced version of `exactStepClean` for sub-second pure-kernel evaluation. -/
def exactStep (a : ℕ) (st : ExactDPSt) : ExactDPSt :=
  match exactStepClean a st with
  | .mk step pow2 powA oMin vals oddStop evenStop =>
    if forceListNat vals && (oddStop == 0 || true) && (evenStop == 0 || true) then
      .mk step pow2 powA oMin vals oddStop evenStop
    else
      .mk step pow2 powA oMin vals oddStop evenStop

theorem exactStep_eq_clean (a : ℕ) (st : ExactDPSt) : exactStep a st = exactStepClean a st := by
  unfold exactStep
  cases exactStepClean a st with
  | mk step pow2 powA oMin vals oddStop evenStop =>
    dsimp only; split_ifs <;> rfl

/-- Binary-doubling exact DP runner (`2^k` steps, recursion depth `O(k)`). -/
def runExactPow (a : ℕ) : ℕ → ExactDPSt → ExactDPSt
  | 0, st => exactStep a st
  | k + 1, st =>
    match runExactPow a k st with
    | .mk s p2 pA om vs os es => runExactPow a k (.mk s p2 pA om vs os es)

/-- Linear exact DP runner (`n` steps) for exact soundness induction. -/
def runExactN (a : ℕ) : ℕ → ExactDPSt → ExactDPSt
  | 0, st => st
  | n + 1, st => runExactN a n (exactStepClean a st)

theorem runExactN_add (a m n : ℕ) (st : ExactDPSt) :
    runExactN a (m + n) st = runExactN a n (runExactN a m st) := by
  induction m generalizing st with
  | zero => simp [runExactN]
  | succ m ih =>
    rw [show m + 1 + n = (m + n) + 1 by omega]
    exact ih (exactStepClean a st)

theorem runExactPow_eq_runExactN (a k : ℕ) (st : ExactDPSt) :
    runExactPow a k st = runExactN a (2 ^ k) st := by
  induction k generalizing st with
  | zero => simp [runExactPow, runExactN, exactStep_eq_clean]
  | succ k ih =>
    unfold runExactPow
    rw [ih st]
    cases h : runExactN a (2 ^ k) st with
    | mk s p2 pA om vs os es =>
      dsimp only
      rw [ih, ← h, ← runExactN_add, show 2 ^ k + 2 ^ k = 2 ^ (k + 1) by rw [pow_succ']; ring]

def initExactDP : ExactDPSt := .mk 0 1 1 0 [1] 0 0

private theorem addPairExact_getD (xs : List ℕ) (i : ℕ) :
    (addPairExact xs (0 :: xs)).getD i 0 =
      xs.getD i 0 + if i = 0 then 0 else xs.getD (i - 1) 0 := by
  have hgen : ∀ (as bs : List ℕ) (i : ℕ),
      (addPairExact as bs).getD i 0 = as.getD i 0 + bs.getD i 0 := by
    intro as
    induction as with
    | nil => intro bs i; simp [addPairExact]
    | cons x xs ih =>
      intro bs i
      cases bs with
      | nil => simp [addPairExact]
      | cons y ys =>
        cases i with
        | zero => simp [addPairExact]
        | succ i => simp only [addPairExact, List.getD_cons_succ]; exact ih ys i
  rw [hgen]
  cases i with
  | zero => simp
  | succ i => simp

private theorem addPairExact_length (xs : List ℕ) :
    (addPairExact xs (0 :: xs)).length = xs.length + 1 := by
  have hgen : ∀ (as bs : List ℕ), (addPairExact as bs).length = max as.length bs.length := by
    intro as
    induction as with
    | nil => intro bs; simp [addPairExact]
    | cons x xs ih =>
      intro bs
      cases bs with
      | nil => simp [addPairExact]
      | cons y ys => simp [addPairExact, ih, Nat.succ_max_succ]
  rw [hgen]
  simp

private theorem sumList_eq_sum_range (xs : List ℕ) :
    sumList xs = ∑ i ∈ Finset.range xs.length, xs.getD i 0 := by
  induction xs with
  | nil => simp [sumList]
  | cons x xs ih =>
    simp only [sumList, List.length_cons, Finset.sum_range_succ', List.getD_cons_zero,
      List.getD_cons_succ, ih]
    ring

def exactDP_step : ExactDPSt → ℕ | .mk s _ _ _ _ _ _ => s
def exactDP_pow2 : ExactDPSt → ℕ | .mk _ p2 _ _ _ _ _ => p2
def exactDP_powA : ExactDPSt → ℕ | .mk _ _ pA _ _ _ _ => pA
def exactDP_oMin : ExactDPSt → ℕ | .mk _ _ _ om _ _ _ => om
def exactDP_vals : ExactDPSt → List ℕ | .mk _ _ _ _ vals _ _ => vals
def exactDP_tot : ExactDPSt → ℕ | .mk _ _ _ _ vals _ _ => sumList vals
def exactDP_odd : ExactDPSt → ℕ | .mk _ _ _ _ _ os _ => os
def exactDP_even : ExactDPSt → ℕ | .mk _ _ _ _ _ _ es => es

/-- Soundness invariant for `ExactDPSt` (`a ≥ 3`, odd): tracks exact `genSurvWordCount a step (oMin + i)`
and exact scaled sums of odd-step and even-step `genStopCount`! -/
structure ExactDPInv (a : ℕ) (st : ExactDPSt) : Prop where
  hpow2 : exactDP_pow2 st = 2 ^ exactDP_step st
  hpowA : exactDP_powA st = a ^ exactDP_oMin st
  hsurv : 2 ^ exactDP_step st ≤ a ^ exactDP_oMin st
  hmin : exactDP_oMin st = 0 ∨ a ^ (exactDP_oMin st - 1) < 2 ^ exactDP_step st
  hlen : exactDP_oMin st + (exactDP_vals st).length = exactDP_step st + 1
  hvals : ∀ i < (exactDP_vals st).length,
    (exactDP_vals st).getD i 0 = genSurvWordCount a (exactDP_step st) (exactDP_oMin st + i)
  hodd : (exactDP_odd st : ℝ) / (2 : ℝ) ^ exactDP_step st =
    ∑ k ∈ (Finset.Icc 1 (exactDP_step st)).filter Odd, (genStopCount a k : ℝ) / (2 : ℝ) ^ k
  heven : (exactDP_even st : ℝ) / (2 : ℝ) ^ exactDP_step st =
    ∑ k ∈ (Finset.Icc 1 (exactDP_step st)).filter Even, (genStopCount a k : ℝ) / (2 : ℝ) ^ k

theorem exactDPInv_init (a : ℕ) : ExactDPInv a initExactDP := by
  refine ⟨rfl, by simp [exactDP_powA, exactDP_oMin, initExactDP],
    by simp [exactDP_step, exactDP_oMin, initExactDP], Or.inl rfl,
    by simp [exactDP_step, exactDP_oMin, exactDP_vals, initExactDP], ?_,
    by simp [exactDP_odd, exactDP_step, initExactDP],
    by simp [exactDP_even, exactDP_step, initExactDP]⟩
  intro i hi
  have hi0 : i = 0 := by simp [exactDP_vals, initExactDP] at hi; omega
  subst hi0; simp [exactDP_vals, exactDP_step, exactDP_oMin, initExactDP, genSurvWordCount_zero]

private theorem genSurvWordCount_eq_zero_of_lt_oMin {a step oMin o : ℕ}
    (hmin : oMin = 0 ∨ a ^ (oMin - 1) < 2 ^ step) (ho : o < oMin) (ha : 1 ≤ a) :
    genSurvWordCount a step o = 0 := by
  rcases hmin with rfl | hlt
  · omega
  · have hpow : a ^ o ≤ a ^ (oMin - 1) := Nat.pow_le_pow_right ha (by omega)
    have hlt' : a ^ o < 2 ^ step := lt_of_le_of_lt hpow hlt
    cases step with
    | zero => simp at hlt'; omega
    | succ step => rw [genSurvWordCount_succ]; simp [hlt']

theorem exactDPInv_step {a : ℕ} (ha3 : 3 ≤ a) (ha_odd : a % 2 = 1) {st : ExactDPSt}
    (hinv : ExactDPInv a st) : ExactDPInv a (exactStepClean a st) := by
  cases st with
  | mk step pow2 powA oMin vals oddStop evenStop =>
    rcases hinv with ⟨hp2, hpA, hsurv, hmin, hlen, hvals, hodd, heven⟩
    dsimp only [exactDP_step, exactDP_pow2, exactDP_powA, exactDP_oMin, exactDP_vals,
      exactDP_odd, exactDP_even] at hp2 hpA hsurv hmin hlen hvals hodd heven
    have ha1 : 1 ≤ a := by omega
    unfold exactStepClean
    dsimp only
    have hval_all : ∀ i : ℕ, vals.getD i 0 = genSurvWordCount a step (oMin + i) := by
      intro i
      by_cases hi : i < vals.length
      · exact hvals i hi
      · rw [List.getD_eq_default _ _ (by omega)]
        exact (genSurvWordCount_eq_zero_of_gt a step (oMin + i) (by omega)).symm
    have hnxt_all : ∀ i : ℕ, (addPairExact vals (0 :: vals)).getD i 0 =
        genSurvWordCount a step (oMin + i) +
          if oMin + i = 0 then 0 else genSurvWordCount a step (oMin + i - 1) := by
      intro i
      rw [addPairExact_getD, hval_all i]
      congr 1
      by_cases hi0 : i = 0
      · subst hi0; simp only [add_zero, ↓reduceIte]
        by_cases ho0 : oMin = 0
        · simp [ho0]
        · simp only [ho0, ↓reduceIte]
          exact (genSurvWordCount_eq_zero_of_lt_oMin hmin (by omega) ha1).symm
      · have hne : oMin + i ≠ 0 := by omega
        simp only [hi0, hne, ↓reduceIte]
        rw [hval_all (i - 1)]
        congr 1; omega
    -- Compute exact genStopCount a (step + 1) from conservation law!
    have htot_step : genSurvWordTotal a step = sumList vals := by
      rw [genSurvWordTotal_eq_sum, sumList_eq_sum_range]
      have hsplit : Finset.range (step + 1) = Finset.range oMin ∪ Finset.Ico oMin (step + 1) := by
        ext o; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range oMin) (Finset.Ico oMin (step + 1)) := by
        rw [Finset.disjoint_left]; intro o h1 h2
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj]
      have hzero : ∑ o ∈ Finset.range oMin, genSurvWordCount a step o = 0 :=
        Finset.sum_eq_zero fun o ho =>
          genSurvWordCount_eq_zero_of_lt_oMin hmin (Finset.mem_range.mp ho) ha1
      rw [hzero, zero_add]
      have hbij : ∑ o ∈ Finset.Ico oMin (step + 1), genSurvWordCount a step o =
          ∑ i ∈ Finset.range vals.length, vals.getD i 0 := by
        refine Finset.sum_bij (fun o _ => o - oMin) ?_ ?_ ?_ ?_
        · intro o ho; simp only [Finset.mem_Ico] at ho; exact Finset.mem_range.mpr (by omega)
        · intro o1 h1 o2 h2 h; simp only [Finset.mem_Ico] at h1 h2; omega
        · intro i hi; refine ⟨oMin + i, Finset.mem_Ico.mpr ⟨by omega, by
            have := Finset.mem_range.mp hi; omega⟩, by omega⟩
        · intro o ho; simp only [Finset.mem_Ico] at ho
          rw [hval_all (o - oMin), show oMin + (o - oMin) = o by omega]
      exact hbij
    have hsum_nxt : sumList (addPairExact vals (0 :: vals)) = 2 * sumList vals := by
      have hgen : ∀ (as bs : List ℕ), sumList (addPairExact as bs) = sumList as + sumList bs := by
        intro as; induction as with
        | nil => intro bs; simp [addPairExact, sumList]
        | cons x xs ih =>
          intro bs; cases bs with
          | nil => simp [addPairExact, sumList]
          | cons y ys => simp [addPairExact, sumList, ih]; ring
      rw [hgen]; simp [sumList]; ring
    have hcons := two_mul_genSurvWordTotal_eq ha_odd step
    have hstep_pow2 : 2 * pow2 = 2 ^ (step + 1) := by rw [hp2, pow_succ']
    by_cases hdrop : powA < 2 * pow2
    · simp only [hdrop, ↓reduceIte]
      have hdrop' : a ^ oMin < 2 ^ (step + 1) := by rwa [hpA, hstep_pow2] at hdrop
      have hsurv' : 2 ^ (step + 1) ≤ a ^ (oMin + 1) := by
        rw [pow_succ', pow_succ']
        calc 2 * 2 ^ step ≤ 3 * 2 ^ step := by omega
          _ ≤ a * a ^ oMin := Nat.mul_le_mul ha3 hsurv
      have hvals_ne : vals.length ≥ 1 := by
        by_contra h0; have : oMin = step + 1 := by omega
        have : a ^ (oMin - 1) = a ^ step := by rw [this]; simp
        rcases hmin with h0' | hlt'
        · omega
        · rw [this] at hlt'
          have : 2 ^ step ≤ a ^ step := Nat.pow_le_pow_left (by omega) step
          omega
      have hlen_nxt : (addPairExact vals (0 :: vals)).length = vals.length + 1 :=
        addPairExact_length vals
      have hlen' : oMin + 1 + (addPairExact vals (0 :: vals)).tail.length = step + 1 + 1 := by
        rw [List.length_tail, hlen_nxt]; omega
      have hvals' : ∀ i < (addPairExact vals (0 :: vals)).tail.length,
          (addPairExact vals (0 :: vals)).tail.getD i 0 =
            genSurvWordCount a (step + 1) (oMin + 1 + i) := by
        intro i _
        have htail_get : (addPairExact vals (0 :: vals)).tail.getD i 0 =
            (addPairExact vals (0 :: vals)).getD (i + 1) 0 := by
          cases h : addPairExact vals (0 :: vals) with
          | nil => simp
          | cons hd tl => simp
        rw [htail_get, hnxt_all (i + 1), genSurvWordCount_succ]
        have hge_i : 2 ^ (step + 1) ≤ a ^ (oMin + 1 + i) :=
          le_trans hsurv' (Nat.pow_le_pow_right ha1 (by omega))
        simp only [show ¬ a ^ (oMin + 1 + i) < 2 ^ (step + 1) by omega, ↓reduceIte]
        have heq_idx : oMin + (i + 1) = oMin + 1 + i := by omega
        rw [heq_idx]
      have htot_succ : genSurvWordTotal a (step + 1) =
          sumList (addPairExact vals (0 :: vals)).tail := by
        rw [genSurvWordTotal_eq_sum, sumList_eq_sum_range]
        have hsplit : Finset.range (step + 2) =
            Finset.range (oMin + 1) ∪ Finset.Ico (oMin + 1) (step + 2) := by
          ext o; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
        have hdisj : Disjoint (Finset.range (oMin + 1)) (Finset.Ico (oMin + 1) (step + 2)) := by
          rw [Finset.disjoint_left]; intro o h1 h2
          simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
        rw [hsplit, Finset.sum_union hdisj]
        have hmin' : oMin + 1 = 0 ∨ a ^ (oMin + 1 - 1) < 2 ^ (step + 1) := Or.inr (by simpa using hdrop')
        have hzero : ∑ o ∈ Finset.range (oMin + 1), genSurvWordCount a (step + 1) o = 0 :=
          Finset.sum_eq_zero fun o ho =>
            genSurvWordCount_eq_zero_of_lt_oMin hmin' (Finset.mem_range.mp ho) ha1
        rw [hzero, zero_add]
        refine Finset.sum_bij (fun o _ => o - (oMin + 1)) ?_ ?_ ?_ ?_
        · intro o ho; simp only [Finset.mem_Ico] at ho; exact Finset.mem_range.mpr (by omega)
        · intro o1 h1 o2 h2 h; simp only [Finset.mem_Ico] at h1 h2; omega
        · intro i hi; refine ⟨oMin + 1 + i, Finset.mem_Ico.mpr ⟨by omega, by
            have := Finset.mem_range.mp hi; omega⟩, by omega⟩
        · intro o ho; simp only [Finset.mem_Ico] at ho
          have hi : o - (oMin + 1) < (addPairExact vals (0 :: vals)).tail.length := by omega
          rw [hvals' _ hi, show oMin + 1 + (o - (oMin + 1)) = o by omega]
      have hhead_tail : sumList (addPairExact vals (0 :: vals)) =
          (addPairExact vals (0 :: vals)).headD 0 + sumList (addPairExact vals (0 :: vals)).tail := by
        cases h : addPairExact vals (0 :: vals) with
        | nil => rw [h] at hlen_nxt; simp at hlen_nxt
        | cons hd tl => simp [sumList]
      have hcStop_eq : (addPairExact vals (0 :: vals)).headD 0 = genStopCount a (step + 1) := by
        omega
      refine ⟨hstep_pow2, by dsimp only [exactDP_powA, exactDP_oMin]; rw [hpA, pow_succ'], hsurv',
        Or.inr (by dsimp only [exactDP_oMin, exactDP_step]; simpa using hdrop'), hlen', hvals', ?_, ?_⟩
      · dsimp only [exactDP_odd, exactDP_step]
        have hIcc : (Finset.Icc 1 (step + 1)).filter Odd =
            if (step + 1) % 2 = 1 then insert (step + 1) ((Finset.Icc 1 step).filter Odd)
            else (Finset.Icc 1 step).filter Odd := by
          split_ifs with hp
          · ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
            constructor
            · rintro ⟨⟨h1, h2⟩, hk⟩
              rcases Nat.lt_or_eq_of_le h2 with hlt | rfl
              · exact Or.inr ⟨⟨h1, Nat.le_of_lt_succ hlt⟩, hk⟩
              · exact Or.inl rfl
            · rintro (rfl | ⟨⟨h1, h2⟩, hk⟩)
              · exact ⟨⟨Nat.succ_pos _, le_rfl⟩, Nat.odd_iff.mpr hp⟩
              · exact ⟨⟨h1, Nat.le_succ_of_le h2⟩, hk⟩
          · ext k; simp only [Finset.mem_filter, Finset.mem_Icc]
            constructor
            · rintro ⟨⟨h1, h2⟩, hk⟩
              have hne : k ≠ step + 1 := by intro rfl; exact hp (Nat.odd_iff.mp hk)
              exact ⟨⟨h1, by omega⟩, hk⟩
            · rintro ⟨⟨h1, h2⟩, hk⟩; exact ⟨⟨h1, by omega⟩, hk⟩
        rw [hIcc, hcStop_eq]
        split_ifs with hp
        · rw [Finset.sum_insert (by simp), ← hodd, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
            pow_succ', add_div, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0), add_comm]
        · rw [add_zero, ← hodd, Nat.cast_mul, Nat.cast_ofNat, pow_succ',
            mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
      · dsimp only [exactDP_even, exactDP_step]
        have hIcc : (Finset.Icc 1 (step + 1)).filter Even =
            if (step + 1) % 2 = 0 then insert (step + 1) ((Finset.Icc 1 step).filter Even)
            else (Finset.Icc 1 step).filter Even := by
          split_ifs with hp
          · ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
            constructor
            · rintro ⟨⟨h1, h2⟩, hk⟩
              rcases Nat.lt_or_eq_of_le h2 with hlt | rfl
              · exact Or.inr ⟨⟨h1, Nat.le_of_lt_succ hlt⟩, hk⟩
              · exact Or.inl rfl
            · rintro (rfl | ⟨⟨h1, h2⟩, hk⟩)
              · exact ⟨⟨Nat.succ_pos _, le_rfl⟩, Nat.even_iff.mpr hp⟩
              · exact ⟨⟨h1, Nat.le_succ_of_le h2⟩, hk⟩
          · ext k; simp only [Finset.mem_filter, Finset.mem_Icc]
            constructor
            · rintro ⟨⟨h1, h2⟩, hk⟩
              have hne : k ≠ step + 1 := by intro rfl; exact hp (Nat.even_iff.mp hk)
              exact ⟨⟨h1, by omega⟩, hk⟩
            · rintro ⟨⟨h1, h2⟩, hk⟩; exact ⟨⟨h1, by omega⟩, hk⟩
        rw [hIcc, hcStop_eq]
        split_ifs with hp
        · rw [Finset.sum_insert (by simp), ← heven, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
            pow_succ', add_div, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0), add_comm]
        · rw [add_zero, ← heven, Nat.cast_mul, Nat.cast_ofNat, pow_succ',
            mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
    · -- No drop: a ^ oMin ≥ 2 ^ (step + 1), so genStopCount a (step + 1) = 0!
      simp only [hdrop, ↓reduceIte]
      have hsurv' : 2 ^ (step + 1) ≤ a ^ oMin := by rw [hpA, hstep_pow2] at hdrop; omega
      have hmin' : oMin = 0 ∨ a ^ (oMin - 1) < 2 ^ (step + 1) := by
        rcases hmin with h0 | hlt
        · exact Or.inl h0
        · right; exact lt_trans hlt (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self step))
      have hlen' : oMin + (addPairExact vals (0 :: vals)).length = step + 1 + 1 := by
        rw [addPairExact_length]; omega
      have hvals' : ∀ i < (addPairExact vals (0 :: vals)).length,
          (addPairExact vals (0 :: vals)).getD i 0 =
            genSurvWordCount a (step + 1) (oMin + i) := by
        intro i _
        rw [hnxt_all i, genSurvWordCount_succ]
        have hge_i : 2 ^ (step + 1) ≤ a ^ (oMin + i) :=
          le_trans hsurv' (Nat.pow_le_pow_right ha1 (by omega))
        simp only [show ¬ a ^ (oMin + i) < 2 ^ (step + 1) by omega, ↓reduceIte]
      have htot_succ : genSurvWordTotal a (step + 1) = sumList (addPairExact vals (0 :: vals)) := by
        rw [genSurvWordTotal_eq_sum, sumList_eq_sum_range]
        have hsplit : Finset.range (step + 2) =
            Finset.range oMin ∪ Finset.Ico oMin (step + 2) := by
          ext o; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
        have hdisj : Disjoint (Finset.range oMin) (Finset.Ico oMin (step + 2)) := by
          rw [Finset.disjoint_left]; intro o h1 h2
          simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
        rw [hsplit, Finset.sum_union hdisj]
        have hzero : ∑ o ∈ Finset.range oMin, genSurvWordCount a (step + 1) o = 0 :=
          Finset.sum_eq_zero fun o ho =>
            genSurvWordCount_eq_zero_of_lt_oMin hmin' (Finset.mem_range.mp ho) ha1
        rw [hzero, zero_add]
        refine Finset.sum_bij (fun o _ => o - oMin) ?_ ?_ ?_ ?_
        · intro o ho; simp only [Finset.mem_Ico] at ho; exact Finset.mem_range.mpr (by omega)
        · intro o1 h1 o2 h2 h; simp only [Finset.mem_Ico] at h1 h2; omega
        · intro i hi; refine ⟨oMin + i, Finset.mem_Ico.mpr ⟨by omega, by
            have := Finset.mem_range.mp hi; omega⟩, by omega⟩
        · intro o ho; simp only [Finset.mem_Ico] at ho
          have hi : o - oMin < (addPairExact vals (0 :: vals)).length := by omega
          rw [hvals' _ hi, show oMin + (o - oMin) = o by omega]
      have hstop0 : genStopCount a (step + 1) = 0 := by omega
      refine ⟨hstep_pow2, hpA, hsurv', hmin', hlen', hvals', ?_, ?_⟩
      · dsimp only [exactDP_odd, exactDP_step]
        have hIcc : ∑ k ∈ (Finset.Icc 1 (step + 1)).filter Odd, (genStopCount a k : ℝ) / (2 : ℝ) ^ k =
            ∑ k ∈ (Finset.Icc 1 step).filter Odd, (genStopCount a k : ℝ) / (2 : ℝ) ^ k := by
          have hsub : (Finset.Icc 1 step).filter Odd ⊆ (Finset.Icc 1 (step + 1)).filter Odd :=
            Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (Nat.le_succ step))
          symm
          refine Finset.sum_subset hsub fun k hk1 hk2 => ?_
          simp only [Finset.mem_filter, Finset.mem_Icc] at hk1 hk2
          have hnotle : ¬ k ≤ step := fun hle => hk2 ⟨⟨hk1.1.1, hle⟩, hk1.2⟩
          have hkeq : k = step + 1 := by omega
          rw [hkeq, hstop0]; simp
        rw [hIcc, ← hodd]; split_ifs <;>
        · rw [add_zero, Nat.cast_mul, Nat.cast_ofNat, pow_succ',
            mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
      · dsimp only [exactDP_even, exactDP_step]
        have hIcc : ∑ k ∈ (Finset.Icc 1 (step + 1)).filter Even, (genStopCount a k : ℝ) / (2 : ℝ) ^ k =
            ∑ k ∈ (Finset.Icc 1 step).filter Even, (genStopCount a k : ℝ) / (2 : ℝ) ^ k := by
          have hsub : (Finset.Icc 1 step).filter Even ⊆ (Finset.Icc 1 (step + 1)).filter Even :=
            Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (Nat.le_succ step))
          symm
          refine Finset.sum_subset hsub fun k hk1 hk2 => ?_
          simp only [Finset.mem_filter, Finset.mem_Icc] at hk1 hk2
          have hnotle : ¬ k ≤ step := fun hle => hk2 ⟨⟨hk1.1.1, hle⟩, hk1.2⟩
          have hkeq : k = step + 1 := by omega
          rw [hkeq, hstop0]; simp
        rw [hIcc, ← heven]; split_ifs <;>
        · rw [add_zero, Nat.cast_mul, Nat.cast_ofNat, pow_succ',
            mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

private theorem exactDP_step_clean (a : ℕ) (st : ExactDPSt) :
    exactDP_step (exactStepClean a st) = exactDP_step st + 1 := by
  cases st; rfl

theorem exactDPInv_runExactN {a : ℕ} (ha3 : 3 ≤ a) (ha_odd : a % 2 = 1) (n : ℕ) {st : ExactDPSt}
    (hinv : ExactDPInv a st) : ExactDPInv a (runExactN a n st) := by
  induction n generalizing st with
  | zero => exact hinv
  | succ n ih => exact ih (exactDPInv_step ha3 ha_odd hinv)

theorem exactDPInv_runExactPow {a : ℕ} (ha3 : 3 ≤ a) (ha_odd : a % 2 = 1) (k : ℕ) {st : ExactDPSt}
    (hinv : ExactDPInv a st) : ExactDPInv a (runExactPow a k st) := by
  induction k generalizing st with
  | zero =>
    change ExactDPInv a (exactStep a st)
    rw [exactStep_eq_clean]; exact exactDPInv_step ha3 ha_odd hinv
  | succ k ih =>
    unfold runExactPow
    have h1 := ih hinv
    cases h : runExactPow a k st with
    | mk s p2 pA om vs os es =>
      rw [h] at h1; exact ih h1

private theorem exactDP_step_runExactN (a n : ℕ) (st : ExactDPSt) :
    exactDP_step (runExactN a n st) = exactDP_step st + n := by
  induction n generalizing st with
  | zero => simp [runExactN]
  | succ n ih =>
    change exactDP_step (runExactN a n (exactStepClean a st)) = _
    rw [ih, exactDP_step_clean]; omega

private theorem exactDP_step_runExactPow (a k : ℕ) (st : ExactDPSt) :
    exactDP_step (runExactPow a k st) = exactDP_step st + 2 ^ k := by
  induction k generalizing st with
  | zero =>
    change exactDP_step (exactStep a st) = _
    rw [exactStep_eq_clean, exactDP_step_clean]; rfl
  | succ k ih =>
    unfold runExactPow
    have h1 := ih st
    cases h : runExactPow a k st with
    | mk s p2 pA om vs os es =>
      rw [h] at h1
      dsimp only
      rw [ih, h1, pow_succ']; omega

theorem genSurvWordTotal_eq_exactDP_of_inv {a : ℕ} (ha3 : 3 ≤ a) {st : ExactDPSt}
    (hinv : ExactDPInv a st) :
    genSurvWordTotal a (exactDP_step st) = exactDP_tot st := by
  cases st with
  | mk step pow2 powA oMin vals oddStop evenStop =>
    rcases hinv with ⟨_, _, _, hmin, hlen, hvals, _, _⟩
    dsimp only [exactDP_step, exactDP_oMin, exactDP_vals] at hmin hlen hvals
    dsimp only [exactDP_step, exactDP_tot]
    rw [genSurvWordTotal_eq_sum, sumList_eq_sum_range]
    have hsplit : Finset.range (step + 1) = Finset.range oMin ∪ Finset.Ico oMin (step + 1) := by
      ext o; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range oMin) (Finset.Ico oMin (step + 1)) := by
      rw [Finset.disjoint_left]; intro o h1 h2
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hzero : ∑ o ∈ Finset.range oMin, genSurvWordCount a step o = 0 :=
      Finset.sum_eq_zero fun o ho =>
        genSurvWordCount_eq_zero_of_lt_oMin hmin (Finset.mem_range.mp ho) (by omega)
    rw [hzero, zero_add]
    refine Finset.sum_bij (fun o _ => o - oMin) ?_ ?_ ?_ ?_
    · intro o ho; simp only [Finset.mem_Ico] at ho; exact Finset.mem_range.mpr (by omega)
    · intro o1 h1 o2 h2 he; simp only [Finset.mem_Ico] at h1 h2; omega
    · intro i hi; refine ⟨oMin + i, Finset.mem_Ico.mpr ⟨by omega, by
        have := Finset.mem_range.mp hi; omega⟩, by omega⟩
    · intro o ho; simp only [Finset.mem_Ico] at ho
      rw [hvals (o - oMin) (by omega), show oMin + (o - oMin) = o by omega]

theorem genSurvWordTotal_eq_exactDP {a : ℕ} (ha3 : 3 ≤ a) (ha_odd : a % 2 = 1) (k : ℕ) :
    genSurvWordTotal a k = exactDP_tot (runExactN a k initExactDP) := by
  have hinv := exactDPInv_runExactN ha3 ha_odd k (exactDPInv_init a)
  have hst : exactDP_step (runExactN a k initExactDP) = k := by
    rw [exactDP_step_runExactN]; simp [exactDP_step, initExactDP]
  have htot := genSurvWordTotal_eq_exactDP_of_inv ha3 hinv
  rwa [hst] at htot

theorem genStopCount_eq_exactDP_diff {a : ℕ} (ha3 : 3 ≤ a) (ha_odd : a % 2 = 1) (k : ℕ) :
    genStopCount a (k + 1) =
      2 * exactDP_tot (runExactN a k initExactDP) - exactDP_tot (runExactN a (k + 1) initExactDP) := by
  have hcons := two_mul_genSurvWordTotal_eq ha_odd k
  rw [genSurvWordTotal_eq_exactDP ha3 ha_odd k, genSurvWordTotal_eq_exactDP ha3 ha_odd (k + 1)] at hcons
  omega

/-- **Certified Odd `C_n^{(3)}` Witnesses (`n ∈ {1, 2, 4, 7, 8, 13, 15, 18, 21, 23, 24}`, `[CF3]` + `[CG2]`)**:
For each of these 11 certified stopping-time levels `n`, `genStopCount 3 n` is ODD, and therefore
the Volkenborn increment satisfies `‖volkSum (stopPowFunc 3 2) n - volkSum (stopPowFunc 3 2) (n - 1)‖ = 1`! -/
theorem certified_odd_genStopCount_three_witnesses :
    (Odd (genStopCount 3 1) ∧ Odd (genStopCount 3 2) ∧ Odd (genStopCount 3 4) ∧
     Odd (genStopCount 3 7) ∧ Odd (genStopCount 3 8) ∧ Odd (genStopCount 3 13) ∧
     Odd (genStopCount 3 15) ∧ Odd (genStopCount 3 18) ∧ Odd (genStopCount 3 21) ∧
     Odd (genStopCount 3 23) ∧ Odd (genStopCount 3 24)) ∧
    (∀ k ∈ ({1, 2, 4, 7, 8, 13, 15, 18, 21, 23, 24} : Finset ℕ),
      ‖volkSum (stopPowFunc 3 2) k - volkSum (stopPowFunc 3 2) (k - 1)‖ = 1) := by
  have hcheck : ∀ k : ℕ, (2 * exactDP_tot (runExactN 3 k initExactDP) -
      exactDP_tot (runExactN 3 (k + 1) initExactDP)) % 2 = 1 → Odd (genStopCount 3 (k + 1)) := by
    intro k hk; rw [genStopCount_eq_exactDP_diff le_rfl (by norm_num)]; exact Nat.odd_iff.mpr hk
  have h1 : Odd (genStopCount 3 1) := hcheck 0 (by decide)
  have h2 : Odd (genStopCount 3 2) := hcheck 1 (by decide)
  have h4 : Odd (genStopCount 3 4) := hcheck 3 (by decide)
  have h7 : Odd (genStopCount 3 7) := hcheck 6 (by decide)
  have h8 : Odd (genStopCount 3 8) := hcheck 7 (by decide)
  have h13 : Odd (genStopCount 3 13) := hcheck 12 (by decide)
  have h15 : Odd (genStopCount 3 15) := hcheck 14 (by decide)
  have h18 : Odd (genStopCount 3 18) := hcheck 17 (by decide)
  have h21 : Odd (genStopCount 3 21) := hcheck 20 (by decide)
  have h23 : Odd (genStopCount 3 23) := hcheck 22 (by decide)
  have h24 : Odd (genStopCount 3 24) := hcheck 23 (by decide)
  have hgo : ∀ k : ℕ, 1 ≤ k → Odd (genStopCount 3 k) →
      ‖volkSum (stopPowFunc 3 2) k - volkSum (stopPowFunc 3 2) (k - 1)‖ = 1 := by
    intro k hk1 hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simpa only [Nat.succ_sub_one] using
      norm_volkSum_F2_succ_sub_eq_one_of_odd (a := 3) (n := m) le_rfl (by norm_num) hk
  refine ⟨⟨h1, h2, h4, h7, h8, h13, h15, h18, h21, h23, h24⟩, fun k hk => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hgo 1 (by omega) h1
  · exact hgo 2 (by omega) h2
  · exact hgo 4 (by omega) h4
  · exact hgo 7 (by omega) h7
  · exact hgo 8 (by omega) h8
  · exact hgo 13 (by omega) h13
  · exact hgo 15 (by omega) h15
  · exact hgo 18 (by omega) h18
  · exact hgo 21 (by omega) h21
  · exact hgo 23 (by omega) h23
  · exact hgo 24 (by omega) h24

/-- **Certified Exact `5x + 1` Cylinder Counts `C_1^{(5)}..C_{12}^{(5)}` & `F_4^{(5)}` Congruences (`[CG2]`)**:
Exact values `C_1^{(5)}..C_{12}^{(5)} = [1, 0, 1, 0, 2, 0, 5, 0, 0, 14, 0, 56]` alongside the
all-`n` `2`-adic convergence bound `‖V_n(F_4^{(5)}) - W_n(F_4^{(5)})‖ ≤ (1 / 2)^{n + 2}` (`v_2 ≥ n + 2`)! -/
theorem certified_five_cyl_counts_and_volkenborn_congruence :
    (genStopCount 5 1 = 1 ∧ genStopCount 5 2 = 0 ∧ genStopCount 5 3 = 1 ∧
     genStopCount 5 4 = 0 ∧ genStopCount 5 5 = 2 ∧ genStopCount 5 6 = 0 ∧
     genStopCount 5 7 = 5 ∧ genStopCount 5 8 = 0 ∧ genStopCount 5 9 = 0 ∧
     genStopCount 5 10 = 14 ∧ genStopCount 5 11 = 0 ∧ genStopCount 5 12 = 56) ∧
    (∀ n : ℕ, ‖volkSum (stopPowFunc 5 4) n - volkCylPrefixSum 5 4 n‖ ≤ (1 / 2 : ℝ) ^ (n + 2)) := by
  have h5 : ∀ k c : ℕ, 2 * exactDP_tot (runExactN 5 k initExactDP) -
      exactDP_tot (runExactN 5 (k + 1) initExactDP) = c → genStopCount 5 (k + 1) = c := by
    intro k c hc; rw [genStopCount_eq_exactDP_diff (by norm_num) (by norm_num)]; exact hc
  have hnorm4 : ‖(4 : ℚ_[2])‖ ≤ (1 / 4 : ℝ) := by
    rw [show (4 : ℚ_[2]) = (2 : ℚ_[2]) ^ 2 by norm_num, norm_two_pow_Q2]; norm_num
  exact ⟨⟨h5 0 1 (by decide), h5 1 0 (by decide), h5 2 1 (by decide),
      h5 3 0 (by decide), h5 4 2 (by decide), h5 5 0 (by decide),
      h5 6 5 (by decide), h5 7 0 (by decide), h5 8 0 (by decide),
      h5 9 14 (by decide), h5 10 0 (by decide), h5 11 56 (by decide)⟩,
    norm_volkSum_sub_cylPrefixSum_le_of_quarter 5 hnorm4⟩

/-! ### Exact `3x + 1` Stopping-Time Parity Bias (`3 / 5 < ℙ(σ_coeff odd) < 5 / 8`) -/

/-- Truncated odd stopping-time probability `∑_{k ≤ M, k odd} terrasDensity k`. -/
noncomputable def terrasOddDensityTrunc (M : ℕ) : ℝ :=
  ∑ k ∈ (Finset.Icc 1 M).filter Odd, terrasDensity k

/-- Truncated even stopping-time probability `∑_{k ≤ M, k even} terrasDensity k`. -/
noncomputable def terrasEvenDensityTrunc (M : ℕ) : ℝ :=
  ∑ k ∈ (Finset.Icc 1 M).filter Even, terrasDensity k

/-- Exact `2`-adic probability that `σ_coeff` is odd: `ℙ(σ_coeff odd)`. -/
noncomputable def terrasOddProb : ℝ :=
  sSup (Set.range terrasOddDensityTrunc)

/-- Exact `2`-adic probability that `σ_coeff` is even: `ℙ(σ_coeff even)`. -/
noncomputable def terrasEvenProb : ℝ :=
  sSup (Set.range terrasEvenDensityTrunc)

theorem terrasOddDensityTrunc_add_even (M : ℕ) :
    terrasOddDensityTrunc M + terrasEvenDensityTrunc M = terrasCumDensity M := by
  unfold terrasOddDensityTrunc terrasEvenDensityTrunc terrasCumDensity
  have hpart := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 M) Odd terrasDensity
  rw [← hpart]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext k; simp only [Finset.mem_filter, Nat.not_odd_iff_even]

theorem terrasOddDensityTrunc_mono : Monotone terrasOddDensityTrunc := by
  refine monotone_nat_of_le_succ fun M => ?_
  unfold terrasOddDensityTrunc
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (Nat.le_succ M)))
    fun k _ _ => by unfold terrasDensity; positivity

theorem terrasEvenDensityTrunc_mono : Monotone terrasEvenDensityTrunc := by
  refine monotone_nat_of_le_succ fun M => ?_
  unfold terrasEvenDensityTrunc
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (Nat.le_succ M)))
    fun k _ _ => by unfold terrasDensity; positivity

theorem terrasOddDensityTrunc_le_one (M : ℕ) : terrasOddDensityTrunc M ≤ 1 := by
  have hev : 0 ≤ terrasEvenDensityTrunc M :=
    Finset.sum_nonneg fun k _ => by unfold terrasDensity; positivity
  have hcum : terrasCumDensity M ≤ 1 := by
    have := terrasTailDensity_nonneg M; unfold terrasTailDensity at this; linarith only [this]
  linarith only [terrasOddDensityTrunc_add_even M, hev, hcum]

theorem terrasEvenDensityTrunc_le_one (M : ℕ) : terrasEvenDensityTrunc M ≤ 1 := by
  have hodd : 0 ≤ terrasOddDensityTrunc M :=
    Finset.sum_nonneg fun k _ => by unfold terrasDensity; positivity
  have hcum : terrasCumDensity M ≤ 1 := by
    have := terrasTailDensity_nonneg M; unfold terrasTailDensity at this; linarith only [this]
  linarith only [terrasOddDensityTrunc_add_even M, hodd, hcum]

theorem tendsto_terrasOddDensityTrunc :
    Tendsto terrasOddDensityTrunc atTop (nhds terrasOddProb) :=
  tendsto_atTop_ciSup terrasOddDensityTrunc_mono ⟨1, by rintro _ ⟨M, rfl⟩; exact terrasOddDensityTrunc_le_one M⟩

theorem tendsto_terrasEvenDensityTrunc :
    Tendsto terrasEvenDensityTrunc atTop (nhds terrasEvenProb) :=
  tendsto_atTop_ciSup terrasEvenDensityTrunc_mono ⟨1, by rintro _ ⟨M, rfl⟩; exact terrasEvenDensityTrunc_le_one M⟩

theorem terrasOddProb_add_evenProb : terrasOddProb + terrasEvenProb = 1 := by
  have hsum : Tendsto (fun M => terrasOddDensityTrunc M + terrasEvenDensityTrunc M)
      atTop (nhds (terrasOddProb + terrasEvenProb)) :=
    tendsto_terrasOddDensityTrunc.add tendsto_terrasEvenDensityTrunc
  have hcum : Tendsto terrasCumDensity atTop (nhds 1) := by
    have h0 : Tendsto terrasTailDensity atTop (nhds 0) := by
      have hhi : Tendsto (fun k : ℕ => rhoHalf ^ k) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one rhoHalf_pos.le
          (lt_trans rhoHalf_lt_483_div_500 (by norm_num))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi
        terrasTailDensity_nonneg terrasTailDensity_le_rhoHalf_pow
    have h1 := tendsto_const_nhds (x := (1 : ℝ)).sub h0
    rw [sub_zero] at h1
    exact h1.congr fun M => by unfold terrasTailDensity; ring
  have hsum' : Tendsto terrasCumDensity atTop (nhds (terrasOddProb + terrasEvenProb)) :=
    hsum.congr terrasOddDensityTrunc_add_even
  exact tendsto_nhds_unique hsum' hcum

/-- Exact two-sided truncation sandwich for `terrasOddProb` (ZERO Cramér bound needed!):
`terrasOddDensityTrunc K ≤ terrasOddProb ≤ terrasOddDensityTrunc K + terrasTailDensity K`! -/
theorem terrasOddProb_sandwich (K : ℕ) :
    terrasOddDensityTrunc K ≤ terrasOddProb ∧
    terrasOddProb ≤ terrasOddDensityTrunc K + terrasTailDensity K := by
  constructor
  · exact le_ciSup ⟨1, by rintro _ ⟨M, rfl⟩; exact terrasOddDensityTrunc_le_one M⟩ K
  · have hev : terrasEvenDensityTrunc K ≤ terrasEvenProb :=
      le_ciSup ⟨1, by rintro _ ⟨M, rfl⟩; exact terrasEvenDensityTrunc_le_one M⟩ K
    have hadd := terrasOddProb_add_evenProb
    have htr := terrasOddDensityTrunc_add_even K
    unfold terrasTailDensity
    linarith only [hev, hadd, htr]

def exact3_50 : ExactDPSt :=
  runExactPow 3 1 (runExactPow 3 4 (runExactPow 3 5 initExactDP))

theorem exact3_50_certified_bounds :
    615 * exactDP_pow2 exact3_50 < 1000 * exactDP_odd exact3_50 ∧
    1000 * (exactDP_odd exact3_50 + exactDP_tot exact3_50) < 619 * exactDP_pow2 exact3_50 := by
  have h : (615 * exactDP_pow2 exact3_50 < 1000 * exactDP_odd exact3_50 &&
      1000 * (exactDP_odd exact3_50 + exactDP_tot exact3_50) <
        619 * exactDP_pow2 exact3_50) = true := by decide
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

/-- **Certified Exact Stopping-Time Parity Bias (`[CG3]`, `K = 50` pure-`ℕ` DP)**:
- `3 / 5 < 615 / 1000 < terrasOddProb < 619 / 1000 < 5 / 8` (strictly `< 5 / 8`!),
- `381 / 1000 < terrasEvenProb < 385 / 1000`,
- `23 / 100 < terrasOddProb - terrasEvenProb` (`+23.4%` odd bias driven by `k = 1 → 1/2`)! -/
theorem terrasOddProb_certified_bias :
    ((3 : ℝ) / 5 < terrasOddProb ∧ terrasOddProb < (5 : ℝ) / 8) ∧
    ((615 : ℝ) / 1000 < terrasOddProb ∧ terrasOddProb < (619 : ℝ) / 1000) ∧
    ((381 : ℝ) / 1000 < terrasEvenProb ∧ terrasEvenProb < (385 : ℝ) / 1000) ∧
    ((23 : ℝ) / 100 < terrasOddProb - terrasEvenProb) := by
  have hinv50 : ExactDPInv 3 exact3_50 := by
    unfold exact3_50
    exact exactDPInv_runExactPow (a := 3) le_rfl (by norm_num) 1
      (exactDPInv_runExactPow (a := 3) le_rfl (by norm_num) 4
        (exactDPInv_runExactPow (a := 3) le_rfl (by norm_num) 5 (exactDPInv_init 3)))
  have hst50 : exactDP_step exact3_50 = 50 := by
    unfold exact3_50
    rw [exactDP_step_runExactPow, exactDP_step_runExactPow, exactDP_step_runExactPow]
    dsimp only [exactDP_step, initExactDP]; norm_num
  have htot50 : genSurvWordTotal 3 50 = exactDP_tot exact3_50 := by
    have h := genSurvWordTotal_eq_exactDP_of_inv (a := 3) le_rfl hinv50
    rwa [hst50] at h
  have hker := exact3_50_certified_bounds
  have hodd50 : (exactDP_odd exact3_50 : ℝ) / (2 : ℝ) ^ 50 = terrasOddDensityTrunc 50 := by
    have h := hinv50.hodd
    rw [hst50] at h
    rw [h]
    unfold terrasOddDensityTrunc terrasDensity
    refine Finset.sum_congr rfl fun k _ => by rw [genStopCount_three_eq_terrasStopClasses]
  have hp2_50 : exactDP_pow2 exact3_50 = 2 ^ 50 := by
    have h := hinv50.hpow2; rwa [hst50] at h
  have htail50 : terrasTailDensity 50 = (exactDP_tot exact3_50 : ℝ) / (2 : ℝ) ^ 50 := by
    rw [← genSurvProbTrunc_three_eq_terrasTailDensity, genSurvProbTrunc, htot50]
  rw [hp2_50] at hker
  have hloR : (615 : ℝ) * (2 : ℝ) ^ 50 < 1000 * (exactDP_odd exact3_50 : ℝ) := by
    exact_mod_cast hker.1
  have hhiR : (1000 : ℝ) * ((exactDP_odd exact3_50 : ℝ) + (exactDP_tot exact3_50 : ℝ)) <
      619 * (2 : ℝ) ^ 50 := by exact_mod_cast hker.2
  have hpos50 : (0 : ℝ) < (2 : ℝ) ^ 50 := by positivity
  have hlo_tr : (615 : ℝ) / 1000 < terrasOddDensityTrunc 50 := by
    rw [← hodd50, div_lt_div_iff₀ (by norm_num) hpos50]; linarith only [hloR]
  have hhi_tr : terrasOddDensityTrunc 50 + terrasTailDensity 50 < (619 : ℝ) / 1000 := by
    rw [← hodd50, htail50, ← add_div, div_lt_div_iff₀ hpos50 (by norm_num)]
    linarith only [hhiR]
  obtain ⟨hsw_lo, hsw_hi⟩ := terrasOddProb_sandwich 50
  have hodd_lo : (615 : ℝ) / 1000 < terrasOddProb := lt_of_lt_of_le hlo_tr hsw_lo
  have hodd_hi : terrasOddProb < (619 : ℝ) / 1000 := lt_of_le_of_lt hsw_hi hhi_tr
  have hsum := terrasOddProb_add_evenProb
  refine ⟨⟨by linarith only [hodd_lo], by linarith only [hodd_hi]⟩,
    ⟨hodd_lo, hodd_hi⟩,
    ⟨by linarith only [hodd_hi, hsum], by linarith only [hodd_lo, hsum]⟩,
    by linarith only [hodd_lo, hsum]⟩

/-! ### Sound Fixed-Width Floor/Ceil `BandDP` Engine (`B = 10^{12}`, `W = 24`, `K = 420`) -/

/-- Precision scale `B = 10^12` for fixed-width floor/ceil Band-DP. -/
def bandScale : ℕ := 1000000000000

/-- Floor-averaging adjacent sum `(x + y) / 2` (with strict kernel forcing). -/
def addFloorBand : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys =>
    let z := (x + y) / 2
    match z == 0 with
    | true => 0 :: addFloorBand xs ys
    | false => z :: addFloorBand xs ys

/-- Ceiling-averaging adjacent sum `(x + y + 1) / 2` (with strict kernel forcing). -/
def addCeilBand : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys =>
    let z := (x + y + 1) / 2
    match z == 0 with
    | true => 0 :: addCeilBand xs ys
    | false => z :: addCeilBand xs ys

def takeBand : ℕ → List ℕ → List ℕ
  | 0, _ => []
  | _, [] => []
  | n + 1, x :: xs => x :: takeBand n xs

def dropSumBand : ℕ → List ℕ → ℕ
  | 0, xs => sumList xs
  | _, [] => 0
  | n + 1, _ :: xs => dropSumBand n xs

/-- Fixed-width Band-DP state for general `a ≥ 3`:
tracks lower-bound vector `lo`, upper-bound vector `hi`, overflow mass `ov`, and cumulative
lower/upper bounds on `∑_{j=0}^{step} p_j(a)` (`s1Lo, s1Hi`) and `∑_{j=0}^{step} (2j+1) p_j(a)` (`s2Lo, s2Hi`). -/
inductive BandSt where
  | mk (step pow2 powA oMin : ℕ) (lo hi : List ℕ) (ov s1Lo s1Hi s2Lo s2Hi : ℕ)

/-- Clean single Band-DP step (width `W`, multiplier `a`). -/
def stepBandClean (a W : ℕ) : BandSt → BandSt
  | .mk step pow2 powA oMin lo hi ov s1Lo s1Hi s2Lo s2Hi =>
    let step' := step + 1
    let pow2' := 2 * pow2
    let nlo0 := addFloorBand (lo ++ [0]) (0 :: lo)
    let nhi0 := addCeilBand (hi ++ [0]) (0 :: hi)
    let (powA', oMin', nlo1, nhi1) :=
      if powA < pow2' then (a * powA, oMin + 1, nlo0.tail, nhi0.tail)
      else (powA, oMin, nlo0, nhi0)
    let lo' := takeBand W nlo1
    let hi' := takeBand W nhi1
    let ov' := ov + dropSumBand W nhi1
    let tLo := sumList lo'
    let tHi := sumList hi' + ov'
    .mk step' pow2' powA' oMin' lo' hi' ov'
      (s1Lo + tLo) (s1Hi + tHi)
      (s2Lo + (2 * step' + 1) * tLo) (s2Hi + (2 * step' + 1) * tHi)

/-- Strictly-forced Band-DP step (mathematically equal to `stepBandClean`). -/
def stepBand (a W : ℕ) (st : BandSt) : BandSt :=
  match stepBandClean a W st with
  | .mk step pow2 powA oMin lo hi ov s1Lo s1Hi s2Lo s2Hi =>
    if forceListNat lo && forceListNat hi && (ov == 0 || true) &&
       (s1Lo == 0 || true) && (s1Hi == 0 || true) && (s2Lo == 0 || true) && (s2Hi == 0 || true) then
      .mk step pow2 powA oMin lo hi ov s1Lo s1Hi s2Lo s2Hi
    else
      .mk step pow2 powA oMin lo hi ov s1Lo s1Hi s2Lo s2Hi

theorem stepBand_eq_clean (a W : ℕ) (st : BandSt) : stepBand a W st = stepBandClean a W st := by
  unfold stepBand
  cases stepBandClean a W st with
  | mk _ _ _ _ _ _ _ _ _ _ _ => dsimp only; split_ifs <;> rfl

/-- Binary-doubling Band-DP runner (`2^k` steps, recursion depth `O(k + W)`). -/
def runBandPow (a W : ℕ) : ℕ → BandSt → BandSt
  | 0, st => stepBand a W st
  | k + 1, st =>
    match runBandPow a W k st with
    | .mk s p2 pA om lo hi ov s1L s1H s2L s2H =>
      runBandPow a W k (.mk s p2 pA om lo hi ov s1L s1H s2L s2H)

/-- Linear Band-DP runner (`n` steps) for exact soundness induction. -/
def runBandN (a W : ℕ) : ℕ → BandSt → BandSt
  | 0, st => st
  | n + 1, st => runBandN a W n (stepBandClean a W st)

theorem runBandN_add (a W m n : ℕ) (st : BandSt) :
    runBandN a W (m + n) st = runBandN a W n (runBandN a W m st) := by
  induction m generalizing st with
  | zero => simp [runBandN]
  | succ m ih =>
    rw [show m + 1 + n = (m + n) + 1 by omega]
    exact ih (stepBandClean a W st)

theorem runBandPow_eq_runBandN (a W k : ℕ) (st : BandSt) :
    runBandPow a W k st = runBandN a W (2 ^ k) st := by
  induction k generalizing st with
  | zero => simp [runBandPow, runBandN, stepBand_eq_clean]
  | succ k ih =>
    unfold runBandPow
    rw [ih st]
    cases h : runBandN a W (2 ^ k) st with
    | mk s p2 pA om lo hi ov s1L s1H s2L s2H =>
      dsimp only
      rw [ih, ← h, ← runBandN_add, show 2 ^ k + 2 ^ k = 2 ^ (k + 1) by rw [pow_succ']; ring]

def initBand : BandSt :=
  .mk 0 1 1 0 [bandScale] [bandScale] 0 bandScale bandScale bandScale bandScale

def band_step : BandSt → ℕ | .mk s _ _ _ _ _ _ _ _ _ _ => s
def band_pow2 : BandSt → ℕ | .mk _ p2 _ _ _ _ _ _ _ _ _ => p2
def band_powA : BandSt → ℕ | .mk _ _ pA _ _ _ _ _ _ _ _ => pA
def band_s1Lo : BandSt → ℕ | .mk _ _ _ _ _ _ _ x _ _ _ => x
def band_s1Hi : BandSt → ℕ | .mk _ _ _ _ _ _ _ _ x _ _ => x
def band_s2Lo : BandSt → ℕ | .mk _ _ _ _ _ _ _ _ _ x _ => x
def band_s2Hi : BandSt → ℕ | .mk _ _ _ _ _ _ _ _ _ _ x => x
def band_lo : BandSt → List ℕ | .mk _ _ _ _ lo _ _ _ _ _ _ => lo
def band_hi : BandSt → List ℕ | .mk _ _ _ _ _ hi _ _ _ _ _ => hi
def band_ov : BandSt → ℕ | .mk _ _ _ _ _ _ ov _ _ _ _ => ov
def band_oMin : BandSt → ℕ | .mk _ _ _ om _ _ _ _ _ _ _ => om

/-! ### Exact Soundness Invariant for `BandDP` (Zero Right-Boundary Leak!) -/

private theorem addFloorBand_getD_eq (as bs : List ℕ) (hlen : as.length = bs.length) (i : ℕ) :
    (addFloorBand as bs).getD i 0 = (as.getD i 0 + bs.getD i 0) / 2 := by
  induction as generalizing bs i with
  | nil =>
    cases bs with
    | nil => simp [addFloorBand]
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases bs with
    | nil => simp at hlen
    | cons y ys =>
      have hlen' : xs.length = ys.length := by simp at hlen; omega
      unfold addFloorBand
      cases hz : ((x + y) / 2 == 0)
      · simp only [hz]
        cases i with
        | zero => simp
        | succ i => simp only [List.getD_cons_succ]; exact ih ys hlen' i
      · simp only [hz]
        have h0 : (x + y) / 2 = 0 := beq_iff_eq.mp hz
        cases i with
        | zero => simp [h0]
        | succ i => simp only [List.getD_cons_succ]; exact ih ys hlen' i

private theorem addCeilBand_getD_eq (as bs : List ℕ) (hlen : as.length = bs.length) (i : ℕ) :
    (addCeilBand as bs).getD i 0 =
      if i < as.length then (as.getD i 0 + bs.getD i 0 + 1) / 2 else 0 := by
  induction as generalizing bs i with
  | nil =>
    cases bs with
    | nil => simp [addCeilBand]
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases bs with
    | nil => simp at hlen
    | cons y ys =>
      have hlen' : xs.length = ys.length := by simp at hlen; omega
      unfold addCeilBand
      cases hz : ((x + y + 1) / 2 == 0)
      · simp only [hz]
        cases i with
        | zero => simp
        | succ i =>
          simp only [List.getD_cons_succ, List.length_cons, Nat.add_lt_add_iff_right]
          exact ih ys hlen' i
      · simp only [hz]
        have h0 : (x + y + 1) / 2 = 0 := beq_iff_eq.mp hz
        cases i with
        | zero => simp [h0]
        | succ i =>
          simp only [List.getD_cons_succ, List.length_cons, Nat.add_lt_add_iff_right]
          exact ih ys hlen' i

private theorem addFloorBand_length (as bs : List ℕ) (hlen : as.length = bs.length) :
    (addFloorBand as bs).length = as.length := by
  induction as generalizing bs with
  | nil => cases bs <;> simp_all [addFloorBand]
  | cons x xs ih =>
    cases bs with
    | nil => simp at hlen
    | cons y ys =>
      unfold addFloorBand
      cases hz : ((x + y) / 2 == 0) <;> simp only [hz, List.length_cons] <;>
        exact congrArg Nat.succ (ih ys (by simp at hlen; omega))

private theorem addCeilBand_length (as bs : List ℕ) (hlen : as.length = bs.length) :
    (addCeilBand as bs).length = as.length := by
  induction as generalizing bs with
  | nil => cases bs <;> simp_all [addCeilBand]
  | cons x xs ih =>
    cases bs with
    | nil => simp at hlen
    | cons y ys =>
      unfold addCeilBand
      cases hz : ((x + y + 1) / 2 == 0) <;> simp only [hz, List.length_cons] <;>
        exact congrArg Nat.succ (ih ys (by simp at hlen; omega))

private theorem takeBand_getD (W : ℕ) (xs : List ℕ) (i : ℕ) :
    (takeBand W xs).getD i 0 = if i < W then xs.getD i 0 else 0 := by
  induction W generalizing xs i with
  | zero => simp [takeBand]
  | succ W ih =>
    cases xs with
    | nil => simp [takeBand]
    | cons x xs =>
      cases i with
      | zero => simp [takeBand]
      | succ i =>
        simp only [takeBand, List.getD_cons_succ, Nat.add_lt_add_iff_right]
        exact ih xs i

private theorem sumList_takeBand_add_dropSumBand (W : ℕ) (xs : List ℕ) :
    sumList (takeBand W xs) + dropSumBand W xs = sumList xs := by
  induction W generalizing xs with
  | zero => simp [takeBand, dropSumBand, sumList]
  | succ W ih =>
    cases xs with
    | nil => simp [takeBand, dropSumBand, sumList]
    | cons x xs => simp [takeBand, dropSumBand, sumList, ← ih xs, add_assoc]

private theorem dropSumBand_eq_sum_Ico (W : ℕ) (xs : List ℕ) :
    dropSumBand W xs = ∑ i ∈ Finset.Ico W xs.length, xs.getD i 0 := by
  induction W generalizing xs with
  | zero =>
    simp only [dropSumBand, Nat.Ico_zero_eq_range]
    exact sumList_eq_sum_range xs
  | succ W ih =>
    cases xs with
    | nil => simp [dropSumBand]
    | cons x xs =>
      simp only [dropSumBand, List.length_cons, ih xs]
      refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_Ico] at hi ⊢; omega
      · intro i1 _ i2 _ h; omega
      · intro j hj; simp only [Finset.mem_Ico] at hj; refine ⟨j - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro i _; simp

private theorem append_zero_getD (xs : List ℕ) (i : ℕ) :
    (xs ++ [0]).getD i 0 = xs.getD i 0 := by
  induction xs generalizing i with
  | nil => cases i <;> simp
  | cons x xs ih => cases i with
    | zero => simp
    | succ i => simp only [List.cons_append, List.getD_cons_succ]; exact ih i

/-- Airtight soundness invariant for `BandSt`:
- `lo.getD i 0 / bandScale ≤ genSurvProbState a step (oMin + i)` for all `i`,
- `∃ rem : ℕ → ℝ` nonnegative with `genSurvProbState a step o ≤ hi_at(o) / bandScale + rem o`
  and `∑_{o ≤ step} rem o ≤ ov / bandScale` (completely eliminating any right-boundary leak!),
- `s1Lo / bandScale ≤ ∑_{j ≤ step} p_j(a) ≤ s1Hi / bandScale`,
- `s2Lo / bandScale ≤ ∑_{j ≤ step} (2j+1) p_j(a) ≤ s2Hi / bandScale`! -/
structure BandInv (a : ℕ) (st : BandSt) : Prop where
  hpow2 : band_pow2 st = 2 ^ band_step st
  hpowA : band_powA st = a ^ band_oMin st
  hsurv : 2 ^ band_step st ≤ a ^ band_oMin st
  hmin : band_oMin st = 0 ∨ a ^ (band_oMin st - 1) < 2 ^ band_step st
  hlo : ∀ i : ℕ, ((band_lo st).getD i 0 : ℝ) / (bandScale : ℝ) ≤
    genSurvProbState a (band_step st) (band_oMin st + i)
  hhi : ∃ rem : ℕ → ℝ,
    (∀ o : ℕ, 0 ≤ rem o) ∧
    (∀ o : ℕ, genSurvProbState a (band_step st) o ≤
      (if band_oMin st ≤ o then ((band_hi st).getD (o - band_oMin st) 0 : ℝ) / (bandScale : ℝ) else 0) +
        rem o) ∧
    (∑ o ∈ Finset.range (band_step st + 1), rem o ≤ (band_ov st : ℝ) / (bandScale : ℝ))
  hs1Lo : (band_s1Lo st : ℝ) / (bandScale : ℝ) ≤
    ∑ j ∈ Finset.range (band_step st + 1), genSurvProbTrunc a j
  hs1Hi : ∑ j ∈ Finset.range (band_step st + 1), genSurvProbTrunc a j ≤
    (band_s1Hi st : ℝ) / (bandScale : ℝ)
  hs2Lo : (band_s2Lo st : ℝ) / (bandScale : ℝ) ≤
    ∑ j ∈ Finset.range (band_step st + 1), (2 * (j : ℝ) + 1) * genSurvProbTrunc a j
  hs2Hi : ∑ j ∈ Finset.range (band_step st + 1), (2 * (j : ℝ) + 1) * genSurvProbTrunc a j ≤
    (band_s2Hi st : ℝ) / (bandScale : ℝ)

theorem bandInv_init (a : ℕ) : BandInv a initBand := by
  have hBpos : (0 : ℝ) < (bandScale : ℝ) := by unfold bandScale; norm_num
  have hBdiv : (bandScale : ℝ) / (bandScale : ℝ) = 1 := div_self hBpos.ne'
  have hp0 : genSurvProbState a 0 0 = 1 := by simp [genSurvProbState, genSurvWordCount_zero]
  have ht0 : genSurvProbTrunc a 0 = 1 := by rw [genSurvProbTrunc_eq_sum]; simp [hp0]
  refine ⟨rfl, by simp [band_powA, band_oMin, initBand], by simp [band_step, band_oMin, initBand],
    Or.inl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    cases i with
    | zero => simp [band_lo, band_step, band_oMin, initBand, hBdiv, hp0]
    | succ i => simp [band_lo, band_step, band_oMin, initBand, genSurvProbState]
  · refine ⟨fun _ => 0, fun _ => le_rfl, fun o => ?_, by simp [band_ov, band_step, initBand]⟩
    cases o with
    | zero => simp [band_hi, band_step, band_oMin, initBand, hBdiv, hp0]
    | succ o => simp [band_hi, band_step, band_oMin, initBand, genSurvProbState, genSurvWordCount_zero]
  · simp [band_s1Lo, band_step, initBand, hBdiv, ht0]
  · simp [band_s1Hi, band_step, initBand, hBdiv, ht0]
  · simp [band_s2Lo, band_step, initBand, hBdiv, ht0]
  · simp [band_s2Hi, band_step, initBand, hBdiv, ht0]

theorem bandInv_step {a W : ℕ} (ha3 : 3 ≤ a) {st : BandSt} (hinv : BandInv a st) :
    BandInv a (stepBandClean a W st) := by
  cases st with
  | mk step pow2 powA oMin lo hi ov s1Lo s1Hi s2Lo s2Hi =>
    rcases hinv with ⟨hp2, hpA, hsurv, hmin, hlo, ⟨rem, hrem_nn, hhi, hrem_sum⟩,
      hs1Lo, hs1Hi, hs2Lo, hs2Hi⟩
    dsimp only [band_step, band_pow2, band_powA, band_oMin, band_lo, band_hi, band_ov,
      band_s1Lo, band_s1Hi, band_s2Lo, band_s2Hi] at hp2 hpA hsurv hmin hlo hhi hrem_sum hs1Lo hs1Hi hs2Lo hs2Hi
    have ha1 : 1 ≤ a := by omega
    have hBpos : (0 : ℝ) < (bandScale : ℝ) := by unfold bandScale; norm_num
    have hstep_pow2 : 2 * pow2 = 2 ^ (step + 1) := by rw [hp2, pow_succ']
    -- Define unified next oMin' and powA'
    set drop : Bool := decide (powA < 2 * pow2)
    set oMin' : ℕ := if powA < 2 * pow2 then oMin + 1 else oMin
    set powA' : ℕ := if powA < 2 * pow2 then a * powA else powA
    have hpA' : powA' = a ^ oMin' := by
      dsimp only [powA', oMin']; split_ifs <;> simp [hpA, pow_succ']
    have hsurv' : 2 ^ (step + 1) ≤ a ^ oMin' := by
      dsimp only [oMin']; split_ifs with hd
      · rw [pow_succ', pow_succ']
        calc 2 * 2 ^ step ≤ 3 * 2 ^ step := by omega
          _ ≤ a * a ^ oMin := Nat.mul_le_mul ha3 hsurv
      · rw [hpA, hstep_pow2] at hd; omega
    have hmin' : oMin' = 0 ∨ a ^ (oMin' - 1) < 2 ^ (step + 1) := by
      dsimp only [oMin']; split_ifs with hd
      · right; rw [hpA, hstep_pow2] at hd; simpa using hd
      · rcases hmin with h0 | hlt
        · exact Or.inl h0
        · right; exact lt_trans hlt (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self step))
    set nlo0 := addFloorBand (lo ++ [0]) (0 :: lo)
    set nhi0 := addCeilBand (hi ++ [0]) (0 :: hi)
    have hlen_lo0 : (lo ++ [0]).length = (0 :: lo).length := by simp
    have hlen_hi0 : (hi ++ [0]).length = (0 :: hi).length := by simp
    set nlo1 := if powA < 2 * pow2 then nlo0.tail else nlo0
    set nhi1 := if powA < 2 * pow2 then nhi0.tail else nhi0
    set lo' := takeBand W nlo1
    set hi' := takeBand W nhi1
    set ov' := ov + dropSumBand W nhi1
    -- Helper: floor bound for every i
    have hlo' : ∀ i : ℕ, (lo'.getD i 0 : ℝ) / (bandScale : ℝ) ≤
        genSurvProbState a (step + 1) (oMin' + i) := by
      intro i
      rw [takeBand_getD]
      split_ifs with hiW
      · have hge_o : 2 ^ (step + 1) ≤ a ^ (oMin' + i) :=
          le_trans hsurv' (Nat.pow_le_pow_right ha1 (by omega))
        rw [genSurvProbState_succ]
        simp only [show ¬ a ^ (oMin' + i) < 2 ^ (step + 1) by omega, ↓reduceIte]
        have hnlo1_get : nlo1.getD i 0 =
            (lo.getD (oMin' + i - oMin) 0 +
              if oMin' + i - oMin = 0 then 0 else lo.getD (oMin' + i - oMin - 1) 0) / 2 := by
          dsimp only [nlo1, oMin']
          by_cases hd : powA < 2 * pow2
          · simp only [hd, ↓reduceIte]
            have htail : nlo0.tail.getD i 0 = nlo0.getD (i + 1) 0 := by
              cases h : nlo0 with | nil => simp | cons _ _ => simp
            rw [htail, addFloorBand_getD_eq _ _ hlen_lo0, append_zero_getD]
            have hidx1 : oMin + 1 + i - oMin = i + 1 := by omega
            simp [hidx1]
          · simp only [hd, ↓reduceIte]
            rw [addFloorBand_getD_eq _ _ hlen_lo0, append_zero_getD]
            have hidx1 : oMin + i - oMin = i := by omega
            cases i with
            | zero => simp
            | succ i => simp [hidx1]
        rw [hnlo1_get]
        set d := oMin' + i - oMin
        have hfloor : (((lo.getD d 0 + if d = 0 then 0 else lo.getD (d - 1) 0) / 2 : ℕ) : ℝ) ≤
            ((lo.getD d 0 : ℝ) + if d = 0 then 0 else (lo.getD (d - 1) 0 : ℝ)) / 2 := by
          have h2 : 2 * ((lo.getD d 0 + if d = 0 then 0 else lo.getD (d - 1) 0) / 2) ≤
              lo.getD d 0 + if d = 0 then 0 else lo.getD (d - 1) 0 := Nat.mul_div_le _ 2
          have h2R : (2 : ℝ) * (((lo.getD d 0 + if d = 0 then 0 else lo.getD (d - 1) 0) / 2 : ℕ) : ℝ) ≤
              (lo.getD d 0 : ℝ) + if d = 0 then 0 else (lo.getD (d - 1) 0 : ℝ) := by
            split_ifs at h2 ⊢ <;> exact_mod_cast h2
          linarith only [h2R]
        have hd_eq : oMin + d = oMin' + i := by dsimp only [d, oMin']; split_ifs <;> omega
        have h1 : (lo.getD d 0 : ℝ) / (bandScale : ℝ) ≤ genSurvProbState a step (oMin' + i) := by
          rw [← hd_eq]; exact hlo d
        have h2 : (if d = 0 then (0 : ℝ) else (lo.getD (d - 1) 0 : ℝ) / (bandScale : ℝ)) ≤
            if oMin' + i = 0 then 0 else genSurvProbState a step (oMin' + i - 1) := by
          by_cases hd0 : d = 0
          · simp only [hd0, ↓reduceIte]
            split_ifs
            · exact le_rfl
            · unfold genSurvProbState; positivity
          · have hne : oMin' + i ≠ 0 := by omega
            simp only [hd0, hne, ↓reduceIte]
            have hpred : oMin + (d - 1) = oMin' + i - 1 := by omega
            rw [← hpred]; exact hlo (d - 1)
        calc (((lo.getD d 0 + if d = 0 then 0 else lo.getD (d - 1) 0) / 2 : ℕ) : ℝ) / (bandScale : ℝ)
            ≤ (((lo.getD d 0 : ℝ) + if d = 0 then 0 else (lo.getD (d - 1) 0 : ℝ)) / 2) / (bandScale : ℝ) :=
              div_le_div_of_nonneg_right hfloor hBpos.le
          _ = ((lo.getD d 0 : ℝ) / (bandScale : ℝ) +
                if d = 0 then 0 else (lo.getD (d - 1) 0 : ℝ) / (bandScale : ℝ)) / 2 := by
              split_ifs <;> ring
          _ ≤ (genSurvProbState a step (oMin' + i) +
                if oMin' + i = 0 then 0 else genSurvProbState a step (oMin' + i - 1)) / 2 := by
              linarith only [h1, h2]
      · simp only [Nat.cast_zero, zero_div]; unfold genSurvProbState; positivity
    -- Helper: decomposition invariant for hi' + rem' (zero leak!)
    have hhi_rem : ∃ rem' : ℕ → ℝ,
        (∀ o : ℕ, 0 ≤ rem' o) ∧
        (∀ o : ℕ, genSurvProbState a (step + 1) o ≤
          (if oMin' ≤ o then (hi'.getD (o - oMin') 0 : ℝ) / (bandScale : ℝ) else 0) + rem' o) ∧
        (∑ o ∈ Finset.range (step + 2), rem' o ≤ (ov' : ℝ) / (bandScale : ℝ)) := by
      -- Zero out rem beyond step so sum over range (step + 2) of (rem o + rem (o-1))/2 = sum over range (step + 1) of rem
      let rem0 : ℕ → ℝ := fun o => if o ≤ step then rem o else 0
      let dropTerm : ℕ → ℝ := fun o =>
        if oMin' + W ≤ o then (nhi1.getD (o - oMin') 0 : ℝ) / (bandScale : ℝ) else 0
      let rem' : ℕ → ℝ := fun o =>
        dropTerm o + (rem0 o + if o = 0 then 0 else rem0 (o - 1)) / 2
      refine ⟨rem', fun o => ?_, fun o => ?_, ?_⟩
      · have h1 : 0 ≤ dropTerm o := by dsimp only [dropTerm]; split_ifs <;> positivity
        have h2 : 0 ≤ rem0 o := by dsimp only [rem0]; split_ifs; exact hrem_nn o; exact le_rfl
        have h3 : 0 ≤ (if o = 0 then (0 : ℝ) else rem0 (o - 1)) := by
          split_ifs; exact le_rfl; dsimp only [rem0]; split_ifs; exact hrem_nn _; exact le_rfl
        dsimp only [rem']; linarith only [h1, h2, h3]
      · -- Pointwise upper bound at o
        by_cases ho_lt : o < oMin'
        · have h0 : genSurvProbState a (step + 1) o = 0 := by
            unfold genSurvProbState
            rw [genSurvWordCount_eq_zero_of_lt_oMin hmin' ho_lt ha1]; simp
          rw [h0]
          have h1 : 0 ≤ (if oMin' ≤ o then (hi'.getD (o - oMin') 0 : ℝ) / (bandScale : ℝ) else 0) := by
            split_ifs <;> positivity
          have h2 : 0 ≤ rem' o := by
            have hd : 0 ≤ dropTerm o := by dsimp only [dropTerm]; split_ifs <;> positivity
            have hr1 : 0 ≤ rem0 o := by dsimp only [rem0]; split_ifs; exact hrem_nn o; exact le_rfl
            have hr2 : 0 ≤ (if o = 0 then (0 : ℝ) else rem0 (o - 1)) := by
              split_ifs; exact le_rfl; dsimp only [rem0]; split_ifs; exact hrem_nn _; exact le_rfl
            dsimp only [rem']; linarith only [hd, hr1, hr2]
          linarith only [h1, h2]
        · have ho_ge : oMin' ≤ o := by omega
          have ho_ge_old : oMin ≤ o := by dsimp only [oMin'] at ho_ge; split_ifs at ho_ge <;> omega
          -- Check if o > step + 1: then genSurvProbState a (step + 1) o = 0!
          by_cases ho_gt : step + 1 < o
          · have h0 : genSurvProbState a (step + 1) o = 0 := by
              unfold genSurvProbState; rw [genSurvWordCount_eq_zero_of_gt a (step + 1) o ho_gt]; simp
            rw [h0]
            have h1 : 0 ≤ (if oMin' ≤ o then (hi'.getD (o - oMin') 0 : ℝ) / (bandScale : ℝ) else 0) := by
              simp only [ho_ge, ↓reduceIte]; positivity
            have h2 : 0 ≤ rem' o := by
              have hd : 0 ≤ dropTerm o := by dsimp only [dropTerm]; split_ifs <;> positivity
              have hr1 : 0 ≤ rem0 o := by dsimp only [rem0]; split_ifs; exact hrem_nn o; exact le_rfl
              have hr2 : 0 ≤ (if o = 0 then (0 : ℝ) else rem0 (o - 1)) := by
                split_ifs; exact le_rfl; dsimp only [rem0]; split_ifs; exact hrem_nn _; exact le_rfl
              dsimp only [rem']; linarith only [hd, hr1, hr2]
            linarith only [h1, h2]
          · have ho_le : o ≤ step + 1 := by omega
            have h1_bound : genSurvProbState a step o ≤
                (hi.getD (o - oMin) 0 : ℝ) / (bandScale : ℝ) + rem0 o := by
              by_cases hos : o ≤ step
              · have := hhi o; simp only [ho_ge_old, ↓reduceIte] at this
                dsimp only [rem0]; simp only [hos, ↓reduceIte]; exact this
              · have h0 : genSurvProbState a step o = 0 := by
                  unfold genSurvProbState; rw [genSurvWordCount_eq_zero_of_gt a step o (by omega)]; simp
                rw [h0]; dsimp only [rem0]; simp only [hos, ↓reduceIte, add_zero]; positivity
            have h2_bound : (if o = 0 then 0 else genSurvProbState a step (o - 1)) ≤
                (if o - oMin = 0 then 0 else (hi.getD (o - oMin - 1) 0 : ℝ) / (bandScale : ℝ)) +
                (if o = 0 then 0 else rem0 (o - 1)) := by
              by_cases ho0 : o = 0
              · subst ho0; simp
              · simp only [ho0, ↓reduceIte]
                have hpred_le : o - 1 ≤ step := by omega
                have hrem_eq : rem0 (o - 1) = rem (o - 1) := by dsimp only [rem0]; simp [hpred_le]
                rw [hrem_eq]
                by_cases hdom : oMin ≤ o - 1
                · have hne : o - oMin ≠ 0 := by omega
                  simp only [hne, ↓reduceIte]
                  have := hhi (o - 1); simp only [hdom, ↓reduceIte] at this
                  have hsub_eq : o - 1 - oMin = o - oMin - 1 := by omega
                  rwa [hsub_eq] at this
                · have h0 : genSurvProbState a step (o - 1) = 0 := by
                    unfold genSurvProbState
                    rw [genSurvWordCount_eq_zero_of_lt_oMin hmin (by omega) ha1]; simp
                  rw [h0]
                  have hnn1 : 0 ≤ (if o - oMin = 0 then (0 : ℝ) else
                      (hi.getD (o - oMin - 1) 0 : ℝ) / (bandScale : ℝ)) := by split_ifs <;> positivity
                  have hnn2 := hrem_nn (o - 1)
                  linarith only [hnn1, hnn2]
            -- Combine with genSurvProbState_succ and ceil rounding
            have hsucc_le : genSurvProbState a (step + 1) o ≤
                (genSurvProbState a step o +
                  if o = 0 then 0 else genSurvProbState a step (o - 1)) / 2 := by
              rw [genSurvProbState_succ]
              by_cases hlt : a ^ o < 2 ^ (step + 1)
              · simp only [hlt, ↓reduceIte]
                have hnn1 : 0 ≤ genSurvProbState a step o := by unfold genSurvProbState; positivity
                have hnn2 : 0 ≤ (if o = 0 then (0 : ℝ) else genSurvProbState a step (o - 1)) := by
                  split_ifs; exact le_rfl; unfold genSurvProbState; positivity
                linarith only [hnn1, hnn2]
              · simp only [hlt, ↓reduceIte]; exact le_rfl
            have hceil_le :
                ((hi.getD (o - oMin) 0 : ℝ) / (bandScale : ℝ) +
                  if o - oMin = 0 then 0 else (hi.getD (o - oMin - 1) 0 : ℝ) / (bandScale : ℝ)) / 2 ≤
                (nhi1.getD (o - oMin') 0 : ℝ) / (bandScale : ℝ) := by
              set d := o - oMin
              have hd_tail : nhi1.getD (o - oMin') 0 = nhi0.getD d 0 := by
                dsimp only [nhi1, oMin', d]
                split_ifs with hdp
                · have htail : nhi0.tail.getD (o - (oMin + 1)) 0 = nhi0.getD (o - (oMin + 1) + 1) 0 := by
                    cases h : nhi0 with | nil => simp | cons _ _ => simp
                  rw [htail]; congr 1
                  have : oMin + 1 ≤ o := by dsimp only [oMin'] at ho_ge; simp only [hdp, ↓reduceIte] at ho_ge; exact ho_ge
                  omega
                · rfl
              rw [hd_tail, addCeilBand_getD_eq _ _ hlen_hi0]
              by_cases hd_lt : d < (hi ++ [0]).length
              · simp only [hd_lt, ↓reduceIte, append_zero_getD]
                have hsec : (0 :: hi).getD d 0 = if d = 0 then 0 else hi.getD (d - 1) 0 := by
                  cases d <;> simp
                rw [hsec]
                have hceil_nat : (hi.getD d 0 + if d = 0 then 0 else hi.getD (d - 1) 0) ≤
                    2 * ((hi.getD d 0 + (if d = 0 then 0 else hi.getD (d - 1) 0) + 1) / 2) := by
                  omega
                have hceil_R : (hi.getD d 0 : ℝ) + (if d = 0 then 0 else (hi.getD (d - 1) 0 : ℝ)) ≤
                    2 * (((hi.getD d 0 + (if d = 0 then 0 else hi.getD (d - 1) 0) + 1) / 2 : ℕ) : ℝ) := by
                  split_ifs at hceil_nat ⊢ <;> exact_mod_cast hceil_nat
                have hrew : ((hi.getD d 0 : ℝ) / (bandScale : ℝ) +
                    if d = 0 then 0 else (hi.getD (d - 1) 0 : ℝ) / (bandScale : ℝ)) / 2 =
                    ((hi.getD d 0 : ℝ) + if d = 0 then 0 else (hi.getD (d - 1) 0 : ℝ)) / (2 * (bandScale : ℝ)) := by
                  split_ifs <;> ring
                rw [hrew, div_le_div_iff₀ (by positivity) hBpos]
                nlinarith only [hceil_R, hBpos]
              · simp only [hd_lt, ↓reduceIte, Nat.cast_zero, zero_div]
                have hlen_ge : hi.length + 1 ≤ d := by simp at hd_lt; omega
                have h1z : hi.getD d 0 = 0 := List.getD_eq_default _ _ (by omega)
                have h2z : hi.getD (d - 1) 0 = 0 := List.getD_eq_default _ _ (by omega)
                rw [h1z, h2z]; split_ifs <;> simp
            -- Split nhi1 at W into hi' and dropTerm
            have hsplit_W : (nhi1.getD (o - oMin') 0 : ℝ) / (bandScale : ℝ) =
                (if oMin' ≤ o then (hi'.getD (o - oMin') 0 : ℝ) / (bandScale : ℝ) else 0) +
                  dropTerm o := by
              simp only [ho_ge, ↓reduceIte]
              dsimp only [hi', dropTerm]
              rw [takeBand_getD]
              by_cases hW : o - oMin' < W
              · have hnot : ¬ oMin' + W ≤ o := by omega
                simp [hW, hnot]
              · have hgeW : oMin' + W ≤ o := by omega
                simp [hW, hgeW]
            dsimp only [rem']
            linarith only [hsucc_le, h1_bound, h2_bound, hceil_le, hsplit_W]
      · -- Sum bound: ∑_{o < step + 2} rem' o ≤ ov' / B
        dsimp only [rem']
        rw [Finset.sum_add_distrib]
        -- Part 1: ∑_{o < step + 2} dropTerm o ≤ dropSumBand W nhi1 / B
        have hdrop_sum : ∑ o ∈ Finset.range (step + 2), dropTerm o ≤
            (dropSumBand W nhi1 : ℝ) / (bandScale : ℝ) := by
          rw [dropSumBand_eq_sum_Ico, Nat.cast_sum, Finset.sum_div]
          have hfilt : ∑ o ∈ Finset.range (step + 2), dropTerm o =
              ∑ o ∈ (Finset.range (step + 2)).filter (fun o => oMin' + W ≤ o),
                (nhi1.getD (o - oMin') 0 : ℝ) / (bandScale : ℝ) := by
            rw [Finset.sum_filter]
          rw [hfilt]
          have hzero_pad : ∑ o ∈ (Finset.range (step + 2)).filter (fun o => oMin' + W ≤ o),
              (nhi1.getD (o - oMin') 0 : ℝ) / (bandScale : ℝ) =
              ∑ o ∈ (Finset.range (step + 2)).filter (fun o => oMin' + W ≤ o ∧ o - oMin' < nhi1.length),
                (nhi1.getD (o - oMin') 0 : ℝ) / (bandScale : ℝ) := by
            symm
            refine Finset.sum_subset (Finset.filter_subset_filter _ (Finset.Subset.refl _) |>.trans ?_) ?_
            · intro o ho; simp only [Finset.mem_filter] at ho ⊢; exact ⟨ho.1, ho.2.1⟩
            · intro o ho hnot
              simp only [Finset.mem_filter] at ho hnot
              have hge_len : nhi1.length ≤ o - oMin' := by
                by_contra hlt; push Not at hlt; exact hnot ⟨ho.1, ho.2, hlt⟩
              rw [List.getD_eq_default _ _ hge_len]; simp
          rw [hzero_pad]
          have himg : ∑ o ∈ (Finset.range (step + 2)).filter (fun o => oMin' + W ≤ o ∧ o - oMin' < nhi1.length),
              (nhi1.getD (o - oMin') 0 : ℝ) / (bandScale : ℝ) =
              ∑ i ∈ ((Finset.range (step + 2)).filter (fun o => oMin' + W ≤ o ∧ o - oMin' < nhi1.length)).image
                (fun o => o - oMin'), (nhi1.getD i 0 : ℝ) / (bandScale : ℝ) := by
            rw [Finset.sum_image]
            intro o1 h1 o2 h2 h
            dsimp only at h
            simp only [Finset.mem_coe, Finset.mem_filter] at h1 h2; omega
          rw [himg]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => by positivity
          intro i hi; rcases Finset.mem_image.mp hi with ⟨o, ho, rfl⟩
          simp only [Finset.mem_filter] at ho
          exact Finset.mem_Ico.mpr ⟨by omega, ho.2.2⟩
        -- Part 2: ∑_{o < step + 2} (rem0 o + rem0 (o-1)) / 2 = ∑_{o < step + 1} rem o ≤ ov / B
        have hrem_trans : ∑ o ∈ Finset.range (step + 2),
            (rem0 o + if o = 0 then 0 else rem0 (o - 1)) / 2 =
            ∑ o ∈ Finset.range (step + 1), rem o := by
          rw [← Finset.sum_div, Finset.sum_add_distrib]
          have hA : ∑ o ∈ Finset.range (step + 2), rem0 o = ∑ o ∈ Finset.range (step + 1), rem o := by
            rw [Finset.sum_range_succ]
            have hlast : rem0 (step + 1) = 0 := by dsimp only [rem0]; simp
            rw [hlast, add_zero]
            refine Finset.sum_congr rfl fun o ho => by
              dsimp only [rem0]; simp [show o ≤ step by have := Finset.mem_range.mp ho; omega]
          have hB : ∑ o ∈ Finset.range (step + 2), (if o = 0 then 0 else rem0 (o - 1)) =
              ∑ o ∈ Finset.range (step + 1), rem o := by
            rw [Finset.sum_range_succ']
            simp only [↓reduceIte, add_zero, Nat.add_sub_cancel]
            refine Finset.sum_congr rfl fun o ho => by
              have hne : o + 1 ≠ 0 := Nat.succ_ne_zero o
              simp only [hne, ↓reduceIte]
              dsimp only [rem0]; simp [show o ≤ step by have := Finset.mem_range.mp ho; omega]
          rw [hA, hB]; ring
        have hov_eq : (ov' : ℝ) / (bandScale : ℝ) =
            (ov : ℝ) / (bandScale : ℝ) + (dropSumBand W nhi1 : ℝ) / (bandScale : ℝ) := by
          dsimp only [ov']; push_cast; rw [add_div]
        linarith only [hdrop_sum, hrem_trans, hrem_sum, hov_eq]
    -- Now conclude tLo ≤ genSurvProbTrunc a (step + 1) ≤ tHi
    have htLo_le : (sumList lo' : ℝ) / (bandScale : ℝ) ≤ genSurvProbTrunc a (step + 1) := by
      rw [genSurvProbTrunc_eq_sum, sumList_eq_sum_range, Nat.cast_sum, Finset.sum_div]
      -- Split range lo'.length into oMin' + i ≤ step + 1 and > step + 1 (where p = 0 and lo' = 0)
      have hlo_zero_gt : ∀ i : ℕ, step + 1 < oMin' + i → lo'.getD i 0 = 0 := by
        intro i hgt
        have hle := hlo' i
        have hp0 : genSurvProbState a (step + 1) (oMin' + i) = 0 := by
          unfold genSurvProbState; rw [genSurvWordCount_eq_zero_of_gt a (step + 1) _ hgt]; simp
        rw [hp0] at hle
        have hle0 : (lo'.getD i 0 : ℝ) ≤ 0 := by
          have := (div_le_iff₀ hBpos).mp hle; linarith only [this]
        have hnat0 : lo'.getD i 0 = 0 := by
          by_contra hne; have : (1 : ℝ) ≤ (lo'.getD i 0 : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
          linarith only [hle0, this]
        exact hnat0
      have hfilt : ∑ i ∈ Finset.range lo'.length, (lo'.getD i 0 : ℝ) / (bandScale : ℝ) =
          ∑ i ∈ (Finset.range lo'.length).filter (fun i => oMin' + i < step + 2),
            (lo'.getD i 0 : ℝ) / (bandScale : ℝ) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hnot => ?_
        simp only [Finset.mem_filter] at hnot
        have hnotlt : ¬ oMin' + i < step + 2 := fun hlt => hnot ⟨hi, hlt⟩
        have hgt : step + 1 < oMin' + i := by omega
        rw [hlo_zero_gt i hgt]; simp
      rw [hfilt]
      calc ∑ i ∈ (Finset.range lo'.length).filter (fun i => oMin' + i < step + 2),
              (lo'.getD i 0 : ℝ) / (bandScale : ℝ)
          ≤ ∑ i ∈ (Finset.range lo'.length).filter (fun i => oMin' + i < step + 2),
              genSurvProbState a (step + 1) (oMin' + i) :=
            Finset.sum_le_sum fun i _ => hlo' i
        _ ≤ ∑ o ∈ Finset.range (step + 2), genSurvProbState a (step + 1) o := by
            have hinj : ∑ i ∈ (Finset.range lo'.length).filter (fun i => oMin' + i < step + 2),
                genSurvProbState a (step + 1) (oMin' + i) =
                ∑ o ∈ ((Finset.range lo'.length).filter (fun i => oMin' + i < step + 2)).image (fun i => oMin' + i),
                  genSurvProbState a (step + 1) o := by
              rw [Finset.sum_image]; intro i1 _ i2 _ h; dsimp only at h; omega
            rw [hinj]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun o _ _ => by unfold genSurvProbState; positivity)
            intro o ho; rcases Finset.mem_image.mp ho with ⟨i, hi, rfl⟩
            exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    have htHi_ge : genSurvProbTrunc a (step + 1) ≤
        ((sumList hi' + ov' : ℕ) : ℝ) / (bandScale : ℝ) := by
      rcases hhi_rem with ⟨rem', hrem'_nn, hhi', hrem'_sum⟩
      rw [genSurvProbTrunc_eq_sum]
      calc ∑ o ∈ Finset.range (step + 2), genSurvProbState a (step + 1) o
          ≤ ∑ o ∈ Finset.range (step + 2),
              ((if oMin' ≤ o then (hi'.getD (o - oMin') 0 : ℝ) / (bandScale : ℝ) else 0) + rem' o) :=
            Finset.sum_le_sum fun o _ => hhi' o
        _ = (∑ o ∈ Finset.range (step + 2),
              if oMin' ≤ o then (hi'.getD (o - oMin') 0 : ℝ) / (bandScale : ℝ) else 0) +
            ∑ o ∈ Finset.range (step + 2), rem' o := Finset.sum_add_distrib
        _ ≤ (sumList hi' : ℝ) / (bandScale : ℝ) + (ov' : ℝ) / (bandScale : ℝ) := by
            have h1 : ∑ o ∈ Finset.range (step + 2),
                (if oMin' ≤ o then (hi'.getD (o - oMin') 0 : ℝ) / (bandScale : ℝ) else 0) ≤
                (sumList hi' : ℝ) / (bandScale : ℝ) := by
              rw [sumList_eq_sum_range, Nat.cast_sum, Finset.sum_div]
              rw [← Finset.sum_filter]
              have hzero : ∑ o ∈ (Finset.range (step + 2)).filter (fun o => oMin' ≤ o),
                  (hi'.getD (o - oMin') 0 : ℝ) / (bandScale : ℝ) =
                  ∑ o ∈ (Finset.range (step + 2)).filter (fun o => oMin' ≤ o ∧ o - oMin' < hi'.length),
                    (hi'.getD (o - oMin') 0 : ℝ) / (bandScale : ℝ) := by
                symm
                refine Finset.sum_subset (fun o ho => by
                  simp only [Finset.mem_filter] at ho ⊢; exact ⟨ho.1, ho.2.1⟩) fun o ho hnot => ?_
                simp only [Finset.mem_filter] at ho hnot
                have hge : hi'.length ≤ o - oMin' := by
                  by_contra hlt; push Not at hlt; exact hnot ⟨ho.1, ho.2, hlt⟩
                rw [List.getD_eq_default _ _ hge]; simp
              rw [hzero]
              have himg : ∑ o ∈ (Finset.range (step + 2)).filter (fun o => oMin' ≤ o ∧ o - oMin' < hi'.length),
                  (hi'.getD (o - oMin') 0 : ℝ) / (bandScale : ℝ) =
                  ∑ i ∈ ((Finset.range (step + 2)).filter (fun o => oMin' ≤ o ∧ o - oMin' < hi'.length)).image
                    (fun o => o - oMin'), (hi'.getD i 0 : ℝ) / (bandScale : ℝ) := by
                rw [Finset.sum_image]
                intro o1 h1 o2 h2 h
                dsimp only at h
                simp only [Finset.mem_coe, Finset.mem_filter] at h1 h2; omega
              rw [himg]
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => by positivity
              intro i hi; rcases Finset.mem_image.mp hi with ⟨o, ho, rfl⟩
              exact Finset.mem_range.mpr (Finset.mem_filter.mp ho).2.2
            linarith only [h1, hrem'_sum]
        _ = ((sumList hi' + ov' : ℕ) : ℝ) / (bandScale : ℝ) := by push_cast; rw [add_div]
    -- Assemble all 10 BandInv fields for stepBandClean a W
    have hstep_clean : stepBandClean a W (.mk step pow2 powA oMin lo hi ov s1Lo s1Hi s2Lo s2Hi) =
        .mk (step + 1) (2 * pow2) powA' oMin' lo' hi' ov'
          (s1Lo + sumList lo') (s1Hi + (sumList hi' + ov'))
          (s2Lo + (2 * (step + 1) + 1) * sumList lo')
          (s2Hi + (2 * (step + 1) + 1) * (sumList hi' + ov')) := by
      unfold stepBandClean; dsimp only [powA', oMin', lo', hi', ov', nlo1, nhi1, nlo0, nhi0]
      split_ifs <;> rfl
    rw [hstep_clean]
    refine ⟨hstep_pow2, hpA', hsurv', hmin', hlo', hhi_rem, ?_, ?_, ?_, ?_⟩
    · dsimp only [band_step, band_s1Lo]
      rw [Finset.sum_range_succ, Nat.cast_add, add_div]; linarith only [hs1Lo, htLo_le]
    · dsimp only [band_step, band_s1Hi]
      rw [Finset.sum_range_succ, Nat.cast_add, add_div]; linarith only [hs1Hi, htHi_ge]
    · dsimp only [band_step, band_s2Lo]
      rw [Finset.sum_range_succ]
      have hcast : ((s2Lo + (2 * (step + 1) + 1) * sumList lo' : ℕ) : ℝ) / (bandScale : ℝ) =
          (s2Lo : ℝ) / (bandScale : ℝ) +
          (2 * ((step + 1 : ℕ) : ℝ) + 1) * ((sumList lo' : ℝ) / (bandScale : ℝ)) := by
        push_cast; ring
      rw [hcast]
      have hcoef : (0 : ℝ) ≤ 2 * ((step + 1 : ℕ) : ℝ) + 1 := by positivity
      have hmul : (2 * ((step + 1 : ℕ) : ℝ) + 1) * ((sumList lo' : ℝ) / (bandScale : ℝ)) ≤
          (2 * ((step + 1 : ℕ) : ℝ) + 1) * genSurvProbTrunc a (step + 1) :=
        mul_le_mul_of_nonneg_left htLo_le hcoef
      linarith only [hs2Lo, hmul]
    · dsimp only [band_step, band_s2Hi]
      rw [Finset.sum_range_succ]
      have hcast : ((s2Hi + (2 * (step + 1) + 1) * (sumList hi' + ov') : ℕ) : ℝ) / (bandScale : ℝ) =
          (s2Hi : ℝ) / (bandScale : ℝ) +
          (2 * ((step + 1 : ℕ) : ℝ) + 1) * (((sumList hi' + ov' : ℕ) : ℝ) / (bandScale : ℝ)) := by
        push_cast; ring
      rw [hcast]
      have hcoef : (0 : ℝ) ≤ 2 * ((step + 1 : ℕ) : ℝ) + 1 := by positivity
      have hmul : (2 * ((step + 1 : ℕ) : ℝ) + 1) * genSurvProbTrunc a (step + 1) ≤
          (2 * ((step + 1 : ℕ) : ℝ) + 1) * (((sumList hi' + ov' : ℕ) : ℝ) / (bandScale : ℝ)) :=
        mul_le_mul_of_nonneg_left htHi_ge hcoef
      linarith only [hs2Hi, hmul]

private theorem band_step_clean (a W : ℕ) (st : BandSt) :
    band_step (stepBandClean a W st) = band_step st + 1 := by
  cases st; rfl

theorem bandInv_runBandN {a W : ℕ} (ha3 : 3 ≤ a) (n : ℕ) {st : BandSt} (hinv : BandInv a st) :
    BandInv a (runBandN a W n st) := by
  induction n generalizing st with
  | zero => exact hinv
  | succ n ih => exact ih (bandInv_step ha3 hinv)

theorem bandInv_runBandPow {a W : ℕ} (ha3 : 3 ≤ a) (k : ℕ) {st : BandSt} (hinv : BandInv a st) :
    BandInv a (runBandPow a W k st) := by
  induction k generalizing st with
  | zero =>
    change BandInv a (stepBand a W st)
    rw [stepBand_eq_clean]; exact bandInv_step ha3 hinv
  | succ k ih =>
    unfold runBandPow
    have h1 := ih hinv
    cases h : runBandPow a W k st with
    | mk s p2 pA om lo hi ov s1L s1H s2L s2H =>
      rw [h] at h1; exact ih h1

private theorem band_step_runBandPow (a W k : ℕ) (st : BandSt) :
    band_step (runBandPow a W k st) = band_step st + 2 ^ k := by
  induction k generalizing st with
  | zero =>
    change band_step (stepBand a W st) = _
    rw [stepBand_eq_clean, band_step_clean]; rfl
  | succ k ih =>
    unfold runBandPow
    have h1 := ih st
    cases h : runBandPow a W k st with
    | mk s p2 pA om lo hi ov s1L s1H s2L s2H =>
      rw [h] at h1; dsimp only; rw [ih, h1, pow_succ']; omega

/-! ### Certified Tight Rational Brackets for `𝔼[σ_coeff]`, `𝔼[σ_coeff^2]`, and `Var(σ_coeff)` (`K = 420`) -/

/-- Certified repeated-squaring geometric tail bound: `((483 : ℝ) / 500) ^ 421 < 5 / 10^7`. -/
theorem pow_483_div_500_421_lt : ((483 : ℝ) / 500) ^ (421 : ℕ) < (5 : ℝ) / 10000000 := by
  have h1 : ((483 : ℝ) / 500) ^ (7 : ℕ) < (785 : ℝ) / 1000 := by norm_num
  have h2 : ((785 : ℝ) / 1000) ^ (5 : ℕ) < (2982 : ℝ) / 10000 := by norm_num
  have h3 : ((2982 : ℝ) / 10000) ^ (4 : ℕ) < (791 : ℝ) / 100000 := by norm_num
  have h4 : ((791 : ℝ) / 100000) ^ (3 : ℕ) < (5 : ℝ) / 10000000 := by norm_num
  have h12 : (((483 : ℝ) / 500) ^ (7 : ℕ)) ^ (5 : ℕ) < (2982 : ℝ) / 10000 :=
    lt_trans (pow_lt_pow_left₀ h1 (by positivity) (by decide)) h2
  have h123 : ((((483 : ℝ) / 500) ^ (7 : ℕ)) ^ (5 : ℕ)) ^ (4 : ℕ) < (791 : ℝ) / 100000 :=
    lt_trans (pow_lt_pow_left₀ h12 (by positivity) (by decide)) h3
  have h1234 : (((((483 : ℝ) / 500) ^ (7 : ℕ)) ^ (5 : ℕ)) ^ (4 : ℕ)) ^ (3 : ℕ) < (5 : ℝ) / 10000000 :=
    lt_trans (pow_lt_pow_left₀ h123 (by positivity) (by decide)) h4
  have h420 : ((483 : ℝ) / 500) ^ (420 : ℕ) < (5 : ℝ) / 10000000 := by
    have heq : (((((483 : ℝ) / 500) ^ (7 : ℕ)) ^ (5 : ℕ)) ^ (4 : ℕ)) ^ (3 : ℕ) =
        ((483 : ℝ) / 500) ^ (420 : ℕ) := by rw [← pow_mul, ← pow_mul, ← pow_mul]
    rwa [← heq]
  have h421 : ((483 : ℝ) / 500) ^ (421 : ℕ) ≤ ((483 : ℝ) / 500) ^ (420 : ℕ) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  exact lt_of_le_of_lt h421 h420

private theorem sum_Ico_geom_le_aux {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {K N : ℕ} (hKN : K ≤ N) :
    ∑ k ∈ Finset.Ico K N, r ^ k ≤ r ^ K / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hid : ∑ k ∈ Finset.Ico K N, r ^ k = (r ^ K - r ^ N) / (1 - r) := by
    induction N, hKN using Nat.le_induction with
    | base => simp
    | succ N hKN ih =>
      rw [Finset.sum_Ico_succ_top hKN, ih, pow_succ]
      field_simp [h1r.ne']; ring
  rw [hid]
  exact div_le_div_of_nonneg_right (by linarith only [pow_nonneg hr0 N]) h1r.le

private theorem sum_Ico_two_mul_add_one_geom_le_aux {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {K N : ℕ} (hKN : K ≤ N) :
    ∑ k ∈ Finset.Ico K N, (2 * (k : ℝ) + 1) * r ^ k ≤
      ((2 * (K : ℝ) + 1) / (1 - r) + 2 * r / (1 - r) ^ 2) * r ^ K := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  let F : ℕ → ℝ := fun n => ((2 * (n : ℝ) + 1) / (1 - r) + 2 * r / (1 - r) ^ 2) * r ^ n
  have htel : ∀ n : ℕ, F n - F (n + 1) = (2 * (n : ℝ) + 1) * r ^ n := by
    intro n; dsimp only [F]; rw [pow_succ]; push_cast; field_simp [h1r.ne']; ring
  have hid : ∑ k ∈ Finset.Ico K N, (2 * (k : ℝ) + 1) * r ^ k = F K - F N := by
    induction N, hKN using Nat.le_induction with
    | base => simp
    | succ N hKN ih => rw [Finset.sum_Ico_succ_top hKN, ih, ← htel N]; ring
  have hFN : 0 ≤ F N := by
    dsimp only [F]
    exact mul_nonneg (add_nonneg (div_nonneg (by positivity) h1r.le)
      (div_nonneg (by linarith only [hr0]) (sq_nonneg _))) (pow_nonneg hr0 N)
  rw [hid]; linarith only [hFN]

/-- Single pure-kernel `K = 420` (`W = 24`) Band-DP certification for `3x + 1` (computed ONCE!). -/
def band3_420 : BandSt :=
  runBandPow 3 24 2 (runBandPow 3 24 5 (runBandPow 3 24 7 (runBandPow 3 24 8 initBand)))

theorem band3_420_certified_bounds :
    349265 * (bandScale / 100000) < band_s1Lo band3_420 ∧
    band_s1Hi band3_420 < 349266 * (bandScale / 100000) ∧
    5421 * (bandScale / 100) < band_s2Lo band3_420 ∧
    band_s2Hi band3_420 < 5422 * (bandScale / 100) := by
  have h : (349265 * (bandScale / 100000) < band_s1Lo band3_420 &&
      band_s1Hi band3_420 < 349266 * (bandScale / 100000) &&
      5421 * (bandScale / 100) < band_s2Lo band3_420 &&
      band_s2Hi band3_420 < 5422 * (bandScale / 100)) = true := by decide
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- **Tight Pure-Kernel Certified Brackets for `𝔼[σ_coeff]`, `𝔼[σ_coeff^2]`, & `Var(σ_coeff)` (`[CA3]`)**:
Upgrades `CollatzStoppingTimeMoments` by 4 orders of magnitude via the `K = 420` Band-DP + `rhoHalf < 483 / 500`:
1. `349265 / 100000 < terrasMoment 1 < 349268 / 100000` (`3.49265 < 𝔼[σ] < 3.49268`),
2. `5421 / 100 < terrasMoment 2 < 54235 / 1000` (hence `< 5424 / 100`),
3. `4201 / 100 < terrasVar < 4204 / 100` (`42.01 < Var(σ) < 42.04`)! -/
theorem terras_moments_tight_brackets :
    ((349265 : ℝ) / 100000 < terrasMoment 1 ∧ terrasMoment 1 < (349268 : ℝ) / 100000) ∧
    ((5421 : ℝ) / 100 < terrasMoment 2 ∧ terrasMoment 2 < (5424 : ℝ) / 100) ∧
    ((4201 : ℝ) / 100 < terrasVar ∧ terrasVar < (4204 : ℝ) / 100) := by
  have hinv : BandInv 3 band3_420 := by
    unfold band3_420
    exact bandInv_runBandPow (a := 3) (W := 24) le_rfl 2
      (bandInv_runBandPow (a := 3) (W := 24) le_rfl 5
        (bandInv_runBandPow (a := 3) (W := 24) le_rfl 7
          (bandInv_runBandPow (a := 3) (W := 24) le_rfl 8 (bandInv_init 3))))
  have hst : band_step band3_420 = 420 := by
    unfold band3_420
    rw [band_step_runBandPow, band_step_runBandPow, band_step_runBandPow, band_step_runBandPow]
    dsimp only [band_step, initBand]; norm_num
  have hker := band3_420_certified_bounds
  have hpref :
      (349265 : ℝ) / 100000 < ∑ j ∈ Finset.range 421, terrasTailDensity j ∧
      ∑ j ∈ Finset.range 421, terrasTailDensity j < (349266 : ℝ) / 100000 ∧
      (5421 : ℝ) / 100 < ∑ j ∈ Finset.range 421, (2 * (j : ℝ) + 1) * terrasTailDensity j ∧
      ∑ j ∈ Finset.range 421, (2 * (j : ℝ) + 1) * terrasTailDensity j < (5422 : ℝ) / 100 := by
    have hs1L := hinv.hs1Lo
    have hs1H := hinv.hs1Hi
    have hs2L := hinv.hs2Lo
    have hs2H := hinv.hs2Hi
    rw [hst] at hs1L hs1H hs2L hs2H
    simp only [genSurvProbTrunc_three_eq_terrasTailDensity] at hs1L hs1H hs2L hs2H
    have hB : (bandScale : ℝ) = 1000000000000 := by unfold bandScale; norm_num
    have hk1 : (349265 : ℝ) / 100000 < (band_s1Lo band3_420 : ℝ) / (bandScale : ℝ) := by
      have h1 : (349265 : ℝ) * (10000000 : ℝ) < (band_s1Lo band3_420 : ℝ) := by
        have := hker.1; unfold bandScale at this; exact_mod_cast this
      rw [hB]; linarith only [h1]
    have hk2 : (band_s1Hi band3_420 : ℝ) / (bandScale : ℝ) < (349266 : ℝ) / 100000 := by
      have h2 : (band_s1Hi band3_420 : ℝ) < (349266 : ℝ) * (10000000 : ℝ) := by
        have := hker.2.1; unfold bandScale at this; exact_mod_cast this
      rw [hB]; linarith only [h2]
    have hk3 : (5421 : ℝ) / 100 < (band_s2Lo band3_420 : ℝ) / (bandScale : ℝ) := by
      have h3 : (5421 : ℝ) * (10000000000 : ℝ) < (band_s2Lo band3_420 : ℝ) := by
        have := hker.2.2.1; unfold bandScale at this; exact_mod_cast this
      rw [hB]; linarith only [h3]
    have hk4 : (band_s2Hi band3_420 : ℝ) / (bandScale : ℝ) < (5422 : ℝ) / 100 := by
      have h4 : (band_s2Hi band3_420 : ℝ) < (5422 : ℝ) * (10000000000 : ℝ) := by
        have := hker.2.2.2; unfold bandScale at this; exact_mod_cast this
      rw [hB]; linarith only [h4]
    exact ⟨lt_of_lt_of_le hk1 hs1L, lt_of_le_of_lt hs1H hk2,
      lt_of_lt_of_le hk3 hs2L, lt_of_le_of_lt hs2H hk4⟩
  set r : ℝ := (483 : ℝ) / 500
  have hr0 : 0 ≤ r := by dsimp only [r]; norm_num
  have hr1 : r < 1 := by dsimp only [r]; norm_num
  have hmono1 : Monotone (fun M : ℕ => ∑ k ∈ Finset.range M, terrasTailDensity k) :=
    monotone_nat_of_le_succ fun M => by rw [Finset.sum_range_succ]; linarith only [terrasTailDensity_nonneg M]
  have hmono2 : Monotone (fun M : ℕ => ∑ k ∈ Finset.range M, (2 * (k : ℝ) + 1) * terrasTailDensity k) :=
    monotone_nat_of_le_succ fun M => by
      rw [Finset.sum_range_succ]
      have : 0 ≤ (2 * (M : ℝ) + 1) * terrasTailDensity M := mul_nonneg (by positivity) (terrasTailDensity_nonneg M)
      linarith only [this]
  have hm1_lo : (349265 : ℝ) / 100000 < terrasMoment 1 := by
    have hge : ∑ k ∈ Finset.range 421, terrasTailDensity k ≤ terrasMoment 1 :=
      ge_of_tendsto terrasMoment_one_eq_sum_tail (eventually_atTop.mpr ⟨421, fun M hM => hmono1 hM⟩)
    linarith only [hpref.1, hge]
  have hm1_hi : terrasMoment 1 < (349268 : ℝ) / 100000 := by
    have htail_ub : ((5 : ℝ) / 10000000) / (1 - r) < (2 : ℝ) / 100000 := by dsimp only [r]; norm_num
    have hle_ev : ∀ N : ℕ, 421 ≤ N →
        ∑ k ∈ Finset.range N, terrasTailDensity k ≤
          (∑ k ∈ Finset.range 421, terrasTailDensity k) + ((5 : ℝ) / 10000000) / (1 - r) := by
      intro N hN
      have hsp : Finset.range N = Finset.range 421 ∪ Finset.Ico 421 N := by
        ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdj : Disjoint (Finset.range 421) (Finset.Ico 421 N) := by
        rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      rw [hsp, Finset.sum_union hdj]
      have htail : ∑ k ∈ Finset.Ico 421 N, terrasTailDensity k ≤ ((5 : ℝ) / 10000000) / (1 - r) := by
        calc ∑ k ∈ Finset.Ico 421 N, terrasTailDensity k
            ≤ ∑ k ∈ Finset.Ico 421 N, r ^ k :=
              Finset.sum_le_sum fun k _ => le_trans (terrasTailDensity_le_rhoHalf_pow k)
                (pow_le_pow_left₀ rhoHalf_pos.le rhoHalf_lt_483_div_500.le k)
          _ ≤ r ^ 421 / (1 - r) := sum_Ico_geom_le_aux hr0 hr1 hN
          _ ≤ ((5 : ℝ) / 10000000) / (1 - r) :=
              div_le_div_of_nonneg_right pow_483_div_500_421_lt.le (sub_pos.mpr hr1).le
      linarith only [htail]
    have hlim := le_of_tendsto terrasMoment_one_eq_sum_tail (eventually_atTop.mpr ⟨421, hle_ev⟩)
    linarith only [hlim, hpref.2.1, htail_ub]
  have hm2_lo : (5421 : ℝ) / 100 < terrasMoment 2 := by
    have hge : ∑ k ∈ Finset.range 421, (2 * (k : ℝ) + 1) * terrasTailDensity k ≤ terrasMoment 2 :=
      ge_of_tendsto terrasMoment_two_eq_sum_tail (eventually_atTop.mpr ⟨421, fun M hM => hmono2 hM⟩)
    linarith only [hpref.2.2.1, hge]
  have hm2_hi_tight : terrasMoment 2 < (54235 : ℝ) / 1000 := by
    set tailUB2 : ℝ := ((2 * (421 : ℝ) + 1) / (1 - r) + 2 * r / (1 - r) ^ 2) * ((5 : ℝ) / 10000000)
    have htail_ub2 : tailUB2 < (15 : ℝ) / 1000 := by dsimp only [tailUB2, r]; norm_num
    have hle_ev : ∀ N : ℕ, 421 ≤ N →
        ∑ k ∈ Finset.range N, (2 * (k : ℝ) + 1) * terrasTailDensity k ≤
          (∑ k ∈ Finset.range 421, (2 * (k : ℝ) + 1) * terrasTailDensity k) + tailUB2 := by
      intro N hN
      have hsp : Finset.range N = Finset.range 421 ∪ Finset.Ico 421 N := by
        ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdj : Disjoint (Finset.range 421) (Finset.Ico 421 N) := by
        rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      rw [hsp, Finset.sum_union hdj]
      have hcoef_nn : 0 ≤ (2 * (421 : ℝ) + 1) / (1 - r) + 2 * r / (1 - r) ^ 2 :=
        add_nonneg (div_nonneg (by positivity) (sub_pos.mpr hr1).le)
          (div_nonneg (by linarith only [hr0]) (sq_nonneg _))
      have htail : ∑ k ∈ Finset.Ico 421 N, (2 * (k : ℝ) + 1) * terrasTailDensity k ≤ tailUB2 := by
        calc ∑ k ∈ Finset.Ico 421 N, (2 * (k : ℝ) + 1) * terrasTailDensity k
            ≤ ∑ k ∈ Finset.Ico 421 N, (2 * (k : ℝ) + 1) * r ^ k :=
              Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
                (le_trans (terrasTailDensity_le_rhoHalf_pow k)
                  (pow_le_pow_left₀ rhoHalf_pos.le rhoHalf_lt_483_div_500.le k)) (by positivity)
          _ ≤ ((2 * (421 : ℝ) + 1) / (1 - r) + 2 * r / (1 - r) ^ 2) * r ^ 421 := by
              simpa using sum_Ico_two_mul_add_one_geom_le_aux hr0 hr1 hN
          _ ≤ tailUB2 := mul_le_mul_of_nonneg_left pow_483_div_500_421_lt.le hcoef_nn
      linarith only [htail]
    have hlim := le_of_tendsto terrasMoment_two_eq_sum_tail (eventually_atTop.mpr ⟨421, hle_ev⟩)
    have hp22 : ∑ k ∈ Finset.range 421, (2 * (k : ℝ) + 1) * terrasTailDensity k < (5422 : ℝ) / 100 :=
      hpref.2.2.2
    calc terrasMoment 2
        ≤ (∑ k ∈ Finset.range 421, (2 * (k : ℝ) + 1) * terrasTailDensity k) + tailUB2 := hlim
      _ < (5422 : ℝ) / 100 + (15 : ℝ) / 1000 := add_lt_add hp22 htail_ub2
      _ = (54235 : ℝ) / 1000 := by norm_num
  have hvar_lo : (4201 : ℝ) / 100 < terrasVar := by
    unfold terrasVar
    nlinarith only [hm1_lo, hm1_hi, hm2_lo]
  have hvar_hi : terrasVar < (4204 : ℝ) / 100 := by
    unfold terrasVar
    nlinarith only [hm1_lo, hm1_hi, hm2_hi_tight]
  exact ⟨⟨hm1_lo, hm1_hi⟩, ⟨hm2_lo, by linarith only [hm2_hi_tight]⟩, ⟨hvar_lo, hvar_hi⟩⟩

end PureNatDPMomentsAndParityBias

/-!
===============================================================================
PART 4: SUPERCRITICAL FUSS–CATALAN SURVIVAL DICHOTOMY & `p_∞(5) ∈ (17/100, 18/100)`
===============================================================================
-/

section SupercriticalFussCatalanSurvival

/-! ### Exact Ruin-vs-Survival Ballot Dichotomy (`[BY3]`: `ballotStopProb 3 = φ⁻¹` vs `ballotSurvProb 3 = φ⁻²`) -/

/-- Exact `d`-slope ballot eternal survival probability `1 - ballotStopProb d`.
Crucial distinction (`[BY3]`): `ballotStopProb 3 = (√5 - 1) / 2 = φ⁻¹ ≈ 0.618` is the RUIN
(finite stopping) probability; eternal survival is `ballotSurvProb 3 = 1 - φ⁻¹ = φ⁻² = (3 - √5) / 2 ≈ 0.382 < 1/2`! -/
noncomputable def ballotSurvProb (d : ℕ) : ℝ :=
  1 - ballotStopProb d

theorem tendsto_ballotStopTailDensity (d : ℕ) :
    Tendsto (ballotStopTailDensity d) atTop (nhds (ballotSurvProb d)) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_ballotStopCumDensity d)
  exact h.congr fun K => rfl

theorem ballotSurvProb_two : ballotSurvProb 2 = 0 := by
  unfold ballotSurvProb; rw [ballotStopProb_two]; norm_num

/-- **Exact Golden-Ratio Ruin-vs-Survival Dichotomy (`d = 3`, `[BY3]`)**:
- `ballotStopProb 3 = (√5 - 1) / 2 = φ⁻¹` (finite-stopping / ruin probability `> 0.618`),
- `ballotSurvProb 3 = (3 - √5) / 2 = 1 - φ⁻¹ = φ⁻²` (eternal survival probability `< 1/2`),
- `((√5 - 1) / 2) ^ 2 = (3 - √5) / 2` and `381 / 1000 < ballotSurvProb 3 < 382 / 1000`! -/
theorem ballotSurvProb_three :
    ballotStopProb 3 = (Real.sqrt 5 - 1) / 2 ∧
    ballotSurvProb 3 = (3 - Real.sqrt 5) / 2 ∧
    ((Real.sqrt 5 - 1) / 2) ^ 2 = (3 - Real.sqrt 5) / 2 ∧
    (0 : ℝ) < ballotSurvProb 3 ∧ ballotSurvProb 3 < (1 / 2 : ℝ) ∧
    (381 / 1000 : ℝ) < ballotSurvProb 3 ∧ ballotSurvProb 3 < (382 / 1000 : ℝ) := by
  have hstop := ballotStopProb_three
  have hsurv : ballotSurvProb 3 = (3 - Real.sqrt 5) / 2 := by
    unfold ballotSurvProb; rw [hstop]; ring
  have hsq5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hphi2 : ((Real.sqrt 5 - 1) / 2) ^ 2 = (3 - Real.sqrt 5) / 2 := by
    have : ((Real.sqrt 5 - 1) / 2) ^ 2 = ((Real.sqrt 5) ^ 2 - 2 * Real.sqrt 5 + 1) / 4 := by ring
    rw [this, hsq5]; ring
  have hrt_lo : (2236 / 1000 : ℝ) < Real.sqrt 5 := by
    have h := Real.sqrt_lt_sqrt (by positivity) (by norm_num : ((2236 / 1000 : ℝ)) ^ 2 < 5)
    rwa [Real.sqrt_sq (by positivity)] at h
  have hrt_hi : Real.sqrt 5 < (2238 / 1000 : ℝ) := by
    have h := Real.sqrt_lt_sqrt (by positivity) (by norm_num : (5 : ℝ) < ((2238 / 1000 : ℝ)) ^ 2)
    rwa [Real.sqrt_sq (by positivity)] at h
  refine ⟨hstop, hsurv, hphi2, ?_, ?_, ?_, ?_⟩
  · linarith only [hsurv, hrt_hi]
  · linarith only [hsurv, hrt_lo]
  · linarith only [hsurv, hrt_hi]
  · linarith only [hsurv, hrt_lo]

/-- **Strict Monotonicity & Universal `1 / 2` Barrier for `ballotSurvProb d`**:
`0 = ballotSurvProb 2 < ballotSurvProb 3 < ballotSurvProb 4 < ... ↑ 1 / 2`! -/
theorem ballotSurvProb_strictMono_and_tendsto_half :
    (∀ d : ℕ, 2 ≤ d → ballotSurvProb d < ballotSurvProb (d + 1)) ∧
    (∀ d : ℕ, 3 ≤ d → 0 < ballotSurvProb d ∧ ballotSurvProb d < 1 / 2) ∧
    Tendsto ballotSurvProb atTop (nhds (1 / 2 : ℝ)) := by
  obtain ⟨hanti, hlim⟩ := ballotStopProb_strictAnti_and_tendsto_half
  refine ⟨fun d hd => by unfold ballotSurvProb; linarith only [hanti d hd], fun d hd => ?_, ?_⟩
  · have hr := ballotStopProb_eq_root hd
    unfold ballotSurvProb
    exact ⟨by linarith only [hr.2.1], by linarith only [hr.1]⟩
  · have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hlim
    have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hhalf] at h
    exact h

/-! ### Supercritical `ax + 1` Eternal Survival Probability `genSurvProb a` & Fuss–Catalan Sandwiches -/

/-- Exact eternal survival probability `p_∞(a) := inf_K genSurvProbTrunc a K` for `a * x + 1`. -/
noncomputable def genSurvProb (a : ℕ) : ℝ :=
  sInf (Set.range (genSurvProbTrunc a))

theorem genSurvProbTrunc_nonneg (a K : ℕ) : 0 ≤ genSurvProbTrunc a K := by
  unfold genSurvProbTrunc; positivity

theorem genSurvProbTrunc_le_one (a K : ℕ) : genSurvProbTrunc a K ≤ 1 := by
  unfold genSurvProbTrunc genSurvWordTotal
  have hcard : (Finset.univ.filter fun w : Fin K → Bool => IsGenSurvWord a K w).card ≤ 2 ^ K := by
    calc (Finset.univ.filter fun w : Fin K → Bool => IsGenSurvWord a K w).card
        ≤ (Finset.univ : Finset (Fin K → Bool)).card := Finset.card_filter_le _ _
      _ = 2 ^ K := by simp
  have hR : ((Finset.univ.filter fun w : Fin K → Bool => IsGenSurvWord a K w).card : ℝ) ≤ (2 : ℝ) ^ K := by
    exact_mod_cast hcard
  exact (div_le_one (by positivity)).mpr hR

theorem genSurvWordTotal_succ_le_two_mul (a k : ℕ) :
    genSurvWordTotal a (k + 1) ≤ 2 * genSurvWordTotal a k := by
  unfold genSurvWordTotal
  have h2 : (2 : ℕ) = (Finset.univ : Finset Bool).card := by decide
  rw [h2, ← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun w => (w (Fin.last k), Fin.init w)) ?_ ?_
  · intro w hw
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hw ⊢
    intro j hj1 hjk
    have h := hw j hj1 (Nat.le_succ_of_le hjk)
    have hw_snoc : w = Fin.snoc (Fin.init w) (w (Fin.last k)) := (Fin.snoc_init_self w).symm
    rwa [hw_snoc, parityOddCount_snoc hjk] at h
  · intro w1 _ w2 _ h
    have hb : w1 (Fin.last k) = w2 (Fin.last k) := congrArg Prod.fst h
    have hi : Fin.init w1 = Fin.init w2 := congrArg Prod.snd h
    rw [← Fin.snoc_init_self w1, ← Fin.snoc_init_self w2, hb, hi]

theorem genSurvProbTrunc_antitone (a : ℕ) : Antitone (genSurvProbTrunc a) := by
  refine antitone_nat_of_succ_le fun k => ?_
  unfold genSurvProbTrunc
  have hle : (genSurvWordTotal a (k + 1) : ℝ) ≤ 2 * (genSurvWordTotal a k : ℝ) := by
    exact_mod_cast genSurvWordTotal_succ_le_two_mul a k
  rw [pow_succ']
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [div_le_div_iff₀ (by positivity) hpos]
  nlinarith only [hle, hpos]

theorem tendsto_genSurvProbTrunc (a : ℕ) :
    Tendsto (genSurvProbTrunc a) atTop (nhds (genSurvProb a)) :=
  tendsto_atTop_ciInf (genSurvProbTrunc_antitone a)
    ⟨0, by rintro _ ⟨K, rfl⟩; exact genSurvProbTrunc_nonneg a K⟩

theorem genSurvProb_nonneg (a : ℕ) : 0 ≤ genSurvProb a :=
  le_ciInf (genSurvProbTrunc_nonneg a)

theorem genSurvProb_le_trunc (a K : ℕ) : genSurvProb a ≤ genSurvProbTrunc a K :=
  ciInf_le ⟨0, by rintro _ ⟨M, rfl⟩; exact genSurvProbTrunc_nonneg a M⟩ K

theorem genSurvProb_le_half {a : ℕ} (ha : 2 ≤ a) : genSurvProb a ≤ 1 / 2 := by
  have h1 : genSurvProbTrunc a 1 = 1 / 2 := by
    rw [genSurvProbTrunc_eq_sum, Finset.sum_range_succ, Finset.sum_range_one]
    have hc0 : genSurvWordCount a 1 0 = 0 := by
      rw [genSurvWordCount_succ]; simp
    have hc1 : genSurvWordCount a 1 1 = 1 := by
      rw [genSurvWordCount_succ]
      have hge : ¬ a ^ 1 < 2 ^ 1 := by simp; omega
      simp only [hge, ↓reduceIte, Nat.one_ne_zero, Nat.sub_self, genSurvWordCount_zero]
    simp [genSurvProbState, hc0, hc1]
  exact le_trans (genSurvProb_le_trunc a 1) (le_of_eq h1)

theorem genSurvProb_three_eq_zero : genSurvProb 3 = 0 := by
  have h0 : Tendsto (genSurvProbTrunc 3) atTop (nhds 0) := by
    have hhi : Tendsto (fun k : ℕ => rhoHalf ^ k) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one rhoHalf_pos.le
        (lt_trans rhoHalf_lt_483_div_500 (by norm_num))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi
      (genSurvProbTrunc_nonneg 3)
      (fun k => by rw [genSurvProbTrunc_three_eq_terrasTailDensity]; exact terrasTailDensity_le_rhoHalf_pow k)
  exact tendsto_nhds_unique (tendsto_genSurvProbTrunc 3) h0

/-- Reverse ballot comparison: for `2 ^ d ≤ a`, `genTerrasCumDensity a K ≤ ballotStopCumDensity d K`. -/
theorem genTerrasCumDensity_le_ballotStopCumDensity {a d : ℕ} (hd : 2 ^ d ≤ a) (K : ℕ) :
    genTerrasCumDensity a K ≤ ballotStopCumDensity d K := by
  rw [genTerrasCumDensity_eq_ssrwProb, ballotStopCumDensity_eq_ssrwProb]
  refine ssrwProb_mono K fun w hw => ?_
  rcases hw with ⟨j, hj, hlt⟩
  refine ⟨j, hj, ?_⟩
  by_contra hge; push Not at hge
  have hpow : 2 ^ j ≤ a ^ parityOddCount j w := calc
    2 ^ j ≤ 2 ^ (d * parityOddCount j w) := Nat.pow_le_pow_right (by decide) hge
    _ = (2 ^ d) ^ parityOddCount j w := pow_mul 2 d _
    _ ≤ a ^ parityOddCount j w := Nat.pow_le_pow_left hd _
  omega

/-- **Universal Upper Fuss–Catalan Survival Sandwich**: for ALL `a ≤ 2 ^ d` (in particular `a = 5, 7`
at `d = 3`), `genSurvProb a ≤ ballotSurvProb d` (hence `≤ (3 - √5) / 2 < 1 / 2`)! -/
theorem genSurvProb_le_ballotSurvProb {a d : ℕ} (ha : a ≤ 2 ^ d) :
    genSurvProb a ≤ ballotSurvProb d := by
  refine le_of_tendsto_of_tendsto (tendsto_genSurvProbTrunc a) (tendsto_ballotStopTailDensity d)
    (Eventually.of_forall fun K => ?_)
  rw [genSurvProbTrunc_eq_one_sub_genTerrasCumDensity]
  unfold ballotStopTailDensity
  linarith only [ballotStopCumDensity_le_genTerrasCumDensity ha K]

/-- **Universal Lower Fuss–Catalan Survival Sandwich**: for ALL `2 ^ d ≤ a` (in particular ALL
`a ≥ 9` at `d = 3`), `ballotSurvProb d ≤ genSurvProb a` (hence `(3 - √5) / 2 ≤ genSurvProb a ≤ 1 / 2`)! -/
theorem ballotSurvProb_le_genSurvProb {a d : ℕ} (hd : 2 ^ d ≤ a) :
    ballotSurvProb d ≤ genSurvProb a := by
  refine le_of_tendsto_of_tendsto (tendsto_ballotStopTailDensity d) (tendsto_genSurvProbTrunc a)
    (Eventually.of_forall fun K => ?_)
  rw [genSurvProbTrunc_eq_one_sub_genTerrasCumDensity]
  unfold ballotStopTailDensity
  linarith only [genTerrasCumDensity_le_ballotStopCumDensity hd K]

/-! ### Pure-Rational Optional-Stopping Supermartingale & Certified `p_∞(5) ∈ (17/100, 18/100)` -/

/-- Suffix ruin event after starting from surviving state `(K, o)` under `5x + 1`:
there exists `1 ≤ m ≤ N` with `5 ^ (o + parityOddCount m v) < 2 ^ (K + m)`. -/
def wordRuinAfter (K N o : ℕ) (v : Fin N → Bool) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ m ≤ N ∧ 5 ^ (o + parityOddCount m v) < 2 ^ (K + m)

/-- Exact finite-horizon suffix ruin probability from state `(K, o)` over `N` future steps. -/
noncomputable def wordRuinProb (K N o : ℕ) : ℝ :=
  ((Finset.univ.filter (wordRuinAfter K N o)).card : ℝ) / (2 : ℝ) ^ N

private theorem parityOddCount_cons_succ {N m : ℕ} (hm : m ≤ N) (b : Bool) (v : Fin N → Bool) :
    parityOddCount (m + 1) (Fin.cons b v) =
      (if b = true then 1 else 0) + parityOddCount m v := by
  induction m with
  | zero =>
    rw [parityOddCount_succ (Nat.succ_pos N), parityOddCount_zero, parityOddCount_zero]
    have h0 : (⟨0, Nat.succ_pos N⟩ : Fin (N + 1)) = 0 := rfl
    rw [h0, Fin.cons_zero]; omega
  | succ m ih =>
    rw [parityOddCount_succ (by omega) (Fin.cons b v), ih (by omega), parityOddCount_succ (by omega) v]
    have hs : (⟨m + 1, by omega⟩ : Fin (N + 1)) = (⟨m, by omega⟩ : Fin N).succ := rfl
    rw [hs, Fin.cons_succ]; omega

private theorem supermartingale_ge_one_of_ruin {u w : ℝ} (hu : 0 < u) (hw : 0 < w)
    (hu3 : 2 ≤ u ^ 3) (hw3 : 1 ≤ 5 * w ^ 3) {K o : ℕ} (hruin : 5 ^ o < 2 ^ K) :
    1 ≤ u ^ K * w ^ o := by
  have hpos : 0 < u ^ K * w ^ o := mul_pos (pow_pos hu K) (pow_pos hw o)
  have h5pos : (0 : ℝ) < (5 : ℝ) ^ o := by positivity
  have hltR : (5 : ℝ) ^ o < (2 : ℝ) ^ K := by exact_mod_cast hruin
  have hcube : (1 : ℝ) < (u ^ K * w ^ o) ^ 3 := by
    have heq : (u ^ K * w ^ o) ^ 3 = (u ^ 3) ^ K * (w ^ 3) ^ o := by ring
    have hw_div : (1 / 5 : ℝ) ≤ w ^ 3 := by linarith only [hw3]
    have hge : (2 : ℝ) ^ K * (1 / 5 : ℝ) ^ o ≤ (u ^ 3) ^ K * (w ^ 3) ^ o :=
      mul_le_mul (pow_le_pow_left₀ (by norm_num) hu3 K)
        (pow_le_pow_left₀ (by norm_num) hw_div o) (by positivity) (by positivity)
    have hdiv : (1 : ℝ) < (2 : ℝ) ^ K * (1 / 5 : ℝ) ^ o := by
      rw [one_div, inv_pow, ← div_eq_mul_inv, one_lt_div h5pos]; exact hltR
    linarith only [heq, hge, hdiv]
  by_contra hlt; push Not at hlt
  have hcb_lt : (u ^ K * w ^ o) ^ 3 < 1 := by
    have := pow_lt_pow_left₀ hlt hpos.le (by decide : 3 ≠ 0)
    simpa using this
  linarith only [hcube, hcb_lt]

/-- **Pure-Rational Finite-Horizon Optional-Stopping Supermartingale Theorem (`5x + 1`)**:
For ANY `u, w > 0` satisfying `u * (1 + w) ≤ 2`, `2 ≤ u ^ 3`, and `1 ≤ 5 * w ^ 3` (zero `Real.log`
or `Real.rpow` — instantiated below at pure rationals `u = 63 / 50`, `w = 117 / 200`!),
`M_t = u^t w^{o_t}` is a nonnegative supermartingale with `M_t ≥ 1` on `{5^{o_t} < 2^t}`, hence
`wordRuinProb K N o ≤ u ^ K * w ^ o` for ALL `K, N, o : ℕ`! -/
theorem wordRuinProb_le_supermartingale {u w : ℝ} (hu : 0 < u) (hw : 0 < w)
    (hsm : u * (1 + w) ≤ 2) (hu3 : 2 ≤ u ^ 3) (hw3 : 1 ≤ 5 * w ^ 3) (N K o : ℕ) :
    wordRuinProb K N o ≤ u ^ K * w ^ o := by
  induction N generalizing K o with
  | zero =>
    have hemp : (Finset.univ.filter (wordRuinAfter K 0 o)) = ∅ := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, wordRuinAfter]
      rintro ⟨m, h1, h0, _⟩; omega
    unfold wordRuinProb; rw [hemp, Finset.card_empty]; simp; positivity
  | succ N ih =>
    -- Split Fin (N + 1) → Bool by first bit b := v 0 ∈ {false, true}
    set S := Finset.univ.filter (wordRuinAfter K (N + 1) o)
    have hsplit : S.card =
        (S.filter fun v => v 0 = false).card + (S.filter fun v => v 0 = true).card := by
      have h := card_filter_add_card_filter_not_aux S (fun v : Fin (N + 1) → Bool => v 0 = false)
      rw [← h]; congr 1; congr 1; ext v; simp only [Finset.mem_filter]; cases v 0 <;> simp
    have hbranch : ∀ b : Bool,
        ((S.filter fun v => v 0 = b).card : ℝ) / (2 : ℝ) ^ N ≤
          u ^ (K + 1) * w ^ (o + if b = true then 1 else 0) := by
      intro b
      set ob := o + if b = true then 1 else 0
      by_cases hruin1 : 5 ^ ob < 2 ^ (K + 1)
      · have hle1 : ((S.filter fun v => v 0 = b).card : ℝ) / (2 : ℝ) ^ N ≤ 1 := by
          have hcard : (S.filter fun v => v 0 = b).card ≤ 2 ^ N := by
            have hinj : (S.filter fun v => v 0 = b).card ≤ (Finset.univ : Finset (Fin N → Bool)).card := by
              refine Finset.card_le_card_of_injOn Fin.tail (fun _ _ => Finset.mem_univ _) ?_
              intro v1 hv1 v2 hv2 htl
              have hb1 : v1 0 = b := (Finset.mem_filter.mp (Finset.mem_coe.mp hv1)).2
              have hb2 : v2 0 = b := (Finset.mem_filter.mp (Finset.mem_coe.mp hv2)).2
              rw [← Fin.cons_self_tail v1, ← Fin.cons_self_tail v2, hb1, hb2, htl]
            simpa using hinj
          exact (div_le_one (by positivity)).mpr (by exact_mod_cast hcard)
        exact le_trans hle1 (supermartingale_ge_one_of_ruin hu hw hu3 hw3 hruin1)
      · have hge1 : 2 ^ (K + 1) ≤ 5 ^ ob := by omega
        have hcard_eq : (S.filter fun v => v 0 = b).card =
            (Finset.univ.filter (wordRuinAfter (K + 1) N ob)).card := by
          refine Finset.card_bij (fun v _ => Fin.tail v) ?_ ?_ ?_
          · intro v hv
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
            rcases hv with ⟨⟨m, hm1, hmN, hlt⟩, hvb⟩
            obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
            have hv_cons : v = Fin.cons b (Fin.tail v) := by rw [← hvb]; exact (Fin.cons_self_tail v).symm
            rw [hv_cons, parityOddCount_cons_succ (by omega)] at hlt
            have hidx : o + ((if b = true then 1 else 0) + parityOddCount j (Fin.tail v)) =
                ob + parityOddCount j (Fin.tail v) := by dsimp only [ob]; omega
            rw [hidx] at hlt
            by_cases hj0 : j = 0
            · subst hj0
              rw [parityOddCount_zero, add_zero] at hlt
              have hlt' : 5 ^ ob < 2 ^ (K + 1) := hlt
              omega
            · refine ⟨j, by omega, by omega, ?_⟩
              rwa [show K + (j + 1) = (K + 1) + j by omega] at hlt
          · intro v1 hv1 v2 hv2 htl
            have hb1 : v1 0 = b := (Finset.mem_filter.mp hv1).2
            have hb2 : v2 0 = b := (Finset.mem_filter.mp hv2).2
            rw [← Fin.cons_self_tail v1, ← Fin.cons_self_tail v2, hb1, hb2, htl]
          · intro v' hv'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv'
            rcases hv' with ⟨j, hj1, hjN, hlt⟩
            refine ⟨Fin.cons b v', ?_, by ext i; simp⟩
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.cons_zero]
            refine ⟨⟨j + 1, by omega, by omega, ?_⟩, trivial⟩
            rw [parityOddCount_cons_succ (by omega),
              show o + ((if b = true then 1 else 0) + parityOddCount j v') =
                ob + parityOddCount j v' by dsimp only [ob]; omega,
              show K + (j + 1) = (K + 1) + j by omega]
            exact hlt
        rw [hcard_eq]
        exact ih (K + 1) ob
    have hF := hbranch false
    have hT := hbranch true
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hF
    simp only [↓reduceIte] at hT
    unfold wordRuinProb
    change (S.card : ℝ) / (2 : ℝ) ^ (N + 1) ≤ u ^ K * w ^ o
    rw [hsplit, Nat.cast_add, pow_succ', add_div, div_mul_eq_div_div_swap, div_mul_eq_div_div_swap]
    have havg : ((S.filter fun v => v 0 = false).card : ℝ) / (2 : ℝ) ^ N / 2 +
        ((S.filter fun v => v 0 = true).card : ℝ) / (2 : ℝ) ^ N / 2 ≤
        (u ^ (K + 1) * w ^ o + u ^ (K + 1) * w ^ (o + 1)) / 2 := by
      linarith only [hF, hT]
    have hstep : (u ^ (K + 1) * w ^ o + u ^ (K + 1) * w ^ (o + 1)) / 2 ≤ u ^ K * w ^ o := by
      have hfac : (u ^ (K + 1) * w ^ o + u ^ (K + 1) * w ^ (o + 1)) / 2 =
          (u * (1 + w) / 2) * (u ^ K * w ^ o) := by rw [pow_succ, pow_succ]; ring
      rw [hfac]
      have hratio : u * (1 + w) / 2 ≤ 1 := by linarith only [hsm]
      have hpos : 0 ≤ u ^ K * w ^ o := by positivity
      nlinarith only [hratio, hpos]
    exact le_trans havg hstep

private def catWord {K N : ℕ} (p : Fin K → Bool) (v : Fin N → Bool) : Fin (K + N) → Bool :=
  fun i => if h : i.1 < K then p ⟨i.1, h⟩ else v ⟨i.1 - K, by omega⟩

private theorem parityOddCount_catWord_le {K N j : ℕ} (hj : j ≤ K)
    (p : Fin K → Bool) (v : Fin N → Bool) :
    parityOddCount j (catWord p v) = parityOddCount j p := by
  induction j with
  | zero => simp [parityOddCount_zero]
  | succ j ih =>
    rw [parityOddCount_succ (by omega), parityOddCount_succ (by omega), ih (by omega)]
    unfold catWord
    simp [show j < K by omega]

private theorem parityOddCount_catWord_add {K N m : ℕ} (hm : m ≤ N)
    (p : Fin K → Bool) (v : Fin N → Bool) :
    parityOddCount (K + m) (catWord p v) = parityOddCount K p + parityOddCount m v := by
  induction m with
  | zero => simp [parityOddCount_zero, parityOddCount_catWord_le le_rfl]
  | succ m ih =>
    rw [show K + (m + 1) = (K + m) + 1 by omega,
      parityOddCount_succ (by omega), parityOddCount_succ (by omega), ih (by omega)]
    unfold catWord
    have hnot : ¬ K + m < K := by omega
    simp [hnot]; omega

private theorem catWord_injective {K N : ℕ} :
    Function.Injective (fun pv : (Fin K → Bool) × (Fin N → Bool) => catWord pv.1 pv.2) := by
  rintro ⟨p1, v1⟩ ⟨p2, v2⟩ h
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · have hi := congrFun h ⟨i.1, by omega⟩
    unfold catWord at hi; simpa [i.2] using hi
  · have hj := congrFun h ⟨K + j.1, by omega⟩
    unfold catWord at hj
    have hnot : ¬ K + j.1 < K := by omega
    simpa [hnot, Nat.add_sub_cancel_left] using hj

/-- **Exact Horizon-`K` Supermartingale Lower Bound on `genSurvProb 5`**:
For ANY horizon `K` and ANY supermartingale parameters `(u, w)` with `u * (1 + w) ≤ 2`,
`2 ≤ u ^ 3`, `1 ≤ 5 * w ^ 3`:
`∑_{o ≤ K} genSurvProbState 5 K o * max 0 (1 - u ^ K * w ^ o) ≤ genSurvProb 5`! -/
theorem genSurvProb_five_ge_supermartingale_sum {u w : ℝ} (hu : 0 < u) (hw : 0 < w)
    (hsm : u * (1 + w) ≤ 2) (hu3 : 2 ≤ u ^ 3) (hw3 : 1 ≤ 5 * w ^ 3) (K : ℕ) :
    ∑ o ∈ Finset.range (K + 1), genSurvProbState 5 K o * max 0 (1 - u ^ K * w ^ o) ≤
      genSurvProb 5 := by
  have hN : ∀ N : ℕ,
      ∑ o ∈ Finset.range (K + 1), genSurvProbState 5 K o * max 0 (1 - u ^ K * w ^ o) ≤
        genSurvProbTrunc 5 (K + N) := by
    intro N
    -- For each o ≤ K, let P_o = {p surviving at K with o_K(p) = o} and Q_o = {v : ¬ wordRuinAfter K N o v}
    let P : ℕ → Finset (Fin K → Bool) := fun o =>
      Finset.univ.filter fun p : Fin K → Bool => parityOddCount K p = o ∧ IsGenSurvWord 5 K p
    let Q : ℕ → Finset (Fin N → Bool) := fun o =>
      Finset.univ.filter fun v : Fin N → Bool => ¬ wordRuinAfter K N o v
    let B : ℕ → Finset (Fin (K + N) → Bool) := fun o =>
      (P o ×ˢ Q o).image fun pv => catWord pv.1 pv.2
    have hB_card : ∀ o : ℕ, (B o).card = (P o).card * (Q o).card := fun o => by
      dsimp only [B]
      rw [Finset.card_image_of_injective _ catWord_injective, Finset.card_product]
    have hB_disj : Set.PairwiseDisjoint (Finset.range (K + 1) : Set ℕ) B := by
      intro o1 _ o2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      rcases Finset.mem_image.mp hw1 with ⟨⟨p1, v1⟩, h1, rfl⟩
      rcases Finset.mem_image.mp hw2 with ⟨⟨p2, v2⟩, h2, heq⟩
      have hp : p1 = p2 := congrArg Prod.fst (catWord_injective heq.symm)
      have ho1 : parityOddCount K p1 = o1 := (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2.1
      have ho2 : parityOddCount K p2 = o2 := (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2.1
      exact hne (by rw [← ho1, ← ho2, hp])
    have hB_sub : (Finset.range (K + 1)).biUnion B ⊆
        Finset.univ.filter fun w : Fin (K + N) → Bool => IsGenSurvWord 5 (K + N) w := by
      intro w hw
      rcases Finset.mem_biUnion.mp hw with ⟨o, _, hBo⟩
      rcases Finset.mem_image.mp hBo with ⟨⟨p, v⟩, hpv, rfl⟩
      rcases Finset.mem_product.mp hpv with ⟨hp, hv⟩
      simp only [P, Q, Finset.mem_filter, Finset.mem_univ, true_and] at hp hv ⊢
      intro j hj1 hjKN
      by_cases hjK : j ≤ K
      · rw [parityOddCount_catWord_le hjK]; exact hp.2 j hj1 hjK
      · set m := j - K
        have hjm : j = K + m := by omega
        rw [hjm, parityOddCount_catWord_add (by omega), hp.1]
        by_contra hlt; push Not at hlt
        exact hv ⟨m, by omega, by omega, hlt⟩
    have hcard_le : ∑ o ∈ Finset.range (K + 1), (P o).card * (Q o).card ≤
        genSurvWordTotal 5 (K + N) := by
      calc ∑ o ∈ Finset.range (K + 1), (P o).card * (Q o).card
          = ∑ o ∈ Finset.range (K + 1), (B o).card := Finset.sum_congr rfl fun o _ => (hB_card o).symm
        _ = ((Finset.range (K + 1)).biUnion B).card := (Finset.card_biUnion hB_disj).symm
        _ ≤ genSurvWordTotal 5 (K + N) := Finset.card_le_card hB_sub
    have hQ_prob : ∀ o : ℕ, ((Q o).card : ℝ) / (2 : ℝ) ^ N = 1 - wordRuinProb K N o := by
      intro o
      have hpart := card_filter_add_card_filter_not_aux
        (Finset.univ : Finset (Fin N → Bool)) (wordRuinAfter K N o)
      have huniv : (Finset.univ : Finset (Fin N → Bool)).card = 2 ^ N := by simp
      rw [huniv] at hpart
      have hR : ((Finset.univ.filter (wordRuinAfter K N o)).card : ℝ) + ((Q o).card : ℝ) =
          (2 : ℝ) ^ N := by exact_mod_cast hpart
      unfold wordRuinProb
      have hpos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
      field_simp [hpos.ne']
      linarith only [hR]
    have hmax_le : ∀ o : ℕ, max 0 (1 - u ^ K * w ^ o) ≤ 1 - wordRuinProb K N o := by
      intro o
      have hruin := wordRuinProb_le_supermartingale hu hw hsm hu3 hw3 N K o
      have hle1 : wordRuinProb K N o ≤ 1 := by
        unfold wordRuinProb
        have hcard : (Finset.univ.filter (wordRuinAfter K N o)).card ≤ 2 ^ N := by
          calc (Finset.univ.filter (wordRuinAfter K N o)).card
              ≤ (Finset.univ : Finset (Fin N → Bool)).card := Finset.card_filter_le _ _
            _ = 2 ^ N := by simp
        exact (div_le_one (by positivity)).mpr (by exact_mod_cast hcard)
      exact max_le (by linarith only [hle1]) (by linarith only [hruin])
    have hposKN : (0 : ℝ) < (2 : ℝ) ^ (K + N) := by positivity
    calc ∑ o ∈ Finset.range (K + 1), genSurvProbState 5 K o * max 0 (1 - u ^ K * w ^ o)
        ≤ ∑ o ∈ Finset.range (K + 1), genSurvProbState 5 K o * (1 - wordRuinProb K N o) :=
          Finset.sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (hmax_le o)
            (by unfold genSurvProbState; positivity)
      _ = ∑ o ∈ Finset.range (K + 1),
            ((P o).card : ℝ) / (2 : ℝ) ^ K * (((Q o).card : ℝ) / (2 : ℝ) ^ N) := by
          refine Finset.sum_congr rfl fun o _ => by rw [hQ_prob o]; rfl
      _ = (∑ o ∈ Finset.range (K + 1), (((P o).card * (Q o).card : ℕ) : ℝ)) / (2 : ℝ) ^ (K + N) := by
          rw [pow_add, Finset.sum_div]
          refine Finset.sum_congr rfl fun o _ => by push_cast; ring
      _ ≤ (genSurvWordTotal 5 (K + N) : ℝ) / (2 : ℝ) ^ (K + N) :=
          div_le_div_of_nonneg_right (by rw [← Nat.cast_sum]; exact_mod_cast hcard_le) hposKN.le
      _ = genSurvProbTrunc 5 (K + N) := rfl
  have hlim : Tendsto (fun N : ℕ => genSurvProbTrunc 5 (K + N)) atTop (nhds (genSurvProb 5)) :=
    (tendsto_genSurvProbTrunc 5).comp (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩)
  exact ge_of_tendsto hlim (Eventually.of_forall hN)

/-- Pure-`ℕ` weighted lower-bound evaluator for the `(63/50, 117/200)` supermartingale across a list `xs`.
Divided by `a * 200 ^ xs.length`, equals `∑_{i < xs.length} xs[i] * max 0 (1 - (b/a) * (117/200)^i)`! -/
def martingaleWeightedSum : List ℕ → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | x :: xs, a, b =>
    200 ^ (xs.length + 1) * (x * (a - b)) + martingaleWeightedSum xs (200 * a) (117 * b)

private theorem nat_sub_div_eq_max {a b : ℕ} (ha : 0 < a) :
    ((a - b : ℕ) : ℝ) / (a : ℝ) = max 0 (1 - (b : ℝ) / (a : ℝ)) := by
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  by_cases hba : b ≤ a
  · rw [Nat.cast_sub hba, sub_div, div_self haR.ne']
    have hle : (b : ℝ) / (a : ℝ) ≤ 1 := (div_le_one haR).mpr (by exact_mod_cast hba)
    rw [max_eq_right (by linarith only [hle])]
  · have h0 : a - b = 0 := Nat.sub_eq_zero_of_le (by omega)
    rw [h0, Nat.cast_zero, zero_div]
    have hgt : 1 < (b : ℝ) / (a : ℝ) :=
      (one_lt_div haR).mpr (by exact_mod_cast (show a < b by omega))
    rw [max_eq_left (by linarith only [hgt])]

theorem martingaleWeightedSum_div_eq (xs : List ℕ) {a b : ℕ} (ha : 0 < a) :
    (martingaleWeightedSum xs a b : ℝ) / ((a : ℝ) * (200 : ℝ) ^ xs.length) =
      ∑ i ∈ Finset.range xs.length,
        (xs.getD i 0 : ℝ) * max 0 (1 - ((b : ℝ) / (a : ℝ)) * ((117 : ℝ) / 200) ^ i) := by
  induction xs generalizing a b with
  | nil => simp [martingaleWeightedSum]
  | cons x xs ih =>
    have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
    have h200a : 0 < 200 * a := by omega
    simp only [martingaleWeightedSum, List.length_cons, Nat.cast_add, add_div]
    have hhead : ((200 ^ (xs.length + 1) * (x * (a - b)) : ℕ) : ℝ) /
        ((a : ℝ) * (200 : ℝ) ^ (xs.length + 1)) =
        (x : ℝ) * max 0 (1 - (b : ℝ) / (a : ℝ)) := by
      rw [← nat_sub_div_eq_max ha]
      push_cast
      have hpow_ne : (200 : ℝ) ^ (xs.length + 1) ≠ 0 := by positivity
      field_simp [haR.ne', hpow_ne]
    have htail : (martingaleWeightedSum xs (200 * a) (117 * b) : ℝ) /
        ((a : ℝ) * (200 : ℝ) ^ (xs.length + 1)) =
        ∑ i ∈ Finset.range xs.length,
          (xs.getD i 0 : ℝ) * max 0 (1 - ((b : ℝ) / (a : ℝ)) * ((117 : ℝ) / 200) ^ (i + 1)) := by
      have hden : (a : ℝ) * (200 : ℝ) ^ (xs.length + 1) =
          ((200 * a : ℕ) : ℝ) * (200 : ℝ) ^ xs.length := by
        rw [pow_succ']; push_cast; ring
      rw [hden, ih h200a]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 2
      have hratio : ((117 * b : ℕ) : ℝ) / ((200 * a : ℕ) : ℝ) * ((117 : ℝ) / 200) ^ i =
          ((b : ℝ) / (a : ℝ)) * ((117 : ℝ) / 200) ^ (i + 1) := by
        rw [pow_succ']; push_cast; field_simp [haR.ne']
      rw [hratio]
    rw [hhead, htail, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one]
    ring

/-- Single pure-kernel `K = 110` (`W = 24`) Band-DP certification for `5x + 1` (`110 = 64+32+8+4+2`). -/
def band5_110 : BandSt :=
  runBandPow 5 24 1
    (runBandPow 5 24 2
      (runBandPow 5 24 3
        (runBandPow 5 24 5
          (runBandPow 5 24 6 initBand))))

theorem band5_110_certified_bounds :
    100 * (sumList (band_hi band5_110) + band_ov band5_110) < 18 * bandScale ∧
    band_oMin band5_110 = 48 ∧
    174 * (bandScale * ((50 ^ 110 * 200 ^ 48) * 200 ^ (band_lo band5_110).length)) <
      1000 * martingaleWeightedSum (band_lo band5_110) (50 ^ 110 * 200 ^ 48) (63 ^ 110 * 117 ^ 48) := by
  have h : (100 * (sumList (band_hi band5_110) + band_ov band5_110) < 18 * bandScale &&
      band_oMin band5_110 == 48 &&
      174 * (bandScale * ((50 ^ 110 * 200 ^ 48) * 200 ^ (band_lo band5_110).length)) <
        1000 * martingaleWeightedSum (band_lo band5_110) (50 ^ 110 * 200 ^ 48) (63 ^ 110 * 117 ^ 48)) =
      true := by decide
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- Helper extracting `genSurvProbTrunc a (band_step st) ≤ (sumList (band_hi st) + band_ov st) / bandScale`
from `BandInv a st` without unfolding `st`! -/
theorem genSurvProbTrunc_le_band_hi_add_ov {a : ℕ} {st : BandSt} (hinv : BandInv a st) :
    genSurvProbTrunc a (band_step st) ≤
      ((sumList (band_hi st) + band_ov st : ℕ) : ℝ) / (bandScale : ℝ) := by
  rcases hinv.hhi with ⟨rem, _, hhi, hrem_sum⟩
  rw [genSurvProbTrunc_eq_sum]
  calc ∑ o ∈ Finset.range (band_step st + 1), genSurvProbState a (band_step st) o
      ≤ ∑ o ∈ Finset.range (band_step st + 1),
          ((if band_oMin st ≤ o then ((band_hi st).getD (o - band_oMin st) 0 : ℝ) / (bandScale : ℝ) else 0) +
            rem o) := Finset.sum_le_sum fun o _ => hhi o
    _ = (∑ o ∈ Finset.range (band_step st + 1),
          if band_oMin st ≤ o then ((band_hi st).getD (o - band_oMin st) 0 : ℝ) / (bandScale : ℝ) else 0) +
        ∑ o ∈ Finset.range (band_step st + 1), rem o := Finset.sum_add_distrib
    _ ≤ (sumList (band_hi st) : ℝ) / (bandScale : ℝ) + (band_ov st : ℝ) / (bandScale : ℝ) := by
        have h1 : ∑ o ∈ Finset.range (band_step st + 1),
            (if band_oMin st ≤ o then ((band_hi st).getD (o - band_oMin st) 0 : ℝ) / (bandScale : ℝ) else 0) ≤
            (sumList (band_hi st) : ℝ) / (bandScale : ℝ) := by
          rw [sumList_eq_sum_range, Nat.cast_sum, Finset.sum_div, ← Finset.sum_filter]
          have hzero : ∑ o ∈ (Finset.range (band_step st + 1)).filter (fun o => band_oMin st ≤ o),
              ((band_hi st).getD (o - band_oMin st) 0 : ℝ) / (bandScale : ℝ) =
              ∑ o ∈ (Finset.range (band_step st + 1)).filter
                  (fun o => band_oMin st ≤ o ∧ o - band_oMin st < (band_hi st).length),
                ((band_hi st).getD (o - band_oMin st) 0 : ℝ) / (bandScale : ℝ) := by
            symm
            refine Finset.sum_subset (fun o ho => by
              simp only [Finset.mem_filter] at ho ⊢; exact ⟨ho.1, ho.2.1⟩) fun o ho hnot => ?_
            simp only [Finset.mem_filter] at ho hnot
            have hge : (band_hi st).length ≤ o - band_oMin st := by
              by_contra hlt; push Not at hlt; exact hnot ⟨ho.1, ho.2, hlt⟩
            rw [List.getD_eq_default _ _ hge]; simp
          rw [hzero]
          have himg : ∑ o ∈ (Finset.range (band_step st + 1)).filter
                (fun o => band_oMin st ≤ o ∧ o - band_oMin st < (band_hi st).length),
              ((band_hi st).getD (o - band_oMin st) 0 : ℝ) / (bandScale : ℝ) =
              ∑ i ∈ ((Finset.range (band_step st + 1)).filter
                  (fun o => band_oMin st ≤ o ∧ o - band_oMin st < (band_hi st).length)).image
                (fun o => o - band_oMin st), ((band_hi st).getD i 0 : ℝ) / (bandScale : ℝ) := by
            rw [Finset.sum_image]
            intro o1 h1 o2 h2 h
            dsimp only at h
            simp only [Finset.mem_coe, Finset.mem_filter] at h1 h2; omega
          rw [himg]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => by positivity
          intro i hi; rcases Finset.mem_image.mp hi with ⟨o, ho, rfl⟩
          exact Finset.mem_range.mpr (Finset.mem_filter.mp ho).2.2
        linarith only [h1, hrem_sum]
    _ = ((sumList (band_hi st) + band_ov st : ℕ) : ℝ) / (bandScale : ℝ) := by push_cast; rw [add_div]

/-- **Sharp Certified Survival Bracket for `5x + 1` (`17 / 100 < 174 / 1000 < p_∞(5) < 18 / 100`, `[CA3]/[CG2]`)**:
Combines the `K = 110` pure-kernel Band-DP with the pure-rational optional-stopping supermartingale
`M_t = (63 / 50)^t * (117 / 200)^{o_t}` (zero `Real.log`, zero `Real.rpow`!) and the exact
Golden-Ratio Fuss–Catalan upper bound `genSurvProb 5 ≤ (3 - √5) / 2`! -/
theorem five_survProb_bracket :
    (17 / 100 : ℝ) < genSurvProb 5 ∧
    (174 / 1000 : ℝ) < genSurvProb 5 ∧
    genSurvProb 5 < (18 / 100 : ℝ) ∧
    genSurvProb 5 ≤ (3 - Real.sqrt 5) / 2 := by
  have hinv : BandInv 5 band5_110 := by
    unfold band5_110
    exact bandInv_runBandPow (a := 5) (W := 24) (by norm_num) 1
      (bandInv_runBandPow (a := 5) (W := 24) (by norm_num) 2
        (bandInv_runBandPow (a := 5) (W := 24) (by norm_num) 3
          (bandInv_runBandPow (a := 5) (W := 24) (by norm_num) 5
            (bandInv_runBandPow (a := 5) (W := 24) (by norm_num) 6 (bandInv_init 5)))))
  have hst : band_step band5_110 = 110 := by
    unfold band5_110
    rw [band_step_runBandPow, band_step_runBandPow, band_step_runBandPow,
      band_step_runBandPow, band_step_runBandPow]
    dsimp only [band_step, initBand]; norm_num
  have hker := band5_110_certified_bounds
  have hBpos : (0 : ℝ) < (bandScale : ℝ) := by unfold bandScale; norm_num
  -- Upper bound: genSurvProb 5 ≤ genSurvProbTrunc 5 110 < 18 / 100
  have hhi : genSurvProb 5 < (18 / 100 : ℝ) := by
    have htr := genSurvProbTrunc_le_band_hi_add_ov hinv
    rw [hst] at htr
    have hker1 : (100 : ℝ) * ((sumList (band_hi band5_110) + band_ov band5_110 : ℕ) : ℝ) <
        18 * (bandScale : ℝ) := by exact_mod_cast hker.1
    have hlt : ((sumList (band_hi band5_110) + band_ov band5_110 : ℕ) : ℝ) / (bandScale : ℝ) <
        (18 / 100 : ℝ) := by
      rw [div_lt_div_iff₀ hBpos (by norm_num)]; linarith only [hker1]
    exact lt_of_le_of_lt (le_trans (genSurvProb_le_trunc 5 110) htr) hlt
  -- Lower bound: 174 / 1000 < ∑_{i < len} (lo[i]/B) * max 0 (1 - u^110 * w^(48+i)) ≤ genSurvProb 5
  have hlo174 : (174 / 1000 : ℝ) < genSurvProb 5 := by
    set u : ℝ := 63 / 50
    set w : ℝ := 117 / 200
    have hsm_sum := genSurvProb_five_ge_supermartingale_sum (u := u) (w := w)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 110
    set a0 : ℕ := 50 ^ 110 * 200 ^ 48
    set b0 : ℕ := 63 ^ 110 * 117 ^ 48
    have ha0 : 0 < a0 := by positivity
    have hratio : (b0 : ℝ) / (a0 : ℝ) = u ^ 110 * w ^ 48 := by
      dsimp only [a0, b0, u, w]; push_cast; rw [div_pow, div_pow]; ring
    have hlo_inv : ∀ i : ℕ, ((band_lo band5_110).getD i 0 : ℝ) / (bandScale : ℝ) ≤
        genSurvProbState 5 110 (48 + i) := by
      intro i
      have h := hinv.hlo i
      rwa [hst, hker.2.1] at h
    have hzero_gt : ∀ i : ℕ, 110 < 48 + i → (band_lo band5_110).getD i 0 = 0 := by
      intro i hgt
      have hle := hlo_inv i
      have hp0 : genSurvProbState 5 110 (48 + i) = 0 := by
        unfold genSurvProbState; rw [genSurvWordCount_eq_zero_of_gt 5 110 _ hgt]; simp
      rw [hp0] at hle
      have hle0 : ((band_lo band5_110).getD i 0 : ℝ) ≤ 0 := by
        have := (div_le_iff₀ hBpos).mp hle; linarith only [this]
      by_contra hne
      have h1 : (1 : ℝ) ≤ ((band_lo band5_110).getD i 0 : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
      linarith only [hle0, h1]
    have hwt := martingaleWeightedSum_div_eq (band_lo band5_110) (a := a0) (b := b0) ha0
    have hden_pos : (0 : ℝ) < (bandScale : ℝ) * ((a0 : ℝ) * (200 : ℝ) ^ (band_lo band5_110).length) := by
      positivity
    have hker3 : (174 : ℝ) * ((bandScale : ℝ) * ((a0 : ℝ) * (200 : ℝ) ^ (band_lo band5_110).length)) <
        1000 * (martingaleWeightedSum (band_lo band5_110) a0 b0 : ℝ) := by
      exact_mod_cast hker.2.2
    have hlb_lt : (174 / 1000 : ℝ) <
        (martingaleWeightedSum (band_lo band5_110) a0 b0 : ℝ) /
          ((bandScale : ℝ) * ((a0 : ℝ) * (200 : ℝ) ^ (band_lo band5_110).length)) := by
      rw [div_lt_div_iff₀ (by norm_num) hden_pos]; linarith only [hker3]
    have hsum_eq : (martingaleWeightedSum (band_lo band5_110) a0 b0 : ℝ) /
          ((bandScale : ℝ) * ((a0 : ℝ) * (200 : ℝ) ^ (band_lo band5_110).length)) =
        ∑ i ∈ Finset.range (band_lo band5_110).length,
          (((band_lo band5_110).getD i 0 : ℝ) / (bandScale : ℝ)) *
            max 0 (1 - u ^ 110 * w ^ (48 + i)) := by
      rw [div_mul_eq_div_div_swap, hwt, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hratio, mul_assoc, ← pow_add, mul_div_assoc, div_eq_mul_inv, div_eq_mul_inv]; ring
    have hfilt_eq : ∑ i ∈ Finset.range (band_lo band5_110).length,
          (((band_lo band5_110).getD i 0 : ℝ) / (bandScale : ℝ)) *
            max 0 (1 - u ^ 110 * w ^ (48 + i)) =
        ∑ i ∈ (Finset.range (band_lo band5_110).length).filter (fun i => 48 + i < 111),
          (((band_lo band5_110).getD i 0 : ℝ) / (bandScale : ℝ)) *
            max 0 (1 - u ^ 110 * w ^ (48 + i)) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hnot => ?_
      simp only [Finset.mem_filter] at hnot
      have hgt : 110 < 48 + i := by
        have : ¬ 48 + i < 111 := fun hlt => hnot ⟨hi, hlt⟩; omega
      rw [hzero_gt i hgt]; simp
    have hsum_le : ∑ i ∈ (Finset.range (band_lo band5_110).length).filter (fun i => 48 + i < 111),
          (((band_lo band5_110).getD i 0 : ℝ) / (bandScale : ℝ)) *
            max 0 (1 - u ^ 110 * w ^ (48 + i)) ≤
        ∑ o ∈ Finset.range 111, genSurvProbState 5 110 o * max 0 (1 - u ^ 110 * w ^ o) := by
      calc ∑ i ∈ (Finset.range (band_lo band5_110).length).filter (fun i => 48 + i < 111),
              (((band_lo band5_110).getD i 0 : ℝ) / (bandScale : ℝ)) *
                max 0 (1 - u ^ 110 * w ^ (48 + i))
          ≤ ∑ i ∈ (Finset.range (band_lo band5_110).length).filter (fun i => 48 + i < 111),
              genSurvProbState 5 110 (48 + i) * max 0 (1 - u ^ 110 * w ^ (48 + i)) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hlo_inv i) (le_max_left _ _)
        _ = ∑ o ∈ ((Finset.range (band_lo band5_110).length).filter (fun i => 48 + i < 111)).image
                (fun i => 48 + i),
              genSurvProbState 5 110 o * max 0 (1 - u ^ 110 * w ^ o) := by
            rw [Finset.sum_image]; intro i1 _ i2 _ h; dsimp only at h; omega
        _ ≤ ∑ o ∈ Finset.range 111, genSurvProbState 5 110 o * max 0 (1 - u ^ 110 * w ^ o) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun o _ _ =>
              mul_nonneg (by unfold genSurvProbState; positivity) (le_max_left _ _)
            intro o ho; rcases Finset.mem_image.mp ho with ⟨i, hi, rfl⟩
            exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    calc (174 / 1000 : ℝ)
        < (martingaleWeightedSum (band_lo band5_110) a0 b0 : ℝ) /
            ((bandScale : ℝ) * ((a0 : ℝ) * (200 : ℝ) ^ (band_lo band5_110).length)) := hlb_lt
      _ = ∑ i ∈ Finset.range (band_lo band5_110).length,
            (((band_lo band5_110).getD i 0 : ℝ) / (bandScale : ℝ)) *
              max 0 (1 - u ^ 110 * w ^ (48 + i)) := hsum_eq
      _ = ∑ i ∈ (Finset.range (band_lo band5_110).length).filter (fun i => 48 + i < 111),
            (((band_lo band5_110).getD i 0 : ℝ) / (bandScale : ℝ)) *
              max 0 (1 - u ^ 110 * w ^ (48 + i)) := hfilt_eq
      _ ≤ ∑ o ∈ Finset.range 111, genSurvProbState 5 110 o * max 0 (1 - u ^ 110 * w ^ o) := hsum_le
      _ ≤ genSurvProb 5 := hsm_sum
  have hgolden : genSurvProb 5 ≤ (3 - Real.sqrt 5) / 2 := by
    rw [← ballotSurvProb_three.2.1]
    exact genSurvProb_le_ballotSurvProb (a := 5) (d := 3) (by norm_num)
  exact ⟨by linarith only [hlo174], hlo174, hhi, hgolden⟩

end SupercriticalFussCatalanSurvival

/-!
===============================================================================
PART 5: MASTER CAPSTONE THEOREM
===============================================================================
-/

section MasterCapstone

/-- **Master Capstone (`two_adic_stopping_time_volkenborn_and_parity_bias_master`)**:
Unites all four unconditional pillars of `2`-adic stopping-time Volkenborn analysis, critical `F_2`
non-`C^1` obstruction, tight pure-kernel `3x + 1` stopping-time moments & parity bias, and
supercritical Fuss–Catalan survival probability into a single standalone theorem:
1. **Universal Supercritical `ax + 1` Volkenborn & `C^1(ℤ_2)` Theorem**: For EVERY `a : ℕ` and
   EVERY `q ∈ ℚ_[2]` with `‖q‖ ≤ 1 / 4`, `F_q^{(a)} ∈ C^1(ℤ_2)` with strict derivative `0` everywhere
   and unconditional Volkenborn integral `I_q^{(a)}` satisfying `W_n → I_q^{(a)}`,
   `‖V_n(F_q^{(a)}) - W_n(F_q^{(a)})‖ ≤ (1 / 2)^{n + 2}`, and `‖I_q^{(a)}‖ ≤ ‖q / 2‖`, plus
   simultaneous `ℝ` & `ℚ_2` convergence at `q = 4 / 5` and certified `5x + 1` counts `C_1^{(5)}..C_{12}^{(5)}`.
2. **Sharp Critical `F_2` (`q = 2`) Non-`C^1` Obstruction & Universal `mod 2` Law**: `F_2^{(a)}`
   is `1 / 2`-Lipschitz yet `F_2^{(3)}` fails pointwise differentiability at `beattyPoint` and
   `¬ IsC1OnZ2 (stopPowFunc 3 2)`; for ALL odd `a ≥ 3`, `‖ΔV_n(F_2^{(a)}) - C_{n+1}^{(a)}‖ ≤ 1 / 2`,
   with 11 certified odd `C_n^{(3)}` witnesses giving `‖ΔV‖ = 1` and conditional non-integrability
   under `C_n odd i.o.`.
3. **Pure-`ℕ` Band-DP Moments & Exact Stopping-Time Parity Bias (`3x + 1`)**:
   `349265/100000 < terrasMoment 1 < 349268/100000`, `5421/100 < terrasMoment 2 < 5424/100`,
   `4201/100 < terrasVar < 4204/100`, and `3/5 < 615/1000 < terrasOddProb < 619/1000 < 5/8`
   with `terrasOddProb + terrasEvenProb = 1`.
4. **Supercritical Fuss–Catalan Survival Dichotomy & Sharp `p_∞(5)` Bracket**:
   `ballotStopProb 3 = (√5 - 1) / 2` (ruin `φ⁻¹`), `ballotSurvProb 3 = (3 - √5) / 2` (survival `φ⁻² < 1/2`),
   `ballotSurvProb d ↑ 1/2`, universal sandwiches `ballotSurvProb d ≤ genSurvProb a` (`2^d ≤ a`) and
   `genSurvProb a ≤ ballotSurvProb d` (`a ≤ 2^d`), and `17/100 < 174/1000 < genSurvProb 5 < 18/100`! -/
theorem two_adic_stopping_time_volkenborn_and_parity_bias_master :
    -- (1) Universal Supercritical ax+1 Volkenborn & C^1(Z_2), q = 4/5 Bridge, & 5x+1 Counts
    ((∀ a : ℕ, ∀ q : ℚ_[2], ‖q‖ ≤ (1 / 4 : ℝ) →
        IsC1OnZ2 (stopPowFunc a q) ∧
        (∃ I : ℚ_[2],
          HasVolkenbornIntegral (stopPowFunc a q) I ∧
          Tendsto (volkCylPrefixSum a q) atTop (nhds I) ∧
          ‖I‖ ≤ ‖q / 2‖)) ∧
      (∀ a : ℕ,
        (∃ I_p : ℚ_[2], HasVolkenbornIntegral (stopPowFunc a ((4 : ℚ_[2]) / 5)) I_p ∧
          Tendsto (volkCylPrefixSum a ((4 : ℚ_[2]) / 5)) atTop (nhds I_p) ∧
          ‖I_p‖ ≤ (1 / 2 : ℝ)) ∧
        (∃ I_r : ℝ, Tendsto (realCylPrefixSum a ((4 : ℝ) / 5)) atTop (nhds I_r) ∧
          0 ≤ I_r ∧ I_r ≤ (1 : ℝ))) ∧
      (genStopCount 5 1 = 1 ∧ genStopCount 5 3 = 1 ∧ genStopCount 5 5 = 2 ∧
       genStopCount 5 7 = 5 ∧ genStopCount 5 10 = 14 ∧ genStopCount 5 12 = 56 ∧
       ∀ n : ℕ, ‖volkSum (stopPowFunc 5 4) n - volkCylPrefixSum 5 4 n‖ ≤ (1 / 2 : ℝ) ^ (n + 2))) ∧
    -- (2) Sharp Critical F_2 Non-C^1 Obstruction, Universal mod 2 Law, & 11 Odd Witnesses
    ((∀ a : ℕ, ∀ x y : ℤ_[2], ‖stopPowFunc a 2 x - stopPowFunc a 2 y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖) ∧
      (¬ ∃ L : ℚ_[2], HasDerivAtZ2 (stopPowFunc 3 2) beattyPoint L) ∧
      (¬ IsC1OnZ2 (stopPowFunc 3 2)) ∧
      (∀ a : ℕ, 3 ≤ a → a % 2 = 1 → ∀ n : ℕ,
        ‖(volkSum (stopPowFunc a 2) (n + 1) - volkSum (stopPowFunc a 2) n) -
          (genStopCount a (n + 1) : ℚ_[2])‖ ≤ (1 / 2 : ℝ)) ∧
      (∀ k ∈ ({1, 2, 4, 7, 8, 13, 15, 18, 21, 23, 24} : Finset ℕ),
        ‖volkSum (stopPowFunc 3 2) k - volkSum (stopPowFunc 3 2) (k - 1)‖ = 1) ∧
      (∀ a : ℕ, 3 ≤ a → a % 2 = 1 →
        (∀ N : ℕ, ∃ n ≥ N, Odd (genStopCount a (n + 1))) →
        ¬ ∃ I : ℚ_[2], HasVolkenbornIntegral (stopPowFunc a 2) I)) ∧
    -- (3) Tight Pure-Kernel 3x+1 Stopping-Time Moments & Exact Parity Bias
    (((349265 : ℝ) / 100000 < terrasMoment 1 ∧ terrasMoment 1 < (349268 : ℝ) / 100000) ∧
      ((5421 : ℝ) / 100 < terrasMoment 2 ∧ terrasMoment 2 < (5424 : ℝ) / 100) ∧
      ((4201 : ℝ) / 100 < terrasVar ∧ terrasVar < (4204 : ℝ) / 100) ∧
      ((3 : ℝ) / 5 < terrasOddProb ∧ terrasOddProb < (5 : ℝ) / 8) ∧
      ((615 : ℝ) / 1000 < terrasOddProb ∧ terrasOddProb < (619 : ℝ) / 1000) ∧
      terrasOddProb + terrasEvenProb = 1) ∧
    -- (4) Supercritical Fuss–Catalan Survival Dichotomy & Certified p_∞(5) ∈ (17/100, 18/100)
    ((ballotStopProb 3 = (Real.sqrt 5 - 1) / 2 ∧
      ballotSurvProb 3 = (3 - Real.sqrt 5) / 2 ∧
      ballotSurvProb 3 < (1 / 2 : ℝ)) ∧
      (∀ d : ℕ, 2 ≤ d → ballotSurvProb d < ballotSurvProb (d + 1)) ∧
      Tendsto ballotSurvProb atTop (nhds (1 / 2 : ℝ)) ∧
      (∀ a d : ℕ, a ≤ 2 ^ d → genSurvProb a ≤ ballotSurvProb d) ∧
      (∀ a d : ℕ, 2 ^ d ≤ a → ballotSurvProb d ≤ genSurvProb a) ∧
      ((17 / 100 : ℝ) < genSurvProb 5 ∧ genSurvProb 5 < (18 / 100 : ℝ) ∧
        genSurvProb 5 ≤ (3 - Real.sqrt 5) / 2)) := by
  have h5c := certified_five_cyl_counts_and_volkenborn_congruence
  have hmom := terras_moments_tight_brackets
  have hpar := terrasOddProb_certified_bias
  have hbal3 := ballotSurvProb_three
  have hbalM := ballotSurvProb_strictMono_and_tendsto_half
  have h5s := five_survProb_bracket
  refine ⟨⟨fun a q hq => by
        obtain ⟨I, h1, h2, h3, _⟩ := hasVolkenbornIntegral_stopPowFunc a hq
        exact ⟨stopPowFunc_isC1OnZ2 a hq, I, h2, h1, h3⟩,
      fun a => by
        obtain ⟨_, ⟨I_p, h1, h2, h3, _⟩, ⟨I_r, h4, h5, h6⟩⟩ :=
          stopPowFunc_four_fifths_real_and_padic_bridge a
        exact ⟨⟨I_p, h2, h1, h3⟩, ⟨I_r, h6, h4, h5⟩⟩,
      ⟨h5c.1.1, h5c.1.2.2.1, h5c.1.2.2.2.2.1, h5c.1.2.2.2.2.2.2.1,
       h5c.1.2.2.2.2.2.2.2.2.2.1, h5c.1.2.2.2.2.2.2.2.2.2.2.2, h5c.2⟩⟩,
    ⟨fun a x y => stopPowFunc_two_lipschitz a x y,
      fun ⟨L, hL⟩ => stopPowFunc_three_two_not_derivAt_beatty L hL,
      stopPowFunc_three_two_not_C1.1,
      fun a ha3 ha_odd n => volkSum_F2_succ_sub_mod_two ha3 ha_odd n,
      certified_odd_genStopCount_three_witnesses.2,
      fun a ha3 ha_odd hio => not_hasVolkenbornIntegral_F2_of_odd_io ha3 ha_odd hio⟩,
    ⟨hmom.1, hmom.2.1, hmom.2.2, hpar.1, hpar.2.1, terrasOddProb_add_evenProb⟩,
    ⟨⟨hbal3.1, hbal3.2.1, hbal3.2.2.2.2.1⟩, hbalM.1, hbalM.2.2,
      fun _ _ h => genSurvProb_le_ballotSurvProb h,
      fun _ _ h => ballotSurvProb_le_genSurvProb h,
      ⟨h5s.1, h5s.2.2.1, h5s.2.2.2⟩⟩⟩

end MasterCapstone

end TwoAdicStoppingTimeVolkenbornAndParityBias

end
