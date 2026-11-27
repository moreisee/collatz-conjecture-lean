module

public import Collatz.Basic
public import Collatz.CollatzCLT
public import Collatz.CollatzMultiBlockTV
public import Collatz.CollatzLocalCLT
public import Collatz.TaoQuantNaturalDensity
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Nat.Choose.Sum

open Classical

@[expose] public section

/-!
# Quantitative Berry–Esseen `O(1/√(log X))` and 1-Term Edgeworth `O(1/log X)` Skewness Expansions Across All Three Collatz Maps (`4.82×` Past Terras)

This module proves unconditional quantitative Berry–Esseen theorems (`O(1 / √(log X))` with exact
closed-form leading lattice-jump constants), quadratic `O(1 / log X)` 1-term Edgeworth +
lattice-sawtooth expansions, `Θ(1 / √(log X))` sharpness lower bounds, and three-way skewness
tail-asymmetry across all three Collatz dynamics up to `4.82×` past Terras's barrier:
1. **Compressed Collatz `T^k`** (`0 < c < 2 / log(4/3)`): `Bin(k, 1/2)`, skewness `γ_3(T) = 0`,
   excess kurtosis `κ_4(T) = -2`, sharp Berry–Esseen constant `1 / √(2 π) < 2/5`.
2. **Syracuse `S^k`** (`0 < c < 1 / log(4/3)`): `NegBin(k, 1/2)`, skewness `γ_3(S) = +3 / √2`,
   excess kurtosis `κ_4(S) = +13/2`, sharp Berry–Esseen constant `1 / (2 √π) < 3/10`.
3. **Standard Collatz `C^k`** (`0 < c < 3 / log(4/3)`): 2-state Golden-Mean Markov chain,
   skewness `γ_3(C) = -√(3/2)`, excess kurtosis `κ_4(C) = -1/2`, sharp Berry–Esseen constant
   `5 / (2 √(3 π)) < 5/6` at `μ = k/3 + 1/9` and `√(3 / π) < 1` at `μ = k/3`.

Everything is proved purely via Stirling's formula, elementary 1-step midpoint Euler–Maclaurin
summation, and multi-block TV coupling (pure finite sums and 1D calculus, zero infinite series).
-/

/-!
## §1. Exact Algebraic Cumulants, Skewness `γ_3`, Excess Kurtosis `κ_4`, and Three-Way Trichotomy
-/

section AlgebraicCumulantsAndTrichotomy

/-- Exact `Bin(k, 1/2)` PMF for compressed Collatz odd-step counts. -/
noncomputable def compOddPMF (k m : ℕ) : ℝ :=
  ((Nat.choose k m : ℕ) : ℝ) / (2 : ℝ) ^ k

/-- Exact `Bin(k, 1/2)` discrete CDF `ℙ(Bin(k, 1/2) ≤ m)`. -/
noncomputable def compOddCDF (k m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), compOddPMF k j

/-- Exact Standard `C^k` discrete CDF `ℙ(stdOddCount k ≤ m)` on uniform `n mod 2^k`. -/
noncomputable def stdOddCDF (k m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), stdOddPMF k j

/-- Per-step cumulant generating function of compressed Collatz `T` (`Bern(1/2)`):
`K_T(t) = log((1 + e^t) / 2)`. -/
noncomputable def compCGF (t : ℝ) : ℝ :=
  Real.log ((1 + Real.exp t) / 2)

/-- Per-step cumulant generating function of Syracuse `S` (`Geom(1/2)` on `{1, 2, ...}`):
`K_S(t) = t - log(2 - e^t)` (valid for `t < log 2`). -/
noncomputable def syrCGF (t : ℝ) : ℝ :=
  t - Real.log (2 - Real.exp t)

/-- Per-step cumulant generating function of standard Collatz `C` (Golden-Mean Perron eigenvalue
`λ_+(t) = (1 + √(1 + 8 e^t)) / 4`): `K_C(t) = log((1 + √(1 + 8 e^t)) / 4)`. -/
noncomputable def stdCGF (t : ℝ) : ℝ :=
  Real.log ((1 + Real.sqrt (1 + 8 * Real.exp t)) / 4)

/-- Exact standardized skewness of compressed Collatz `T^k`: `γ_3(T) = 0`. -/
def compSkewness : ℝ := 0

/-- Exact excess kurtosis of compressed Collatz `T^k`: `κ_4(T) = -2`. -/
def compExcessKurtosis : ℝ := -2

/-- Exact standardized skewness of Syracuse `S^k`: `γ_3(S) = +3 / √2`. -/
noncomputable def syrSkewness : ℝ := 3 / Real.sqrt 2

/-- Exact excess kurtosis of Syracuse `S^k`: `κ_4(S) = +13 / 2`. -/
noncomputable def syrExcessKurtosis : ℝ := 13 / 2

/-- Exact standardized skewness of standard Collatz `C^k`: `γ_3(C) = -√(3 / 2)`. -/
noncomputable def stdSkewness : ℝ := -Real.sqrt (3 / 2)

/-- Exact excess kurtosis of standard Collatz `C^k`: `κ_4(C) = -1 / 2`. -/
noncomputable def stdExcessKurtosis : ℝ := -(1 / 2 : ℝ)

theorem compOddPMF_nonneg (k m : ℕ) : 0 ≤ compOddPMF k m := by
  unfold compOddPMF; positivity

theorem compOddPMF_sum_eq_one (k : ℕ) :
    ∑ m ∈ Finset.range (k + 1), compOddPMF k m = 1 := by
  unfold compOddPMF
  rw [← Finset.sum_div, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
  exact div_self (by positivity)

theorem compOddPMF_symm {k m : ℕ} (hm : m ≤ k) :
    compOddPMF k (k - m) = compOddPMF k m := by
  unfold compOddPMF
  rw [Nat.choose_symm hm]

/-- Helper: exact falling-factorial binomial moments `∑_{m=0}^k m*(m-1)*...*(m-r+1) * C(k, m) / 2^k = k*(k-1)*...*(k-r+1) / 2^r`
for `r = 1, 2, 3, 4`. -/
private lemma compOddPMF_falling_moments_be (k : ℕ) :
    (∑ m ∈ Finset.range (k + 1), (m : ℝ) * compOddPMF k m = (k : ℝ) / 2) ∧
    (∑ m ∈ Finset.range (k + 1), (m : ℝ) * ((m : ℝ) - 1) * compOddPMF k m =
      (k : ℝ) * ((k : ℝ) - 1) / 4) ∧
    (∑ m ∈ Finset.range (k + 1), (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * compOddPMF k m =
      (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / 8) ∧
    (∑ m ∈ Finset.range (k + 1), (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3) * compOddPMF k m =
      (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) / 16) := by
  -- Prove general falling factorial identity `∑_{m=0}^k descFactorial m r * C(k, m) / 2^k = descFactorial k r / 2^r`!
  have hgen : ∀ (r n : ℕ),
      ∑ m ∈ Finset.range (n + 1), ((Nat.descFactorial m r : ℕ) : ℝ) * compOddPMF n m =
        ((Nat.descFactorial n r : ℕ) : ℝ) / (2 : ℝ) ^ r := by
    intro r
    induction r with
    | zero =>
      intro n
      simp only [Nat.descFactorial_zero, Nat.cast_one, one_mul, pow_zero, div_one]
      exact compOddPMF_sum_eq_one n
    | succ r ih =>
      intro n
      have hz : Nat.descFactorial 0 (r + 1) = 0 := by simp [Nat.descFactorial]
      cases n with
      | zero =>
        rw [Finset.sum_range_one, hz, Nat.cast_zero, zero_mul, zero_div]
      | succ n =>
        rw [Finset.sum_range_succ', hz, Nat.cast_zero, zero_mul, add_zero]
        have hstep : ∀ j ∈ Finset.range (n + 1),
            ((Nat.descFactorial (j + 1) (r + 1) : ℕ) : ℝ) * compOddPMF (n + 1) (j + 1) =
              ((n + 1 : ℕ) : ℝ) / 2 * (((Nat.descFactorial j r : ℕ) : ℝ) * compOddPMF n j) := by
          intro j _
          unfold compOddPMF
          have hch : (j + 1) * Nat.choose (n + 1) (j + 1) = (n + 1) * Nat.choose n j := by
            have := Nat.add_one_mul_choose_eq n j
            linarith only [this]
          have hdesc : Nat.descFactorial (j + 1) (r + 1) = (j + 1) * Nat.descFactorial j r :=
            Nat.succ_descFactorial_succ j r
          have hnat : Nat.descFactorial (j + 1) (r + 1) * Nat.choose (n + 1) (j + 1) =
              (n + 1) * (Nat.descFactorial j r * Nat.choose n j) := by
            rw [hdesc, mul_assoc, mul_comm (Nat.descFactorial j r), ← mul_assoc, hch]; ring
          have hR : ((Nat.descFactorial (j + 1) (r + 1) : ℕ) : ℝ) * ((Nat.choose (n + 1) (j + 1) : ℕ) : ℝ) =
              ((n + 1 : ℕ) : ℝ) * (((Nat.descFactorial j r : ℕ) : ℝ) * ((Nat.choose n j : ℕ) : ℝ)) := by
            exact_mod_cast hnat
          rw [pow_succ]
          have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
          field_simp [h2n]
          linarith only [hR]
        rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum, ih n, Nat.succ_descFactorial_succ,
            Nat.cast_mul, pow_succ]
        ring
  have h1 := hgen 1 k
  have h2 := hgen 2 k
  have h3 := hgen 3 k
  have h4 := hgen 4 k
  have hd1 : ∀ n : ℕ, ((Nat.descFactorial n 1 : ℕ) : ℝ) = (n : ℝ) := fun n => by simp
  have hd2 : ∀ n : ℕ, ((Nat.descFactorial n 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := fun n => by
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      simp only [Nat.add_sub_cancel]; ring
  have hd3 : ∀ n : ℕ, ((Nat.descFactorial n 3 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := fun n => by
    match n with
    | 0 => simp
    | 1 => simp [Nat.descFactorial]
    | n + 2 =>
      rw [show (3 : ℕ) = 2 + 1 by rfl, Nat.descFactorial_succ, Nat.cast_mul, hd2]
      have hsub : ((n + 2 - 2 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) - 2 := by
        rw [Nat.add_sub_cancel]; push_cast; ring
      rw [hsub]; ring
  have hd4 : ∀ n : ℕ, ((Nat.descFactorial n 4 : ℕ) : ℝ) =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) := fun n => by
    match n with
    | 0 => simp
    | 1 => simp [Nat.descFactorial]
    | 2 => simp [Nat.descFactorial]
    | n + 3 =>
      rw [show (4 : ℕ) = 3 + 1 by rfl, Nat.descFactorial_succ, Nat.cast_mul, hd3]
      have hsub : ((n + 3 - 3 : ℕ) : ℝ) = ((n + 3 : ℕ) : ℝ) - 3 := by
        rw [Nat.add_sub_cancel]; push_cast; ring
      rw [hsub]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [hd1, pow_one] using h1
  · simpa only [hd2, show (2 : ℝ) ^ 2 = 4 by norm_num] using h2
  · simpa only [hd3, show (2 : ℝ) ^ 3 = 8 by norm_num] using h3
  · simpa only [hd4, show (2 : ℝ) ^ 4 = 16 by norm_num] using h4

/-- **Exact Moments & Central Cumulants of `Bin(k, 1/2)` (Compressed `T^k`)**:
mean `μ = k/2`, variance `σ^2 = k/4`, third central moment `μ_3 = 0` (`γ_3 = 0`),
and fourth central moment `μ_4 = 3(k/4)^2 - k/8` (fourth cumulant `κ_4 = -k/8`, excess kurtosis `-2`). -/
theorem compOddPMF_central_moments_exact (k : ℕ) :
    (∑ m ∈ Finset.range (k + 1), (m : ℝ) * compOddPMF k m = (k : ℝ) / 2) ∧
    (∑ m ∈ Finset.range (k + 1), ((m : ℝ) - (k : ℝ) / 2) ^ 2 * compOddPMF k m = (k : ℝ) / 4) ∧
    (∑ m ∈ Finset.range (k + 1), ((m : ℝ) - (k : ℝ) / 2) ^ 3 * compOddPMF k m = 0) ∧
    (∑ m ∈ Finset.range (k + 1), ((m : ℝ) - (k : ℝ) / 2) ^ 4 * compOddPMF k m =
      3 * ((k : ℝ) / 4) ^ 2 + compExcessKurtosis * ((k : ℝ) / 4) ^ 2 / (k : ℝ)) := by
  have h0 := compOddPMF_sum_eq_one k
  obtain ⟨h1, h2, h3, h4⟩ := compOddPMF_falling_moments_be k
  -- Express raw power moments `E[m^2], E[m^3], E[m^4]` from falling moments:
  have hm2 : ∑ m ∈ Finset.range (k + 1), (m : ℝ) ^ 2 * compOddPMF k m =
      (k : ℝ) * ((k : ℝ) + 1) / 4 := by
    have hsplit : ∑ m ∈ Finset.range (k + 1), (m : ℝ) ^ 2 * compOddPMF k m =
        (∑ m ∈ Finset.range (k + 1), (m : ℝ) * ((m : ℝ) - 1) * compOddPMF k m) +
        (∑ m ∈ Finset.range (k + 1), (m : ℝ) * compOddPMF k m) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun m _ => by ring
    rw [hsplit, h2, h1]; ring
  have hm3 : ∑ m ∈ Finset.range (k + 1), (m : ℝ) ^ 3 * compOddPMF k m =
      (k : ℝ) ^ 2 * ((k : ℝ) + 3) / 8 := by
    have hsplit : ∑ m ∈ Finset.range (k + 1), (m : ℝ) ^ 3 * compOddPMF k m =
        (∑ m ∈ Finset.range (k + 1), (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * compOddPMF k m) +
        3 * (∑ m ∈ Finset.range (k + 1), (m : ℝ) * ((m : ℝ) - 1) * compOddPMF k m) +
        (∑ m ∈ Finset.range (k + 1), (m : ℝ) * compOddPMF k m) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hsplit, h3, h2, h1]; ring
  have hm4 : ∑ m ∈ Finset.range (k + 1), (m : ℝ) ^ 4 * compOddPMF k m =
      (k : ℝ) * ((k : ℝ) ^ 3 + 6 * (k : ℝ) ^ 2 + 3 * (k : ℝ) - 2) / 16 := by
    have hsplit : ∑ m ∈ Finset.range (k + 1), (m : ℝ) ^ 4 * compOddPMF k m =
        (∑ m ∈ Finset.range (k + 1), (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3) * compOddPMF k m) +
        6 * (∑ m ∈ Finset.range (k + 1), (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * compOddPMF k m) +
        7 * (∑ m ∈ Finset.range (k + 1), (m : ℝ) * ((m : ℝ) - 1) * compOddPMF k m) +
        (∑ m ∈ Finset.range (k + 1), (m : ℝ) * compOddPMF k m) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hsplit, h4, h3, h2, h1]; ring
  refine ⟨h1, ?_, ?_, ?_⟩
  · have hexp : ∑ m ∈ Finset.range (k + 1), ((m : ℝ) - (k : ℝ) / 2) ^ 2 * compOddPMF k m =
        (∑ m ∈ Finset.range (k + 1), (m : ℝ) ^ 2 * compOddPMF k m) -
        (k : ℝ) * (∑ m ∈ Finset.range (k + 1), (m : ℝ) * compOddPMF k m) +
        ((k : ℝ) / 2) ^ 2 * (∑ m ∈ Finset.range (k + 1), compOddPMF k m) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hexp, hm2, h1, h0]; ring
  · have hexp : ∑ m ∈ Finset.range (k + 1), ((m : ℝ) - (k : ℝ) / 2) ^ 3 * compOddPMF k m =
        (∑ m ∈ Finset.range (k + 1), (m : ℝ) ^ 3 * compOddPMF k m) -
        (3 / 2 : ℝ) * (k : ℝ) * (∑ m ∈ Finset.range (k + 1), (m : ℝ) ^ 2 * compOddPMF k m) +
        (3 / 4 : ℝ) * (k : ℝ) ^ 2 * (∑ m ∈ Finset.range (k + 1), (m : ℝ) * compOddPMF k m) -
        ((k : ℝ) / 2) ^ 3 * (∑ m ∈ Finset.range (k + 1), compOddPMF k m) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hexp, hm3, hm2, h1, h0]; ring
  · have hexp : ∑ m ∈ Finset.range (k + 1), ((m : ℝ) - (k : ℝ) / 2) ^ 4 * compOddPMF k m =
        (∑ m ∈ Finset.range (k + 1), (m : ℝ) ^ 4 * compOddPMF k m) -
        2 * (k : ℝ) * (∑ m ∈ Finset.range (k + 1), (m : ℝ) ^ 3 * compOddPMF k m) +
        (3 / 2 : ℝ) * (k : ℝ) ^ 2 * (∑ m ∈ Finset.range (k + 1), (m : ℝ) ^ 2 * compOddPMF k m) -
        (1 / 2 : ℝ) * (k : ℝ) ^ 3 * (∑ m ∈ Finset.range (k + 1), (m : ℝ) * compOddPMF k m) +
        ((k : ℝ) / 2) ^ 4 * (∑ m ∈ Finset.range (k + 1), compOddPMF k m) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hexp, hm4, hm3, hm2, h1, h0]
    unfold compExcessKurtosis
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
      field_simp [hk_ne]; ring

/-- **Exact Per-Step CGF Derivatives (Cumulants `κ_1..κ_4`) of Compressed Collatz `T`** at `t = 0`:
`κ_1 = 1/2`, `κ_2 = 1/4`, `κ_3 = 0` (`γ_3(T) = 0`), `κ_4 = -1/8` (`κ_4 / κ_2^2 = -2`). -/
theorem compCGF_cumulants_exact :
    let d1 : ℝ → ℝ := fun t => Real.exp t / (1 + Real.exp t)
    let d2 : ℝ → ℝ := fun t => Real.exp t / (1 + Real.exp t) ^ 2
    let d3 : ℝ → ℝ := fun t => Real.exp t * (1 - Real.exp t) / (1 + Real.exp t) ^ 3
    let d4 : ℝ → ℝ := fun t => Real.exp t * (1 - 4 * Real.exp t + (Real.exp t) ^ 2) / (1 + Real.exp t) ^ 4
    (∀ t, HasDerivAt compCGF (d1 t) t) ∧
    (∀ t, HasDerivAt d1 (d2 t) t) ∧
    (∀ t, HasDerivAt d2 (d3 t) t) ∧
    (∀ t, HasDerivAt d3 (d4 t) t) ∧
    d1 0 = 1 / 2 ∧ d2 0 = 1 / 4 ∧ d3 0 = 0 ∧ d4 0 = -(1 / 8 : ℝ) ∧
    d3 0 / (d2 0) ^ (3 / 2 : ℝ) = compSkewness ∧
    d4 0 / (d2 0) ^ 2 = compExcessKurtosis := by
  intro d1 d2 d3 d4
  have hden : ∀ t : ℝ, 1 + Real.exp t ≠ 0 := fun t => ne_of_gt (by positivity)
  have hd1 : ∀ t, HasDerivAt compCGF (d1 t) t := fun t => by
    unfold compCGF
    have h1 : HasDerivAt (fun s => (1 + Real.exp s) / 2) (Real.exp t / 2) t := by
      have ha : HasDerivAt (fun s => 1 + Real.exp s) (Real.exp t) t := by
        simpa using (Real.hasDerivAt_exp t).const_add 1
      exact ha.div_const 2
    have hlog := h1.log (by positivity)
    convert hlog using 1; dsimp only [d1]; field_simp [hden t]
  have hd2 : ∀ t, HasDerivAt d1 (d2 t) t := fun t => by
    dsimp only [d1]
    have ha : HasDerivAt (fun s => 1 + Real.exp s) (Real.exp t) t := by
      simpa using (Real.hasDerivAt_exp t).const_add 1
    convert (Real.hasDerivAt_exp t).div ha (hden t) using 1
    dsimp only [d2]; field_simp [hden t]; ring
  have hd3 : ∀ t, HasDerivAt d2 (d3 t) t := fun t => by
    dsimp only [d2]
    have ha : HasDerivAt (fun s => (1 + Real.exp s) ^ 2) (2 * (1 + Real.exp t) * Real.exp t) t := by
      have hb : HasDerivAt (fun s => 1 + Real.exp s) (Real.exp t) t := by
        simpa using (Real.hasDerivAt_exp t).const_add 1
      convert hb.pow 2 using 1; simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    convert (Real.hasDerivAt_exp t).div ha (pow_ne_zero 2 (hden t)) using 1
    dsimp only [d3]; field_simp [hden t]; ring
  have hd4 : ∀ t, HasDerivAt d3 (d4 t) t := fun t => by
    dsimp only [d3]
    have hnum : HasDerivAt (fun s => Real.exp s * (1 - Real.exp s))
        (Real.exp t * (1 - 2 * Real.exp t)) t := by
      have hb : HasDerivAt (fun s => 1 - Real.exp s) (-Real.exp t) t := by
        simpa using (Real.hasDerivAt_exp t).const_sub 1
      convert (Real.hasDerivAt_exp t).mul hb using 1; ring
    have hden' : HasDerivAt (fun s => (1 + Real.exp s) ^ 3) (3 * (1 + Real.exp t) ^ 2 * Real.exp t) t := by
      have hb : HasDerivAt (fun s => 1 + Real.exp s) (Real.exp t) t := by
        simpa using (Real.hasDerivAt_exp t).const_add 1
      exact hb.pow 3
    convert hnum.div hden' (pow_ne_zero 3 (hden t)) using 1
    dsimp only [d4]; field_simp [hden t]; ring
  refine ⟨hd1, hd2, hd3, hd4, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [d1]; norm_num
  · dsimp only [d2]; norm_num
  · dsimp only [d3]; norm_num
  · dsimp only [d4]; norm_num
  · dsimp only [d2, d3, compSkewness]; norm_num
  · dsimp only [d2, d4, compExcessKurtosis]; norm_num

/-- **Exact Per-Step CGF Derivatives (Cumulants `κ_1..κ_4`) of Syracuse `S`** at `t = 0`:
`κ_1 = 2`, `κ_2 = 2`, `κ_3 = 6` (`γ_3(S) = 3 / √2`), `κ_4 = 26` (`κ_4 / κ_2^2 = 13 / 2`). -/
theorem syrCGF_cumulants_exact :
    let d1 : ℝ → ℝ := fun t => 2 / (2 - Real.exp t)
    let d2 : ℝ → ℝ := fun t => 2 * Real.exp t / (2 - Real.exp t) ^ 2
    let d3 : ℝ → ℝ := fun t => 2 * Real.exp t * (2 + Real.exp t) / (2 - Real.exp t) ^ 3
    let d4 : ℝ → ℝ := fun t => 2 * Real.exp t * (4 + 8 * Real.exp t + (Real.exp t) ^ 2) / (2 - Real.exp t) ^ 4
    (∀ t < Real.log 2, HasDerivAt syrCGF (d1 t) t) ∧
    (∀ t < Real.log 2, HasDerivAt d1 (d2 t) t) ∧
    (∀ t < Real.log 2, HasDerivAt d2 (d3 t) t) ∧
    (∀ t < Real.log 2, HasDerivAt d3 (d4 t) t) ∧
    d1 0 = 2 ∧ d2 0 = 2 ∧ d3 0 = 6 ∧ d4 0 = 26 ∧
    d3 0 / (d2 0) ^ (3 / 2 : ℝ) = syrSkewness ∧
    d4 0 / (d2 0) ^ 2 = syrExcessKurtosis := by
  intro d1 d2 d3 d4
  have hden : ∀ t < Real.log 2, 2 - Real.exp t ≠ 0 := fun t ht => by
    have hlt : Real.exp t < 2 := by rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]; exact Real.exp_lt_exp.mpr ht
    linarith only [hlt]
  have hd1 : ∀ t < Real.log 2, HasDerivAt syrCGF (d1 t) t := fun t ht => by
    unfold syrCGF
    have hsub : HasDerivAt (fun s => 2 - Real.exp s) (-Real.exp t) t := by
      simpa using (Real.hasDerivAt_exp t).const_sub 2
    have hlog := hsub.log (hden t ht)
    have hid : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
    convert hid.sub hlog using 1
    dsimp only [d1]; field_simp [hden t ht]; ring
  have hd2 : ∀ t < Real.log 2, HasDerivAt d1 (d2 t) t := fun t ht => by
    dsimp only [d1]
    have hsub : HasDerivAt (fun s => 2 - Real.exp s) (-Real.exp t) t := by
      simpa using (Real.hasDerivAt_exp t).const_sub 2
    convert (hasDerivAt_const t (2 : ℝ)).div hsub (hden t ht) using 1
    dsimp only [d2]; field_simp [hden t ht]; ring
  have hd3 : ∀ t < Real.log 2, HasDerivAt d2 (d3 t) t := fun t ht => by
    dsimp only [d2]
    have hnum : HasDerivAt (fun s => 2 * Real.exp s) (2 * Real.exp t) t :=
      (Real.hasDerivAt_exp t).const_mul 2
    have hden' : HasDerivAt (fun s => (2 - Real.exp s) ^ 2) (-2 * (2 - Real.exp t) * Real.exp t) t := by
      have hsub : HasDerivAt (fun s => 2 - Real.exp s) (-Real.exp t) t := by
        simpa using (Real.hasDerivAt_exp t).const_sub 2
      convert hsub.pow 2 using 1; simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
    convert hnum.div hden' (pow_ne_zero 2 (hden t ht)) using 1
    dsimp only [d3]; field_simp [hden t ht]; ring
  have hd4 : ∀ t < Real.log 2, HasDerivAt d3 (d4 t) t := fun t ht => by
    dsimp only [d3]
    have hnum : HasDerivAt (fun s => 2 * Real.exp s * (2 + Real.exp s))
        (2 * Real.exp t * (2 + 2 * Real.exp t)) t := by
      have h1 : HasDerivAt (fun s => 2 * Real.exp s) (2 * Real.exp t) t :=
        (Real.hasDerivAt_exp t).const_mul 2
      have h2 : HasDerivAt (fun s => 2 + Real.exp s) (Real.exp t) t := by
        simpa using (Real.hasDerivAt_exp t).const_add 2
      convert h1.mul h2 using 1; ring
    have hden' : HasDerivAt (fun s => (2 - Real.exp s) ^ 3) (-3 * (2 - Real.exp t) ^ 2 * Real.exp t) t := by
      have hsub : HasDerivAt (fun s => 2 - Real.exp s) (-Real.exp t) t := by
        simpa using (Real.hasDerivAt_exp t).const_sub 2
      convert hsub.pow 3 using 1; simp only [Nat.cast_ofNat, Nat.reduceSub]; ring
    convert hnum.div hden' (pow_ne_zero 3 (hden t ht)) using 1
    dsimp only [d4]; field_simp [hden t ht]; ring
  refine ⟨hd1, hd2, hd3, hd4, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [d1]; norm_num
  · dsimp only [d2]; norm_num
  · dsimp only [d3]; norm_num
  · dsimp only [d4]; norm_num
  · dsimp only [d2, d3, syrSkewness]
    have h2 : (2 : ℝ) / (2 - Real.exp 0) ^ 2 * Real.exp 0 = 2 := by norm_num
    have hpow : (2 * Real.exp 0 / (2 - Real.exp 0) ^ 2) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 := by
      have hval : 2 * Real.exp 0 / (2 - Real.exp 0) ^ 2 = (2 : ℝ) := by norm_num
      rw [hval, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          Real.rpow_one, ← Real.sqrt_eq_rpow]
    rw [hpow, show 2 * Real.exp 0 * (2 + Real.exp 0) / (2 - Real.exp 0) ^ 3 = (6 : ℝ) by norm_num]
    have hrt2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp [hrt2]; ring
  · dsimp only [d2, d4, syrExcessKurtosis]; norm_num

/-- **Exact Per-Step CGF Derivatives (Cumulants `κ_1..κ_4`) of Standard Collatz `C`** at `t = 0`:
expressed rationally in `s(t) = √(1 + 8 e^t)` (where `s(0) = 3` and `s' = (s^2 - 1) / (2 s)`):
`κ_1 = 1/3`, `κ_2 = 2/27`, `κ_3 = -2/81` (`γ_3(C) = -√(3/2)`), `κ_4 = -2/729` (`κ_4 / κ_2^2 = -1/2`). -/
theorem stdCGF_cumulants_exact :
    let s : ℝ → ℝ := fun t => Real.sqrt (1 + 8 * Real.exp t)
    let d1 : ℝ → ℝ := fun t => (s t - 1) / (2 * s t)
    let d2 : ℝ → ℝ := fun t => ((s t) ^ 2 - 1) / (4 * (s t) ^ 3)
    let d3 : ℝ → ℝ := fun t => (3 - (s t) ^ 2) * ((s t) ^ 2 - 1) / (8 * (s t) ^ 5)
    let d4 : ℝ → ℝ := fun t => ((s t) ^ 4 - 12 * (s t) ^ 2 + 15) * ((s t) ^ 2 - 1) / (16 * (s t) ^ 7)
    (∀ t, HasDerivAt stdCGF (d1 t) t) ∧
    (∀ t, HasDerivAt d1 (d2 t) t) ∧
    (∀ t, HasDerivAt d2 (d3 t) t) ∧
    (∀ t, HasDerivAt d3 (d4 t) t) ∧
    d1 0 = 1 / 3 ∧ d2 0 = 2 / 27 ∧ d3 0 = -(2 / 81 : ℝ) ∧ d4 0 = -(2 / 729 : ℝ) ∧
    d3 0 / (d2 0) ^ (3 / 2 : ℝ) = stdSkewness ∧
    d4 0 / (d2 0) ^ 2 = stdExcessKurtosis := by
  intro s d1 d2 d3 d4
  have hs_pos : ∀ t : ℝ, 0 < s t := fun t => Real.sqrt_pos.mpr (by positivity)
  have hs_ne : ∀ t : ℝ, s t ≠ 0 := fun t => ne_of_gt (hs_pos t)
  have hs_sq : ∀ t : ℝ, (s t) ^ 2 = 1 + 8 * Real.exp t := fun t => Real.sq_sqrt (by positivity)
  have hs_deriv : ∀ t : ℝ, HasDerivAt s (((s t) ^ 2 - 1) / (2 * s t)) t := fun t => by
    have hinner : HasDerivAt (fun r => 1 + 8 * Real.exp r) (8 * Real.exp t) t := by
      simpa using ((Real.hasDerivAt_exp t).const_mul 8).const_add 1
    have hs_eq_exp : s = fun r => Real.exp ((1 / 2 : ℝ) * Real.log (1 + 8 * Real.exp r)) := by
      funext r; dsimp only [s]
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity), mul_comm]
    have hderiv := (((hinner.log (by positivity)).const_mul (1 / 2 : ℝ)).exp)
    rw [← hs_eq_exp] at hderiv
    convert hderiv using 1
    have h1 : Real.exp ((1 / 2 : ℝ) * Real.log (1 + 8 * Real.exp t)) = s t := (congrFun hs_eq_exp t).symm
    rw [h1, ← hs_sq t]
    have hsq_ne : (s t) ^ 2 ≠ 0 := pow_ne_zero 2 (hs_ne t)
    field_simp [hs_ne t, hsq_ne]
    rw [hs_sq t]; ring
  have hs0 : s 0 = 3 := by
    dsimp only [s]; rw [Real.exp_zero, show (1 + 8 * 1 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hd1 : ∀ t, HasDerivAt stdCGF (d1 t) t := fun t => by
    unfold stdCGF
    have h1 : HasDerivAt (fun r => (1 + s r) / 4) ((((s t) ^ 2 - 1) / (2 * s t)) / 4) t := by
      have ha : HasDerivAt (fun r => 1 + s r) (((s t) ^ 2 - 1) / (2 * s t)) t := by
        simpa using (hs_deriv t).const_add 1
      exact ha.div_const 4
    have hpos1 : (1 + s t) / 4 ≠ 0 := ne_of_gt (by linarith only [hs_pos t])
    have h1s_ne : 1 + s t ≠ 0 := ne_of_gt (by linarith only [hs_pos t])
    convert h1.log hpos1 using 1
    dsimp only [d1]; field_simp [hs_ne t, h1s_ne]; ring
  have hd2 : ∀ t, HasDerivAt d1 (d2 t) t := fun t => by
    dsimp only [d1]
    have hnum : HasDerivAt (fun r => s r - 1) (((s t) ^ 2 - 1) / (2 * s t)) t := by
      simpa using (hs_deriv t).sub_const 1
    have hden : HasDerivAt (fun r => 2 * s r) (2 * (((s t) ^ 2 - 1) / (2 * s t))) t :=
      (hs_deriv t).const_mul 2
    convert hnum.div hden (mul_ne_zero two_ne_zero (hs_ne t)) using 1
    dsimp only [d2]; field_simp [hs_ne t]; ring
  have hd3 : ∀ t, HasDerivAt d2 (d3 t) t := fun t => by
    dsimp only [d2]
    have hnum : HasDerivAt (fun r => (s r) ^ 2 - 1)
        (2 * s t * (((s t) ^ 2 - 1) / (2 * s t))) t := by
      have hsq' : HasDerivAt (fun r => (s r) ^ 2) (2 * s t * (((s t) ^ 2 - 1) / (2 * s t))) t := by
        convert (hs_deriv t).pow 2 using 1; simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
      exact hsq'.sub_const 1
    have hden : HasDerivAt (fun r => 4 * (s r) ^ 3)
        (12 * (s t) ^ 2 * (((s t) ^ 2 - 1) / (2 * s t))) t := by
      have hc' : HasDerivAt (fun r => (s r) ^ 3) (3 * (s t) ^ 2 * (((s t) ^ 2 - 1) / (2 * s t))) t :=
        (hs_deriv t).pow 3
      convert hc'.const_mul 4 using 1; ring
    convert hnum.div hden (mul_ne_zero (by norm_num) (pow_ne_zero 3 (hs_ne t))) using 1
    dsimp only [d3]; field_simp [hs_ne t]; ring
  have hd4 : ∀ t, HasDerivAt d3 (d4 t) t := fun t => by
    dsimp only [d3]
    have hsq' : HasDerivAt (fun r => (s r) ^ 2) (2 * s t * (((s t) ^ 2 - 1) / (2 * s t))) t := by
      convert (hs_deriv t).pow 2 using 1; simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    have hnum : HasDerivAt (fun r => (3 - (s r) ^ 2) * ((s r) ^ 2 - 1))
        ((-(2 * s t * (((s t) ^ 2 - 1) / (2 * s t)))) * ((s t) ^ 2 - 1) +
         (3 - (s t) ^ 2) * (2 * s t * (((s t) ^ 2 - 1) / (2 * s t)))) t := by
      have ha : HasDerivAt (fun r => 3 - (s r) ^ 2) (-(2 * s t * (((s t) ^ 2 - 1) / (2 * s t)))) t := by
        simpa using hsq'.const_sub 3
      have hb : HasDerivAt (fun r => (s r) ^ 2 - 1) (2 * s t * (((s t) ^ 2 - 1) / (2 * s t))) t :=
        hsq'.sub_const 1
      exact ha.mul hb
    have hden : HasDerivAt (fun r => 8 * (s r) ^ 5)
        (40 * (s t) ^ 4 * (((s t) ^ 2 - 1) / (2 * s t))) t := by
      have h5' : HasDerivAt (fun r => (s r) ^ 5) (5 * (s t) ^ 4 * (((s t) ^ 2 - 1) / (2 * s t))) t :=
        (hs_deriv t).pow 5
      convert h5'.const_mul 8 using 1; ring
    convert hnum.div hden (mul_ne_zero (by norm_num) (pow_ne_zero 5 (hs_ne t))) using 1
    dsimp only [d4]; field_simp [hs_ne t]; ring
  refine ⟨hd1, hd2, hd3, hd4, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [d1]; rw [hs0]; norm_num
  · dsimp only [d2]; rw [hs0]; norm_num
  · dsimp only [d3]; rw [hs0]; norm_num
  · dsimp only [d4]; rw [hs0]; norm_num
  · dsimp only [d2, d3, stdSkewness]; rw [hs0]
    have hval2 : ((3 : ℝ) ^ 2 - 1) / (4 * (3 : ℝ) ^ 3) = 2 / 27 := by norm_num
    have hval3 : (3 - (3 : ℝ) ^ 2) * ((3 : ℝ) ^ 2 - 1) / (8 * (3 : ℝ) ^ 5) = -(2 / 81) := by norm_num
    rw [hval2, hval3]
    have hpow : (2 / 27 : ℝ) ^ (3 / 2 : ℝ) = (2 / 27 : ℝ) * Real.sqrt (2 / 27) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num : (0 : ℝ) < 2 / 27),
          Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hrt : Real.sqrt (2 / 27 : ℝ) * Real.sqrt (3 / 2 : ℝ) = 1 / 3 := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 / 27),
          show (2 / 27 : ℝ) * (3 / 2 : ℝ) = (1 / 3 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hpow, div_eq_iff (by positivity)]
    calc -(2 / 81 : ℝ) = -(2 / 27 : ℝ) * (1 / 3 : ℝ) := by norm_num
      _ = -(2 / 27 : ℝ) * (Real.sqrt (2 / 27 : ℝ) * Real.sqrt (3 / 2 : ℝ)) := by rw [hrt]
      _ = -Real.sqrt (3 / 2 : ℝ) * ((2 / 27 : ℝ) * Real.sqrt (2 / 27 : ℝ)) := by ring
  · dsimp only [d2, d4, stdExcessKurtosis]; rw [hs0]; norm_num

/-- **Three-Way Skewness Sign Trichotomy (`three_map_skewness_trichotomy`)**:
Standard Collatz `C` is strictly left-skewed (`γ_3(C) = -√(3/2) < 0`), Compressed Collatz `T`
is exactly symmetric (`γ_3(T) = 0`), and Syracuse `S` is strictly right-skewed (`γ_3(S) = +3/√2 > 0`),
with exact magnitude ratio `γ_3(S) / (-γ_3(C)) = √3`! -/
theorem three_map_skewness_trichotomy :
    stdSkewness < compSkewness ∧ compSkewness = 0 ∧ compSkewness < syrSkewness ∧
    syrSkewness / (-stdSkewness) = Real.sqrt 3 := by
  unfold stdSkewness compSkewness syrSkewness
  have hrt32_pos : 0 < Real.sqrt (3 / 2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨by linarith only [hrt32_pos], rfl, by positivity, ?_⟩
  rw [neg_neg, div_eq_iff (ne_of_gt hrt32_pos)]
  have hprod : Real.sqrt 3 * Real.sqrt (3 / 2 : ℝ) = 3 / Real.sqrt 2 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3),
        show (3 : ℝ) * (3 / 2 : ℝ) = (3 : ℝ) ^ 2 / 2 by norm_num,
        Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  exact hprod.symm

end AlgebraicCumulantsAndTrichotomy

/-!
## §2. Pure-Stirling Midpoint Euler–Maclaurin Core (`O(1/k)` Lattice Edgeworth, Sharp `O(1/√k)` Berry–Esseen, & `Θ(1/√k)` Sharpness)
-/

section StirlingEdgeworthAndBerryEsseenCore

/-- **Universal 1-Term Lattice Edgeworth CDF (`edgeworthCDF`)**:
`Φ(x) + ((1/2 - frac(μ + x σ)) / σ - (γ_3 / (6 √k)) (x^2 - 1)) φ(x)`. -/
noncomputable def edgeworthCDF (μ σ γ₃ : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  gaussianCDF x +
    ((1 / 2 - Int.fract (μ + x * σ)) / σ - (γ₃ / (6 * Real.sqrt (k : ℝ))) * (x ^ 2 - 1)) *
      gaussianPDF x

/-- **Continuity-Corrected 1-Term Edgeworth CDF (`edgeworthContCorrCDF`)**:
evaluated at the half-integer shifted standardized variable `x_cc = (m + 1/2 - μ) / σ`:
`Φ(x_cc) - (γ_3 / (6 √k)) (x_cc^2 - 1) φ(x_cc)`. -/
noncomputable def edgeworthContCorrCDF (γ₃ : ℝ) (k : ℕ) (x_cc : ℝ) : ℝ :=
  gaussianCDF x_cc - (γ₃ / (6 * Real.sqrt (k : ℝ))) * (x_cc ^ 2 - 1) * gaussianPDF x_cc

/-- **1-Term Edgeworth Density (`edgeworthDensity`)**:
exact derivative of `edgeworthContCorrCDF`: `(1 + (γ_3 / (6 √k)) (t^3 - 3 t)) φ(t)`. -/
noncomputable def edgeworthDensity (γ₃ : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  (1 + (γ₃ / (6 * Real.sqrt (k : ℝ))) * (t ^ 3 - 3 * t)) * gaussianPDF t

/-- Elementary polynomial-Gaussian decay: for ALL `u ≥ 0` and `n : ℕ`, `u^n ≤ n! * exp u`. -/
private lemma pow_le_factorial_mul_exp_be {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    u ^ n ≤ (n.factorial : ℝ) * Real.exp u := by
  have hsum := Real.sum_le_exp_of_nonneg hu (n + 1)
  have hterm : u ^ n / (n.factorial : ℝ) ≤ ∑ i ∈ Finset.range (n + 1), u ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i => u ^ i / (i.factorial : ℝ))
      (fun i _ => div_nonneg (pow_nonneg hu i) (Nat.cast_nonneg _))
      (Finset.mem_range.mpr (Nat.lt_succ_self n))
  have hle : u ^ n / (n.factorial : ℝ) ≤ Real.exp u := le_trans hterm hsum
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have h1 := (div_le_iff₀ hfac_pos).mp hle
  linarith only [h1]

/-- Elementary Gaussian envelope domination: for `u ≥ 0` and `n : ℕ`, `u^n * exp(-u) ≤ n!`. -/
private lemma pow_mul_exp_neg_le_factorial_be {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    u ^ n * Real.exp (-u) ≤ (n.factorial : ℝ) := by
  have h1 := pow_le_factorial_mul_exp_be hu n
  have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos (-u)))
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h2
  exact h2

/-- Exact derivative of `edgeworthContCorrCDF` is `edgeworthDensity`. -/
theorem hasDerivAt_edgeworthContCorrCDF (γ₃ : ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (edgeworthContCorrCDF γ₃ k) (edgeworthDensity γ₃ k t) t := by
  unfold edgeworthContCorrCDF edgeworthDensity
  set a : ℝ := γ₃ / (6 * Real.sqrt (k : ℝ))
  have hpoly : HasDerivAt (fun s => a * (s ^ 2 - 1)) (a * (2 * t)) t := by
    have hsq : HasDerivAt (fun s => s ^ 2 - 1) (2 * t) t := by
      have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using hasDerivAt_pow 2 t
      exact h1.sub_const 1
    exact hsq.const_mul a
  have hprod : HasDerivAt (fun s => a * (s ^ 2 - 1) * gaussianPDF s)
      (a * (2 * t) * gaussianPDF t + a * (t ^ 2 - 1) * (-t * gaussianPDF t)) t :=
    hpoly.mul (hasDerivAt_gaussianPDF t)
  convert (hasDerivAt_gaussianCDF t).sub hprod using 1
  ring

/-- 1st and 2nd derivatives of `edgeworthDensity` with uniform Gaussian envelope `|f₂ t| ≤ 800 * exp(-t^2 / 4)`. -/
private lemma edgeworthDensity_deriv2_bound_be {γ₃ : ℝ} (hγ : |γ₃| ≤ 4) {k : ℕ} (hk : 1 ≤ k) :
    ∃ f₁ f₂ : ℝ → ℝ,
      (∀ t, HasDerivAt (edgeworthDensity γ₃ k) (f₁ t) t) ∧
      (∀ t, HasDerivAt f₁ (f₂ t) t) ∧
      ∀ t, |f₂ t| ≤ 800 * Real.exp (-(t ^ 2 / 4)) := by
  set a : ℝ := γ₃ / (6 * Real.sqrt (k : ℝ))
  have ha_le : |a| ≤ 1 := by
    dsimp only [a]
    have hrt1 : (1 : ℝ) ≤ Real.sqrt (k : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hk)
    rw [abs_div, abs_of_pos (by positivity : 0 < 6 * Real.sqrt (k : ℝ)), div_le_one (by positivity)]
    linarith only [hγ, (abs_le.mp hγ).1, (abs_le.mp hγ).2, hrt1]
  let f₁ : ℝ → ℝ := fun t => (-t + a * (-t ^ 4 + 6 * t ^ 2 - 3)) * gaussianPDF t
  let f₂ : ℝ → ℝ := fun t => ((t ^ 2 - 1) + a * (t ^ 5 - 10 * t ^ 3 + 15 * t)) * gaussianPDF t
  refine ⟨f₁, f₂, ?_, ?_, ?_⟩
  · intro t
    unfold edgeworthDensity
    have hpoly : HasDerivAt (fun s => 1 + a * (s ^ 3 - 3 * s)) (a * (3 * t ^ 2 - 3)) t := by
      have h3 : HasDerivAt (fun s : ℝ => s ^ 3) (3 * t ^ 2) t := by
        simpa only [Nat.cast_ofNat, Nat.reduceSub] using hasDerivAt_pow 3 t
      have h1 : HasDerivAt (fun s : ℝ => 3 * s) 3 t := by simpa using (hasDerivAt_id t).const_mul 3
      simpa using ((h3.sub h1).const_mul a).const_add 1
    convert hpoly.mul (hasDerivAt_gaussianPDF t) using 1
    dsimp only [f₁, a]; ring
  · intro t
    dsimp only [f₁]
    have hpoly : HasDerivAt (fun s => -s + a * (-s ^ 4 + 6 * s ^ 2 - 3))
        (-1 + a * (-4 * t ^ 3 + 12 * t)) t := by
      have h4 : HasDerivAt (fun s : ℝ => s ^ 4) (4 * t ^ 3) t := by
        simpa only [Nat.cast_ofNat, Nat.reduceSub] using hasDerivAt_pow 4 t
      have h2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using hasDerivAt_pow 2 t
      have hi : HasDerivAt (fun s : ℝ => -s ^ 4 + 6 * s ^ 2 - 3) (-4 * t ^ 3 + 12 * t) t := by
        convert (h4.neg.add (h2.const_mul 6)).sub_const 3 using 1; ring
      exact (hasDerivAt_id t).neg.add (hi.const_mul a)
    convert hpoly.mul (hasDerivAt_gaussianPDF t) using 1
    dsimp only [f₂]; ring
  · intro t
    dsimp only [f₂]
    rw [abs_mul, abs_of_pos (gaussianPDF_pos t)]
    -- Note `gaussianPDF t = (1 / √(2 π)) * exp(-t^2 / 4) * exp(-t^2 / 4)` and `1 / √(2 π) ≤ 1`!
    have hpdf_le : gaussianPDF t ≤ Real.exp (-(t ^ 2 / 4)) * Real.exp (-(t ^ 2 / 4)) := by
      unfold gaussianPDF
      have h1 : 1 / Real.sqrt (2 * Real.pi) ≤ 1 := by
        rw [div_le_one (Real.sqrt_pos.mpr (by positivity))]
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith only [Real.pi_gt_three])
      have hexp : Real.exp (-(t ^ 2 / 2)) = Real.exp (-(t ^ 2 / 4)) * Real.exp (-(t ^ 2 / 4)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]
      have hnn : 0 ≤ Real.exp (-(t ^ 2 / 4)) * Real.exp (-(t ^ 2 / 4)) := by positivity
      calc (1 / Real.sqrt (2 * Real.pi)) * (Real.exp (-(t ^ 2 / 4)) * Real.exp (-(t ^ 2 / 4)))
          ≤ 1 * (Real.exp (-(t ^ 2 / 4)) * Real.exp (-(t ^ 2 / 4))) := mul_le_mul_of_nonneg_right h1 hnn
        _ = Real.exp (-(t ^ 2 / 4)) * Real.exp (-(t ^ 2 / 4)) := one_mul _
    -- Bound polynomial `|(t^2 - 1) + a * (t^5 - 10 t^3 + 15 t)| ≤ 27 + 27 * (t^2 / 4)^3 * 64`? Even simpler:
    -- `|t| ≤ 1 + t^2`, `|t|^3 ≤ 1 + t^4`, `|t|^5 ≤ 1 + t^6`!
    set u : ℝ := t ^ 2 / 4
    have hu_nn : 0 ≤ u := by positivity
    have ht2 : t ^ 2 = 4 * u := by dsimp only [u]; ring
    have hpoly_le : |(t ^ 2 - 1) + a * (t ^ 5 - 10 * t ^ 3 + 15 * t)| ≤ 800 * Real.exp u := by
      have ha1 : |a| ≤ 1 := ha_le
      have htri : |(t ^ 2 - 1) + a * (t ^ 5 - 10 * t ^ 3 + 15 * t)| ≤
          t ^ 2 + 1 + (|t| ^ 5 + 10 * |t| ^ 3 + 15 * |t|) := by
        have h1 : |t ^ 2 - 1| ≤ t ^ 2 + 1 := by
          have := abs_sub (t ^ 2) 1; rw [abs_of_nonneg (sq_nonneg t), abs_one] at this; exact this
        have h2 : |a * (t ^ 5 - 10 * t ^ 3 + 15 * t)| ≤ |t ^ 5 - 10 * t ^ 3 + 15 * t| := by
          rw [abs_mul]; calc |a| * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right ha1 (abs_nonneg _)
            _ = _ := one_mul _
        have h3 : |t ^ 5 - 10 * t ^ 3 + 15 * t| ≤ |t| ^ 5 + 10 * |t| ^ 3 + 15 * |t| := by
          calc |t ^ 5 - 10 * t ^ 3 + 15 * t|
              ≤ |t ^ 5 - 10 * t ^ 3| + |15 * t| := abs_add_le _ _
            _ ≤ |t ^ 5| + |10 * t ^ 3| + |15 * t| := by linarith only [abs_sub (t ^ 5) (10 * t ^ 3)]
            _ = |t| ^ 5 + 10 * |t| ^ 3 + 15 * |t| := by
                rw [abs_pow, abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 10),
                    abs_of_pos (by norm_num : (0 : ℝ) < 15)]
        linarith only [abs_add_le (t ^ 2 - 1) (a * (t ^ 5 - 10 * t ^ 3 + 15 * t)), h1, h2, h3]
      have ht1 : |t| ≤ 1 + t ^ 2 := by nlinarith [sq_abs t, sq_nonneg (|t| - 1)]
      have ht3 : |t| ^ 3 ≤ 1 + t ^ 4 := by
        have : |t| ^ 3 ≤ 1 + |t| ^ 4 := by
          by_cases h : |t| ≤ 1
          · have h1 : |t| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg t) h
            have h4 : 0 ≤ |t| ^ 4 := by positivity
            linarith only [h1, h4]
          · have hgt : 1 < |t| := lt_of_not_ge h
            have h1 : |t| ^ 3 ≤ |t| ^ 4 := pow_le_pow_right₀ (le_of_lt hgt) (by omega)
            linarith only [h1]
        have h4 : |t| ^ 4 = t ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
        linarith only [this, h4]
      have ht5 : |t| ^ 5 ≤ 1 + t ^ 6 := by
        have : |t| ^ 5 ≤ 1 + |t| ^ 6 := by
          by_cases h : |t| ≤ 1
          · have h5 : |t| ^ 5 ≤ 1 := pow_le_one₀ (abs_nonneg t) h
            have h6 : 0 ≤ |t| ^ 6 := by positivity
            linarith only [h5, h6]
          · have hgt : 1 < |t| := lt_of_not_ge h
            have h5 : |t| ^ 5 ≤ |t| ^ 6 := pow_le_pow_right₀ (le_of_lt hgt) (by omega)
            linarith only [h5]
        have h6 : |t| ^ 6 = t ^ 6 := by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, sq_abs, ← pow_mul]
        linarith only [this, h6]
      have hu0 : (1 : ℝ) ≤ Real.exp u := Real.one_le_exp hu_nn
      have hu1 := pow_le_factorial_mul_exp_be hu_nn 1
      have hu2 := pow_le_factorial_mul_exp_be hu_nn 2
      have hu3 := pow_le_factorial_mul_exp_be hu_nn 3
      norm_num [Nat.factorial] at hu1 hu2 hu3
      have h4_eq : t ^ 4 = 16 * u ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, ht2]; ring
      have h6_eq : t ^ 6 = 64 * u ^ 3 := by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, ht2]; ring
      linarith only [htri, ht1, ht3, ht5, hu0, hu1, hu2, hu3, ht2, h4_eq, h6_eq]
    have hmul := mul_le_mul hpoly_le hpdf_le (le_of_lt (gaussianPDF_pos t)) (by positivity)
    calc |(t ^ 2 - 1) + a * (t ^ 5 - 10 * t ^ 3 + 15 * t)| * gaussianPDF t
        ≤ (800 * Real.exp u) * (Real.exp (-(t ^ 2 / 4)) * Real.exp (-(t ^ 2 / 4))) := hmul
      _ = 800 * (Real.exp u * Real.exp (-u)) * Real.exp (-(t ^ 2 / 4)) := by dsimp only [u]; ring
      _ = 800 * Real.exp (-(t ^ 2 / 4)) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- **Elementary 1-Step Midpoint Euler–Maclaurin Error Bound (`midpoint_euler_maclaurin_error`)**:
pure 1-variable Mean Value Theorem (zero integration machinery):
if `F' = f`, `f' = f₁`, `f₁' = f₂`, and `|f₂ u| ≤ M₂` on `[z - h/2, z + h/2]` (`h > 0`), then
`|F(z + h/2) - F(z - h/2) - h * f(z)| ≤ (h^3 / 24) * M₂`. -/
theorem midpoint_euler_maclaurin_error {F f f₁ f₂ : ℝ → ℝ} {z h M₂ : ℝ} (hh : 0 < h)
    (hF : ∀ u ∈ Set.Icc (z - h / 2) (z + h / 2), HasDerivAt F (f u) u)
    (hf : ∀ u ∈ Set.Icc (z - h / 2) (z + h / 2), HasDerivAt f (f₁ u) u)
    (hf₁ : ∀ u ∈ Set.Icc (z - h / 2) (z + h / 2), HasDerivAt f₁ (f₂ u) u)
    (hbdd : ∀ u ∈ Set.Icc (z - h / 2) (z + h / 2), |f₂ u| ≤ M₂) :
    |F (z + h / 2) - F (z - h / 2) - h * f z| ≤ (h ^ 3 / 24) * M₂ := by
  let g : ℝ → ℝ := fun s => F (z + s) - F (z - s) - 2 * s * f z
  let g₁ : ℝ → ℝ := fun s => f (z + s) + f (z - s) - 2 * f z
  let g₂ : ℝ → ℝ := fun s => f₁ (z + s) - f₁ (z - s)
  have hg_deriv : ∀ s ∈ Set.Icc 0 (h / 2), HasDerivAt g (g₁ s) s := by
    intro s hs
    have ha : HasDerivAt (fun r => F (z + r)) (f (z + s)) s := by
      have h1 : HasDerivAt (fun r => z + r) 1 s := by simpa using (hasDerivAt_id s).const_add z
      simpa only [Function.comp_def, mul_one] using
        (hF (z + s) ⟨by linarith only [hs.1, hh], by linarith only [hs.2]⟩).comp s h1
    have hb : HasDerivAt (fun r => F (z - r)) (-f (z - s)) s := by
      have h1 : HasDerivAt (fun r => z - r) (-1) s := by simpa using (hasDerivAt_id s).const_sub z
      simpa only [Function.comp_def, mul_neg, mul_one] using
        (hF (z - s) ⟨by linarith only [hs.2], by linarith only [hs.1, hh]⟩).comp s h1
    have hc : HasDerivAt (fun r => 2 * r * f z) (2 * f z) s := by
      have h1 : HasDerivAt (fun r => (2 * f z) * r) (2 * f z) s := by
        simpa using (hasDerivAt_id s).const_mul (2 * f z)
      convert h1 using 1; funext r; ring
    convert (ha.sub hb).sub hc using 1; dsimp only [g₁]; ring
  have hg₁_deriv : ∀ s ∈ Set.Icc 0 (h / 2), HasDerivAt g₁ (g₂ s) s := by
    intro s hs
    have ha : HasDerivAt (fun r => f (z + r)) (f₁ (z + s)) s := by
      have h1 : HasDerivAt (fun r => z + r) 1 s := by simpa using (hasDerivAt_id s).const_add z
      simpa only [Function.comp_def, mul_one] using
        (hf (z + s) ⟨by linarith only [hs.1, hh], by linarith only [hs.2]⟩).comp s h1
    have hb : HasDerivAt (fun r => f (z - r)) (-f₁ (z - s)) s := by
      have h1 : HasDerivAt (fun r => z - r) (-1) s := by simpa using (hasDerivAt_id s).const_sub z
      simpa only [Function.comp_def, mul_neg, mul_one] using
        (hf (z - s) ⟨by linarith only [hs.2], by linarith only [hs.1, hh]⟩).comp s h1
    convert (ha.add hb).sub_const (2 * f z) using 1
  -- Step 1: `|g₂ s| ≤ 2 * s * M₂` on `[0, h/2]` by MVT on `f₁` over `[z - s, z + s]`!
  have hg₂_le : ∀ s ∈ Set.Icc 0 (h / 2), |g₂ s| ≤ 2 * s * M₂ := by
    intro s hs
    by_cases hs0 : s = 0
    · subst hs0; simp [g₂]
    · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
      have hcont : ContinuousOn f₁ (Set.Icc (z - s) (z + s)) := fun u hu =>
        (hf₁ u ⟨by linarith only [hu.1, hs.2], by linarith only [hu.2, hs.2]⟩).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f₁ f₂ (by linarith only [hs_pos] : z - s < z + s)
        hcont (fun u hu => hf₁ u ⟨by linarith only [hu.1, hs.2], by linarith only [hu.2, hs.2]⟩)
      have hden : (z + s) - (z - s) = 2 * s := by ring
      rw [hden, eq_div_iff (by positivity)] at hslope
      have hfc : |f₂ c| ≤ M₂ := hbdd c ⟨by linarith only [hc.1, hs.2], by linarith only [hc.2, hs.2]⟩
      dsimp only [g₂]; rw [← hslope, abs_mul, abs_of_pos (by positivity : 0 < 2 * s)]
      calc |f₂ c| * (2 * s) ≤ M₂ * (2 * s) := mul_le_mul_of_nonneg_right hfc (by positivity)
        _ = 2 * s * M₂ := by ring
  -- Step 2: `|g₁ s| ≤ s^2 * M₂` on `[0, h/2]` via `monotoneOn_of_deriv_nonneg`!
  have hg₁_le : ∀ s ∈ Set.Icc 0 (h / 2), |g₁ s| ≤ s ^ 2 * M₂ := by
    have hupper : ∀ s ∈ Set.Icc 0 (h / 2), g₁ s ≤ s ^ 2 * M₂ := by
      let ψ : ℝ → ℝ := fun r => r ^ 2 * M₂ - g₁ r
      have hψ_deriv : ∀ r ∈ Set.Icc 0 (h / 2), HasDerivAt ψ (2 * r * M₂ - g₂ r) r := by
        intro r hr
        have hsq : HasDerivAt (fun t : ℝ => t ^ 2 * M₂) (2 * r * M₂) r := by
          have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r) r := by
            simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using hasDerivAt_pow 2 r
          exact h1.mul_const M₂
        exact hsq.sub (hg₁_deriv r hr)
      have hmono : MonotoneOn ψ (Set.Icc 0 (h / 2)) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 (h / 2))
          (fun r hr => (hψ_deriv r hr).continuousAt.continuousWithinAt)
          (fun r hr => (hψ_deriv r (interior_subset hr)).differentiableAt.differentiableWithinAt)
          (fun r hr => by
            rw [(hψ_deriv r (interior_subset hr)).deriv]
            have := (abs_le.mp (hg₂_le r (interior_subset hr))).2
            linarith only [this])
      intro s hs
      have h0 := hmono ⟨le_rfl, by linarith only [hh]⟩ hs hs.1
      have hψ0 : ψ 0 = 0 := by simp [ψ, g₁]; ring
      dsimp only [ψ] at h0; linarith only [h0, hψ0]
    have hlower : ∀ s ∈ Set.Icc 0 (h / 2), -(s ^ 2 * M₂) ≤ g₁ s := by
      let ψ : ℝ → ℝ := fun r => r ^ 2 * M₂ + g₁ r
      have hψ_deriv : ∀ r ∈ Set.Icc 0 (h / 2), HasDerivAt ψ (2 * r * M₂ + g₂ r) r := by
        intro r hr
        have hsq : HasDerivAt (fun t : ℝ => t ^ 2 * M₂) (2 * r * M₂) r := by
          have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r) r := by
            simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using hasDerivAt_pow 2 r
          exact h1.mul_const M₂
        exact hsq.add (hg₁_deriv r hr)
      have hmono : MonotoneOn ψ (Set.Icc 0 (h / 2)) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 (h / 2))
          (fun r hr => (hψ_deriv r hr).continuousAt.continuousWithinAt)
          (fun r hr => (hψ_deriv r (interior_subset hr)).differentiableAt.differentiableWithinAt)
          (fun r hr => by
            rw [(hψ_deriv r (interior_subset hr)).deriv]
            have := (abs_le.mp (hg₂_le r (interior_subset hr))).1
            linarith only [this])
      intro s hs
      have h0 := hmono ⟨le_rfl, by linarith only [hh]⟩ hs hs.1
      have hψ0 : ψ 0 = 0 := by simp [ψ, g₁]; ring
      dsimp only [ψ] at h0; linarith only [h0, hψ0]
    intro s hs; exact abs_le.mpr ⟨hlower s hs, hupper s hs⟩
  -- Step 3: `|g (h / 2)| ≤ ((h / 2)^3 / 3) * M₂ = (h^3 / 24) * M₂` via `monotoneOn_of_deriv_nonneg`!
  have hg_upper : g (h / 2) ≤ ((h / 2) ^ 3 / 3) * M₂ := by
    let φ : ℝ → ℝ := fun r => (r ^ 3 / 3) * M₂ - g r
    have hφ_deriv : ∀ r ∈ Set.Icc 0 (h / 2), HasDerivAt φ (r ^ 2 * M₂ - g₁ r) r := by
      intro r hr
      have hc : HasDerivAt (fun t : ℝ => (t ^ 3 / 3) * M₂) (r ^ 2 * M₂) r := by
        have h1 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * r ^ 2) r := by
          simpa only [Nat.cast_ofNat, Nat.reduceSub] using hasDerivAt_pow 3 r
        convert (h1.div_const 3).mul_const M₂ using 1; ring
      exact hc.sub (hg_deriv r hr)
    have hmono : MonotoneOn φ (Set.Icc 0 (h / 2)) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 (h / 2))
        (fun r hr => (hφ_deriv r hr).continuousAt.continuousWithinAt)
        (fun r hr => (hφ_deriv r (interior_subset hr)).differentiableAt.differentiableWithinAt)
        (fun r hr => by
          rw [(hφ_deriv r (interior_subset hr)).deriv]
          have := (abs_le.mp (hg₁_le r (interior_subset hr))).2
          linarith only [this])
    have h0 := hmono ⟨le_rfl, by linarith only [hh]⟩ ⟨by linarith only [hh], le_rfl⟩ (by linarith only [hh])
    have hφ0 : φ 0 = 0 := by simp [φ, g]
    rw [hφ0] at h0; dsimp only [φ] at h0; linarith only [h0]
  have hg_lower : -(((h / 2) ^ 3 / 3) * M₂) ≤ g (h / 2) := by
    let φ : ℝ → ℝ := fun r => (r ^ 3 / 3) * M₂ + g r
    have hφ_deriv : ∀ r ∈ Set.Icc 0 (h / 2), HasDerivAt φ (r ^ 2 * M₂ + g₁ r) r := by
      intro r hr
      have hc : HasDerivAt (fun t : ℝ => (t ^ 3 / 3) * M₂) (r ^ 2 * M₂) r := by
        have h1 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * r ^ 2) r := by
          simpa only [Nat.cast_ofNat, Nat.reduceSub] using hasDerivAt_pow 3 r
        convert (h1.div_const 3).mul_const M₂ using 1; ring
      exact hc.add (hg_deriv r hr)
    have hmono : MonotoneOn φ (Set.Icc 0 (h / 2)) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 (h / 2))
        (fun r hr => (hφ_deriv r hr).continuousAt.continuousWithinAt)
        (fun r hr => (hφ_deriv r (interior_subset hr)).differentiableAt.differentiableWithinAt)
        (fun r hr => by
          rw [(hφ_deriv r (interior_subset hr)).deriv]
          have := (abs_le.mp (hg₁_le r (interior_subset hr))).1
          linarith only [this])
    have h0 := hmono ⟨le_rfl, by linarith only [hh]⟩ ⟨by linarith only [hh], le_rfl⟩ (by linarith only [hh])
    have hφ0 : φ 0 = 0 := by simp [φ, g]
    rw [hφ0] at h0; dsimp only [φ] at h0; linarith only [h0]
  have hge_eq : g (h / 2) = F (z + h / 2) - F (z - h / 2) - h * f z := by dsimp only [g]; ring
  have hrhs_eq : ((h / 2) ^ 3 / 3) * M₂ = (h ^ 3 / 24) * M₂ := by ring
  rw [← hge_eq, ← hrhs_eq]
  exact abs_le.mpr ⟨hg_lower, hg_upper⟩

/-- Gaussian envelope grid-sum bound: for ANY `a : ℝ`, `σ ≥ 1`, and ANY `m_lo, m_hi : ℕ`,
`∑_{m ∈ Icc m_lo m_hi} exp(-((m - a) / σ)^2 / 8) ≤ 54 * σ`. -/
private lemma gaussian_envelope_grid_sum_le_be (a : ℝ) {σ : ℝ} (hσ : 1 ≤ σ) (m_lo m_hi : ℕ) :
    ∑ m ∈ Finset.Icc m_lo m_hi, Real.exp (-((((m : ℝ) - a) / σ) ^ 2 / 8)) ≤ 54 * σ := by
  have hσ_pos : 0 < σ := by linarith only [hσ]
  set S := Finset.Icc m_lo m_hi
  let idx : ℕ → ℕ := fun m => ⌊|(m : ℝ) - a| / σ⌋₊
  set R : ℕ := S.sup idx + 1
  -- Partition `S` by `r = idx m ∈ Finset.range R`!
  have hpart : ∑ m ∈ S, Real.exp (-((((m : ℝ) - a) / σ) ^ 2 / 8)) =
      ∑ r ∈ Finset.range R, ∑ m ∈ S.filter (fun m => idx m = r),
        Real.exp (-((((m : ℝ) - a) / σ) ^ 2 / 8)) := by
    rw [← Finset.sum_biUnion]
    · congr 1; ext m
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · intro hm
        exact ⟨idx m, Nat.lt_succ_of_le (Finset.le_sup (f := idx) hm), hm, rfl⟩
      · rintro ⟨_, _, hm, _⟩; exact hm
    · intro r₁ _ r₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro m hm1 hm2
      exact hne (by rw [← (Finset.mem_filter.mp hm1).2, (Finset.mem_filter.mp hm2).2])
  -- Each fiber `S.filter (idx m = r)` has cardinality `≤ 6 * σ` (in ℝ)!
  have hfiber_card : ∀ r : ℕ, ((S.filter (fun m => idx m = r)).card : ℝ) ≤ 6 * σ := by
    intro r
    -- Every `m` with `idx m = r` lies in `Icc ⌊a + r σ⌋₊ (⌊a + (r+1) σ⌋₊ + 1)` OR `Icc ⌊a - (r+1) σ⌋₊ (⌊a - r σ⌋₊ + 1)`!
    -- Even cleaner: split into `m ≥ a` (`A_r`) and `m < a` (`B_r`); each has diameter `< σ`, so card `≤ ⌈σ⌉₊ + 1 ≤ 3 σ`!
    set A_r := (S.filter (fun m => idx m = r)).filter (fun m : ℕ => a ≤ (m : ℝ))
    set B_r := (S.filter (fun m => idx m = r)).filter (fun m : ℕ => ¬ (a ≤ (m : ℝ)))
    have hsplit : (S.filter (fun m => idx m = r)).card = A_r.card + B_r.card := by
      have h := Finset.card_filter_add_card_filter_not (s := S.filter (fun m => idx m = r)) (fun m : ℕ => a ≤ (m : ℝ))
      have hB : B_r.card = ((S.filter (fun m => idx m = r)).filter (fun m : ℕ => ¬ (a ≤ (m : ℝ)))).card := rfl
      have hA : A_r.card = ((S.filter (fun m => idx m = r)).filter (fun m : ℕ => a ≤ (m : ℝ))).card := rfl
      omega
    have hdiam : ∀ T : Finset ℕ, (∀ m₁ ∈ T, ∀ m₂ ∈ T, ((m₁ : ℝ) - (m₂ : ℝ)) < σ) →
        (T.card : ℝ) ≤ 3 * σ := by
      intro T hT
      by_cases hne : T.Nonempty
      · set m₀ := T.min' hne
        have hsub : T ⊆ Finset.Icc m₀ (m₀ + ⌈σ⌉₊) := by
          intro m hm
          have hge : m₀ ≤ m := Finset.min'_le T m hm
          have hlt : (m : ℝ) - (m₀ : ℝ) < σ := hT m hm m₀ (Finset.min'_mem T hne)
          have hle_c : (m : ℝ) ≤ (m₀ : ℝ) + (⌈σ⌉₊ : ℝ) := by linarith only [hlt, Nat.le_ceil σ]
          exact Finset.mem_Icc.mpr ⟨hge, by exact_mod_cast hle_c⟩
        have hcard := Finset.card_le_card hsub
        rw [Nat.card_Icc] at hcard
        have hcardR : (T.card : ℝ) ≤ (⌈σ⌉₊ : ℝ) + 1 := by
          have : T.card ≤ ⌈σ⌉₊ + 1 := by omega
          exact_mod_cast this
        have hceil : (⌈σ⌉₊ : ℝ) < σ + 1 := Nat.ceil_lt_add_one (le_of_lt hσ_pos)
        linarith only [hcardR, hceil, hσ]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; positivity
    have hA : (A_r.card : ℝ) ≤ 3 * σ := hdiam A_r fun m₁ hm₁ m₂ hm₂ => by
      have ha1 := (Finset.mem_filter.mp hm₁).2
      have ha2 := (Finset.mem_filter.mp hm₂).2
      have hr1 : idx m₁ = r := (Finset.mem_filter.mp (Finset.mem_filter.mp hm₁).1).2
      have hr2 : idx m₂ = r := (Finset.mem_filter.mp (Finset.mem_filter.mp hm₂).1).2
      have h1 : ((m₁ : ℝ) - a) / σ < (r : ℝ) + 1 := by
        have := Nat.lt_floor_add_one (|(m₁ : ℝ) - a| / σ)
        dsimp only [idx] at hr1; rw [hr1, abs_of_nonneg (by linarith only [ha1])] at this; exact this
      have h2 : (r : ℝ) ≤ ((m₂ : ℝ) - a) / σ := by
        have := Nat.floor_le (div_nonneg (abs_nonneg ((m₂ : ℝ) - a)) (le_of_lt hσ_pos))
        dsimp only [idx] at hr2; rw [hr2, abs_of_nonneg (by linarith only [ha2])] at this; exact this
      have h1' := (div_lt_iff₀ hσ_pos).mp h1
      have h2' := (le_div_iff₀ hσ_pos).mp h2
      linarith only [h1', h2']
    have hB : (B_r.card : ℝ) ≤ 3 * σ := hdiam B_r fun m₁ hm₁ m₂ hm₂ => by
      have hb1 : (m₁ : ℝ) < a := lt_of_not_ge (Finset.mem_filter.mp hm₁).2
      have hb2 : (m₂ : ℝ) < a := lt_of_not_ge (Finset.mem_filter.mp hm₂).2
      have hr1 : idx m₁ = r := (Finset.mem_filter.mp (Finset.mem_filter.mp hm₁).1).2
      have hr2 : idx m₂ = r := (Finset.mem_filter.mp (Finset.mem_filter.mp hm₂).1).2
      have h1 : (r : ℝ) ≤ (a - (m₁ : ℝ)) / σ := by
        have := Nat.floor_le (div_nonneg (abs_nonneg ((m₁ : ℝ) - a)) (le_of_lt hσ_pos))
        dsimp only [idx] at hr1; rw [hr1, abs_of_neg (by linarith only [hb1]), neg_sub] at this; exact this
      have h2 : (a - (m₂ : ℝ)) / σ < (r : ℝ) + 1 := by
        have := Nat.lt_floor_add_one (|(m₂ : ℝ) - a| / σ)
        dsimp only [idx] at hr2; rw [hr2, abs_of_neg (by linarith only [hb2]), neg_sub] at this; exact this
      have h1' := (le_div_iff₀ hσ_pos).mp h1
      have h2' := (div_lt_iff₀ hσ_pos).mp h2
      linarith only [h1', h2']
    have hR : ((S.filter (fun m => idx m = r)).card : ℝ) = (A_r.card : ℝ) + (B_r.card : ℝ) := by
      exact_mod_cast hsplit
    linarith only [hR, hA, hB]
  -- On fiber `r`, `exp(-((m - a)/σ)^2 / 8) ≤ (8 / 9)^r`!
  have hfiber_val : ∀ r m, idx m = r → Real.exp (-((((m : ℝ) - a) / σ) ^ 2 / 8)) ≤ (8 / 9 : ℝ) ^ r := by
    intro r m hm
    have hfl : (r : ℝ) ≤ |(m : ℝ) - a| / σ := by
      have := Nat.floor_le (div_nonneg (abs_nonneg ((m : ℝ) - a)) (le_of_lt hσ_pos))
      dsimp only [idx] at hm; rwa [hm] at this
    have hsq_ge : (r : ℝ) ≤ (((m : ℝ) - a) / σ) ^ 2 := by
      have hr_le_sq : (r : ℝ) ≤ (r : ℝ) ^ 2 := by
        have : r ≤ r * r := Nat.le_mul_self r
        have hR : (r : ℝ) ≤ (r : ℝ) * (r : ℝ) := by exact_mod_cast this
        linarith only [hR, sq (r : ℝ)]
      have h1 : (r : ℝ) ^ 2 ≤ (|(m : ℝ) - a| / σ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg r) hfl 2
      have h2 : (|(m : ℝ) - a| / σ) ^ 2 = (((m : ℝ) - a) / σ) ^ 2 := by
        rw [div_pow, div_pow, sq_abs]
      linarith only [hr_le_sq, h1, h2]
    have hexp_le : Real.exp (-((((m : ℝ) - a) / σ) ^ 2 / 8)) ≤ (Real.exp (-(1 / 8 : ℝ))) ^ r := by
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr (by linarith only [hsq_ge])
    have he89 : Real.exp (-(1 / 8 : ℝ)) ≤ 8 / 9 := by
      have h1 : (9 / 8 : ℝ) ≤ Real.exp (1 / 8 : ℝ) := by
        have := Real.add_one_le_exp (1 / 8 : ℝ); linarith only [this]
      rw [Real.exp_neg, ← one_div]
      rw [div_le_div_iff₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 9)]
      linarith only [h1]
    exact le_trans hexp_le (pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) he89 r)
  rw [hpart]
  calc ∑ r ∈ Finset.range R, ∑ m ∈ S.filter (fun m => idx m = r), Real.exp (-((((m : ℝ) - a) / σ) ^ 2 / 8))
      ≤ ∑ r ∈ Finset.range R, (6 * σ) * (8 / 9 : ℝ) ^ r := by
        refine Finset.sum_le_sum fun r _ => ?_
        calc ∑ m ∈ S.filter (fun m => idx m = r), Real.exp (-((((m : ℝ) - a) / σ) ^ 2 / 8))
            ≤ ∑ _m ∈ S.filter (fun m => idx m = r), (8 / 9 : ℝ) ^ r :=
              Finset.sum_le_sum fun m hm => hfiber_val r m (Finset.mem_filter.mp hm).2
          _ = ((S.filter (fun m => idx m = r)).card : ℝ) * (8 / 9 : ℝ) ^ r := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (6 * σ) * (8 / 9 : ℝ) ^ r := mul_le_mul_of_nonneg_right (hfiber_card r) (by positivity)
    _ = (6 * σ) * ∑ r ∈ Finset.range R, (8 / 9 : ℝ) ^ r := (Finset.mul_sum _ _ _).symm
    _ ≤ (6 * σ) * 9 := by
        have hgeom : ∑ r ∈ Finset.range R, (8 / 9 : ℝ) ^ r ≤ 9 := by
          rw [geom_sum_eq (by norm_num : (8 / 9 : ℝ) ≠ 1)]
          have hrw : ((8 / 9 : ℝ) ^ R - 1) / ((8 / 9 : ℝ) - 1) = 9 - 9 * (8 / 9 : ℝ) ^ R := by ring
          rw [hrw]
          have hnn : 0 ≤ (8 / 9 : ℝ) ^ R := by positivity
          linarith only [hnn]
        exact mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = 54 * σ := by ring

/-- **Lattice-Sawtooth Conversion Lemma (`edgeworthContCorr_to_lattice_sawtooth`)**:
replacing `x_cc = (⌊μ + x σ⌋ + 1/2 - μ) / σ` in `edgeworthContCorrCDF` by the exact
1-term lattice-sawtooth `edgeworthCDF μ σ γ₃ k x` incurs at most `(1 / c_σ^2 + 3 / c_σ) / k` error! -/
theorem edgeworthContCorr_to_lattice_sawtooth {μ σ γ₃ c_σ : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hcσ : 0 < c_σ) (hσ_eq : σ = c_σ * Real.sqrt (k : ℝ)) (hγ : |γ₃| ≤ 4) (x : ℝ) :
    let m_int : ℤ := ⌊μ + x * σ⌋
    let x_cc : ℝ := ((m_int : ℝ) + 1 / 2 - μ) / σ
    |edgeworthContCorrCDF γ₃ k x_cc - edgeworthCDF μ σ γ₃ k x| ≤
      (1 / c_σ ^ 2 + 3 / c_σ) / (k : ℝ) := by
  intro m_int x_cc
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hrtk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hσ_pos : 0 < σ := by rw [hσ_eq]; positivity
  set θ : ℝ := Int.fract (μ + x * σ)
  have hθ0 : 0 ≤ θ := Int.fract_nonneg _
  have hθ1 : θ < 1 := Int.fract_lt_one _
  set Δ : ℝ := (1 / 2 - θ) / σ
  have hΔ_abs : |Δ| ≤ 1 / (2 * σ) := by
    dsimp only [Δ]; rw [abs_div, abs_of_pos hσ_pos, div_le_div_iff₀ hσ_pos (by positivity)]
    have h1 : |1 / 2 - θ| ≤ 1 / 2 := abs_le.mpr ⟨by linarith only [hθ1], by linarith only [hθ0]⟩
    nlinarith only [h1, hσ_pos]
  have hxcc_eq : x_cc = x + Δ := by
    dsimp only [x_cc, m_int, Δ, θ]
    have hfr : (⌊μ + x * σ⌋ : ℝ) = (μ + x * σ) - Int.fract (μ + x * σ) := by
      unfold Int.fract; ring
    rw [hfr]; field_simp [ne_of_gt hσ_pos]; ring
  -- Part A: `|gaussianCDF (x + Δ) - gaussianCDF x - Δ * gaussianPDF x| ≤ Δ^2 / 2`!
  have hgauss_t2 : |gaussianCDF (x + Δ) - gaussianCDF x - Δ * gaussianPDF x| ≤ Δ ^ 2 / 2 := by
    have hpdf_d : ∀ u : ℝ, |(-u) * gaussianPDF u| ≤ 1 := fun u => by
      rw [abs_mul, abs_neg, abs_of_pos (gaussianPDF_pos u)]
      unfold gaussianPDF
      have h1 : 1 / Real.sqrt (2 * Real.pi) ≤ 1 := by
        rw [div_le_one (Real.sqrt_pos.mpr (by positivity))]
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith only [Real.pi_gt_three])
      have h2 : |u| * Real.exp (-(u ^ 2 / 2)) ≤ 1 := by
        have hsq : |u| ≤ 1 + u ^ 2 / 2 := by nlinarith [sq_abs u, sq_nonneg (|u| - 1)]
        have hexp : 1 + u ^ 2 / 2 ≤ Real.exp (u ^ 2 / 2) := by
          have := Real.add_one_le_exp (u ^ 2 / 2); linarith only [this]
        have hle := le_trans hsq hexp
        have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt (Real.exp_pos (-(u ^ 2 / 2))))
        rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
      calc |u| * (1 / Real.sqrt (2 * Real.pi) * Real.exp (-(u ^ 2 / 2)))
          = (1 / Real.sqrt (2 * Real.pi)) * (|u| * Real.exp (-(u ^ 2 / 2))) := by ring
        _ ≤ 1 * 1 := mul_le_mul h1 h2 (by positivity) zero_le_one
        _ = 1 := one_mul 1
    by_cases hΔ0 : Δ = 0
    · rw [hΔ0]; simp
    · -- MVT on `φ(t) = gaussianCDF (x + t) - gaussianCDF x - t * gaussianPDF x` vs `t^2 / 2`!
      have h2nd_any : ∀ y t : ℝ, 0 ≤ t → |gaussianCDF (y + t) - gaussianCDF y - t * gaussianPDF y| ≤ t ^ 2 / 2 := by
        intro y t ht
        have hlip : ∀ s : ℝ, 0 ≤ s → |gaussianPDF (y + s) - gaussianPDF y| ≤ s := by
          intro s hs
          by_cases hs0 : s = 0
          · subst hs0; simp
          · have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
            obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope gaussianPDF (fun u => -u * gaussianPDF u)
              (show y < y + s by linarith only [hs_pos]) gaussianPDF_continuous.continuousOn
              (fun u _ => hasDerivAt_gaussianPDF u)
            rw [show y + s - y = s by ring, eq_div_iff (ne_of_gt hs_pos)] at hslope
            rw [← hslope, abs_mul, abs_of_pos hs_pos]
            calc |-c * gaussianPDF c| * s ≤ 1 * s := mul_le_mul_of_nonneg_right (hpdf_d c) (le_of_lt hs_pos)
              _ = s := one_mul s
        have hup : gaussianCDF (y + t) - gaussianCDF y - t * gaussianPDF y ≤ t ^ 2 / 2 := by
          let ψ : ℝ → ℝ := fun r => r ^ 2 / 2 - (gaussianCDF (y + r) - gaussianCDF y - r * gaussianPDF y)
          have hd : ∀ r, HasDerivAt ψ (r - (gaussianPDF (y + r) - gaussianPDF y)) r := fun r => by
            have h1 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) r r := by
              have ha : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by
                simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using hasDerivAt_pow 2 r
              convert ha.div_const 2 using 1; ring
            have h2 : HasDerivAt (fun s : ℝ => gaussianCDF (y + s)) (gaussianPDF (y + r)) r := by
              have ha : HasDerivAt (fun s : ℝ => y + s) 1 r := by simpa using (hasDerivAt_id r).const_add y
              simpa only [Function.comp_def, mul_one] using (hasDerivAt_gaussianCDF (y + r)).comp r ha
            have h3 : HasDerivAt (fun s : ℝ => s * gaussianPDF y) (gaussianPDF y) r := by
              simpa using (hasDerivAt_id r).mul_const (gaussianPDF y)
            convert h1.sub ((h2.sub_const (gaussianCDF y)).sub h3) using 1
          have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
            (fun r _ => (hd r).continuousAt.continuousWithinAt)
            (fun r _ => (hd r).differentiableAt.differentiableWithinAt)
            (fun r hr => by rw [(hd r).deriv]; have := (abs_le.mp (hlip r (interior_subset hr).1)).2; linarith only [this])
          have h0 := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
          have hψ0 : ψ 0 = 0 := by simp [ψ]
          rw [hψ0] at h0; dsimp only [ψ] at h0; linarith only [h0]
        have hlo : -(t ^ 2 / 2) ≤ gaussianCDF (y + t) - gaussianCDF y - t * gaussianPDF y := by
          let ψ : ℝ → ℝ := fun r => r ^ 2 / 2 + (gaussianCDF (y + r) - gaussianCDF y - r * gaussianPDF y)
          have hd : ∀ r, HasDerivAt ψ (r + (gaussianPDF (y + r) - gaussianPDF y)) r := fun r => by
            have h1 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) r r := by
              have ha : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by
                simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using hasDerivAt_pow 2 r
              convert ha.div_const 2 using 1; ring
            have h2 : HasDerivAt (fun s : ℝ => gaussianCDF (y + s)) (gaussianPDF (y + r)) r := by
              have ha : HasDerivAt (fun s : ℝ => y + s) 1 r := by simpa using (hasDerivAt_id r).const_add y
              simpa only [Function.comp_def, mul_one] using (hasDerivAt_gaussianCDF (y + r)).comp r ha
            have h3 : HasDerivAt (fun s : ℝ => s * gaussianPDF y) (gaussianPDF y) r := by
              simpa using (hasDerivAt_id r).mul_const (gaussianPDF y)
            convert h1.add ((h2.sub_const (gaussianCDF y)).sub h3) using 1
          have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
            (fun r _ => (hd r).continuousAt.continuousWithinAt)
            (fun r _ => (hd r).differentiableAt.differentiableWithinAt)
            (fun r hr => by rw [(hd r).deriv]; have := (abs_le.mp (hlip r (interior_subset hr).1)).1; linarith only [this])
          have h0 := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
          have hψ0 : ψ 0 = 0 := by simp [ψ]
          rw [hψ0] at h0; dsimp only [ψ] at h0; linarith only [h0]
        exact abs_le.mpr ⟨hlo, hup⟩
      rcases le_or_gt 0 Δ with hΔ_nn | hΔ_neg
      · exact h2nd_any x Δ hΔ_nn
      · have hneg_nn : 0 ≤ -Δ := by linarith only [hΔ_neg]
        have hr := h2nd_any (-x) (-Δ) hneg_nn
        rw [show -x + -Δ = -(x + Δ) by ring, gaussianCDF_neg, gaussianCDF_neg, gaussianPDF_neg] at hr
        have hrew : 1 - gaussianCDF (x + Δ) - (1 - gaussianCDF x) - -Δ * gaussianPDF x =
            -(gaussianCDF (x + Δ) - gaussianCDF x - Δ * gaussianPDF x) := by ring
        rw [hrew, abs_neg, neg_sq] at hr
        exact hr
  -- Part B: Lipschitz bound on `H(t) := (t^2 - 1) * gaussianPDF t`, `|H'(t)| = |(3 t - t^3) φ(t)| ≤ 8`!
  have hH_lip : |((x + Δ) ^ 2 - 1) * gaussianPDF (x + Δ) - (x ^ 2 - 1) * gaussianPDF x| ≤ 8 * |Δ| := by
    let H : ℝ → ℝ := fun s => (s ^ 2 - 1) * gaussianPDF s
    let H' : ℝ → ℝ := fun s => (3 * s - s ^ 3) * gaussianPDF s
    have hHd : ∀ s, HasDerivAt H (H' s) s := fun s => by
      have h1 : HasDerivAt (fun r : ℝ => r ^ 2 - 1) (2 * s) s := by
        have ha : HasDerivAt (fun r : ℝ => r ^ 2) (2 * s) s := by
          simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using hasDerivAt_pow 2 s
        exact ha.sub_const 1
      convert h1.mul (hasDerivAt_gaussianPDF s) using 1; dsimp only [H']; ring
    have hH'_bd : ∀ s, |H' s| ≤ 8 := fun s => by
      dsimp only [H']
      rw [abs_mul, abs_of_pos (gaussianPDF_pos s)]
      unfold gaussianPDF
      have h1 : 1 / Real.sqrt (2 * Real.pi) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) (by norm_num : (0 : ℝ) < 2)]
        have hsq : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi) := calc
          (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
          _ ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_le_sqrt (by linarith only [Real.pi_gt_three])
        linarith only [hsq]
      set u := s ^ 2 / 2
      have hu_nn : 0 ≤ u := by positivity
      have htri : |3 * s - s ^ 3| ≤ 3 * |s| + |s| ^ 3 := by
        calc |3 * s - s ^ 3| ≤ |3 * s| + |s ^ 3| := abs_sub _ _
          _ = 3 * |s| + |s| ^ 3 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_pow]
      have hs1 : |s| ≤ 1 + u := by dsimp only [u]; nlinarith [sq_abs s, sq_nonneg (|s| - 1)]
      have hs3 : |s| ^ 3 ≤ 1 + 4 * u ^ 2 := by
        have h4 : |s| ^ 4 = 4 * u ^ 2 := by
          dsimp only [u]; rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs]; ring
        have hle : |s| ^ 3 ≤ 1 + |s| ^ 4 := by
          by_cases h : |s| ≤ 1
          · have h1 : |s| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg s) h
            have h4' : 0 ≤ |s| ^ 4 := by positivity
            linarith only [h1, h4']
          · have hgt : 1 < |s| := lt_of_not_ge h
            have h1 : |s| ^ 3 ≤ |s| ^ 4 := pow_le_pow_right₀ (le_of_lt hgt) (by omega)
            linarith only [h1]
        linarith only [hle, h4]
      have hu0 : (1 : ℝ) ≤ Real.exp u := Real.one_le_exp hu_nn
      have hu1 := pow_le_factorial_mul_exp_be hu_nn 1
      have hu2 := pow_le_factorial_mul_exp_be hu_nn 2
      norm_num [Nat.factorial] at hu1 hu2
      have hpoly : |3 * s - s ^ 3| ≤ 16 * Real.exp u := by linarith only [htri, hs1, hs3, hu0, hu1, hu2]
      have hprod : |3 * s - s ^ 3| * Real.exp (-u) ≤ 16 := by
        have hmul := mul_le_mul_of_nonneg_right hpoly (le_of_lt (Real.exp_pos (-u)))
        rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul
      calc |3 * s - s ^ 3| * (1 / Real.sqrt (2 * Real.pi) * Real.exp (-u))
          = (1 / Real.sqrt (2 * Real.pi)) * (|3 * s - s ^ 3| * Real.exp (-u)) := by ring
        _ ≤ (1 / 2) * 16 := mul_le_mul h1 hprod (by positivity) (by norm_num)
        _ = 8 := by norm_num
    by_cases hΔ0 : Δ = 0
    · rw [hΔ0]; simp
    · rcases lt_or_gt_of_ne hΔ0 with hlt | hgt
      · have hcont : ContinuousOn H (Set.Icc (x + Δ) x) := fun s _ => (hHd s).continuousAt.continuousWithinAt
        obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope H H' (by linarith only [hlt]) hcont (fun s _ => hHd s)
        rw [show x - (x + Δ) = -Δ by ring, eq_div_iff (by linarith only [hlt])] at hslope
        have hrew : H (x + Δ) - H x = -(H x - H (x + Δ)) := by ring
        change |H (x + Δ) - H x| ≤ 8 * |Δ|
        rw [hrew, abs_neg, ← hslope, abs_mul, abs_neg]
        exact mul_le_mul_of_nonneg_right (hH'_bd c) (abs_nonneg Δ)
      · have hcont : ContinuousOn H (Set.Icc x (x + Δ)) := fun s _ => (hHd s).continuousAt.continuousWithinAt
        obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope H H' (by linarith only [hgt]) hcont (fun s _ => hHd s)
        rw [show x + Δ - x = Δ by ring, eq_div_iff (ne_of_gt hgt)] at hslope
        change |H (x + Δ) - H x| ≤ 8 * |Δ|
        rw [← hslope, abs_mul]
        exact mul_le_mul_of_nonneg_right (hH'_bd c) (abs_nonneg Δ)
  -- Combine Part A + Part B!
  unfold edgeworthContCorrCDF edgeworthCDF
  rw [hxcc_eq]
  have hrew : gaussianCDF (x + Δ) - γ₃ / (6 * Real.sqrt (k : ℝ)) * ((x + Δ) ^ 2 - 1) * gaussianPDF (x + Δ) -
      (gaussianCDF x + ((1 / 2 - Int.fract (μ + x * σ)) / σ - γ₃ / (6 * Real.sqrt (k : ℝ)) * (x ^ 2 - 1)) * gaussianPDF x) =
      (gaussianCDF (x + Δ) - gaussianCDF x - Δ * gaussianPDF x) -
      (γ₃ / (6 * Real.sqrt (k : ℝ))) * (((x + Δ) ^ 2 - 1) * gaussianPDF (x + Δ) - (x ^ 2 - 1) * gaussianPDF x) := by
    dsimp only [Δ, θ]; ring
  rw [hrew]
  have hpartA : Δ ^ 2 / 2 ≤ (1 / c_σ ^ 2) / (k : ℝ) := by
    have h1 : Δ ^ 2 ≤ (1 / (2 * σ)) ^ 2 := by
      rw [← sq_abs Δ]; exact pow_le_pow_left₀ (abs_nonneg Δ) hΔ_abs 2
    have hσ_sq : σ ^ 2 = c_σ ^ 2 * (k : ℝ) := by rw [hσ_eq, mul_pow, Real.sq_sqrt (le_of_lt hk_pos)]
    have h2 : (1 / (2 * σ)) ^ 2 / 2 = (1 / (8 * c_σ ^ 2)) / (k : ℝ) := by
      rw [div_pow, one_pow, mul_pow, hσ_sq]
      field_simp [ne_of_gt hcσ, ne_of_gt hk_pos]; ring
    have h3 : (1 / (8 * c_σ ^ 2)) / (k : ℝ) ≤ (1 / c_σ ^ 2) / (k : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hk_pos)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [sq_pos_of_pos hcσ]
    linarith only [h1, h2, h3]
  have hpartB : |γ₃ / (6 * Real.sqrt (k : ℝ))| * (8 * |Δ|) ≤ (3 / c_σ) / (k : ℝ) := by
    have h1 : |γ₃ / (6 * Real.sqrt (k : ℝ))| ≤ 4 / (6 * Real.sqrt (k : ℝ)) := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 6 * Real.sqrt (k : ℝ))]
      exact div_le_div_of_nonneg_right hγ (by positivity)
    have h2 : 8 * |Δ| ≤ 4 / σ := by
      calc 8 * |Δ| ≤ 8 * (1 / (2 * σ)) := mul_le_mul_of_nonneg_left hΔ_abs (by norm_num)
        _ = 4 / σ := by field_simp [ne_of_gt hσ_pos]; ring
    have hprod := mul_le_mul h1 h2 (by positivity) (by positivity)
    have h3 : (4 / (6 * Real.sqrt (k : ℝ))) * (4 / σ) = (8 / (3 * c_σ)) / (k : ℝ) := by
      rw [hσ_eq]
      have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt (le_of_lt hk_pos)
      calc (4 / (6 * Real.sqrt (k : ℝ))) * (4 / (c_σ * Real.sqrt (k : ℝ)))
          = 16 / (6 * c_σ * (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ))) := by ring
        _ = 16 / (6 * c_σ * (k : ℝ)) := by rw [hsq]
        _ = (8 / (3 * c_σ)) / (k : ℝ) := by field_simp [ne_of_gt hcσ, ne_of_gt hk_pos]; ring
    have h4 : (8 / (3 * c_σ)) / (k : ℝ) ≤ (3 / c_σ) / (k : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hk_pos)
      rw [div_le_div_iff₀ (by positivity) hcσ]; linarith only [hcσ]
    linarith only [hprod, h3, h4]
  calc |(gaussianCDF (x + Δ) - gaussianCDF x - Δ * gaussianPDF x) -
        γ₃ / (6 * Real.sqrt (k : ℝ)) * (((x + Δ) ^ 2 - 1) * gaussianPDF (x + Δ) - (x ^ 2 - 1) * gaussianPDF x)|
      ≤ |gaussianCDF (x + Δ) - gaussianCDF x - Δ * gaussianPDF x| +
        |γ₃ / (6 * Real.sqrt (k : ℝ)) * (((x + Δ) ^ 2 - 1) * gaussianPDF (x + Δ) - (x ^ 2 - 1) * gaussianPDF x)| :=
        abs_sub _ _
    _ ≤ Δ ^ 2 / 2 + |γ₃ / (6 * Real.sqrt (k : ℝ))| * (8 * |Δ|) := by
        rw [abs_mul]
        exact add_le_add hgauss_t2 (mul_le_mul_of_nonneg_left hH_lip (abs_nonneg _))
    _ ≤ (1 / c_σ ^ 2) / (k : ℝ) + (3 / c_σ) / (k : ℝ) := add_le_add hpartA hpartB
    _ = (1 / c_σ ^ 2 + 3 / c_σ) / (k : ℝ) := by ring

/-- **Universal Master Discrete-to-Edgeworth CDF Theorem (`discrete_edgeworth_cdf_of_local_expansion`)**:
converts ANY `O(exp(-z^2/8) / k^{3/2})` local Edgeworth expansion on a central window `[m_lo, m_hi]`
(with `O(1/k)` tails) into BOTH the continuity-corrected `O(1/k)` CDF bound AND the full
1-term lattice-sawtooth `O(1/k)` Edgeworth CDF bound across all `x ∈ ℝ`! -/
private lemma discrete_edgeworth_cdf_of_local_expansion
    {p : ℕ → ℝ} {F_disc : ℤ → ℝ} {μ σ γ₃ c_σ C_tail C_loc : ℝ} {k m_lo m_hi : ℕ}
    (hk : 1 ≤ k) (hcσ : 0 < c_σ) (hσ_eq : σ = c_σ * Real.sqrt (k : ℝ)) (hσ1 : 1 ≤ σ)
    (hγ : |γ₃| ≤ 4) (hCl : 0 ≤ C_loc) (hmlo_hi : m_lo ≤ m_hi)
    (hF_mono : Monotone F_disc)
    (hF_bounds : ∀ m : ℤ, 0 ≤ F_disc m ∧ F_disc m ≤ 1)
    (hF_step : ∀ m : ℕ, F_disc (m : ℤ) - F_disc ((m : ℤ) - 1) = p m)
    (hF_left : F_disc ((m_lo : ℤ) - 1) ≤ C_tail / (k : ℝ))
    (hF_right : 1 - F_disc (m_hi : ℤ) ≤ C_tail / (k : ℝ))
    (hE_left : ∀ m : ℤ, m < (m_lo : ℤ) →
      |edgeworthContCorrCDF γ₃ k (((m : ℝ) + 1 / 2 - μ) / σ)| ≤ C_tail / (k : ℝ))
    (hE_right : ∀ m : ℤ, (m_hi : ℤ) ≤ m →
      |1 - edgeworthContCorrCDF γ₃ k (((m : ℝ) + 1 / 2 - μ) / σ)| ≤ C_tail / (k : ℝ))
    (hloc : ∀ m ∈ Finset.Icc m_lo m_hi,
      |p m - (1 / σ) * edgeworthDensity γ₃ k (((m : ℝ) - μ) / σ)| ≤
        C_loc * Real.exp (-((((m : ℝ) - μ) / σ) ^ 2 / 8)) / ((k : ℝ) * Real.sqrt (k : ℝ))) :
    (∀ m : ℤ, |F_disc m - edgeworthContCorrCDF γ₃ k (((m : ℝ) + 1 / 2 - μ) / σ)| ≤
      (2 * C_tail + 54 * c_σ * C_loc + 3600 / c_σ ^ 2) / (k : ℝ)) ∧
    (∀ x : ℝ, |F_disc ⌊μ + x * σ⌋ - edgeworthCDF μ σ γ₃ k x| ≤
      (2 * C_tail + 54 * c_σ * C_loc + 3601 / c_σ ^ 2 + 3 / c_σ) / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hrtk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hσ_pos : 0 < σ := by linarith only [hσ1]
  set h : ℝ := 1 / σ
  have hh_pos : 0 < h := div_pos one_pos hσ_pos
  have hh_le1 : h ≤ 1 := (div_le_one hσ_pos).mpr hσ1
  obtain ⟨f₁, f₂, hf₁, hf₂, hf₂_bd⟩ := edgeworthDensity_deriv2_bound_be hγ hk
  -- First prove the continuity-corrected bound for every `m : ℤ`:
  have hcc : ∀ m : ℤ, |F_disc m - edgeworthContCorrCDF γ₃ k (((m : ℝ) + 1 / 2 - μ) / σ)| ≤
      (2 * C_tail + 54 * c_σ * C_loc + 3600 / c_σ ^ 2) / (k : ℝ) := by
    intro m
    have hC_extra_nn : 0 ≤ (54 * c_σ * C_loc + 3600 / c_σ ^ 2) / (k : ℝ) := by positivity
    by_cases hlt : m < (m_lo : ℤ)
    · have h1 : F_disc m ≤ C_tail / (k : ℝ) := le_trans (hF_mono (by omega)) hF_left
      have h0 : 0 ≤ F_disc m := (hF_bounds m).1
      have h2 := hE_left m hlt
      calc |F_disc m - edgeworthContCorrCDF γ₃ k (((m : ℝ) + 1 / 2 - μ) / σ)|
          ≤ |F_disc m| + |edgeworthContCorrCDF γ₃ k (((m : ℝ) + 1 / 2 - μ) / σ)| := abs_sub _ _
        _ ≤ C_tail / (k : ℝ) + C_tail / (k : ℝ) := by rw [abs_of_nonneg h0]; exact add_le_add h1 h2
        _ = (2 * C_tail) / (k : ℝ) := by ring
        _ ≤ (2 * C_tail + 54 * c_σ * C_loc + 3600 / c_σ ^ 2) / (k : ℝ) := by
            have : (2 * C_tail + 54 * c_σ * C_loc + 3600 / c_σ ^ 2) / (k : ℝ) =
                (2 * C_tail) / (k : ℝ) + (54 * c_σ * C_loc + 3600 / c_σ ^ 2) / (k : ℝ) := by ring
            linarith only [this, hC_extra_nn]
    · by_cases hge : (m_hi : ℤ) ≤ m
      · have h1 : 1 - F_disc m ≤ C_tail / (k : ℝ) := by
          have := hF_mono hge; linarith only [this, hF_right]
        have h0 : 0 ≤ 1 - F_disc m := by linarith only [(hF_bounds m).2]
        have h2 := hE_right m hge
        have hrew : F_disc m - edgeworthContCorrCDF γ₃ k (((m : ℝ) + 1 / 2 - μ) / σ) =
            (1 - edgeworthContCorrCDF γ₃ k (((m : ℝ) + 1 / 2 - μ) / σ)) - (1 - F_disc m) := by ring
        rw [hrew]
        calc |(1 - edgeworthContCorrCDF γ₃ k (((m : ℝ) + 1 / 2 - μ) / σ)) - (1 - F_disc m)|
            ≤ |1 - edgeworthContCorrCDF γ₃ k (((m : ℝ) + 1 / 2 - μ) / σ)| + |1 - F_disc m| := abs_sub _ _
          _ ≤ C_tail / (k : ℝ) + C_tail / (k : ℝ) := by rw [abs_of_nonneg h0]; exact add_le_add h2 h1
          _ = (2 * C_tail) / (k : ℝ) := by ring
          _ ≤ (2 * C_tail + 54 * c_σ * C_loc + 3600 / c_σ ^ 2) / (k : ℝ) := by
              have : (2 * C_tail + 54 * c_σ * C_loc + 3600 / c_σ ^ 2) / (k : ℝ) =
                  (2 * C_tail) / (k : ℝ) + (54 * c_σ * C_loc + 3600 / c_σ ^ 2) / (k : ℝ) := by ring
              linarith only [this, hC_extra_nn]
      · -- Central case: `m_lo ≤ m < m_hi`, write `m = (m_nat : ℤ)` and telescope over `Finset.Icc m_lo m_nat`!
        obtain ⟨m_nat, rfl⟩ : ∃ m_nat : ℕ, m = (m_nat : ℤ) := ⟨m.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
        have hlo_le : m_lo ≤ m_nat := by omega
        have hnat_le_hi : m_nat ≤ m_hi := by omega
        -- Exact telescoping of `F_disc` and `edgeworthContCorrCDF` over `j ∈ Finset.Icc m_lo m_nat`:
        have htel_gen : ∀ (G : ℤ → ℝ) (n : ℕ), m_lo ≤ n →
            G (n : ℤ) - G ((m_lo : ℤ) - 1) = ∑ j ∈ Finset.Icc m_lo n, (G (j : ℤ) - G ((j : ℤ) - 1)) := by
          intro G n hn
          induction n with
          | zero =>
            have h0 : m_lo = 0 := by omega
            subst h0; simp
          | succ n ih =>
            by_cases hEq : m_lo = n + 1
            · rw [hEq, Finset.Icc_self, Finset.sum_singleton]
            · have hle : m_lo ≤ n := by omega
              have hIcc : Finset.Icc m_lo (n + 1) = insert (n + 1) (Finset.Icc m_lo n) := by
                ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              have hnot : n + 1 ∉ Finset.Icc m_lo n := by simp only [Finset.mem_Icc]; omega
              rw [hIcc, Finset.sum_insert hnot, ← ih hle]
              push_cast; rw [add_sub_cancel_right]; ring
        have hF_tel : F_disc (m_nat : ℤ) - F_disc ((m_lo : ℤ) - 1) = ∑ j ∈ Finset.Icc m_lo m_nat, p j := by
          rw [htel_gen F_disc m_nat hlo_le]
          exact Finset.sum_congr rfl fun j _ => hF_step j
        let E_int : ℤ → ℝ := fun j => edgeworthContCorrCDF γ₃ k (((j : ℝ) + 1 / 2 - μ) / σ)
        have hE_tel : E_int (m_nat : ℤ) - E_int ((m_lo : ℤ) - 1) =
            ∑ j ∈ Finset.Icc m_lo m_nat, (E_int (j : ℤ) - E_int ((j : ℤ) - 1)) :=
          htel_gen E_int m_nat hlo_le
        -- Termwise error for every `j ∈ Finset.Icc m_lo m_nat ⊆ Finset.Icc m_lo m_hi`:
        have hterm : ∀ j ∈ Finset.Icc m_lo m_nat,
            |p j - (E_int (j : ℤ) - E_int ((j : ℤ) - 1))| ≤
              (C_loc / ((k : ℝ) * Real.sqrt (k : ℝ)) + 1600 / 24 * h ^ 3) *
                Real.exp (-((((j : ℝ) - μ) / σ) ^ 2 / 8)) := by
          intro j hj
          have hj_hi : j ∈ Finset.Icc m_lo m_hi :=
            Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, le_trans (Finset.mem_Icc.mp hj).2 hnat_le_hi⟩
          set z : ℝ := ((j : ℝ) - μ) / σ
          have hloc_j := hloc j hj_hi
          -- Midpoint Euler–Maclaurin bound on `[z - h/2, z + h/2]`:
          have hE_plus : ((j : ℝ) + 1 / 2 - μ) / σ = z + h / 2 := by
            dsimp only [z, h]; field_simp [ne_of_gt hσ_pos]; ring
          have hE_minus : ((((j : ℤ) - 1 : ℤ) : ℝ) + 1 / 2 - μ) / σ = z - h / 2 := by
            push_cast; dsimp only [z, h]; field_simp [ne_of_gt hσ_pos]; ring
          have hM₂_bd : ∀ u ∈ Set.Icc (z - h / 2) (z + h / 2),
              |f₂ u| ≤ 1600 * Real.exp (-(z ^ 2 / 8)) := by
            intro u hu
            have hdist : |u - z| ≤ 1 / 2 := abs_le.mpr ⟨by linarith only [hu.1, hh_le1], by linarith only [hu.2, hh_le1]⟩
            -- `z^2 / 2 - 1/2 ≤ u^2`, so `exp(-u^2 / 4) ≤ exp(1/8) * exp(-z^2 / 8) ≤ 2 * exp(-z^2 / 8)`!
            have hsq : z ^ 2 / 2 - 1 / 2 ≤ u ^ 2 := by
              have h1 : (u - z) ^ 2 ≤ 1 / 4 := by
                rw [← sq_abs (u - z)]
                calc |u - z| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdist 2
                  _ = 1 / 4 := by norm_num
              nlinarith [sq_nonneg (2 * u - z), h1]
            have hexp_u : Real.exp (-(u ^ 2 / 4)) ≤ 2 * Real.exp (-(z ^ 2 / 8)) := by
              have h1 : Real.exp (-(u ^ 2 / 4)) ≤ Real.exp (1 / 8 - z ^ 2 / 8) :=
                Real.exp_le_exp.mpr (by linarith only [hsq])
              rw [sub_eq_add_neg, Real.exp_add] at h1
              have he18 : Real.exp (1 / 8 : ℝ) ≤ 2 := by
                have hneg : 1 - (1 / 8 : ℝ) ≤ Real.exp (-(1 / 8 : ℝ)) := by
                  have := Real.add_one_le_exp (-(1 / 8 : ℝ)); linarith only [this]
                rw [Real.exp_neg] at hneg
                have hinv : Real.exp (1 / 8 : ℝ) ≤ 8 / 7 := by
                  have hpos := Real.exp_pos (1 / 8 : ℝ)
                  have hmul := mul_le_mul_of_nonneg_right hneg (le_of_lt hpos)
                  rw [inv_mul_cancel₀ (ne_of_gt hpos)] at hmul
                  linarith only [hmul]
                linarith only [hinv]
              exact le_trans h1 (mul_le_mul_of_nonneg_right he18 (le_of_lt (Real.exp_pos _)))
            have hfu := hf₂_bd u
            linarith only [hfu, hexp_u]
          have hmid := midpoint_euler_maclaurin_error hh_pos
            (fun u _ => hasDerivAt_edgeworthContCorrCDF γ₃ k u)
            (fun u _ => hf₁ u) (fun u _ => hf₂ u) hM₂_bd
          have hE_diff : E_int (j : ℤ) - E_int ((j : ℤ) - 1) =
              edgeworthContCorrCDF γ₃ k (z + h / 2) - edgeworthContCorrCDF γ₃ k (z - h / 2) := by
            dsimp only [E_int]; rw [Int.cast_natCast, hE_plus, hE_minus]
          rw [hE_diff]
          have htri : |p j - (edgeworthContCorrCDF γ₃ k (z + h / 2) - edgeworthContCorrCDF γ₃ k (z - h / 2))| ≤
              |p j - h * edgeworthDensity γ₃ k z| +
              |edgeworthContCorrCDF γ₃ k (z + h / 2) - edgeworthContCorrCDF γ₃ k (z - h / 2) - h * edgeworthDensity γ₃ k z| := by
            have hrw : p j - (edgeworthContCorrCDF γ₃ k (z + h / 2) - edgeworthContCorrCDF γ₃ k (z - h / 2)) =
                (p j - h * edgeworthDensity γ₃ k z) -
                (edgeworthContCorrCDF γ₃ k (z + h / 2) - edgeworthContCorrCDF γ₃ k (z - h / 2) - h * edgeworthDensity γ₃ k z) := by ring
            rw [hrw]; exact abs_sub _ _
          have hrhs_rew : (C_loc / ((k : ℝ) * Real.sqrt (k : ℝ)) + 1600 / 24 * h ^ 3) * Real.exp (-(z ^ 2 / 8)) =
              C_loc * Real.exp (-(z ^ 2 / 8)) / ((k : ℝ) * Real.sqrt (k : ℝ)) +
              (h ^ 3 / 24) * (1600 * Real.exp (-(z ^ 2 / 8))) := by ring
          rw [hrhs_rew]
          exact le_trans htri (add_le_add hloc_j hmid)
        -- Sum over `j ∈ Finset.Icc m_lo m_nat` and apply `gaussian_envelope_grid_sum_le_be`!
        have hsum_err : |(F_disc (m_nat : ℤ) - F_disc ((m_lo : ℤ) - 1)) -
            (E_int (m_nat : ℤ) - E_int ((m_lo : ℤ) - 1))| ≤
            (54 * c_σ * C_loc + 3600 / c_σ ^ 2) / (k : ℝ) := by
          rw [hF_tel, hE_tel, ← Finset.sum_sub_distrib]
          calc |∑ j ∈ Finset.Icc m_lo m_nat, (p j - (E_int (j : ℤ) - E_int ((j : ℤ) - 1)))|
              ≤ ∑ j ∈ Finset.Icc m_lo m_nat, |p j - (E_int (j : ℤ) - E_int ((j : ℤ) - 1))| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ j ∈ Finset.Icc m_lo m_nat,
                  (C_loc / ((k : ℝ) * Real.sqrt (k : ℝ)) + 1600 / 24 * h ^ 3) *
                    Real.exp (-((((j : ℝ) - μ) / σ) ^ 2 / 8)) := Finset.sum_le_sum hterm
            _ = (C_loc / ((k : ℝ) * Real.sqrt (k : ℝ)) + 1600 / 24 * h ^ 3) *
                  ∑ j ∈ Finset.Icc m_lo m_nat, Real.exp (-((((j : ℝ) - μ) / σ) ^ 2 / 8)) :=
                (Finset.mul_sum _ _ _).symm
            _ ≤ (C_loc / ((k : ℝ) * Real.sqrt (k : ℝ)) + 1600 / 24 * h ^ 3) * (54 * σ) :=
                mul_le_mul_of_nonneg_left (gaussian_envelope_grid_sum_le_be μ hσ1 m_lo m_nat) (by positivity)
            _ = (54 * c_σ * C_loc + 3600 / c_σ ^ 2) / (k : ℝ) := by
                dsimp only [h]; rw [hσ_eq]
                have hsq : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt (le_of_lt hk_pos)
                have h1 : C_loc / ((k : ℝ) * Real.sqrt (k : ℝ)) * (54 * (c_σ * Real.sqrt (k : ℝ))) =
                    54 * c_σ * C_loc / (k : ℝ) := by
                  field_simp [ne_of_gt hrtk_pos, ne_of_gt hk_pos]
                have h2 : 1600 / 24 * (1 / (c_σ * Real.sqrt (k : ℝ))) ^ 3 * (54 * (c_σ * Real.sqrt (k : ℝ))) =
                    (3600 / c_σ ^ 2) / (k : ℝ) := by
                  calc 1600 / 24 * (1 / (c_σ * Real.sqrt (k : ℝ))) ^ 3 * (54 * (c_σ * Real.sqrt (k : ℝ)))
                      = 3600 / (c_σ ^ 2 * Real.sqrt (k : ℝ) ^ 2) := by
                          field_simp [ne_of_gt hcσ, ne_of_gt hrtk_pos]; ring
                    _ = 3600 / (c_σ ^ 2 * (k : ℝ)) := by rw [hsq]
                    _ = (3600 / c_σ ^ 2) / (k : ℝ) := by field_simp [ne_of_gt hcσ, ne_of_gt hk_pos]
                rw [add_mul, h1, h2, add_div]
        have hF_lo_abs : |F_disc ((m_lo : ℤ) - 1)| ≤ C_tail / (k : ℝ) := by
          rw [abs_of_nonneg (hF_bounds _).1]; exact hF_left
        have hE_lo_abs : |E_int ((m_lo : ℤ) - 1)| ≤ C_tail / (k : ℝ) := hE_left ((m_lo : ℤ) - 1) (by omega)
        have hrew : F_disc (m_nat : ℤ) - E_int (m_nat : ℤ) =
            ((F_disc (m_nat : ℤ) - F_disc ((m_lo : ℤ) - 1)) - (E_int (m_nat : ℤ) - E_int ((m_lo : ℤ) - 1))) +
            F_disc ((m_lo : ℤ) - 1) - E_int ((m_lo : ℤ) - 1) := by ring
        change |F_disc (m_nat : ℤ) - E_int (m_nat : ℤ)| ≤ _
        rw [hrew]
        have htri : |((F_disc (m_nat : ℤ) - F_disc ((m_lo : ℤ) - 1)) - (E_int (m_nat : ℤ) - E_int ((m_lo : ℤ) - 1))) +
            F_disc ((m_lo : ℤ) - 1) - E_int ((m_lo : ℤ) - 1)| ≤
            |(F_disc (m_nat : ℤ) - F_disc ((m_lo : ℤ) - 1)) - (E_int (m_nat : ℤ) - E_int ((m_lo : ℤ) - 1))| +
            |F_disc ((m_lo : ℤ) - 1)| + |E_int ((m_lo : ℤ) - 1)| := by
          calc _ ≤ |((F_disc (m_nat : ℤ) - F_disc ((m_lo : ℤ) - 1)) - (E_int (m_nat : ℤ) - E_int ((m_lo : ℤ) - 1))) +
                    F_disc ((m_lo : ℤ) - 1)| + |E_int ((m_lo : ℤ) - 1)| := abs_sub _ _
            _ ≤ _ := by linarith only [abs_add_le ((F_disc (m_nat : ℤ) - F_disc ((m_lo : ℤ) - 1)) -
                (E_int (m_nat : ℤ) - E_int ((m_lo : ℤ) - 1))) (F_disc ((m_lo : ℤ) - 1))]
        have hsum_eq : (54 * c_σ * C_loc + 3600 / c_σ ^ 2) / (k : ℝ) + C_tail / (k : ℝ) + C_tail / (k : ℝ) =
            (2 * C_tail + 54 * c_σ * C_loc + 3600 / c_σ ^ 2) / (k : ℝ) := by ring
        linarith only [htri, hsum_err, hF_lo_abs, hE_lo_abs, hsum_eq]
  refine ⟨hcc, fun x => ?_⟩
  have h1 := hcc ⌊μ + x * σ⌋
  have h2 := edgeworthContCorr_to_lattice_sawtooth (μ := μ) hk hcσ hσ_eq hγ x
  have htri : |F_disc ⌊μ + x * σ⌋ - edgeworthCDF μ σ γ₃ k x| ≤
      |F_disc ⌊μ + x * σ⌋ - edgeworthContCorrCDF γ₃ k (((⌊μ + x * σ⌋ : ℝ) + 1 / 2 - μ) / σ)| +
      |edgeworthContCorrCDF γ₃ k (((⌊μ + x * σ⌋ : ℝ) + 1 / 2 - μ) / σ) - edgeworthCDF μ σ γ₃ k x| := by
    have hrw : F_disc ⌊μ + x * σ⌋ - edgeworthCDF μ σ γ₃ k x =
        (F_disc ⌊μ + x * σ⌋ - edgeworthContCorrCDF γ₃ k (((⌊μ + x * σ⌋ : ℝ) + 1 / 2 - μ) / σ)) +
        (edgeworthContCorrCDF γ₃ k (((⌊μ + x * σ⌋ : ℝ) + 1 / 2 - μ) / σ) - edgeworthCDF μ σ γ₃ k x) := by ring
    rw [hrw]; exact abs_add_le _ _
  have hsum_eq : (2 * C_tail + 54 * c_σ * C_loc + 3600 / c_σ ^ 2) / (k : ℝ) + (1 / c_σ ^ 2 + 3 / c_σ) / (k : ℝ) =
      (2 * C_tail + 54 * c_σ * C_loc + 3601 / c_σ ^ 2 + 3 / c_σ) / (k : ℝ) := by ring
  linarith only [htri, h1, h2, hsum_eq]

/-! ### Sub-block 2B: Pointwise `O(exp(-z^2/8) / (k √k))` Stirling–Edgeworth Local Expansions & Tail Bounds -/

/-- Universal 2nd-order Taylor bound for `exp a` valid for ALL `a ∈ ℝ` (pure 1D MVT):
`0 ≤ exp a - (1 + a) ≤ (1 / 2) * a^2 * exp (max 0 a)`. -/
private lemma exp_linear_rem_be (a : ℝ) :
    0 ≤ Real.exp a - (1 + a) ∧
    Real.exp a - (1 + a) ≤ (1 / 2) * a ^ 2 * Real.exp (max 0 a) := by
  have hlo : 0 ≤ Real.exp a - (1 + a) := by linarith only [Real.add_one_le_exp a]
  refine ⟨hlo, ?_⟩
  rcases le_or_gt 0 a with ha0 | ha0
  · rw [max_eq_right ha0]
    let g : ℝ → ℝ := fun t => Real.exp t - 1 - t - (1 / 2) * t ^ 2 * Real.exp a
    have hg_deriv : ∀ t ∈ Set.Icc 0 a,
        HasDerivAt g (Real.exp t - 1 - t * Real.exp a) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => Real.exp s - 1 - s) (Real.exp t - 1) t := by
        have ha : HasDerivAt (fun s : ℝ => Real.exp s - 1) (Real.exp t) t := (Real.hasDerivAt_exp t).sub_const 1
        exact ha.sub (hasDerivAt_id t)
      have h2 : HasDerivAt (fun s : ℝ => (1 / 2) * s ^ 2 * Real.exp a) (t * Real.exp a) t := by
        have hp : HasDerivAt (fun s : ℝ => (1 / 2) * s ^ 2) t t := by
          convert (hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ) using 1; norm_num; ring
        exact hp.mul_const (Real.exp a)
      exact h1.sub h2
    have hg_nonpos : ∀ t ∈ Set.Icc 0 a, Real.exp t - 1 - t * Real.exp a ≤ 0 := by
      intro t ht
      by_cases ht0 : t = 0
      · subst ht0; simp
      · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp ht_pos
          (Real.continuous_exp.continuousOn) (fun s _ => Real.hasDerivAt_exp s)
        rw [Real.exp_zero, sub_zero, eq_div_iff (ne_of_gt ht_pos)] at hslope
        have hce : Real.exp c ≤ Real.exp a := Real.exp_le_exp.mpr (le_trans (le_of_lt hc.2) ht.2)
        have hmul := mul_le_mul_of_nonneg_right hce (le_of_lt ht_pos)
        linarith only [hslope, hmul]
    by_cases ha_eq : a = 0
    · subst ha_eq; simp
    · have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha_eq)
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g
        (fun t => Real.exp t - 1 - t * Real.exp a) ha_pos
        (fun s hs => (hg_deriv s hs).continuousAt.continuousWithinAt)
        (fun s hs => hg_deriv s ⟨le_of_lt hs.1, le_of_lt hs.2⟩)
      have hg0 : g 0 = 0 := by simp [g]
      rw [hg0, sub_zero, sub_zero, eq_div_iff (ne_of_gt ha_pos)] at hslope
      have hcn := hg_nonpos c ⟨le_of_lt hc.1, le_of_lt hc.2⟩
      have hga : g a ≤ 0 := by nlinarith only [hslope, hcn, ha_pos]
      dsimp only [g] at hga; linarith only [hga]
  · rw [max_eq_left (le_of_lt ha0), Real.exp_zero, mul_one]
    set b : ℝ := -a
    have hb_pos : 0 < b := by linarith only [ha0]
    let g : ℝ → ℝ := fun t => Real.exp (-t) - 1 + t - (1 / 2) * t ^ 2
    have hg_deriv : ∀ t ∈ Set.Icc 0 b,
        HasDerivAt g (1 - Real.exp (-t) - t) t := by
      intro t _
      have he : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
        have hneg : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id t).neg
        simpa only [Function.comp_def, mul_neg, mul_one] using (Real.hasDerivAt_exp (-t)).comp t hneg
      have hp : HasDerivAt (fun s : ℝ => (1 / 2) * s ^ 2) t t := by
        convert (hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ) using 1; norm_num; ring
      have hsub1 : HasDerivAt (fun s : ℝ => Real.exp (-s) - 1) (-Real.exp (-t)) t := he.sub_const 1
      have hadd1 : HasDerivAt (fun s : ℝ => Real.exp (-s) - 1 + s) (-Real.exp (-t) + 1) t :=
        hsub1.add (hasDerivAt_id t)
      convert hadd1.sub hp using 1; ring
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun t => 1 - Real.exp (-t) - t) hb_pos
      (fun s hs => (hg_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs => hg_deriv s ⟨le_of_lt hs.1, le_of_lt hs.2⟩)
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0, sub_zero, sub_zero, eq_div_iff (ne_of_gt hb_pos)] at hslope
    have hcn : 1 - Real.exp (-c) - c ≤ 0 := by linarith only [Real.add_one_le_exp (-c)]
    have hgb : g b ≤ 0 := by nlinarith only [hslope, hcn, hb_pos]
    dsimp only [g, b] at hgb
    have hneg_neg : -(-a) = a := neg_neg a
    rw [hneg_neg] at hgb
    have hsq : (-a) ^ 2 = a ^ 2 := by ring
    linarith only [hgb, hsq]

/-- Elementary geometric decay bound `r^k ≤ (1 / (1 - r)) / k` for `0 ≤ r < 1`, `1 ≤ k`. -/
private lemma geom_pow_le_div_be {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {k : ℕ} (hk : 1 ≤ k) :
    r ^ k ≤ (1 / (1 - r)) / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h1mr : 0 < 1 - r := by linarith only [hr1]
  by_cases hr_eq : r = 0
  · subst hr_eq; rw [zero_pow (by omega)]; positivity
  · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_eq)
    have hinv_eq : r⁻¹ = 1 + (1 - r) / r := by field_simp [ne_of_gt hr_pos]; ring
    have hbern : 1 + (k : ℝ) * ((1 - r) / r) ≤ (r⁻¹) ^ k := by
      rw [hinv_eq]; exact one_add_mul_le_pow (by linarith only [div_nonneg (le_of_lt h1mr) hr0]) k
    have hge : (k : ℝ) * (1 - r) ≤ (r⁻¹) ^ k := by
      have hdiv : 1 - r ≤ (1 - r) / r := by
        rw [le_div_iff₀ hr_pos]; nlinarith only [hr1, h1mr]
      have hmul := mul_le_mul_of_nonneg_left hdiv (le_of_lt hk_pos)
      linarith only [hbern, hmul]
    rw [inv_pow] at hge
    have hrk_pos : 0 < r ^ k := pow_pos hr_pos k
    have hmul := mul_le_mul_of_nonneg_left hge (le_of_lt hrk_pos)
    rw [mul_inv_cancel₀ (ne_of_gt hrk_pos)] at hmul
    rw [le_div_iff₀ hk_pos, le_div_iff₀ h1mr]
    linarith only [hmul]

/-- Shared exponential tail bound for `edgeworthContCorrCDF`: for `|γ₃| ≤ 4`, `k ≥ 1`, `z ≥ 1`,
both `|1 - E(z)|` and `|E(-z)|` are `≤ 4 exp(-z^2 / 4)`. -/
private lemma edgeworthContCorrCDF_tails_be {γ₃ : ℝ} (hγ : |γ₃| ≤ 4) {k : ℕ} (hk : 1 ≤ k)
    {z : ℝ} (hz : 1 ≤ z) :
    |1 - edgeworthContCorrCDF γ₃ k z| ≤ 4 * Real.exp (-(z ^ 2 / 4)) ∧
    |edgeworthContCorrCDF γ₃ k (-z)| ≤ 4 * Real.exp (-(z ^ 2 / 4)) := by
  have hright : ∀ g : ℝ, |g| ≤ 4 → |1 - edgeworthContCorrCDF g k z| ≤ 4 * Real.exp (-(z ^ 2 / 4)) := by
    intro g hg
    unfold edgeworthContCorrCDF
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hrtk1 : (1 : ℝ) ≤ Real.sqrt (k : ℝ) := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (k : ℝ) := Real.sqrt_le_sqrt hk1
    have hgauss : |1 - gaussianCDF z| ≤ Real.exp (-(z ^ 2 / 4)) := by
      rw [abs_of_nonneg (by linarith only [(gaussianCDF_pos_and_lt_one z).2])]
      exact le_trans (one_sub_gaussianCDF_le hz) (Real.exp_le_exp.mpr (by nlinarith only [sq_nonneg z]))
    have hterm : |g / (6 * Real.sqrt (k : ℝ)) * (z ^ 2 - 1) * gaussianPDF z| ≤ 3 * Real.exp (-(z ^ 2 / 4)) := by
      rw [abs_mul, abs_mul, abs_of_pos (gaussianPDF_pos z)]
      have hpdf : gaussianPDF z ≤ Real.exp (-(z ^ 2 / 4)) * Real.exp (-(z ^ 2 / 4)) := by
        unfold gaussianPDF
        have h1 : 1 / Real.sqrt (2 * Real.pi) ≤ 1 := by
          rw [div_le_one (Real.sqrt_pos.mpr (by positivity))]
          calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
            _ ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_le_sqrt (by linarith only [Real.pi_gt_three])
        have h2 : Real.exp (-(z ^ 2 / 2)) = Real.exp (-(z ^ 2 / 4)) * Real.exp (-(z ^ 2 / 4)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [h2]
        exact le_trans (mul_le_mul_of_nonneg_right h1 (by positivity)) (one_mul _).le
      have hcoeff23 : |g / (6 * Real.sqrt (k : ℝ))| ≤ 2 / 3 := by
        rw [abs_div, abs_of_pos (by positivity : 0 < 6 * Real.sqrt (k : ℝ)), div_le_iff₀ (by positivity)]
        linarith only [hg, hrtk1]
      have hpoly4 : |z ^ 2 - 1| * Real.exp (-(z ^ 2 / 4)) ≤ 4 := by
        have hz2 : 1 ≤ z ^ 2 := by nlinarith only [hz]
        rw [abs_of_nonneg (by linarith only [hz2])]
        have hu := pow_mul_exp_neg_le_factorial_be (show (0 : ℝ) ≤ z ^ 2 / 4 by positivity) 1
        norm_num [Nat.factorial] at hu
        have hexp_pos : 0 < Real.exp (-(z ^ 2 / 4)) := Real.exp_pos _
        nlinarith only [hu, hexp_pos]
      have hprod : |g / (6 * Real.sqrt (k : ℝ))| * |z ^ 2 - 1| * gaussianPDF z ≤
          (2 / 3) * (4 * Real.exp (-(z ^ 2 / 4))) := by
        calc |g / (6 * Real.sqrt (k : ℝ))| * |z ^ 2 - 1| * gaussianPDF z
            ≤ (2 / 3) * |z ^ 2 - 1| * (Real.exp (-(z ^ 2 / 4)) * Real.exp (-(z ^ 2 / 4))) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_right hcoeff23 (abs_nonneg _)) hpdf
                (le_of_lt (gaussianPDF_pos z)) (by positivity)
          _ = (2 / 3) * ((|z ^ 2 - 1| * Real.exp (-(z ^ 2 / 4))) * Real.exp (-(z ^ 2 / 4))) := by ring
          _ ≤ (2 / 3) * (4 * Real.exp (-(z ^ 2 / 4))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpoly4 (le_of_lt (Real.exp_pos _))) (by norm_num)
      linarith only [hprod, Real.exp_pos (-(z ^ 2 / 4))]
    have hrw : 1 - (gaussianCDF z - g / (6 * Real.sqrt (k : ℝ)) * (z ^ 2 - 1) * gaussianPDF z) =
        (1 - gaussianCDF z) + g / (6 * Real.sqrt (k : ℝ)) * (z ^ 2 - 1) * gaussianPDF z := by ring
    rw [hrw]
    exact le_trans (abs_add_le _ _) (by linarith only [hgauss, hterm])
  refine ⟨hright γ₃ hγ, ?_⟩
  have hsymm : edgeworthContCorrCDF γ₃ k (-z) = 1 - edgeworthContCorrCDF (-γ₃) k z := by
    unfold edgeworthContCorrCDF
    rw [gaussianCDF_neg, gaussianPDF_neg]
    ring
  rw [hsymm]
  exact hright (-γ₃) (by rwa [abs_neg])

/-- Binary entropy quadratic excess bound on `|u| ≤ 1/2`:
`0 ≤ (1 + u) log (1 + u) + (1 - u) log (1 - u) - u^2 ≤ u^4`. -/
private lemma entropy_log_quad_bounds_be {u : ℝ} (hu : |u| ≤ 1 / 2) :
    0 ≤ (1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u) - u ^ 2 ∧
    (1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u) - u ^ 2 ≤ u ^ 4 := by
  suffices hpos : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 →
      0 ≤ (1 + x) * Real.log (1 + x) + (1 - x) * Real.log (1 - x) - x ^ 2 ∧
      (1 + x) * Real.log (1 + x) + (1 - x) * Real.log (1 - x) - x ^ 2 ≤ x ^ 4 by
    rcases le_or_gt 0 u with hu0 | hu0
    · exact hpos u hu0 (by rwa [abs_of_nonneg hu0] at hu)
    · have h := hpos (-u) (by linarith only [hu0]) (by rwa [abs_of_neg hu0] at hu)
      have heq1 : (1 + -u) * Real.log (1 + -u) + (1 - -u) * Real.log (1 - -u) - (-u) ^ 2 =
          (1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u) - u ^ 2 := by ring_nf
      have heq2 : (-u) ^ 4 = u ^ 4 := by ring
      rwa [heq1, heq2] at h
  intro x hx0 hx1
  let g : ℝ → ℝ := fun t => (1 + t) * Real.log (1 + t) + (1 - t) * Real.log (1 - t) - t ^ 2
  let g' : ℝ → ℝ := fun t => Real.log (1 + t) - Real.log (1 - t) - 2 * t
  have hdg : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt g (g' t) t := by
    intro t ht
    have ht1 : (1 : ℝ) + t ≠ 0 := by linarith only [ht.1]
    have ht2 : (1 : ℝ) - t ≠ 0 := by linarith only [ht.2]
    have h1 : HasDerivAt (fun s => (1 + s) * Real.log (1 + s))
        (1 * Real.log (1 + t) + (1 + t) * (1 / (1 + t))) t := by
      have ha : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by simpa using (hasDerivAt_id t).const_add 1
      exact ha.mul (by simpa using ha.log ht1)
    have h2 : HasDerivAt (fun s => (1 - s) * Real.log (1 - s))
        ((-1) * Real.log (1 - t) + (1 - t) * (-1 / (1 - t))) t := by
      have ha : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      exact ha.mul (by simpa using ha.log ht2)
    have h3 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    convert (h1.add h2).sub h3 using 1; dsimp only [g']; field_simp [ht1, ht2]; ring
  have hdg' : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt g' (2 * t ^ 2 / (1 - t ^ 2)) t := by
    intro t ht
    have ht1 : (1 : ℝ) + t ≠ 0 := by linarith only [ht.1]
    have ht2 : (1 : ℝ) - t ≠ 0 := by linarith only [ht.2]
    have h1 : HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + t)) t := by
      have ha : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by simpa using (hasDerivAt_id t).const_add 1
      simpa using ha.log ht1
    have h2 : HasDerivAt (fun s => Real.log (1 - s)) (-1 / (1 - t)) t := by
      have ha : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      simpa using ha.log ht2
    have h3 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
    convert (h1.sub h2).sub h3 using 1
    have hsq : (1 : ℝ) - t ^ 2 ≠ 0 := by nlinarith only [ht.1, ht.2]
    field_simp [ht1, ht2, hsq]; ring
  have hg'_bd : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), 0 ≤ g' t ∧ g' t ≤ 4 * t ^ 3 := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0; simp [g']
    · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      refine ⟨?_, ?_⟩
      · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g' (fun s => 2 * s ^ 2 / (1 - s ^ 2)) htpos
          (fun s hs => (hdg' s ⟨hs.1, le_trans hs.2 ht.2⟩).continuousAt.continuousWithinAt)
          (fun s hs => hdg' s ⟨le_of_lt hs.1, le_trans (le_of_lt hs.2) ht.2⟩)
        have hg'0 : g' 0 = 0 := by simp [g']
        rw [hg'0, sub_zero, sub_zero, eq_div_iff (ne_of_gt htpos)] at hslope
        have hpos_d : 0 ≤ 2 * c ^ 2 / (1 - c ^ 2) := div_nonneg (by positivity) (by nlinarith only [hc.1, hc.2, ht.2])
        nlinarith only [hslope, hpos_d, htpos]
      · let h : ℝ → ℝ := fun s => 4 * s ^ 3 - g' s
        have hdh : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt h (12 * s ^ 2 - 2 * s ^ 2 / (1 - s ^ 2)) s := by
          intro s hs
          convert ((hasDerivAt_pow 3 s).const_mul 4).sub (hdg' s hs) using 1; ring
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h (fun s => 12 * s ^ 2 - 2 * s ^ 2 / (1 - s ^ 2)) htpos
          (fun s hs => (hdh s ⟨hs.1, le_trans hs.2 ht.2⟩).continuousAt.continuousWithinAt)
          (fun s hs => hdh s ⟨le_of_lt hs.1, le_trans (le_of_lt hs.2) ht.2⟩)
        have hh0 : h 0 = 0 := by simp [h, g']
        rw [hh0, sub_zero, sub_zero, eq_div_iff (ne_of_gt htpos)] at hslope
        have hpos_d : 0 ≤ 12 * c ^ 2 - 2 * c ^ 2 / (1 - c ^ 2) := by
          have hc1 : 3 / 4 ≤ 1 - c ^ 2 := by nlinarith only [hc.1, hc.2, ht.2]
          have hdiv : 2 * c ^ 2 / (1 - c ^ 2) ≤ 12 * c ^ 2 := by
            rw [div_le_iff₀ (by linarith only [hc1])]; nlinarith only [sq_nonneg c, hc1]
          linarith only [hdiv]
        have hht : 0 ≤ h t := by nlinarith only [hslope, hpos_d, htpos]
        dsimp only [h] at hht; linarith only [hht]
  by_cases hx_eq : x = 0
  · subst hx_eq; simp
  · have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx_eq)
    refine ⟨?_, ?_⟩
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hxpos
        (fun s hs => (hdg s ⟨hs.1, le_trans hs.2 hx1⟩).continuousAt.continuousWithinAt)
        (fun s hs => hdg s ⟨le_of_lt hs.1, le_trans (le_of_lt hs.2) hx1⟩)
      have hg0 : g 0 = 0 := by simp [g]
      rw [hg0, sub_zero, sub_zero, eq_div_iff (ne_of_gt hxpos)] at hslope
      have hc0 := (hg'_bd c ⟨le_of_lt hc.1, le_trans (le_of_lt hc.2) hx1⟩).1
      nlinarith only [hslope, hc0, hxpos]
    · let q : ℝ → ℝ := fun s => s ^ 4 - g s
      have hdq : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt q (4 * s ^ 3 - g' s) s := by
        intro s hs
        convert (hasDerivAt_pow 4 s).sub (hdg s hs) using 1
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope q (fun s => 4 * s ^ 3 - g' s) hxpos
        (fun s hs => (hdq s ⟨hs.1, le_trans hs.2 hx1⟩).continuousAt.continuousWithinAt)
        (fun s hs => hdq s ⟨le_of_lt hs.1, le_trans (le_of_lt hs.2) hx1⟩)
      have hq0 : q 0 = 0 := by simp [q, g]
      rw [hq0, sub_zero, sub_zero, eq_div_iff (ne_of_gt hxpos)] at hslope
      have hc1 := (hg'_bd c ⟨le_of_lt hc.1, le_trans (le_of_lt hc.2) hx1⟩).2
      have hqx : 0 ≤ q x := by nlinarith only [hslope, hc1, hxpos]
      dsimp only [q] at hqx; linarith only [hqx]

/-- Pure-algebra quadratic approximation for `(1 + u)^(-3/2)` on `|u| ≤ 1/4`. -/
private lemma inv_pow_three_halves_approx_be {u : ℝ} (hu : |u| ≤ 1 / 4) :
    |1 / ((1 + u) * Real.sqrt (1 + u)) - (1 - 3 / 2 * u)| ≤ 10 * u ^ 2 := by
  have ha := abs_le.mp hu
  have h1u : 3 / 4 ≤ 1 + u := by linarith only [ha.1]
  have hs_pos : 0 < Real.sqrt (1 + u) := Real.sqrt_pos.mpr (by linarith only [h1u])
  have hs_ge : 1 / 2 ≤ Real.sqrt (1 + u) := by
    calc (1 / 2 : ℝ) = Real.sqrt ((1 / 2) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (1 + u) := Real.sqrt_le_sqrt (by linarith only [h1u])
  set s := Real.sqrt (1 + u)
  have hs2 : s ^ 2 = 1 + u := Real.sq_sqrt (by linarith only [h1u])
  have hs3_ge : 3 / 8 ≤ (1 + u) * s := by nlinarith only [h1u, hs_ge]
  have hlin_ge : 5 / 8 ≤ 1 - 3 / 2 * u := by linarith only [ha.2]
  have hden_ge : 1 ≤ (1 + u) * s * (1 - 3 / 2 * u) + 1 := by nlinarith only [hs3_ge, hlin_ge]
  have hsq_diff : ((1 + u) * s * (1 - 3 / 2 * u)) ^ 2 - 1 =
      u ^ 2 * (-15 / 4 - 5 / 4 * u + 15 / 4 * u ^ 2 + 9 / 4 * u ^ 3) := by
    have hpow : ((1 + u) * s) ^ 2 = (1 + u) ^ 3 := by rw [mul_pow, hs2]; ring
    calc ((1 + u) * s * (1 - 3 / 2 * u)) ^ 2 - 1
        = ((1 + u) * s) ^ 2 * (1 - 3 / 2 * u) ^ 2 - 1 := by ring
      _ = (1 + u) ^ 3 * (1 - 3 / 2 * u) ^ 2 - 1 := by rw [hpow]
      _ = u ^ 2 * (-15 / 4 - 5 / 4 * u + 15 / 4 * u ^ 2 + 9 / 4 * u ^ 3) := by ring
  have hnum_le : |((1 + u) * s * (1 - 3 / 2 * u)) ^ 2 - 1| ≤ 5 * u ^ 2 := by
    rw [hsq_diff, abs_mul, abs_of_nonneg (sq_nonneg u)]
    have hpoly : |-15 / 4 - 5 / 4 * u + 15 / 4 * u ^ 2 + 9 / 4 * u ^ 3| ≤ 5 := by
      have hu2 : 0 ≤ u ^ 2 ∧ u ^ 2 ≤ 1 / 16 := ⟨sq_nonneg u, by nlinarith only [ha.1, ha.2]⟩
      have hu3 : -(1 / 64 : ℝ) ≤ u ^ 3 ∧ u ^ 3 ≤ 1 / 64 := by
        constructor <;> nlinarith only [ha.1, ha.2, hu2.1, hu2.2]
      exact abs_le.mpr ⟨by linarith only [ha.1, ha.2, hu2.1, hu2.2, hu3.1, hu3.2],
        by linarith only [ha.1, ha.2, hu2.1, hu2.2, hu3.1, hu3.2]⟩
    have hmul := mul_le_mul_of_nonneg_left hpoly (sq_nonneg u)
    linarith only [hmul]
  have hid : 1 / ((1 + u) * s) - (1 - 3 / 2 * u) =
      -(((1 + u) * s * (1 - 3 / 2 * u)) ^ 2 - 1) /
        (((1 + u) * s) * ((1 + u) * s * (1 - 3 / 2 * u) + 1)) := by
    have hne1 : (1 + u) * s ≠ 0 := by linarith only [hs3_ge]
    have hne2 : (1 + u) * s * (1 - 3 / 2 * u) + 1 ≠ 0 := by linarith only [hden_ge]
    rw [eq_div_iff (mul_ne_zero hne1 hne2)]
    calc (1 / ((1 + u) * s) - (1 - 3 / 2 * u)) * (((1 + u) * s) * ((1 + u) * s * (1 - 3 / 2 * u) + 1))
        = (1 - (1 + u) * s * (1 - 3 / 2 * u)) * ((1 + u) * s * (1 - 3 / 2 * u) + 1) := by
            field_simp [hne1]
      _ = -(((1 + u) * s * (1 - 3 / 2 * u)) ^ 2 - 1) := by ring
  have hprod_ge : 1 / 2 ≤ ((1 + u) * s) * ((1 + u) * s * (1 - 3 / 2 * u) + 1) := by
    have hs3_ge2 : 1 / 2 ≤ (1 + u) * s := by
      have hsq : (1 / 2 : ℝ) ^ 2 ≤ ((1 + u) * s) ^ 2 := by
        rw [mul_pow, hs2]; nlinarith only [h1u]
      nlinarith only [hsq, hs3_ge]
    nlinarith only [hs3_ge2, hden_ge]
  have hprod_pos : 0 < ((1 + u) * s) * ((1 + u) * s * (1 - 3 / 2 * u) + 1) := by linarith only [hprod_ge]
  rw [hid, abs_div, abs_neg, abs_of_pos hprod_pos, div_le_iff₀ hprod_pos]
  nlinarith only [hnum_le, hprod_ge, sq_nonneg u]

/-- Pure-algebra quadratic approximation for `(1 - w)^(-1/2)` on `|w| ≤ 1/4`. -/
private lemma inv_sqrt_one_sub_approx_be {w : ℝ} (hw : |w| ≤ 1 / 4) :
    |1 / Real.sqrt (1 - w) - (1 + w / 2)| ≤ 2 * w ^ 2 := by
  have ha := abs_le.mp hw
  have h1w : 3 / 4 ≤ 1 - w := by linarith only [ha.2]
  set s := Real.sqrt (1 - w)
  have hs2 : s ^ 2 = 1 - w := Real.sq_sqrt (by linarith only [h1w])
  have hs_ge : 3 / 4 ≤ s := by
    calc (3 / 4 : ℝ) = Real.sqrt ((3 / 4) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (1 - w) := Real.sqrt_le_sqrt (by linarith only [h1w])
  have hlin_ge : 7 / 8 ≤ 1 + w / 2 := by linarith only [ha.1]
  have hden_ge : 3 / 2 ≤ s * (1 + w / 2) + 1 := by nlinarith only [hs_ge, hlin_ge]
  have hsq_diff : (s * (1 + w / 2)) ^ 2 - 1 = w ^ 2 * (-3 / 4 - w / 4) := by
    calc (s * (1 + w / 2)) ^ 2 - 1 = s ^ 2 * (1 + w / 2) ^ 2 - 1 := by ring
      _ = (1 - w) * (1 + w / 2) ^ 2 - 1 := by rw [hs2]
      _ = w ^ 2 * (-3 / 4 - w / 4) := by ring
  have hnum_le : |(s * (1 + w / 2)) ^ 2 - 1| ≤ w ^ 2 := by
    rw [hsq_diff, abs_mul, abs_of_nonneg (sq_nonneg w)]
    have hp : |-3 / 4 - w / 4| ≤ 1 := abs_le.mpr ⟨by linarith only [ha.2], by linarith only [ha.1]⟩
    nlinarith only [hp, sq_nonneg w]
  have hid : 1 / s - (1 + w / 2) = -((s * (1 + w / 2)) ^ 2 - 1) / (s * (s * (1 + w / 2) + 1)) := by
    have hne1 : s ≠ 0 := by linarith only [hs_ge]
    have hne2 : s * (1 + w / 2) + 1 ≠ 0 := by linarith only [hden_ge]
    rw [eq_div_iff (mul_ne_zero hne1 hne2)]
    calc (1 / s - (1 + w / 2)) * (s * (s * (1 + w / 2) + 1))
        = (1 - s * (1 + w / 2)) * (s * (1 + w / 2) + 1) := by field_simp [hne1]
      _ = -((s * (1 + w / 2)) ^ 2 - 1) := by ring
  have hprod_ge : 1 ≤ s * (s * (1 + w / 2) + 1) := by nlinarith only [hs_ge, hden_ge]
  have hprod_pos : 0 < s * (s * (1 + w / 2) + 1) := by linarith only [hprod_ge]
  rw [hid, abs_div, abs_neg, abs_of_pos hprod_pos, div_le_iff₀ hprod_pos]
  nlinarith only [hnum_le, hprod_ge, sq_nonneg w]

/-- **Map 1 (`T^k` Binomial) Local Stirling–Edgeworth Expansion (`O(exp(-z^2/4) / (k √k))`)**:
for ALL `k ≥ 16` and `m : ℕ` with `|2m - k| ≤ k / 2`,
`|compOddPMF k m - (1 / (√k / 2)) * edgeworthDensity compSkewness k z| ≤ 20 exp(-z^2/4) / (k √k)`. -/
private lemma compOddPMF_local_edgeworth_be {k m : ℕ} (hk : 16 ≤ k)
    (hm : |2 * (m : ℝ) - (k : ℝ)| ≤ (k : ℝ) / 2) :
    |compOddPMF k m - (1 / (Real.sqrt (k : ℝ) / 2)) *
        edgeworthDensity compSkewness k (((m : ℝ) - (k : ℝ) / 2) / (Real.sqrt (k : ℝ) / 2))| ≤
      20 * Real.exp (-((((m : ℝ) - (k : ℝ) / 2) / (Real.sqrt (k : ℝ) / 2)) ^ 2 / 4)) /
        ((k : ℝ) * Real.sqrt (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrtk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  set d : ℝ := 2 * (m : ℝ) - (k : ℝ)
  set u : ℝ := d / (k : ℝ)
  set z : ℝ := ((m : ℝ) - (k : ℝ) / 2) / (Real.sqrt (k : ℝ) / 2)
  have hz_eq : z = d / Real.sqrt (k : ℝ) := by
    dsimp only [z, d]; field_simp [ne_of_gt hrtk_pos]
  have hz2_eq : z ^ 2 = (k : ℝ) * u ^ 2 := by
    rw [hz_eq]; dsimp only [u]; rw [div_pow, div_pow, Real.sq_sqrt (le_of_lt hk_pos)]
    field_simp [ne_of_gt hk_pos]
  have hu_le : |u| ≤ 1 / 2 := by
    dsimp only [u]; rw [abs_div, abs_of_pos hk_pos, div_le_iff₀ hk_pos]; linarith only [hm]
  have hua := abs_le.mp hu_le
  have hm_eq : (m : ℝ) = (k : ℝ) / 2 * (1 + u) := by
    dsimp only [u, d]; field_simp [ne_of_gt hk_pos]; ring
  have hm_ge1 : 1 ≤ m := by
    have : (1 : ℝ) ≤ (m : ℝ) := by
      have hk16 : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      rw [hm_eq]; nlinarith only [hk16, hua.1]
    exact_mod_cast this
  have hmk : m ≤ k := by
    have : (m : ℝ) ≤ (k : ℝ) := by rw [hm_eq]; nlinarith only [hk_pos, hua.2]
    exact_mod_cast this
  have hkm_ge1 : 1 ≤ k - m := by
    have : (1 : ℝ) ≤ ((k - m : ℕ) : ℝ) := by
      rw [Nat.cast_sub hmk, hm_eq]
      have hk16 : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith only [hk16, hua.2]
    exact_mod_cast this
  have hkm_eq : ((k - m : ℕ) : ℝ) = (k : ℝ) / 2 * (1 - u) := by
    rw [Nat.cast_sub hmk, hm_eq]; ring
  have h1pu : 0 < 1 + u := by linarith only [hua.1]
  have h1mu : 0 < 1 - u := by linarith only [hua.2]
  have h1mu2 : 0 < 1 - u ^ 2 := by nlinarith only [h1pu, h1mu]
  -- Simplify target density to `G = (1 / √(π k / 2)) exp(-z^2 / 2)`:
  set G : ℝ := (1 / Real.sqrt (Real.pi * (k : ℝ) / 2)) * Real.exp (-(z ^ 2 / 2))
  have hG_eq : (1 / (Real.sqrt (k : ℝ) / 2)) * edgeworthDensity compSkewness k z = G := by
    unfold edgeworthDensity compSkewness gaussianPDF
    simp only [zero_div, zero_mul, add_zero, one_mul]
    dsimp only [G]
    have hcoeff : 1 / (Real.sqrt (k : ℝ) / 2) * (1 / Real.sqrt (2 * Real.pi)) =
        1 / Real.sqrt (Real.pi * (k : ℝ) / 2) := by
      have hsq : Real.sqrt (k : ℝ) * Real.sqrt (2 * Real.pi) = 2 * Real.sqrt (Real.pi * (k : ℝ) / 2) := by
        rw [← Real.sqrt_mul (le_of_lt hk_pos),
          show (k : ℝ) * (2 * Real.pi) = 4 * (Real.pi * (k : ℝ) / 2) by ring,
          Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      have hrt2pi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
      have hrtpik : 0 < Real.sqrt (Real.pi * (k : ℝ) / 2) := Real.sqrt_pos.mpr (by positivity)
      calc 1 / (Real.sqrt (k : ℝ) / 2) * (1 / Real.sqrt (2 * Real.pi))
          = 2 / (Real.sqrt (k : ℝ) * Real.sqrt (2 * Real.pi)) := by
              field_simp [ne_of_gt hrtk_pos, ne_of_gt hrt2pi]
        _ = 2 / (2 * Real.sqrt (Real.pi * (k : ℝ) / 2)) := by rw [hsq]
        _ = 1 / Real.sqrt (Real.pi * (k : ℝ) / 2) := by field_simp [ne_of_gt hrtpik]
    rw [← mul_assoc, hcoeff]
  rw [hG_eq]
  -- Exact log-ratio `L = log(compOddPMF k m) - log G` via Stirling:
  have hG_pos : 0 < G := by dsimp only [G]; positivity
  have hpmf_pos : 0 < compOddPMF k m := by
    unfold compOddPMF
    exact div_pos (Nat.cast_pos.mpr (Nat.choose_pos hmk)) (by positivity)
  set L : ℝ := Real.log (compOddPMF k m) - Real.log G
  have hpmf_eq : compOddPMF k m = G * Real.exp L := by
    dsimp only [L]; rw [Real.exp_sub, Real.exp_log hpmf_pos, Real.exp_log hG_pos]; field_simp [ne_of_gt hG_pos]
  have hlog_choose : Real.log (compOddPMF k m) =
      Real.log (k.factorial : ℝ) - Real.log (m.factorial : ℝ) -
      Real.log ((k - m).factorial : ℝ) - (k : ℝ) * Real.log 2 := by
    unfold compOddPMF
    have hch : (Nat.choose k m : ℝ) = (k.factorial : ℝ) / ((m.factorial : ℝ) * ((k - m).factorial : ℝ)) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial hmk
      have hcast : (Nat.choose k m : ℝ) * (m.factorial : ℝ) * ((k - m).factorial : ℝ) = (k.factorial : ℝ) := by
        exact_mod_cast hnat
      have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hkmf : ((k - m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - m))
      rw [eq_div_iff (mul_ne_zero hmf hkmf)]; linarith only [hcast]
    rw [Real.log_div (Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos hmk))) (by positivity),
      Real.log_pow, hch,
      Real.log_div (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
        (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - m)))),
      Real.log_mul (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - m)))]
    ring
  have hlog_G : Real.log G = -(1 / 2 : ℝ) * Real.log (Real.pi * (k : ℝ) / 2) - (k : ℝ) * u ^ 2 / 2 := by
    dsimp only [G]
    rw [Real.log_mul (by positivity) (ne_of_gt (Real.exp_pos _)), Real.log_exp, one_div,
      Real.log_inv, Real.log_sqrt (by positivity), hz2_eq]
    ring
  have hst_k := log_factorial_stirling_bounds (show 1 ≤ k by omega)
  have hst_m := log_factorial_stirling_bounds hm_ge1
  have hst_km := log_factorial_stirling_bounds hkm_ge1
  set R_k := Real.log (k.factorial : ℝ) -
      ((k : ℝ) * Real.log (k : ℝ) - (k : ℝ) + (1 / 2 : ℝ) * Real.log (2 * Real.pi * (k : ℝ)))
  set R_m := Real.log (m.factorial : ℝ) -
      ((m : ℝ) * Real.log (m : ℝ) - (m : ℝ) + (1 / 2 : ℝ) * Real.log (2 * Real.pi * (m : ℝ)))
  set R_km := Real.log ((k - m).factorial : ℝ) -
      (((k - m : ℕ) : ℝ) * Real.log ((k - m : ℕ) : ℝ) - ((k - m : ℕ) : ℝ) +
        (1 / 2 : ℝ) * Real.log (2 * Real.pi * ((k - m : ℕ) : ℝ)))
  set E_ent := (1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u) - u ^ 2
  have hL_exact : L = -((k : ℝ) / 2) * E_ent - (1 / 2 : ℝ) * Real.log (1 - u ^ 2) + (R_k - R_m - R_km) := by
    dsimp only [L, R_k, R_m, R_km, E_ent]
    rw [hlog_choose, hlog_G]
    have hlog_m : Real.log (m : ℝ) = Real.log (k : ℝ) - Real.log 2 + Real.log (1 + u) := by
      rw [hm_eq, Real.log_mul (by positivity) (ne_of_gt h1pu), Real.log_div (ne_of_gt hk_pos) (by norm_num)]
    have hlog_km : Real.log ((k - m : ℕ) : ℝ) = Real.log (k : ℝ) - Real.log 2 + Real.log (1 - u) := by
      rw [hkm_eq, Real.log_mul (by positivity) (ne_of_gt h1mu), Real.log_div (ne_of_gt hk_pos) (by norm_num)]
    have hlog_2pim : Real.log (2 * Real.pi * (m : ℝ)) = Real.log (Real.pi * (k : ℝ)) + Real.log (1 + u) := by
      rw [hm_eq, show 2 * Real.pi * ((k : ℝ) / 2 * (1 + u)) = (Real.pi * (k : ℝ)) * (1 + u) by ring,
        Real.log_mul (by positivity) (ne_of_gt h1pu)]
    have hlog_2pikm : Real.log (2 * Real.pi * ((k - m : ℕ) : ℝ)) = Real.log (Real.pi * (k : ℝ)) + Real.log (1 - u) := by
      rw [hkm_eq, show 2 * Real.pi * ((k : ℝ) / 2 * (1 - u)) = (Real.pi * (k : ℝ)) * (1 - u) by ring,
        Real.log_mul (by positivity) (ne_of_gt h1mu)]
    have hlog_2pik : Real.log (2 * Real.pi * (k : ℝ)) = Real.log 2 + Real.log (Real.pi * (k : ℝ)) := by
      rw [mul_assoc, Real.log_mul (by norm_num) (by positivity)]
    have hlog_pik2 : Real.log (Real.pi * (k : ℝ) / 2) = Real.log (Real.pi * (k : ℝ)) - Real.log 2 :=
      Real.log_div (by positivity) (by norm_num)
    have hlog_1mu2 : Real.log (1 - u ^ 2) = Real.log (1 + u) + Real.log (1 - u) := by
      rw [show 1 - u ^ 2 = (1 + u) * (1 - u) by ring, Real.log_mul (ne_of_gt h1pu) (ne_of_gt h1mu)]
    rw [hlog_2pim, hlog_2pikm, hlog_2pik, hlog_pik2, hlog_1mu2, hlog_m, hlog_km, hm_eq, hkm_eq]
    ring
  have hent := entropy_log_quad_bounds_be hu_le
  have hlog1mu2 : 0 ≤ -(1 / 2 : ℝ) * Real.log (1 - u ^ 2) ∧ -(1 / 2 : ℝ) * Real.log (1 - u ^ 2) ≤ u ^ 2 := by
    have h1 : Real.log (1 - u ^ 2) ≤ 0 := Real.log_nonpos (le_of_lt h1mu2) (by linarith only [sq_nonneg u])
    have h2 : -Real.log (1 - u ^ 2) ≤ (4 / 3 : ℝ) * u ^ 2 := by
      rw [← Real.log_inv]
      have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1mu2)
      have hfrac : (1 - u ^ 2)⁻¹ - 1 ≤ (4 / 3 : ℝ) * u ^ 2 := by
        have h34 : 3 / 4 ≤ 1 - u ^ 2 := by nlinarith only [hua.1, hua.2]
        have heq : (1 - u ^ 2)⁻¹ - 1 = u ^ 2 / (1 - u ^ 2) := by field_simp [ne_of_gt h1mu2]; ring
        rw [heq, div_le_iff₀ h1mu2]; nlinarith only [sq_nonneg u, h34]
      linarith only [hinv, hfrac]
    constructor <;> linarith only [h1, h2]
  have hR_upper : R_k - R_m - R_km ≤ 1 / (12 * (k : ℝ)) := by linarith only [hst_k.2, hst_m.1, hst_km.1]
  have hR_lower : -(1 / (k : ℝ)) ≤ R_k - R_m - R_km := by
    have hm_ge : (k : ℝ) / 4 ≤ (m : ℝ) := by rw [hm_eq]; nlinarith only [hua.1, hk_pos]
    have hkm_ge : (k : ℝ) / 4 ≤ ((k - m : ℕ) : ℝ) := by rw [hkm_eq]; nlinarith only [hua.2, hk_pos]
    have h1 : 1 / (12 * (m : ℝ)) ≤ 1 / (3 * (k : ℝ)) := one_div_le_one_div_of_le (by positivity) (by linarith only [hm_ge])
    have h2 : 1 / (12 * ((k - m : ℕ) : ℝ)) ≤ 1 / (3 * (k : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith only [hkm_ge])
    have h3 : 1 / (3 * (k : ℝ)) + 1 / (3 * (k : ℝ)) ≤ 1 / (k : ℝ) := by
      rw [← add_div, div_le_div_iff₀ (by positivity) hk_pos]; linarith only [hk_pos]
    linarith only [hst_k.1, hst_m.2, hst_km.2, h1, h2, h3]
  have hL_upper : L ≤ u ^ 2 + 1 / (12 * (k : ℝ)) := by
    rw [hL_exact]; have hE0 : 0 ≤ ((k : ℝ) / 2) * E_ent := mul_nonneg (by positivity) hent.1
    linarith only [hlog1mu2.2, hR_upper, hE0]
  have hL_lower : -(((k : ℝ) / 2) * u ^ 4 + 1 / (k : ℝ)) ≤ L := by
    rw [hL_exact]
    have hEu : ((k : ℝ) / 2) * E_ent ≤ ((k : ℝ) / 2) * u ^ 4 := mul_le_mul_of_nonneg_left hent.2 (by positivity)
    linarith only [hlog1mu2.1, hR_lower, hEu]
  -- Keep BOTH `1 / √(π k / 2) ≤ 1 / √k` AND the extra factor `exp(-z^2 / 4)`!
  have hinv_rt : 1 / Real.sqrt (Real.pi * (k : ℝ) / 2) ≤ 1 / Real.sqrt (k : ℝ) :=
    one_div_le_one_div_of_le hrtk_pos (Real.sqrt_le_sqrt (by nlinarith only [Real.pi_gt_three, hk_pos]))
  set y : ℝ := z ^ 2 / 4
  have hy_nn : 0 ≤ y := by positivity
  have hy1 := pow_mul_exp_neg_le_factorial_be hy_nn 1
  have hy2 := pow_mul_exp_neg_le_factorial_be hy_nn 2
  norm_num [Nat.factorial] at hy1 hy2
  have hG_split : G = (1 / Real.sqrt (Real.pi * (k : ℝ) / 2)) * Real.exp (-y) * Real.exp (-y) := by
    dsimp only [G, y]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [hpmf_eq, show G * Real.exp L - G = G * (Real.exp L - 1) by ring, abs_mul, abs_of_pos hG_pos]
  have hexp_abs : Real.exp (-y) * |Real.exp L - 1| ≤ 20 / (k : ℝ) := by
    rcases le_or_gt 0 L with hL0 | hL0
    · have hL_half : L ≤ 1 / 2 := by
        have hk16R : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith only [hua.1, hua.2]
        have h12k : 1 / (12 * (k : ℝ)) ≤ 1 / 12 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hk16R]
        linarith only [hL_upper, hu2, h12k]
      have hsub : |Real.exp L - 1| ≤ 2 * (u ^ 2 + 1 / (12 * (k : ℝ))) := by
        rw [abs_of_nonneg (by linarith only [Real.one_le_exp hL0])]
        have hrem := (exp_linear_rem_be L).2
        rw [max_eq_right hL0] at hrem
        have he_le2 : Real.exp L ≤ 2 := by
          have h1 : 1 - L ≤ Real.exp (-L) := by linarith only [Real.add_one_le_exp (-L)]
          rw [Real.exp_neg] at h1
          have hpos := Real.exp_pos L
          have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt hpos)
          rw [inv_mul_cancel₀ (ne_of_gt hpos)] at hmul
          nlinarith only [hmul, hL_half, hpos]
        have hle2L : Real.exp L - 1 ≤ 2 * L := by nlinarith only [hrem, he_le2, hL0, hL_half]
        linarith only [hle2L, hL_upper]
      have h1 : Real.exp (-y) * (2 * u ^ 2) ≤ 8 / (k : ℝ) := by
        rw [le_div_iff₀ hk_pos]
        have : Real.exp (-y) * (2 * u ^ 2) * (k : ℝ) = 8 * (y * Real.exp (-y)) := by
          dsimp only [y]; rw [hz2_eq]; ring
        linarith only [this, hy1]
      have h2 : Real.exp (-y) * (2 / (12 * (k : ℝ))) ≤ 1 / (k : ℝ) := by
        have he1 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hy_nn])
        have hle : 2 / (12 * (k : ℝ)) ≤ 1 / (k : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hk_pos]; linarith only [hk_pos]
        have hmul := mul_le_mul_of_nonneg_right he1 (show (0 : ℝ) ≤ 2 / (12 * (k : ℝ)) by positivity)
        linarith only [hmul, hle]
      calc Real.exp (-y) * |Real.exp L - 1|
          ≤ Real.exp (-y) * (2 * (u ^ 2 + 1 / (12 * (k : ℝ)))) :=
            mul_le_mul_of_nonneg_left hsub (le_of_lt (Real.exp_pos _))
        _ = Real.exp (-y) * (2 * u ^ 2) + Real.exp (-y) * (2 / (12 * (k : ℝ))) := by ring
        _ ≤ 8 / (k : ℝ) + 1 / (k : ℝ) := add_le_add h1 h2
        _ ≤ 20 / (k : ℝ) := by rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hk_pos)
    · have hsub : |Real.exp L - 1| ≤ (k : ℝ) / 2 * u ^ 4 + 1 / (k : ℝ) := by
        have he1 : Real.exp L ≤ 1 := Real.exp_le_one_iff.mpr (le_of_lt hL0)
        rw [abs_of_nonpos (by linarith only [he1])]
        linarith only [Real.add_one_le_exp L, hL_lower]
      have h1 : Real.exp (-y) * ((k : ℝ) / 2 * u ^ 4) ≤ 16 / (k : ℝ) := by
        rw [le_div_iff₀ hk_pos]
        have : Real.exp (-y) * ((k : ℝ) / 2 * u ^ 4) * (k : ℝ) = 8 * (y ^ 2 * Real.exp (-y)) := by
          dsimp only [y]; rw [hz2_eq]; ring
        linarith only [this, hy2]
      have h2 : Real.exp (-y) * (1 / (k : ℝ)) ≤ 1 / (k : ℝ) := by
        have he1 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hy_nn])
        have hmul := mul_le_mul_of_nonneg_right he1 (show (0 : ℝ) ≤ 1 / (k : ℝ) by positivity)
        linarith only [hmul]
      calc Real.exp (-y) * |Real.exp L - 1|
          ≤ Real.exp (-y) * ((k : ℝ) / 2 * u ^ 4 + 1 / (k : ℝ)) :=
            mul_le_mul_of_nonneg_left hsub (le_of_lt (Real.exp_pos _))
        _ = Real.exp (-y) * ((k : ℝ) / 2 * u ^ 4) + Real.exp (-y) * (1 / (k : ℝ)) := by ring
        _ ≤ 16 / (k : ℝ) + 1 / (k : ℝ) := add_le_add h1 h2
        _ ≤ 20 / (k : ℝ) := by rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hk_pos)
  calc G * |Real.exp L - 1|
      = (1 / Real.sqrt (Real.pi * (k : ℝ) / 2)) * (Real.exp (-y) * |Real.exp L - 1|) * Real.exp (-y) := by
        rw [hG_split]; ring
    _ ≤ (1 / Real.sqrt (k : ℝ)) * (20 / (k : ℝ)) * Real.exp (-y) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul hinv_rt hexp_abs (by positivity) (by positivity))
          (le_of_lt (Real.exp_pos _))
    _ = 20 * Real.exp (-y) / ((k : ℝ) * Real.sqrt (k : ℝ)) := by ring

/-- Pure-algebra Chernoff tail bounds for `compOddPMF` outside `[⌈k/4⌉₊, ⌊3k/4⌋₊]`: both tails `≤ 10 / k`. -/
private lemma compOddPMF_tails_be {k : ℕ} (hk : 16 ≤ k) :
    (∑ m ∈ (Finset.range (k + 1)).filter (fun m => 4 * m ≤ k), compOddPMF k m) ≤ 10 / (k : ℝ) ∧
    (∑ m ∈ (Finset.range (k + 1)).filter (fun m => 3 * k ≤ 4 * m), compOddPMF k m) ≤ 10 / (k : ℝ) := by
  have hright : (∑ m ∈ (Finset.range (k + 1)).filter (fun m => 3 * k ≤ 4 * m), compOddPMF k m) ≤ 10 / (k : ℝ) := by
    set t : ℝ := 6 / 5
    set u : ℝ := t ^ 4
    have hmgf : ∑ m ∈ Finset.range (k + 1), compOddPMF k m * u ^ m = ((1 + u) / 2) ^ k := by
      have hb := add_pow u (1 : ℝ) k
      simp only [one_pow, mul_one] at hb
      calc ∑ m ∈ Finset.range (k + 1), compOddPMF k m * u ^ m
          = (∑ m ∈ Finset.range (k + 1), u ^ m * (Nat.choose k m : ℝ)) / (2 : ℝ) ^ k := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun m _ => ?_
              unfold compOddPMF; ring
        _ = (u + 1) ^ k / (2 : ℝ) ^ k := by rw [← hb]
        _ = ((1 + u) / 2) ^ k := by rw [div_pow, add_comm]
    have hmarkov : (t ^ 3) ^ k * ∑ m ∈ (Finset.range (k + 1)).filter (fun m => 3 * k ≤ 4 * m), compOddPMF k m ≤
        ((1 + u) / 2) ^ k := by
      rw [Finset.mul_sum, ← hmgf]
      calc ∑ m ∈ (Finset.range (k + 1)).filter (fun m => 3 * k ≤ 4 * m), (t ^ 3) ^ k * compOddPMF k m
          ≤ ∑ m ∈ (Finset.range (k + 1)).filter (fun m => 3 * k ≤ 4 * m), compOddPMF k m * u ^ m := by
              refine Finset.sum_le_sum fun m hm => ?_
              have h4m : 3 * k ≤ 4 * m := (Finset.mem_filter.mp hm).2
              have hpow : (t ^ 3) ^ k ≤ u ^ m := by
                dsimp only [u]; rw [← pow_mul, ← pow_mul]
                exact pow_le_pow_right₀ (by norm_num [t] : (1 : ℝ) ≤ t) h4m
              rw [mul_comm (compOddPMF k m)]
              exact mul_le_mul_of_nonneg_right hpow (compOddPMF_nonneg k m)
        _ ≤ ∑ m ∈ Finset.range (k + 1), compOddPMF k m * u ^ m :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun m _ _ => mul_nonneg (compOddPMF_nonneg k m) (by positivity)
    have hdiv : ∑ m ∈ (Finset.range (k + 1)).filter (fun m => 3 * k ≤ 4 * m), compOddPMF k m ≤ (9 / 10 : ℝ) ^ k := by
      have ht3_pos : 0 < (t ^ 3) ^ k := by positivity
      have h1 := (le_div_iff₀' ht3_pos).mpr hmarkov
      rw [← div_pow] at h1
      have hrat : (1 + u) / 2 / t ^ 3 ≤ 9 / 10 := by dsimp only [u, t]; norm_num
      exact le_trans h1 (pow_le_pow_left₀ (by positivity) hrat k)
    have hgeom := geom_pow_le_div_be (r := 9 / 10) (by norm_num) (by norm_num) (show 1 ≤ k by omega)
    norm_num at hgeom
    exact le_trans hdiv hgeom
  refine ⟨?_, hright⟩
  have hbij : ∑ m ∈ (Finset.range (k + 1)).filter (fun m => 4 * m ≤ k), compOddPMF k m =
      ∑ m ∈ (Finset.range (k + 1)).filter (fun m => 3 * k ≤ 4 * m), compOddPMF k m := by
    refine Finset.sum_bij (fun m _ => k - m) ?_ ?_ ?_ ?_
    · intro m hm
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
      have h2 := (Finset.mem_filter.mp hm).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
    · intro a ha b hb hab
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      omega
    · intro b hb
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      have h2 := (Finset.mem_filter.mp hb).2
      exact ⟨k - b, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
    · intro m hm
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
      exact (compOddPMF_symm (by omega : m ≤ k)).symm
  rw [hbij]; exact hright

/-- **Map 2 (`S^k` Negative Binomial `syrSumProb`) Local Stirling–Edgeworth Expansion**:
for ALL `k ≥ 64` and `M : ℕ` with `|M - 2k| ≤ k / 2`,
`|syrSumProb k M - (1 / √(2k)) edgeworthDensity syrSkewness k z| ≤ 500 exp(-z^2/8) / (k √k)`. -/
private lemma syrSumProb_local_edgeworth_be {k M : ℕ} (hk : 64 ≤ k)
    (hM : |(M : ℝ) - 2 * (k : ℝ)| ≤ (k : ℝ) / 2) :
    |syrSumProb k M - (1 / Real.sqrt (2 * (k : ℝ))) *
        edgeworthDensity syrSkewness k (((M : ℝ) - 2 * (k : ℝ)) / Real.sqrt (2 * (k : ℝ)))| ≤
      500 * Real.exp (-((((M : ℝ) - 2 * (k : ℝ)) / Real.sqrt (2 * (k : ℝ))) ^ 2 / 8)) /
        ((k : ℝ) * Real.sqrt (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrtk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hrt2k_pos : 0 < Real.sqrt (2 * (k : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hMa := abs_le.mp hM
  have hM_lo : (3 / 2 : ℝ) * (k : ℝ) ≤ (M : ℝ) := by linarith only [hMa.1]
  have hM_hi : (M : ℝ) ≤ (5 / 2 : ℝ) * (k : ℝ) := by linarith only [hMa.2]
  have hM16 : 16 ≤ M := by
    have : (16 : ℝ) ≤ (M : ℝ) := by
      have hk64 : (64 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith only [hM_lo, hk64]
    exact_mod_cast this
  have hkM : k ≤ M := by
    have : (k : ℝ) ≤ (M : ℝ) := by linarith only [hM_lo, hk_pos]
    exact_mod_cast this
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith only [hM_lo, hk_pos]
  set z : ℝ := ((M : ℝ) - 2 * (k : ℝ)) / Real.sqrt (2 * (k : ℝ))
  set u : ℝ := ((M : ℝ) - 2 * (k : ℝ)) / (2 * (k : ℝ))
  have hu_le : |u| ≤ 1 / 4 := by
    dsimp only [u]; rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (k : ℝ)),
      div_le_iff₀ (by positivity)]
    linarith only [hM]
  have hua := abs_le.mp hu_le
  have hM_eq : (M : ℝ) = 2 * (k : ℝ) * (1 + u) := by
    dsimp only [u]; field_simp [ne_of_gt hk_pos]; ring
  have hz_u : z = Real.sqrt (2 * (k : ℝ)) * u := by
    dsimp only [z, u]
    have hsq : Real.sqrt (2 * (k : ℝ)) * Real.sqrt (2 * (k : ℝ)) = 2 * (k : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    rw [div_eq_iff (ne_of_gt hrt2k_pos)]
    calc (M : ℝ) - 2 * (k : ℝ) = ((M : ℝ) - 2 * (k : ℝ)) / (2 * (k : ℝ)) * (2 * (k : ℝ)) := by
          field_simp [ne_of_gt hk_pos]
      _ = ((M : ℝ) - 2 * (k : ℝ)) / (2 * (k : ℝ)) * (Real.sqrt (2 * (k : ℝ)) * Real.sqrt (2 * (k : ℝ))) := by rw [hsq]
      _ = Real.sqrt (2 * (k : ℝ)) * (((M : ℝ) - 2 * (k : ℝ)) / (2 * (k : ℝ))) * Real.sqrt (2 * (k : ℝ)) := by ring
  have hz2_u : z ^ 2 = 2 * (k : ℝ) * u ^ 2 := by
    rw [hz_u, mul_pow, Real.sq_sqrt (by positivity)]
  -- Step 1: Exact identity `syrSumProb k M = (k / M) * compOddPMF M k`!
  have hsyr_eq : syrSumProb k M = ((k : ℝ) / (M : ℝ)) * compOddPMF M k := by
    unfold syrSumProb compOddPMF
    have hk0 : k ≠ 0 := by omega
    have hnot : ¬ (M < k) := by omega
    simp only [hk0, hnot, ↓reduceIte]
    have hch : (M : ℝ) * (Nat.choose (M - 1) (k - 1) : ℝ) = (Nat.choose M k : ℝ) * (k : ℝ) := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (show k - 1 ≤ M - 1 by omega)
      have h2 := Nat.choose_mul_factorial_mul_factorial hkM
      have hsub : M - 1 - (k - 1) = M - k := by omega
      rw [hsub] at h1
      have hMf : M.factorial = M * (M - 1).factorial := by
        cases M with
        | zero => omega
        | succ m => exact Nat.factorial_succ m
      have hkf : k.factorial = k * (k - 1).factorial := by
        cases k with
        | zero => omega
        | succ j => exact Nat.factorial_succ j
      have hnat : M * Nat.choose (M - 1) (k - 1) * (k - 1).factorial * (M - k).factorial =
          Nat.choose M k * k * (k - 1).factorial * (M - k).factorial := by
        calc M * Nat.choose (M - 1) (k - 1) * (k - 1).factorial * (M - k).factorial
            = M * (Nat.choose (M - 1) (k - 1) * (k - 1).factorial * (M - k).factorial) := by ring
          _ = M * (M - 1).factorial := by rw [h1]
          _ = M.factorial := hMf.symm
          _ = Nat.choose M k * k.factorial * (M - k).factorial := h2.symm
          _ = Nat.choose M k * (k * (k - 1).factorial) * (M - k).factorial := by rw [hkf]
          _ = Nat.choose M k * k * (k - 1).factorial * (M - k).factorial := by ring
      have hfac_pos : 0 < (k - 1).factorial * (M - k).factorial :=
        Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
      have hmul_eq : M * Nat.choose (M - 1) (k - 1) * ((k - 1).factorial * (M - k).factorial) =
          Nat.choose M k * k * ((k - 1).factorial * (M - k).factorial) := by linarith only [hnat]
      exact_mod_cast Nat.eq_of_mul_eq_mul_right hfac_pos hmul_eq
    have h2M : (1 / 2 : ℝ) ^ M = 1 / (2 : ℝ) ^ M := by rw [one_div, inv_pow, one_div]
    rw [h2M]
    have hMne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
    have h2ne : (2 : ℝ) ^ M ≠ 0 := by positivity
    calc (Nat.choose (M - 1) (k - 1) : ℝ) * (1 / (2 : ℝ) ^ M)
        = ((M : ℝ) * (Nat.choose (M - 1) (k - 1) : ℝ)) / ((M : ℝ) * (2 : ℝ) ^ M) := by
            field_simp [hMne, h2ne]
      _ = ((Nat.choose M k : ℝ) * (k : ℝ)) / ((M : ℝ) * (2 : ℝ) ^ M) := by rw [hch]
      _ = (k : ℝ) / (M : ℝ) * ((Nat.choose M k : ℝ) / (2 : ℝ) ^ M) := by ring
  -- Step 2: Apply `compOddPMF_local_edgeworth_be` at `(M, k)`!
  have hbin_cond : |2 * (k : ℝ) - (M : ℝ)| ≤ (M : ℝ) / 2 := by
    rw [abs_sub_comm]; linarith only [hM, hM_lo]
  have hbin_loc := compOddPMF_local_edgeworth_be hM16 hbin_cond
  set z_M : ℝ := ((k : ℝ) - (M : ℝ) / 2) / (Real.sqrt (M : ℝ) / 2)
  set G_M : ℝ := ((k : ℝ) / (M : ℝ)) *
      ((1 / (Real.sqrt (M : ℝ) / 2)) * edgeworthDensity compSkewness M z_M)
  have hstep1 : |syrSumProb k M - G_M| ≤ 20 * Real.exp (-(z ^ 2 / 8)) / ((k : ℝ) * Real.sqrt (k : ℝ)) := by
    rw [hsyr_eq]
    dsimp only [G_M]
    rw [← mul_sub, abs_mul, abs_of_pos (div_pos hk_pos hM_pos)]
    have hkm_le : (k : ℝ) / (M : ℝ) ≤ 1 := (div_le_one hM_pos).mpr (by linarith only [hM_lo, hk_pos])
    have hM_ge_k : (k : ℝ) ≤ (M : ℝ) := by linarith only [hM_lo, hk_pos]
    have hden_le : (k : ℝ) * Real.sqrt (k : ℝ) ≤ (M : ℝ) * Real.sqrt (M : ℝ) :=
      mul_le_mul hM_ge_k (Real.sqrt_le_sqrt hM_ge_k) (by positivity) (by positivity)
    have hzM2 : z ^ 2 / 8 ≤ z_M ^ 2 / 4 := by
      have hsq : z_M ^ 2 = ((M : ℝ) - 2 * (k : ℝ)) ^ 2 / (M : ℝ) := by
        dsimp only [z_M]
        have hrtM : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_pos
        rw [div_pow, div_pow, Real.sq_sqrt (le_of_lt hM_pos)]
        field_simp [ne_of_gt hM_pos]; ring
      have hzsq : z ^ 2 = ((M : ℝ) - 2 * (k : ℝ)) ^ 2 / (2 * (k : ℝ)) := by
        dsimp only [z]; rw [div_pow, Real.sq_sqrt (by positivity)]
      rw [hsq, hzsq]
      have h1 : ((M : ℝ) - 2 * (k : ℝ)) ^ 2 / (2 * (k : ℝ)) / 8 =
          ((M : ℝ) - 2 * (k : ℝ)) ^ 2 / (16 * (k : ℝ)) := by ring
      have h2 : ((M : ℝ) - 2 * (k : ℝ)) ^ 2 / (M : ℝ) / 4 =
          ((M : ℝ) - 2 * (k : ℝ)) ^ 2 / (4 * (M : ℝ)) := by ring
      rw [h1, h2]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith only [hM_hi, hk_pos])
    calc (k : ℝ) / (M : ℝ) * |compOddPMF M k - (1 / (Real.sqrt (M : ℝ) / 2)) * edgeworthDensity compSkewness M z_M|
        ≤ 1 * (20 * Real.exp (-(z_M ^ 2 / 4)) / ((M : ℝ) * Real.sqrt (M : ℝ))) :=
          mul_le_mul hkm_le hbin_loc (abs_nonneg _) zero_le_one
      _ = 20 * Real.exp (-(z_M ^ 2 / 4)) / ((M : ℝ) * Real.sqrt (M : ℝ)) := one_mul _
      _ ≤ 20 * Real.exp (-(z ^ 2 / 8)) / ((k : ℝ) * Real.sqrt (k : ℝ)) :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hzM2])) (by norm_num))
            (by positivity) hden_le
  -- Step 3: Compare `G_M` with `E := (1 / √(2k)) * edgeworthDensity syrSkewness k z`!
  set E : ℝ := (1 / Real.sqrt (2 * (k : ℝ))) * edgeworthDensity syrSkewness k z
  have h1pu_pos : 0 < 1 + u := by linarith only [hua.1]
  set P : ℝ := 1 / ((1 + u) * Real.sqrt (1 + u))
  set A : ℝ := (z ^ 2 / 2) * (u / (1 + u))
  have hGM_fact : G_M = (1 / Real.sqrt (2 * (k : ℝ))) * gaussianPDF z * (P * Real.exp A) := by
    dsimp only [G_M, P, A]
    unfold edgeworthDensity compSkewness gaussianPDF
    simp only [zero_div, zero_mul, add_zero, one_mul]
    have hrtM : Real.sqrt (M : ℝ) = Real.sqrt (2 * (k : ℝ)) * Real.sqrt (1 + u) := by
      rw [hM_eq, Real.sqrt_mul (by positivity)]
    have hexp_eq : Real.exp (-(z_M ^ 2 / 2)) = Real.exp (-(z ^ 2 / 2)) * Real.exp ((z ^ 2 / 2) * (u / (1 + u))) := by
      rw [← Real.exp_add]; congr 1
      have hsq : z_M ^ 2 = z ^ 2 / (1 + u) := by
        dsimp only [z_M, z]
        rw [div_pow, div_pow, div_pow, Real.sq_sqrt (le_of_lt hM_pos), Real.sq_sqrt (by positivity), hM_eq]
        field_simp [ne_of_gt hk_pos, ne_of_gt h1pu_pos]; ring
      rw [hsq]; field_simp [ne_of_gt h1pu_pos]; ring
    rw [hexp_eq, hrtM, hM_eq]
    have hrt2pi : Real.sqrt (2 * Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
    have hrt1u : Real.sqrt (1 + u) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1pu_pos)
    field_simp [ne_of_gt hk_pos, ne_of_gt hrt2k_pos, ne_of_gt h1pu_pos, hrt2pi, hrt1u]
  have hE_fact : E = (1 / Real.sqrt (2 * (k : ℝ))) * gaussianPDF z *
      (1 + (z ^ 2 - 3) * u / 2) := by
    dsimp only [E]
    unfold edgeworthDensity syrSkewness
    have hskew : 3 / Real.sqrt 2 / (6 * Real.sqrt (k : ℝ)) * (z ^ 3 - 3 * z) = (z ^ 2 - 3) * u / 2 := by
      rw [hz_u]
      have hrt2 : Real.sqrt 2 * Real.sqrt (k : ℝ) = Real.sqrt (2 * (k : ℝ)) :=
        (Real.sqrt_mul (by norm_num) (k : ℝ)).symm
      have hsq2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      have hrt2k_ne : Real.sqrt (2 * (k : ℝ)) ≠ 0 := ne_of_gt hrt2k_pos
      calc 3 / Real.sqrt 2 / (6 * Real.sqrt (k : ℝ)) * ((Real.sqrt (2 * (k : ℝ)) * u) ^ 3 - 3 * (Real.sqrt (2 * (k : ℝ)) * u))
          = 1 / (2 * (Real.sqrt 2 * Real.sqrt (k : ℝ))) *
              (Real.sqrt (2 * (k : ℝ)) * ((Real.sqrt (2 * (k : ℝ)) * u) ^ 2 - 3) * u) := by
              field_simp [hsq2, ne_of_gt hrtk_pos]; ring
        _ = 1 / (2 * Real.sqrt (2 * (k : ℝ))) *
              (Real.sqrt (2 * (k : ℝ)) * ((Real.sqrt (2 * (k : ℝ)) * u) ^ 2 - 3) * u) := by rw [hrt2]
        _ = ((Real.sqrt (2 * (k : ℝ)) * u) ^ 2 - 3) * u / 2 := by field_simp [hrt2k_ne]
    rw [hskew]; ring
  set P₀ : ℝ := 1 - 3 / 2 * u
  set A₀ : ℝ := z ^ 2 * u / 2
  set A₁ : ℝ := -(z ^ 2 / 2) * (u ^ 2 / (1 + u))
  have hA_split : A = A₀ + A₁ := by
    dsimp only [A, A₀, A₁]; field_simp [ne_of_gt h1pu_pos]; ring
  have hP_diff : |P - P₀| ≤ 5 * z ^ 2 / (k : ℝ) := by
    have h1 := inv_pow_three_halves_approx_be hu_le
    have hu2 : 10 * u ^ 2 = 5 * z ^ 2 / (k : ℝ) := by rw [hz2_u]; field_simp [ne_of_gt hk_pos]; ring
    rwa [hu2] at h1
  have hP_bd : |P| ≤ 2 := by
    dsimp only [P]
    rw [abs_of_pos (by positivity)]
    rw [div_le_iff₀ (by positivity)]
    have h1u : 3 / 4 ≤ 1 + u := by linarith only [hua.1]
    have hs : 3 / 4 ≤ Real.sqrt (1 + u) := by
      calc (3 / 4 : ℝ) = Real.sqrt ((3 / 4) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt (1 + u) := Real.sqrt_le_sqrt (by linarith only [h1u])
    nlinarith only [h1u, hs]
  have hA_max : max 0 A ≤ z ^ 2 / 6 := by
    refine max_le (by positivity) ?_
    dsimp only [A]
    have h1u : 3 / 4 ≤ 1 + u := by linarith only [hua.1]
    have hfrac : u / (1 + u) ≤ 1 / 3 := by rw [div_le_iff₀ h1pu_pos]; linarith only [hua.2, h1u]
    have hmul := mul_le_mul_of_nonneg_left hfrac (show (0 : ℝ) ≤ z ^ 2 / 2 by positivity)
    linarith only [hmul]
  have hA_sq : A ^ 2 ≤ (2 / 9) * z ^ 6 / (k : ℝ) := by
    have h1u : 3 / 4 ≤ 1 + u := by linarith only [hua.1]
    have hfrac : (u / (1 + u)) ^ 2 ≤ (16 / 9) * u ^ 2 := by
      have hsq1u : (9 / 16 : ℝ) ≤ (1 + u) ^ 2 := by nlinarith only [h1u]
      rw [div_pow, div_le_iff₀ (sq_pos_of_pos h1pu_pos)]
      nlinarith only [hsq1u, sq_nonneg u]
    have hsq : A ^ 2 = (z ^ 4 / 4) * (u / (1 + u)) ^ 2 := by dsimp only [A]; ring
    have hprod : (z ^ 4 / 4) * ((16 / 9) * u ^ 2) = (2 / 9) * z ^ 6 / (k : ℝ) := by
      have : z ^ 6 = z ^ 4 * (2 * (k : ℝ) * u ^ 2) := by rw [← hz2_u]; ring
      rw [this]; field_simp [ne_of_gt hk_pos]; ring
    rw [hsq, ← hprod]
    exact mul_le_mul_of_nonneg_left hfrac (by positivity)
  have hA1_abs : |A₁| ≤ (1 / 3) * z ^ 4 / (k : ℝ) := by
    dsimp only [A₁]
    rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ z ^ 2 / 2),
      abs_of_nonneg (by positivity : 0 ≤ u ^ 2 / (1 + u))]
    have h1u : 3 / 4 ≤ 1 + u := by linarith only [hua.1]
    have hfrac : u ^ 2 / (1 + u) ≤ (4 / 3) * u ^ 2 := by
      rw [div_le_iff₀ h1pu_pos]; nlinarith only [h1u, sq_nonneg u]
    have hprod : (z ^ 2 / 2) * ((4 / 3) * u ^ 2) = (1 / 3) * z ^ 4 / (k : ℝ) := by
      have : z ^ 4 = z ^ 2 * (2 * (k : ℝ) * u ^ 2) := by rw [← hz2_u]; ring
      rw [this]; field_simp [ne_of_gt hk_pos]; ring
    rw [← hprod]; exact mul_le_mul_of_nonneg_left hfrac (by positivity)
  have hexpA_err : |Real.exp A - (1 + A₀)| ≤ ((1 / 9) * z ^ 6 + (1 / 3) * z ^ 4) * Real.exp (z ^ 2 / 6) / (k : ℝ) := by
    have hrem := exp_linear_rem_be A
    have h1 : |Real.exp A - (1 + A)| ≤ (1 / 9) * z ^ 6 * Real.exp (z ^ 2 / 6) / (k : ℝ) := by
      rw [abs_of_nonneg hrem.1]
      calc Real.exp A - (1 + A) ≤ (1 / 2) * A ^ 2 * Real.exp (max 0 A) := hrem.2
        _ ≤ (1 / 2) * ((2 / 9) * z ^ 6 / (k : ℝ)) * Real.exp (z ^ 2 / 6) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hA_sq (by norm_num))
              (Real.exp_le_exp.mpr hA_max) (le_of_lt (Real.exp_pos _)) (by positivity)
        _ = (1 / 9) * z ^ 6 * Real.exp (z ^ 2 / 6) / (k : ℝ) := by ring
    have h2 : |A₁| ≤ (1 / 3) * z ^ 4 * Real.exp (z ^ 2 / 6) / (k : ℝ) := by
      have he1 : 1 ≤ Real.exp (z ^ 2 / 6) := Real.one_le_exp (by positivity)
      calc |A₁| ≤ (1 / 3) * z ^ 4 / (k : ℝ) := hA1_abs
        _ ≤ (1 / 3) * z ^ 4 / (k : ℝ) * Real.exp (z ^ 2 / 6) :=
            le_mul_of_one_le_right (by positivity) he1
        _ = (1 / 3) * z ^ 4 * Real.exp (z ^ 2 / 6) / (k : ℝ) := by ring
    have hrw : Real.exp A - (1 + A₀) = (Real.exp A - (1 + A)) + A₁ := by rw [hA_split]; ring
    rw [hrw]
    calc |(Real.exp A - (1 + A)) + A₁| ≤ |Real.exp A - (1 + A)| + |A₁| := abs_add_le _ _
      _ ≤ (1 / 9) * z ^ 6 * Real.exp (z ^ 2 / 6) / (k : ℝ) + (1 / 3) * z ^ 4 * Real.exp (z ^ 2 / 6) / (k : ℝ) :=
          add_le_add h1 h2
      _ = ((1 / 9) * z ^ 6 + (1 / 3) * z ^ 4) * Real.exp (z ^ 2 / 6) / (k : ℝ) := by ring
  have hA0_bd : |1 + A₀| ≤ 1 + z ^ 2 / 8 := by
    have h1 : |A₀| ≤ z ^ 2 / 8 := by
      dsimp only [A₀]; rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg z), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith only [hu_le, sq_nonneg z]
    calc |1 + A₀| ≤ |1| + |A₀| := abs_add_le _ _
      _ ≤ 1 + z ^ 2 / 8 := by rw [abs_one]; linarith only [h1]
  have hmain_diff : |P * Real.exp A - (1 + (z ^ 2 - 3) * u / 2)| ≤
      (z ^ 6 + 2 * z ^ 4 + 5 * z ^ 2) * Real.exp (z ^ 2 / 6) / (k : ℝ) := by
    have hrw : P * Real.exp A - (1 + (z ^ 2 - 3) * u / 2) =
        P * (Real.exp A - (1 + A₀)) + (P - P₀) * (1 + A₀) - (3 / 4) * z ^ 2 * u ^ 2 := by
      dsimp only [P₀, A₀]; ring
    rw [hrw]
    have ht1 : |P * (Real.exp A - (1 + A₀))| ≤ ((2 / 9) * z ^ 6 + (2 / 3) * z ^ 4) * Real.exp (z ^ 2 / 6) / (k : ℝ) := by
      rw [abs_mul]
      calc |P| * |Real.exp A - (1 + A₀)|
          ≤ 2 * (((1 / 9) * z ^ 6 + (1 / 3) * z ^ 4) * Real.exp (z ^ 2 / 6) / (k : ℝ)) :=
            mul_le_mul hP_bd hexpA_err (abs_nonneg _) (by norm_num)
        _ = ((2 / 9) * z ^ 6 + (2 / 3) * z ^ 4) * Real.exp (z ^ 2 / 6) / (k : ℝ) := by ring
    have he1 : 1 ≤ Real.exp (z ^ 2 / 6) := Real.one_le_exp (by positivity)
    have ht2 : |(P - P₀) * (1 + A₀)| ≤ (5 * z ^ 2 + (5 / 8) * z ^ 4) * Real.exp (z ^ 2 / 6) / (k : ℝ) := by
      rw [abs_mul]
      calc |P - P₀| * |1 + A₀|
          ≤ (5 * z ^ 2 / (k : ℝ)) * (1 + z ^ 2 / 8) :=
            mul_le_mul hP_diff hA0_bd (abs_nonneg _) (by positivity)
        _ = (5 * z ^ 2 + (5 / 8) * z ^ 4) / (k : ℝ) := by ring
        _ ≤ (5 * z ^ 2 + (5 / 8) * z ^ 4) / (k : ℝ) * Real.exp (z ^ 2 / 6) :=
            le_mul_of_one_le_right (by positivity) he1
        _ = (5 * z ^ 2 + (5 / 8) * z ^ 4) * Real.exp (z ^ 2 / 6) / (k : ℝ) := by ring
    have ht3 : |(3 / 4) * z ^ 2 * u ^ 2| ≤ (3 / 8) * z ^ 4 * Real.exp (z ^ 2 / 6) / (k : ℝ) := by
      rw [abs_of_nonneg (by positivity)]
      have heq : (3 / 4) * z ^ 2 * u ^ 2 = (3 / 8) * z ^ 4 / (k : ℝ) := by
        have : z ^ 4 = z ^ 2 * (2 * (k : ℝ) * u ^ 2) := by rw [← hz2_u]; ring
        rw [this]; field_simp [ne_of_gt hk_pos]; ring
      rw [heq]
      calc (3 / 8) * z ^ 4 / (k : ℝ) ≤ (3 / 8) * z ^ 4 / (k : ℝ) * Real.exp (z ^ 2 / 6) :=
            le_mul_of_one_le_right (by positivity) he1
        _ = (3 / 8) * z ^ 4 * Real.exp (z ^ 2 / 6) / (k : ℝ) := by ring
    have htri : |P * (Real.exp A - (1 + A₀)) + (P - P₀) * (1 + A₀) - (3 / 4) * z ^ 2 * u ^ 2| ≤
        |P * (Real.exp A - (1 + A₀))| + |(P - P₀) * (1 + A₀)| + |(3 / 4) * z ^ 2 * u ^ 2| :=
      le_trans (abs_sub _ _) (add_le_add (abs_add_le _ _) le_rfl)
    have hcomb : ((2 / 9) * z ^ 6 + (2 / 3) * z ^ 4) * Real.exp (z ^ 2 / 6) / (k : ℝ) +
        (5 * z ^ 2 + (5 / 8) * z ^ 4) * Real.exp (z ^ 2 / 6) / (k : ℝ) +
        (3 / 8) * z ^ 4 * Real.exp (z ^ 2 / 6) / (k : ℝ) ≤
        (z ^ 6 + 2 * z ^ 4 + 5 * z ^ 2) * Real.exp (z ^ 2 / 6) / (k : ℝ) := by
      rw [← add_div, ← add_div]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hk_pos)
      have hz6 : 0 ≤ z ^ 6 := by positivity
      have hz4 : 0 ≤ z ^ 4 := by positivity
      have hexp_pos : 0 < Real.exp (z ^ 2 / 6) := Real.exp_pos _
      have : ((2 / 9) * z ^ 6 + (2 / 3) * z ^ 4) + (5 * z ^ 2 + (5 / 8) * z ^ 4) + (3 / 8) * z ^ 4 ≤
          z ^ 6 + 2 * z ^ 4 + 5 * z ^ 2 := by linarith only [hz6, hz4]
      nlinarith only [this, hexp_pos]
    linarith only [htri, ht1, ht2, ht3, hcomb]
  have hstep2 : |G_M - E| ≤ 480 * Real.exp (-(z ^ 2 / 8)) / ((k : ℝ) * Real.sqrt (k : ℝ)) := by
    have hpref_pos : 0 < (1 / Real.sqrt (2 * (k : ℝ))) * gaussianPDF z :=
      mul_pos (by positivity) (gaussianPDF_pos z)
    rw [hGM_fact, hE_fact, ← mul_sub, abs_mul, abs_of_pos hpref_pos]
    have hcoeff : 1 / Real.sqrt (2 * (k : ℝ)) * (1 / Real.sqrt (2 * Real.pi)) ≤ 1 / (2 * Real.sqrt (k : ℝ)) := by
      have hsq : Real.sqrt (2 * (k : ℝ)) * Real.sqrt (2 * Real.pi) ≥ 2 * Real.sqrt (k : ℝ) := by
        rw [← Real.sqrt_mul (by positivity)]
        calc 2 * Real.sqrt (k : ℝ) = Real.sqrt 4 * Real.sqrt (k : ℝ) := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          _ = Real.sqrt (4 * (k : ℝ)) := (Real.sqrt_mul (by norm_num) (k : ℝ)).symm
          _ ≤ Real.sqrt (2 * (k : ℝ) * (2 * Real.pi)) := Real.sqrt_le_sqrt (by nlinarith only [Real.pi_gt_three, hk_pos])
      rw [one_div_mul_one_div]
      exact one_div_le_one_div_of_le (by positivity) hsq
    set w : ℝ := 5 * z ^ 2 / 24
    have hw_nn : 0 ≤ w := by positivity
    have hw1 := pow_mul_exp_neg_le_factorial_be hw_nn 1
    have hw2 := pow_mul_exp_neg_le_factorial_be hw_nn 2
    have hw3 := pow_mul_exp_neg_le_factorial_be hw_nn 3
    norm_num [Nat.factorial] at hw1 hw2 hw3
    have hexp_split : Real.exp (-(z ^ 2 / 2)) * Real.exp (z ^ 2 / 6) = Real.exp (-(z ^ 2 / 8)) * Real.exp (-w) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [w]; ring
    have hpoly_w : (z ^ 6 + 2 * z ^ 4 + 5 * z ^ 2) * Real.exp (-w) ≤ 960 := by
      have hz2w : z ^ 2 ≤ 5 * w := by dsimp only [w]; nlinarith only [sq_nonneg z]
      have hz4w : z ^ 4 ≤ 25 * w ^ 2 := by
        have : (z ^ 2) ^ 2 ≤ (5 * w) ^ 2 := pow_le_pow_left₀ (sq_nonneg z) hz2w 2
        linarith only [this]
      have hz6w : z ^ 6 ≤ 125 * w ^ 3 := by
        have : (z ^ 2) ^ 3 ≤ (5 * w) ^ 3 := pow_le_pow_left₀ (sq_nonneg z) hz2w 3
        linarith only [this]
      have he_pos : 0 < Real.exp (-w) := Real.exp_pos _
      have h1 : (z ^ 6 + 2 * z ^ 4 + 5 * z ^ 2) * Real.exp (-w) ≤
          125 * (w ^ 3 * Real.exp (-w)) + 50 * (w ^ 2 * Real.exp (-w)) + 25 * (w * Real.exp (-w)) := by
        have hsum : z ^ 6 + 2 * z ^ 4 + 5 * z ^ 2 ≤ 125 * w ^ 3 + 50 * w ^ 2 + 25 * w := by
          linarith only [hz2w, hz4w, hz6w]
        nlinarith only [hsum, he_pos]
      linarith only [h1, hw1, hw2, hw3]
    calc 1 / Real.sqrt (2 * (k : ℝ)) * gaussianPDF z * |P * Real.exp A - (1 + (z ^ 2 - 3) * u / 2)|
        ≤ 1 / Real.sqrt (2 * (k : ℝ)) * gaussianPDF z *
            ((z ^ 6 + 2 * z ^ 4 + 5 * z ^ 2) * Real.exp (z ^ 2 / 6) / (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hmain_diff (le_of_lt hpref_pos)
      _ = (1 / Real.sqrt (2 * (k : ℝ)) * (1 / Real.sqrt (2 * Real.pi))) *
            ((z ^ 6 + 2 * z ^ 4 + 5 * z ^ 2) * Real.exp (-w)) *
            Real.exp (-(z ^ 2 / 8)) / (k : ℝ) := by
          unfold gaussianPDF
          calc 1 / Real.sqrt (2 * (k : ℝ)) * (1 / Real.sqrt (2 * Real.pi) * Real.exp (-(z ^ 2 / 2))) *
                ((z ^ 6 + 2 * z ^ 4 + 5 * z ^ 2) * Real.exp (z ^ 2 / 6) / (k : ℝ))
              = (1 / Real.sqrt (2 * (k : ℝ)) * (1 / Real.sqrt (2 * Real.pi))) *
                (z ^ 6 + 2 * z ^ 4 + 5 * z ^ 2) *
                (Real.exp (-(z ^ 2 / 2)) * Real.exp (z ^ 2 / 6)) / (k : ℝ) := by ring
            _ = _ := by rw [hexp_split]; ring
      _ ≤ (1 / (2 * Real.sqrt (k : ℝ))) * 960 * Real.exp (-(z ^ 2 / 8)) / (k : ℝ) := by
          refine div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul hcoeff hpoly_w (by positivity) (by positivity))
              (le_of_lt (Real.exp_pos _))) (le_of_lt hk_pos)
      _ = 480 * Real.exp (-(z ^ 2 / 8)) / ((k : ℝ) * Real.sqrt (k : ℝ)) := by ring
  have htri : |syrSumProb k M - E| ≤ |syrSumProb k M - G_M| + |G_M - E| := by
    rw [show syrSumProb k M - E = (syrSumProb k M - G_M) + (G_M - E) by ring]; exact abs_add_le _ _
  have hsum : 20 * Real.exp (-(z ^ 2 / 8)) / ((k : ℝ) * Real.sqrt (k : ℝ)) +
      480 * Real.exp (-(z ^ 2 / 8)) / ((k : ℝ) * Real.sqrt (k : ℝ)) =
      500 * Real.exp (-(z ^ 2 / 8)) / ((k : ℝ) * Real.sqrt (k : ℝ)) := by ring
  linarith only [htri, hstep1, hstep2, hsum]

/-- Exponential tail bounds for `syrSumLaw k` outside `[⌈3k/2⌉₊, ⌊5k/2⌋₊]`: both `≤ 256 / k`. -/
private lemma syrSumLaw_tails_be {k : ℕ} (hk : 64 ≤ k) :
    syrSumLaw k (fun S => 2 * S < 3 * k) ≤ 256 / (k : ℝ) ∧
    syrSumLaw k (fun S => 5 * k < 2 * S) ≤ 256 / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨?_, ?_⟩
  · set L := (3 * k + 1) / 2
    have hsub : ∀ S, 2 * S < 3 * k → S < L := fun S hS => by omega
    have hL_le : (L : ℝ) ≤ (3 / 2 : ℝ) * (k : ℝ) + 1 / 2 := by
      have : 2 * L ≤ 3 * k + 1 := Nat.mul_div_le (3 * k + 1) 2
      have hcast : 2 * (L : ℝ) ≤ 3 * (k : ℝ) + 1 := by exact_mod_cast this
      linarith only [hcast]
    have hL_le2 : (L : ℝ) ≤ (7 / 4 : ℝ) * (k : ℝ) := by
      have hk64 : (64 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith only [hL_le, hk64]
    have hlow := syrSumLaw_lower_tail_exp (α := 7 / 4) (by norm_num) (by norm_num) (by omega : 1 ≤ k) hL_le2
    have hmon := syrSumLaw_mono k hsub
    have hexp : Real.exp (-(((2 - (7 / 4 : ℝ)) / 4) ^ 2 * (k : ℝ))) ≤ 256 / (k : ℝ) := by
      have hval : ((2 - (7 / 4 : ℝ)) / 4) ^ 2 * (k : ℝ) = (k : ℝ) / 256 := by ring
      rw [hval, Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) hk_pos, one_mul]
      have h1 := Real.add_one_le_exp ((k : ℝ) / 256)
      linarith only [h1]
    linarith only [hmon, hlow, hexp]
  · set S_max := (5 * k) / 2
    have hsub : ∀ S, 5 * k < 2 * S → S_max < S := fun S hS => by omega
    have hmon := syrSumLaw_mono k hsub
    have htail := syrSumLaw_tail_four_thirds (show 1 ≤ k by omega) S_max
    have hsq_le : ((2 : ℝ) ^ k * (3 / 4 : ℝ) ^ (S_max + 1)) ^ 2 ≤ ((39 / 40 : ℝ) ^ k) ^ 2 := by
      have h2S : 5 * k ≤ 2 * (S_max + 1) := by dsimp only [S_max]; omega
      calc ((2 : ℝ) ^ k * (3 / 4 : ℝ) ^ (S_max + 1)) ^ 2
          = ((2 : ℝ) ^ 2) ^ k * (3 / 4 : ℝ) ^ (2 * (S_max + 1)) := by
              rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k 2, pow_mul, mul_comm (S_max + 1) 2]
        _ ≤ ((2 : ℝ) ^ 2) ^ k * (3 / 4 : ℝ) ^ (5 * k) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) h2S) (by positivity)
        _ = (4 * (3 / 4 : ℝ) ^ 5) ^ k := by rw [pow_mul, ← mul_pow]; norm_num
        _ ≤ ((39 / 40 : ℝ) ^ 2) ^ k := pow_le_pow_left₀ (by positivity) (by norm_num) k
        _ = ((39 / 40 : ℝ) ^ k) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm 2 k]
    have hbase : (2 : ℝ) ^ k * (3 / 4 : ℝ) ^ (S_max + 1) ≤ (39 / 40 : ℝ) ^ k := by
      nlinarith only [hsq_le, show (0 : ℝ) ≤ (2 : ℝ) ^ k * (3 / 4 : ℝ) ^ (S_max + 1) by positivity,
        show (0 : ℝ) ≤ (39 / 40 : ℝ) ^ k by positivity]
    have hgeom := geom_pow_le_div_be (r := 39 / 40) (by norm_num) (by norm_num) (show 1 ≤ k by omega)
    norm_num at hgeom
    have h40 : 40 / (k : ℝ) ≤ 256 / (k : ℝ) := div_le_div_of_nonneg_right (by norm_num) (le_of_lt hk_pos)
    linarith only [hmon, htail, hbase, hgeom, h40]

/-- Helper 1 for `stdOddPMF_local_edgeworth_be`: quadratic expansion of the prefactor product `F_A * F_B`. -/
private lemma stdOddPMF_FAB_err_be {k_r u z α w F_A F_B : ℝ}
    (hk100 : 100 ≤ k_r) (hu_abs : |u| ≤ k_r / 24)
    (hu_eq : u = Real.sqrt (2 * k_r / 27) * z + 1 / 9)
    (hα2 : α ^ 2 = 1 / (6 * k_r)) (hw_u : w = 3 * u / (2 * k_r))
    (hw_eq : w = α * z + 1 / (6 * k_r))
    (hw_abs : |w| ≤ 1 / 16) (hαz_abs : |α * z| ≤ 1 / 8)
    (hFA_eq : F_A = (2 / 3) * (1 + (k_r / 3 + u) / (2 * (k_r / 3 - 2 * u + 1))))
    (hFB_eq : F_B = 1 / Real.sqrt (1 - w)) :
    |F_A * F_B| ≤ 4 ∧ |F_A * F_B - (1 + (5 / 2) * α * z)| ≤ (15 * z ^ 2 + 12) / k_r := by
  have hk_pos : 0 < k_r := by linarith only [hk100]
  have hwa := abs_le.mp hw_abs
  have h1mw_lo : 15 / 16 ≤ 1 - w := by linarith only [hwa.2]
  have h1mw_pos : 0 < 1 - w := by linarith only [h1mw_lo]
  have hden_lo : k_r / 4 ≤ k_r / 3 - 2 * u + 1 := by
    have := (abs_le.mp hu_abs).2; linarith only [this, hk_pos]
  have hden_pos : 0 < k_r / 3 - 2 * u + 1 := by linarith only [hden_lo, hk_pos]
  have hFA_bd : |F_A| ≤ 2 := by
    rw [hFA_eq]
    have hnum_nn : 0 ≤ k_r / 3 + u := by have := (abs_le.mp hu_abs).1; linarith only [this, hk_pos]
    have hnum_le : k_r / 3 + u ≤ 2 * (k_r / 3 - 2 * u + 1) := by
      have := (abs_le.mp hu_abs).2; linarith only [this, hk_pos]
    have hdiv_le : (k_r / 3 + u) / (2 * (k_r / 3 - 2 * u + 1)) ≤ 1 :=
      (div_le_one (by positivity)).mpr hnum_le
    rw [abs_of_nonneg (by positivity)]; linarith only [hdiv_le]
  have hFB_bd : |F_B| ≤ 2 := by
    rw [hFB_eq, abs_of_pos (by positivity), div_le_iff₀ (Real.sqrt_pos.mpr h1mw_pos)]
    have : (1 / 2 : ℝ) ≤ Real.sqrt (1 - w) := by
      calc (1 / 2 : ℝ) = Real.sqrt ((1 / 2) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt (1 - w) := Real.sqrt_le_sqrt (by linarith only [h1mw_lo])
    linarith only [this]
  have hFA_err : |F_A - (1 + 2 * α * z)| ≤ (6 * z ^ 2 + 5) / k_r := by
    have hFA_id : F_A - (1 + 2 * w) =
        (6 * u ^ 2 - 3 * u - k_r / 3) / (k_r * (k_r / 3 - 2 * u + 1)) := by
      rw [hFA_eq, hw_u, eq_div_iff (mul_ne_zero (ne_of_gt hk_pos) (ne_of_gt hden_pos))]
      have h1 : (2 / 3 * (1 + (k_r / 3 + u) / (2 * (k_r / 3 - 2 * u + 1)))) * (k_r * (k_r / 3 - 2 * u + 1)) =
          k_r * (k_r / 3 - u + 2 / 3) := by
        have hne : k_r / 3 - 2 * u + 1 ≠ 0 := ne_of_gt hden_pos
        calc 2 / 3 * (1 + (k_r / 3 + u) / (2 * (k_r / 3 - 2 * u + 1))) * (k_r * (k_r / 3 - 2 * u + 1))
            = 2 / 3 * k_r * (k_r / 3 - 2 * u + 1) +
              (k_r / 3) * ((k_r / 3 + u) * ((k_r / 3 - 2 * u + 1) / (k_r / 3 - 2 * u + 1))) := by
                rw [div_mul_eq_div_div]; ring
          _ = 2 / 3 * k_r * (k_r / 3 - 2 * u + 1) + (k_r / 3) * (k_r / 3 + u) := by
              rw [div_self hne, mul_one]
          _ = k_r * (k_r / 3 - u + 2 / 3) := by ring
      have h2 : (1 + 2 * (3 * u / (2 * k_r))) * (k_r * (k_r / 3 - 2 * u + 1)) =
          (k_r + 3 * u) * (k_r / 3 - 2 * u + 1) := by
        have hkne : k_r ≠ 0 := ne_of_gt hk_pos
        calc (1 + 2 * (3 * u / (2 * k_r))) * (k_r * (k_r / 3 - 2 * u + 1))
            = (k_r + 3 * u * (k_r / k_r)) * (k_r / 3 - 2 * u + 1) := by
                rw [div_mul_eq_div_div]; ring
          _ = (k_r + 3 * u) * (k_r / 3 - 2 * u + 1) := by rw [div_self hkne, mul_one]
      rw [sub_mul, h1, h2]; ring
    have hu2_bd : u ^ 2 ≤ k_r * z ^ 2 / 6 + 1 := by
      rw [hu_eq]
      have h1 : (Real.sqrt (2 * k_r / 27) * z + 1 / 9) ^ 2 ≤
          2 * (Real.sqrt (2 * k_r / 27) * z) ^ 2 + 2 * (1 / 9) ^ 2 := by
        nlinarith only [sq_nonneg (Real.sqrt (2 * k_r / 27) * z - 1 / 9)]
      rw [mul_pow, Real.sq_sqrt (by positivity)] at h1
      nlinarith only [h1, sq_nonneg z, hk_pos]
    have hu_lin : 3 * |u| ≤ k_r / 8 := by linarith only [hu_abs]
    have hnum_bd : |6 * u ^ 2 - 3 * u - k_r / 3| ≤ k_r * z ^ 2 + k_r := by
      have ha1 := abs_sub (6 * u ^ 2 - 3 * u) (k_r / 3)
      have ha2 := abs_sub (6 * u ^ 2) (3 * u)
      rw [abs_of_pos (by positivity : 0 < k_r / 3)] at ha1
      rw [abs_of_nonneg (by positivity : 0 ≤ 6 * u ^ 2), abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 3)] at ha2
      linarith only [ha1, ha2, hu2_bd, hu_lin, hk100]
    have hdiff_w : |F_A - (1 + 2 * w)| ≤ (4 * z ^ 2 + 4) / k_r := by
      have hprod_pos : 0 < k_r * (k_r / 3 - 2 * u + 1) := mul_pos hk_pos hden_pos
      have hden_ge : k_r ^ 2 / 4 ≤ k_r * (k_r / 3 - 2 * u + 1) := by nlinarith only [hden_lo, hk_pos]
      rw [hFA_id, abs_div, abs_of_pos hprod_pos]
      calc |6 * u ^ 2 - 3 * u - k_r / 3| / (k_r * (k_r / 3 - 2 * u + 1))
          ≤ (k_r * z ^ 2 + k_r) / (k_r ^ 2 / 4) :=
            div_le_div₀ (by positivity) hnum_bd (by positivity) hden_ge
        _ = (4 * z ^ 2 + 4) / k_r := by field_simp [ne_of_gt hk_pos]
    have hrw : F_A - (1 + 2 * α * z) = (F_A - (1 + 2 * w)) + 1 / (3 * k_r) := by rw [hw_eq]; ring
    rw [hrw]
    have h3k_pos : 0 < 1 / (3 * k_r) := by positivity
    calc |(F_A - (1 + 2 * w)) + 1 / (3 * k_r)|
        ≤ |F_A - (1 + 2 * w)| + |1 / (3 * k_r)| := abs_add_le _ _
      _ = |F_A - (1 + 2 * w)| + 1 / (3 * k_r) := by rw [abs_of_pos h3k_pos]
      _ ≤ (4 * z ^ 2 + 4) / k_r + 1 / (3 * k_r) := add_le_add hdiff_w le_rfl
      _ ≤ (6 * z ^ 2 + 5) / k_r := by
          have h31 : 1 / (3 * k_r) ≤ 1 / k_r := by
            rw [div_le_div_iff₀ (by positivity) hk_pos]; linarith only [hk_pos]
          have h45 : (4 * z ^ 2 + 4) / k_r + 1 / k_r = (4 * z ^ 2 + 5) / k_r := by ring
          have h46 : (4 * z ^ 2 + 5) / k_r ≤ (6 * z ^ 2 + 5) / k_r :=
            div_le_div_of_nonneg_right (by linarith only [sq_nonneg z]) (le_of_lt hk_pos)
          linarith only [h31, h45, h46]
  have hw2_bd : w ^ 2 ≤ (z ^ 2 + 1) / (3 * k_r) := by
    rw [hw_eq]
    have h1 : (α * z + 1 / (6 * k_r)) ^ 2 ≤ 2 * (α * z) ^ 2 + 2 * (1 / (6 * k_r)) ^ 2 := by
      nlinarith only [sq_nonneg (α * z - 1 / (6 * k_r))]
    rw [mul_pow, hα2] at h1
    have h2 : 2 * (1 / (6 * k_r)) ^ 2 ≤ 1 / (3 * k_r) := by
      rw [div_pow, one_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hk100]
    have h3 : 2 * (1 / (6 * k_r) * z ^ 2) = z ^ 2 / (3 * k_r) := by ring
    linarith only [h1, h2, h3, show z ^ 2 / (3 * k_r) + 1 / (3 * k_r) = (z ^ 2 + 1) / (3 * k_r) by ring]
  have hFB_err : |F_B - (1 + (1 / 2) * α * z)| ≤ (z ^ 2 + 1) / k_r := by
    have h1 := inv_sqrt_one_sub_approx_be (by linarith only [hw_abs] : |w| ≤ 1 / 4)
    have hrw : F_B - (1 + (1 / 2) * α * z) = (1 / Real.sqrt (1 - w) - (1 + w / 2)) + 1 / (12 * k_r) := by
      rw [hFB_eq, hw_eq]; ring
    rw [hrw]
    calc |(1 / Real.sqrt (1 - w) - (1 + w / 2)) + 1 / (12 * k_r)|
        ≤ |1 / Real.sqrt (1 - w) - (1 + w / 2)| + 1 / (12 * k_r) := by
          have := abs_add_le (1 / Real.sqrt (1 - w) - (1 + w / 2)) (1 / (12 * k_r))
          rwa [abs_of_pos (by positivity : 0 < 1 / (12 * k_r))] at this
      _ ≤ 2 * ((z ^ 2 + 1) / (3 * k_r)) + 1 / (12 * k_r) := by linarith only [h1, hw2_bd]
      _ ≤ (z ^ 2 + 1) / k_r := by
          have : 2 * ((z ^ 2 + 1) / (3 * k_r)) + 1 / (12 * k_r) = (8 * z ^ 2 + 9) / (12 * k_r) := by ring
          rw [this, div_le_div_iff₀ (by positivity) hk_pos]; nlinarith only [hk_pos, sq_nonneg z]
  refine ⟨by rw [abs_mul]; exact le_trans (mul_le_mul hFA_bd hFB_bd (abs_nonneg _) (by norm_num)) (by norm_num), ?_⟩
  have hrw : F_A * F_B - (1 + (5 / 2) * α * z) =
      F_A * (F_B - (1 + (1 / 2) * α * z)) + (F_A - (1 + 2 * α * z)) * (1 + (1 / 2) * α * z) +
      (α * z) ^ 2 := by ring
  rw [hrw]
  have h12 : |1 + (1 / 2) * α * z| ≤ 2 := by
    calc |1 + (1 / 2) * α * z| ≤ |1| + |(1 / 2) * (α * z)| := by
          rw [mul_assoc]; exact abs_add_le _ _
      _ ≤ 1 + (1 / 2) * (1 / 8) := by
          rw [abs_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith only [hαz_abs]
      _ ≤ 2 := by norm_num
  have ht1 : |F_A * (F_B - (1 + (1 / 2) * α * z))| ≤ 2 * (z ^ 2 + 1) / k_r := by
    rw [abs_mul]
    calc |F_A| * |F_B - (1 + (1 / 2) * α * z)| ≤ 2 * ((z ^ 2 + 1) / k_r) :=
          mul_le_mul hFA_bd hFB_err (abs_nonneg _) (by norm_num)
      _ = 2 * (z ^ 2 + 1) / k_r := by ring
  have ht2 : |(F_A - (1 + 2 * α * z)) * (1 + (1 / 2) * α * z)| ≤ 2 * (6 * z ^ 2 + 5) / k_r := by
    rw [abs_mul]
    calc |F_A - (1 + 2 * α * z)| * |1 + (1 / 2) * α * z| ≤ ((6 * z ^ 2 + 5) / k_r) * 2 :=
          mul_le_mul hFA_err h12 (abs_nonneg _) (by positivity)
      _ = 2 * (6 * z ^ 2 + 5) / k_r := by ring
  have ht3 : |(α * z) ^ 2| ≤ z ^ 2 / k_r := by
    rw [abs_of_nonneg (sq_nonneg _), mul_pow, hα2]
    have : 1 / (6 * k_r) * z ^ 2 = z ^ 2 / (6 * k_r) := by ring
    rw [this, div_le_div_iff₀ (by positivity) hk_pos]; nlinarith only [sq_nonneg z, hk_pos]
  have htri : |F_A * (F_B - (1 + (1 / 2) * α * z)) + (F_A - (1 + 2 * α * z)) * (1 + (1 / 2) * α * z) + (α * z) ^ 2| ≤
      |F_A * (F_B - (1 + (1 / 2) * α * z))| + |(F_A - (1 + 2 * α * z)) * (1 + (1 / 2) * α * z)| + |(α * z) ^ 2| :=
    le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)
  have hsum : 2 * (z ^ 2 + 1) / k_r + 2 * (6 * z ^ 2 + 5) / k_r + z ^ 2 / k_r =
      (15 * z ^ 2 + 12) / k_r := by ring
  linarith only [htri, ht1, ht2, ht3, hsum]

/-- Helper 2 for `stdOddPMF_local_edgeworth_be`: cubic-exponent Taylor error bound for `exp B`. -/
private lemma stdOddPMF_expB_err_be {k_r z α w B : ℝ}
    (hk100 : 100 ≤ k_r) (hα2 : α ^ 2 = 1 / (6 * k_r))
    (hw_eq : w = α * z + 1 / (6 * k_r)) (hw_abs : |w| ≤ 1 / 16) (hαz_abs : |α * z| ≤ 1 / 8)
    (hB_id : B = -((z ^ 2 / 2) * (w / (1 - w))) - (α * z + 1 / (12 * k_r)) / (1 - w)) :
    |Real.exp B - (1 + (-(α * z) - (1 / 2) * α * z ^ 3))| ≤
      (3 / 2) * (1 + z ^ 2) ^ 3 * Real.exp (z ^ 2 / 30) / k_r := by
  have hk_pos : 0 < k_r := by linarith only [hk100]
  have hwa := abs_le.mp hw_abs
  have h1mw_lo : 15 / 16 ≤ 1 - w := by linarith only [hwa.2]
  have h1mw_pos : 0 < 1 - w := by linarith only [h1mw_lo]
  set B₀ : ℝ := -(α * z) - (1 / 2) * α * z ^ 3
  set B_rem : ℝ := B - B₀
  have hBrem_bd : |B_rem| ≤ (z ^ 4 + z ^ 2 + 1) / k_r := by
    have hrw : B_rem = -((z ^ 2 / 2) * (1 / (6 * k_r) + α * z * w) / (1 - w)) -
        (α * z * w + 1 / (12 * k_r)) / (1 - w) := by
      dsimp only [B_rem, B₀]; rw [hB_id]
      have h1w : 1 - w ≠ 0 := ne_of_gt h1mw_pos
      apply mul_right_cancel₀ h1w
      have hmul_lhs : (-(z ^ 2 / 2 * (w / (1 - w))) - (α * z + 1 / (12 * k_r)) / (1 - w) -
          (-(α * z) - 1 / 2 * α * z ^ 3)) * (1 - w) =
          -(z ^ 2 / 2 * w) - (α * z + 1 / (12 * k_r)) - (-(α * z) - 1 / 2 * α * z ^ 3) * (1 - w) := by
        calc _ = -(z ^ 2 / 2 * w * ((1 - w) / (1 - w))) -
              (α * z + 1 / (12 * k_r)) * ((1 - w) / (1 - w)) -
              (-(α * z) - 1 / 2 * α * z ^ 3) * (1 - w) := by ring
          _ = _ := by rw [div_self h1w, mul_one, mul_one]
      have hmul_rhs : (-(z ^ 2 / 2 * (1 / (6 * k_r) + α * z * w) / (1 - w)) -
          (α * z * w + 1 / (12 * k_r)) / (1 - w)) * (1 - w) =
          -(z ^ 2 / 2 * (1 / (6 * k_r) + α * z * w)) - (α * z * w + 1 / (12 * k_r)) := by
        calc _ = -(z ^ 2 / 2 * (1 / (6 * k_r) + α * z * w) * ((1 - w) / (1 - w))) -
              (α * z * w + 1 / (12 * k_r)) * ((1 - w) / (1 - w)) := by ring
          _ = _ := by rw [div_self h1w, mul_one, mul_one]
      rw [hmul_lhs, hmul_rhs, hw_eq]; ring
    have hαzw : |α * z * w| ≤ (3 * z ^ 2 + 1) / (12 * k_r) := by
      rw [hw_eq, mul_add]
      have h1 : |α * z * (α * z)| = z ^ 2 / (6 * k_r) := by
        rw [show α * z * (α * z) = α ^ 2 * z ^ 2 by ring, abs_of_nonneg (by positivity), hα2]; ring
      have h2 : |α * z * (1 / (6 * k_r))| ≤ (z ^ 2 + 1) / (12 * k_r) := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (6 * k_r))]
        have hmul := mul_le_mul_of_nonneg_right hαz_abs (show (0 : ℝ) ≤ 1 / (6 * k_r) by positivity)
        have hle : (1 / 8 : ℝ) * (1 / (6 * k_r)) ≤ 1 / (12 * k_r) := by
          rw [one_div_mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith only [hk_pos]
        have hpos : 0 ≤ z ^ 2 / (12 * k_r) := by positivity
        linarith only [hmul, hle, hpos, show (z ^ 2 + 1) / (12 * k_r) = z ^ 2 / (12 * k_r) + 1 / (12 * k_r) by ring]
      calc |α * z * (α * z) + α * z * (1 / (6 * k_r))|
          ≤ |α * z * (α * z)| + |α * z * (1 / (6 * k_r))| := abs_add_le _ _
        _ ≤ z ^ 2 / (6 * k_r) + (z ^ 2 + 1) / (12 * k_r) := by rw [h1]; linarith only [h2]
        _ = (3 * z ^ 2 + 1) / (12 * k_r) := by ring
    rw [hrw]
    have ht1 : |-(z ^ 2 / 2 * (1 / (6 * k_r) + α * z * w) / (1 - w))| ≤ (z ^ 4 + z ^ 2) / (3 * k_r) := by
      rw [abs_neg, abs_div, abs_of_pos h1mw_pos, abs_mul, abs_of_nonneg (by positivity : 0 ≤ z ^ 2 / 2)]
      have hnum : |1 / (6 * k_r) + α * z * w| ≤ (3 * z ^ 2 + 3) / (12 * k_r) := by
        calc |1 / (6 * k_r) + α * z * w| ≤ |1 / (6 * k_r)| + |α * z * w| := abs_add_le _ _
          _ ≤ 1 / (6 * k_r) + (3 * z ^ 2 + 1) / (12 * k_r) := by
              rw [abs_of_pos (by positivity : 0 < 1 / (6 * k_r))]; linarith only [hαzw]
          _ = (3 * z ^ 2 + 3) / (12 * k_r) := by ring
      calc z ^ 2 / 2 * |1 / (6 * k_r) + α * z * w| / (1 - w)
          ≤ z ^ 2 / 2 * ((3 * z ^ 2 + 3) / (12 * k_r)) / (15 / 16) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum (by positivity)) (by norm_num) h1mw_lo
        _ = (z ^ 4 + z ^ 2) * (2 / 15) / k_r := by ring
        _ ≤ (z ^ 4 + z ^ 2) / (3 * k_r) := by
            rw [div_le_div_iff₀ hk_pos (by positivity)]
            have : 0 ≤ z ^ 4 + z ^ 2 := by positivity
            nlinarith only [this, hk_pos]
    have ht2 : |(α * z * w + 1 / (12 * k_r)) / (1 - w)| ≤ (z ^ 2 + 1) / (3 * k_r) := by
      rw [abs_div, abs_of_pos h1mw_pos]
      have hnum : |α * z * w + 1 / (12 * k_r)| ≤ (3 * z ^ 2 + 2) / (12 * k_r) := by
        calc |α * z * w + 1 / (12 * k_r)| ≤ |α * z * w| + |1 / (12 * k_r)| := abs_add_le _ _
          _ ≤ (3 * z ^ 2 + 1) / (12 * k_r) + 1 / (12 * k_r) := by
              rw [abs_of_pos (by positivity : 0 < 1 / (12 * k_r))]; linarith only [hαzw]
          _ = (3 * z ^ 2 + 2) / (12 * k_r) := by ring
      calc |α * z * w + 1 / (12 * k_r)| / (1 - w)
          ≤ ((3 * z ^ 2 + 2) / (12 * k_r)) / (15 / 16) :=
            div_le_div₀ (by positivity) hnum (by norm_num) h1mw_lo
        _ ≤ (z ^ 2 + 1) / (3 * k_r) := by
            have : ((3 * z ^ 2 + 2) / (12 * k_r)) / (15 / 16) = (12 * z ^ 2 + 8) / (45 * k_r) := by ring
            rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith only [sq_nonneg z, hk_pos]
    calc |-((z ^ 2 / 2) * (1 / (6 * k_r) + α * z * w) / (1 - w)) - (α * z * w + 1 / (12 * k_r)) / (1 - w)|
        ≤ |-((z ^ 2 / 2) * (1 / (6 * k_r) + α * z * w) / (1 - w))| +
          |(α * z * w + 1 / (12 * k_r)) / (1 - w)| := abs_sub _ _
      _ ≤ (z ^ 4 + z ^ 2) / (3 * k_r) + (z ^ 2 + 1) / (3 * k_r) := add_le_add ht1 ht2
      _ ≤ (z ^ 4 + z ^ 2 + 1) / k_r := by
          have : (z ^ 4 + z ^ 2) / (3 * k_r) + (z ^ 2 + 1) / (3 * k_r) = (z ^ 4 + 2 * z ^ 2 + 1) / (3 * k_r) := by ring
          rw [this, div_le_div_iff₀ (by positivity) hk_pos]
          nlinarith only [sq_nonneg z, show 0 ≤ z ^ 4 by positivity, hk_pos]
  have hB_max : max 0 B ≤ z ^ 2 / 30 + 1 / 4 := by
    refine max_le (by positivity) ?_
    rw [hB_id]
    have h1 : -(z ^ 2 / 2 * (w / (1 - w))) ≤ z ^ 2 / 30 := by
      have hw1 : -(1 / 15 : ℝ) ≤ w / (1 - w) := by
        rw [le_div_iff₀ h1mw_pos]; linarith only [hwa.1, h1mw_lo]
      have hmul := mul_le_mul_of_nonneg_left hw1 (show (0 : ℝ) ≤ z ^ 2 / 2 by positivity)
      linarith only [hmul]
    have h2 : -((α * z + 1 / (12 * k_r)) / (1 - w)) ≤ 1 / 4 := by
      have hnum : -(α * z + 1 / (12 * k_r)) ≤ 1 / 8 := by
        have := (abs_le.mp hαz_abs).1; linarith only [this, show (0 : ℝ) < 1 / (12 * k_r) by positivity]
      have hdiv : -(α * z + 1 / (12 * k_r)) / (1 - w) ≤ (1 / 8) / (15 / 16) :=
        div_le_div₀ (by norm_num) hnum (by norm_num) h1mw_lo
      have hrw : -((α * z + 1 / (12 * k_r)) / (1 - w)) = -(α * z + 1 / (12 * k_r)) / (1 - w) := by ring
      linarith only [hrw, hdiv]
    linarith only [h1, h2]
  have hB_sq : B ^ 2 ≤ (1 + z ^ 2) ^ 3 / (2 * k_r) := by
    have hB_abs' : |B| ≤ (6 / 5) * (1 + z ^ 2) * (|α * z| + 1 / (6 * k_r)) := by
      rw [hB_id]
      have hw_tri : |w| ≤ |α * z| + 1 / (6 * k_r) := by
        rw [hw_eq]; have := abs_add_le (α * z) (1 / (6 * k_r))
        rwa [abs_of_pos (by positivity : 0 < 1 / (6 * k_r))] at this
      have ht1 : |-(z ^ 2 / 2 * (w / (1 - w)))| ≤ z ^ 2 * (|α * z| + 1 / (6 * k_r)) := by
        rw [abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ z ^ 2 / 2), abs_div, abs_of_pos h1mw_pos]
        have h1 : |w| / (1 - w) ≤ 2 * (|α * z| + 1 / (6 * k_r)) := by
          have h6k_pos : 0 < 1 / (6 * k_r) := by positivity
          rw [div_le_iff₀ h1mw_pos]; nlinarith only [hw_tri, h1mw_lo, abs_nonneg (α * z), h6k_pos]
        nlinarith only [mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ z ^ 2 / 2 by positivity)]
      have ht2 : |(α * z + 1 / (12 * k_r)) / (1 - w)| ≤ (6 / 5) * (|α * z| + 1 / (6 * k_r)) := by
        rw [abs_div, abs_of_pos h1mw_pos]
        have htri : |α * z + 1 / (12 * k_r)| ≤ |α * z| + 1 / (6 * k_r) := by
          have := abs_add_le (α * z) (1 / (12 * k_r))
          rw [abs_of_pos (by positivity : 0 < 1 / (12 * k_r))] at this
          have h12 : 1 / (12 * k_r) ≤ 1 / (6 * k_r) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith only [hk_pos]
          linarith only [this, h12]
        calc |α * z + 1 / (12 * k_r)| / (1 - w) ≤ (|α * z| + 1 / (6 * k_r)) / (15 / 16) :=
              div_le_div₀ (by positivity) htri (by norm_num) h1mw_lo
          _ ≤ (6 / 5) * (|α * z| + 1 / (6 * k_r)) := by
              have hnn : 0 ≤ |α * z| + 1 / (6 * k_r) := by positivity
              linarith only [hnn]
      have htri := abs_sub (-(z ^ 2 / 2 * (w / (1 - w)))) ((α * z + 1 / (12 * k_r)) / (1 - w))
      have hnn : 0 ≤ z ^ 2 * (|α * z| + 1 / (6 * k_r)) := by positivity
      linarith only [htri, ht1, ht2, hnn]
    have hsq1 : (|α * z| + 1 / (6 * k_r)) ^ 2 ≤ (1 + z ^ 2) / (3 * k_r) := by
      have h1 : (|α * z| + 1 / (6 * k_r)) ^ 2 ≤ 2 * |α * z| ^ 2 + 2 * (1 / (6 * k_r)) ^ 2 := by
        nlinarith only [sq_nonneg (|α * z| - 1 / (6 * k_r))]
      rw [sq_abs, mul_pow, hα2] at h1
      have h2 : 2 * (1 / (6 * k_r)) ^ 2 ≤ 1 / (3 * k_r) := by
        rw [div_pow, one_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [hk100]
      have h3 : 2 * (1 / (6 * k_r) * z ^ 2) = z ^ 2 / (3 * k_r) := by ring
      linarith only [h1, h2, h3, show (1 + z ^ 2) / (3 * k_r) = 1 / (3 * k_r) + z ^ 2 / (3 * k_r) by ring]
    rw [← sq_abs B]
    calc |B| ^ 2 ≤ ((6 / 5) * (1 + z ^ 2) * (|α * z| + 1 / (6 * k_r))) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg B) hB_abs' 2
      _ = (36 / 25) * (1 + z ^ 2) ^ 2 * (|α * z| + 1 / (6 * k_r)) ^ 2 := by ring
      _ ≤ (36 / 25) * (1 + z ^ 2) ^ 2 * ((1 + z ^ 2) / (3 * k_r)) :=
          mul_le_mul_of_nonneg_left hsq1 (by positivity)
      _ = (12 / 25) * (1 + z ^ 2) ^ 3 / k_r := by ring
      _ ≤ (1 + z ^ 2) ^ 3 / (2 * k_r) := by
          rw [div_le_div_iff₀ hk_pos (by positivity)]
          have hpos : 0 ≤ (1 + z ^ 2) ^ 3 := by positivity
          nlinarith only [hpos, hk_pos]
  have hrem := exp_linear_rem_be B
  have he14 : Real.exp (1 / 4 : ℝ) ≤ 2 := by
    have hneg : 1 - (1 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by linarith only [Real.add_one_le_exp (-(1 / 4 : ℝ))]
    rw [Real.exp_neg] at hneg
    have hpos := Real.exp_pos (1 / 4 : ℝ)
    have hmul := mul_le_mul_of_nonneg_right hneg (le_of_lt hpos)
    rw [inv_mul_cancel₀ (ne_of_gt hpos)] at hmul
    linarith only [hmul]
  have h1 : |Real.exp B - (1 + B)| ≤ (1 / 2) * (1 + z ^ 2) ^ 3 * Real.exp (z ^ 2 / 30) / k_r := by
    rw [abs_of_nonneg hrem.1]
    have hmax_e : Real.exp (max 0 B) ≤ 2 * Real.exp (z ^ 2 / 30) := by
      calc Real.exp (max 0 B) ≤ Real.exp (z ^ 2 / 30 + 1 / 4) := Real.exp_le_exp.mpr hB_max
        _ = Real.exp (z ^ 2 / 30) * Real.exp (1 / 4) := Real.exp_add _ _
        _ ≤ Real.exp (z ^ 2 / 30) * 2 := mul_le_mul_of_nonneg_left he14 (le_of_lt (Real.exp_pos _))
        _ = 2 * Real.exp (z ^ 2 / 30) := by ring
    calc Real.exp B - (1 + B) ≤ (1 / 2) * B ^ 2 * Real.exp (max 0 B) := hrem.2
      _ ≤ (1 / 2) * ((1 + z ^ 2) ^ 3 / (2 * k_r)) * (2 * Real.exp (z ^ 2 / 30)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hB_sq (by norm_num)) hmax_e (le_of_lt (Real.exp_pos _)) (by positivity)
      _ = (1 / 2) * (1 + z ^ 2) ^ 3 * Real.exp (z ^ 2 / 30) / k_r := by ring
  have h2 : |B_rem| ≤ (1 + z ^ 2) ^ 3 * Real.exp (z ^ 2 / 30) / k_r := by
    have hpoly : z ^ 4 + z ^ 2 + 1 ≤ (1 + z ^ 2) ^ 3 := by
      have : (1 + z ^ 2) ^ 3 = 1 + 3 * z ^ 2 + 3 * z ^ 4 + z ^ 6 := by ring
      nlinarith only [this, sq_nonneg z, show 0 ≤ z ^ 4 by positivity, show 0 ≤ z ^ 6 by positivity]
    have he1 : 1 ≤ Real.exp (z ^ 2 / 30) := Real.one_le_exp (by positivity)
    calc |B_rem| ≤ (z ^ 4 + z ^ 2 + 1) / k_r := hBrem_bd
      _ ≤ (1 + z ^ 2) ^ 3 / k_r := div_le_div_of_nonneg_right hpoly (le_of_lt hk_pos)
      _ ≤ (1 + z ^ 2) ^ 3 / k_r * Real.exp (z ^ 2 / 30) := le_mul_of_one_le_right (by positivity) he1
      _ = (1 + z ^ 2) ^ 3 * Real.exp (z ^ 2 / 30) / k_r := by ring
  have hrw : Real.exp B - (1 + B₀) = (Real.exp B - (1 + B)) + B_rem := by dsimp only [B_rem]; ring
  rw [hrw]
  calc |(Real.exp B - (1 + B)) + B_rem| ≤ |Real.exp B - (1 + B)| + |B_rem| := abs_add_le _ _
    _ ≤ (1 / 2) * (1 + z ^ 2) ^ 3 * Real.exp (z ^ 2 / 30) / k_r +
        (1 + z ^ 2) ^ 3 * Real.exp (z ^ 2 / 30) / k_r := add_le_add h1 h2
    _ = (3 / 2) * (1 + z ^ 2) ^ 3 * Real.exp (z ^ 2 / 30) / k_r := by ring

/-- Helper 3 for `stdOddPMF_local_edgeworth_be`: Binomial Stirling reduction at `(k - m, m)`. -/
private lemma stdOddPMF_stirling_step_be {k m : ℕ} (hk : 100 ≤ k)
    (hm_lo : 3 * k ≤ 10 * m) (hm_hi : 8 * m ≤ 3 * k) :
    |stdOddPMF k m -
        (1 + (m : ℝ) / (2 * (((k - m) - m + 1 : ℕ) : ℝ))) *
          ((1 / (Real.sqrt ((k - m : ℕ) : ℝ) / 2)) *
            edgeworthDensity compSkewness (k - m)
              (((m : ℝ) - ((k - m : ℕ) : ℝ) / 2) / (Real.sqrt ((k - m : ℕ) : ℝ) / 2)))| ≤
      240 * Real.exp (-((((m : ℝ) - ((k : ℝ) / 3 + 1 / 9)) / Real.sqrt (2 * (k : ℝ) / 27)) ^ 2 / 8)) /
        ((k : ℝ) * Real.sqrt (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk100 : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hrtk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  set σ : ℝ := Real.sqrt (2 * (k : ℝ) / 27)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  have hσ2 : σ ^ 2 = 2 * (k : ℝ) / 27 := Real.sq_sqrt (by positivity)
  set μ : ℝ := (k : ℝ) / 3 + 1 / 9
  set z : ℝ := ((m : ℝ) - μ) / σ
  set u : ℝ := (m : ℝ) - (k : ℝ) / 3
  set n : ℕ := k - m
  have hm_ge1 : 1 ≤ m := by omega
  have hmk : m ≤ k := by omega
  have hmn : m ≤ n := by dsimp only [n]; omega
  have hn16 : 16 ≤ n := by dsimp only [n]; omega
  have hn_cast : (n : ℝ) = (k : ℝ) - (m : ℝ) := Nat.cast_sub hmk
  have hnm_cast : ((n - m + 1 : ℕ) : ℝ) = (k : ℝ) - 2 * (m : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hmn, hn_cast, Nat.cast_one]; ring
  have hm_loR : 3 * (k : ℝ) ≤ 10 * (m : ℝ) := by exact_mod_cast hm_lo
  have hm_hiR : 8 * (m : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast hm_hi
  have hu_abs : |u| ≤ (k : ℝ) / 24 := abs_le.mpr ⟨by dsimp only [u]; linarith only [hm_loR],
    by dsimp only [u]; linarith only [hm_hiR]⟩
  have hu_eq : u = σ * z + 1 / 9 := by dsimp only [u, z, μ]; field_simp [ne_of_gt hσ_pos]; ring
  have hn_lo : (5 / 8 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by rw [hn_cast]; linarith only [hm_hiR]
  have hn_hi : (n : ℝ) ≤ (7 / 10 : ℝ) * (k : ℝ) := by rw [hn_cast]; linarith only [hm_loR]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hn_lo, hk_pos]
  set fac : ℝ := 1 + (m : ℝ) / (2 * ((n - m + 1 : ℕ) : ℝ))
  have hstd_eq : stdOddPMF k m = compOddPMF n m * fac := by
    unfold stdOddPMF compOddPMF
    simp only [hmk, hm_ge1, ↓reduceIte]
    have hch : (Nat.choose n m : ℝ) * (m : ℝ) = (Nat.choose n (m - 1) : ℝ) * ((n - m + 1 : ℕ) : ℝ) := by
      have hnat := Nat.choose_succ_right_eq n (m - 1)
      rw [Nat.sub_add_cancel hm_ge1, show n - (m - 1) = n - m + 1 by omega] at hnat
      exact_mod_cast hnat
    have hden_ne : ((n - m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h2n_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
    dsimp only [n, fac] at hch hden_ne h2n_ne ⊢
    rw [pow_succ]
    calc (Nat.choose (k - m) m : ℝ) / (2 : ℝ) ^ (k - m) +
          (Nat.choose (k - m) (m - 1) : ℝ) / ((2 : ℝ) ^ (k - m) * 2)
        = (Nat.choose (k - m) m : ℝ) / (2 : ℝ) ^ (k - m) +
          ((Nat.choose (k - m) (m - 1) : ℝ) * ((k - m - m + 1 : ℕ) : ℝ)) /
            ((2 : ℝ) ^ (k - m) * (2 * ((k - m - m + 1 : ℕ) : ℝ))) := by
            field_simp [h2n_ne, hden_ne]
      _ = (Nat.choose (k - m) m : ℝ) / (2 : ℝ) ^ (k - m) +
          ((Nat.choose (k - m) m : ℝ) * (m : ℝ)) /
            ((2 : ℝ) ^ (k - m) * (2 * ((k - m - m + 1 : ℕ) : ℝ))) := by rw [hch]
      _ = (Nat.choose (k - m) m : ℝ) / (2 : ℝ) ^ (k - m) *
          (1 + (m : ℝ) / (2 * ((k - m - m + 1 : ℕ) : ℝ))) := by ring
  have hfac_pos : 0 < fac := by dsimp only [fac]; positivity
  have hfac_le2 : fac ≤ 2 := by
    dsimp only [fac]
    have h1 : (m : ℝ) ≤ 2 * ((n - m + 1 : ℕ) : ℝ) := by rw [hnm_cast]; linarith only [hm_hiR]
    have h2 : (m : ℝ) / (2 * ((n - m + 1 : ℕ) : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr h1
    linarith only [h2]
  have hbin_cond : |2 * (m : ℝ) - (n : ℝ)| ≤ (n : ℝ) / 2 := by
    rw [hn_cast, show 2 * (m : ℝ) - ((k : ℝ) - (m : ℝ)) = 3 * u by dsimp only [u]; ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have : 3 * |u| ≤ (k : ℝ) / 8 := by linarith only [hu_abs]
    linarith only [this, hn_lo, hn_cast]
  have hbin_loc := compOddPMF_local_edgeworth_be hn16 hbin_cond
  set z_n : ℝ := ((m : ℝ) - (n : ℝ) / 2) / (Real.sqrt (n : ℝ) / 2)
  change |stdOddPMF k m - fac * ((1 / (Real.sqrt (n : ℝ) / 2)) * edgeworthDensity compSkewness n z_n)| ≤ _
  rw [hstd_eq, mul_comm (compOddPMF n m) fac, ← mul_sub, abs_mul, abs_of_pos hfac_pos]
  have hzn2 : z ^ 2 / 8 - 1 / 100 ≤ z_n ^ 2 / 4 := by
    have hsq : z_n ^ 2 = 9 * u ^ 2 / (n : ℝ) := by
      dsimp only [z_n]
      rw [div_pow, div_pow, Real.sq_sqrt (le_of_lt hn_pos), hn_cast]
      have hnum : (m : ℝ) - ((k : ℝ) - (m : ℝ)) / 2 = (3 / 2) * u := by dsimp only [u]; ring
      rw [hnum]; field_simp [ne_of_gt hn_pos]; ring
    rw [hsq]
    have hu2_lb : (3 / 4 : ℝ) * (σ ^ 2 * z ^ 2) - 1 / 27 ≤ u ^ 2 := by
      rw [hu_eq]
      have : 0 ≤ ((1 / 2 : ℝ) * (σ * z) + 2 / 9) ^ 2 := sq_nonneg _
      nlinarith only [this]
    have h1 : 9 * ((3 / 4 : ℝ) * (2 * (k : ℝ) / 27 * z ^ 2) - 1 / 27) / ((7 / 10 : ℝ) * (k : ℝ)) ≤
        9 * u ^ 2 / (n : ℝ) := by
      rw [← hσ2]
      calc 9 * ((3 / 4 : ℝ) * (σ ^ 2 * z ^ 2) - 1 / 27) / ((7 / 10 : ℝ) * (k : ℝ))
          ≤ 9 * u ^ 2 / ((7 / 10 : ℝ) * (k : ℝ)) :=
            div_le_div_of_nonneg_right (by linarith only [hu2_lb]) (by positivity)
        _ ≤ 9 * u ^ 2 / (n : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hn_pos hn_hi
    have h2 : 9 * ((3 / 4 : ℝ) * (2 * (k : ℝ) / 27 * z ^ 2) - 1 / 27) / ((7 / 10 : ℝ) * (k : ℝ)) / 4 =
        (5 / 28 : ℝ) * z ^ 2 - 5 / (42 * (k : ℝ)) := by
      field_simp [ne_of_gt hk_pos]; ring
    have h3 : 5 / (42 * (k : ℝ)) ≤ 1 / 100 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hk100]
    nlinarith only [h1, h2, h3, sq_nonneg z]
  have hexp_n : Real.exp (-(z_n ^ 2 / 4)) ≤ 2 * Real.exp (-(z ^ 2 / 8)) := by
    have h1 : Real.exp (-(z_n ^ 2 / 4)) ≤ Real.exp (1 / 100 - z ^ 2 / 8) :=
      Real.exp_le_exp.mpr (by linarith only [hzn2])
    rw [sub_eq_add_neg, Real.exp_add] at h1
    have he : Real.exp (1 / 100 : ℝ) ≤ 2 := by
      have hneg : 1 - (1 / 100 : ℝ) ≤ Real.exp (-(1 / 100 : ℝ)) := by
        linarith only [Real.add_one_le_exp (-(1 / 100 : ℝ))]
      rw [Real.exp_neg] at hneg
      have hpos := Real.exp_pos (1 / 100 : ℝ)
      have hmul := mul_le_mul_of_nonneg_right hneg (le_of_lt hpos)
      rw [inv_mul_cancel₀ (ne_of_gt hpos)] at hmul
      linarith only [hmul]
    exact le_trans h1 (mul_le_mul_of_nonneg_right he (le_of_lt (Real.exp_pos _)))
  have hden_lb : (1 / 3 : ℝ) * ((k : ℝ) * Real.sqrt (k : ℝ)) ≤ (n : ℝ) * Real.sqrt (n : ℝ) := by
    have hn_half : (1 / 2 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by linarith only [hn_lo, hk_pos]
    have hrt : (2 / 3 : ℝ) * Real.sqrt (k : ℝ) ≤ Real.sqrt (n : ℝ) := by
      have hsq : ((2 / 3 : ℝ) * Real.sqrt (k : ℝ)) ^ 2 ≤ (n : ℝ) := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hk_pos)]; linarith only [hn_half, hk_pos]
      calc (2 / 3 : ℝ) * Real.sqrt (k : ℝ) = Real.sqrt (((2 / 3 : ℝ) * Real.sqrt (k : ℝ)) ^ 2) :=
            (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hsq
    nlinarith only [hn_half, hrt, hk_pos, hrtk_pos]
  calc fac * |compOddPMF n m - (1 / (Real.sqrt (n : ℝ) / 2)) * edgeworthDensity compSkewness n z_n|
      ≤ 2 * (20 * Real.exp (-(z_n ^ 2 / 4)) / ((n : ℝ) * Real.sqrt (n : ℝ))) :=
        mul_le_mul hfac_le2 hbin_loc (abs_nonneg _) (by norm_num)
    _ ≤ 2 * (20 * (2 * Real.exp (-(z ^ 2 / 8))) / ((1 / 3 : ℝ) * ((k : ℝ) * Real.sqrt (k : ℝ)))) :=
        mul_le_mul_of_nonneg_left
          (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hexp_n (by norm_num)) (by positivity) hden_lb)
          (by norm_num)
    _ = 240 * Real.exp (-(z ^ 2 / 8)) / ((k : ℝ) * Real.sqrt (k : ℝ)) := by ring

/-- Helper 4 for `stdOddPMF_local_edgeworth_be`: combine prefactor and exponential errors with Gaussian envelope. -/
private lemma stdOddPMF_combine_step_be {k_r z α F_A F_B B : ℝ}
    (hk_pos : 0 < k_r) (hα2 : α ^ 2 = 1 / (6 * k_r)) (hαz_abs : |α * z| ≤ 1 / 8)
    (hFAB_bd : |F_A * F_B| ≤ 4)
    (hFAB_err : |F_A * F_B - (1 + (5 / 2) * α * z)| ≤ (15 * z ^ 2 + 12) / k_r)
    (hexpB_err : |Real.exp B - (1 + (-(α * z) - (1 / 2) * α * z ^ 3))| ≤
      (3 / 2) * (1 + z ^ 2) ^ 3 * Real.exp (z ^ 2 / 30) / k_r) :
    (1 / Real.sqrt (2 * k_r / 27)) * gaussianPDF z *
      |F_A * F_B * Real.exp B - (1 + (3 / 2) * α * z - (1 / 2) * α * z ^ 3)| ≤
      19760 * Real.exp (-(z ^ 2 / 8)) / (k_r * Real.sqrt k_r) := by
  set σ : ℝ := Real.sqrt (2 * k_r / 27)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  have hσ2 : σ ^ 2 = 2 * k_r / 27 := Real.sq_sqrt (by positivity)
  have hrtk_pos : 0 < Real.sqrt k_r := Real.sqrt_pos.mpr hk_pos
  set B₀ : ℝ := -(α * z) - (1 / 2) * α * z ^ 3
  have h1B0_bd : |1 + B₀| ≤ 2 * (1 + z ^ 2) := by
    have h1 : |B₀| ≤ (1 / 8) * (1 + z ^ 2) := by
      dsimp only [B₀]
      have : -(α * z) - (1 / 2) * α * z ^ 3 = -(α * z) * (1 + z ^ 2 / 2) := by ring
      rw [this, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 + z ^ 2 / 2)]
      nlinarith only [hαz_abs, sq_nonneg z]
    calc |1 + B₀| ≤ |1| + |B₀| := abs_add_le _ _
      _ ≤ 1 + (1 / 8) * (1 + z ^ 2) := by rw [abs_one]; linarith only [h1]
      _ ≤ 2 * (1 + z ^ 2) := by linarith only [sq_nonneg z]
  have hmain_diff : |F_A * F_B * Real.exp B - (1 + (3 / 2) * α * z - (1 / 2) * α * z ^ 3)| ≤
      38 * (1 + z ^ 2) ^ 3 * Real.exp (z ^ 2 / 30) / k_r := by
    have hrw : F_A * F_B * Real.exp B - (1 + (3 / 2) * α * z - (1 / 2) * α * z ^ 3) =
        (F_A * F_B) * (Real.exp B - (1 + B₀)) +
        (F_A * F_B - (1 + (5 / 2) * α * z)) * (1 + B₀) -
        ((5 / 2) * α ^ 2 * z ^ 2 + (5 / 4) * α ^ 2 * z ^ 4) := by
      dsimp only [B₀]; ring
    rw [hrw]
    have ht1 : |(F_A * F_B) * (Real.exp B - (1 + B₀))| ≤
        6 * (1 + z ^ 2) ^ 3 * Real.exp (z ^ 2 / 30) / k_r := by
      rw [abs_mul]
      calc |F_A * F_B| * |Real.exp B - (1 + B₀)|
          ≤ 4 * ((3 / 2) * (1 + z ^ 2) ^ 3 * Real.exp (z ^ 2 / 30) / k_r) :=
            mul_le_mul hFAB_bd hexpB_err (abs_nonneg _) (by norm_num)
        _ = 6 * (1 + z ^ 2) ^ 3 * Real.exp (z ^ 2 / 30) / k_r := by ring
    have he1 : 1 ≤ Real.exp (z ^ 2 / 30) := Real.one_le_exp (by positivity)
    have ht2 : |(F_A * F_B - (1 + (5 / 2) * α * z)) * (1 + B₀)| ≤
        30 * (1 + z ^ 2) ^ 3 * Real.exp (z ^ 2 / 30) / k_r := by
      rw [abs_mul]
      have h15 : 15 * z ^ 2 + 12 ≤ 15 * (1 + z ^ 2) := by linarith only [sq_nonneg z]
      have hsq_le : (1 + z ^ 2) ^ 2 ≤ (1 + z ^ 2) ^ 3 := by
        have h1 : (1 : ℝ) ≤ 1 + z ^ 2 := by linarith only [sq_nonneg z]
        nlinarith only [h1, sq_nonneg (1 + z ^ 2)]
      calc |F_A * F_B - (1 + (5 / 2) * α * z)| * |1 + B₀|
          ≤ ((15 * z ^ 2 + 12) / k_r) * (2 * (1 + z ^ 2)) :=
            mul_le_mul hFAB_err h1B0_bd (abs_nonneg _) (by positivity)
        _ ≤ (15 * (1 + z ^ 2) / k_r) * (2 * (1 + z ^ 2)) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h15 (le_of_lt hk_pos)) (by positivity)
        _ = 30 * (1 + z ^ 2) ^ 2 / k_r := by ring
        _ ≤ 30 * (1 + z ^ 2) ^ 3 / k_r := div_le_div_of_nonneg_right (by linarith only [hsq_le]) (le_of_lt hk_pos)
        _ ≤ 30 * (1 + z ^ 2) ^ 3 / k_r * Real.exp (z ^ 2 / 30) := le_mul_of_one_le_right (by positivity) he1
        _ = 30 * (1 + z ^ 2) ^ 3 * Real.exp (z ^ 2 / 30) / k_r := by ring
    have ht3 : |(5 / 2) * α ^ 2 * z ^ 2 + (5 / 4) * α ^ 2 * z ^ 4| ≤
        2 * (1 + z ^ 2) ^ 3 * Real.exp (z ^ 2 / 30) / k_r := by
      rw [abs_of_nonneg (by positivity), hα2]
      have hpoly : (5 / 2) * (1 / (6 * k_r)) * z ^ 2 + (5 / 4) * (1 / (6 * k_r)) * z ^ 4 ≤
          2 * (1 + z ^ 2) ^ 3 / k_r := by
        have h1 : (5 / 2) * (1 / (6 * k_r)) * z ^ 2 + (5 / 4) * (1 / (6 * k_r)) * z ^ 4 =
            ((5 / 12) * z ^ 2 + (5 / 24) * z ^ 4) / k_r := by ring
        rw [h1]
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hk_pos)
        have : (1 + z ^ 2) ^ 3 = 1 + 3 * z ^ 2 + 3 * z ^ 4 + z ^ 6 := by ring
        nlinarith only [this, sq_nonneg z, show 0 ≤ z ^ 4 by positivity, show 0 ≤ z ^ 6 by positivity]
      calc (5 / 2) * (1 / (6 * k_r)) * z ^ 2 + (5 / 4) * (1 / (6 * k_r)) * z ^ 4
          ≤ 2 * (1 + z ^ 2) ^ 3 / k_r := hpoly
        _ ≤ 2 * (1 + z ^ 2) ^ 3 / k_r * Real.exp (z ^ 2 / 30) := le_mul_of_one_le_right (by positivity) he1
        _ = 2 * (1 + z ^ 2) ^ 3 * Real.exp (z ^ 2 / 30) / k_r := by ring
    have htri : |(F_A * F_B) * (Real.exp B - (1 + B₀)) +
        (F_A * F_B - (1 + (5 / 2) * α * z)) * (1 + B₀) -
        ((5 / 2) * α ^ 2 * z ^ 2 + (5 / 4) * α ^ 2 * z ^ 4)| ≤
        |(F_A * F_B) * (Real.exp B - (1 + B₀))| +
        |(F_A * F_B - (1 + (5 / 2) * α * z)) * (1 + B₀)| +
        |(5 / 2) * α ^ 2 * z ^ 2 + (5 / 4) * α ^ 2 * z ^ 4| :=
      le_trans (abs_sub _ _) (add_le_add (abs_add_le _ _) le_rfl)
    have hsum : 6 * (1 + z ^ 2) ^ 3 * Real.exp (z ^ 2 / 30) / k_r +
        30 * (1 + z ^ 2) ^ 3 * Real.exp (z ^ 2 / 30) / k_r +
        2 * (1 + z ^ 2) ^ 3 * Real.exp (z ^ 2 / 30) / k_r =
        38 * (1 + z ^ 2) ^ 3 * Real.exp (z ^ 2 / 30) / k_r := by ring
    linarith only [htri, ht1, ht2, ht3, hsum]
  have hpref_pos : 0 < (1 / σ) * gaussianPDF z := mul_pos (by positivity) (gaussianPDF_pos z)
  have hcoeff : 1 / σ * (1 / Real.sqrt (2 * Real.pi)) ≤ 2 / Real.sqrt k_r := by
    have hden : Real.sqrt k_r ≤ 2 * (σ * Real.sqrt (2 * Real.pi)) := by
      have hsq : k_r ≤ (2 * (σ * Real.sqrt (2 * Real.pi))) ^ 2 := by
        rw [mul_pow, mul_pow, hσ2, Real.sq_sqrt (by positivity)]
        nlinarith only [Real.pi_gt_three, hk_pos]
      calc Real.sqrt k_r ≤ Real.sqrt ((2 * (σ * Real.sqrt (2 * Real.pi))) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 2 * (σ * Real.sqrt (2 * Real.pi)) := Real.sqrt_sq (by positivity)
    rw [one_div_mul_one_div, div_le_div_iff₀ (by positivity) hrtk_pos]; linarith only [hden]
  set v : ℝ := z ^ 2 / 3
  have hv_nn : 0 ≤ v := by positivity
  have hv1 := pow_mul_exp_neg_le_factorial_be hv_nn 1
  have hv2 := pow_mul_exp_neg_le_factorial_be hv_nn 2
  have hv3 := pow_mul_exp_neg_le_factorial_be hv_nn 3
  norm_num [Nat.factorial] at hv1 hv2 hv3
  have hexp_le : Real.exp (-(z ^ 2 / 2)) * Real.exp (z ^ 2 / 30) ≤ Real.exp (-(z ^ 2 / 8)) * Real.exp (-v) := by
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by dsimp only [v]; nlinarith only [sq_nonneg z])
  have hpoly_v : 38 * (1 + z ^ 2) ^ 3 * Real.exp (-v) ≤ 9880 := by
    have hz2v : z ^ 2 = 3 * v := by dsimp only [v]; ring
    have he1 : Real.exp (-v) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hv_nn])
    have hexpand : (1 + z ^ 2) ^ 3 * Real.exp (-v) =
        Real.exp (-v) + 9 * (v * Real.exp (-v)) + 27 * (v ^ 2 * Real.exp (-v)) + 27 * (v ^ 3 * Real.exp (-v)) := by
      rw [hz2v]; ring
    linarith only [hexpand, he1, hv1, hv2, hv3]
  calc 1 / σ * gaussianPDF z * |F_A * F_B * Real.exp B - (1 + (3 / 2) * α * z - (1 / 2) * α * z ^ 3)|
      ≤ 1 / σ * gaussianPDF z * (38 * (1 + z ^ 2) ^ 3 * Real.exp (z ^ 2 / 30) / k_r) :=
        mul_le_mul_of_nonneg_left hmain_diff (le_of_lt hpref_pos)
    _ = (1 / σ * (1 / Real.sqrt (2 * Real.pi))) * (38 * (1 + z ^ 2) ^ 3) *
          (Real.exp (-(z ^ 2 / 2)) * Real.exp (z ^ 2 / 30)) / k_r := by unfold gaussianPDF; ring
    _ ≤ (1 / σ * (1 / Real.sqrt (2 * Real.pi))) * (38 * (1 + z ^ 2) ^ 3) *
          (Real.exp (-(z ^ 2 / 8)) * Real.exp (-v)) / k_r :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le (by positivity)) (le_of_lt hk_pos)
    _ = (1 / σ * (1 / Real.sqrt (2 * Real.pi))) * (38 * (1 + z ^ 2) ^ 3 * Real.exp (-v)) *
          Real.exp (-(z ^ 2 / 8)) / k_r := by ring
    _ ≤ (2 / Real.sqrt k_r) * 9880 * Real.exp (-(z ^ 2 / 8)) / k_r :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul hcoeff hpoly_v (by positivity) (by positivity))
            (le_of_lt (Real.exp_pos _))) (le_of_lt hk_pos)
    _ = 19760 * Real.exp (-(z ^ 2 / 8)) / (k_r * Real.sqrt k_r) := by ring

/-- **Map 3 (`C^k` Standard Collatz `stdOddPMF`) Local Stirling–Edgeworth Expansion**:
for ALL `k ≥ 100` and `m : ℕ` with `3k ≤ 10m` and `8m ≤ 3k`,
`|stdOddPMF k m - (1 / √(2k/27)) edgeworthDensity stdSkewness k z| ≤ 20000 exp(-z^2/8) / (k √k)`. -/
private lemma stdOddPMF_local_edgeworth_be {k m : ℕ} (hk : 100 ≤ k)
    (hm_lo : 3 * k ≤ 10 * m) (hm_hi : 8 * m ≤ 3 * k) :
    |stdOddPMF k m - (1 / Real.sqrt (2 * (k : ℝ) / 27)) *
        edgeworthDensity stdSkewness k (((m : ℝ) - ((k : ℝ) / 3 + 1 / 9)) / Real.sqrt (2 * (k : ℝ) / 27))| ≤
      20000 * Real.exp (-((((m : ℝ) - ((k : ℝ) / 3 + 1 / 9)) / Real.sqrt (2 * (k : ℝ) / 27)) ^ 2 / 8)) /
        ((k : ℝ) * Real.sqrt (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk100 : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hrtk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  set σ : ℝ := Real.sqrt (2 * (k : ℝ) / 27)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  have hσ2 : σ ^ 2 = 2 * (k : ℝ) / 27 := Real.sq_sqrt (by positivity)
  set μ : ℝ := (k : ℝ) / 3 + 1 / 9
  set z : ℝ := ((m : ℝ) - μ) / σ
  set u : ℝ := (m : ℝ) - (k : ℝ) / 3
  set n : ℕ := k - m
  have hmk : m ≤ k := by omega
  have hmn : m ≤ n := by dsimp only [n]; omega
  have hn_cast : (n : ℝ) = (k : ℝ) - (m : ℝ) := Nat.cast_sub hmk
  have hnm_cast : ((n - m + 1 : ℕ) : ℝ) = (k : ℝ) - 2 * (m : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hmn, hn_cast, Nat.cast_one]; ring
  have hm_loR : 3 * (k : ℝ) ≤ 10 * (m : ℝ) := by exact_mod_cast hm_lo
  have hm_hiR : 8 * (m : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast hm_hi
  have hu_abs : |u| ≤ (k : ℝ) / 24 := abs_le.mpr ⟨by dsimp only [u]; linarith only [hm_loR],
    by dsimp only [u]; linarith only [hm_hiR]⟩
  have hu_eq : u = σ * z + 1 / 9 := by dsimp only [u, z, μ]; field_simp [ne_of_gt hσ_pos]; ring
  have hn_lo : (5 / 8 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by rw [hn_cast]; linarith only [hm_hiR]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hn_lo, hk_pos]
  set fac : ℝ := 1 + (m : ℝ) / (2 * ((n - m + 1 : ℕ) : ℝ))
  set z_n : ℝ := ((m : ℝ) - (n : ℝ) / 2) / (Real.sqrt (n : ℝ) / 2)
  set G_std : ℝ := fac * ((1 / (Real.sqrt (n : ℝ) / 2)) * edgeworthDensity compSkewness n z_n)
  have hstep1 : |stdOddPMF k m - G_std| ≤ 240 * Real.exp (-(z ^ 2 / 8)) / ((k : ℝ) * Real.sqrt (k : ℝ)) :=
    stdOddPMF_stirling_step_be hk hm_lo hm_hi
  -- Step 3: Factor out `(1 / σ) * gaussianPDF z` and combine Helpers 1 & 2!
  set w : ℝ := 3 * u / (2 * (k : ℝ))
  set α : ℝ := 1 / Real.sqrt (6 * (k : ℝ))
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hα2 : α ^ 2 = 1 / (6 * (k : ℝ)) := by
    dsimp only [α]; rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  have hσ_α : 3 * σ / (2 * (k : ℝ)) = α := by
    have hsq : (3 * σ / (2 * (k : ℝ))) ^ 2 = α ^ 2 := by
      rw [div_pow, mul_pow, hσ2, hα2]; field_simp [ne_of_gt hk_pos]; ring
    have hpos1 : 0 < 3 * σ / (2 * (k : ℝ)) := by positivity
    nlinarith only [hsq, hpos1, hα_pos]
  have hw_eq : w = α * z + 1 / (6 * (k : ℝ)) := by
    dsimp only [w]; rw [hu_eq, ← hσ_α]; field_simp [ne_of_gt hk_pos]; ring
  have hw_abs : |w| ≤ 1 / 16 := by
    dsimp only [w]; rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_of_pos (by positivity : (0 : ℝ) < 2 * (k : ℝ)), div_le_iff₀ (by positivity)]
    linarith only [hu_abs]
  have hwa := abs_le.mp hw_abs
  have h1mw_lo : 15 / 16 ≤ 1 - w := by linarith only [hwa.2]
  have h1mw_pos : 0 < 1 - w := by linarith only [h1mw_lo]
  have hn_w : (n : ℝ) = (2 * (k : ℝ) / 3) * (1 - w) := by
    rw [hn_cast]; dsimp only [w, u]; field_simp [ne_of_gt hk_pos]; ring
  have hαz_abs : |α * z| ≤ 1 / 8 := by
    have h1 : α * z = w - 1 / (6 * (k : ℝ)) := by linarith only [hw_eq]
    rw [h1]
    have h6k : 1 / (6 * (k : ℝ)) ≤ 1 / 600 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hk100]
    exact abs_le.mpr ⟨by linarith only [hwa.1, h6k], by linarith only [hwa.2, show (0 : ℝ) < 1 / (6 * (k : ℝ)) by positivity]⟩
  set F_A : ℝ := (2 / 3) * fac
  set F_B : ℝ := 1 / Real.sqrt (1 - w)
  set B : ℝ := z ^ 2 / 2 - 9 * u ^ 2 / (2 * (n : ℝ))
  have hGstd_fact : G_std = (1 / σ) * gaussianPDF z * (F_A * F_B * Real.exp B) := by
    dsimp only [G_std, F_A, F_B, B]
    unfold edgeworthDensity compSkewness gaussianPDF
    simp only [zero_div, zero_mul, add_zero, one_mul]
    have hrt_n : Real.sqrt (n : ℝ) = Real.sqrt (2 * (k : ℝ) / 3) * Real.sqrt (1 - w) := by
      rw [hn_w, Real.sqrt_mul (by positivity)]
    have hσ_3 : Real.sqrt (2 * (k : ℝ) / 3) = 3 * σ := by
      dsimp only [σ]
      calc Real.sqrt (2 * (k : ℝ) / 3) = Real.sqrt (9 * (2 * (k : ℝ) / 27)) := by congr 1; ring
        _ = Real.sqrt 9 * Real.sqrt (2 * (k : ℝ) / 27) := Real.sqrt_mul (by norm_num) (2 * (k : ℝ) / 27)
        _ = 3 * Real.sqrt (2 * (k : ℝ) / 27) := by
            rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hzn_sq : z_n ^ 2 / 2 = 9 * u ^ 2 / (2 * (n : ℝ)) := by
      dsimp only [z_n]
      rw [div_pow, div_pow, Real.sq_sqrt (le_of_lt hn_pos), hn_cast]
      have hnum : (m : ℝ) - ((k : ℝ) - (m : ℝ)) / 2 = (3 / 2) * u := by dsimp only [u]; ring
      rw [hnum]; field_simp [ne_of_gt hn_pos]; ring
    rw [hzn_sq, hrt_n, hσ_3]
    have hexp_eq : Real.exp (-(9 * u ^ 2 / (2 * (n : ℝ)))) =
        Real.exp (-(z ^ 2 / 2)) * Real.exp (z ^ 2 / 2 - 9 * u ^ 2 / (2 * (n : ℝ))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_eq]
    have hrt1mw : Real.sqrt (1 - w) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1mw_pos)
    have hrt2pi : Real.sqrt (2 * Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
    field_simp [ne_of_gt hσ_pos, hrt1mw, hrt2pi]
  set E : ℝ := (1 / σ) * edgeworthDensity stdSkewness k z
  have hE_fact : E = (1 / σ) * gaussianPDF z * (1 + (3 / 2) * α * z - (1 / 2) * α * z ^ 3) := by
    dsimp only [E]
    unfold edgeworthDensity stdSkewness
    have hskew : -(Real.sqrt (3 / 2)) / (6 * Real.sqrt (k : ℝ)) = -(1 / 2) * α := by
      dsimp only [α]
      have hsq : (Real.sqrt (3 / 2) / (6 * Real.sqrt (k : ℝ))) ^ 2 = ((1 / 2) * (1 / Real.sqrt (6 * (k : ℝ)))) ^ 2 := by
        calc (Real.sqrt (3 / 2) / (6 * Real.sqrt (k : ℝ))) ^ 2
            = (3 / 2) / (36 * (k : ℝ)) := by
                rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 2), Real.sq_sqrt (le_of_lt hk_pos)]
                norm_num
          _ = 1 / (24 * (k : ℝ)) := by field_simp [ne_of_gt hk_pos]; ring
          _ = (1 / 4) * (1 / (6 * (k : ℝ))) := by field_simp [ne_of_gt hk_pos]; ring
          _ = ((1 / 2) * (1 / Real.sqrt (6 * (k : ℝ)))) ^ 2 := by
                rw [mul_pow, div_pow, div_pow, one_pow, Real.sq_sqrt (by positivity)]; norm_num
      have hp1 : 0 < Real.sqrt (3 / 2) / (6 * Real.sqrt (k : ℝ)) := by positivity
      have hp2 : 0 < (1 / 2) * (1 / Real.sqrt (6 * (k : ℝ))) := by positivity
      have heq : Real.sqrt (3 / 2) / (6 * Real.sqrt (k : ℝ)) = (1 / 2) * (1 / Real.sqrt (6 * (k : ℝ))) := by
        nlinarith only [hsq, hp1, hp2]
      rw [neg_div, heq]; ring
    rw [hskew]; ring
  have hFA_eq_u : F_A = (2 / 3) * (1 + ((k : ℝ) / 3 + u) / (2 * ((k : ℝ) / 3 - 2 * u + 1))) := by
    dsimp only [F_A, fac]; rw [hnm_cast]
    have h1 : (m : ℝ) = (k : ℝ) / 3 + u := by dsimp only [u]; ring
    rw [h1]; congr 3; ring
  have ⟨hFAB_bd, hFAB_err⟩ := stdOddPMF_FAB_err_be hk100 hu_abs hu_eq hα2 rfl hw_eq hw_abs hαz_abs hFA_eq_u rfl
  have hB_id : B = -((z ^ 2 / 2) * (w / (1 - w))) - (α * z + 1 / (12 * (k : ℝ))) / (1 - w) := by
    dsimp only [B]
    have h9u : 9 * u ^ 2 / (2 * (n : ℝ)) = (z ^ 2 / 2 + α * z + 1 / (12 * (k : ℝ))) / (1 - w) := by
      rw [hn_w, hu_eq]
      have h1 : (27 / (4 * (k : ℝ))) * (σ * z + 1 / 9) ^ 2 = z ^ 2 / 2 + α * z + 1 / (12 * (k : ℝ)) := by
        rw [← hσ_α]
        calc (27 / (4 * (k : ℝ))) * (σ * z + 1 / 9) ^ 2
            = (27 / (4 * (k : ℝ))) * (σ ^ 2 * z ^ 2 + (2 / 9) * σ * z + 1 / 81) := by ring
          _ = (27 / (4 * (k : ℝ))) * (2 * (k : ℝ) / 27 * z ^ 2 + (2 / 9) * σ * z + 1 / 81) := by rw [hσ2]
          _ = z ^ 2 / 2 + 3 * σ / (2 * (k : ℝ)) * z + 1 / (12 * (k : ℝ)) := by
              field_simp [ne_of_gt hk_pos]; ring
      calc 9 * (σ * z + 1 / 9) ^ 2 / (2 * (2 * (k : ℝ) / 3 * (1 - w)))
          = ((27 / (4 * (k : ℝ))) * (σ * z + 1 / 9) ^ 2) / (1 - w) := by
              field_simp [ne_of_gt hk_pos, ne_of_gt h1mw_pos]; ring
        _ = (z ^ 2 / 2 + α * z + 1 / (12 * (k : ℝ))) / (1 - w) := by rw [h1]
    rw [h9u]; field_simp [ne_of_gt h1mw_pos]; ring
  have hexpB_err := stdOddPMF_expB_err_be hk100 hα2 hw_eq hw_abs hαz_abs hB_id
  have hstep2 : |G_std - E| ≤ 19760 * Real.exp (-(z ^ 2 / 8)) / ((k : ℝ) * Real.sqrt (k : ℝ)) := by
    have hpref_pos : 0 < (1 / σ) * gaussianPDF z := mul_pos (by positivity) (gaussianPDF_pos z)
    rw [hGstd_fact, hE_fact, ← mul_sub, abs_mul, abs_of_pos hpref_pos]
    exact stdOddPMF_combine_step_be hk_pos hα2 hαz_abs hFAB_bd hFAB_err hexpB_err
  have htri : |stdOddPMF k m - E| ≤ |stdOddPMF k m - G_std| + |G_std - E| := by
    rw [show stdOddPMF k m - E = (stdOddPMF k m - G_std) + (G_std - E) by ring]; exact abs_add_le _ _
  have hsum : 240 * Real.exp (-(z ^ 2 / 8)) / ((k : ℝ) * Real.sqrt (k : ℝ)) +
      19760 * Real.exp (-(z ^ 2 / 8)) / ((k : ℝ) * Real.sqrt (k : ℝ)) =
      20000 * Real.exp (-(z ^ 2 / 8)) / ((k : ℝ) * Real.sqrt (k : ℝ)) := by ring
  linarith only [htri, hstep1, hstep2, hsum]

/-- Pure-algebra recurrence MGF bound for `stdOddPMF`: for `u > 0`, `r > 0` with
`(1/2) * r + u / 2 ≤ r^2` and `(1 + u) / 2 ≤ 2 * r`, `∑_{m ≤ k} stdOddPMF k m * u^m ≤ 2 * r^k`. -/
private lemma stdOddPMF_mgf_le_be {u r : ℝ} (hu : 0 < u) (hr : 0 < r)
    (hrec : (1 / 2 : ℝ) * r + u / 2 ≤ r ^ 2) (h1 : (1 + u) / 2 ≤ 2 * r) :
    ∀ k : ℕ, ∑ m ∈ Finset.range (k + 1), stdOddPMF k m * u ^ m ≤ 2 * r ^ k := by
  have hstrong : ∀ N : ℕ, ∀ k ≤ N, ∑ m ∈ Finset.range (k + 1), stdOddPMF k m * u ^ m ≤ 2 * r ^ k := by
    intro N
    induction N with
    | zero =>
      intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      simp [stdOddPMF_zero]
    | succ N ih =>
      intro k hk
      by_cases hle : k ≤ N
      · exact ih k hle
      · have hkeq : k = N + 1 := by omega
        subst hkeq
        cases N with
        | zero =>
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
            stdOddPMF_one, pow_zero, pow_one, mul_one, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
          linarith only [h1]
        | succ n =>
          have hstep : ∑ m ∈ Finset.range (n + 3), stdOddPMF (n + 2) m * u ^ m =
              (1 / 2 : ℝ) * (∑ m ∈ Finset.range (n + 2), stdOddPMF (n + 1) m * u ^ m) +
              (u / 2) * (∑ m ∈ Finset.range (n + 1), stdOddPMF n m * u ^ m) := by
            have hzero_top : stdOddPMF (n + 1) (n + 2) = 0 := by
              unfold stdOddPMF; simp [show ¬ (n + 2 ≤ n + 1) by omega]
            have hzero_n : stdOddPMF n (n + 1) = 0 := by
              unfold stdOddPMF; simp [show ¬ (n + 1 ≤ n) by omega]
            have hsplit : ∑ m ∈ Finset.range (n + 3), stdOddPMF (n + 2) m * u ^ m =
                (1 / 2 : ℝ) * (∑ m ∈ Finset.range (n + 3), stdOddPMF (n + 1) m * u ^ m) +
                (1 / 2 : ℝ) * (∑ m ∈ Finset.range (n + 3), (if 1 ≤ m then stdOddPMF n (m - 1) else 0) * u ^ m) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [stdOddPMF_rec]; ring
            rw [hsplit]
            have hA : ∑ m ∈ Finset.range (n + 3), stdOddPMF (n + 1) m * u ^ m =
                ∑ m ∈ Finset.range (n + 2), stdOddPMF (n + 1) m * u ^ m := by
              rw [Finset.sum_range_succ, hzero_top, zero_mul, add_zero]
            have hB : ∑ m ∈ Finset.range (n + 3), (if 1 ≤ m then stdOddPMF n (m - 1) else 0) * u ^ m =
                u * ∑ m ∈ Finset.range (n + 1), stdOddPMF n m * u ^ m := by
              rw [Finset.sum_range_succ']
              simp only [show ¬ (1 ≤ 0) by decide, ↓reduceIte, zero_mul, add_zero,
                show ∀ m : ℕ, 1 ≤ m + 1 from fun _ => by omega, Nat.add_sub_cancel]
              rw [Finset.sum_range_succ, hzero_n, zero_mul, add_zero, Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [pow_succ']; ring
            rw [hA, hB]; ring
          rw [hstep]
          have ih1 := ih (n + 1) (by omega)
          have ih0 := ih n (by omega)
          calc (1 / 2 : ℝ) * (∑ m ∈ Finset.range (n + 2), stdOddPMF (n + 1) m * u ^ m) +
                (u / 2) * (∑ m ∈ Finset.range (n + 1), stdOddPMF n m * u ^ m)
              ≤ (1 / 2 : ℝ) * (2 * r ^ (n + 1)) + (u / 2) * (2 * r ^ n) :=
                add_le_add (mul_le_mul_of_nonneg_left ih1 (by norm_num))
                  (mul_le_mul_of_nonneg_left ih0 (by positivity))
            _ = 2 * ((1 / 2 : ℝ) * r + u / 2) * r ^ n := by rw [pow_succ]; ring
            _ ≤ 2 * r ^ 2 * r ^ n := mul_le_mul_of_nonneg_right (by linarith only [hrec]) (by positivity)
            _ = 2 * r ^ (n + 2) := by rw [pow_add]; ring
  exact fun k => hstrong k k (le_refl k)

/-- Pure-algebra Chernoff tail bounds for `stdOddPMF` outside `[⌈3k/10⌉₊, ⌊3k/8⌋₊]`: both `≤ 800 / k`. -/
private lemma stdOddPMF_tails_be {k : ℕ} (hk : 100 ≤ k) :
    (∑ m ∈ (Finset.range (k + 1)).filter (fun m => 10 * m < 3 * k), stdOddPMF k m) ≤ 800 / (k : ℝ) ∧
    (∑ m ∈ (Finset.range (k + 1)).filter (fun m => 3 * k < 8 * m), stdOddPMF k m) ≤ 800 / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨?_, ?_⟩
  · -- Left tail `10 m < 3 k`: `t = 19/20`, `u = t^10`, `r = 171/200`!
    set t : ℝ := 19 / 20
    set u : ℝ := t ^ 10
    set r : ℝ := 171 / 200
    have hmgf := stdOddPMF_mgf_le_be (u := u) (r := r) (by positivity) (by positivity)
      (by dsimp only [u, t, r]; norm_num) (by dsimp only [u, t, r]; norm_num) k
    have hmarkov : (t ^ 3) ^ k * ∑ m ∈ (Finset.range (k + 1)).filter (fun m => 10 * m < 3 * k), stdOddPMF k m ≤
        2 * r ^ k := by
      rw [Finset.mul_sum]
      calc ∑ m ∈ (Finset.range (k + 1)).filter (fun m => 10 * m < 3 * k), (t ^ 3) ^ k * stdOddPMF k m
          ≤ ∑ m ∈ (Finset.range (k + 1)).filter (fun m => 10 * m < 3 * k), stdOddPMF k m * u ^ m := by
              refine Finset.sum_le_sum fun m hm => ?_
              have h10m : 10 * m ≤ 3 * k := by have := (Finset.mem_filter.mp hm).2; omega
              have hpow : (t ^ 3) ^ k ≤ u ^ m := by
                dsimp only [u]; rw [← pow_mul, ← pow_mul]
                exact pow_le_pow_of_le_one (by norm_num [t]) (by norm_num [t]) h10m
              rw [mul_comm (stdOddPMF k m)]
              exact mul_le_mul_of_nonneg_right hpow (stdOddPMF_nonneg k m)
        _ ≤ ∑ m ∈ Finset.range (k + 1), stdOddPMF k m * u ^ m :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun m _ _ => mul_nonneg (stdOddPMF_nonneg k m) (by positivity)
        _ ≤ 2 * r ^ k := hmgf
    have hdiv : ∑ m ∈ (Finset.range (k + 1)).filter (fun m => 10 * m < 3 * k), stdOddPMF k m ≤
        2 * (6840 / 6859 : ℝ) ^ k := by
      have ht3_pos : 0 < (t ^ 3) ^ k := by positivity
      have h1 := (le_div_iff₀' ht3_pos).mpr hmarkov
      rw [mul_div_assoc, ← div_pow] at h1
      have hrat : r / t ^ 3 = 6840 / 6859 := by dsimp only [r, t]; norm_num
      rwa [hrat] at h1
    have hgeom := geom_pow_le_div_be (r := 6840 / 6859) (by norm_num) (by norm_num) (show 1 ≤ k by omega)
    norm_num at hgeom
    have h2 : 2 * ((6859 / 19 : ℝ) / (k : ℝ)) ≤ 800 / (k : ℝ) := by
      rw [show 2 * ((6859 / 19 : ℝ) / (k : ℝ)) = (13718 / 19 : ℝ) / (k : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hk_pos)
    linarith only [hdiv, mul_le_mul_of_nonneg_left hgeom (by norm_num : (0 : ℝ) ≤ 2), h2]
  · -- Right tail `3 k < 8 m`: `t = 21/20`, `u = t^8`, `r = 23/20`!
    set t : ℝ := 21 / 20
    set u : ℝ := t ^ 8
    set r : ℝ := 23 / 20
    have hmgf := stdOddPMF_mgf_le_be (u := u) (r := r) (by positivity) (by positivity)
      (by dsimp only [u, t, r]; norm_num) (by dsimp only [u, t, r]; norm_num) k
    have hmarkov : (t ^ 3) ^ k * ∑ m ∈ (Finset.range (k + 1)).filter (fun m => 3 * k < 8 * m), stdOddPMF k m ≤
        2 * r ^ k := by
      rw [Finset.mul_sum]
      calc ∑ m ∈ (Finset.range (k + 1)).filter (fun m => 3 * k < 8 * m), (t ^ 3) ^ k * stdOddPMF k m
          ≤ ∑ m ∈ (Finset.range (k + 1)).filter (fun m => 3 * k < 8 * m), stdOddPMF k m * u ^ m := by
              refine Finset.sum_le_sum fun m hm => ?_
              have h8m : 3 * k ≤ 8 * m := by have := (Finset.mem_filter.mp hm).2; omega
              have hpow : (t ^ 3) ^ k ≤ u ^ m := by
                dsimp only [u]; rw [← pow_mul, ← pow_mul]
                exact pow_le_pow_right₀ (by norm_num [t] : (1 : ℝ) ≤ t) h8m
              rw [mul_comm (stdOddPMF k m)]
              exact mul_le_mul_of_nonneg_right hpow (stdOddPMF_nonneg k m)
        _ ≤ ∑ m ∈ Finset.range (k + 1), stdOddPMF k m * u ^ m :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun m _ _ => mul_nonneg (stdOddPMF_nonneg k m) (by positivity)
        _ ≤ 2 * r ^ k := hmgf
    have hdiv : ∑ m ∈ (Finset.range (k + 1)).filter (fun m => 3 * k < 8 * m), stdOddPMF k m ≤
        2 * (9200 / 9261 : ℝ) ^ k := by
      have ht3_pos : 0 < (t ^ 3) ^ k := by positivity
      have h1 := (le_div_iff₀' ht3_pos).mpr hmarkov
      rw [mul_div_assoc, ← div_pow] at h1
      have hrat : r / t ^ 3 = 9200 / 9261 := by dsimp only [r, t]; norm_num
      rwa [hrat] at h1
    have hgeom := geom_pow_le_div_be (r := 9200 / 9261) (by norm_num) (by norm_num) (show 1 ≤ k by omega)
    norm_num at hgeom
    have h2 : 2 * ((9261 / 61 : ℝ) / (k : ℝ)) ≤ 800 / (k : ℝ) := by
      rw [show 2 * ((9261 / 61 : ℝ) / (k : ℝ)) = (18522 / 61 : ℝ) / (k : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hk_pos)
    linarith only [hdiv, mul_le_mul_of_nonneg_left hgeom (by norm_num : (0 : ℝ) ≤ 2), h2]

/-! ### Sub-block 2C: Exact `O(1/k)` Discrete Edgeworth Expansions, Sharp Berry–Esseen Constants, & `Θ(1/√k)` Sharpness -/

/-- Exact total mass `∑_{m ≤ k} stdOddPMF k m = 1` for all `k : ℕ`, proved directly from `stdOddPMF_rec`. -/
private lemma stdOddPMF_sum_eq_one_be : ∀ k : ℕ, ∑ m ∈ Finset.range (k + 1), stdOddPMF k m = 1 := by
  have hstrong : ∀ N : ℕ, ∀ k ≤ N, ∑ m ∈ Finset.range (k + 1), stdOddPMF k m = 1 := by
    intro N
    induction N with
    | zero =>
      intro k hk; have hk0 : k = 0 := by omega
      subst hk0; simp [stdOddPMF_zero]
    | succ N ih =>
      intro k hk
      by_cases hle : k ≤ N
      · exact ih k hle
      · have hkeq : k = N + 1 := by omega
        subst hkeq
        cases N with
        | zero =>
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
            stdOddPMF_one, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
          norm_num
        | succ n =>
          have hzero_top : stdOddPMF (n + 1) (n + 2) = 0 := by
            unfold stdOddPMF; simp [show ¬ (n + 2 ≤ n + 1) by omega]
          have hzero_n : stdOddPMF n (n + 1) = 0 := by
            unfold stdOddPMF; simp [show ¬ (n + 1 ≤ n) by omega]
          have hsplit : ∑ m ∈ Finset.range (n + 3), stdOddPMF (n + 2) m =
              (1 / 2 : ℝ) * (∑ m ∈ Finset.range (n + 3), stdOddPMF (n + 1) m) +
              (1 / 2 : ℝ) * (∑ m ∈ Finset.range (n + 3), if 1 ≤ m then stdOddPMF n (m - 1) else 0) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun m _ => stdOddPMF_rec n m
          have hA : ∑ m ∈ Finset.range (n + 3), stdOddPMF (n + 1) m =
              ∑ m ∈ Finset.range (n + 2), stdOddPMF (n + 1) m := by
            rw [Finset.sum_range_succ, hzero_top, add_zero]
          have hB : ∑ m ∈ Finset.range (n + 3), (if 1 ≤ m then stdOddPMF n (m - 1) else 0) =
              ∑ m ∈ Finset.range (n + 1), stdOddPMF n m := by
            rw [Finset.sum_range_succ']
            simp only [show ¬ (1 ≤ 0) by decide, ↓reduceIte, add_zero,
              show ∀ m : ℕ, 1 ≤ m + 1 from fun _ => by omega, Nat.add_sub_cancel]
            rw [Finset.sum_range_succ, hzero_n, add_zero]
          rw [hsplit, hA, hB, ih (n + 1) (by omega), ih n (by omega)]; norm_num
  exact fun k => hstrong k k (le_refl k)

/-- Global uniform bound on `edgeworthContCorrCDF` and `edgeworthCDF` (for finite-`k` base cases). -/
private lemma edgeworth_global_bound_be {μ σ γ₃ : ℝ} {k : ℕ} (hk : 1 ≤ k) (hσ : 0 < σ)
    (hγ : |γ₃| ≤ 4) (x : ℝ) :
    |edgeworthContCorrCDF γ₃ k x| ≤ 4 ∧ |edgeworthCDF μ σ γ₃ k x| ≤ 4 + 1 / σ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hrtk1 : (1 : ℝ) ≤ Real.sqrt (k : ℝ) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (k : ℝ) := Real.sqrt_le_sqrt hk1
  have hpdf_le : gaussianPDF x ≤ 1 := by
    unfold gaussianPDF
    have h1 : 1 / Real.sqrt (2 * Real.pi) ≤ 1 := by
      rw [div_le_one (Real.sqrt_pos.mpr (by positivity))]
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_le_sqrt (by linarith only [Real.pi_gt_three])
    have h2 : Real.exp (-(x ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [sq_nonneg x])
    nlinarith only [h1, h2, Real.exp_pos (-(x ^ 2 / 2))]
  have hskew_bd : |γ₃ / (6 * Real.sqrt (k : ℝ)) * (x ^ 2 - 1) * gaussianPDF x| ≤ 3 := by
    rw [abs_mul, abs_mul, abs_of_pos (gaussianPDF_pos x)]
    have hc : |γ₃ / (6 * Real.sqrt (k : ℝ))| ≤ 2 / 3 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 6 * Real.sqrt (k : ℝ)), div_le_iff₀ (by positivity)]
      linarith only [hγ, hrtk1]
    have hx : |x ^ 2 - 1| * gaussianPDF x ≤ 3 := by
      have h1 : |x ^ 2 - 1| ≤ x ^ 2 + 1 := by
        have := abs_sub (x ^ 2) (1 : ℝ); rw [abs_of_nonneg (sq_nonneg x), abs_one] at this; exact this
      have h2 : gaussianPDF x ≤ Real.exp (-(x ^ 2 / 2)) := by
        unfold gaussianPDF
        have hinv : 1 / Real.sqrt (2 * Real.pi) ≤ 1 := by
          rw [div_le_one (Real.sqrt_pos.mpr (by positivity))]
          calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
            _ ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_le_sqrt (by linarith only [Real.pi_gt_three])
        exact le_trans (mul_le_mul_of_nonneg_right hinv (le_of_lt (Real.exp_pos _))) (one_mul _).le
      have hu := pow_mul_exp_neg_le_factorial_be (show (0 : ℝ) ≤ x ^ 2 / 2 by positivity) 1
      norm_num [Nat.factorial] at hu
      have he1 : Real.exp (-(x ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [sq_nonneg x])
      calc |x ^ 2 - 1| * gaussianPDF x ≤ (x ^ 2 + 1) * Real.exp (-(x ^ 2 / 2)) :=
            mul_le_mul h1 h2 (le_of_lt (gaussianPDF_pos x)) (by positivity)
        _ = 2 * ((x ^ 2 / 2) * Real.exp (-(x ^ 2 / 2))) + Real.exp (-(x ^ 2 / 2)) := by ring
        _ ≤ 2 * 1 + 1 := by linarith only [hu, he1]
        _ = 3 := by norm_num
    rw [mul_assoc]
    calc |γ₃ / (6 * Real.sqrt (k : ℝ))| * (|x ^ 2 - 1| * gaussianPDF x)
        ≤ (2 / 3) * 3 := mul_le_mul hc hx (mul_nonneg (abs_nonneg _) (le_of_lt (gaussianPDF_pos x))) (by norm_num)
      _ = 2 := by norm_num
      _ ≤ 3 := by norm_num
  have hcdf_abs : |gaussianCDF x| ≤ 1 := by
    rw [abs_of_pos (gaussianCDF_pos_and_lt_one x).1]; exact le_of_lt (gaussianCDF_pos_and_lt_one x).2
  refine ⟨?_, ?_⟩
  · unfold edgeworthContCorrCDF
    exact le_trans (abs_sub _ _) (by linarith only [hcdf_abs, hskew_bd])
  · unfold edgeworthCDF
    have hlat : |(1 / 2 - Int.fract (μ + x * σ)) / σ * gaussianPDF x| ≤ 1 / σ := by
      rw [abs_mul, abs_div, abs_of_pos hσ, abs_of_pos (gaussianPDF_pos x)]
      have hfr0 : 0 ≤ Int.fract (μ + x * σ) := Int.fract_nonneg _
      have hfr1 : Int.fract (μ + x * σ) < 1 := Int.fract_lt_one _
      have hhalf : |1 / 2 - Int.fract (μ + x * σ)| ≤ 1 := abs_le.mpr ⟨by linarith only [hfr1], by linarith only [hfr0]⟩
      calc |1 / 2 - Int.fract (μ + x * σ)| / σ * gaussianPDF x
          ≤ (1 / σ) * 1 := mul_le_mul (div_le_div_of_nonneg_right hhalf (le_of_lt hσ)) hpdf_le (le_of_lt (gaussianPDF_pos x)) (by positivity)
        _ = 1 / σ := mul_one _
    have hrw : gaussianCDF x + ((1 / 2 - Int.fract (μ + x * σ)) / σ -
          γ₃ / (6 * Real.sqrt (k : ℝ)) * (x ^ 2 - 1)) * gaussianPDF x =
        gaussianCDF x + (1 / 2 - Int.fract (μ + x * σ)) / σ * gaussianPDF x -
          γ₃ / (6 * Real.sqrt (k : ℝ)) * (x ^ 2 - 1) * gaussianPDF x := by ring
    rw [hrw]
    have htri : |gaussianCDF x + (1 / 2 - Int.fract (μ + x * σ)) / σ * gaussianPDF x -
          γ₃ / (6 * Real.sqrt (k : ℝ)) * (x ^ 2 - 1) * gaussianPDF x| ≤
        |gaussianCDF x| + |(1 / 2 - Int.fract (μ + x * σ)) / σ * gaussianPDF x| +
          |γ₃ / (6 * Real.sqrt (k : ℝ)) * (x ^ 2 - 1) * gaussianPDF x| :=
      le_trans (abs_sub _ _) (add_le_add (abs_add_le _ _) le_rfl)
    linarith only [htri, hcdf_abs, hlat, hskew_bd]

/-- **Map 1 (`T^k` Binomial) Exact `O(1/k)` Edgeworth Expansion (`compOddCDF_edgeworth_exact`)**:
both the continuity-corrected CDF bound and the full lattice-sawtooth Edgeworth CDF bound hold
uniformly across ALL `k ≥ 1`, ALL `m : ℕ`, and ALL `x ∈ ℝ`! -/
theorem compOddCDF_edgeworth_exact :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
      (∀ m : ℕ, |compOddCDF k m -
          edgeworthContCorrCDF compSkewness k
            (((m : ℝ) + 1 / 2 - (k : ℝ) / 2) / (Real.sqrt (k : ℝ) / 2))| ≤ C / (k : ℝ)) ∧
      (∀ x : ℝ, |(∑ j ∈ (Finset.range (k + 1)).filter
            (fun j : ℕ => (j : ℝ) ≤ (k : ℝ) / 2 + x * (Real.sqrt (k : ℝ) / 2)), compOddPMF k j) -
          edgeworthCDF ((k : ℝ) / 2) (Real.sqrt (k : ℝ) / 2) compSkewness k x| ≤ C / (k : ℝ)) := by
  refine ⟨20000, by norm_num, fun k hk => ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  set μ : ℝ := (k : ℝ) / 2
  set σ : ℝ := Real.sqrt (k : ℝ) / 2
  have hσ_pos : 0 < σ := by dsimp only [σ]; positivity
  have hσ_eq : σ = (1 / 2 : ℝ) * Real.sqrt (k : ℝ) := by dsimp only [σ]; ring
  let F_disc : ℤ → ℝ := fun m => if m < 0 then 0 else compOddCDF k m.toNat
  have hF_nat : ∀ m : ℕ, F_disc (m : ℤ) = compOddCDF k m := fun m => by
    dsimp only [F_disc]; simp
  have hF_filter : ∀ x : ℝ, (∑ j ∈ (Finset.range (k + 1)).filter (fun j : ℕ => (j : ℝ) ≤ μ + x * σ), compOddPMF k j) =
      F_disc ⌊μ + x * σ⌋ := by
    intro x
    dsimp only [F_disc]
    split_ifs with hneg
    · have hlt0 : μ + x * σ < 0 := by
        by_contra hge
        have h0 : (0 : ℤ) ≤ ⌊μ + x * σ⌋ := Int.le_floor.mpr (by simpa using not_lt.mp hge)
        omega
      refine Finset.sum_eq_zero fun j hj => ?_
      have hle := (Finset.mem_filter.mp hj).2
      have hnn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      linarith only [hle, hlt0, hnn]
    · have hge0 : 0 ≤ ⌊μ + x * σ⌋ := not_lt.mp hneg
      set M : ℕ := ⌊μ + x * σ⌋.toNat
      have hM_cast : (M : ℤ) = ⌊μ + x * σ⌋ := Int.toNat_of_nonneg hge0
      unfold compOddCDF
      have hset : (Finset.range (k + 1)).filter (fun j : ℕ => (j : ℝ) ≤ μ + x * σ) =
          Finset.range (min (k + 1) (M + 1)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]
        constructor
        · rintro ⟨hj1, hj2⟩
          refine ⟨hj1, ?_⟩
          have hleZ : (j : ℤ) ≤ ⌊μ + x * σ⌋ := Int.le_floor.mpr (by simpa using hj2)
          omega
        · rintro ⟨hj1, hj2⟩
          refine ⟨hj1, ?_⟩
          have hleZ : (j : ℤ) ≤ ⌊μ + x * σ⌋ := by omega
          exact_mod_cast Int.le_floor.mp hleZ
      rw [hset]
      by_cases hMk : M ≤ k
      · rw [min_eq_right (by omega : M + 1 ≤ k + 1)]
      · rw [min_eq_left (by omega : k + 1 ≤ M + 1)]
        refine Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ M + 1)) fun j _ hnot => ?_
        have hjk : k < j := by rw [Finset.mem_range] at hnot; omega
        unfold compOddPMF
        rw [Nat.choose_eq_zero_of_lt hjk, Nat.cast_zero, zero_div]
  have hF_bounds : ∀ m : ℤ, 0 ≤ F_disc m ∧ F_disc m ≤ 1 := by
    intro m; dsimp only [F_disc]; split_ifs with h
    · exact ⟨le_rfl, zero_le_one⟩
    · unfold compOddCDF
      refine ⟨Finset.sum_nonneg fun j _ => compOddPMF_nonneg k j, ?_⟩
      rw [← compOddPMF_sum_eq_one k]
      by_cases hle : m.toNat ≤ k
      · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun j _ _ => compOddPMF_nonneg k j
      · have heq : ∑ j ∈ Finset.range (m.toNat + 1), compOddPMF k j = ∑ j ∈ Finset.range (k + 1), compOddPMF k j := by
          symm
          refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hnot => ?_
          rw [Finset.mem_range] at hnot; unfold compOddPMF
          rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_div]
        linarith only [heq]
  by_cases hk16 : k < 16
  · have hγ : |compSkewness| ≤ 4 := by unfold compSkewness; norm_num
    have hσ_ge : 1 / 2 ≤ σ := by
      dsimp only [σ]
      have : (1 : ℝ) ≤ Real.sqrt (k : ℝ) := by
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (k : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hk)
      linarith only [this]
    have hinv_σ : 1 / σ ≤ 2 := by rw [div_le_iff₀ hσ_pos]; linarith only [hσ_ge]
    have hk_le16 : (k : ℝ) ≤ 16 := by exact_mod_cast le_of_lt hk16
    refine ⟨fun m => ?_, fun x => ?_⟩
    · have hb := (edgeworth_global_bound_be (μ := μ) (σ := σ) hk hσ_pos hγ (((m : ℝ) + 1 / 2 - μ) / σ)).1
      have hFm := hF_bounds (m : ℤ); rw [hF_nat] at hFm
      have htri : |compOddCDF k m - edgeworthContCorrCDF compSkewness k (((m : ℝ) + 1 / 2 - μ) / σ)| ≤ 5 := by
        have := abs_sub (compOddCDF k m) (edgeworthContCorrCDF compSkewness k (((m : ℝ) + 1 / 2 - μ) / σ))
        rw [abs_of_nonneg hFm.1] at this; linarith only [this, hFm.2, hb]
      have h5 : (5 : ℝ) ≤ 20000 / (k : ℝ) := by rw [le_div_iff₀ hk_pos]; linarith only [hk_le16]
      linarith only [htri, h5]
    · rw [hF_filter]
      have hb := (edgeworth_global_bound_be (μ := μ) (σ := σ) hk hσ_pos hγ x).2
      have hFx := hF_bounds ⌊μ + x * σ⌋
      have htri : |F_disc ⌊μ + x * σ⌋ - edgeworthCDF μ σ compSkewness k x| ≤ 7 := by
        have := abs_sub (F_disc ⌊μ + x * σ⌋) (edgeworthCDF μ σ compSkewness k x)
        rw [abs_of_nonneg hFx.1] at this; linarith only [this, hFx.2, hb, hinv_σ]
      have h7 : (7 : ℝ) ≤ 20000 / (k : ℝ) := by rw [le_div_iff₀ hk_pos]; linarith only [hk_le16]
      linarith only [htri, h7]
  · have hk_ge16 : 16 ≤ k := by omega
    have hk16R : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge16
    have hσ1 : 1 ≤ σ := by
      dsimp only [σ]
      have : (4 : ℝ) ≤ Real.sqrt (k : ℝ) := by
        calc (4 : ℝ) = Real.sqrt (4 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
          _ ≤ Real.sqrt (k : ℝ) := Real.sqrt_le_sqrt (by linarith only [hk16R])
      linarith only [this]
    set m_lo : ℕ := (k + 3) / 4
    set m_hi : ℕ := (3 * k) / 4
    have hF_mono : Monotone F_disc := by
      intro a b hab
      dsimp only [F_disc]
      split_ifs with ha hb hb
      · exact le_rfl
      · exact Finset.sum_nonneg fun j _ => compOddPMF_nonneg k j
      · omega
      · unfold compOddCDF
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun j _ _ => compOddPMF_nonneg k j
    have hF_step : ∀ m : ℕ, F_disc (m : ℤ) - F_disc ((m : ℤ) - 1) = compOddPMF k m := by
      intro m
      cases m with
      | zero =>
        dsimp only [F_disc]; simp [compOddCDF]
      | succ m =>
        dsimp only [F_disc]
        have h1 : ¬ ((m + 1 : ℕ) : ℤ) < 0 := by omega
        have h2 : ¬ (((m + 1 : ℕ) : ℤ) - 1) < 0 := by omega
        simp only [h1, h2, ↓reduceIte]
        have ht1 : ((m + 1 : ℕ) : ℤ).toNat = m + 1 := by omega
        have ht2 : (((m + 1 : ℕ) : ℤ) - 1).toNat = m := by omega
        rw [ht1, ht2]; unfold compOddCDF; rw [Finset.sum_range_succ]; ring
    have htails := compOddPMF_tails_be hk_ge16
    have hF_left : F_disc ((m_lo : ℤ) - 1) ≤ 256 / (k : ℝ) := by
      dsimp only [F_disc]
      have hge0 : ¬ ((m_lo : ℤ) - 1) < 0 := by dsimp only [m_lo]; omega
      simp only [hge0, ↓reduceIte]
      have ht : ((m_lo : ℤ) - 1).toNat = m_lo - 1 := by dsimp only [m_lo]; omega
      rw [ht]; unfold compOddCDF
      have hsub : Finset.range (m_lo - 1 + 1) ⊆ (Finset.range (k + 1)).filter (fun j => 4 * j ≤ k) := by
        intro j hj; rw [Finset.mem_range] at hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp only [m_lo] at hj; omega),
          by dsimp only [m_lo] at hj; omega⟩
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => compOddPMF_nonneg k j
      have h10 : 10 / (k : ℝ) ≤ 256 / (k : ℝ) := div_le_div_of_nonneg_right (by norm_num) (le_of_lt hk_pos)
      linarith only [hle, htails.1, h10]
    have hF_right : 1 - F_disc (m_hi : ℤ) ≤ 256 / (k : ℝ) := by
      rw [hF_nat, ← compOddPMF_sum_eq_one k]; unfold compOddCDF
      have hdiff : ∑ j ∈ Finset.range (k + 1), compOddPMF k j - ∑ j ∈ Finset.range (m_hi + 1), compOddPMF k j =
          ∑ j ∈ (Finset.range (k + 1)) \ Finset.range (m_hi + 1), compOddPMF k j := by
        have hsub : Finset.range (m_hi + 1) ⊆ Finset.range (k + 1) := Finset.range_mono (by dsimp only [m_hi]; omega)
        linarith only [Finset.sum_sdiff hsub (f := compOddPMF k)]
      rw [hdiff]
      have hsub : (Finset.range (k + 1)) \ Finset.range (m_hi + 1) ⊆
          (Finset.range (k + 1)).filter (fun j => 3 * k ≤ 4 * j) := by
        intro j hj; rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj.1, by dsimp only [m_hi] at hj; omega⟩
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => compOddPMF_nonneg k j
      have h10 : 10 / (k : ℝ) ≤ 256 / (k : ℝ) := div_le_div_of_nonneg_right (by norm_num) (le_of_lt hk_pos)
      linarith only [hle, htails.2, h10]
    have hE_left : ∀ m : ℤ, m < (m_lo : ℤ) →
        |edgeworthContCorrCDF compSkewness k (((m : ℝ) + 1 / 2 - μ) / σ)| ≤ 256 / (k : ℝ) := by
      intro m hm
      have hm_le : (m : ℝ) ≤ (m_lo : ℝ) - 1 := by exact_mod_cast (by omega : m ≤ (m_lo : ℤ) - 1)
      have hmlo_le : (m_lo : ℝ) ≤ (k : ℝ) / 4 + 3 / 4 := by
        have : 4 * m_lo ≤ k + 3 := Nat.mul_div_le (k + 3) 4
        have hcast : 4 * (m_lo : ℝ) ≤ (k : ℝ) + 3 := by exact_mod_cast this
        linarith only [hcast]
      set z : ℝ := -(((m : ℝ) + 1 / 2 - μ) / σ)
      have hz_ge : Real.sqrt (k : ℝ) / 4 ≤ z := by
        dsimp only [z, μ, σ]
        rw [← neg_div, div_le_div_iff₀ (by norm_num) (by positivity)]
        have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt (le_of_lt hk_pos)
        nlinarith only [hm_le, hmlo_le, hk16R, hsq]
      have hz1 : 1 ≤ z := by
        have h4 : (4 : ℝ) ≤ Real.sqrt (k : ℝ) := by
          calc (4 : ℝ) = Real.sqrt (4 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
            _ ≤ Real.sqrt (k : ℝ) := Real.sqrt_le_sqrt (by linarith only [hk16R])
        linarith only [hz_ge, h4]
      have ht := (edgeworthContCorrCDF_tails_be (γ₃ := compSkewness) (by unfold compSkewness; norm_num) hk hz1).2
      rw [show (((m : ℝ) + 1 / 2 - μ) / σ) = -z by dsimp only [z]; ring]
      have hexp : 4 * Real.exp (-(z ^ 2 / 4)) ≤ 256 / (k : ℝ) := by
        have hz2 : (k : ℝ) / 64 ≤ z ^ 2 / 4 := by
          have : (Real.sqrt (k : ℝ) / 4) ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ (by positivity) hz_ge 2
          rw [div_pow, Real.sq_sqrt (le_of_lt hk_pos)] at this; linarith only [this]
        have h1 : Real.exp (-(z ^ 2 / 4)) ≤ Real.exp (-((k : ℝ) / 64)) := Real.exp_le_exp.mpr (by linarith only [hz2])
        have h2 : Real.exp (-((k : ℝ) / 64)) ≤ 64 / (k : ℝ) := by
          rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) hk_pos, one_mul]
          linarith only [Real.add_one_le_exp ((k : ℝ) / 64)]
        have h256 : 4 * (64 / (k : ℝ)) = 256 / (k : ℝ) := by ring
        linarith only [h1, h2, h256]
      linarith only [ht, hexp]
    have hE_right : ∀ m : ℤ, (m_hi : ℤ) ≤ m →
        |1 - edgeworthContCorrCDF compSkewness k (((m : ℝ) + 1 / 2 - μ) / σ)| ≤ 256 / (k : ℝ) := by
      intro m hm
      have hm_ge : (m_hi : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hmhi_ge : (3 * (k : ℝ) - 3) / 4 ≤ (m_hi : ℝ) := by
        have : 3 * k - 3 ≤ 4 * m_hi := by dsimp only [m_hi]; omega
        have hcast : 3 * (k : ℝ) - 3 ≤ 4 * (m_hi : ℝ) := by
          have h1 : (3 * k - 3 : ℕ) ≤ 4 * m_hi := this
          have h2 : ((3 * k - 3 : ℕ) : ℝ) ≤ (4 * m_hi : ℕ) := by exact_mod_cast h1
          rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_mul] at h2
          norm_num at h2; linarith only [h2]
        linarith only [hcast]
      set z : ℝ := ((m : ℝ) + 1 / 2 - μ) / σ
      have hz_ge : Real.sqrt (k : ℝ) / 4 ≤ z := by
        dsimp only [z, μ, σ]
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt (le_of_lt hk_pos)
        nlinarith only [hm_ge, hmhi_ge, hk16R, hsq]
      have hz1 : 1 ≤ z := by
        have h4 : (4 : ℝ) ≤ Real.sqrt (k : ℝ) := by
          calc (4 : ℝ) = Real.sqrt (4 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
            _ ≤ Real.sqrt (k : ℝ) := Real.sqrt_le_sqrt (by linarith only [hk16R])
        linarith only [hz_ge, h4]
      have ht := (edgeworthContCorrCDF_tails_be (γ₃ := compSkewness) (by unfold compSkewness; norm_num) hk hz1).1
      have hexp : 4 * Real.exp (-(z ^ 2 / 4)) ≤ 256 / (k : ℝ) := by
        have hz2 : (k : ℝ) / 64 ≤ z ^ 2 / 4 := by
          have : (Real.sqrt (k : ℝ) / 4) ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ (by positivity) hz_ge 2
          rw [div_pow, Real.sq_sqrt (le_of_lt hk_pos)] at this; linarith only [this]
        have h1 : Real.exp (-(z ^ 2 / 4)) ≤ Real.exp (-((k : ℝ) / 64)) := Real.exp_le_exp.mpr (by linarith only [hz2])
        have h2 : Real.exp (-((k : ℝ) / 64)) ≤ 64 / (k : ℝ) := by
          rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) hk_pos, one_mul]
          linarith only [Real.add_one_le_exp ((k : ℝ) / 64)]
        have h256 : 4 * (64 / (k : ℝ)) = 256 / (k : ℝ) := by ring
        linarith only [h1, h2, h256]
      linarith only [ht, hexp]
    have hloc : ∀ m ∈ Finset.Icc m_lo m_hi,
        |compOddPMF k m - (1 / σ) * edgeworthDensity compSkewness k (((m : ℝ) - μ) / σ)| ≤
          20 * Real.exp (-((((m : ℝ) - μ) / σ) ^ 2 / 8)) / ((k : ℝ) * Real.sqrt (k : ℝ)) := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      have h4lo : k ≤ 4 * m := by dsimp only [m_lo] at hm; omega
      have h4hi : 4 * m ≤ 3 * k := by dsimp only [m_hi] at hm; omega
      have hcond : |2 * (m : ℝ) - (k : ℝ)| ≤ (k : ℝ) / 2 := by
        have h1 : (k : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast h4lo
        have h2 : 4 * (m : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast h4hi
        exact abs_le.mpr ⟨by linarith only [h1], by linarith only [h2]⟩
      have h1 := compOddPMF_local_edgeworth_be hk_ge16 hcond
      have hexp_le : Real.exp (-((((m : ℝ) - μ) / σ) ^ 2 / 4)) ≤ Real.exp (-((((m : ℝ) - μ) / σ) ^ 2 / 8)) :=
        Real.exp_le_exp.mpr (by nlinarith only [sq_nonneg (((m : ℝ) - μ) / σ)])
      exact le_trans h1 (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le (by norm_num)) (by positivity))
    have hmaster := discrete_edgeworth_cdf_of_local_expansion (c_σ := 1 / 2) (C_tail := 256) (C_loc := 20)
      hk (by norm_num) hσ_eq hσ1 (by unfold compSkewness; norm_num) (by norm_num)
      (by dsimp only [m_lo, m_hi]; omega) hF_mono hF_bounds hF_step hF_left hF_right hE_left hE_right hloc
    refine ⟨fun m => ?_, fun x => ?_⟩
    · have h1 := hmaster.1 (m : ℤ); rw [hF_nat, Int.cast_natCast] at h1
      have hC : (2 * (256 : ℝ) + 54 * (1 / 2) * 20 + 3600 / (1 / 2) ^ 2) / (k : ℝ) ≤ 20000 / (k : ℝ) :=
        div_le_div_of_nonneg_right (by norm_num) (le_of_lt hk_pos)
      linarith only [h1, hC]
    · rw [hF_filter]
      have h1 := hmaster.2 x
      have hC : (2 * (256 : ℝ) + 54 * (1 / 2) * 20 + 3601 / (1 / 2) ^ 2 + 3 / (1 / 2)) / (k : ℝ) ≤ 20000 / (k : ℝ) :=
        div_le_div_of_nonneg_right (by norm_num) (le_of_lt hk_pos)
      linarith only [h1, hC]

/-- **Map 2 (`S^k` Negative Binomial `syrSumLaw`) Exact `O(1/k)` Edgeworth Expansion (`syrSumLaw_edgeworth_exact`)**:
both the continuity-corrected CDF bound and the full lattice-sawtooth Edgeworth CDF bound hold
uniformly across ALL `k ≥ 1`, ALL `m : ℕ`, and ALL `x ∈ ℝ`! -/
theorem syrSumLaw_edgeworth_exact :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
      (∀ m : ℕ, |syrSumLaw k (fun S => S ≤ m) -
          edgeworthContCorrCDF syrSkewness k
            (((m : ℝ) + 1 / 2 - 2 * (k : ℝ)) / Real.sqrt (2 * (k : ℝ)))| ≤ C / (k : ℝ)) ∧
      (∀ x : ℝ, |syrSumLaw k (fun S => (S : ℝ) ≤ 2 * (k : ℝ) + x * Real.sqrt (2 * (k : ℝ))) -
          edgeworthCDF (2 * (k : ℝ)) (Real.sqrt (2 * (k : ℝ))) syrSkewness k x| ≤ C / (k : ℝ)) := by
  refine ⟨50000, by norm_num, fun k hk => ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  set μ : ℝ := 2 * (k : ℝ)
  set σ : ℝ := Real.sqrt (2 * (k : ℝ))
  have hσ_pos : 0 < σ := by dsimp only [σ]; positivity
  have hσ_eq : σ = Real.sqrt 2 * Real.sqrt (k : ℝ) := Real.sqrt_mul (by norm_num) (k : ℝ)
  have hγ : |syrSkewness| ≤ 4 := by
    unfold syrSkewness
    rw [abs_of_pos (by positivity), div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have : (1 : ℝ) ≤ Real.sqrt 2 := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by norm_num)
    linarith only [this]
  let F_disc : ℤ → ℝ := fun m => syrSumLaw k (fun S => (S : ℤ) ≤ m)
  have hF_nat : ∀ m : ℕ, F_disc (m : ℤ) = syrSumLaw k (fun S => S ≤ m) := fun m =>
    syrSumLaw_congr k fun S => by exact_mod_cast Iff.rfl
  have hF_real : ∀ x : ℝ, syrSumLaw k (fun S => (S : ℝ) ≤ μ + x * σ) = F_disc ⌊μ + x * σ⌋ := fun x =>
    syrSumLaw_congr k fun S => by simpa [Int.cast_natCast] using (Int.le_floor (a := μ + x * σ) (z := (S : ℤ))).symm
  have hF_bounds : ∀ m : ℤ, 0 ≤ F_disc m ∧ F_disc m ≤ 1 := fun m =>
    ⟨syrSumLaw_nonneg k _, syrSumLaw_le_one k _⟩
  by_cases hk64 : k < 64
  · have hσ1 : 1 ≤ σ := by
      dsimp only [σ]
      have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (2 * (k : ℝ)) := Real.sqrt_le_sqrt (by linarith only [hk1R])
    have hinv_σ : 1 / σ ≤ 1 := (div_le_one hσ_pos).mpr hσ1
    have hk_le64 : (k : ℝ) ≤ 64 := by exact_mod_cast le_of_lt hk64
    refine ⟨fun m => ?_, fun x => ?_⟩
    · have hb := (edgeworth_global_bound_be (μ := μ) (σ := σ) hk hσ_pos hγ (((m : ℝ) + 1 / 2 - μ) / σ)).1
      have hFm := hF_bounds (m : ℤ); rw [hF_nat] at hFm
      have htri : |syrSumLaw k (fun S => S ≤ m) - edgeworthContCorrCDF syrSkewness k (((m : ℝ) + 1 / 2 - μ) / σ)| ≤ 5 := by
        have := abs_sub (syrSumLaw k (fun S => S ≤ m)) (edgeworthContCorrCDF syrSkewness k (((m : ℝ) + 1 / 2 - μ) / σ))
        rw [abs_of_nonneg hFm.1] at this; linarith only [this, hFm.2, hb]
      have h5 : (5 : ℝ) ≤ 50000 / (k : ℝ) := by rw [le_div_iff₀ hk_pos]; linarith only [hk_le64]
      linarith only [htri, h5]
    · rw [hF_real]
      have hb := (edgeworth_global_bound_be (μ := μ) (σ := σ) hk hσ_pos hγ x).2
      have hFx := hF_bounds ⌊μ + x * σ⌋
      have htri : |F_disc ⌊μ + x * σ⌋ - edgeworthCDF μ σ syrSkewness k x| ≤ 6 := by
        have := abs_sub (F_disc ⌊μ + x * σ⌋) (edgeworthCDF μ σ syrSkewness k x)
        rw [abs_of_nonneg hFx.1] at this; linarith only [this, hFx.2, hb, hinv_σ]
      have h6 : (6 : ℝ) ≤ 50000 / (k : ℝ) := by rw [le_div_iff₀ hk_pos]; linarith only [hk_le64]
      linarith only [htri, h6]
  · have hk_ge64 : 64 ≤ k := by omega
    have hk64R : (64 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge64
    have hσ1 : 1 ≤ σ := by
      dsimp only [σ]
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (2 * (k : ℝ)) := Real.sqrt_le_sqrt (by linarith only [hk64R])
    set m_lo : ℕ := (3 * k + 1) / 2
    set m_hi : ℕ := (5 * k) / 2
    have hF_mono : Monotone F_disc := fun a b hab => syrSumLaw_mono k fun S hS => le_trans hS hab
    have hF_step : ∀ m : ℕ, F_disc (m : ℤ) - F_disc ((m : ℤ) - 1) = syrSumProb k m := by
      intro m
      dsimp only [F_disc]
      rw [syrSumLaw_eq_trunc_of_bdd (L := m + 1) (fun S hS => by omega),
        syrSumLaw_eq_trunc_of_bdd (L := m + 1) (fun S hS => by omega)]
      unfold syrSumLawTrunc
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib, Finset.sum_range_succ]
      rw [Finset.sum_eq_zero fun a ha => by
            have ham : a < m := Finset.mem_range.mp ha
            simp [show (a : ℤ) ≤ (m : ℤ) by omega, show (a : ℤ) ≤ (m : ℤ) - 1 by omega]]
      simp [show ¬ ((m : ℤ) ≤ (m : ℤ) - 1) by omega]
    have htails := syrSumLaw_tails_be hk_ge64
    have hF_left : F_disc ((m_lo : ℤ) - 1) ≤ 256 / (k : ℝ) := by
      have hsub : ∀ S : ℕ, (S : ℤ) ≤ (m_lo : ℤ) - 1 → 2 * S < 3 * k := fun S hS => by dsimp only [m_lo] at hS; omega
      exact le_trans (syrSumLaw_mono k hsub) htails.1
    have hF_right : 1 - F_disc (m_hi : ℤ) ≤ 256 / (k : ℝ) := by
      have hcomp := syrSumLaw_add_compl k (fun S => (S : ℤ) ≤ (m_hi : ℤ))
      have heq : 1 - F_disc (m_hi : ℤ) = syrSumLaw k (fun S => ¬ ((S : ℤ) ≤ (m_hi : ℤ))) := by
        dsimp only [F_disc]; linarith only [hcomp]
      rw [heq]
      have hsub : ∀ S : ℕ, ¬ ((S : ℤ) ≤ (m_hi : ℤ)) → 5 * k < 2 * S := fun S hS => by dsimp only [m_hi] at hS; omega
      exact le_trans (syrSumLaw_mono k hsub) htails.2
    have hE_left : ∀ m : ℤ, m < (m_lo : ℤ) →
        |edgeworthContCorrCDF syrSkewness k (((m : ℝ) + 1 / 2 - μ) / σ)| ≤ 256 / (k : ℝ) := by
      intro m hm
      have hm_le : (m : ℝ) ≤ (m_lo : ℝ) - 1 := by exact_mod_cast (by omega : m ≤ (m_lo : ℤ) - 1)
      have hmlo_le : (m_lo : ℝ) ≤ (3 * (k : ℝ) + 1) / 2 := by
        have : 2 * m_lo ≤ 3 * k + 1 := Nat.mul_div_le (3 * k + 1) 2
        have hcast : 2 * (m_lo : ℝ) ≤ 3 * (k : ℝ) + 1 := by exact_mod_cast this
        linarith only [hcast]
      set z : ℝ := -(((m : ℝ) + 1 / 2 - μ) / σ)
      have hz_ge : Real.sqrt (k : ℝ) / (2 * Real.sqrt 2) ≤ z := by
        dsimp only [z, μ]
        rw [← neg_div, hσ_eq, div_le_div_iff₀ (by positivity) (by positivity)]
        have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt (le_of_lt hk_pos)
        have hrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        have hnum : (k : ℝ) / 2 ≤ -((m : ℝ) + 1 / 2 - 2 * (k : ℝ)) := by linarith only [hm_le, hmlo_le]
        calc Real.sqrt (k : ℝ) * (Real.sqrt 2 * Real.sqrt (k : ℝ))
            = Real.sqrt 2 * (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) := by ring
          _ = Real.sqrt 2 * (k : ℝ) := by rw [hsq]
          _ ≤ 2 * Real.sqrt 2 * -((m : ℝ) + 1 / 2 - 2 * (k : ℝ)) := by nlinarith only [hnum, hrt2_pos]
          _ = -((m : ℝ) + 1 / 2 - 2 * (k : ℝ)) * (2 * Real.sqrt 2) := by ring
      have hz2 : (k : ℝ) / 32 ≤ z ^ 2 / 4 := by
        have : (Real.sqrt (k : ℝ) / (2 * Real.sqrt 2)) ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ (by positivity) hz_ge 2
        rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt hk_pos), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at this
        linarith only [this]
      have hz1 : 1 ≤ z := by
        have hz_nn : 0 ≤ z := le_trans (by positivity) hz_ge
        nlinarith only [hz2, hk64R, hz_nn]
      have ht := (edgeworthContCorrCDF_tails_be hγ hk hz1).2
      rw [show (((m : ℝ) + 1 / 2 - μ) / σ) = -z by dsimp only [z]; ring]
      have h1 : Real.exp (-(z ^ 2 / 4)) ≤ Real.exp (-((k : ℝ) / 32)) := Real.exp_le_exp.mpr (by linarith only [hz2])
      have h2 : Real.exp (-((k : ℝ) / 32)) ≤ 32 / (k : ℝ) := by
        rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) hk_pos, one_mul]
        linarith only [Real.add_one_le_exp ((k : ℝ) / 32)]
      have h128 : 4 * (32 / (k : ℝ)) ≤ 256 / (k : ℝ) := by
        rw [show 4 * (32 / (k : ℝ)) = 128 / (k : ℝ) by ring]
        exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hk_pos)
      linarith only [ht, h1, h2, h128]
    have hE_right : ∀ m : ℤ, (m_hi : ℤ) ≤ m →
        |1 - edgeworthContCorrCDF syrSkewness k (((m : ℝ) + 1 / 2 - μ) / σ)| ≤ 256 / (k : ℝ) := by
      intro m hm
      have hm_ge : (m_hi : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hmhi_ge : (5 * (k : ℝ) - 1) / 2 ≤ (m_hi : ℝ) := by
        have h1 : 5 * k - 1 ≤ 2 * m_hi := by dsimp only [m_hi]; omega
        have h2 : ((5 * k - 1 : ℕ) : ℝ) ≤ (2 * m_hi : ℕ) := by exact_mod_cast h1
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_mul] at h2
        norm_num at h2; linarith only [h2]
      set z : ℝ := ((m : ℝ) + 1 / 2 - μ) / σ
      have hz_ge : Real.sqrt (k : ℝ) / (2 * Real.sqrt 2) ≤ z := by
        dsimp only [z, μ]
        rw [hσ_eq, div_le_div_iff₀ (by positivity) (by positivity)]
        have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt (le_of_lt hk_pos)
        have hrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        have hnum : (k : ℝ) / 2 ≤ (m : ℝ) + 1 / 2 - 2 * (k : ℝ) := by linarith only [hm_ge, hmhi_ge]
        calc Real.sqrt (k : ℝ) * (Real.sqrt 2 * Real.sqrt (k : ℝ))
            = Real.sqrt 2 * (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) := by ring
          _ = Real.sqrt 2 * (k : ℝ) := by rw [hsq]
          _ ≤ 2 * Real.sqrt 2 * ((m : ℝ) + 1 / 2 - 2 * (k : ℝ)) := by nlinarith only [hnum, hrt2_pos]
          _ = ((m : ℝ) + 1 / 2 - 2 * (k : ℝ)) * (2 * Real.sqrt 2) := by ring
      have hz2 : (k : ℝ) / 32 ≤ z ^ 2 / 4 := by
        have : (Real.sqrt (k : ℝ) / (2 * Real.sqrt 2)) ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ (by positivity) hz_ge 2
        rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt hk_pos), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at this
        linarith only [this]
      have hz1 : 1 ≤ z := by
        have hz_nn : 0 ≤ z := le_trans (by positivity) hz_ge
        nlinarith only [hz2, hk64R, hz_nn]
      have ht := (edgeworthContCorrCDF_tails_be hγ hk hz1).1
      have h1 : Real.exp (-(z ^ 2 / 4)) ≤ Real.exp (-((k : ℝ) / 32)) := Real.exp_le_exp.mpr (by linarith only [hz2])
      have h2 : Real.exp (-((k : ℝ) / 32)) ≤ 32 / (k : ℝ) := by
        rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) hk_pos, one_mul]
        linarith only [Real.add_one_le_exp ((k : ℝ) / 32)]
      have h128 : 4 * (32 / (k : ℝ)) ≤ 256 / (k : ℝ) := by
        rw [show 4 * (32 / (k : ℝ)) = 128 / (k : ℝ) by ring]
        exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hk_pos)
      linarith only [ht, h1, h2, h128]
    have hloc : ∀ M ∈ Finset.Icc m_lo m_hi,
        |syrSumProb k M - (1 / σ) * edgeworthDensity syrSkewness k (((M : ℝ) - μ) / σ)| ≤
          500 * Real.exp (-((((M : ℝ) - μ) / σ) ^ 2 / 8)) / ((k : ℝ) * Real.sqrt (k : ℝ)) := by
      intro M hM
      rw [Finset.mem_Icc] at hM
      have hcond : |(M : ℝ) - 2 * (k : ℝ)| ≤ (k : ℝ) / 2 := by
        have h1 : 3 * k ≤ 2 * M := by dsimp only [m_lo] at hM; omega
        have h2 : 2 * M ≤ 5 * k := by dsimp only [m_hi] at hM; omega
        have h1R : 3 * (k : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast h1
        have h2R : 2 * (M : ℝ) ≤ 5 * (k : ℝ) := by exact_mod_cast h2
        exact abs_le.mpr ⟨by linarith only [h1R], by linarith only [h2R]⟩
      exact syrSumProb_local_edgeworth_be hk_ge64 hcond
    have hmaster := discrete_edgeworth_cdf_of_local_expansion (c_σ := Real.sqrt 2) (C_tail := 256) (C_loc := 500)
      hk (Real.sqrt_pos.mpr (by norm_num)) hσ_eq hσ1 hγ (by norm_num)
      (by dsimp only [m_lo, m_hi]; omega) hF_mono hF_bounds hF_step hF_left hF_right hE_left hE_right hloc
    have hrt2_le : Real.sqrt 2 ≤ 3 / 2 := by
      calc Real.sqrt 2 ≤ Real.sqrt ((3 / 2) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
        _ = 3 / 2 := Real.sqrt_sq (by norm_num)
    have hrt2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by norm_num)
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hC1 : 2 * (256 : ℝ) + 54 * Real.sqrt 2 * 500 + 3601 / Real.sqrt 2 ^ 2 + 3 / Real.sqrt 2 ≤ 50000 := by
      rw [hsq2]
      have h3 : 3 / Real.sqrt 2 ≤ 3 := by rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; linarith only [hrt2_ge1]
      linarith only [hrt2_le, h3]
    refine ⟨fun m => ?_, fun x => ?_⟩
    · have h1 := hmaster.1 (m : ℤ); rw [hF_nat, Int.cast_natCast] at h1
      have hC : (2 * (256 : ℝ) + 54 * Real.sqrt 2 * 500 + 3600 / Real.sqrt 2 ^ 2) / (k : ℝ) ≤ 50000 / (k : ℝ) :=
        div_le_div_of_nonneg_right (by rw [hsq2] at hC1 ⊢; linarith only [hC1, show (0 : ℝ) < 3 / Real.sqrt 2 by positivity]) (le_of_lt hk_pos)
      linarith only [h1, hC]
    · rw [hF_real]
      have h1 := hmaster.2 x
      have hC := div_le_div_of_nonneg_right hC1 (le_of_lt hk_pos)
      linarith only [h1, hC]

/-- **Map 3 (`C^k` Standard Collatz `stdOddPMF`) Exact `O(1/k)` Edgeworth Expansion (`stdOddCDF_edgeworth_exact`)**:
centered at the exact asymptotic mean `μ = k/3 + 1/9` (`σ = √(2k/27)`, `γ_3 = -√(3/2)`),
both the continuity-corrected CDF bound and the full lattice-sawtooth Edgeworth CDF bound hold
uniformly across ALL `k ≥ 1`, ALL `m : ℕ`, and ALL `x ∈ ℝ`! -/
theorem stdOddCDF_edgeworth_exact :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
      (∀ m : ℕ, |stdOddCDF k m -
          edgeworthContCorrCDF stdSkewness k
            (((m : ℝ) + 1 / 2 - ((k : ℝ) / 3 + 1 / 9)) / Real.sqrt (2 * (k : ℝ) / 27))| ≤ C / (k : ℝ)) ∧
      (∀ x : ℝ, |(∑ j ∈ (Finset.range (k + 1)).filter
            (fun j : ℕ => (j : ℝ) ≤ ((k : ℝ) / 3 + 1 / 9) + x * Real.sqrt (2 * (k : ℝ) / 27)), stdOddPMF k j) -
          edgeworthCDF ((k : ℝ) / 3 + 1 / 9) (Real.sqrt (2 * (k : ℝ) / 27)) stdSkewness k x| ≤ C / (k : ℝ)) := by
  refine ⟨500000, by norm_num, fun k hk => ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  set μ : ℝ := (k : ℝ) / 3 + 1 / 9
  set σ : ℝ := Real.sqrt (2 * (k : ℝ) / 27)
  have hσ_pos : 0 < σ := by dsimp only [σ]; positivity
  have hσ_eq : σ = Real.sqrt (2 / 27) * Real.sqrt (k : ℝ) := by
    dsimp only [σ]
    rw [show 2 * (k : ℝ) / 27 = (2 / 27) * (k : ℝ) by ring, Real.sqrt_mul (by norm_num)]
  have hγ : |stdSkewness| ≤ 4 := by
    unfold stdSkewness
    rw [abs_neg, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
    calc Real.sqrt (3 / 2) ≤ Real.sqrt (4 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 4 := Real.sqrt_sq (by norm_num)
  let F_disc : ℤ → ℝ := fun m => if m < 0 then 0 else stdOddCDF k m.toNat
  have hF_nat : ∀ m : ℕ, F_disc (m : ℤ) = stdOddCDF k m := fun m => by dsimp only [F_disc]; simp
  have hF_filter : ∀ x : ℝ, (∑ j ∈ (Finset.range (k + 1)).filter (fun j : ℕ => (j : ℝ) ≤ μ + x * σ), stdOddPMF k j) =
      F_disc ⌊μ + x * σ⌋ := by
    intro x; dsimp only [F_disc]
    split_ifs with hneg
    · have hlt0 : μ + x * σ < 0 := by
        by_contra hge
        have h0 : (0 : ℤ) ≤ ⌊μ + x * σ⌋ := Int.le_floor.mpr (by simpa using not_lt.mp hge)
        omega
      refine Finset.sum_eq_zero fun j hj => ?_
      have hle := (Finset.mem_filter.mp hj).2
      have hnn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      linarith only [hle, hlt0, hnn]
    · have hge0 : 0 ≤ ⌊μ + x * σ⌋ := not_lt.mp hneg
      set M : ℕ := ⌊μ + x * σ⌋.toNat
      have hM_cast : (M : ℤ) = ⌊μ + x * σ⌋ := Int.toNat_of_nonneg hge0
      unfold stdOddCDF
      have hset : (Finset.range (k + 1)).filter (fun j : ℕ => (j : ℝ) ≤ μ + x * σ) =
          Finset.range (min (k + 1) (M + 1)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]
        constructor
        · rintro ⟨hj1, hj2⟩
          refine ⟨hj1, ?_⟩
          have hleZ : (j : ℤ) ≤ ⌊μ + x * σ⌋ := Int.le_floor.mpr (by simpa using hj2)
          omega
        · rintro ⟨hj1, hj2⟩
          refine ⟨hj1, ?_⟩
          have hleZ : (j : ℤ) ≤ ⌊μ + x * σ⌋ := by omega
          exact_mod_cast Int.le_floor.mp hleZ
      rw [hset]
      by_cases hMk : M ≤ k
      · rw [min_eq_right (by omega : M + 1 ≤ k + 1)]
      · rw [min_eq_left (by omega : k + 1 ≤ M + 1)]
        refine Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ M + 1)) fun j _ hnot => ?_
        have hjk : k < j := by rw [Finset.mem_range] at hnot; omega
        unfold stdOddPMF; simp [show ¬ (j ≤ k) by omega]
  have hF_bounds : ∀ m : ℤ, 0 ≤ F_disc m ∧ F_disc m ≤ 1 := by
    intro m; dsimp only [F_disc]; split_ifs with h
    · exact ⟨le_rfl, zero_le_one⟩
    · unfold stdOddCDF
      refine ⟨Finset.sum_nonneg fun j _ => stdOddPMF_nonneg k j, ?_⟩
      rw [← stdOddPMF_sum_eq_one_be k]
      by_cases hle : m.toNat ≤ k
      · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun j _ _ => stdOddPMF_nonneg k j
      · have heq : ∑ j ∈ Finset.range (m.toNat + 1), stdOddPMF k j = ∑ j ∈ Finset.range (k + 1), stdOddPMF k j := by
          symm
          refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hnot => ?_
          rw [Finset.mem_range] at hnot; unfold stdOddPMF; simp [show ¬ (j ≤ k) by omega]
        linarith only [heq]
  by_cases hk200 : k < 200
  · have hσ_ge : 1 / 4 ≤ σ := by
      dsimp only [σ]
      have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      calc (1 / 4 : ℝ) = Real.sqrt ((1 / 4) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt (2 * (k : ℝ) / 27) := Real.sqrt_le_sqrt (by linarith only [hk1R])
    have hinv_σ : 1 / σ ≤ 4 := by rw [div_le_iff₀ hσ_pos]; linarith only [hσ_ge]
    have hk_le200 : (k : ℝ) ≤ 200 := by exact_mod_cast le_of_lt hk200
    refine ⟨fun m => ?_, fun x => ?_⟩
    · have hb := (edgeworth_global_bound_be (μ := μ) (σ := σ) hk hσ_pos hγ (((m : ℝ) + 1 / 2 - μ) / σ)).1
      have hFm := hF_bounds (m : ℤ); rw [hF_nat] at hFm
      have htri : |stdOddCDF k m - edgeworthContCorrCDF stdSkewness k (((m : ℝ) + 1 / 2 - μ) / σ)| ≤ 5 := by
        have := abs_sub (stdOddCDF k m) (edgeworthContCorrCDF stdSkewness k (((m : ℝ) + 1 / 2 - μ) / σ))
        rw [abs_of_nonneg hFm.1] at this; linarith only [this, hFm.2, hb]
      have h5 : (5 : ℝ) ≤ 500000 / (k : ℝ) := by rw [le_div_iff₀ hk_pos]; linarith only [hk_le200]
      linarith only [htri, h5]
    · rw [hF_filter]
      have hb := (edgeworth_global_bound_be (μ := μ) (σ := σ) hk hσ_pos hγ x).2
      have hFx := hF_bounds ⌊μ + x * σ⌋
      have htri : |F_disc ⌊μ + x * σ⌋ - edgeworthCDF μ σ stdSkewness k x| ≤ 9 := by
        have := abs_sub (F_disc ⌊μ + x * σ⌋) (edgeworthCDF μ σ stdSkewness k x)
        rw [abs_of_nonneg hFx.1] at this; linarith only [this, hFx.2, hb, hinv_σ]
      have h9 : (9 : ℝ) ≤ 500000 / (k : ℝ) := by rw [le_div_iff₀ hk_pos]; linarith only [hk_le200]
      linarith only [htri, h9]
  · have hk_ge200 : 200 ≤ k := by omega
    have hk200R : (200 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge200
    have hσ1 : 1 ≤ σ := by
      dsimp only [σ]
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (2 * (k : ℝ) / 27) := Real.sqrt_le_sqrt (by linarith only [hk200R])
    set m_lo : ℕ := (3 * k + 9) / 10
    set m_hi : ℕ := (3 * k) / 8
    have hF_mono : Monotone F_disc := by
      intro a b hab; dsimp only [F_disc]
      split_ifs with ha hb hb
      · exact le_rfl
      · exact Finset.sum_nonneg fun j _ => stdOddPMF_nonneg k j
      · omega
      · unfold stdOddCDF
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun j _ _ => stdOddPMF_nonneg k j
    have hF_step : ∀ m : ℕ, F_disc (m : ℤ) - F_disc ((m : ℤ) - 1) = stdOddPMF k m := by
      intro m
      cases m with
      | zero => dsimp only [F_disc]; simp [stdOddCDF]
      | succ m =>
        dsimp only [F_disc]
        have h1 : ¬ ((m + 1 : ℕ) : ℤ) < 0 := by omega
        have h2 : ¬ (((m + 1 : ℕ) : ℤ) - 1) < 0 := by omega
        simp only [h1, h2, ↓reduceIte]
        have ht1 : ((m + 1 : ℕ) : ℤ).toNat = m + 1 := by omega
        have ht2 : (((m + 1 : ℕ) : ℤ) - 1).toNat = m := by omega
        rw [ht1, ht2]; unfold stdOddCDF; rw [Finset.sum_range_succ]; ring
    have htails := stdOddPMF_tails_be (by omega : 100 ≤ k)
    have hF_left : F_disc ((m_lo : ℤ) - 1) ≤ 2000 / (k : ℝ) := by
      dsimp only [F_disc]
      have hge0 : ¬ ((m_lo : ℤ) - 1) < 0 := by dsimp only [m_lo]; omega
      simp only [hge0, ↓reduceIte]
      have ht : ((m_lo : ℤ) - 1).toNat = m_lo - 1 := by dsimp only [m_lo]; omega
      rw [ht]; unfold stdOddCDF
      have hsub : Finset.range (m_lo - 1 + 1) ⊆ (Finset.range (k + 1)).filter (fun j => 10 * j < 3 * k) := by
        intro j hj; rw [Finset.mem_range] at hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp only [m_lo] at hj; omega),
          by dsimp only [m_lo] at hj; omega⟩
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => stdOddPMF_nonneg k j
      have h800 : 800 / (k : ℝ) ≤ 2000 / (k : ℝ) := div_le_div_of_nonneg_right (by norm_num) (le_of_lt hk_pos)
      linarith only [hle, htails.1, h800]
    have hF_right : 1 - F_disc (m_hi : ℤ) ≤ 2000 / (k : ℝ) := by
      rw [hF_nat, ← stdOddPMF_sum_eq_one_be k]; unfold stdOddCDF
      have hdiff : ∑ j ∈ Finset.range (k + 1), stdOddPMF k j - ∑ j ∈ Finset.range (m_hi + 1), stdOddPMF k j =
          ∑ j ∈ (Finset.range (k + 1)) \ Finset.range (m_hi + 1), stdOddPMF k j := by
        have hsub : Finset.range (m_hi + 1) ⊆ Finset.range (k + 1) := Finset.range_mono (by dsimp only [m_hi]; omega)
        linarith only [Finset.sum_sdiff hsub (f := stdOddPMF k)]
      rw [hdiff]
      have hsub : (Finset.range (k + 1)) \ Finset.range (m_hi + 1) ⊆
          (Finset.range (k + 1)).filter (fun j => 3 * k < 8 * j) := by
        intro j hj; rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj.1, by dsimp only [m_hi] at hj; omega⟩
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => stdOddPMF_nonneg k j
      have h800 : 800 / (k : ℝ) ≤ 2000 / (k : ℝ) := div_le_div_of_nonneg_right (by norm_num) (le_of_lt hk_pos)
      linarith only [hle, htails.2, h800]
    have hE_left : ∀ m : ℤ, m < (m_lo : ℤ) →
        |edgeworthContCorrCDF stdSkewness k (((m : ℝ) + 1 / 2 - μ) / σ)| ≤ 2000 / (k : ℝ) := by
      intro m hm
      have hm_le : (m : ℝ) ≤ (m_lo : ℝ) - 1 := by exact_mod_cast (by omega : m ≤ (m_lo : ℤ) - 1)
      have hmlo_le : (m_lo : ℝ) ≤ (3 * (k : ℝ) + 9) / 10 := by
        have : 10 * m_lo ≤ 3 * k + 9 := Nat.mul_div_le (3 * k + 9) 10
        have hcast : 10 * (m_lo : ℝ) ≤ 3 * (k : ℝ) + 9 := by exact_mod_cast this
        linarith only [hcast]
      set z : ℝ := -(((m : ℝ) + 1 / 2 - μ) / σ)
      have hnum : (k : ℝ) / 40 ≤ -((m : ℝ) + 1 / 2 - μ) := by dsimp only [μ]; linarith only [hm_le, hmlo_le, hk200R]
      have hz_ge : ((k : ℝ) / 40) / σ ≤ z := by
        dsimp only [z]; rw [← neg_div]; exact div_le_div_of_nonneg_right hnum (le_of_lt hσ_pos)
      have hz2 : (k : ℝ) / 500 ≤ z ^ 2 / 4 := by
        have hsq : (((k : ℝ) / 40) / σ) ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ (by positivity) hz_ge 2
        rw [div_pow, div_pow, show σ ^ 2 = 2 * (k : ℝ) / 27 from Real.sq_sqrt (by positivity)] at hsq
        have heq : (k : ℝ) ^ 2 / (40 : ℝ) ^ 2 / (2 * (k : ℝ) / 27) / 4 = 27 * (k : ℝ) / 12800 := by
          field_simp [ne_of_gt hk_pos]; ring
        linarith only [hsq, heq, hk200R]
      have hz1 : 1 ≤ z := by
        have hz_nn : 0 ≤ z := le_trans (by positivity) hz_ge
        nlinarith only [hz2, hk200R, hz_nn]
      have ht := (edgeworthContCorrCDF_tails_be hγ hk hz1).2
      rw [show (((m : ℝ) + 1 / 2 - μ) / σ) = -z by dsimp only [z]; ring]
      have h1 : Real.exp (-(z ^ 2 / 4)) ≤ Real.exp (-((k : ℝ) / 500)) := Real.exp_le_exp.mpr (by linarith only [hz2])
      have h2 : Real.exp (-((k : ℝ) / 500)) ≤ 500 / (k : ℝ) := by
        rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) hk_pos, one_mul]
        linarith only [Real.add_one_le_exp ((k : ℝ) / 500)]
      have h2000 : 4 * (500 / (k : ℝ)) = 2000 / (k : ℝ) := by ring
      linarith only [ht, h1, h2, h2000]
    have hE_right : ∀ m : ℤ, (m_hi : ℤ) ≤ m →
        |1 - edgeworthContCorrCDF stdSkewness k (((m : ℝ) + 1 / 2 - μ) / σ)| ≤ 2000 / (k : ℝ) := by
      intro m hm
      have hm_ge : (m_hi : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hmhi_ge : (3 * (k : ℝ) - 7) / 8 ≤ (m_hi : ℝ) := by
        have h1 : 3 * k - 7 ≤ 8 * m_hi := by dsimp only [m_hi]; omega
        have h2 : ((3 * k - 7 : ℕ) : ℝ) ≤ (8 * m_hi : ℕ) := by exact_mod_cast h1
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_mul] at h2
        norm_num at h2; linarith only [h2]
      set z : ℝ := ((m : ℝ) + 1 / 2 - μ) / σ
      have hnum : (k : ℝ) / 30 ≤ (m : ℝ) + 1 / 2 - μ := by dsimp only [μ]; linarith only [hm_ge, hmhi_ge, hk200R]
      have hz_ge : ((k : ℝ) / 30) / σ ≤ z := div_le_div_of_nonneg_right hnum (le_of_lt hσ_pos)
      have hz2 : (k : ℝ) / 500 ≤ z ^ 2 / 4 := by
        have hsq : (((k : ℝ) / 30) / σ) ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ (by positivity) hz_ge 2
        rw [div_pow, div_pow, show σ ^ 2 = 2 * (k : ℝ) / 27 from Real.sq_sqrt (by positivity)] at hsq
        have heq : (k : ℝ) ^ 2 / (30 : ℝ) ^ 2 / (2 * (k : ℝ) / 27) / 4 = 3 * (k : ℝ) / 800 := by
          field_simp [ne_of_gt hk_pos]; ring
        linarith only [hsq, heq, hk200R]
      have hz1 : 1 ≤ z := by
        have hz_nn : 0 ≤ z := le_trans (by positivity) hz_ge
        nlinarith only [hz2, hk200R, hz_nn]
      have ht := (edgeworthContCorrCDF_tails_be hγ hk hz1).1
      have h1 : Real.exp (-(z ^ 2 / 4)) ≤ Real.exp (-((k : ℝ) / 500)) := Real.exp_le_exp.mpr (by linarith only [hz2])
      have h2 : Real.exp (-((k : ℝ) / 500)) ≤ 500 / (k : ℝ) := by
        rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) hk_pos, one_mul]
        linarith only [Real.add_one_le_exp ((k : ℝ) / 500)]
      have h2000 : 4 * (500 / (k : ℝ)) = 2000 / (k : ℝ) := by ring
      linarith only [ht, h1, h2, h2000]
    have hloc : ∀ m ∈ Finset.Icc m_lo m_hi,
        |stdOddPMF k m - (1 / σ) * edgeworthDensity stdSkewness k (((m : ℝ) - μ) / σ)| ≤
          20000 * Real.exp (-((((m : ℝ) - μ) / σ) ^ 2 / 8)) / ((k : ℝ) * Real.sqrt (k : ℝ)) := by
      intro m hm; rw [Finset.mem_Icc] at hm
      exact stdOddPMF_local_edgeworth_be (by omega) (by dsimp only [m_lo] at hm; omega) (by dsimp only [m_hi] at hm; omega)
    have hmaster := discrete_edgeworth_cdf_of_local_expansion (c_σ := Real.sqrt (2 / 27)) (C_tail := 2000) (C_loc := 20000)
      hk (Real.sqrt_pos.mpr (by norm_num)) hσ_eq hσ1 hγ (by norm_num)
      (by dsimp only [m_lo, m_hi]; omega) hF_mono hF_bounds hF_step hF_left hF_right hE_left hE_right hloc
    have hcs_le : Real.sqrt (2 / 27) ≤ 1 / 3 := by
      calc Real.sqrt (2 / 27) ≤ Real.sqrt ((1 / 3) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
        _ = 1 / 3 := Real.sqrt_sq (by norm_num)
    have hcs_ge : 1 / 4 ≤ Real.sqrt (2 / 27) := by
      calc (1 / 4 : ℝ) = Real.sqrt ((1 / 4) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt (2 / 27) := Real.sqrt_le_sqrt (by norm_num)
    have hcs_sq : Real.sqrt (2 / 27) ^ 2 = 2 / 27 := Real.sq_sqrt (by norm_num)
    have hC1 : 2 * (2000 : ℝ) + 54 * Real.sqrt (2 / 27) * 20000 + 3601 / Real.sqrt (2 / 27) ^ 2 +
        3 / Real.sqrt (2 / 27) ≤ 500000 := by
      rw [hcs_sq]
      have h3 : 3 / Real.sqrt (2 / 27) ≤ 12 := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; linarith only [hcs_ge]
      linarith only [hcs_le, h3]
    refine ⟨fun m => ?_, fun x => ?_⟩
    · have h1 := hmaster.1 (m : ℤ); rw [hF_nat, Int.cast_natCast] at h1
      have hC : (2 * (2000 : ℝ) + 54 * Real.sqrt (2 / 27) * 20000 + 3600 / Real.sqrt (2 / 27) ^ 2) / (k : ℝ) ≤
          500000 / (k : ℝ) :=
        div_le_div_of_nonneg_right (by rw [hcs_sq] at hC1 ⊢; linarith only [hC1, show (0 : ℝ) < 3 / Real.sqrt (2 / 27) by positivity])
          (le_of_lt hk_pos)
      linarith only [h1, hC]
    · rw [hF_filter]
      have h1 := hmaster.2 x
      have hC := div_le_div_of_nonneg_right hC1 (le_of_lt hk_pos)
      linarith only [h1, hC]

/-- **Sharp Closed-Form Berry–Esseen Upper Bounds on `|edgeworthCDF - Φ|`** for all 3 maps:
- `T^k`: `1 / √(2 π k)` (`1 / √(2 π) < 2 / 5`)
- `S^k`: `1 / (2 √(π k))` (`1 / (2 √π) < 3 / 10`)
- `C^k` at `k/3 + 1/9`: `5 / (2 √(3 π k))` (`5 / (2 √(3 π)) < 5 / 6`)
- `C^k` at `k/3`: `√(3 / (π k)) + 1 / k` (`√(3 / π) < 1`). -/
private lemma edgeworth_leading_sup_bounds_be {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    |edgeworthCDF ((k : ℝ) / 2) (Real.sqrt (k : ℝ) / 2) compSkewness k x - gaussianCDF x| ≤
      1 / Real.sqrt (2 * Real.pi * (k : ℝ)) ∧
    |edgeworthCDF (2 * (k : ℝ)) (Real.sqrt (2 * (k : ℝ))) syrSkewness k x - gaussianCDF x| ≤
      1 / (2 * Real.sqrt (Real.pi * (k : ℝ))) ∧
    |edgeworthCDF ((k : ℝ) / 3 + 1 / 9) (Real.sqrt (2 * (k : ℝ) / 27)) stdSkewness k x - gaussianCDF x| ≤
      5 / (2 * Real.sqrt (3 * Real.pi * (k : ℝ))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hrtk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have he_le1 : Real.exp (-(x ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [sq_nonneg x])
  have hx2e : x ^ 2 * Real.exp (-(x ^ 2 / 2)) ≤ 2 := by
    have hu := pow_mul_exp_neg_le_factorial_be (show (0 : ℝ) ≤ x ^ 2 / 2 by positivity) 1
    norm_num [Nat.factorial] at hu; linarith only [hu]
  refine ⟨?_, ?_, ?_⟩
  · -- Map 1 (`T^k`): `|(1/2 - θ) / (√k/2) * φ(x)| ≤ (1 / √k) * (1 / √(2π)) = 1 / √(2πk)`!
    unfold edgeworthCDF compSkewness gaussianPDF
    simp only [zero_div, zero_mul, sub_zero, add_sub_cancel_left]
    rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < Real.sqrt (k : ℝ) / 2),
      abs_of_pos (by positivity : 0 < 1 / Real.sqrt (2 * Real.pi) * Real.exp (-(x ^ 2 / 2)))]
    have hfr0 := Int.fract_nonneg ((k : ℝ) / 2 + x * (Real.sqrt (k : ℝ) / 2))
    have hfr1 := Int.fract_lt_one ((k : ℝ) / 2 + x * (Real.sqrt (k : ℝ) / 2))
    have hhalf : |1 / 2 - Int.fract ((k : ℝ) / 2 + x * (Real.sqrt (k : ℝ) / 2))| ≤ 1 / 2 :=
      abs_le.mpr ⟨by linarith only [hfr1], by linarith only [hfr0]⟩
    have hden : Real.sqrt (k : ℝ) * Real.sqrt (2 * Real.pi) = Real.sqrt (2 * Real.pi * (k : ℝ)) := by
      rw [← Real.sqrt_mul (le_of_lt hk_pos)]; congr 1; ring
    calc |1 / 2 - Int.fract ((k : ℝ) / 2 + x * (Real.sqrt (k : ℝ) / 2))| / (Real.sqrt (k : ℝ) / 2) *
          (1 / Real.sqrt (2 * Real.pi) * Real.exp (-(x ^ 2 / 2)))
        ≤ (1 / 2) / (Real.sqrt (k : ℝ) / 2) * (1 / Real.sqrt (2 * Real.pi) * 1) :=
          mul_le_mul (div_le_div_of_nonneg_right hhalf (by positivity))
            (mul_le_mul_of_nonneg_left he_le1 (by positivity)) (by positivity) (by positivity)
      _ = 1 / (Real.sqrt (k : ℝ) * Real.sqrt (2 * Real.pi)) := by
          field_simp [ne_of_gt hrtk_pos, ne_of_gt (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi))]
      _ = 1 / Real.sqrt (2 * Real.pi * (k : ℝ)) := by rw [hden]
  · -- Map 2 (`S^k`): `|(2 - 2θ - x^2) / (2√(2k)) * φ(x)| ≤ 2 / (4 √(π k)) = 1 / (2 √(π k))`!
    unfold edgeworthCDF syrSkewness gaussianPDF
    simp only [add_sub_cancel_left]
    set θ := Int.fract (2 * (k : ℝ) + x * Real.sqrt (2 * (k : ℝ)))
    have hθ0 : 0 ≤ θ := Int.fract_nonneg _
    have hθ1 : θ < 1 := Int.fract_lt_one _
    have hrew : ((1 / 2 - θ) / Real.sqrt (2 * (k : ℝ)) - 3 / Real.sqrt 2 / (6 * Real.sqrt (k : ℝ)) * (x ^ 2 - 1)) *
        (1 / Real.sqrt (2 * Real.pi) * Real.exp (-(x ^ 2 / 2))) =
        ((2 - 2 * θ - x ^ 2) * Real.exp (-(x ^ 2 / 2))) / (4 * Real.sqrt (Real.pi * (k : ℝ))) := by
      have h1 : Real.sqrt 2 * Real.sqrt (k : ℝ) = Real.sqrt (2 * (k : ℝ)) := (Real.sqrt_mul (by norm_num) (k : ℝ)).symm
      have h2 : Real.sqrt (2 * (k : ℝ)) * Real.sqrt (2 * Real.pi) = 2 * Real.sqrt (Real.pi * (k : ℝ)) := by
        rw [← Real.sqrt_mul (by positivity), show 2 * (k : ℝ) * (2 * Real.pi) = 4 * (Real.pi * (k : ℝ)) by ring,
          Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      have hrt2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      have hrt2k : Real.sqrt (2 * (k : ℝ)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
      have hrt2pi : Real.sqrt (2 * Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
      have hrtpik : Real.sqrt (Real.pi * (k : ℝ)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
      have hcoeff : 3 / Real.sqrt 2 / (6 * Real.sqrt (k : ℝ)) = 1 / (2 * Real.sqrt (2 * (k : ℝ))) := by
        rw [← h1]; field_simp [hrt2, ne_of_gt hrtk_pos]; ring
      rw [hcoeff]
      calc ((1 / 2 - θ) / Real.sqrt (2 * (k : ℝ)) - 1 / (2 * Real.sqrt (2 * (k : ℝ))) * (x ^ 2 - 1)) *
            (1 / Real.sqrt (2 * Real.pi) * Real.exp (-(x ^ 2 / 2)))
          = ((2 - 2 * θ - x ^ 2) * Real.exp (-(x ^ 2 / 2))) / (2 * (Real.sqrt (2 * (k : ℝ)) * Real.sqrt (2 * Real.pi))) := by
              field_simp [hrt2k, hrt2pi]; ring
        _ = ((2 - 2 * θ - x ^ 2) * Real.exp (-(x ^ 2 / 2))) / (4 * Real.sqrt (Real.pi * (k : ℝ))) := by
              rw [h2]; ring
    rw [hrew, abs_div, abs_of_pos (by positivity : 0 < 4 * Real.sqrt (Real.pi * (k : ℝ)))]
    have hnum : |(2 - 2 * θ - x ^ 2) * Real.exp (-(x ^ 2 / 2))| ≤ 2 := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      rcases le_or_gt 0 (2 - 2 * θ - x ^ 2) with hnn | hneg
      · rw [abs_of_nonneg hnn]
        have hle2 : 2 - 2 * θ - x ^ 2 ≤ 2 := by nlinarith only [hθ0, sq_nonneg x]
        nlinarith only [hle2, he_le1, hnn, Real.exp_pos (-(x ^ 2 / 2))]
      · rw [abs_of_neg hneg]
        have hle : -(2 - 2 * θ - x ^ 2) ≤ x ^ 2 := by linarith only [hθ1]
        have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt (Real.exp_pos (-(x ^ 2 / 2))))
        linarith only [hmul, hx2e]
    calc |(2 - 2 * θ - x ^ 2) * Real.exp (-(x ^ 2 / 2))| / (4 * Real.sqrt (Real.pi * (k : ℝ)))
        ≤ 2 / (4 * Real.sqrt (Real.pi * (k : ℝ))) := div_le_div_of_nonneg_right hnum (by positivity)
      _ = 1 / (2 * Real.sqrt (Real.pi * (k : ℝ))) := by ring
  · -- Map 3 (`C^k` at `k/3 + 1/9`): `|(8 - 18θ + x^2) / (4 √(3 π k)) * exp(-x^2/2)| ≤ 10 / (4 √(3 π k)) = 5 / (2 √(3 π k))`!
    unfold edgeworthCDF stdSkewness gaussianPDF
    simp only [add_sub_cancel_left]
    set θ := Int.fract ((k : ℝ) / 3 + 1 / 9 + x * Real.sqrt (2 * (k : ℝ) / 27))
    have hθ0 : 0 ≤ θ := Int.fract_nonneg _
    have hθ1 : θ < 1 := Int.fract_lt_one _
    have hrew : ((1 / 2 - θ) / Real.sqrt (2 * (k : ℝ) / 27) -
          -Real.sqrt (3 / 2) / (6 * Real.sqrt (k : ℝ)) * (x ^ 2 - 1)) *
        (1 / Real.sqrt (2 * Real.pi) * Real.exp (-(x ^ 2 / 2))) =
        ((8 - 18 * θ + x ^ 2) * Real.exp (-(x ^ 2 / 2))) / (4 * Real.sqrt (3 * Real.pi * (k : ℝ))) := by
      have hrtσ : Real.sqrt (2 * (k : ℝ) / 27) = Real.sqrt (2 * (k : ℝ)) / (3 * Real.sqrt 3) := by
        have hsq : Real.sqrt (2 * (k : ℝ) / 27) ^ 2 = (Real.sqrt (2 * (k : ℝ)) / (3 * Real.sqrt 3)) ^ 2 := by
          rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
            Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
        have hp1 : 0 < Real.sqrt (2 * (k : ℝ) / 27) := Real.sqrt_pos.mpr (by positivity)
        have hp2 : 0 < Real.sqrt (2 * (k : ℝ)) / (3 * Real.sqrt 3) := by positivity
        nlinarith only [hsq, hp1, hp2]
      have hskew : -Real.sqrt (3 / 2) / (6 * Real.sqrt (k : ℝ)) = -1 / (2 * Real.sqrt (6 * (k : ℝ))) := by
        have hsq : (Real.sqrt (3 / 2) / (6 * Real.sqrt (k : ℝ))) ^ 2 = (1 / (2 * Real.sqrt (6 * (k : ℝ)))) ^ 2 := by
          rw [div_pow, div_pow, mul_pow, mul_pow, one_pow,
            Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 2), Real.sq_sqrt (le_of_lt hk_pos),
            Real.sq_sqrt (by positivity)]
          field_simp [ne_of_gt hk_pos]; ring
        have hp1 : 0 < Real.sqrt (3 / 2) / (6 * Real.sqrt (k : ℝ)) := by positivity
        have hp2 : 0 < 1 / (2 * Real.sqrt (6 * (k : ℝ))) := by positivity
        have heq : Real.sqrt (3 / 2) / (6 * Real.sqrt (k : ℝ)) = 1 / (2 * Real.sqrt (6 * (k : ℝ))) := by
          nlinarith only [hsq, hp1, hp2]
        rw [neg_div, neg_div, heq]
      have hinv_σ : 1 / Real.sqrt (2 * (k : ℝ) / 27) = 9 / Real.sqrt (6 * (k : ℝ)) := by
        have hsq : (1 / Real.sqrt (2 * (k : ℝ) / 27)) ^ 2 = (9 / Real.sqrt (6 * (k : ℝ))) ^ 2 := by
          rw [div_pow, div_pow, one_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          field_simp [ne_of_gt hk_pos]; ring
        have hp1 : 0 < 1 / Real.sqrt (2 * (k : ℝ) / 27) := by positivity
        have hp2 : 0 < 9 / Real.sqrt (6 * (k : ℝ)) := by positivity
        nlinarith only [hsq, hp1, hp2]
      have hprod : Real.sqrt (6 * (k : ℝ)) * Real.sqrt (2 * Real.pi) = 2 * Real.sqrt (3 * Real.pi * (k : ℝ)) := by
        rw [← Real.sqrt_mul (by positivity), show 6 * (k : ℝ) * (2 * Real.pi) = 4 * (3 * Real.pi * (k : ℝ)) by ring,
          Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      have hdiv_σ : (1 / 2 - θ) / Real.sqrt (2 * (k : ℝ) / 27) = (9 - 18 * θ) / (2 * Real.sqrt (6 * (k : ℝ))) := by
        rw [div_eq_mul_one_div, hinv_σ]; ring
      rw [hdiv_σ, hskew]
      have hrt6k : Real.sqrt (6 * (k : ℝ)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
      have hrt2pi : Real.sqrt (2 * Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
      calc ((9 - 18 * θ) / (2 * Real.sqrt (6 * (k : ℝ))) - -1 / (2 * Real.sqrt (6 * (k : ℝ))) * (x ^ 2 - 1)) *
            (1 / Real.sqrt (2 * Real.pi) * Real.exp (-(x ^ 2 / 2)))
          = ((8 - 18 * θ + x ^ 2) * Real.exp (-(x ^ 2 / 2))) /
              (2 * (Real.sqrt (6 * (k : ℝ)) * Real.sqrt (2 * Real.pi))) := by
              field_simp [hrt6k, hrt2pi]; ring
        _ = ((8 - 18 * θ + x ^ 2) * Real.exp (-(x ^ 2 / 2))) / (4 * Real.sqrt (3 * Real.pi * (k : ℝ))) := by
              rw [hprod]; ring
    rw [hrew, abs_div, abs_of_pos (by positivity : 0 < 4 * Real.sqrt (3 * Real.pi * (k : ℝ)))]
    have hnum : |(8 - 18 * θ + x ^ 2) * Real.exp (-(x ^ 2 / 2))| ≤ 10 := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      rcases le_or_gt 0 (8 - 18 * θ + x ^ 2) with hnn | hneg
      · rw [abs_of_nonneg hnn]
        have hle : (8 - 18 * θ + x ^ 2) * Real.exp (-(x ^ 2 / 2)) ≤ 8 * Real.exp (-(x ^ 2 / 2)) + x ^ 2 * Real.exp (-(x ^ 2 / 2)) := by
          have : 8 - 18 * θ + x ^ 2 ≤ 8 + x ^ 2 := by linarith only [hθ0]
          nlinarith only [this, Real.exp_pos (-(x ^ 2 / 2))]
        linarith only [hle, he_le1, hx2e]
      · rw [abs_of_neg hneg]
        have hle : -(8 - 18 * θ + x ^ 2) ≤ 10 := by nlinarith only [hθ1, sq_nonneg x]
        nlinarith only [hle, he_le1, hneg, Real.exp_pos (-(x ^ 2 / 2))]
    calc |(8 - 18 * θ + x ^ 2) * Real.exp (-(x ^ 2 / 2))| / (4 * Real.sqrt (3 * Real.pi * (k : ℝ)))
        ≤ 10 / (4 * Real.sqrt (3 * Real.pi * (k : ℝ))) := div_le_div_of_nonneg_right hnum (by positivity)
      _ = 5 / (2 * Real.sqrt (3 * Real.pi * (k : ℝ))) := by ring

/-- **Sharp Closed-Form Berry–Esseen Theorem for Compressed Collatz `T^k` (`compOddCDF_berry_esseen_sharp`)**:
uniformly for ALL `k ≥ 1` and ALL `x ∈ ℝ`,
`|ℙ(Bin(k,1/2) ≤ k/2 + x √k/2) - Φ(x)| ≤ 1 / √(2 π k) + C / k`, with exact constant `1 / √(2 π) < 2 / 5`. -/
theorem compOddCDF_berry_esseen_sharp :
    (1 / Real.sqrt (2 * Real.pi) < 2 / 5) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ x : ℝ,
      |(∑ j ∈ (Finset.range (k + 1)).filter
            (fun j : ℕ => (j : ℝ) ≤ (k : ℝ) / 2 + x * (Real.sqrt (k : ℝ) / 2)), compOddPMF k j) -
          gaussianCDF x| ≤ 1 / Real.sqrt (2 * Real.pi * (k : ℝ)) + C / (k : ℝ) := by
  refine ⟨?_, ?_⟩
  · rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) (by norm_num)]
    have hsq : (5 / 2 : ℝ) ^ 2 < 2 * Real.pi := by nlinarith only [Real.pi_gt_d2]
    have hlt : (5 / 2 : ℝ) < Real.sqrt (2 * Real.pi) := by
      calc (5 / 2 : ℝ) = Real.sqrt ((5 / 2) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ < Real.sqrt (2 * Real.pi) := Real.sqrt_lt_sqrt (by norm_num) hsq
    linarith only [hlt]
  · obtain ⟨C, hC, hEdge⟩ := compOddCDF_edgeworth_exact
    refine ⟨C, hC, fun k hk x => ?_⟩
    have h1 := (hEdge k hk).2 x
    have h2 := (edgeworth_leading_sup_bounds_be hk x).1
    have htri : |(∑ j ∈ (Finset.range (k + 1)).filter
          (fun j : ℕ => (j : ℝ) ≤ (k : ℝ) / 2 + x * (Real.sqrt (k : ℝ) / 2)), compOddPMF k j) - gaussianCDF x| ≤
        |(∑ j ∈ (Finset.range (k + 1)).filter
          (fun j : ℕ => (j : ℝ) ≤ (k : ℝ) / 2 + x * (Real.sqrt (k : ℝ) / 2)), compOddPMF k j) -
          edgeworthCDF ((k : ℝ) / 2) (Real.sqrt (k : ℝ) / 2) compSkewness k x| +
        |edgeworthCDF ((k : ℝ) / 2) (Real.sqrt (k : ℝ) / 2) compSkewness k x - gaussianCDF x| := by
      have hrw : (∑ j ∈ (Finset.range (k + 1)).filter
          (fun j : ℕ => (j : ℝ) ≤ (k : ℝ) / 2 + x * (Real.sqrt (k : ℝ) / 2)), compOddPMF k j) - gaussianCDF x =
        ((∑ j ∈ (Finset.range (k + 1)).filter
          (fun j : ℕ => (j : ℝ) ≤ (k : ℝ) / 2 + x * (Real.sqrt (k : ℝ) / 2)), compOddPMF k j) -
          edgeworthCDF ((k : ℝ) / 2) (Real.sqrt (k : ℝ) / 2) compSkewness k x) +
        (edgeworthCDF ((k : ℝ) / 2) (Real.sqrt (k : ℝ) / 2) compSkewness k x - gaussianCDF x) := by ring
      rw [hrw]; exact abs_add_le _ _
    linarith only [htri, h1, h2]

/-- **Sharp Closed-Form Berry–Esseen Theorem for Syracuse `S^k` (`syrSumLaw_berry_esseen_sharp`)**:
uniformly for ALL `k ≥ 1` and ALL `x ∈ ℝ`,
`|syrSumLaw k (S ≤ 2k + x √(2k)) - Φ(x)| ≤ 1 / (2 √(π k)) + C / k`, with exact constant `1 / (2 √π) < 3 / 10`. -/
theorem syrSumLaw_berry_esseen_sharp :
    (1 / (2 * Real.sqrt Real.pi) < 3 / 10) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ x : ℝ,
      |syrSumLaw k (fun S => (S : ℝ) ≤ 2 * (k : ℝ) + x * Real.sqrt (2 * (k : ℝ))) - gaussianCDF x| ≤
        1 / (2 * Real.sqrt (Real.pi * (k : ℝ))) + C / (k : ℝ) := by
  refine ⟨?_, ?_⟩
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hsq : (5 / 3 : ℝ) ^ 2 < Real.pi := by nlinarith only [Real.pi_gt_three]
    have hlt : (5 / 3 : ℝ) < Real.sqrt Real.pi := by
      calc (5 / 3 : ℝ) = Real.sqrt ((5 / 3) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ < Real.sqrt Real.pi := Real.sqrt_lt_sqrt (by norm_num) hsq
    linarith only [hlt]
  · obtain ⟨C, hC, hEdge⟩ := syrSumLaw_edgeworth_exact
    refine ⟨C, hC, fun k hk x => ?_⟩
    have h1 := (hEdge k hk).2 x
    have h2 := (edgeworth_leading_sup_bounds_be hk x).2.1
    have hrw : syrSumLaw k (fun S => (S : ℝ) ≤ 2 * (k : ℝ) + x * Real.sqrt (2 * (k : ℝ))) - gaussianCDF x =
        (syrSumLaw k (fun S => (S : ℝ) ≤ 2 * (k : ℝ) + x * Real.sqrt (2 * (k : ℝ))) -
          edgeworthCDF (2 * (k : ℝ)) (Real.sqrt (2 * (k : ℝ))) syrSkewness k x) +
        (edgeworthCDF (2 * (k : ℝ)) (Real.sqrt (2 * (k : ℝ))) syrSkewness k x - gaussianCDF x) := by ring
    rw [hrw]
    exact le_trans (abs_add_le _ _) (by linarith only [h1, h2])

/-- **Sharp Closed-Form Berry–Esseen Theorem for Standard Collatz `C^k` (`stdOddCDF_berry_esseen_sharp`)**:
1. Centered at the exact asymptotic mean `k/3 + 1/9`:
   `|ℙ(std ≤ k/3 + 1/9 + x √(2k/27)) - Φ(x)| ≤ 5 / (2 √(3 π k)) + C / k`, with `5 / (2 √(3 π)) < 5 / 6`.
2. Centered at the naive mean `k/3` (exposing the `-1 / √(6k) φ(x)` transient mean-shift bias):
   `|ℙ(std ≤ k/3 + x √(2k/27)) - Φ(x)| ≤ √(3 / (π k)) + C / k`, with `√(3 / π) < 1`. -/
theorem stdOddCDF_berry_esseen_sharp :
    (5 / (2 * Real.sqrt (3 * Real.pi)) < 5 / 6) ∧
    (Real.sqrt (3 / Real.pi) < 1) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ x : ℝ,
      |(∑ j ∈ (Finset.range (k + 1)).filter
            (fun j : ℕ => (j : ℝ) ≤ ((k : ℝ) / 3 + 1 / 9) + x * Real.sqrt (2 * (k : ℝ) / 27)), stdOddPMF k j) -
          gaussianCDF x| ≤ 5 / (2 * Real.sqrt (3 * Real.pi * (k : ℝ))) + C / (k : ℝ) ∧
      |(∑ j ∈ (Finset.range (k + 1)).filter
            (fun j : ℕ => (j : ℝ) ≤ (k : ℝ) / 3 + x * Real.sqrt (2 * (k : ℝ) / 27)), stdOddPMF k j) -
          gaussianCDF x| ≤ Real.sqrt (3 / (Real.pi * (k : ℝ))) + C / (k : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hsq : (3 : ℝ) ^ 2 < 3 * Real.pi := by nlinarith only [Real.pi_gt_three]
    have hlt : (3 : ℝ) < Real.sqrt (3 * Real.pi) := by
      calc (3 : ℝ) = Real.sqrt (3 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ < Real.sqrt (3 * Real.pi) := Real.sqrt_lt_sqrt (by norm_num) hsq
    linarith only [hlt]
  · calc Real.sqrt (3 / Real.pi) < Real.sqrt 1 :=
          Real.sqrt_lt_sqrt (by positivity) ((div_lt_one Real.pi_pos).mpr Real.pi_gt_three)
      _ = 1 := Real.sqrt_one
  · obtain ⟨C, hC, hEdge⟩ := stdOddCDF_edgeworth_exact
    refine ⟨C + 10, by linarith only [hC], fun k hk x => ?_⟩
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    set σ : ℝ := Real.sqrt (2 * (k : ℝ) / 27)
    have hσ_pos : 0 < σ := by dsimp only [σ]; positivity
    refine ⟨?_, ?_⟩
    · have h1 := (hEdge k hk).2 x
      have h2 := (edgeworth_leading_sup_bounds_be hk x).2.2
      have hrw : (∑ j ∈ (Finset.range (k + 1)).filter
          (fun j : ℕ => (j : ℝ) ≤ ((k : ℝ) / 3 + 1 / 9) + x * σ), stdOddPMF k j) - gaussianCDF x =
        ((∑ j ∈ (Finset.range (k + 1)).filter
          (fun j : ℕ => (j : ℝ) ≤ ((k : ℝ) / 3 + 1 / 9) + x * σ), stdOddPMF k j) -
          edgeworthCDF ((k : ℝ) / 3 + 1 / 9) σ stdSkewness k x) +
        (edgeworthCDF ((k : ℝ) / 3 + 1 / 9) σ stdSkewness k x - gaussianCDF x) := by ring
      rw [hrw]
      have hC_le : C / (k : ℝ) ≤ (C + 10) / (k : ℝ) := div_le_div_of_nonneg_right (by norm_num) (le_of_lt hk_pos)
      exact le_trans (abs_add_le _ _) (by linarith only [h1, h2, hC_le])
    · -- Naive `k/3` centering via exact shift `x' = x - 1 / √(6 k)`!
      set δ : ℝ := 1 / Real.sqrt (6 * (k : ℝ))
      have hδ_eq : (1 / 9 : ℝ) = δ * σ := by
        dsimp only [δ, σ]
        have hsq : (1 / 9 : ℝ) ^ 2 = (1 / Real.sqrt (6 * (k : ℝ)) * Real.sqrt (2 * (k : ℝ) / 27)) ^ 2 := by
          rw [mul_pow, div_pow, div_pow, one_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          field_simp [ne_of_gt hk_pos]; ring
        have hp : 0 < 1 / Real.sqrt (6 * (k : ℝ)) * Real.sqrt (2 * (k : ℝ) / 27) := by positivity
        nlinarith only [hsq, hp]
      have hshift_eq : ((k : ℝ) / 3 + 1 / 9) + (x - δ) * σ = (k : ℝ) / 3 + x * σ := by
        rw [hδ_eq]; ring
      have h1 := (hEdge k hk).2 (x - δ)
      rw [hshift_eq] at h1
      -- Bound `|edgeworthCDF (k/3 + 1/9) σ stdSkewness k (x - δ) - Φ(x)| ≤ √(3/(πk)) + 10/k`!
      set θ := Int.fract ((k : ℝ) / 3 + x * σ)
      have hθ0 : 0 ≤ θ := Int.fract_nonneg _
      have hθ1 : θ < 1 := Int.fract_lt_one _
      have hfr_eq : Int.fract (((k : ℝ) / 3 + 1 / 9) + (x - δ) * σ) = θ := by rw [hshift_eq]
      -- Expand `Φ(x - δ) - Φ(x) = -δ φ(x) + O(δ^2)` and `H(x - δ) - H(x) = O(δ)`:
      have hΦ_t2 : |gaussianCDF (x - δ) - gaussianCDF x + δ * gaussianPDF x| ≤ δ ^ 2 / 2 := by
        have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
        have hφ_bd : ∀ u : ℝ, |(-u) * gaussianPDF u| ≤ 1 := fun u => by
          rw [abs_mul, abs_neg, abs_of_pos (gaussianPDF_pos u)]
          unfold gaussianPDF
          have h1 : 1 / Real.sqrt (2 * Real.pi) ≤ 1 := by
            rw [div_le_one (Real.sqrt_pos.mpr (by positivity))]
            calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
              _ ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_le_sqrt (by linarith only [Real.pi_gt_three])
          have h2 : |u| * Real.exp (-(u ^ 2 / 2)) ≤ 1 := by
            have hu : |u| ≤ 1 + u ^ 2 / 2 := by nlinarith only [sq_abs u, sq_nonneg (|u| - 1)]
            have he := Real.add_one_le_exp (u ^ 2 / 2)
            have he_pos := Real.exp_pos (u ^ 2 / 2)
            rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one he_pos]; linarith only [hu, he]
          calc |u| * (1 / Real.sqrt (2 * Real.pi) * Real.exp (-(u ^ 2 / 2)))
              = (1 / Real.sqrt (2 * Real.pi)) * (|u| * Real.exp (-(u ^ 2 / 2))) := by ring
            _ ≤ 1 * 1 := mul_le_mul h1 h2 (by positivity) zero_le_one
            _ = 1 := one_mul 1
        have hlip : ∀ s ∈ Set.Icc (0 : ℝ) δ, |gaussianPDF (x - s) - gaussianPDF x| ≤ s := by
          intro s hs
          by_cases hs0 : s = 0
          · subst hs0; simp
          · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
            obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope gaussianPDF (fun u => (-u) * gaussianPDF u)
              (by linarith only [hs_pos] : x - s < x)
              (fun u _ => (hasDerivAt_gaussianPDF u).continuousAt.continuousWithinAt)
              (fun u _ => hasDerivAt_gaussianPDF u)
            rw [show x - (x - s) = s by ring, eq_div_iff (ne_of_gt hs_pos)] at hslope
            rw [show gaussianPDF (x - s) - gaussianPDF x = -(gaussianPDF x - gaussianPDF (x - s)) by ring,
              abs_neg, ← hslope, abs_mul, abs_of_pos hs_pos]
            exact le_trans (mul_le_mul_of_nonneg_right (hφ_bd c) (le_of_lt hs_pos)) (one_mul s).le
        let g : ℝ → ℝ := fun s => gaussianCDF (x - s) - gaussianCDF x + s * gaussianPDF x
        have hg_deriv : ∀ s : ℝ, HasDerivAt g (gaussianPDF x - gaussianPDF (x - s)) s := fun s => by
          have ha : HasDerivAt (fun r => gaussianCDF (x - r)) (-gaussianPDF (x - s)) s := by
            have h1 : HasDerivAt (fun r => x - r) (-1) s := by simpa using (hasDerivAt_id s).const_sub x
            simpa only [Function.comp_def, mul_neg, mul_one] using (hasDerivAt_gaussianCDF (x - s)).comp s h1
          have hb : HasDerivAt (fun r => r * gaussianPDF x) (gaussianPDF x) s := by
            simpa using (hasDerivAt_id s).mul_const (gaussianPDF x)
          convert (ha.sub_const (gaussianCDF x)).add hb using 1; ring
        have hhi : g δ ≤ δ ^ 2 / 2 := by
          let q : ℝ → ℝ := fun s => s ^ 2 / 2 - g s
          have hq_d : ∀ s, HasDerivAt q (s - (gaussianPDF x - gaussianPDF (x - s))) s := fun s => by
            have ha : HasDerivAt (fun r : ℝ => r ^ 2 / 2) s s := by
              convert (hasDerivAt_pow 2 s).div_const 2 using 1; norm_num
            exact ha.sub (hg_deriv s)
          obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope q
            (fun s => s - (gaussianPDF x - gaussianPDF (x - s))) hδ_pos
            (fun s _ => (hq_d s).continuousAt.continuousWithinAt) (fun s _ => hq_d s)
          have hq0 : q 0 = 0 := by simp [q, g]
          rw [hq0, sub_zero, sub_zero, eq_div_iff (ne_of_gt hδ_pos)] at hslope
          have hc_le := hlip c ⟨le_of_lt hc.1, le_of_lt hc.2⟩
          have hc_ge : 0 ≤ c - (gaussianPDF x - gaussianPDF (x - c)) := by
            have := (abs_le.mp hc_le).1; linarith only [this]
          have hqδ : 0 ≤ q δ := by nlinarith only [hslope, hc_ge, hδ_pos]
          dsimp only [q] at hqδ; linarith only [hqδ]
        have hlo : -(δ ^ 2 / 2) ≤ g δ := by
          let q : ℝ → ℝ := fun s => g s + s ^ 2 / 2
          have hq_d : ∀ s, HasDerivAt q ((gaussianPDF x - gaussianPDF (x - s)) + s) s := fun s => by
            have ha : HasDerivAt (fun r : ℝ => r ^ 2 / 2) s s := by
              convert (hasDerivAt_pow 2 s).div_const 2 using 1; norm_num
            exact (hg_deriv s).add ha
          obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope q
            (fun s => (gaussianPDF x - gaussianPDF (x - s)) + s) hδ_pos
            (fun s _ => (hq_d s).continuousAt.continuousWithinAt) (fun s _ => hq_d s)
          have hq0 : q 0 = 0 := by simp [q, g]
          rw [hq0, sub_zero, sub_zero, eq_div_iff (ne_of_gt hδ_pos)] at hslope
          have hc_le := hlip c ⟨le_of_lt hc.1, le_of_lt hc.2⟩
          have hc_ge : 0 ≤ (gaussianPDF x - gaussianPDF (x - c)) + c := by
            have := (abs_le.mp hc_le).2; linarith only [this]
          have hqδ : 0 ≤ q δ := by nlinarith only [hslope, hc_ge, hδ_pos]
          dsimp only [q] at hqδ; linarith only [hqδ]
        exact abs_le.mpr ⟨hlo, hhi⟩
      have hφ_lip : |gaussianPDF (x - δ) - gaussianPDF x| ≤ δ := by
        have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
        obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope gaussianPDF (fun u => (-u) * gaussianPDF u)
          (by linarith only [hδ_pos] : x - δ < x)
          (fun u _ => (hasDerivAt_gaussianPDF u).continuousAt.continuousWithinAt)
          (fun u _ => hasDerivAt_gaussianPDF u)
        rw [show x - (x - δ) = δ by ring, eq_div_iff (ne_of_gt hδ_pos)] at hslope
        have hc_bd : |(-c) * gaussianPDF c| ≤ 1 := by
          rw [abs_mul, abs_neg, abs_of_pos (gaussianPDF_pos c)]
          unfold gaussianPDF
          have h1 : 1 / Real.sqrt (2 * Real.pi) ≤ 1 := by
            rw [div_le_one (Real.sqrt_pos.mpr (by positivity))]
            calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
              _ ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_le_sqrt (by linarith only [Real.pi_gt_three])
          have h2 : |c| * Real.exp (-(c ^ 2 / 2)) ≤ 1 := by
            have hu : |c| ≤ 1 + c ^ 2 / 2 := by nlinarith only [sq_abs c, sq_nonneg (|c| - 1)]
            have he := Real.add_one_le_exp (c ^ 2 / 2)
            rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]; linarith only [hu, he]
          calc |c| * (1 / Real.sqrt (2 * Real.pi) * Real.exp (-(c ^ 2 / 2)))
              = (1 / Real.sqrt (2 * Real.pi)) * (|c| * Real.exp (-(c ^ 2 / 2))) := by ring
            _ ≤ 1 * 1 := mul_le_mul h1 h2 (by positivity) zero_le_one
            _ = 1 := one_mul 1
        rw [show gaussianPDF (x - δ) - gaussianPDF x = -(gaussianPDF x - gaussianPDF (x - δ)) by ring,
          abs_neg, ← hslope, abs_mul, abs_of_pos hδ_pos]
        exact le_trans (mul_le_mul_of_nonneg_right hc_bd (le_of_lt hδ_pos)) (one_mul δ).le
      have hH_lip : |((x - δ) ^ 2 - 1) * gaussianPDF (x - δ) - (x ^ 2 - 1) * gaussianPDF x| ≤ 8 * δ := by
        let H : ℝ → ℝ := fun s => (s ^ 2 - 1) * gaussianPDF s
        let H' : ℝ → ℝ := fun s => (3 * s - s ^ 3) * gaussianPDF s
        have hHd : ∀ s, HasDerivAt H (H' s) s := fun s => by
          have ha : HasDerivAt (fun r : ℝ => r ^ 2 - 1) (2 * s) s := by
            convert (hasDerivAt_pow 2 s).sub_const 1 using 1; norm_num
          convert ha.mul (hasDerivAt_gaussianPDF s) using 1; dsimp only [H']; ring
        have hH'_bd : ∀ s, |H' s| ≤ 8 := fun s => by
          dsimp only [H']; rw [abs_mul, abs_of_pos (gaussianPDF_pos s)]; unfold gaussianPDF
          have h1 : 1 / Real.sqrt (2 * Real.pi) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) (by norm_num)]
            have hsq : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi) := calc
              (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
              _ ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_le_sqrt (by linarith only [Real.pi_gt_three])
            linarith only [hsq]
          set u := s ^ 2 / 2
          have hu_nn : 0 ≤ u := by positivity
          have htri : |3 * s - s ^ 3| ≤ 3 * |s| + |s| ^ 3 := by
            calc |3 * s - s ^ 3| ≤ |3 * s| + |s ^ 3| := abs_sub _ _
              _ = 3 * |s| + |s| ^ 3 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_pow]
          have hs1 : |s| ≤ 1 + u := by dsimp only [u]; nlinarith [sq_abs s, sq_nonneg (|s| - 1)]
          have hs3 : |s| ^ 3 ≤ 1 + 4 * u ^ 2 := by
            have h4 : |s| ^ 4 = 4 * u ^ 2 := by
              dsimp only [u]; rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs]; ring
            have hle : |s| ^ 3 ≤ 1 + |s| ^ 4 := by
              by_cases h : |s| ≤ 1
              · have h3 : |s| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg s) h
                have h4' : 0 ≤ |s| ^ 4 := by positivity
                linarith only [h3, h4']
              · have h3 := pow_le_pow_right₀ (le_of_lt (lt_of_not_ge h)) (show 3 ≤ 4 by omega); linarith only [h3]
            linarith only [hle, h4]
          have hu0 : (1 : ℝ) ≤ Real.exp u := Real.one_le_exp hu_nn
          have hu1 := pow_le_factorial_mul_exp_be hu_nn 1
          have hu2 := pow_le_factorial_mul_exp_be hu_nn 2
          norm_num [Nat.factorial] at hu1 hu2
          have hpoly : |3 * s - s ^ 3| ≤ 16 * Real.exp u := by linarith only [htri, hs1, hs3, hu0, hu1, hu2]
          have hprod : |3 * s - s ^ 3| * Real.exp (-u) ≤ 16 := by
            have hmul := mul_le_mul_of_nonneg_right hpoly (le_of_lt (Real.exp_pos (-u)))
            rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul
          calc |3 * s - s ^ 3| * (1 / Real.sqrt (2 * Real.pi) * Real.exp (-u))
              = (1 / Real.sqrt (2 * Real.pi)) * (|3 * s - s ^ 3| * Real.exp (-u)) := by ring
            _ ≤ (1 / 2) * 16 := mul_le_mul h1 hprod (by positivity) (by norm_num)
            _ = 8 := by norm_num
        have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
        obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope H H' (by linarith only [hδ_pos] : x - δ < x)
          (fun s _ => (hHd s).continuousAt.continuousWithinAt) (fun s _ => hHd s)
        rw [show x - (x - δ) = δ by ring, eq_div_iff (ne_of_gt hδ_pos)] at hslope
        rw [show H (x - δ) - H x = -(H x - H (x - δ)) by ring, abs_neg, ← hslope, abs_mul, abs_of_pos hδ_pos]
        exact mul_le_mul_of_nonneg_right (hH'_bd c) (le_of_lt hδ_pos)
      -- Leading `1/√k` term at `k/3` centering: `((6 - 18 θ + x^2) / (4 √(3 π k))) * exp(-x^2/2)` with sup `12 / (4 √(3 π k)) = √(3 / (π k))`!
      have hlead : |((1 / 2 - θ) / σ - δ - stdSkewness / (6 * Real.sqrt (k : ℝ)) * (x ^ 2 - 1)) * gaussianPDF x| ≤
          Real.sqrt (3 / (Real.pi * (k : ℝ))) := by
        have hinv_σ : 1 / σ = 9 * δ := by
          dsimp only [σ, δ]
          have hsq : (1 / Real.sqrt (2 * (k : ℝ) / 27)) ^ 2 = (9 * (1 / Real.sqrt (6 * (k : ℝ)))) ^ 2 := by
            rw [div_pow, mul_pow, div_pow, one_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
            field_simp [ne_of_gt hk_pos]; ring
          nlinarith only [hsq, show 0 < 1 / Real.sqrt (2 * (k : ℝ) / 27) by positivity,
            show 0 < 9 * (1 / Real.sqrt (6 * (k : ℝ))) by positivity]
        have hskew : stdSkewness / (6 * Real.sqrt (k : ℝ)) = -(1 / 2) * δ := by
          unfold stdSkewness; dsimp only [δ]
          have hsq : (Real.sqrt (3 / 2) / (6 * Real.sqrt (k : ℝ))) ^ 2 = ((1 / 2) * (1 / Real.sqrt (6 * (k : ℝ)))) ^ 2 := by
            rw [div_pow, mul_pow, mul_pow, div_pow, div_pow, one_pow,
              Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 2), Real.sq_sqrt (le_of_lt hk_pos),
              Real.sq_sqrt (by positivity)]
            field_simp [ne_of_gt hk_pos]; ring
          have hp1 : 0 < Real.sqrt (3 / 2) / (6 * Real.sqrt (k : ℝ)) := by positivity
          have hp2 : 0 < (1 / 2) * (1 / Real.sqrt (6 * (k : ℝ))) := by positivity
          have heq : Real.sqrt (3 / 2) / (6 * Real.sqrt (k : ℝ)) = (1 / 2) * (1 / Real.sqrt (6 * (k : ℝ))) := by
            nlinarith only [hsq, hp1, hp2]
          rw [neg_div, heq]; ring
        have hrew : ((1 / 2 - θ) / σ - δ - stdSkewness / (6 * Real.sqrt (k : ℝ)) * (x ^ 2 - 1)) * gaussianPDF x =
            ((6 - 18 * θ + x ^ 2) * Real.exp (-(x ^ 2 / 2))) * (δ / (2 * Real.sqrt (2 * Real.pi))) := by
          rw [div_eq_mul_one_div, hinv_σ, hskew]; unfold gaussianPDF; ring
        rw [hrew, abs_mul, abs_of_pos (by positivity : 0 < δ / (2 * Real.sqrt (2 * Real.pi)))]
        have hnum : |(6 - 18 * θ + x ^ 2) * Real.exp (-(x ^ 2 / 2))| ≤ 12 := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          have he1 : Real.exp (-(x ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [sq_nonneg x])
          have hx2e : x ^ 2 * Real.exp (-(x ^ 2 / 2)) ≤ 2 := by
            have hu := pow_mul_exp_neg_le_factorial_be (show (0 : ℝ) ≤ x ^ 2 / 2 by positivity) 1
            norm_num [Nat.factorial] at hu; linarith only [hu]
          rcases le_or_gt 0 (6 - 18 * θ + x ^ 2) with hnn | hneg
          · rw [abs_of_nonneg hnn]
            have : 6 - 18 * θ + x ^ 2 ≤ 6 + x ^ 2 := by linarith only [hθ0]
            have hle : (6 - 18 * θ + x ^ 2) * Real.exp (-(x ^ 2 / 2)) ≤
                6 * Real.exp (-(x ^ 2 / 2)) + x ^ 2 * Real.exp (-(x ^ 2 / 2)) := by
              nlinarith only [this, Real.exp_pos (-(x ^ 2 / 2))]
            linarith only [hle, he1, hx2e]
          · rw [abs_of_neg hneg]
            have hle : -(6 - 18 * θ + x ^ 2) ≤ 12 := by nlinarith only [hθ1, sq_nonneg x]
            nlinarith only [hle, he1, hneg, Real.exp_pos (-(x ^ 2 / 2))]
        have h12 : 12 * (δ / (2 * Real.sqrt (2 * Real.pi))) = Real.sqrt (3 / (Real.pi * (k : ℝ))) := by
          dsimp only [δ]
          have hsq : (12 * (1 / Real.sqrt (6 * (k : ℝ)) / (2 * Real.sqrt (2 * Real.pi)))) ^ 2 =
              (Real.sqrt (3 / (Real.pi * (k : ℝ)))) ^ 2 := by
            rw [mul_pow, div_pow, div_pow, mul_pow, one_pow,
              Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
            field_simp [ne_of_gt hk_pos, ne_of_gt Real.pi_pos]; ring
          have hp1 : 0 < 12 * (1 / Real.sqrt (6 * (k : ℝ)) / (2 * Real.sqrt (2 * Real.pi))) := by positivity
          have hp2 : 0 < Real.sqrt (3 / (Real.pi * (k : ℝ))) := Real.sqrt_pos.mpr (by positivity)
          nlinarith only [hsq, hp1, hp2]
        rw [← h12]; exact mul_le_mul_of_nonneg_right hnum (by positivity)
      -- Combine everything!
      have hE_diff : |edgeworthCDF ((k : ℝ) / 3 + 1 / 9) σ stdSkewness k (x - δ) - gaussianCDF x| ≤
          Real.sqrt (3 / (Real.pi * (k : ℝ))) + 10 / (k : ℝ) := by
        unfold edgeworthCDF
        rw [hfr_eq]
        have hrw : gaussianCDF (x - δ) + ((1 / 2 - θ) / σ - stdSkewness / (6 * Real.sqrt (k : ℝ)) * ((x - δ) ^ 2 - 1)) *
              gaussianPDF (x - δ) - gaussianCDF x =
            ((1 / 2 - θ) / σ - δ - stdSkewness / (6 * Real.sqrt (k : ℝ)) * (x ^ 2 - 1)) * gaussianPDF x +
            (gaussianCDF (x - δ) - gaussianCDF x + δ * gaussianPDF x) +
            ((1 / 2 - θ) / σ) * (gaussianPDF (x - δ) - gaussianPDF x) -
            (stdSkewness / (6 * Real.sqrt (k : ℝ))) *
              (((x - δ) ^ 2 - 1) * gaussianPDF (x - δ) - (x ^ 2 - 1) * gaussianPDF x) := by ring
        rw [hrw]
        have hδ2 : δ ^ 2 = 1 / (6 * (k : ℝ)) := by
          dsimp only [δ]; rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
        have ht2 : |gaussianCDF (x - δ) - gaussianCDF x + δ * gaussianPDF x| ≤ 1 / (k : ℝ) := by
          have : δ ^ 2 / 2 ≤ 1 / (k : ℝ) := by rw [hδ2]; rw [div_div, div_le_div_iff₀ (by positivity) hk_pos]; linarith only [hk_pos]
          linarith only [hΦ_t2, this]
        have ht3 : |((1 / 2 - θ) / σ) * (gaussianPDF (x - δ) - gaussianPDF x)| ≤ 2 / (k : ℝ) := by
          rw [abs_mul, abs_div, abs_of_pos hσ_pos]
          have hhalf : |1 / 2 - θ| ≤ 1 / 2 := abs_le.mpr ⟨by linarith only [hθ1], by linarith only [hθ0]⟩
          have hinv_σ : 1 / σ = 9 * δ := by
            dsimp only [σ, δ]
            have hsq : (1 / Real.sqrt (2 * (k : ℝ) / 27)) ^ 2 = (9 * (1 / Real.sqrt (6 * (k : ℝ)))) ^ 2 := by
              rw [div_pow, mul_pow, div_pow, one_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
              field_simp [ne_of_gt hk_pos]; ring
            nlinarith only [hsq, show 0 < 1 / Real.sqrt (2 * (k : ℝ) / 27) by positivity,
              show 0 < 9 * (1 / Real.sqrt (6 * (k : ℝ))) by positivity]
          calc |1 / 2 - θ| / σ * |gaussianPDF (x - δ) - gaussianPDF x|
              ≤ ((1 / 2) / σ) * δ := mul_le_mul (div_le_div_of_nonneg_right hhalf (le_of_lt hσ_pos)) hφ_lip (abs_nonneg _) (by positivity)
            _ = (9 / 2) * δ ^ 2 := by rw [div_eq_mul_one_div, hinv_σ]; ring
            _ = 3 / (4 * (k : ℝ)) := by rw [hδ2]; ring
            _ ≤ 2 / (k : ℝ) := by rw [div_le_div_iff₀ (by positivity) hk_pos]; linarith only [hk_pos]
        have ht4 : |(stdSkewness / (6 * Real.sqrt (k : ℝ))) *
              (((x - δ) ^ 2 - 1) * gaussianPDF (x - δ) - (x ^ 2 - 1) * gaussianPDF x)| ≤ 2 / (k : ℝ) := by
          rw [abs_mul]
          have hskew_abs : |stdSkewness / (6 * Real.sqrt (k : ℝ))| = (1 / 2) * δ := by
            unfold stdSkewness; dsimp only [δ]
            rw [neg_div, abs_neg, abs_of_pos (by positivity)]
            have hsq : (Real.sqrt (3 / 2) / (6 * Real.sqrt (k : ℝ))) ^ 2 = ((1 / 2) * (1 / Real.sqrt (6 * (k : ℝ)))) ^ 2 := by
              rw [div_pow, mul_pow, mul_pow, div_pow, div_pow, one_pow,
                Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 2), Real.sq_sqrt (le_of_lt hk_pos),
                Real.sq_sqrt (by positivity)]
              field_simp [ne_of_gt hk_pos]; ring
            nlinarith only [hsq, show 0 < Real.sqrt (3 / 2) / (6 * Real.sqrt (k : ℝ)) by positivity,
              show 0 < (1 / 2) * (1 / Real.sqrt (6 * (k : ℝ))) by positivity]
          rw [hskew_abs]
          calc (1 / 2) * δ * |((x - δ) ^ 2 - 1) * gaussianPDF (x - δ) - (x ^ 2 - 1) * gaussianPDF x|
              ≤ (1 / 2) * δ * (8 * δ) := mul_le_mul_of_nonneg_left hH_lip (by positivity)
            _ = 4 * δ ^ 2 := by ring
            _ = 2 / (3 * (k : ℝ)) := by rw [hδ2]; ring
            _ ≤ 2 / (k : ℝ) := by rw [div_le_div_iff₀ (by positivity) hk_pos]; linarith only [hk_pos]
        have htri1 := abs_sub
          (((1 / 2 - θ) / σ - δ - stdSkewness / (6 * Real.sqrt (k : ℝ)) * (x ^ 2 - 1)) * gaussianPDF x +
            (gaussianCDF (x - δ) - gaussianCDF x + δ * gaussianPDF x) +
            ((1 / 2 - θ) / σ) * (gaussianPDF (x - δ) - gaussianPDF x))
          ((stdSkewness / (6 * Real.sqrt (k : ℝ))) *
            (((x - δ) ^ 2 - 1) * gaussianPDF (x - δ) - (x ^ 2 - 1) * gaussianPDF x))
        have htri2 := abs_add_le
          (((1 / 2 - θ) / σ - δ - stdSkewness / (6 * Real.sqrt (k : ℝ)) * (x ^ 2 - 1)) * gaussianPDF x +
            (gaussianCDF (x - δ) - gaussianCDF x + δ * gaussianPDF x))
          (((1 / 2 - θ) / σ) * (gaussianPDF (x - δ) - gaussianPDF x))
        have htri3 := abs_add_le
          (((1 / 2 - θ) / σ - δ - stdSkewness / (6 * Real.sqrt (k : ℝ)) * (x ^ 2 - 1)) * gaussianPDF x)
          (gaussianCDF (x - δ) - gaussianCDF x + δ * gaussianPDF x)
        have h510 : 1 / (k : ℝ) + 2 / (k : ℝ) + 2 / (k : ℝ) ≤ 10 / (k : ℝ) := by
          rw [← add_div, ← add_div]; exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hk_pos)
        linarith only [htri1, htri2, htri3, hlead, ht2, ht3, ht4, h510]
      have htri : |(∑ j ∈ (Finset.range (k + 1)).filter
            (fun j : ℕ => (j : ℝ) ≤ (k : ℝ) / 3 + x * σ), stdOddPMF k j) - gaussianCDF x| ≤
          |(∑ j ∈ (Finset.range (k + 1)).filter
            (fun j : ℕ => (j : ℝ) ≤ (k : ℝ) / 3 + x * σ), stdOddPMF k j) -
            edgeworthCDF ((k : ℝ) / 3 + 1 / 9) σ stdSkewness k (x - δ)| +
          |edgeworthCDF ((k : ℝ) / 3 + 1 / 9) σ stdSkewness k (x - δ) - gaussianCDF x| := by
        have hrw : (∑ j ∈ (Finset.range (k + 1)).filter
            (fun j : ℕ => (j : ℝ) ≤ (k : ℝ) / 3 + x * σ), stdOddPMF k j) - gaussianCDF x =
          ((∑ j ∈ (Finset.range (k + 1)).filter
            (fun j : ℕ => (j : ℝ) ≤ (k : ℝ) / 3 + x * σ), stdOddPMF k j) -
            edgeworthCDF ((k : ℝ) / 3 + 1 / 9) σ stdSkewness k (x - δ)) +
          (edgeworthCDF ((k : ℝ) / 3 + 1 / 9) σ stdSkewness k (x - δ) - gaussianCDF x) := by ring
        rw [hrw]; exact abs_add_le _ _
      have hsum : C / (k : ℝ) + 10 / (k : ℝ) = (C + 10) / (k : ℝ) := by ring
      linarith only [htri, h1, hE_diff, hsum]

/-- **Sharpness Lower Bound (`ideal_berry_esseen_sharpness_lower`)**:
for ALL 3 ideal Collatz random-walk laws and ALL sufficiently large `k`, the `Θ(1/√k)` Berry–Esseen
rate is UNIMPROVABLE without the lattice/Edgeworth correction — attaining the exact sharp leading
constants `1 / √(2 π)`, `1 / (2 √π)`, and `5 / (2 √(3 π))` up to `O(1/k)`! -/
theorem ideal_berry_esseen_sharpness_lower :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 2 ≤ k →
      (∃ x_T : ℝ, 1 / Real.sqrt (2 * Real.pi * (k : ℝ)) - C / (k : ℝ) ≤
        |(∑ j ∈ (Finset.range (k + 1)).filter
            (fun j : ℕ => (j : ℝ) ≤ (k : ℝ) / 2 + x_T * (Real.sqrt (k : ℝ) / 2)), compOddPMF k j) -
          gaussianCDF x_T|) ∧
      (1 / (2 * Real.sqrt (Real.pi * (k : ℝ))) - C / (k : ℝ) ≤
        |syrSumLaw k (fun S => (S : ℝ) ≤ 2 * (k : ℝ)) - gaussianCDF 0|) ∧
      (∃ x_C : ℝ, 5 / (2 * Real.sqrt (3 * Real.pi * (k : ℝ))) - C / (k : ℝ) ≤
        |(∑ j ∈ (Finset.range (k + 1)).filter
            (fun j : ℕ => (j : ℝ) ≤ ((k : ℝ) / 3 + 1 / 9) + x_C * Real.sqrt (2 * (k : ℝ) / 27)), stdOddPMF k j) -
          gaussianCDF x_C|) := by
  obtain ⟨C₁, hC₁, hE₁⟩ := compOddCDF_edgeworth_exact
  obtain ⟨C₂, hC₂, hE₂⟩ := syrSumLaw_edgeworth_exact
  obtain ⟨C₃, hC₃, hE₃⟩ := stdOddCDF_edgeworth_exact
  refine ⟨C₁ + C₂ + C₃ + 50, by positivity, fun k hk => ?_⟩
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hrtk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hrtk_ge1 : (1 : ℝ) ≤ Real.sqrt (k : ℝ) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (k : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hk1)
  refine ⟨?_, ?_, ?_⟩
  · -- Map 1 (`T^k`): pick `x_T` so `k/2 + x_T * (√k/2) = ⌈k/2⌉` (exact integer ⇒ `fract = 0`, `|x_T| ≤ 1/√k`)!
    set m0 : ℕ := (k + 1) / 2
    set x_T : ℝ := ((m0 : ℝ) - (k : ℝ) / 2) / (Real.sqrt (k : ℝ) / 2)
    refine ⟨x_T, ?_⟩
    have hlat_eq : (k : ℝ) / 2 + x_T * (Real.sqrt (k : ℝ) / 2) = (m0 : ℝ) := by
      dsimp only [x_T]; field_simp [ne_of_gt hrtk_pos]; ring
    have hfr : Int.fract ((k : ℝ) / 2 + x_T * (Real.sqrt (k : ℝ) / 2)) = 0 := by
      rw [hlat_eq, show (m0 : ℝ) = ((m0 : ℤ) : ℝ) by norm_cast, Int.fract_intCast]
    have hx_le : x_T ^ 2 ≤ 1 / (k : ℝ) := by
      have hm_diff : |(m0 : ℝ) - (k : ℝ) / 2| ≤ 1 / 2 := by
        have h1 : k ≤ 2 * m0 := by dsimp only [m0]; omega
        have h2 : 2 * m0 ≤ k + 1 := by dsimp only [m0]; omega
        have h1R : (k : ℝ) ≤ 2 * (m0 : ℝ) := by exact_mod_cast h1
        have h2R : 2 * (m0 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast h2
        exact abs_le.mpr ⟨by linarith only [h1R], by linarith only [h2R]⟩
      have hx_abs : |x_T| ≤ 1 / Real.sqrt (k : ℝ) := by
        dsimp only [x_T]; rw [abs_div, abs_of_pos (by positivity : 0 < Real.sqrt (k : ℝ) / 2)]
        rw [div_le_div_iff₀ (by positivity) hrtk_pos]; nlinarith only [hm_diff, hrtk_pos]
      rw [← sq_abs x_T]
      calc |x_T| ^ 2 ≤ (1 / Real.sqrt (k : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hx_abs 2
        _ = 1 / (k : ℝ) := by rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hk_pos)]
    have hexp_ge : 1 - 1 / (k : ℝ) ≤ Real.exp (-(x_T ^ 2 / 2)) := by
      have h1 := Real.add_one_le_exp (-(x_T ^ 2 / 2))
      have hpos : (0 : ℝ) < 1 / (k : ℝ) := by positivity
      linarith only [h1, hx_le, hpos]
    have hE_lb : 1 / Real.sqrt (2 * Real.pi * (k : ℝ)) - 1 / (k : ℝ) ≤
        edgeworthCDF ((k : ℝ) / 2) (Real.sqrt (k : ℝ) / 2) compSkewness k x_T - gaussianCDF x_T := by
      unfold edgeworthCDF compSkewness gaussianPDF
      rw [hfr]; simp only [sub_zero, zero_div, zero_mul, add_sub_cancel_left]
      have hcoeff : (1 / 2 : ℝ) / (Real.sqrt (k : ℝ) / 2) * (1 / Real.sqrt (2 * Real.pi)) =
          1 / Real.sqrt (2 * Real.pi * (k : ℝ)) := by
        have hden : Real.sqrt (k : ℝ) * Real.sqrt (2 * Real.pi) = Real.sqrt (2 * Real.pi * (k : ℝ)) := by
          rw [← Real.sqrt_mul (le_of_lt hk_pos)]; congr 1; ring
        rw [← hden]; field_simp [ne_of_gt hrtk_pos, ne_of_gt (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi))]
      rw [← mul_assoc, hcoeff]
      have hcoeff_le1 : 1 / Real.sqrt (2 * Real.pi * (k : ℝ)) ≤ 1 := by
        rw [div_le_one (Real.sqrt_pos.mpr (by positivity))]
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (2 * Real.pi * (k : ℝ)) := Real.sqrt_le_sqrt (by nlinarith only [Real.pi_gt_three, hk_pos, show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk1])
      have hmul := mul_le_mul_of_nonneg_left hexp_ge (show (0 : ℝ) ≤ 1 / Real.sqrt (2 * Real.pi * (k : ℝ)) by positivity)
      have h2 : 1 / Real.sqrt (2 * Real.pi * (k : ℝ)) * (1 / (k : ℝ)) ≤ 1 / (k : ℝ) := by
        nlinarith only [hcoeff_le1, show (0 : ℝ) < 1 / (k : ℝ) by positivity]
      linarith only [hmul, h2]
    have hErr := (hE₁ k hk1).2 x_T
    have hrev : (edgeworthCDF ((k : ℝ) / 2) (Real.sqrt (k : ℝ) / 2) compSkewness k x_T - gaussianCDF x_T) -
        |(∑ j ∈ (Finset.range (k + 1)).filter
            (fun j : ℕ => (j : ℝ) ≤ (k : ℝ) / 2 + x_T * (Real.sqrt (k : ℝ) / 2)), compOddPMF k j) -
          edgeworthCDF ((k : ℝ) / 2) (Real.sqrt (k : ℝ) / 2) compSkewness k x_T| ≤
        |(∑ j ∈ (Finset.range (k + 1)).filter
            (fun j : ℕ => (j : ℝ) ≤ (k : ℝ) / 2 + x_T * (Real.sqrt (k : ℝ) / 2)), compOddPMF k j) - gaussianCDF x_T| := by
      set Fval := ∑ j ∈ (Finset.range (k + 1)).filter
        (fun j : ℕ => (j : ℝ) ≤ (k : ℝ) / 2 + x_T * (Real.sqrt (k : ℝ) / 2)), compOddPMF k j
      set Eval := edgeworthCDF ((k : ℝ) / 2) (Real.sqrt (k : ℝ) / 2) compSkewness k x_T
      have htri := abs_sub_le Eval Fval (gaussianCDF x_T)
      rw [abs_sub_comm Eval Fval] at htri
      have hle := le_abs_self (Eval - gaussianCDF x_T)
      linarith only [htri, hle]
    have hC_ge : (C₁ + 1) / (k : ℝ) ≤ (C₁ + C₂ + C₃ + 50) / (k : ℝ) :=
      div_le_div_of_nonneg_right (by linarith only [hC₂, hC₃]) (le_of_lt hk_pos)
    have hsum : C₁ / (k : ℝ) + 1 / (k : ℝ) = (C₁ + 1) / (k : ℝ) := by ring
    linarith only [hrev, hE_lb, hErr, hC_ge, hsum]
  · -- Map 2 (`S^k`): exact evaluation at `x = 0` (`2k` is an integer ⇒ `fract(2k) = 0`)!
    have hErr := (hE₂ k hk1).2 0
    simp only [zero_mul, add_zero] at hErr
    have hE0 : edgeworthCDF (2 * (k : ℝ)) (Real.sqrt (2 * (k : ℝ))) syrSkewness k 0 - gaussianCDF 0 =
        1 / (2 * Real.sqrt (Real.pi * (k : ℝ))) := by
      unfold edgeworthCDF syrSkewness gaussianPDF
      have hfr : Int.fract (2 * (k : ℝ) + 0 * Real.sqrt (2 * (k : ℝ))) = 0 := by
        rw [zero_mul, add_zero, show 2 * (k : ℝ) = ((2 * k : ℤ) : ℝ) by push_cast; ring, Int.fract_intCast]
      rw [hfr]
      simp only [sub_zero, sq, mul_zero, zero_sub, zero_div, neg_zero, Real.exp_zero, mul_one, add_sub_cancel_left]
      have h1 : Real.sqrt 2 * Real.sqrt (k : ℝ) = Real.sqrt (2 * (k : ℝ)) := (Real.sqrt_mul (by norm_num) (k : ℝ)).symm
      have h2 : Real.sqrt (2 * (k : ℝ)) * Real.sqrt (2 * Real.pi) = 2 * Real.sqrt (Real.pi * (k : ℝ)) := by
        rw [← Real.sqrt_mul (by positivity), show 2 * (k : ℝ) * (2 * Real.pi) = 4 * (Real.pi * (k : ℝ)) by ring,
          Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      have hrt2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      have hrt2k : Real.sqrt (2 * (k : ℝ)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
      have hrt2pi : Real.sqrt (2 * Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
      have hcoeff : 3 / Real.sqrt 2 / (6 * Real.sqrt (k : ℝ)) = 1 / (2 * Real.sqrt (2 * (k : ℝ))) := by
        rw [← h1]; field_simp [hrt2, ne_of_gt hrtk_pos]; ring
      rw [hcoeff]
      calc (1 / 2 / Real.sqrt (2 * (k : ℝ)) - 1 / (2 * Real.sqrt (2 * (k : ℝ))) * -1) * (1 / Real.sqrt (2 * Real.pi))
          = 1 / (Real.sqrt (2 * (k : ℝ)) * Real.sqrt (2 * Real.pi)) := by field_simp [hrt2k, hrt2pi]; ring
        _ = 1 / (2 * Real.sqrt (Real.pi * (k : ℝ))) := by rw [h2]
    have htri := abs_sub_le (edgeworthCDF (2 * (k : ℝ)) (Real.sqrt (2 * (k : ℝ))) syrSkewness k 0)
      (syrSumLaw k (fun S => (S : ℝ) ≤ 2 * (k : ℝ))) (gaussianCDF 0)
    rw [abs_sub_comm (edgeworthCDF (2 * (k : ℝ)) (Real.sqrt (2 * (k : ℝ))) syrSkewness k 0)
        (syrSumLaw k (fun S => (S : ℝ) ≤ 2 * (k : ℝ))),
      hE0, abs_of_pos (by positivity)] at htri
    have hC_ge : C₂ / (k : ℝ) ≤ (C₁ + C₂ + C₃ + 50) / (k : ℝ) :=
      div_le_div_of_nonneg_right (by linarith only [hC₁, hC₃]) (le_of_lt hk_pos)
    linarith only [htri, hErr, hC_ge]
  · -- Map 3 (`C^k`): pick `x_C` so `μ + x_C * σ = ⌊μ⌋ + 1 - 1 / k` (`fract = 1 - 1 / k`, `|x_C| ≤ 1 / σ`)!
    set μ : ℝ := (k : ℝ) / 3 + 1 / 9
    set σ : ℝ := Real.sqrt (2 * (k : ℝ) / 27)
    have hσ_pos : 0 < σ := by dsimp only [σ]; positivity
    set m0 : ℤ := ⌊μ⌋
    set t_C : ℝ := (m0 : ℝ) + 1 - 1 / (k : ℝ)
    set x_C : ℝ := (t_C - μ) / σ
    refine ⟨x_C, ?_⟩
    have hlat_eq : μ + x_C * σ = t_C := by dsimp only [x_C]; field_simp [ne_of_gt hσ_pos]; ring
    have hfr : Int.fract (μ + x_C * σ) = 1 - 1 / (k : ℝ) := by
      rw [hlat_eq]
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have h1k_pos : 0 < 1 / (k : ℝ) := by positivity
      have h1k_le : 1 / (k : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hk_pos (by norm_num)]; linarith only [hk2]
      have hfl : ⌊t_C⌋ = m0 := Int.floor_eq_iff.mpr ⟨by dsimp only [t_C]; linarith only [h1k_le],
        by dsimp only [t_C]; linarith only [h1k_pos]⟩
      unfold Int.fract; rw [hfl]; dsimp only [t_C]; ring
    have hx_le : x_C ^ 2 ≤ 14 / (k : ℝ) := by
      have hdist : |t_C - μ| ≤ 1 := by
        have h1 : (m0 : ℝ) ≤ μ := Int.floor_le μ
        have h2 : μ < (m0 : ℝ) + 1 := Int.lt_floor_add_one μ
        have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have h1k_pos : 0 < 1 / (k : ℝ) := by positivity
        have h1k_le : 1 / (k : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hk_pos (by norm_num)]; linarith only [hk2]
        exact abs_le.mpr ⟨by dsimp only [t_C]; linarith only [h2, h1k_le], by dsimp only [t_C]; linarith only [h1, h1k_pos]⟩
      have hsq_num : (t_C - μ) ^ 2 ≤ 1 := by
        rw [← sq_abs]; exact le_trans (pow_le_pow_left₀ (abs_nonneg _) hdist 2) (by norm_num)
      dsimp only [x_C]
      rw [div_pow, show σ ^ 2 = 2 * (k : ℝ) / 27 from Real.sq_sqrt (by positivity)]
      calc (t_C - μ) ^ 2 / (2 * (k : ℝ) / 27) ≤ 1 / (2 * (k : ℝ) / 27) := div_le_div_of_nonneg_right hsq_num (by positivity)
        _ = 27 / (2 * (k : ℝ)) := by ring
        _ ≤ 14 / (k : ℝ) := by rw [div_le_div_iff₀ (by positivity) hk_pos]; linarith only [hk_pos]
    -- Exact value of `gaussianCDF x_C - edgeworthCDF μ σ stdSkewness k x_C`:
    have hE_eq : gaussianCDF x_C - edgeworthCDF μ σ stdSkewness k x_C =
        ((10 - 18 / (k : ℝ) - x_C ^ 2) * Real.exp (-(x_C ^ 2 / 2))) / (4 * Real.sqrt (3 * Real.pi * (k : ℝ))) := by
      unfold edgeworthCDF stdSkewness gaussianPDF
      rw [hfr]
      have hinv_σ : 1 / σ = 9 / Real.sqrt (6 * (k : ℝ)) := by
        dsimp only [σ]
        have hsq : (1 / Real.sqrt (2 * (k : ℝ) / 27)) ^ 2 = (9 / Real.sqrt (6 * (k : ℝ))) ^ 2 := by
          rw [div_pow, div_pow, one_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          field_simp [ne_of_gt hk_pos]; ring
        nlinarith only [hsq, show 0 < 1 / Real.sqrt (2 * (k : ℝ) / 27) by positivity,
          show 0 < 9 / Real.sqrt (6 * (k : ℝ)) by positivity]
      have hskew : -Real.sqrt (3 / 2) / (6 * Real.sqrt (k : ℝ)) = -1 / (2 * Real.sqrt (6 * (k : ℝ))) := by
        have hsq : (Real.sqrt (3 / 2) / (6 * Real.sqrt (k : ℝ))) ^ 2 = (1 / (2 * Real.sqrt (6 * (k : ℝ)))) ^ 2 := by
          rw [div_pow, div_pow, mul_pow, mul_pow, one_pow,
            Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 2), Real.sq_sqrt (le_of_lt hk_pos),
            Real.sq_sqrt (by positivity)]
          field_simp [ne_of_gt hk_pos]; ring
        have heq : Real.sqrt (3 / 2) / (6 * Real.sqrt (k : ℝ)) = 1 / (2 * Real.sqrt (6 * (k : ℝ))) := by
          nlinarith only [hsq, show 0 < Real.sqrt (3 / 2) / (6 * Real.sqrt (k : ℝ)) by positivity,
            show 0 < 1 / (2 * Real.sqrt (6 * (k : ℝ))) by positivity]
        rw [neg_div, neg_div, heq]
      have hprod : Real.sqrt (6 * (k : ℝ)) * Real.sqrt (2 * Real.pi) = 2 * Real.sqrt (3 * Real.pi * (k : ℝ)) := by
        rw [← Real.sqrt_mul (by positivity), show 6 * (k : ℝ) * (2 * Real.pi) = 4 * (3 * Real.pi * (k : ℝ)) by ring,
          Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      have hrt6k : Real.sqrt (6 * (k : ℝ)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
      have hrt2pi : Real.sqrt (2 * Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
      have hdiv_σ : (1 / 2 - (1 - 1 / (k : ℝ))) / σ = (-9 + 18 / (k : ℝ)) / (2 * Real.sqrt (6 * (k : ℝ))) := by
        rw [div_eq_mul_one_div, hinv_σ]; ring
      rw [hdiv_σ, hskew]
      calc gaussianCDF x_C - (gaussianCDF x_C +
            ((-9 + 18 / (k : ℝ)) / (2 * Real.sqrt (6 * (k : ℝ))) - -1 / (2 * Real.sqrt (6 * (k : ℝ))) * (x_C ^ 2 - 1)) *
              (1 / Real.sqrt (2 * Real.pi) * Real.exp (-(x_C ^ 2 / 2))))
          = ((10 - 18 / (k : ℝ) - x_C ^ 2) * Real.exp (-(x_C ^ 2 / 2))) /
              (2 * (Real.sqrt (6 * (k : ℝ)) * Real.sqrt (2 * Real.pi))) := by
              field_simp [hrt6k, hrt2pi]; ring
        _ = ((10 - 18 / (k : ℝ) - x_C ^ 2) * Real.exp (-(x_C ^ 2 / 2))) / (4 * Real.sqrt (3 * Real.pi * (k : ℝ))) := by
              rw [hprod]; ring
    have hE_lb : 5 / (2 * Real.sqrt (3 * Real.pi * (k : ℝ))) - 50 / (k : ℝ) ≤
        gaussianCDF x_C - edgeworthCDF μ σ stdSkewness k x_C := by
      rw [hE_eq]
      have hden_ge : (3 : ℝ) ≤ 4 * Real.sqrt (3 * Real.pi * (k : ℝ)) := by
        have : (1 : ℝ) ≤ Real.sqrt (3 * Real.pi * (k : ℝ)) := by
          calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
            _ ≤ Real.sqrt (3 * Real.pi * (k : ℝ)) := Real.sqrt_le_sqrt (by nlinarith only [Real.pi_gt_three, hk_pos, show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk1])
        linarith only [this]
      have hexp_ge : 1 - 7 / (k : ℝ) ≤ Real.exp (-(x_C ^ 2 / 2)) := by
        have h14 : 14 / (k : ℝ) / 2 = 7 / (k : ℝ) := by ring
        linarith only [Real.add_one_le_exp (-(x_C ^ 2 / 2)), hx_le, h14]
      have hnum_ge : 10 - 102 / (k : ℝ) ≤ (10 - 18 / (k : ℝ) - x_C ^ 2) * Real.exp (-(x_C ^ 2 / 2)) := by
        have h32 : 18 / (k : ℝ) + 14 / (k : ℝ) = 32 / (k : ℝ) := by ring
        have h1 : 10 - 32 / (k : ℝ) ≤ 10 - 18 / (k : ℝ) - x_C ^ 2 := by linarith only [hx_le, h32]
        have hdiff_le : (10 - (10 - 32 / (k : ℝ)) * Real.exp (-(x_C ^ 2 / 2))) ≤ 102 / (k : ℝ) := by
          have he1 : Real.exp (-(x_C ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [sq_nonneg x_C])
          have hmul1 : 10 * (1 - 7 / (k : ℝ)) ≤ 10 * Real.exp (-(x_C ^ 2 / 2)) := by linarith only [hexp_ge]
          have hmul2 : (32 / (k : ℝ)) * Real.exp (-(x_C ^ 2 / 2)) ≤ 32 / (k : ℝ) := by
            have := mul_le_mul_of_nonneg_left he1 (show (0 : ℝ) ≤ 32 / (k : ℝ) by positivity); linarith only [this]
          have h102 : 10 * (7 / (k : ℝ)) + 32 / (k : ℝ) = 102 / (k : ℝ) := by ring
          linarith only [hmul1, hmul2, h102]
        have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos (-(x_C ^ 2 / 2))))
        linarith only [hmul, hdiff_le]
      have hdiv := div_le_div_of_nonneg_right hnum_ge (show (0 : ℝ) ≤ 4 * Real.sqrt (3 * Real.pi * (k : ℝ)) by positivity)
      rw [sub_div] at hdiv
      have h52 : 10 / (4 * Real.sqrt (3 * Real.pi * (k : ℝ))) = 5 / (2 * Real.sqrt (3 * Real.pi * (k : ℝ))) := by ring
      have h102 : 102 / (k : ℝ) / (4 * Real.sqrt (3 * Real.pi * (k : ℝ))) ≤ 50 / (k : ℝ) := by
        calc 102 / (k : ℝ) / (4 * Real.sqrt (3 * Real.pi * (k : ℝ)))
            ≤ 102 / (k : ℝ) / 3 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hden_ge
          _ = 34 / (k : ℝ) := by ring
          _ ≤ 50 / (k : ℝ) := div_le_div_of_nonneg_right (by norm_num) (le_of_lt hk_pos)
      linarith only [hdiv, h52, h102]
    have hErr := (hE₃ k hk1).2 x_C
    set Fval := ∑ j ∈ (Finset.range (k + 1)).filter
      (fun j : ℕ => (j : ℝ) ≤ μ + x_C * σ), stdOddPMF k j
    set Eval := edgeworthCDF μ σ stdSkewness k x_C
    have htri := abs_sub_le (gaussianCDF x_C) Fval Eval
    rw [abs_sub_comm (gaussianCDF x_C) Fval] at htri
    have hle := le_abs_self (gaussianCDF x_C - Eval)
    have hC_ge : (C₃ + 50) / (k : ℝ) ≤ (C₁ + C₂ + C₃ + 50) / (k : ℝ) :=
      div_le_div_of_nonneg_right (by linarith only [hC₁, hC₂]) (le_of_lt hk_pos)
    have hsum : C₃ / (k : ℝ) + 50 / (k : ℝ) = (C₃ + 50) / (k : ℝ) := by ring
    linarith only [htri, hle, hE_lb, hErr, hC_ge, hsum]

end StirlingEdgeworthAndBerryEsseenCore

/-!
## Part 3 — Unconditional `4.82×`-Past-Terras Quantitative Berry–Esseen Across All 3 Maps

Lifting the sharp ideal Berry–Esseen theorems of Part 2 through the unconditional fixed-horizon
multi-block TV coupling (`tv_fixed_horizon_odd_Icc` / `tv_fixed_horizon_Icc`, `A = 2`), the
telescoping renewal CDF identities (`sum_comp_renewal_cdf_be`, `sum_std_renewal_cdf_be`), the
`2`-adic slice lifting lemma (`probIcc_approx_of_twoVal_slices`), and the minimum-orbit lower
bound (`probOddIcc_min_orbit_ge`), we establish unconditional quantitative Berry–Esseen theorems
with their exact sharp leading constants across ALL 3 Collatz maps (`T^k`, `S^k`, `C^k`) and BOTH
observables (odd-step / valuation counts AND log-height changes) on `[1, X]` up to `4.82×` past
the Terras barrier (`c < 2/log(4/3)`, `c < 1/log(4/3)`, `c < 3/log(4/3)`).
-/

section UnconditionalBerryEsseen482x

/-- `compOddCount k n ≤ k` for every `k, n : ℕ`. -/
private lemma compOddCount_le_be : ∀ k n : ℕ, compOddCount k n ≤ k
  | 0, _ => by simp [compOddCount]
  | k + 1, n => by
    simp only [compOddCount]
    have ih := compOddCount_le_be k (compStep n)
    split_ifs <;> omega

/-- `stdOddCount k n ≤ k` for every `k, n : ℕ`. -/
private lemma stdOddCount_le_be : ∀ k n : ℕ, stdOddCount k n ≤ k
  | 0, _ => by simp [stdOddCount]
  | k + 1, n => by
    simp only [stdOddCount]
    have ih := stdOddCount_le_be k (collatzStep n)
    split_ifs <;> omega

/-- `stripTwos (2^v * N) = N` for odd `N`. -/
private lemma twoVal_two_pow_mul_odd_be {N : ℕ} (hodd : Odd N) (v : ℕ) :
    twoVal (2 ^ v * N) = v := by
  induction v with
  | zero =>
    rw [pow_zero, one_mul]
    have hmod : N % 2 = 1 := Nat.odd_iff.mp hodd
    have hne : N ≠ 0 := by omega
    exact twoVal_odd hmod
  | succ v ih =>
    have hN0 : N ≠ 0 := by rcases hodd with ⟨m, rfl⟩; omega
    have hne : 2 ^ (v + 1) * N ≠ 0 := Nat.mul_ne_zero (by positivity) hN0
    have hev : (2 ^ (v + 1) * N) % 2 = 0 := by rw [pow_succ', mul_assoc]; omega
    rw [twoVal_even hne hev,
      show 2 ^ (v + 1) * N / 2 = 2 ^ v * N by
        rw [pow_succ', mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)],
      ih]

private lemma stripTwos_two_pow_mul_odd_be {N : ℕ} (hodd : Odd N) (v : ℕ) :
    stripTwos (2 ^ v * N) = N := by
  have htv := twoVal_two_pow_mul_odd_be hodd v
  have hmul := twoVal_mul_stripTwos (2 ^ v * N)
  rw [htv] at hmul
  exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos v) hmul

/-- Complement probability on `Finset.Icc 1 X`. -/
private lemma probIcc_compl_be {X : ℕ} (hX : 1 ≤ X) (P : ℕ → Prop) :
    probIcc X (fun n => ¬ P n) = 1 - probIcc X P := by
  unfold probIcc
  have hIcc : (Finset.Icc 1 X).card = X := by rw [Nat.card_Icc]; omega
  have hunion : (Finset.Icc 1 X).filter P ∪ (Finset.Icc 1 X).filter (fun n => ¬ P n) = Finset.Icc 1 X := by
    ext n; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint ((Finset.Icc 1 X).filter P) ((Finset.Icc 1 X).filter (fun n => ¬ P n)) := by
    rw [Finset.disjoint_left]; intro n h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hcard : ((Finset.Icc 1 X).filter P).card + ((Finset.Icc 1 X).filter (fun n => ¬ P n)).card = X := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hIcc]
  have hR : (((Finset.Icc 1 X).filter P).card : ℝ) +
      (((Finset.Icc 1 X).filter (fun n => ¬ P n)).card : ℝ) = (X : ℝ) := by exact_mod_cast hcard
  have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
  have hcast : (((Finset.Icc 1 X).filter (fun n => ¬ P n)).card : ℝ) =
      (X : ℝ) - (((Finset.Icc 1 X).filter P).card : ℝ) := by linarith only [hR]
  have hgoal : (((Finset.Icc 1 X).filter (fun n => ¬ P n)).card : ℝ) / (X : ℝ) =
      1 - (((Finset.Icc 1 X).filter P).card : ℝ) / (X : ℝ) := by
    rw [hcast, sub_div, div_self (ne_of_gt hXpos)]
  convert hgoal

/-- Union bound on `probIcc X`. -/
private lemma probIcc_or_le_be (X : ℕ) (P Q : ℕ → Prop) :
    probIcc X (fun n => P n ∨ Q n) ≤ probIcc X P + probIcc X Q := by
  unfold probIcc
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hsub : (Finset.Icc 1 X).filter (fun n => P n ∨ Q n) ⊆
      (Finset.Icc 1 X).filter P ∪ (Finset.Icc 1 X).filter Q := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hI, hPQ⟩
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases hPQ with hP | hQ
    · exact Or.inl ⟨hI, hP⟩
    · exact Or.inr ⟨hI, hQ⟩
  have hnat : ((Finset.Icc 1 X).filter (fun n => P n ∨ Q n)).card ≤
      ((Finset.Icc 1 X).filter P).card + ((Finset.Icc 1 X).filter Q).card :=
    le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hcast : (((Finset.Icc 1 X).filter (fun n => P n ∨ Q n)).card : ℝ) ≤
      (((Finset.Icc 1 X).filter P).card : ℝ) + (((Finset.Icc 1 X).filter Q).card : ℝ) := by
    exact_mod_cast hnat
  convert hcast

/-- Elementary inclusion bound: if `A n ∧ G n → B n` on `[1, X]`, then
`probIcc X A - probIcc X (¬ G) ≤ probIcc X B`. -/
private lemma probIcc_sub_bad_le_be {X : ℕ} (hX : 1 ≤ X) {A B G : ℕ → Prop}
    (himp : ∀ n ∈ Finset.Icc 1 X, A n → G n → B n) :
    probIcc X A - probIcc X (fun n => ¬ G n) ≤ probIcc X B := by
  have h1 : probIcc X A ≤ probIcc X (fun n => B n ∨ ¬ G n) :=
    probIcc_mono X fun n hn hA => by
      by_cases hG : G n
      · exact Or.inl (himp n hn hA hG)
      · exact Or.inr hG
  have h2 := probIcc_or_le_be X B (fun n => ¬ G n)
  have _ := hX
  linarith only [h1, h2]

/-- Elementary explicit growth lemma: for every `δ > 0` and `B ≥ 1`, there exists `X₀ ≥ 2` such
that for all `X ≥ X₀`, `(Real.log X + 3) ^ B ≤ X ^ δ / 64`. -/
private lemma exists_log_pow_le_rpow_be {δ : ℝ} (hδ : 0 < δ) (B : ℕ) (hB : 1 ≤ B) :
    ∃ X₀ : ℕ, 2 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      (Real.log (X : ℝ) + 3) ^ B ≤ (X : ℝ) ^ δ / 64 := by
  set α : ℝ := δ / (2 * (B : ℝ))
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hα_pos : 0 < α := by positivity
  set C : ℝ := 64 * (1 / α + 3) ^ B
  have hC_pos : 0 < C := by positivity
  set X₀ : ℕ := max 2 (Nat.ceil (C ^ (2 / δ)) + 1)
  refine ⟨X₀, le_max_left _ _, fun X hX => ?_⟩
  have hX2 : 2 ≤ X := le_trans (le_max_left _ _) hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hlog_le : Real.log (X : ℝ) ≤ (X : ℝ) ^ α / α := by
    have h1 : Real.log ((X : ℝ) ^ α) ≤ (X : ℝ) ^ α - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_pos α)
    rw [Real.log_rpow hX_pos] at h1
    rw [le_div_iff₀ hα_pos]
    linarith only [h1]
  have hXα_ge1 : 1 ≤ (X : ℝ) ^ α := Real.one_le_rpow hX1 (le_of_lt hα_pos)
  have hbase : Real.log (X : ℝ) + 3 ≤ (1 / α + 3) * (X : ℝ) ^ α := by
    have : (X : ℝ) ^ α / α = (1 / α) * (X : ℝ) ^ α := by ring
    nlinarith only [hlog_le, hXα_ge1, this]
  have hpow : (Real.log (X : ℝ) + 3) ^ B ≤ (1 / α + 3) ^ B * (X : ℝ) ^ (δ / 2) := by
    have h1 := pow_le_pow_left₀ (by have := Real.log_nonneg hX1; linarith only [this]) hbase B
    rw [mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ α) B, ← Real.rpow_mul (le_of_lt hX_pos)] at h1
    have hαB : α * (B : ℝ) = δ / 2 := by dsimp only [α]; field_simp [ne_of_gt hB_pos]
    rwa [hαB] at h1
  have hC_le : C ≤ (X : ℝ) ^ (δ / 2) := by
    have hX_ge_C : C ^ (2 / δ) ≤ (X : ℝ) := by
      have h1 : Nat.ceil (C ^ (2 / δ)) ≤ X := le_trans (by omega) (le_trans (le_max_right _ _) hX)
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have hrp := Real.rpow_le_rpow (by positivity) hX_ge_C (show 0 ≤ δ / 2 by positivity)
    rw [← Real.rpow_mul (le_of_lt hC_pos), show (2 / δ) * (δ / 2) = 1 by field_simp [ne_of_gt hδ],
      Real.rpow_one] at hrp
    exact hrp
  have hsplit : (X : ℝ) ^ δ = (X : ℝ) ^ (δ / 2) * (X : ℝ) ^ (δ / 2) := by
    rw [← Real.rpow_add hX_pos]; ring_nf
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 64), hsplit]
  have hprod : 64 * ((1 / α + 3) ^ B * (X : ℝ) ^ (δ / 2)) = C * (X : ℝ) ^ (δ / 2) := by
    dsimp only [C]; ring
  nlinarith only [hpow, hC_le, hprod, Real.rpow_pos_of_pos hX_pos (δ / 2)]

/-- Geometric sum `∑ v ∈ range K, 1 / 2^(v + 1) = 1 - 1 / 2^K`. -/
private lemma sum_inv_two_pow_succ_be (K : ℕ) :
    ∑ v ∈ Finset.range K, (1 : ℝ) / (2 : ℝ) ^ (v + 1) = 1 - 1 / (2 : ℝ) ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, pow_succ (2 : ℝ) K]
    ring

/-- Exponential-to-inverse-square decay `exp(-(γ * x)) ≤ (2 / γ^2) * x^(-2)` for `γ, x > 0`. -/
private lemma exp_neg_mul_le_rpow_neg_two_be {γ x : ℝ} (hγ : 0 < γ) (hx : 0 < x) :
    Real.exp (-(γ * x)) ≤ (2 / γ ^ 2) * x ^ (-(2 : ℝ)) := by
  have h2 := pow_mul_exp_neg_le_factorial_be (show (0 : ℝ) ≤ γ * x by positivity) 2
  norm_num [Nat.factorial] at h2
  have hpow : x ^ (-(2 : ℝ)) = (x ^ 2)⁻¹ := by
    rw [Real.rpow_neg (le_of_lt hx), Real.rpow_two]
  rw [hpow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hx 2), le_div_iff₀ (sq_pos_of_pos hγ)]
  have heq : Real.exp (-(γ * x)) * x ^ 2 * γ ^ 2 = (γ * x) ^ 2 * Real.exp (-(γ * x)) := by ring
  linarith only [h2, heq]

/-- Explicit `2`-adic slice truncation parameters for `A = 2` and `0 < c_lo < c_hi`. -/
private lemma exists_twoVal_slice_params_be {c_lo c_hi : ℝ}
    (hc0 : 0 < c_lo) (hclt : c_lo < c_hi) :
    ∃ X₀ : ℕ, 2 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      ∃ K : ℕ,
        1 / (2 : ℝ) ^ K ≤ (Real.log (X : ℝ)) ^ (-(2 : ℝ)) ∧
        (K : ℝ) / (X : ℝ) ≤ (Real.log (X : ℝ)) ^ (-(2 : ℝ)) ∧
        ∀ v < K, 2 ≤ X / 2 ^ v ∧
          (c_lo / c_hi) * Real.log (X : ℝ) ≤ Real.log ((X / 2 ^ v : ℕ) : ℝ) ∧
          (Real.log ((X / 2 ^ v : ℕ) : ℝ)) ^ (-(2 : ℝ)) ≤
            (c_hi / c_lo) ^ 2 * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
  have hchi_pos : 0 < c_hi := lt_trans hc0 hclt
  set δ : ℝ := 1 - c_lo / c_hi
  have hδ_pos : 0 < δ := by dsimp only [δ]; rw [sub_pos, div_lt_one hchi_pos]; exact hclt
  have hδ_lt1 : δ < 1 := by dsimp only [δ]; have : 0 < c_lo / c_hi := div_pos hc0 hchi_pos; linarith only [this]
  obtain ⟨X₀_pow, _, hpow_bd⟩ := exists_log_pow_le_rpow_be (δ := δ / 2) (by positivity) 2 (by norm_num)
  obtain ⟨X₀_3, _, hpow_bd3⟩ := exists_log_pow_le_rpow_be (δ := 1 / 2) (by norm_num) 3 (by norm_num)
  set X₀ : ℕ := max (max X₀_pow X₀_3) (max 16 (Nat.ceil ((2 : ℝ) ^ 10) ^ (Nat.ceil (2 / δ) + 1) + 1))
  refine ⟨X₀, le_trans (by omega) (le_max_right _ _), fun X hX => ?_⟩
  have hX2 : 2 ≤ X := le_trans (by omega) (le_trans (le_max_right _ _) hX)
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  set L : ℕ := Nat.ceil (Real.log (X : ℝ)) + 2
  set K : ℕ := 2 * (Nat.log 2 L + 1) + 2
  refine ⟨K, ?_, ?_, ?_⟩
  · have hlt : L < 2 ^ (Nat.log 2 L + 1) := Nat.lt_pow_succ_log_self (by norm_num) L
    have hlog_le_L : Real.log (X : ℝ) ≤ (L : ℝ) := by
      dsimp only [L]; push_cast; linarith only [Nat.le_ceil (Real.log (X : ℝ))]
    have h2K_ge : (Real.log (X : ℝ)) ^ 2 ≤ (2 : ℝ) ^ K := by
      have h1 : (Real.log (X : ℝ)) ^ 2 ≤ ((2 ^ (Nat.log 2 L + 1) : ℕ) : ℝ) ^ 2 :=
        pow_le_pow_left₀ (le_of_lt hlogX_pos) (le_trans hlog_le_L (by exact_mod_cast le_of_lt hlt)) 2
      have h2 : ((2 ^ (Nat.log 2 L + 1) : ℕ) : ℝ) ^ 2 = (2 : ℝ) ^ (2 * (Nat.log 2 L + 1)) := by
        push_cast; rw [← pow_mul, mul_comm]
      rw [h2] at h1
      exact le_trans h1 (pow_le_pow_right₀ (by norm_num) (by dsimp only [K]; omega))
    rw [Real.rpow_neg (le_of_lt hlogX_pos), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, one_div]
    exact inv_anti₀ (pow_pos hlogX_pos 2) h2K_ge
  · have hX3_ge : X₀_3 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
    have hbd3 := hpow_bd3 X hX3_ge
    have hK_lin : (K : ℝ) ≤ 4 * (Real.log (X : ℝ) + 3) := by
      have hLne : L ≠ 0 := by dsimp only [L]; omega
      have hlogL : Nat.log 2 L + 1 ≤ L := by have := Nat.log_lt_self 2 hLne; omega
      have hnat : K ≤ 4 * L := by dsimp only [K]; omega
      have hR : (K : ℝ) ≤ 4 * (L : ℝ) := by exact_mod_cast hnat
      have hL_le : (L : ℝ) ≤ Real.log (X : ℝ) + 3 := by
        dsimp only [L]; push_cast; linarith only [Nat.ceil_lt_add_one (le_of_lt hlogX_pos)]
      linarith only [hR, hL_le]
    have h4_le : (4 : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
      have h16 : (16 : ℝ) ≤ (X : ℝ) := by
        exact_mod_cast le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hX)
      have hsq : (4 : ℝ) ^ 2 ≤ ((X : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast ((X : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (le_of_lt hX_pos)]
        have hexp : (1 / 2 : ℝ) * (2 : ℕ) = 1 := by norm_num
        rw [hexp, Real.rpow_one]; linarith only [h16]
      nlinarith only [hsq, Real.rpow_nonneg (le_of_lt hX_pos) (1 / 2 : ℝ)]
    have hK_prod : (K : ℝ) * (Real.log (X : ℝ)) ^ 2 ≤ (X : ℝ) := by
      calc (K : ℝ) * (Real.log (X : ℝ)) ^ 2
          ≤ (4 * (Real.log (X : ℝ) + 3)) * (Real.log (X : ℝ) + 3) ^ 2 :=
            mul_le_mul hK_lin (pow_le_pow_left₀ (le_of_lt hlogX_pos) (by linarith only [hlogX_pos]) 2) (by positivity) (by positivity)
        _ = 4 * (Real.log (X : ℝ) + 3) ^ 3 := by ring
        _ ≤ (X : ℝ) ^ (1 / 2 : ℝ) * ((X : ℝ) ^ (1 / 2 : ℝ) / 64) :=
            mul_le_mul h4_le hbd3 (by positivity) (by positivity)
        _ = (X : ℝ) / 64 := by rw [mul_div_assoc', ← Real.rpow_add hX_pos]; norm_num
        _ ≤ (X : ℝ) := by linarith only [hX_pos]
    rw [Real.rpow_neg (le_of_lt hlogX_pos), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, ← one_div, div_le_div_iff₀ hX_pos (pow_pos hlogX_pos 2), one_mul]
    exact hK_prod
  · have h2K_le : (2 : ℝ) ^ K ≤ 16 * (Real.log (X : ℝ) + 3) ^ 2 := by
      have hle : 2 ^ Nat.log 2 L ≤ L := Nat.pow_log_le_self 2 (by dsimp only [L]; omega)
      have hL_le : (L : ℝ) ≤ Real.log (X : ℝ) + 3 := by
        dsimp only [L]; push_cast; linarith only [Nat.ceil_lt_add_one (le_of_lt hlogX_pos)]
      have hstep : (2 : ℝ) ^ (Nat.log 2 L + 1) ≤ 2 * (Real.log (X : ℝ) + 3) := by
        rw [pow_succ']
        have : ((2 ^ Nat.log 2 L : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hle
        push_cast at this; linarith only [this, hL_le]
      have hpow2 := pow_le_pow_left₀ (by positivity) hstep 2
      rw [mul_pow, ← pow_mul, mul_comm (Nat.log 2 L + 1) 2] at hpow2
      dsimp only [K]; rw [pow_add]; norm_num; linarith only [hpow2]
    have h2K_rpow : (2 : ℝ) ^ K ≤ (X : ℝ) ^ δ / 2 := by
      have hX_pow : X₀_pow ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
      have hbd := hpow_bd X hX_pow
      have h1024 : (2 : ℝ) ^ 10 ≤ (X : ℝ) ^ (δ / 2) := by
        have hX_ge : (Nat.ceil ((2 : ℝ) ^ 10) : ℝ) ^ (Nat.ceil (2 / δ) + 1) ≤ (X : ℝ) := by
          have hnat : Nat.ceil ((2 : ℝ) ^ 10) ^ (Nat.ceil (2 / δ) + 1) ≤ X :=
            le_trans (by omega) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hX))
          exact_mod_cast hnat
        have hbase_ge : (2 : ℝ) ^ 10 ≤ (Nat.ceil ((2 : ℝ) ^ 10) : ℝ) := Nat.le_ceil _
        have h1 : ((2 : ℝ) ^ 10) ^ (2 / δ) ≤ ((2 : ℝ) ^ 10) ^ ((Nat.ceil (2 / δ) + 1 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith only [Nat.le_ceil (2 / δ)])
        have h2 : ((2 : ℝ) ^ 10) ^ ((Nat.ceil (2 / δ) + 1 : ℕ) : ℝ) ≤
            (Nat.ceil ((2 : ℝ) ^ 10) : ℝ) ^ (Nat.ceil (2 / δ) + 1) := by
          rw [Real.rpow_natCast]; exact pow_le_pow_left₀ (by positivity) hbase_ge _
        have hrp := Real.rpow_le_rpow (by positivity) (le_trans (le_trans h1 h2) hX_ge)
          (show 0 ≤ δ / 2 by positivity)
        rw [← Real.rpow_mul (by positivity),
          show (2 / δ) * (δ / 2) = 1 by field_simp [ne_of_gt hδ_pos], Real.rpow_one] at hrp
        exact hrp
      have hsplit : (X : ℝ) ^ δ = (X : ℝ) ^ (δ / 2) * (X : ℝ) ^ (δ / 2) := by
        rw [← Real.rpow_add hX_pos]; ring_nf
      calc (2 : ℝ) ^ K ≤ 16 * (Real.log (X : ℝ) + 3) ^ 2 := h2K_le
        _ ≤ (X : ℝ) ^ (δ / 2) * ((X : ℝ) ^ (δ / 2) / 64) :=
            mul_le_mul (by linarith only [h1024]) hbd (by positivity) (by positivity)
        _ = (X : ℝ) ^ δ / 64 := by rw [hsplit]; ring
        _ ≤ (X : ℝ) ^ δ / 2 := by linarith only [Real.rpow_pos_of_pos hX_pos δ]
    intro v hv
    have h2v_le : (2 : ℝ) ^ v ≤ (2 : ℝ) ^ K / 2 := by
      have h1 : (2 : ℝ) ^ (v + 1) ≤ (2 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [pow_succ] at h1; linarith only [h1]
    have hfloor : (X : ℝ) / (2 : ℝ) ^ v - 1 ≤ ((X / 2 ^ v : ℕ) : ℝ) := by
      have hnat : X < 2 ^ v * (X / 2 ^ v) + 2 ^ v := by
        have := Nat.div_add_mod X (2 ^ v); have := Nat.mod_lt X (Nat.two_pow_pos v); omega
      have hR : (X : ℝ) < (2 : ℝ) ^ v * ((X / 2 ^ v : ℕ) : ℝ) + (2 : ℝ) ^ v := by exact_mod_cast hnat
      rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]; linarith only [hR]
    have hdiv_ge : (X : ℝ) ^ (c_lo / c_hi) ≤ ((X / 2 ^ v : ℕ) : ℝ) := by
      have hquot : 4 * (X : ℝ) ^ (c_lo / c_hi) ≤ (X : ℝ) / (2 : ℝ) ^ v := by
        rw [le_div_iff₀ (by positivity)]
        have hprod : (X : ℝ) ^ (c_lo / c_hi) * (X : ℝ) ^ δ = (X : ℝ) := by
          rw [← Real.rpow_add hX_pos]; dsimp only [δ]; ring_nf; exact Real.rpow_one _
        calc 4 * (X : ℝ) ^ (c_lo / c_hi) * (2 : ℝ) ^ v
            ≤ 4 * (X : ℝ) ^ (c_lo / c_hi) * ((X : ℝ) ^ δ / 4) :=
              mul_le_mul_of_nonneg_left (by linarith only [h2v_le, h2K_rpow]) (by positivity)
          _ = (X : ℝ) := by linarith only [hprod]
      have h1 : (1 : ℝ) ≤ (X : ℝ) ^ (c_lo / c_hi) :=
        Real.one_le_rpow (by exact_mod_cast (show 1 ≤ X by omega)) (by positivity)
      linarith only [hfloor, hquot, h1]
    have hXv2 : 2 ≤ X / 2 ^ v := by
      have h16 : (16 : ℝ) ≤ (X : ℝ) := by
        exact_mod_cast le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hX)
      have hXδ_le : (X : ℝ) ^ δ ≤ (X : ℝ) := by
        calc (X : ℝ) ^ δ ≤ (X : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith only [h16]) (le_of_lt hδ_lt1)
          _ = (X : ℝ) := Real.rpow_one _
      have h4 : (4 : ℝ) ≤ (X : ℝ) / (2 : ℝ) ^ v := by
        rw [le_div_iff₀ (by positivity)]; linarith only [h2v_le, h2K_rpow, hXδ_le]
      have h2R : (2 : ℝ) ≤ ((X / 2 ^ v : ℕ) : ℝ) := by linarith only [hfloor, h4]
      exact_mod_cast h2R
    have hlog_ge : (c_lo / c_hi) * Real.log (X : ℝ) ≤ Real.log ((X / 2 ^ v : ℕ) : ℝ) := by
      have h1 := Real.log_le_log (Real.rpow_pos_of_pos hX_pos (c_lo / c_hi)) hdiv_ge
      rwa [Real.log_rpow hX_pos] at h1
    refine ⟨hXv2, hlog_ge, ?_⟩
    have hlogXv_pos : 0 < Real.log ((X / 2 ^ v : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < X / 2 ^ v by omega))
    have hrp := Real.rpow_le_rpow_of_nonpos (by positivity) hlog_ge (by norm_num : -(2 : ℝ) ≤ 0)
    rw [Real.mul_rpow (by positivity) (le_of_lt hlogX_pos)] at hrp
    have hcoeff : (c_lo / c_hi) ^ (-(2 : ℝ)) = (c_hi / c_lo) ^ 2 := by
      rw [Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, ← inv_pow, inv_div]
    rwa [hcoeff] at hrp

/-- **Telescoping Renewal CDF Identity for Compressed `T^k`**:
`1 - ∑_{v < k} 2^{-(v+1)} * syrSumLaw m {v + S < k} = compOddCDF k m` for all `k ≥ 1`, `m : ℕ`. -/
private lemma sum_comp_renewal_cdf_be {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    1 - ∑ v ∈ Finset.range k, (1 / (2 : ℝ) ^ (v + 1)) * syrSumLaw m (fun S => v + S < k) =
      compOddCDF k m := by
  induction m with
  | zero =>
    have hterm : ∀ v ∈ Finset.range k,
        (1 / (2 : ℝ) ^ (v + 1)) * syrSumLaw 0 (fun S => v + S < k) = 1 / (2 : ℝ) ^ (v + 1) := by
      intro v hv
      have hvk : v < k := Finset.mem_range.mp hv
      rw [syrSumLaw_zero]
      simp [hvk]
    rw [Finset.sum_congr rfl hterm, sum_inv_two_pow_succ_be]
    unfold compOddCDF compOddPMF
    rw [Finset.sum_range_one, Nat.choose_zero_right, Nat.cast_one]
    ring
  | succ m ih =>
    have hstep := sum_comp_renewal_eq_binom hk (show 1 ≤ m + 1 by omega)
    simp only [Nat.add_sub_cancel] at hstep
    have hsplit : ∑ v ∈ Finset.range k, (1 / (2 : ℝ) ^ (v + 1)) *
          (syrSumLaw m (fun S => v + S < k) - syrSumLaw (m + 1) (fun S => v + S < k)) =
        (∑ v ∈ Finset.range k, (1 / (2 : ℝ) ^ (v + 1)) * syrSumLaw m (fun S => v + S < k)) -
        (∑ v ∈ Finset.range k, (1 / (2 : ℝ) ^ (v + 1)) * syrSumLaw (m + 1) (fun S => v + S < k)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => by ring
    rw [hsplit] at hstep
    unfold compOddCDF at ih ⊢
    rw [Finset.sum_range_succ]
    have hpmf : ((Nat.choose k (m + 1) : ℕ) : ℝ) / (2 : ℝ) ^ k = compOddPMF k (m + 1) := rfl
    rw [hpmf] at hstep
    linarith only [ih, hstep]

/-- **Telescoping Renewal CDF Identity for Standard `C^k`**:
`1 - ∑_{v < k} 2^{-(v+1)} * syrSumLaw m {v + m + S < k} = stdOddCDF k m` for all `k ≥ 1`, `m : ℕ`. -/
private lemma sum_std_renewal_cdf_be {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    1 - ∑ v ∈ Finset.range k, (1 / (2 : ℝ) ^ (v + 1)) * syrSumLaw m (fun S => v + m + S < k) =
      stdOddCDF k m := by
  induction m with
  | zero =>
    have hterm : ∀ v ∈ Finset.range k,
        (1 / (2 : ℝ) ^ (v + 1)) * syrSumLaw 0 (fun S => v + 0 + S < k) = 1 / (2 : ℝ) ^ (v + 1) := by
      intro v hv
      have hvk : v < k := Finset.mem_range.mp hv
      rw [syrSumLaw_zero]
      simp [hvk]
    rw [Finset.sum_congr rfl hterm, sum_inv_two_pow_succ_be]
    unfold stdOddCDF stdOddPMF
    rw [Finset.sum_range_one]
    simp [Nat.zero_le k]
  | succ m ih =>
    have hstep := sum_std_renewal_eq_stdOddPMF hk (show 1 ≤ m + 1 by omega)
    simp only [Nat.add_sub_cancel] at hstep
    have hsplit : ∑ v ∈ Finset.range k, (1 / (2 : ℝ) ^ (v + 1)) *
          (syrSumLaw m (fun S => v + m + S < k) - syrSumLaw (m + 1) (fun S => v + (m + 1) + S < k)) =
        (∑ v ∈ Finset.range k, (1 / (2 : ℝ) ^ (v + 1)) * syrSumLaw m (fun S => v + m + S < k)) -
        (∑ v ∈ Finset.range k, (1 / (2 : ℝ) ^ (v + 1)) * syrSumLaw (m + 1) (fun S => v + (m + 1) + S < k)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => by ring
    rw [hsplit] at hstep
    unfold stdOddCDF at ih ⊢
    rw [Finset.sum_range_succ]
    linarith only [ih, hstep]

/-- Slice truncation bound for `(1 - r v) / 2^(v+1)` when `r v ∈ [0, 1]` and `r v = 0` for `v ≥ k`. -/
private lemma sum_slice_trunc_one_diff_be {k K : ℕ} {r : ℕ → ℝ}
    (hr0 : ∀ v, 0 ≤ r v) (hr1 : ∀ v, r v ≤ 1) (hzero : ∀ v, k ≤ v → r v = 0) :
    |∑ v ∈ Finset.range K, (1 - r v) / (2 : ℝ) ^ (v + 1) -
      (1 - ∑ v ∈ Finset.range k, (1 / (2 : ℝ) ^ (v + 1)) * r v)| ≤ 2 / (2 : ℝ) ^ K := by
  have h1 : ∑ v ∈ Finset.range K, (1 - r v) / (2 : ℝ) ^ (v + 1) =
      (1 - 1 / (2 : ℝ) ^ K) - ∑ v ∈ Finset.range K, (1 / (2 : ℝ) ^ (v + 1)) * r v := by
    rw [← sum_inv_two_pow_succ_be K, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => by ring
  rw [h1]
  have htail : |∑ v ∈ Finset.range k, (1 / (2 : ℝ) ^ (v + 1)) * r v -
      ∑ v ∈ Finset.range K, (1 / (2 : ℝ) ^ (v + 1)) * r v| ≤ 1 / (2 : ℝ) ^ K := by
    by_cases hKk : K ≤ k
    · have hsplit : Finset.range k = Finset.range K ∪ (Finset.range k).filter (fun v => K ≤ v) := by
        ext v; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_filter]; omega
      have hdisj : Disjoint (Finset.range K) ((Finset.range k).filter (fun v => K ≤ v)) := by
        rw [Finset.disjoint_left]; intro v hv1 hv2
        have := Finset.mem_range.mp hv1; have := (Finset.mem_filter.mp hv2).2; omega
      have hsub : ∑ v ∈ Finset.range k, (1 / (2 : ℝ) ^ (v + 1)) * r v -
          ∑ v ∈ Finset.range K, (1 / (2 : ℝ) ^ (v + 1)) * r v =
          ∑ v ∈ (Finset.range k).filter (fun v => K ≤ v), (1 / (2 : ℝ) ^ (v + 1)) * r v := by
        conv_lhs => rw [hsplit, Finset.sum_union hdisj]
        ring
      rw [hsub, abs_of_nonneg (Finset.sum_nonneg fun v _ => mul_nonneg (by positivity) (hr0 v))]
      calc ∑ v ∈ (Finset.range k).filter (fun v => K ≤ v), (1 / (2 : ℝ) ^ (v + 1)) * r v
          ≤ ∑ v ∈ (Finset.range k).filter (fun v => K ≤ v), (1 : ℝ) / (2 : ℝ) ^ (v + 1) :=
            Finset.sum_le_sum fun v _ => by
              have := mul_le_mul_of_nonneg_left (hr1 v) (show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (v + 1) by positivity)
              linarith only [this]
        _ = ∑ v ∈ Finset.range k, (1 : ℝ) / (2 : ℝ) ^ (v + 1) -
            ∑ v ∈ Finset.range K, (1 : ℝ) / (2 : ℝ) ^ (v + 1) := by
            conv_rhs => rw [hsplit, Finset.sum_union hdisj]
            ring
        _ = 1 / (2 : ℝ) ^ K - 1 / (2 : ℝ) ^ k := by
            rw [sum_inv_two_pow_succ_be, sum_inv_two_pow_succ_be]; ring
        _ ≤ 1 / (2 : ℝ) ^ K := by linarith only [show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ k by positivity]
    · have hsplit : Finset.range K = Finset.range k ∪ (Finset.range K).filter (fun v => k ≤ v) := by
        ext v; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_filter]; omega
      have hdisj : Disjoint (Finset.range k) ((Finset.range K).filter (fun v => k ≤ v)) := by
        rw [Finset.disjoint_left]; intro v hv1 hv2
        have := Finset.mem_range.mp hv1; have := (Finset.mem_filter.mp hv2).2; omega
      have heq : ∑ v ∈ Finset.range K, (1 / (2 : ℝ) ^ (v + 1)) * r v =
          ∑ v ∈ Finset.range k, (1 / (2 : ℝ) ^ (v + 1)) * r v := by
        rw [hsplit, Finset.sum_union hdisj]
        have hz : ∑ v ∈ (Finset.range K).filter (fun v => k ≤ v), (1 / (2 : ℝ) ^ (v + 1)) * r v = 0 :=
          Finset.sum_eq_zero fun v hv => by rw [hzero v (Finset.mem_filter.mp hv).2, mul_zero]
        rw [hz, add_zero]
      rw [heq, sub_self, abs_zero]; positivity
  have hrw : (1 - 1 / (2 : ℝ) ^ K) - ∑ v ∈ Finset.range K, (1 / (2 : ℝ) ^ (v + 1)) * r v -
      (1 - ∑ v ∈ Finset.range k, (1 / (2 : ℝ) ^ (v + 1)) * r v) =
      (∑ v ∈ Finset.range k, (1 / (2 : ℝ) ^ (v + 1)) * r v -
        ∑ v ∈ Finset.range K, (1 / (2 : ℝ) ^ (v + 1)) * r v) + -(1 / (2 : ℝ) ^ K) := by ring
  rw [hrw]
  have htri := abs_add_le
    (∑ v ∈ Finset.range k, (1 / (2 : ℝ) ^ (v + 1)) * r v -
      ∑ v ∈ Finset.range K, (1 / (2 : ℝ) ^ (v + 1)) * r v)
    (-(1 / (2 : ℝ) ^ K))
  rw [abs_neg, abs_of_pos (show (0 : ℝ) < 1 / (2 : ℝ) ^ K by positivity)] at htri
  have h2 : 1 / (2 : ℝ) ^ K + 1 / (2 : ℝ) ^ K = 2 / (2 : ℝ) ^ K := by ring
  linarith only [htri, htail, h2]

/-- `compOddCDF` equals the filtered PMF sum over `Finset.range (k + 1)`. -/
private lemma compOddCDF_eq_filter_be {k : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    ∑ j ∈ (Finset.range (k + 1)).filter (fun j : ℕ => (j : ℝ) ≤ t), compOddPMF k j =
      compOddCDF k ⌊t⌋₊ := by
  unfold compOddCDF
  by_cases hmk : ⌊t⌋₊ ≤ k
  · have hfilt : (Finset.range (k + 1)).filter (fun j : ℕ => (j : ℝ) ≤ t) = Finset.range (⌊t⌋₊ + 1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨_, hj⟩
        have : j ≤ ⌊t⌋₊ := Nat.le_floor hj
        omega
      · intro hj
        refine ⟨by omega, le_trans (by exact_mod_cast (show j ≤ ⌊t⌋₊ by omega)) (Nat.floor_le ht)⟩
    rw [hfilt]
  · have hklt : k < ⌊t⌋₊ := by omega
    have hfilt : (Finset.range (k + 1)).filter (fun j : ℕ => (j : ℝ) ≤ t) = Finset.range (k + 1) := by
      rw [Finset.filter_eq_self]
      intro j hj
      have hjk : j ≤ k := by rw [Finset.mem_range] at hj; omega
      exact le_trans (by exact_mod_cast (show j ≤ ⌊t⌋₊ by omega)) (Nat.floor_le ht)
    rw [hfilt]
    have hsplit : Finset.range (⌊t⌋₊ + 1) =
        Finset.range (k + 1) ∪ (Finset.range (⌊t⌋₊ + 1)).filter (fun j => k < j) := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_filter]; omega
    have hdisj : Disjoint (Finset.range (k + 1)) ((Finset.range (⌊t⌋₊ + 1)).filter (fun j => k < j)) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      have := Finset.mem_range.mp hj1; have := (Finset.mem_filter.mp hj2).2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hz : ∑ j ∈ (Finset.range (⌊t⌋₊ + 1)).filter (fun j => k < j), compOddPMF k j = 0 :=
      Finset.sum_eq_zero fun j hj => by
        unfold compOddPMF
        rw [Nat.choose_eq_zero_of_lt (Finset.mem_filter.mp hj).2, Nat.cast_zero, zero_div]
    rw [hz, add_zero]

/-- `stdOddCDF` equals the filtered PMF sum over `Finset.range (k + 1)`. -/
private lemma stdOddCDF_eq_filter_be {k : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    ∑ j ∈ (Finset.range (k + 1)).filter (fun j : ℕ => (j : ℝ) ≤ t), stdOddPMF k j =
      stdOddCDF k ⌊t⌋₊ := by
  unfold stdOddCDF
  by_cases hmk : ⌊t⌋₊ ≤ k
  · have hfilt : (Finset.range (k + 1)).filter (fun j : ℕ => (j : ℝ) ≤ t) = Finset.range (⌊t⌋₊ + 1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨_, hj⟩
        have : j ≤ ⌊t⌋₊ := Nat.le_floor hj
        omega
      · intro hj
        refine ⟨by omega, le_trans (by exact_mod_cast (show j ≤ ⌊t⌋₊ by omega)) (Nat.floor_le ht)⟩
    rw [hfilt]
  · have hklt : k < ⌊t⌋₊ := by omega
    have hfilt : (Finset.range (k + 1)).filter (fun j : ℕ => (j : ℝ) ≤ t) = Finset.range (k + 1) := by
      rw [Finset.filter_eq_self]
      intro j hj
      have hjk : j ≤ k := by rw [Finset.mem_range] at hj; omega
      exact le_trans (by exact_mod_cast (show j ≤ ⌊t⌋₊ by omega)) (Nat.floor_le ht)
    rw [hfilt]
    have hsplit : Finset.range (⌊t⌋₊ + 1) =
        Finset.range (k + 1) ∪ (Finset.range (⌊t⌋₊ + 1)).filter (fun j => k < j) := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_filter]; omega
    have hdisj : Disjoint (Finset.range (k + 1)) ((Finset.range (⌊t⌋₊ + 1)).filter (fun j => k < j)) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      have := Finset.mem_range.mp hj1; have := (Finset.mem_filter.mp hj2).2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hz : ∑ j ∈ (Finset.range (⌊t⌋₊ + 1)).filter (fun j => k < j), stdOddPMF k j = 0 :=
      Finset.sum_eq_zero fun j hj => by
        unfold stdOddPMF
        have hgt : ¬ (j ≤ k) := by have := (Finset.mem_filter.mp hj).2; omega
        simp [hgt]
    rw [hz, add_zero]

/-- Strict-to-nonstrict discrete threshold conversion on `ℕ`: for any `y : ℝ` and `ε > 0`, there is
`δ ∈ (0, ε]` such that `∀ N : ℕ, (N : ℝ) < y ↔ (N : ℝ) ≤ y - δ`. -/
private lemma nat_lt_iff_le_sub_eps_be (y : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∀ N : ℕ, (N : ℝ) < y ↔ (N : ℝ) ≤ y - δ := by
  by_cases hy0 : y ≤ 0
  · refine ⟨ε, hε, le_rfl, fun N => ?_⟩
    have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    constructor <;> intro h <;> linarith only [h, hy0, hN, hε]
  · push Not at hy0
    set θ : ℝ := Int.fract y
    by_cases hθ0 : θ = 0
    · refine ⟨min ε (1 / 2), lt_min hε (by norm_num), min_le_left _ _, fun N => ?_⟩
      have hmin_pos : 0 < min ε (1 / 2) := lt_min hε (by norm_num)
      have hmin_le : min ε (1 / 2) ≤ 1 / 2 := min_le_right _ _
      have hy_int : y = (⌊y⌋ : ℝ) := by
        have hfr : Int.fract y = y - (⌊y⌋ : ℝ) := rfl
        linarith only [hθ0, hfr]
      constructor
      · intro hlt
        have hltZ : (N : ℤ) < ⌊y⌋ := by
          have : ((N : ℤ) : ℝ) < (⌊y⌋ : ℝ) := by rw [Int.cast_natCast, ← hy_int]; exact hlt
          exact_mod_cast this
        have hleZ : ((N : ℤ) : ℝ) ≤ (⌊y⌋ : ℝ) - 1 := by
          have : (N : ℤ) + 1 ≤ ⌊y⌋ := by omega
          have hR : ((N : ℤ) : ℝ) + 1 ≤ (⌊y⌋ : ℝ) := by exact_mod_cast this
          linarith only [hR]
        rw [Int.cast_natCast] at hleZ
        linarith only [hleZ, hy_int, hmin_le]
      · intro hle
        linarith only [hle, hmin_pos]
    · have hθ_pos : 0 < θ := lt_of_le_of_ne (Int.fract_nonneg y) (Ne.symm hθ0)
      refine ⟨min ε (θ / 2), lt_min hε (by positivity), min_le_left _ _, fun N => ?_⟩
      have hmin_pos : 0 < min ε (θ / 2) := lt_min hε (by positivity)
      have hmin_le : min ε (θ / 2) ≤ θ / 2 := min_le_right _ _
      have hy_eq : y = (⌊y⌋ : ℝ) + θ := by
        have hfr : Int.fract y = y - (⌊y⌋ : ℝ) := rfl
        linarith only [hfr]
      constructor
      · intro hlt
        have hlt1 : (N : ℝ) < (⌊y⌋ : ℝ) + 1 := lt_trans hlt (Int.lt_floor_add_one y)
        have hleZ : (N : ℤ) ≤ ⌊y⌋ := by
          have h1 : ((N : ℤ) : ℝ) < ((⌊y⌋ + 1 : ℤ) : ℝ) := by push_cast; exact hlt1
          have h2 : (N : ℤ) < ⌊y⌋ + 1 := by exact_mod_cast h1
          omega
        have hleR : (N : ℝ) ≤ (⌊y⌋ : ℝ) := by exact_mod_cast hleZ
        linarith only [hleR, hy_eq, hmin_le, hθ_pos]
      · intro hle
        linarith only [hle, hmin_pos]

/-- **Minimum Orbit Lower Bound Lifted to ALL Positive Integers `[1, X]`**:
for any `0 < c < 1 / log(4/3)`, there exist `K > 0` and `γ > 0` such that outside probability
`K * (log X)^(-2)` on `[1, X]`, every `n` satisfies `S^j(stripTwos n) ≥ X^γ` for all `j ≤ m ≤ ⌊c log X⌋₊`. -/
private lemma probIcc_min_orbit_ge_be {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ)) :
    ∃ K : ℝ, 0 < K ∧ ∃ γ : ℝ, 0 < γ ∧
      ∀ {X m : ℕ}, 2 ≤ X → m ≤ ⌊c * Real.log (X : ℝ)⌋₊ →
        probIcc X (fun n => ∃ j ≤ m, (syracuseIter j (stripTwos n) : ℝ) < (X : ℝ) ^ γ) ≤
          K * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  set c_mid : ℝ := (c + 1 / Real.log (4 / 3 : ℝ)) / 2
  have hc_lt_mid : c < c_mid := by dsimp only [c_mid]; linarith only [hclt]
  have hcmid_pos : 0 < c_mid := lt_trans hc0 hc_lt_mid
  have hcmid_lt : c_mid < 1 / Real.log (4 / 3 : ℝ) := by dsimp only [c_mid]; linarith only [hclt]
  set ε_mid : ℝ := 1 - c_mid * Real.log (4 / 3 : ℝ)
  have hεmid_pos : 0 < ε_mid := by
    dsimp only [ε_mid]
    have h1 := (lt_div_iff₀ hlog43_pos).mp hcmid_lt
    linarith only [h1]
  set γ : ℝ := (c / c_mid) * (ε_mid / 3)
  have hγ_pos : 0 < γ := by positivity
  obtain ⟨K_odd, hKodd_pos, hodd⟩ := probOddIcc_min_orbit_ge 2 (by norm_num) hcmid_pos hcmid_lt
  obtain ⟨X₀, hX₀_2, hparams⟩ := exists_twoVal_slice_params_be hc0 hc_lt_mid
  set C_big : ℝ := K_odd * (c_mid / c) ^ 2 + 2
  set C_small : ℝ := (Real.log (X₀ : ℝ)) ^ 2
  refine ⟨max C_big (max C_small 1), lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) (le_max_right _ _)),
    γ, hγ_pos, fun {X m} hX hm => ?_⟩
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  by_cases hsmall : X < X₀
  · have hle1 := probIcc_le_one X (fun n => ∃ j ≤ m, (syracuseIter j (stripTwos n) : ℝ) < (X : ℝ) ^ γ)
    have hlog_le : Real.log (X : ℝ) ≤ Real.log (X₀ : ℝ) :=
      Real.log_le_log hX_pos (by exact_mod_cast le_of_lt hsmall)
    have hpow_le : (Real.log (X : ℝ)) ^ 2 ≤ C_small :=
      pow_le_pow_left₀ (le_of_lt hlogX_pos) hlog_le 2
    have hrpow : (Real.log (X : ℝ)) ^ (-(2 : ℝ)) = 1 / (Real.log (X : ℝ)) ^ 2 := by
      rw [Real.rpow_neg (le_of_lt hlogX_pos), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, one_div]
    rw [hrpow]
    have h1 : (1 : ℝ) ≤ C_small * (1 / (Real.log (X : ℝ)) ^ 2) := by
      rw [mul_one_div, le_div_iff₀ (pow_pos hlogX_pos 2), one_mul]; exact hpow_le
    have hCge : C_small ≤ max C_big (max C_small 1) := le_trans (le_max_left _ _) (le_max_right _ _)
    have hmon := mul_le_mul_of_nonneg_right hCge (show (0 : ℝ) ≤ 1 / (Real.log (X : ℝ)) ^ 2 by positivity)
    linarith only [hle1, h1, hmon]
  · push Not at hsmall
    obtain ⟨K, h2K, hKX, hslices⟩ := hparams X hsmall
    set ε : ℝ := K_odd * (c_mid / c) ^ 2 * (Real.log (X : ℝ)) ^ (-(2 : ℝ))
    have hε_nn : 0 ≤ ε := by positivity
    have hslice_bd : ∀ v < K,
        |probOddIcc (X / 2 ^ v) (fun N => ∃ j ≤ m, (syracuseIter j (stripTwos (2 ^ v * N)) : ℝ) < (X : ℝ) ^ γ) - 0| ≤ ε := by
      intro v hv
      rw [sub_zero, abs_of_nonneg (probOddIcc_nonneg _ _)]
      obtain ⟨hXv2, hlog_ge, hrpow_le⟩ := hslices v hv
      have hm_le : m ≤ ⌊c_mid * Real.log ((X / 2 ^ v : ℕ) : ℝ)⌋₊ := by
        apply Nat.le_floor
        have hmR : (m : ℝ) ≤ c * Real.log (X : ℝ) :=
          le_trans (Nat.cast_le.mpr hm) (Nat.floor_le (by positivity))
        have hmul := mul_le_mul_of_nonneg_left hlog_ge (le_of_lt hcmid_pos)
        have hc_eq : c_mid * ((c / c_mid) * Real.log (X : ℝ)) = c * Real.log (X : ℝ) := by
          field_simp [ne_of_gt hcmid_pos]
        linarith only [hmR, hmul, hc_eq]
      have hthr_le : (X : ℝ) ^ γ ≤ ((X / 2 ^ v : ℕ) : ℝ) ^ (ε_mid / 3) := by
        have hXv_pos : (0 : ℝ) < ((X / 2 ^ v : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ X / 2 ^ v by omega)
        rw [Real.rpow_def_of_pos hX_pos, Real.rpow_def_of_pos hXv_pos]
        apply Real.exp_le_exp.mpr
        have hmul := mul_le_mul_of_nonneg_right hlog_ge (show (0 : ℝ) ≤ ε_mid / 3 by positivity)
        have heq : Real.log (X : ℝ) * γ = (c / c_mid) * Real.log (X : ℝ) * (ε_mid / 3) := by
          dsimp only [γ]; ring
        linarith only [hmul, heq]
      have hmono :
          probOddIcc (X / 2 ^ v) (fun N => ∃ j ≤ m, (syracuseIter j (stripTwos (2 ^ v * N)) : ℝ) < (X : ℝ) ^ γ) ≤
          probOddIcc (X / 2 ^ v) (fun N => ∃ j ≤ m, (syracuseIter j N : ℝ) < ((X / 2 ^ v : ℕ) : ℝ) ^ (ε_mid / 3)) := by
        refine probOddIcc_mono (X / 2 ^ v) fun N hN ⟨j, hjm, hlt⟩ => ?_
        have hNodd : Odd N := (Finset.mem_filter.mp hN).2
        rw [stripTwos_two_pow_mul_odd_be hNodd v] at hlt
        exact ⟨j, hjm, lt_of_lt_of_le hlt hthr_le⟩
      have hodd_bd := hodd hXv2 hm_le
      have hmul := mul_le_mul_of_nonneg_left hrpow_le (le_of_lt hKodd_pos)
      dsimp only [ε_mid] at hmono
      dsimp only [ε]
      linarith only [hmono, hodd_bd, hmul]
    have hlift := probIcc_approx_of_twoVal_slices hX1
      (fun n => ∃ j ≤ m, (syracuseIter j (stripTwos n) : ℝ) < (X : ℝ) ^ γ)
      (fun _ => 0) hε_nn (fun _ _ => le_rfl) (fun _ _ => zero_le_one) hslice_bd
    simp only [zero_div, Finset.sum_const_zero, sub_zero, abs_of_nonneg (probIcc_nonneg _ _)] at hlift
    have hC_ge : C_big ≤ max C_big (max C_small 1) := le_max_left _ _
    have hmon := mul_le_mul_of_nonneg_right hC_ge (show (0 : ℝ) ≤ (Real.log (X : ℝ)) ^ (-(2 : ℝ)) by positivity)
    have hcomb : ε + (Real.log (X : ℝ)) ^ (-(2 : ℝ)) + (Real.log (X : ℝ)) ^ (-(2 : ℝ)) =
        C_big * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by dsimp only [ε, C_big]; ring
    linarith only [hlift, h2K, hKX, hcomb, hmon]

/-- **Unconditional Syracuse `S^k` CDF TV Coupling on `[1, X]` (`4.82×` Past Terras)**:
for `0 < c < 1 / log(4/3)`, all `X ≥ 2`, `1 ≤ k ≤ ⌊c log X⌋₊`, and all `t : ℝ`,
`|probIcc X (S_k(stripTwos n) ≤ t) - syrSumLaw k (S ≤ t)| ≤ K * (log X)^(-2)`. -/
theorem syracuse_cdf_tv_coupling_Icc {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ)) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {X k : ℕ}, 2 ≤ X → 1 ≤ k → k ≤ ⌊c * Real.log (X : ℝ)⌋₊ →
        ∀ t : ℝ,
          |probIcc X (fun n => ((syracuseVals k (stripTwos n)).sum : ℝ) ≤ t) -
            syrSumLaw k (fun S => (S : ℝ) ≤ t)| ≤
            K * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
  obtain ⟨K, hK, htv⟩ := tv_fixed_horizon_Icc 2 (by norm_num) hc0 hclt
  refine ⟨K, hK, fun {X k} hX _ hk t => ?_⟩
  simpa using htv hX hk (fun S => (S : ℝ) ≤ t)

/-- **Unconditional Compressed `T^k` CDF TV Coupling on `[1, X]` (`4.82×` Past Terras)**:
for `0 < c < 2 / log(4/3)`, all `X ≥ 2`, `1 ≤ k ≤ ⌊c log X⌋₊`, and all `t : ℝ`,
`|probIcc X (compOddCount k n ≤ t) - ∑_{j ≤ t} compOddPMF k j| ≤ K * (log X)^(-2)`. -/
theorem compressed_cdf_tv_coupling_Icc {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 2 / Real.log (4 / 3 : ℝ)) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {X k : ℕ}, 2 ≤ X → 1 ≤ k → k ≤ ⌊c * Real.log (X : ℝ)⌋₊ →
        ∀ t : ℝ,
          |probIcc X (fun n => (compOddCount k n : ℝ) ≤ t) -
            ∑ j ∈ (Finset.range (k + 1)).filter (fun j : ℕ => (j : ℝ) ≤ t), compOddPMF k j| ≤
            K * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hc2_lt : c / 2 < 1 / Real.log (4 / 3 : ℝ) := by
    have : 2 / Real.log (4 / 3 : ℝ) = 2 * (1 / Real.log (4 / 3 : ℝ)) := by ring
    linarith only [hclt, this]
  set c_m : ℝ := (c / 2 + 1 / Real.log (4 / 3 : ℝ)) / 2
  have hc2_lt_cm : c / 2 < c_m := by dsimp only [c_m]; linarith only [hc2_lt]
  have hcm_pos : 0 < c_m := by linarith only [hc0, hc2_lt_cm]
  have hcm_lt : c_m < 1 / Real.log (4 / 3 : ℝ) := by dsimp only [c_m]; linarith only [hc2_lt]
  set c_hi : ℝ := (c_m + 1 / Real.log (4 / 3 : ℝ)) / 2
  have hcm_lt_chi : c_m < c_hi := by dsimp only [c_hi]; linarith only [hcm_lt]
  have hchi_pos : 0 < c_hi := lt_trans hcm_pos hcm_lt_chi
  have hchi_lt : c_hi < 1 / Real.log (4 / 3 : ℝ) := by dsimp only [c_hi]; linarith only [hcm_lt]
  set α' : ℝ := (c / c_m + 2) / 2
  have hc_div_lt2 : c / c_m < 2 := by rw [div_lt_iff₀ hcm_pos]; linarith only [hc2_lt_cm]
  have hα'_pos : 0 < α' := by dsimp only [α']; positivity
  have hα'_lt2 : α' < 2 := by dsimp only [α']; linarith only [hc_div_lt2]
  have hgap_pos : 0 < α' * c_m - c := by
    have h1 : c / c_m < α' := by dsimp only [α']; linarith only [hc_div_lt2]
    have h2 := (div_lt_iff₀ hcm_pos).mp h1
    linarith only [h2]
  set γ_tail : ℝ := ((2 - α') / 4) ^ 2 * (c_m / 2)
  have hγ_tail_pos : 0 < γ_tail := by
    have h2a : 0 < 2 - α' := by linarith only [hα'_lt2]
    dsimp only [γ_tail]; positivity
  obtain ⟨K_odd, hKodd_pos, hodd_tv⟩ := tv_fixed_horizon_odd_Icc 2 (by norm_num) hchi_pos hchi_lt
  obtain ⟨X₀_sl, _, hparams⟩ := exists_twoVal_slice_params_be hcm_pos hcm_lt_chi
  set L_req : ℝ := max (2 / c_m) (α' / (α' * c_m - c))
  set X₀ : ℕ := max X₀_sl (max 2 (Nat.ceil (Real.exp L_req) + 1))
  set C_slice : ℝ := K_odd * (c_hi / c_m) ^ 2 + 4
  set C_big : ℝ := C_slice + 2 / γ_tail ^ 2
  set C_small : ℝ := 2 * (Real.log (X₀ : ℝ)) ^ 2
  refine ⟨max C_big (max C_small 1), lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) (le_max_right _ _)),
    fun {X k} hX hk1 hk t => ?_⟩
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  by_cases hsmall : X < X₀
  · have hdiff_le : |probIcc X (fun n => (compOddCount k n : ℝ) ≤ t) -
        ∑ j ∈ (Finset.range (k + 1)).filter (fun j : ℕ => (j : ℝ) ≤ t), compOddPMF k j| ≤ 2 := by
      have hp0 := probIcc_nonneg X (fun n => (compOddCount k n : ℝ) ≤ t)
      have hp1 := probIcc_le_one X (fun n => (compOddCount k n : ℝ) ≤ t)
      have hq0 : 0 ≤ ∑ j ∈ (Finset.range (k + 1)).filter (fun j : ℕ => (j : ℝ) ≤ t), compOddPMF k j :=
        Finset.sum_nonneg fun j _ => compOddPMF_nonneg k j
      have hq1 : ∑ j ∈ (Finset.range (k + 1)).filter (fun j : ℕ => (j : ℝ) ≤ t), compOddPMF k j ≤ 1 := by
        calc _ ≤ ∑ j ∈ Finset.range (k + 1), compOddPMF k j :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ => compOddPMF_nonneg k j
          _ = 1 := compOddPMF_sum_eq_one k
      exact abs_le.mpr ⟨by linarith only [hp0, hq1], by linarith only [hp1, hq0]⟩
    have hlog_le : Real.log (X : ℝ) ≤ Real.log (X₀ : ℝ) :=
      Real.log_le_log hX_pos (by exact_mod_cast le_of_lt hsmall)
    have hpow_le : (Real.log (X : ℝ)) ^ 2 ≤ (Real.log (X₀ : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hlogX_pos) hlog_le 2
    have hrpow : (Real.log (X : ℝ)) ^ (-(2 : ℝ)) = 1 / (Real.log (X : ℝ)) ^ 2 := by
      rw [Real.rpow_neg (le_of_lt hlogX_pos), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, one_div]
    rw [hrpow]
    have h2 : (2 : ℝ) ≤ C_small * (1 / (Real.log (X : ℝ)) ^ 2) := by
      dsimp only [C_small]; rw [mul_one_div, le_div_iff₀ (pow_pos hlogX_pos 2)]; linarith only [hpow_le]
    have hCge : C_small ≤ max C_big (max C_small 1) := le_trans (le_max_left _ _) (le_max_right _ _)
    have hmon := mul_le_mul_of_nonneg_right hCge (show (0 : ℝ) ≤ 1 / (Real.log (X : ℝ)) ^ 2 by positivity)
    linarith only [hdiff_le, h2, hmon]
  · push Not at hsmall
    have hXsl : X₀_sl ≤ X := le_trans (le_max_left _ _) hsmall
    obtain ⟨K, h2K, hKX, hslices⟩ := hparams X hXsl
    -- Core slice coupling for ANY `m ≤ ⌊c_m * log X⌋₊`:
    have hcore_m : ∀ m : ℕ, m ≤ ⌊c_m * Real.log (X : ℝ)⌋₊ →
        |probIcc X (fun n => compOddCount k n ≤ m) - compOddCDF k m| ≤
          C_slice * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
      intro m hm
      set r : ℕ → ℝ := fun v => syrSumLaw m (fun S => v + S < k)
      set q : ℕ → ℝ := fun v => 1 - r v
      have hr0 : ∀ v, 0 ≤ r v := fun v => syrSumLaw_nonneg m _
      have hr1 : ∀ v, r v ≤ 1 := fun v => syrSumLaw_le_one m _
      have hr_zero : ∀ v, k ≤ v → r v = 0 := fun v hv => by
        dsimp only [r]
        have hfalse : (fun S : ℕ => v + S < k) = (fun _ => False) := by ext S; simp only [iff_false]; omega
        rw [hfalse]
        have hcomp := syrSumLaw_add_compl m (fun _ => True)
        have htrue := syrSumLaw_true m
        have hnot : (fun _ : ℕ => ¬ True) = (fun _ : ℕ => False) := by ext; simp
        rw [hnot, htrue] at hcomp; linarith only [hcomp]
      set ε : ℝ := K_odd * (c_hi / c_m) ^ 2 * (Real.log (X : ℝ)) ^ (-(2 : ℝ))
      have hε_nn : 0 ≤ ε := by positivity
      have hslice_bd : ∀ v < K,
          |probOddIcc (X / 2 ^ v) (fun N => compOddCount k (2 ^ v * N) ≤ m) - q v| ≤ ε := by
        intro v hv
        obtain ⟨hXv2, hlog_ge, hrpow_le⟩ := hslices v hv
        have hm_le : m ≤ ⌊c_hi * Real.log ((X / 2 ^ v : ℕ) : ℝ)⌋₊ := by
          apply Nat.le_floor
          have hmR : (m : ℝ) ≤ c_m * Real.log (X : ℝ) :=
            le_trans (Nat.cast_le.mpr hm) (Nat.floor_le (by positivity))
          have hmul := mul_le_mul_of_nonneg_left hlog_ge (le_of_lt hchi_pos)
          have hceq : c_hi * ((c_m / c_hi) * Real.log (X : ℝ)) = c_m * Real.log (X : ℝ) := by
            field_simp [ne_of_gt hchi_pos]
          linarith only [hmR, hmul, hceq]
        have hcongr : probOddIcc (X / 2 ^ v) (fun N => compOddCount k (2 ^ v * N) ≤ m) =
            probOddIcc (X / 2 ^ v) (fun N => ¬ (v + (syracuseVals m N).sum < k)) := by
          refine probOddIcc_congr (X / 2 ^ v) fun N hN => ?_
          have hodd : N % 2 = 1 := Nat.odd_iff.mp (Finset.mem_filter.mp hN).2
          have hiff := compOddCount_ge_iff hodd v k m
          omega
        have hq_eq : q v = syrSumLaw m (fun S => ¬ (v + S < k)) := by
          have hcomp := syrSumLaw_add_compl m (fun S => v + S < k)
          dsimp only [q, r]; linarith only [hcomp]
        rw [hcongr, hq_eq]
        have htv := hodd_tv hXv2 hm_le (fun S => ¬ (v + S < k))
        have hmul := mul_le_mul_of_nonneg_left hrpow_le (le_of_lt hKodd_pos)
        dsimp only [ε]; linarith only [htv, hmul]
      have hlift := probIcc_approx_of_twoVal_slices hX1 (fun n => compOddCount k n ≤ m) q hε_nn
        (fun v _ => by dsimp only [q]; linarith only [hr1 v])
        (fun v _ => by dsimp only [q]; linarith only [hr0 v]) hslice_bd
      have htrunc := sum_slice_trunc_one_diff_be (k := k) (K := K) hr0 hr1 hr_zero
      have hcdf := sum_comp_renewal_cdf_be hk1 m
      rw [hcdf] at htrunc
      have htri := abs_sub_le (probIcc X (fun n => compOddCount k n ≤ m))
        (∑ v ∈ Finset.range K, q v / (2 : ℝ) ^ (v + 1)) (compOddCDF k m)
      have h2K2 : 2 / (2 : ℝ) ^ K ≤ 2 * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
        have : 2 / (2 : ℝ) ^ K = 2 * (1 / (2 : ℝ) ^ K) := by ring
        linarith only [h2K, this]
      have hcomb : ε + (Real.log (X : ℝ)) ^ (-(2 : ℝ)) + (Real.log (X : ℝ)) ^ (-(2 : ℝ)) +
          2 * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) = C_slice * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
        dsimp only [ε, C_slice]; ring
      linarith only [htri, hlift, htrunc, h2K, hKX, h2K2, hcomb]
    -- Now split on `t`:
    by_cases ht0 : t < 0
    · have hp0 : probIcc X (fun n => (compOddCount k n : ℝ) ≤ t) = 0 := by
        unfold probIcc
        have hf : (Finset.Icc 1 X).filter (fun n => (compOddCount k n : ℝ) ≤ t) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun n _ => by
            have : (0 : ℝ) ≤ (compOddCount k n : ℝ) := Nat.cast_nonneg _
            linarith only [this, ht0]
        rw [hf, Finset.card_empty, Nat.cast_zero, zero_div]
      have hq0 : ∑ j ∈ (Finset.range (k + 1)).filter (fun j : ℕ => (j : ℝ) ≤ t), compOddPMF k j = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjt := (Finset.mem_filter.mp hj).2
        have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        linarith only [hjt, hj0, ht0]
      rw [hp0, hq0, sub_self, abs_zero]; positivity
    · push Not at ht0
      set m : ℕ := ⌊t⌋₊
      have hp_eq : probIcc X (fun n => (compOddCount k n : ℝ) ≤ t) =
          probIcc X (fun n => compOddCount k n ≤ m) :=
        probIcc_congr X fun n _ => ⟨fun h => Nat.le_floor h, fun h => le_trans (by exact_mod_cast h) (Nat.floor_le ht0)⟩
      rw [hp_eq, compOddCDF_eq_filter_be ht0]
      set m_max : ℕ := ⌊c_m * Real.log (X : ℝ)⌋₊
      by_cases hm_le : m ≤ m_max
      · have h1 := hcore_m m hm_le
        have hCge : C_slice ≤ max C_big (max C_small 1) :=
          le_trans (by dsimp only [C_big]; linarith only [show (0 : ℝ) ≤ 2 / γ_tail ^ 2 by positivity]) (le_max_left _ _)
        have hmon := mul_le_mul_of_nonneg_right hCge (show (0 : ℝ) ≤ (Real.log (X : ℝ)) ^ (-(2 : ℝ)) by positivity)
        linarith only [h1, hmon]
      · push Not at hm_le
        -- Upper tail `m > m_max`: BOTH `probIcc (· ≤ m)` and `compOddCDF k m` are within `O((log X)^(-2))` of `1`!
        have hlogX_ge : L_req ≤ Real.log (X : ℝ) := by
          have h1 : Real.exp L_req ≤ (X : ℝ) := by
            have hnat : Nat.ceil (Real.exp L_req) ≤ X :=
              le_trans (by omega) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hsmall))
            exact le_trans (Nat.le_ceil _) (by exact_mod_cast hnat)
          have h2 := Real.log_le_log (Real.exp_pos L_req) h1
          rwa [Real.log_exp] at h2
        have hcm_ge2 : 2 ≤ c_m * Real.log (X : ℝ) := by
          have h1 : 2 / c_m ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hlogX_ge
          have h2 := (div_le_iff₀ hcm_pos).mp h1; linarith only [h2]
        have hmmax_ge_half : (c_m / 2) * Real.log (X : ℝ) ≤ (m_max : ℝ) := by
          have h1 : c_m * Real.log (X : ℝ) - 1 < (m_max : ℝ) := Nat.sub_one_lt_floor _
          linarith only [h1, hcm_ge2]
        have hmmax_ge1 : 1 ≤ m_max := by
          have h1 : (1 : ℝ) ≤ (m_max : ℝ) := by linarith only [hmmax_ge_half, hcm_ge2]
          exact_mod_cast h1
        have hk_le_αm : (k : ℝ) ≤ α' * (m_max : ℝ) := by
          have hkR : (k : ℝ) ≤ c * Real.log (X : ℝ) :=
            le_trans (Nat.cast_le.mpr hk) (Nat.floor_le (by positivity))
          have hreq : α' / (α' * c_m - c) ≤ Real.log (X : ℝ) := le_trans (le_max_right _ _) hlogX_ge
          have hgap : α' ≤ (α' * c_m - c) * Real.log (X : ℝ) := by
            have := (div_le_iff₀ hgap_pos).mp hreq; linarith only [this]
          have hfl : c_m * Real.log (X : ℝ) - 1 ≤ (m_max : ℝ) := le_of_lt (Nat.sub_one_lt_floor _)
          have hmul := mul_le_mul_of_nonneg_left hfl (le_of_lt hα'_pos)
          linarith only [hkR, hgap, hmul]
        have htail_cdf : 1 - compOddCDF k m_max ≤ (2 / γ_tail ^ 2) * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
          have hid := sum_comp_renewal_cdf_be hk1 m_max
          have h1sub : 1 - compOddCDF k m_max =
              ∑ v ∈ Finset.range k, (1 / (2 : ℝ) ^ (v + 1)) * syrSumLaw m_max (fun S => v + S < k) := by
            linarith only [hid]
          rw [h1sub]
          have hle_sum : ∑ v ∈ Finset.range k, (1 / (2 : ℝ) ^ (v + 1)) * syrSumLaw m_max (fun S => v + S < k) ≤
              syrSumLaw m_max (fun S => S < k) := by
            calc _ ≤ ∑ v ∈ Finset.range k, (1 / (2 : ℝ) ^ (v + 1)) * syrSumLaw m_max (fun S => S < k) :=
                  Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
                    (syrSumLaw_mono m_max fun S hS => by omega) (by positivity)
              _ = (∑ v ∈ Finset.range k, (1 : ℝ) / (2 : ℝ) ^ (v + 1)) * syrSumLaw m_max (fun S => S < k) := by
                  rw [← Finset.sum_mul]
              _ = (1 - 1 / (2 : ℝ) ^ k) * syrSumLaw m_max (fun S => S < k) := by
                  rw [sum_inv_two_pow_succ_be]
              _ ≤ 1 * syrSumLaw m_max (fun S => S < k) :=
                  mul_le_mul_of_nonneg_right (by linarith only [show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ k by positivity])
                    (syrSumLaw_nonneg m_max _)
              _ = syrSumLaw m_max (fun S => S < k) := one_mul _
          have hexp := syrSumLaw_lower_tail_exp hα'_pos hα'_lt2 hmmax_ge1 hk_le_αm
          have hexp2 : Real.exp (-(((2 - α') / 4) ^ 2 * (m_max : ℝ))) ≤
              Real.exp (-(γ_tail * Real.log (X : ℝ))) := by
            apply Real.exp_le_exp.mpr
            have hmul := mul_le_mul_of_nonneg_left hmmax_ge_half (show (0 : ℝ) ≤ ((2 - α') / 4) ^ 2 by positivity)
            dsimp only [γ_tail]; linarith only [hmul]
          exact le_trans hle_sum (le_trans hexp (le_trans hexp2 (exp_neg_mul_le_rpow_neg_two_be hγ_tail_pos hlogX_pos)))
        have hcore_mmax := hcore_m m_max le_rfl
        have hprob_mono : probIcc X (fun n => compOddCount k n ≤ m_max) ≤
            probIcc X (fun n => compOddCount k n ≤ m) :=
          probIcc_mono X fun n _ hn => le_trans hn (le_of_lt hm_le)
        have hprob_le1 := probIcc_le_one X (fun n => compOddCount k n ≤ m)
        have hcdf_mono : compOddCDF k m_max ≤ compOddCDF k m := by
          unfold compOddCDF
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            fun j _ _ => compOddPMF_nonneg k j
        have hcdf_le1 : compOddCDF k m ≤ 1 := by
          have hfl : ⌊(m : ℝ)⌋₊ = m := Nat.floor_natCast m
          have heq := compOddCDF_eq_filter_be (k := k) (t := (m : ℝ)) (Nat.cast_nonneg m)
          rw [hfl] at heq
          rw [← heq]
          calc ∑ j ∈ (Finset.range (k + 1)).filter (fun j : ℕ => (j : ℝ) ≤ (m : ℝ)), compOddPMF k j
              ≤ ∑ j ∈ Finset.range (k + 1), compOddPMF k j :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  fun j _ _ => compOddPMF_nonneg k j
            _ = 1 := compOddPMF_sum_eq_one k
        have hprob_ge : 1 - C_big * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) ≤
            probIcc X (fun n => compOddCount k n ≤ m) := by
          have habs := (abs_le.mp hcore_mmax).1
          have hsum : C_slice * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) +
              (2 / γ_tail ^ 2) * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) =
              C_big * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by dsimp only [C_big]; ring
          linarith only [hprob_mono, habs, htail_cdf, hsum]
        have hcdf_ge : 1 - C_big * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) ≤ compOddCDF k m := by
          have hC_ge : (2 / γ_tail ^ 2) * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) ≤
              C_big * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) :=
            mul_le_mul_of_nonneg_right (by dsimp only [C_big, C_slice]; linarith only [show (0 : ℝ) ≤ K_odd * (c_hi / c_m) ^ 2 + 4 by positivity]) (by positivity)
          linarith only [hcdf_mono, htail_cdf, hC_ge]
        have hdiff_bd : |probIcc X (fun n => compOddCount k n ≤ m) - compOddCDF k m| ≤
            C_big * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) :=
          abs_le.mpr ⟨by linarith only [hprob_ge, hcdf_le1], by linarith only [hprob_le1, hcdf_ge]⟩
        have hC_ge : C_big ≤ max C_big (max C_small 1) := le_max_left _ _
        have hmon := mul_le_mul_of_nonneg_right hC_ge (show (0 : ℝ) ≤ (Real.log (X : ℝ)) ^ (-(2 : ℝ)) by positivity)
        linarith only [hdiff_bd, hmon]

/-- **Unconditional Standard `C^k` CDF TV Coupling on `[1, X]` (`4.82×` Past Terras)**:
for `0 < c < 3 / log(4/3)`, all `X ≥ 2`, `1 ≤ k ≤ ⌊c log X⌋₊`, and all `t : ℝ`,
`|probIcc X (stdOddCount k n ≤ t) - ∑_{j ≤ t} stdOddPMF k j| ≤ K * (log X)^(-2)`. -/
theorem standard_cdf_tv_coupling_Icc {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 3 / Real.log (4 / 3 : ℝ)) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {X k : ℕ}, 2 ≤ X → 1 ≤ k → k ≤ ⌊c * Real.log (X : ℝ)⌋₊ →
        ∀ t : ℝ,
          |probIcc X (fun n => (stdOddCount k n : ℝ) ≤ t) -
            ∑ j ∈ (Finset.range (k + 1)).filter (fun j : ℕ => (j : ℝ) ≤ t), stdOddPMF k j| ≤
            K * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hc3_lt : c / 3 < 1 / Real.log (4 / 3 : ℝ) := by
    have : 3 / Real.log (4 / 3 : ℝ) = 3 * (1 / Real.log (4 / 3 : ℝ)) := by ring
    linarith only [hclt, this]
  set c_m : ℝ := (c / 3 + 1 / Real.log (4 / 3 : ℝ)) / 2
  have hc3_lt_cm : c / 3 < c_m := by dsimp only [c_m]; linarith only [hc3_lt]
  have hcm_pos : 0 < c_m := by linarith only [hc0, hc3_lt_cm]
  have hcm_lt : c_m < 1 / Real.log (4 / 3 : ℝ) := by dsimp only [c_m]; linarith only [hc3_lt]
  set c_hi : ℝ := (c_m + 1 / Real.log (4 / 3 : ℝ)) / 2
  have hcm_lt_chi : c_m < c_hi := by dsimp only [c_hi]; linarith only [hcm_lt]
  have hchi_pos : 0 < c_hi := lt_trans hcm_pos hcm_lt_chi
  have hchi_lt : c_hi < 1 / Real.log (4 / 3 : ℝ) := by dsimp only [c_hi]; linarith only [hcm_lt]
  have hc_div_lt3 : c / c_m < 3 := by rw [div_lt_iff₀ hcm_pos]; linarith only [hc3_lt_cm]
  set α' : ℝ := max (1 / 2 : ℝ) ((c / c_m + 1) / 2)
  have hα'_pos : 0 < α' := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hα'_lt2 : α' < 2 := max_lt (by norm_num) (by linarith only [hc_div_lt3])
  have hgap_pos : 0 < (α' + 1) * c_m - c := by
    have h1 : (c / c_m + 1) / 2 ≤ α' := le_max_right _ _
    have h2 : c / c_m < α' + 1 := by linarith only [h1, hc_div_lt3]
    have h3 := (div_lt_iff₀ hcm_pos).mp h2
    linarith only [h3]
  set γ_tail : ℝ := ((2 - α') / 4) ^ 2 * (c_m / 2)
  have hγ_tail_pos : 0 < γ_tail := by
    have h2a : 0 < 2 - α' := by linarith only [hα'_lt2]
    dsimp only [γ_tail]; positivity
  obtain ⟨K_odd, hKodd_pos, hodd_tv⟩ := tv_fixed_horizon_odd_Icc 2 (by norm_num) hchi_pos hchi_lt
  obtain ⟨X₀_sl, _, hparams⟩ := exists_twoVal_slice_params_be hcm_pos hcm_lt_chi
  set L_req : ℝ := max (2 / c_m) ((α' + 1) / ((α' + 1) * c_m - c))
  set X₀ : ℕ := max X₀_sl (max 2 (Nat.ceil (Real.exp L_req) + 1))
  set C_slice : ℝ := K_odd * (c_hi / c_m) ^ 2 + 4
  set C_big : ℝ := C_slice + 2 / γ_tail ^ 2
  set C_small : ℝ := 2 * (Real.log (X₀ : ℝ)) ^ 2
  refine ⟨max C_big (max C_small 1), lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) (le_max_right _ _)),
    fun {X k} hX hk1 hk t => ?_⟩
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  by_cases hsmall : X < X₀
  · have hdiff_le : |probIcc X (fun n => (stdOddCount k n : ℝ) ≤ t) -
        ∑ j ∈ (Finset.range (k + 1)).filter (fun j : ℕ => (j : ℝ) ≤ t), stdOddPMF k j| ≤ 2 := by
      have hp0 := probIcc_nonneg X (fun n => (stdOddCount k n : ℝ) ≤ t)
      have hp1 := probIcc_le_one X (fun n => (stdOddCount k n : ℝ) ≤ t)
      have hq0 : 0 ≤ ∑ j ∈ (Finset.range (k + 1)).filter (fun j : ℕ => (j : ℝ) ≤ t), stdOddPMF k j :=
        Finset.sum_nonneg fun j _ => stdOddPMF_nonneg k j
      have hq1 : ∑ j ∈ (Finset.range (k + 1)).filter (fun j : ℕ => (j : ℝ) ≤ t), stdOddPMF k j ≤ 1 := by
        calc _ ≤ ∑ j ∈ Finset.range (k + 1), stdOddPMF k j :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ => stdOddPMF_nonneg k j
          _ = 1 := stdOddPMF_sum_eq_one_be k
      exact abs_le.mpr ⟨by linarith only [hp0, hq1], by linarith only [hp1, hq0]⟩
    have hlog_le : Real.log (X : ℝ) ≤ Real.log (X₀ : ℝ) :=
      Real.log_le_log hX_pos (by exact_mod_cast le_of_lt hsmall)
    have hpow_le : (Real.log (X : ℝ)) ^ 2 ≤ (Real.log (X₀ : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hlogX_pos) hlog_le 2
    have hrpow : (Real.log (X : ℝ)) ^ (-(2 : ℝ)) = 1 / (Real.log (X : ℝ)) ^ 2 := by
      rw [Real.rpow_neg (le_of_lt hlogX_pos), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, one_div]
    rw [hrpow]
    have h2 : (2 : ℝ) ≤ C_small * (1 / (Real.log (X : ℝ)) ^ 2) := by
      dsimp only [C_small]; rw [mul_one_div, le_div_iff₀ (pow_pos hlogX_pos 2)]; linarith only [hpow_le]
    have hCge : C_small ≤ max C_big (max C_small 1) := le_trans (le_max_left _ _) (le_max_right _ _)
    have hmon := mul_le_mul_of_nonneg_right hCge (show (0 : ℝ) ≤ 1 / (Real.log (X : ℝ)) ^ 2 by positivity)
    linarith only [hdiff_le, h2, hmon]
  · push Not at hsmall
    have hXsl : X₀_sl ≤ X := le_trans (le_max_left _ _) hsmall
    obtain ⟨K, h2K, hKX, hslices⟩ := hparams X hXsl
    have hcore_m : ∀ m : ℕ, m ≤ ⌊c_m * Real.log (X : ℝ)⌋₊ →
        |probIcc X (fun n => stdOddCount k n ≤ m) - stdOddCDF k m| ≤
          C_slice * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
      intro m hm
      set r : ℕ → ℝ := fun v => syrSumLaw m (fun S => v + m + S < k)
      set q : ℕ → ℝ := fun v => 1 - r v
      have hr0 : ∀ v, 0 ≤ r v := fun v => syrSumLaw_nonneg m _
      have hr1 : ∀ v, r v ≤ 1 := fun v => syrSumLaw_le_one m _
      have hr_zero : ∀ v, k ≤ v → r v = 0 := fun v hv => by
        dsimp only [r]
        have hfalse : (fun S : ℕ => v + m + S < k) = (fun _ => False) := by ext S; simp only [iff_false]; omega
        rw [hfalse]
        have hcomp := syrSumLaw_add_compl m (fun _ => True)
        have htrue := syrSumLaw_true m
        have hnot : (fun _ : ℕ => ¬ True) = (fun _ : ℕ => False) := by ext; simp
        rw [hnot, htrue] at hcomp; linarith only [hcomp]
      set ε : ℝ := K_odd * (c_hi / c_m) ^ 2 * (Real.log (X : ℝ)) ^ (-(2 : ℝ))
      have hε_nn : 0 ≤ ε := by positivity
      have hslice_bd : ∀ v < K,
          |probOddIcc (X / 2 ^ v) (fun N => stdOddCount k (2 ^ v * N) ≤ m) - q v| ≤ ε := by
        intro v hv
        obtain ⟨hXv2, hlog_ge, hrpow_le⟩ := hslices v hv
        have hm_le : m ≤ ⌊c_hi * Real.log ((X / 2 ^ v : ℕ) : ℝ)⌋₊ := by
          apply Nat.le_floor
          have hmR : (m : ℝ) ≤ c_m * Real.log (X : ℝ) :=
            le_trans (Nat.cast_le.mpr hm) (Nat.floor_le (by positivity))
          have hmul := mul_le_mul_of_nonneg_left hlog_ge (le_of_lt hchi_pos)
          have hceq : c_hi * ((c_m / c_hi) * Real.log (X : ℝ)) = c_m * Real.log (X : ℝ) := by
            field_simp [ne_of_gt hchi_pos]
          linarith only [hmR, hmul, hceq]
        have hcongr : probOddIcc (X / 2 ^ v) (fun N => stdOddCount k (2 ^ v * N) ≤ m) =
            probOddIcc (X / 2 ^ v) (fun N => ¬ (v + m + (syracuseVals m N).sum < k)) := by
          refine probOddIcc_congr (X / 2 ^ v) fun N hN => ?_
          have hodd : N % 2 = 1 := Nat.odd_iff.mp (Finset.mem_filter.mp hN).2
          have hiff := stdOddCount_ge_iff hodd v k m
          omega
        have hq_eq : q v = syrSumLaw m (fun S => ¬ (v + m + S < k)) := by
          have hcomp := syrSumLaw_add_compl m (fun S => v + m + S < k)
          dsimp only [q, r]; linarith only [hcomp]
        rw [hcongr, hq_eq]
        have htv := hodd_tv hXv2 hm_le (fun S => ¬ (v + m + S < k))
        have hmul := mul_le_mul_of_nonneg_left hrpow_le (le_of_lt hKodd_pos)
        dsimp only [ε]; linarith only [htv, hmul]
      have hlift := probIcc_approx_of_twoVal_slices hX1 (fun n => stdOddCount k n ≤ m) q hε_nn
        (fun v _ => by dsimp only [q]; linarith only [hr1 v])
        (fun v _ => by dsimp only [q]; linarith only [hr0 v]) hslice_bd
      have htrunc := sum_slice_trunc_one_diff_be (k := k) (K := K) hr0 hr1 hr_zero
      have hcdf := sum_std_renewal_cdf_be hk1 m
      rw [hcdf] at htrunc
      have htri := abs_sub_le (probIcc X (fun n => stdOddCount k n ≤ m))
        (∑ v ∈ Finset.range K, q v / (2 : ℝ) ^ (v + 1)) (stdOddCDF k m)
      have h2K2 : 2 / (2 : ℝ) ^ K ≤ 2 * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
        have : 2 / (2 : ℝ) ^ K = 2 * (1 / (2 : ℝ) ^ K) := by ring
        linarith only [h2K, this]
      have hcomb : ε + (Real.log (X : ℝ)) ^ (-(2 : ℝ)) + (Real.log (X : ℝ)) ^ (-(2 : ℝ)) +
          2 * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) = C_slice * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
        dsimp only [ε, C_slice]; ring
      linarith only [htri, hlift, htrunc, h2K, hKX, h2K2, hcomb]
    by_cases ht0 : t < 0
    · have hp0 : probIcc X (fun n => (stdOddCount k n : ℝ) ≤ t) = 0 := by
        unfold probIcc
        have hf : (Finset.Icc 1 X).filter (fun n => (stdOddCount k n : ℝ) ≤ t) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun n _ => by
            have : (0 : ℝ) ≤ (stdOddCount k n : ℝ) := Nat.cast_nonneg _
            linarith only [this, ht0]
        rw [hf, Finset.card_empty, Nat.cast_zero, zero_div]
      have hq0 : ∑ j ∈ (Finset.range (k + 1)).filter (fun j : ℕ => (j : ℝ) ≤ t), stdOddPMF k j = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjt := (Finset.mem_filter.mp hj).2
        have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        linarith only [hjt, hj0, ht0]
      rw [hp0, hq0, sub_self, abs_zero]; positivity
    · push Not at ht0
      set m : ℕ := ⌊t⌋₊
      have hp_eq : probIcc X (fun n => (stdOddCount k n : ℝ) ≤ t) =
          probIcc X (fun n => stdOddCount k n ≤ m) :=
        probIcc_congr X fun n _ => ⟨fun h => Nat.le_floor h, fun h => le_trans (by exact_mod_cast h) (Nat.floor_le ht0)⟩
      rw [hp_eq, stdOddCDF_eq_filter_be ht0]
      set m_max : ℕ := ⌊c_m * Real.log (X : ℝ)⌋₊
      by_cases hm_le : m ≤ m_max
      · have h1 := hcore_m m hm_le
        have hCge : C_slice ≤ max C_big (max C_small 1) :=
          le_trans (by dsimp only [C_big]; linarith only [show (0 : ℝ) ≤ 2 / γ_tail ^ 2 by positivity]) (le_max_left _ _)
        have hmon := mul_le_mul_of_nonneg_right hCge (show (0 : ℝ) ≤ (Real.log (X : ℝ)) ^ (-(2 : ℝ)) by positivity)
        linarith only [h1, hmon]
      · push Not at hm_le
        have hlogX_ge : L_req ≤ Real.log (X : ℝ) := by
          have h1 : Real.exp L_req ≤ (X : ℝ) := by
            have hnat : Nat.ceil (Real.exp L_req) ≤ X :=
              le_trans (by omega) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hsmall))
            exact le_trans (Nat.le_ceil _) (by exact_mod_cast hnat)
          have h2 := Real.log_le_log (Real.exp_pos L_req) h1
          rwa [Real.log_exp] at h2
        have hcm_ge2 : 2 ≤ c_m * Real.log (X : ℝ) := by
          have h1 : 2 / c_m ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hlogX_ge
          have h2 := (div_le_iff₀ hcm_pos).mp h1; linarith only [h2]
        have hmmax_ge_half : (c_m / 2) * Real.log (X : ℝ) ≤ (m_max : ℝ) := by
          have h1 : c_m * Real.log (X : ℝ) - 1 < (m_max : ℝ) := Nat.sub_one_lt_floor _
          linarith only [h1, hcm_ge2]
        have hmmax_ge1 : 1 ≤ m_max := by
          have h1 : (1 : ℝ) ≤ (m_max : ℝ) := by linarith only [hmmax_ge_half, hcm_ge2]
          exact_mod_cast h1
        have hksub_le_αm : ((k - m_max : ℕ) : ℝ) ≤ α' * (m_max : ℝ) := by
          by_cases hkm : k ≤ m_max
          · rw [Nat.sub_eq_zero_of_le hkm, Nat.cast_zero]; positivity
          · push Not at hkm
            rw [Nat.cast_sub (le_of_lt hkm)]
            have hkR : (k : ℝ) ≤ c * Real.log (X : ℝ) :=
              le_trans (Nat.cast_le.mpr hk) (Nat.floor_le (by positivity))
            have hreq : (α' + 1) / ((α' + 1) * c_m - c) ≤ Real.log (X : ℝ) := le_trans (le_max_right _ _) hlogX_ge
            have hgap : α' + 1 ≤ ((α' + 1) * c_m - c) * Real.log (X : ℝ) := by
              have := (div_le_iff₀ hgap_pos).mp hreq; linarith only [this]
            have hfl : c_m * Real.log (X : ℝ) - 1 ≤ (m_max : ℝ) := le_of_lt (Nat.sub_one_lt_floor _)
            have hmul := mul_le_mul_of_nonneg_left hfl (show (0 : ℝ) ≤ α' + 1 by positivity)
            linarith only [hkR, hgap, hmul]
        have htail_cdf : 1 - stdOddCDF k m_max ≤ (2 / γ_tail ^ 2) * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
          have hid := sum_std_renewal_cdf_be hk1 m_max
          have h1sub : 1 - stdOddCDF k m_max =
              ∑ v ∈ Finset.range k, (1 / (2 : ℝ) ^ (v + 1)) * syrSumLaw m_max (fun S => v + m_max + S < k) := by
            linarith only [hid]
          rw [h1sub]
          have hle_sum : ∑ v ∈ Finset.range k, (1 / (2 : ℝ) ^ (v + 1)) * syrSumLaw m_max (fun S => v + m_max + S < k) ≤
              syrSumLaw m_max (fun S => S < k - m_max) := by
            calc _ ≤ ∑ v ∈ Finset.range k, (1 / (2 : ℝ) ^ (v + 1)) * syrSumLaw m_max (fun S => S < k - m_max) :=
                  Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
                    (syrSumLaw_mono m_max fun S hS => by omega) (by positivity)
              _ = (∑ v ∈ Finset.range k, (1 : ℝ) / (2 : ℝ) ^ (v + 1)) * syrSumLaw m_max (fun S => S < k - m_max) := by
                  rw [← Finset.sum_mul]
              _ = (1 - 1 / (2 : ℝ) ^ k) * syrSumLaw m_max (fun S => S < k - m_max) := by
                  rw [sum_inv_two_pow_succ_be]
              _ ≤ 1 * syrSumLaw m_max (fun S => S < k - m_max) :=
                  mul_le_mul_of_nonneg_right (by linarith only [show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ k by positivity])
                    (syrSumLaw_nonneg m_max _)
              _ = syrSumLaw m_max (fun S => S < k - m_max) := one_mul _
          have hexp := syrSumLaw_lower_tail_exp hα'_pos hα'_lt2 hmmax_ge1 hksub_le_αm
          have hexp2 : Real.exp (-(((2 - α') / 4) ^ 2 * (m_max : ℝ))) ≤
              Real.exp (-(γ_tail * Real.log (X : ℝ))) := by
            apply Real.exp_le_exp.mpr
            have hmul := mul_le_mul_of_nonneg_left hmmax_ge_half (show (0 : ℝ) ≤ ((2 - α') / 4) ^ 2 by positivity)
            dsimp only [γ_tail]; linarith only [hmul]
          exact le_trans hle_sum (le_trans hexp (le_trans hexp2 (exp_neg_mul_le_rpow_neg_two_be hγ_tail_pos hlogX_pos)))
        have hcore_mmax := hcore_m m_max le_rfl
        have hprob_mono : probIcc X (fun n => stdOddCount k n ≤ m_max) ≤
            probIcc X (fun n => stdOddCount k n ≤ m) :=
          probIcc_mono X fun n _ hn => le_trans hn (le_of_lt hm_le)
        have hprob_le1 := probIcc_le_one X (fun n => stdOddCount k n ≤ m)
        have hcdf_mono : stdOddCDF k m_max ≤ stdOddCDF k m := by
          unfold stdOddCDF
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            fun j _ _ => stdOddPMF_nonneg k j
        have hcdf_le1 : stdOddCDF k m ≤ 1 := by
          have hfl : ⌊(m : ℝ)⌋₊ = m := Nat.floor_natCast m
          have heq := stdOddCDF_eq_filter_be (k := k) (t := (m : ℝ)) (Nat.cast_nonneg m)
          rw [hfl] at heq
          rw [← heq]
          calc ∑ j ∈ (Finset.range (k + 1)).filter (fun j : ℕ => (j : ℝ) ≤ (m : ℝ)), stdOddPMF k j
              ≤ ∑ j ∈ Finset.range (k + 1), stdOddPMF k j :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  fun j _ _ => stdOddPMF_nonneg k j
            _ = 1 := stdOddPMF_sum_eq_one_be k
        have hprob_ge : 1 - C_big * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) ≤
            probIcc X (fun n => stdOddCount k n ≤ m) := by
          have habs := (abs_le.mp hcore_mmax).1
          have hsum : C_slice * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) +
              (2 / γ_tail ^ 2) * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) =
              C_big * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by dsimp only [C_big]; ring
          linarith only [hprob_mono, habs, htail_cdf, hsum]
        have hcdf_ge : 1 - C_big * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) ≤ stdOddCDF k m := by
          have hC_ge : (2 / γ_tail ^ 2) * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) ≤
              C_big * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) :=
            mul_le_mul_of_nonneg_right (by dsimp only [C_big, C_slice]; linarith only [show (0 : ℝ) ≤ K_odd * (c_hi / c_m) ^ 2 + 4 by positivity]) (by positivity)
          linarith only [hcdf_mono, htail_cdf, hC_ge]
        have hdiff_bd : |probIcc X (fun n => stdOddCount k n ≤ m) - stdOddCDF k m| ≤
            C_big * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) :=
          abs_le.mpr ⟨by linarith only [hprob_ge, hcdf_le1], by linarith only [hprob_le1, hcdf_ge]⟩
        have hC_ge : C_big ≤ max C_big (max C_small 1) := le_max_left _ _
        have hmon := mul_le_mul_of_nonneg_right hC_ge (show (0 : ℝ) ≤ (Real.log (X : ℝ)) ^ (-(2 : ℝ)) by positivity)
        linarith only [hdiff_bd, hmon]

/-- **Unconditional Sharp Berry–Esseen for Compressed `T^k` Odd-Step Counts (`4.82×` Past Terras)**:
sharp leading constant `1 / √(2 π) < 2 / 5` on `[1, X]` for every `0 < c < 2 / log(4/3)`! -/
theorem compressed_oddCount_berry_esseen_Icc {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 2 / Real.log (4 / 3 : ℝ)) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
      ∀ {X k : ℕ}, 2 ≤ X → 1 ≤ k → k ≤ ⌊c * Real.log (X : ℝ)⌋₊ →
        ∀ x : ℝ,
          |probIcc X (fun n => (compOddCount k n : ℝ) ≤ (k : ℝ) / 2 + x * (Real.sqrt (k : ℝ) / 2)) -
            gaussianCDF x| ≤
            1 / Real.sqrt (2 * Real.pi * (k : ℝ)) + C / (k : ℝ) + K * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
  obtain ⟨K, hK, htv⟩ := compressed_cdf_tv_coupling_Icc hc0 hclt
  obtain ⟨_, C, hC, hbe⟩ := compOddCDF_berry_esseen_sharp
  refine ⟨C, K, hC, hK, fun {X k} hX hk1 hk x => ?_⟩
  have h1 := htv hX hk1 hk ((k : ℝ) / 2 + x * (Real.sqrt (k : ℝ) / 2))
  have h2 := hbe k hk1 x
  have htri := abs_sub_le
    (probIcc X (fun n => (compOddCount k n : ℝ) ≤ (k : ℝ) / 2 + x * (Real.sqrt (k : ℝ) / 2)))
    (∑ j ∈ (Finset.range (k + 1)).filter
      (fun j : ℕ => (j : ℝ) ≤ (k : ℝ) / 2 + x * (Real.sqrt (k : ℝ) / 2)), compOddPMF k j)
    (gaussianCDF x)
  linarith only [htri, h1, h2]

/-- **Unconditional Sharp Berry–Esseen for Syracuse `S^k` Valuation Sums (`4.82×` Past Terras)**:
sharp leading constant `1 / (2 √π) < 3 / 10` on `[1, X]` for every `0 < c < 1 / log(4/3)`! -/
theorem syracuse_valSum_berry_esseen_Icc {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ)) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
      ∀ {X k : ℕ}, 2 ≤ X → 1 ≤ k → k ≤ ⌊c * Real.log (X : ℝ)⌋₊ →
        ∀ x : ℝ,
          |probIcc X (fun n => ((syracuseVals k (stripTwos n)).sum : ℝ) ≤
              2 * (k : ℝ) + x * Real.sqrt (2 * (k : ℝ))) -
            gaussianCDF x| ≤
            1 / (2 * Real.sqrt (Real.pi * (k : ℝ))) + C / (k : ℝ) + K * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
  obtain ⟨K, hK, htv⟩ := syracuse_cdf_tv_coupling_Icc hc0 hclt
  obtain ⟨_, C, hC, hbe⟩ := syrSumLaw_berry_esseen_sharp
  refine ⟨C, K, hC, hK, fun {X k} hX hk1 hk x => ?_⟩
  have h1 := htv hX hk1 hk (2 * (k : ℝ) + x * Real.sqrt (2 * (k : ℝ)))
  have h2 := hbe k hk1 x
  have htri := abs_sub_le
    (probIcc X (fun n => ((syracuseVals k (stripTwos n)).sum : ℝ) ≤ 2 * (k : ℝ) + x * Real.sqrt (2 * (k : ℝ))))
    (syrSumLaw k (fun S => (S : ℝ) ≤ 2 * (k : ℝ) + x * Real.sqrt (2 * (k : ℝ))))
    (gaussianCDF x)
  linarith only [htri, h1, h2]

/-- **Unconditional Sharp Berry–Esseen for Standard `C^k` Odd-Step Counts (`4.82×` Past Terras)**:
both the exact `k/3 + 1/9` centering (`5 / (2 √(3 π)) < 5/6`) AND the `k/3` centering (`√(3/π) < 1`)
on `[1, X]` for every `0 < c < 3 / log(4/3)`! -/
theorem standard_oddCount_berry_esseen_Icc {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 3 / Real.log (4 / 3 : ℝ)) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
      ∀ {X k : ℕ}, 2 ≤ X → 1 ≤ k → k ≤ ⌊c * Real.log (X : ℝ)⌋₊ →
        ∀ x : ℝ,
          |probIcc X (fun n => (stdOddCount k n : ℝ) ≤
              ((k : ℝ) / 3 + 1 / 9) + x * Real.sqrt (2 * (k : ℝ) / 27)) -
            gaussianCDF x| ≤
            5 / (2 * Real.sqrt (3 * Real.pi * (k : ℝ))) + C / (k : ℝ) + K * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) ∧
          |probIcc X (fun n => (stdOddCount k n : ℝ) ≤
              (k : ℝ) / 3 + x * Real.sqrt (2 * (k : ℝ) / 27)) -
            gaussianCDF x| ≤
            Real.sqrt (3 / (Real.pi * (k : ℝ))) + C / (k : ℝ) + K * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
  obtain ⟨K, hK, htv⟩ := standard_cdf_tv_coupling_Icc hc0 hclt
  obtain ⟨_, _, C, hC, hbe⟩ := stdOddCDF_berry_esseen_sharp
  refine ⟨C, K, hC, hK, fun {X k} hX hk1 hk x => ⟨?_, ?_⟩⟩
  · have h1 := htv hX hk1 hk (((k : ℝ) / 3 + 1 / 9) + x * Real.sqrt (2 * (k : ℝ) / 27))
    have h2 := (hbe k hk1 x).1
    have htri := abs_sub_le
      (probIcc X (fun n => (stdOddCount k n : ℝ) ≤ ((k : ℝ) / 3 + 1 / 9) + x * Real.sqrt (2 * (k : ℝ) / 27)))
      (∑ j ∈ (Finset.range (k + 1)).filter
        (fun j : ℕ => (j : ℝ) ≤ ((k : ℝ) / 3 + 1 / 9) + x * Real.sqrt (2 * (k : ℝ) / 27)), stdOddPMF k j)
      (gaussianCDF x)
    linarith only [htri, h1, h2]
  · have h1 := htv hX hk1 hk ((k : ℝ) / 3 + x * Real.sqrt (2 * (k : ℝ) / 27))
    have h2 := (hbe k hk1 x).2
    have htri := abs_sub_le
      (probIcc X (fun n => (stdOddCount k n : ℝ) ≤ (k : ℝ) / 3 + x * Real.sqrt (2 * (k : ℝ) / 27)))
      (∑ j ∈ (Finset.range (k + 1)).filter
        (fun j : ℕ => (j : ℝ) ≤ (k : ℝ) / 3 + x * Real.sqrt (2 * (k : ℝ) / 27)), stdOddPMF k j)
      (gaussianCDF x)
    linarith only [htri, h1, h2]

/-- Helper: bound the log-linearization sum `∑ j < r, log(1 + 1/(3 S^j N))` when `S^j N ≥ B > 0`. -/
private lemma sum_log_one_add_inv_three_le_be {r N : ℕ} {B : ℝ} (hB : 0 < B)
    (hmin : ∀ j < r, B ≤ (syracuseIter j N : ℝ)) :
    0 ≤ ∑ j ∈ Finset.range r, Real.log (1 + 1 / (3 * (syracuseIter j N : ℝ))) ∧
      ∑ j ∈ Finset.range r, Real.log (1 + 1 / (3 * (syracuseIter j N : ℝ))) ≤ (r : ℝ) / (3 * B) := by
  constructor
  · refine Finset.sum_nonneg fun j hj => Real.log_nonneg ?_
    have hBj : B ≤ (syracuseIter j N : ℝ) := hmin j (Finset.mem_range.mp hj)
    have hpos : (0 : ℝ) < (syracuseIter j N : ℝ) := lt_of_lt_of_le hB hBj
    have : (0 : ℝ) ≤ 1 / (3 * (syracuseIter j N : ℝ)) := by positivity
    linarith only [this]
  · calc ∑ j ∈ Finset.range r, Real.log (1 + 1 / (3 * (syracuseIter j N : ℝ)))
        ≤ ∑ _j ∈ Finset.range r, (1 / (3 * B)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hBj : B ≤ (syracuseIter j N : ℝ) := hmin j (Finset.mem_range.mp hj)
          have hpos : (0 : ℝ) < (syracuseIter j N : ℝ) := lt_of_lt_of_le hB hBj
          have hlog := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (3 * (syracuseIter j N : ℝ)) by positivity)
          have hdiv : 1 / (3 * (syracuseIter j N : ℝ)) ≤ 1 / (3 * B) :=
            one_div_le_one_div_of_le (by positivity) (by linarith only [hBj])
          linarith only [hlog, hdiv]
      _ = (r : ℝ) / (3 * B) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- Helper: `|gaussianCDF (x - δ) - gaussianCDF x| ≤ δ` for `δ ≥ 0`. -/
private lemma gaussianCDF_sub_le_be (x : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    |gaussianCDF (x - δ) - gaussianCDF x| ≤ δ := by
  have h1 := gaussianCDF_lipschitz (x - δ) x
  have h2 : |(x - δ) - x| = δ := by rw [show (x - δ) - x = -δ by ring, abs_neg, abs_of_nonneg hδ]
  rw [h2] at h1
  have hpi : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_le_sqrt (by linarith only [Real.pi_gt_three])
  have hdiv : δ / Real.sqrt (2 * Real.pi) ≤ δ := div_le_self hδ hpi
  have hrw : 1 / Real.sqrt (2 * Real.pi) * δ = δ / Real.sqrt (2 * Real.pi) := by ring
  linarith only [h1, hdiv, hrw]

/-- Helper: for any `M > 0` and `γ > 0`, there is `X₀ ≥ 2` such that `M * (log X)^2 ≤ X^γ` for all `X ≥ X₀`. -/
private lemma exists_const_mul_log_sq_le_rpow_be {M γ : ℝ} (hM : 0 < M) (hγ : 0 < γ) :
    ∃ X₀ : ℕ, 2 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X → M * (Real.log (X : ℝ)) ^ 2 ≤ (X : ℝ) ^ γ := by
  obtain ⟨X₀_p, hX₀_p, hpow⟩ := exists_log_pow_le_rpow_be (δ := γ / 2) (by positivity) 2 (by norm_num)
  set X₀ : ℕ := max X₀_p (max 2 (Nat.ceil (M ^ (2 / γ)) + 1))
  refine ⟨X₀, le_trans (le_max_left _ _) (le_max_right _ _), fun X hX => ?_⟩
  have hX2 : 2 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hbd := hpow X (le_trans (le_max_left _ _) hX)
  have hlog_sq : (Real.log (X : ℝ)) ^ 2 ≤ (X : ℝ) ^ (γ / 2) := by
    have h1 : (Real.log (X : ℝ)) ^ 2 ≤ (Real.log (X : ℝ) + 3) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hlogX_pos) (by linarith only [hlogX_pos]) 2
    have h2 : (X : ℝ) ^ (γ / 2) / 64 ≤ (X : ℝ) ^ (γ / 2) := by
      have : 0 < (X : ℝ) ^ (γ / 2) := Real.rpow_pos_of_pos hX_pos (γ / 2)
      linarith only [this]
    linarith only [h1, hbd, h2]
  have hM_le : M ≤ (X : ℝ) ^ (γ / 2) := by
    have hX_ge : M ^ (2 / γ) ≤ (X : ℝ) := by
      have hnat : Nat.ceil (M ^ (2 / γ)) ≤ X :=
        le_trans (by omega) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hX))
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast hnat)
    have hrp := Real.rpow_le_rpow (by positivity) hX_ge (show 0 ≤ γ / 2 by positivity)
    rw [← Real.rpow_mul (le_of_lt hM), show (2 / γ) * (γ / 2) = 1 by field_simp [ne_of_gt hγ],
      Real.rpow_one] at hrp
    exact hrp
  have hsplit : (X : ℝ) ^ γ = (X : ℝ) ^ (γ / 2) * (X : ℝ) ^ (γ / 2) := by
    rw [← Real.rpow_add hX_pos]; ring_nf
  rw [hsplit]
  exact mul_le_mul hM_le hlog_sq (by positivity) (by positivity)

/-- **Unconditional Sharp Berry–Esseen for Compressed `T^k` Log-Height (`4.82×` Past Terras)**:
sharp leading constant `1 / √(2 π)` for `log(T^k n) - log n` on `[1, X]`! -/
theorem compressed_logHeight_berry_esseen_Icc {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 2 / Real.log (4 / 3 : ℝ)) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
      ∀ {X k : ℕ}, 2 ≤ X → 1 ≤ k → k ≤ ⌊c * Real.log (X : ℝ)⌋₊ →
        ∀ x : ℝ,
          |probIcc X (fun n => Real.log (compIter k n : ℝ) - Real.log (n : ℝ) ≤
              (k : ℝ) * (Real.log (3 / 4 : ℝ) / 2) + x * ((Real.sqrt (k : ℝ) / 2) * Real.log 3)) -
            gaussianCDF x| ≤
            1 / Real.sqrt (2 * Real.pi * (k : ℝ)) + C / (k : ℝ) + K * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog34_eq : Real.log (3 / 4 : ℝ) = Real.log 3 - 2 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num,
      Real.log_pow, Nat.cast_ofNat]
  set c_m : ℝ := (c / 2 + 1 / Real.log (4 / 3 : ℝ)) / 2
  have hc2_lt : c / 2 < 1 / Real.log (4 / 3 : ℝ) := by
    have : 2 / Real.log (4 / 3 : ℝ) = 2 * (1 / Real.log (4 / 3 : ℝ)) := by ring
    linarith only [hclt, this]
  have hc2_lt_cm : c / 2 < c_m := by dsimp only [c_m]; linarith only [hc2_lt]
  have hcm_pos : 0 < c_m := by linarith only [hc0, hc2_lt_cm]
  have hcm_lt : c_m < 1 / Real.log (4 / 3 : ℝ) := by dsimp only [c_m]; linarith only [hc2_lt]
  obtain ⟨C_cnt, K_cnt, hCcnt, hKcnt, hbe_cnt⟩ := compressed_oddCount_berry_esseen_Icc hc0 hclt
  obtain ⟨K_tv, hKtv, htv⟩ := compressed_cdf_tv_coupling_Icc hc0 hclt
  obtain ⟨K_orb, hKorb, γ, hγ, horb⟩ := probIcc_min_orbit_ge_be hcm_pos hcm_lt
  set M_rem : ℝ := 2 * c ^ 2 / (3 * Real.log 3) + 1
  obtain ⟨X₀_rem, _, hrem_pow⟩ := exists_const_mul_log_sq_le_rpow_be (M := M_rem) (by dsimp only [M_rem]; positivity) hγ
  set α' : ℝ := (c / c_m + 2) / 2
  have hc_div_lt2 : c / c_m < 2 := by rw [div_lt_iff₀ hcm_pos]; linarith only [hc2_lt_cm]
  have hα'_pos : 0 < α' := by dsimp only [α']; positivity
  have hα'_lt2 : α' < 2 := by dsimp only [α']; linarith only [hc_div_lt2]
  have hgap_pos : 0 < α' * c_m - c := by
    have h1 : c / c_m < α' := by dsimp only [α']; linarith only [hc_div_lt2]
    have h2 := (div_lt_iff₀ hcm_pos).mp h1; linarith only [h2]
  set γ_tail : ℝ := ((2 - α') / 4) ^ 2 * (c_m / 2)
  have hγ_tail_pos : 0 < γ_tail := by
    have h2a : 0 < 2 - α' := by linarith only [hα'_lt2]
    dsimp only [γ_tail]; positivity
  set L_req : ℝ := max (2 / c_m) (α' / (α' * c_m - c))
  set X₁ : ℕ := max X₀_rem (max 2 (Nat.ceil (Real.exp L_req) + 1))
  set K_bad : ℝ := K_orb + K_tv + 2 / γ_tail ^ 2
  set C_small : ℝ := 2 * (Real.log (X₁ : ℝ)) ^ 2
  refine ⟨C_cnt + 1, max (K_cnt + K_bad) (max C_small 1), by positivity,
    lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) (le_max_right _ _)),
    fun {X k} hX hk1 hk x => ?_⟩
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  by_cases hsmall : X < X₁
  · have hdiff_le : |probIcc X (fun n => Real.log (compIter k n : ℝ) - Real.log (n : ℝ) ≤
        (k : ℝ) * (Real.log (3 / 4 : ℝ) / 2) + x * ((Real.sqrt (k : ℝ) / 2) * Real.log 3)) -
        gaussianCDF x| ≤ 2 := by
      have hp0 := probIcc_nonneg X (fun n => Real.log (compIter k n : ℝ) - Real.log (n : ℝ) ≤
        (k : ℝ) * (Real.log (3 / 4 : ℝ) / 2) + x * ((Real.sqrt (k : ℝ) / 2) * Real.log 3))
      have hp1 := probIcc_le_one X (fun n => Real.log (compIter k n : ℝ) - Real.log (n : ℝ) ≤
        (k : ℝ) * (Real.log (3 / 4 : ℝ) / 2) + x * ((Real.sqrt (k : ℝ) / 2) * Real.log 3))
      have hg := gaussianCDF_pos_and_lt_one x
      exact abs_le.mpr ⟨by linarith only [hp0, hg.2], by linarith only [hp1, hg.1]⟩
    have hlog_le : Real.log (X : ℝ) ≤ Real.log (X₁ : ℝ) :=
      Real.log_le_log hX_pos (by exact_mod_cast le_of_lt hsmall)
    have hpow_le : (Real.log (X : ℝ)) ^ 2 ≤ (Real.log (X₁ : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hlogX_pos) hlog_le 2
    have hrpow : (Real.log (X : ℝ)) ^ (-(2 : ℝ)) = 1 / (Real.log (X : ℝ)) ^ 2 := by
      rw [Real.rpow_neg (le_of_lt hlogX_pos), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, one_div]
    rw [hrpow]
    have h2 : (2 : ℝ) ≤ C_small * (1 / (Real.log (X : ℝ)) ^ 2) := by
      dsimp only [C_small]; rw [mul_one_div, le_div_iff₀ (pow_pos hlogX_pos 2)]; linarith only [hpow_le]
    have hCge : C_small ≤ max (K_cnt + K_bad) (max C_small 1) := le_trans (le_max_left _ _) (le_max_right _ _)
    have hmon := mul_le_mul_of_nonneg_right hCge (show (0 : ℝ) ≤ 1 / (Real.log (X : ℝ)) ^ 2 by positivity)
    have hnn1 : 0 ≤ 1 / Real.sqrt (2 * Real.pi * (k : ℝ)) := by positivity
    have hnn2 : 0 ≤ (C_cnt + 1) / (k : ℝ) := by positivity
    linarith only [hdiff_le, h2, hmon, hnn1, hnn2]
  · push Not at hsmall
    have hupper : probIcc X (fun n => Real.log (compIter k n : ℝ) - Real.log (n : ℝ) ≤
          (k : ℝ) * (Real.log (3 / 4 : ℝ) / 2) + x * ((Real.sqrt (k : ℝ) / 2) * Real.log 3)) ≤
        probIcc X (fun n => (compOddCount k n : ℝ) ≤ (k : ℝ) / 2 + x * (Real.sqrt (k : ℝ) / 2)) := by
      refine probIcc_mono X fun n hn hle => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hlog_eq := log_compIter_eq (k := k) hn1
      have hrem_nn : 0 ≤ ∑ j ∈ Finset.range (compOddCount k n),
          Real.log (1 + 1 / (3 * (syracuseIter j (stripTwos n) : ℝ))) := by
        refine Finset.sum_nonneg fun j _ => Real.log_nonneg ?_
        have hodd : Odd (stripTwos n) := Nat.odd_iff.mpr (stripTwos_mod_two hn1)
        have hs : (0 : ℝ) < (syracuseIter j (stripTwos n) : ℝ) :=
          Nat.cast_pos.mpr (syracuseIter_pos_of_odd hodd)
        have : (0 : ℝ) ≤ 1 / (3 * (syracuseIter j (stripTwos n) : ℝ)) := by positivity
        linarith only [this]
      rw [hlog_eq, hlog34_eq] at hle
      nlinarith only [hle, hrem_nn, hlog3_pos]
    set m_max : ℕ := ⌊c_m * Real.log (X : ℝ)⌋₊
    set G : ℕ → Prop := fun n =>
      compOddCount k n ≤ m_max ∧ ¬ (∃ j ≤ m_max, (syracuseIter j (stripTwos n) : ℝ) < (X : ℝ) ^ γ)
    have hbad_le : probIcc X (fun n => ¬ G n) ≤ K_bad * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
      have hsub : probIcc X (fun n => ¬ G n) ≤
          probIcc X (fun n => ¬ (compOddCount k n ≤ m_max)) +
          probIcc X (fun n => ∃ j ≤ m_max, (syracuseIter j (stripTwos n) : ℝ) < (X : ℝ) ^ γ) := by
        have h1 : probIcc X (fun n => ¬ G n) ≤
            probIcc X (fun n => ¬ (compOddCount k n ≤ m_max) ∨
              (∃ j ≤ m_max, (syracuseIter j (stripTwos n) : ℝ) < (X : ℝ) ^ γ)) :=
          probIcc_mono X fun n _ hn => by dsimp only [G] at hn; tauto
        exact le_trans h1 (probIcc_or_le_be X _ _)
      have horb_bd := horb hX (le_rfl : m_max ≤ ⌊c_m * Real.log (X : ℝ)⌋₊)
      have htail_prob : probIcc X (fun n => ¬ (compOddCount k n ≤ m_max)) ≤
          (K_tv + 2 / γ_tail ^ 2) * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
        rw [probIcc_compl_be hX1]
        have htv_mmax := htv hX hk1 hk (m_max : ℝ)
        have hcongr : probIcc X (fun n => (compOddCount k n : ℝ) ≤ (m_max : ℝ)) =
            probIcc X (fun n => compOddCount k n ≤ m_max) :=
          probIcc_congr X fun n _ => by exact_mod_cast Iff.rfl
        rw [hcongr, compOddCDF_eq_filter_be (Nat.cast_nonneg m_max), Nat.floor_natCast] at htv_mmax
        have hlogX_ge : L_req ≤ Real.log (X : ℝ) := by
          have h1 : Real.exp L_req ≤ (X : ℝ) := by
            have hnat : Nat.ceil (Real.exp L_req) ≤ X :=
              le_trans (by omega) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hsmall))
            exact le_trans (Nat.le_ceil _) (by exact_mod_cast hnat)
          have h2 := Real.log_le_log (Real.exp_pos L_req) h1
          rwa [Real.log_exp] at h2
        have hcm_ge2 : 2 ≤ c_m * Real.log (X : ℝ) := by
          have h1 : 2 / c_m ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hlogX_ge
          have h2 := (div_le_iff₀ hcm_pos).mp h1; linarith only [h2]
        have hmmax_ge_half : (c_m / 2) * Real.log (X : ℝ) ≤ (m_max : ℝ) := by
          have h1 : c_m * Real.log (X : ℝ) - 1 < (m_max : ℝ) := Nat.sub_one_lt_floor _
          linarith only [h1, hcm_ge2]
        have hmmax_ge1 : 1 ≤ m_max := by
          have h1 : (1 : ℝ) ≤ (m_max : ℝ) := by linarith only [hmmax_ge_half, hcm_ge2]
          exact_mod_cast h1
        have hk_le_αm : (k : ℝ) ≤ α' * (m_max : ℝ) := by
          have hkR : (k : ℝ) ≤ c * Real.log (X : ℝ) :=
            le_trans (Nat.cast_le.mpr hk) (Nat.floor_le (by positivity))
          have hreq : α' / (α' * c_m - c) ≤ Real.log (X : ℝ) := le_trans (le_max_right _ _) hlogX_ge
          have hgap : α' ≤ (α' * c_m - c) * Real.log (X : ℝ) := by
            have := (div_le_iff₀ hgap_pos).mp hreq; linarith only [this]
          have hfl : c_m * Real.log (X : ℝ) - 1 ≤ (m_max : ℝ) := le_of_lt (Nat.sub_one_lt_floor _)
          have hmul := mul_le_mul_of_nonneg_left hfl (le_of_lt hα'_pos)
          linarith only [hkR, hgap, hmul]
        have htail_cdf : 1 - compOddCDF k m_max ≤ (2 / γ_tail ^ 2) * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
          have hid := sum_comp_renewal_cdf_be hk1 m_max
          have h1sub : 1 - compOddCDF k m_max =
              ∑ v ∈ Finset.range k, (1 / (2 : ℝ) ^ (v + 1)) * syrSumLaw m_max (fun S => v + S < k) := by
            linarith only [hid]
          rw [h1sub]
          have hle_sum : ∑ v ∈ Finset.range k, (1 / (2 : ℝ) ^ (v + 1)) * syrSumLaw m_max (fun S => v + S < k) ≤
              syrSumLaw m_max (fun S => S < k) := by
            calc _ ≤ ∑ v ∈ Finset.range k, (1 / (2 : ℝ) ^ (v + 1)) * syrSumLaw m_max (fun S => S < k) :=
                  Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
                    (syrSumLaw_mono m_max fun S hS => by omega) (by positivity)
              _ = (1 - 1 / (2 : ℝ) ^ k) * syrSumLaw m_max (fun S => S < k) := by
                  rw [← Finset.sum_mul, sum_inv_two_pow_succ_be]
              _ ≤ 1 * syrSumLaw m_max (fun S => S < k) :=
                  mul_le_mul_of_nonneg_right (by linarith only [show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ k by positivity])
                    (syrSumLaw_nonneg m_max _)
              _ = syrSumLaw m_max (fun S => S < k) := one_mul _
          have hexp := syrSumLaw_lower_tail_exp hα'_pos hα'_lt2 hmmax_ge1 hk_le_αm
          have hexp2 : Real.exp (-(((2 - α') / 4) ^ 2 * (m_max : ℝ))) ≤
              Real.exp (-(γ_tail * Real.log (X : ℝ))) := by
            apply Real.exp_le_exp.mpr
            have hmul := mul_le_mul_of_nonneg_left hmmax_ge_half (show (0 : ℝ) ≤ ((2 - α') / 4) ^ 2 by positivity)
            dsimp only [γ_tail]; linarith only [hmul]
          exact le_trans hle_sum (le_trans hexp (le_trans hexp2 (exp_neg_mul_le_rpow_neg_two_be hγ_tail_pos hlogX_pos)))
        have habs := (abs_le.mp htv_mmax).1
        have hsum : K_tv * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) + (2 / γ_tail ^ 2) * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) =
            (K_tv + 2 / γ_tail ^ 2) * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by ring
        linarith only [habs, htail_cdf, hsum]
      have hcomb : (K_tv + 2 / γ_tail ^ 2) * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) +
          K_orb * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) = K_bad * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
        dsimp only [K_bad]; ring
      linarith only [hsub, htail_prob, horb_bd, hcomb]
    have hrem_small : (k : ℝ) / (3 * (X : ℝ) ^ γ) ≤ ((Real.sqrt (k : ℝ) / 2) * Real.log 3) / (k : ℝ) := by
      have hrem_bd := hrem_pow X (le_trans (le_max_left _ _) hsmall)
      have hkR : (k : ℝ) ≤ c * Real.log (X : ℝ) :=
        le_trans (Nat.cast_le.mpr hk) (Nat.floor_le (by positivity))
      have hk2_le : (k : ℝ) ^ 2 ≤ c ^ 2 * (Real.log (X : ℝ)) ^ 2 := by
        have := pow_le_pow_left₀ (le_of_lt hk_pos) hkR 2; rwa [mul_pow] at this
      have hrtk_ge1 : (1 : ℝ) ≤ Real.sqrt (k : ℝ) := by
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (k : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hk1)
      have hXγ_pos : 0 < (X : ℝ) ^ γ := Real.rpow_pos_of_pos hX_pos γ
      have hkey : (k : ℝ) ^ 2 ≤ (3 * Real.log 3 / 2) * (X : ℝ) ^ γ := by
        have h1 : (2 * c ^ 2 / (3 * Real.log 3)) * (Real.log (X : ℝ)) ^ 2 ≤ (X : ℝ) ^ γ :=
          le_trans (mul_le_mul_of_nonneg_right (by dsimp only [M_rem]; linarith only []) (by positivity)) hrem_bd
        have hmul := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 3 * Real.log 3 / 2 by positivity)
        have hsimp : (3 * Real.log 3 / 2) * ((2 * c ^ 2 / (3 * Real.log 3)) * (Real.log (X : ℝ)) ^ 2) =
            c ^ 2 * (Real.log (X : ℝ)) ^ 2 := by field_simp [ne_of_gt hlog3_pos]
        linarith only [hk2_le, hmul, hsimp]
      rw [div_le_div_iff₀ (by positivity) hk_pos]
      nlinarith only [hkey, hrtk_ge1, hXγ_pos, hlog3_pos]
    have hlower : probIcc X (fun n => (compOddCount k n : ℝ) ≤ (k : ℝ) / 2 + (x - 1 / (k : ℝ)) * (Real.sqrt (k : ℝ) / 2)) -
        probIcc X (fun n => ¬ G n) ≤
        probIcc X (fun n => Real.log (compIter k n : ℝ) - Real.log (n : ℝ) ≤
          (k : ℝ) * (Real.log (3 / 4 : ℝ) / 2) + x * ((Real.sqrt (k : ℝ) / 2) * Real.log 3)) := by
      refine probIcc_sub_bad_le_be hX1 fun n hn hcnt hG => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hlog_eq := log_compIter_eq (k := k) hn1
      have hmin : ∀ j < compOddCount k n, (X : ℝ) ^ γ ≤ (syracuseIter j (stripTwos n) : ℝ) := by
        intro j hj
        by_contra hlt
        push Not at hlt
        exact hG.2 ⟨j, le_trans (le_of_lt hj) hG.1, hlt⟩
      have hrem_bd := (sum_log_one_add_inv_three_le_be (Real.rpow_pos_of_pos hX_pos γ) hmin).2
      have hcnt_le_k : (compOddCount k n : ℝ) ≤ (k : ℝ) := by exact_mod_cast compOddCount_le_be k n
      have hrem_le : ∑ j ∈ Finset.range (compOddCount k n),
            Real.log (1 + 1 / (3 * (syracuseIter j (stripTwos n) : ℝ))) ≤
          ((Real.sqrt (k : ℝ) / 2) * Real.log 3) / (k : ℝ) :=
        le_trans hrem_bd (le_trans (div_le_div_of_nonneg_right hcnt_le_k (by positivity)) hrem_small)
      rw [hlog_eq, hlog34_eq]
      have hmul := mul_le_mul_of_nonneg_right hcnt (le_of_lt hlog3_pos)
      have heq : ((k : ℝ) / 2 + (x - 1 / (k : ℝ)) * (Real.sqrt (k : ℝ) / 2)) * Real.log 3 - (k : ℝ) * Real.log 2 +
          ((Real.sqrt (k : ℝ) / 2) * Real.log 3) / (k : ℝ) =
          (k : ℝ) * ((Real.log 3 - 2 * Real.log 2) / 2) + x * ((Real.sqrt (k : ℝ) / 2) * Real.log 3) := by ring
      linarith only [hmul, hrem_le, heq]
    have hbe_hi := hbe_cnt hX hk1 hk x
    have hbe_lo := hbe_cnt hX hk1 hk (x - 1 / (k : ℝ))
    have hlip := gaussianCDF_sub_le_be x (show (0 : ℝ) ≤ 1 / (k : ℝ) by positivity)
    have hK_ge : K_cnt + K_bad ≤ max (K_cnt + K_bad) (max C_small 1) := le_max_left _ _
    have hmon := mul_le_mul_of_nonneg_right hK_ge (show (0 : ℝ) ≤ (Real.log (X : ℝ)) ^ (-(2 : ℝ)) by positivity)
    have hCsum : C_cnt / (k : ℝ) + 1 / (k : ℝ) = (C_cnt + 1) / (k : ℝ) := by ring
    have hKsum : K_cnt * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) + K_bad * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) =
        (K_cnt + K_bad) * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by ring
    have hhi_abs := (abs_le.mp hbe_hi).2
    have hlo_abs := (abs_le.mp hbe_lo).1
    have hlip_lo := (abs_le.mp hlip).1
    have hKbad_nn : 0 ≤ K_bad * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by positivity
    have h1k_nn : 0 ≤ 1 / (k : ℝ) := by positivity
    exact abs_le.mpr ⟨by linarith only [hlower, hbad_le, hlo_abs, hlip_lo, hCsum, hKsum, hmon],
      by linarith only [hupper, hhi_abs, hCsum, hKsum, hmon, hKbad_nn, h1k_nn]⟩

/-- **Unconditional Sharp Berry–Esseen for Syracuse `S^k` Log-Height (`4.82×` Past Terras)**:
sharp leading constant `1 / (2 √π)` for `log(S^k(stripTwos n)) - log(stripTwos n)` on `[1, X]`! -/
theorem syracuse_logHeight_berry_esseen_Icc {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ)) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
      ∀ {X k : ℕ}, 2 ≤ X → 1 ≤ k → k ≤ ⌊c * Real.log (X : ℝ)⌋₊ →
        ∀ x : ℝ,
          |probIcc X (fun n => Real.log (syracuseIter k (stripTwos n) : ℝ) - Real.log (stripTwos n : ℝ) ≤
              (k : ℝ) * Real.log (3 / 4 : ℝ) + x * (Real.sqrt (2 * (k : ℝ)) * Real.log 2)) -
            gaussianCDF x| ≤
            1 / (2 * Real.sqrt (Real.pi * (k : ℝ))) + C / (k : ℝ) + K * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog34_eq : Real.log (3 / 4 : ℝ) = Real.log 3 - 2 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num,
      Real.log_pow, Nat.cast_ofNat]
  obtain ⟨C_cnt, K_cnt, hCcnt, hKcnt, hbe_cnt⟩ := syracuse_valSum_berry_esseen_Icc hc0 hclt
  obtain ⟨K_orb, hKorb, γ, hγ, horb⟩ := probIcc_min_orbit_ge_be hc0 hclt
  set M_rem : ℝ := c ^ 2 / (3 * Real.log 2) + 1
  obtain ⟨X₁, _, hrem_pow⟩ := exists_const_mul_log_sq_le_rpow_be (M := M_rem) (by dsimp only [M_rem]; positivity) hγ
  set C_small : ℝ := 2 * (Real.log (X₁ : ℝ)) ^ 2
  refine ⟨C_cnt + 2, max (K_cnt + K_orb) (max C_small 1), by positivity,
    lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) (le_max_right _ _)),
    fun {X k} hX hk1 hk x => ?_⟩
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hσ_pos : 0 < Real.sqrt (2 * (k : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  by_cases hsmall : X < X₁
  · have hdiff_le : |probIcc X (fun n => Real.log (syracuseIter k (stripTwos n) : ℝ) - Real.log (stripTwos n : ℝ) ≤
        (k : ℝ) * Real.log (3 / 4 : ℝ) + x * (Real.sqrt (2 * (k : ℝ)) * Real.log 2)) -
        gaussianCDF x| ≤ 2 := by
      have hp0 := probIcc_nonneg X (fun n => Real.log (syracuseIter k (stripTwos n) : ℝ) - Real.log (stripTwos n : ℝ) ≤
        (k : ℝ) * Real.log (3 / 4 : ℝ) + x * (Real.sqrt (2 * (k : ℝ)) * Real.log 2))
      have hp1 := probIcc_le_one X (fun n => Real.log (syracuseIter k (stripTwos n) : ℝ) - Real.log (stripTwos n : ℝ) ≤
        (k : ℝ) * Real.log (3 / 4 : ℝ) + x * (Real.sqrt (2 * (k : ℝ)) * Real.log 2))
      have hg := gaussianCDF_pos_and_lt_one x
      exact abs_le.mpr ⟨by linarith only [hp0, hg.2], by linarith only [hp1, hg.1]⟩
    have hlog_le : Real.log (X : ℝ) ≤ Real.log (X₁ : ℝ) :=
      Real.log_le_log hX_pos (by exact_mod_cast le_of_lt hsmall)
    have hpow_le : (Real.log (X : ℝ)) ^ 2 ≤ (Real.log (X₁ : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hlogX_pos) hlog_le 2
    have hrpow : (Real.log (X : ℝ)) ^ (-(2 : ℝ)) = 1 / (Real.log (X : ℝ)) ^ 2 := by
      rw [Real.rpow_neg (le_of_lt hlogX_pos), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, one_div]
    rw [hrpow]
    have h2 : (2 : ℝ) ≤ C_small * (1 / (Real.log (X : ℝ)) ^ 2) := by
      dsimp only [C_small]; rw [mul_one_div, le_div_iff₀ (pow_pos hlogX_pos 2)]; linarith only [hpow_le]
    have hCge : C_small ≤ max (K_cnt + K_orb) (max C_small 1) := le_trans (le_max_left _ _) (le_max_right _ _)
    have hmon := mul_le_mul_of_nonneg_right hCge (show (0 : ℝ) ≤ 1 / (Real.log (X : ℝ)) ^ 2 by positivity)
    have hnn1 : 0 ≤ 1 / (2 * Real.sqrt (Real.pi * (k : ℝ))) := by positivity
    have hnn2 : 0 ≤ (C_cnt + 2) / (k : ℝ) := by positivity
    linarith only [hdiff_le, h2, hmon, hnn1, hnn2]
  · push Not at hsmall
    -- Upper bound: `event` implies `¬ (S_k < 2k - x * √(2k))`:
    set y₁ : ℝ := 2 * (k : ℝ) - x * Real.sqrt (2 * (k : ℝ))
    obtain ⟨δ₁, hδ₁_pos, hδ₁_le, hδ₁_iff⟩ := nat_lt_iff_le_sub_eps_be y₁ (show 0 < Real.sqrt (2 * (k : ℝ)) / (k : ℝ) by positivity)
    have hupper : probIcc X (fun n => Real.log (syracuseIter k (stripTwos n) : ℝ) - Real.log (stripTwos n : ℝ) ≤
          (k : ℝ) * Real.log (3 / 4 : ℝ) + x * (Real.sqrt (2 * (k : ℝ)) * Real.log 2)) ≤
        1 - probIcc X (fun n => ((syracuseVals k (stripTwos n)).sum : ℝ) ≤
          2 * (k : ℝ) + (-x - δ₁ / Real.sqrt (2 * (k : ℝ))) * Real.sqrt (2 * (k : ℝ))) := by
      rw [← probIcc_compl_be hX1]
      refine probIcc_mono X fun n hn hle => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hodd : Odd (stripTwos n) := Nat.odd_iff.mpr (stripTwos_mod_two hn1)
      have hlin := log_syracuseIter_ge_linear (k := k) hodd
      have hgt : y₁ ≤ ((syracuseVals k (stripTwos n)).sum : ℝ) := by
        rw [hlog34_eq] at hle
        dsimp only [y₁]
        nlinarith only [hle, hlin, hlog2_pos]
      intro hbad
      have hy_eq : 2 * (k : ℝ) + (-x - δ₁ / Real.sqrt (2 * (k : ℝ))) * Real.sqrt (2 * (k : ℝ)) = y₁ - δ₁ := by
        dsimp only [y₁]; field_simp [ne_of_gt hσ_pos]; ring
      rw [hy_eq] at hbad
      have hlt : ((syracuseVals k (stripTwos n)).sum : ℝ) < y₁ := (hδ₁_iff _).mpr hbad
      linarith only [hgt, hlt]
    -- Lower bound: on good event `G(n)` (`∀ j ≤ k, S^j(stripTwos n) ≥ X^γ`), `rem ≤ (√(2k) * log 2) / k`!
    set G : ℕ → Prop := fun n => ¬ (∃ j ≤ k, (syracuseIter j (stripTwos n) : ℝ) < (X : ℝ) ^ γ)
    have hbad_le : probIcc X (fun n => ¬ G n) ≤ K_orb * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
      have hcongr : probIcc X (fun n => ¬ G n) =
          probIcc X (fun n => ∃ j ≤ k, (syracuseIter j (stripTwos n) : ℝ) < (X : ℝ) ^ γ) :=
        probIcc_congr X fun n _ => by dsimp only [G]; exact not_not
      rw [hcongr]
      exact horb hX hk
    have hrem_small : (k : ℝ) / (3 * (X : ℝ) ^ γ) ≤ (Real.sqrt (2 * (k : ℝ)) * Real.log 2) / (k : ℝ) := by
      have hrem_bd := hrem_pow X hsmall
      have hkR : (k : ℝ) ≤ c * Real.log (X : ℝ) :=
        le_trans (Nat.cast_le.mpr hk) (Nat.floor_le (by positivity))
      have hk2_le : (k : ℝ) ^ 2 ≤ c ^ 2 * (Real.log (X : ℝ)) ^ 2 := by
        have := pow_le_pow_left₀ (le_of_lt hk_pos) hkR 2; rwa [mul_pow] at this
      have hσ_ge1 : (1 : ℝ) ≤ Real.sqrt (2 * (k : ℝ)) := by
        have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (2 * (k : ℝ)) := Real.sqrt_le_sqrt (by linarith only [hk1R])
      have hXγ_pos : 0 < (X : ℝ) ^ γ := Real.rpow_pos_of_pos hX_pos γ
      have hkey : (k : ℝ) ^ 2 ≤ (3 * Real.log 2) * (X : ℝ) ^ γ := by
        have h1 : (c ^ 2 / (3 * Real.log 2)) * (Real.log (X : ℝ)) ^ 2 ≤ (X : ℝ) ^ γ :=
          le_trans (mul_le_mul_of_nonneg_right (by dsimp only [M_rem]; linarith only []) (by positivity)) hrem_bd
        have hmul := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 3 * Real.log 2 by positivity)
        have hsimp : (3 * Real.log 2) * ((c ^ 2 / (3 * Real.log 2)) * (Real.log (X : ℝ)) ^ 2) =
            c ^ 2 * (Real.log (X : ℝ)) ^ 2 := by field_simp [ne_of_gt hlog2_pos]
        linarith only [hk2_le, hmul, hsimp]
      rw [div_le_div_iff₀ (by positivity) hk_pos]
      nlinarith only [hkey, hσ_ge1, hXγ_pos, hlog2_pos]
    set y₂ : ℝ := 2 * (k : ℝ) - (x - 1 / (k : ℝ)) * Real.sqrt (2 * (k : ℝ))
    obtain ⟨δ₂, hδ₂_pos, hδ₂_le, hδ₂_iff⟩ := nat_lt_iff_le_sub_eps_be y₂ (show 0 < Real.sqrt (2 * (k : ℝ)) / (k : ℝ) by positivity)
    have hlower : (1 - probIcc X (fun n => ((syracuseVals k (stripTwos n)).sum : ℝ) ≤
          2 * (k : ℝ) + (-(x - 1 / (k : ℝ)) - δ₂ / Real.sqrt (2 * (k : ℝ))) * Real.sqrt (2 * (k : ℝ)))) -
        probIcc X (fun n => ¬ G n) ≤
        probIcc X (fun n => Real.log (syracuseIter k (stripTwos n) : ℝ) - Real.log (stripTwos n : ℝ) ≤
          (k : ℝ) * Real.log (3 / 4 : ℝ) + x * (Real.sqrt (2 * (k : ℝ)) * Real.log 2)) := by
      rw [← probIcc_compl_be hX1]
      refine probIcc_sub_bad_le_be hX1 fun n hn hnot hG => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hodd : Odd (stripTwos n) := Nat.odd_iff.mpr (stripTwos_mod_two hn1)
      have hmin : ∀ j < k, (X : ℝ) ^ γ ≤ (syracuseIter j (stripTwos n) : ℝ) := by
        intro j hj
        by_contra hlt
        push Not at hlt
        exact hG ⟨j, le_of_lt hj, hlt⟩
      have hlin := (log_syracuseIter_approx hodd (Real.rpow_pos_of_pos hX_pos γ) hmin).2
      have hge_y₂ : y₂ ≤ ((syracuseVals k (stripTwos n)).sum : ℝ) := by
        by_contra hlt
        push Not at hlt
        have hle := (hδ₂_iff _).mp hlt
        have hy_eq : 2 * (k : ℝ) + (-(x - 1 / (k : ℝ)) - δ₂ / Real.sqrt (2 * (k : ℝ))) * Real.sqrt (2 * (k : ℝ)) =
            y₂ - δ₂ := by dsimp only [y₂]; field_simp [ne_of_gt hσ_pos]; ring
        rw [← hy_eq] at hle
        exact hnot hle
      rw [hlog34_eq]
      have hmul := mul_le_mul_of_nonneg_right hge_y₂ (le_of_lt hlog2_pos)
      dsimp only [y₂] at hmul
      have heq : (k : ℝ) * Real.log 3 - (2 * (k : ℝ) - (x - 1 / (k : ℝ)) * Real.sqrt (2 * (k : ℝ))) * Real.log 2 +
          (Real.sqrt (2 * (k : ℝ)) * Real.log 2) / (k : ℝ) =
          (k : ℝ) * (Real.log 3 - 2 * Real.log 2) + x * (Real.sqrt (2 * (k : ℝ)) * Real.log 2) := by ring
      linarith only [hlin, hrem_small, hmul, heq]
    -- Evaluate both sides via `syracuse_valSum_berry_esseen_Icc` + `gaussianCDF_neg` + `gaussianCDF_sub_le_be`:
    have hbe₁ := hbe_cnt hX hk1 hk (-x - δ₁ / Real.sqrt (2 * (k : ℝ)))
    have hbe₂ := hbe_cnt hX hk1 hk (-(x - 1 / (k : ℝ)) - δ₂ / Real.sqrt (2 * (k : ℝ)))
    have hδ₁_div : δ₁ / Real.sqrt (2 * (k : ℝ)) ≤ 1 / (k : ℝ) := by
      rw [div_le_div_iff₀ hσ_pos hk_pos]
      have := (le_div_iff₀ hk_pos).mp hδ₁_le
      linarith only [this]
    have hδ₂_div : δ₂ / Real.sqrt (2 * (k : ℝ)) ≤ 1 / (k : ℝ) := by
      rw [div_le_div_iff₀ hσ_pos hk_pos]
      have := (le_div_iff₀ hk_pos).mp hδ₂_le
      linarith only [this]
    have hlip₁ := gaussianCDF_sub_le_be (-x) (show (0 : ℝ) ≤ δ₁ / Real.sqrt (2 * (k : ℝ)) by positivity)
    have hlip₂ : |gaussianCDF (-(x - 1 / (k : ℝ)) - δ₂ / Real.sqrt (2 * (k : ℝ))) - gaussianCDF (-x)| ≤ 2 / (k : ℝ) := by
      have h1 := gaussianCDF_lipschitz (-(x - 1 / (k : ℝ)) - δ₂ / Real.sqrt (2 * (k : ℝ))) (-x)
      have hdiff : |(-(x - 1 / (k : ℝ)) - δ₂ / Real.sqrt (2 * (k : ℝ))) - -x| ≤ 2 / (k : ℝ) := by
        rw [show (-(x - 1 / (k : ℝ)) - δ₂ / Real.sqrt (2 * (k : ℝ))) - -x =
          1 / (k : ℝ) - δ₂ / Real.sqrt (2 * (k : ℝ)) by ring]
        have h2k : 2 / (k : ℝ) = 2 * (1 / (k : ℝ)) := by ring
        exact abs_le.mpr ⟨by linarith only [hδ₂_div, h2k, show (0 : ℝ) < 1 / (k : ℝ) by positivity],
          by linarith only [h2k, show (0 : ℝ) < δ₂ / Real.sqrt (2 * (k : ℝ)) by positivity, show (0 : ℝ) < 1 / (k : ℝ) by positivity]⟩
      have hpi : 1 / Real.sqrt (2 * Real.pi) ≤ 1 := by
        rw [div_le_one (Real.sqrt_pos.mpr (by positivity))]
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_le_sqrt (by linarith only [Real.pi_gt_three])
      calc |gaussianCDF (-(x - 1 / (k : ℝ)) - δ₂ / Real.sqrt (2 * (k : ℝ))) - gaussianCDF (-x)|
          ≤ 1 / Real.sqrt (2 * Real.pi) * |(-(x - 1 / (k : ℝ)) - δ₂ / Real.sqrt (2 * (k : ℝ))) - -x| := h1
        _ ≤ 1 * (2 / (k : ℝ)) := mul_le_mul hpi hdiff (abs_nonneg _) zero_le_one
        _ = 2 / (k : ℝ) := one_mul _
    have hneg := gaussianCDF_neg x
    have hK_ge : K_cnt + K_orb ≤ max (K_cnt + K_orb) (max C_small 1) := le_max_left _ _
    have hmon := mul_le_mul_of_nonneg_right hK_ge (show (0 : ℝ) ≤ (Real.log (X : ℝ)) ^ (-(2 : ℝ)) by positivity)
    have hCsum : C_cnt / (k : ℝ) + 2 / (k : ℝ) = (C_cnt + 2) / (k : ℝ) := by ring
    have hKsum : K_cnt * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) + K_orb * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) =
        (K_cnt + K_orb) * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by ring
    have hbe₁_lo := (abs_le.mp hbe₁).1
    have hbe₂_hi := (abs_le.mp hbe₂).2
    have hlip₁_lo := (abs_le.mp hlip₁).1
    have hlip₂_hi := (abs_le.mp hlip₂).2
    have hKorb_nn : 0 ≤ K_orb * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by positivity
    have h1k_le_2k : 1 / (k : ℝ) ≤ 2 / (k : ℝ) := div_le_div_of_nonneg_right (by norm_num) (le_of_lt hk_pos)
    exact abs_le.mpr ⟨by linarith only [hlower, hbad_le, hbe₂_hi, hlip₂_hi, hneg, hCsum, hKsum, hmon],
      by linarith only [hupper, hbe₁_lo, hlip₁_lo, hδ₁_div, hneg, hCsum, hKsum, hmon, hKorb_nn, h1k_le_2k]⟩

/-- **Unconditional Sharp Berry–Esseen for Standard `C^k` Log-Height (`4.82×` Past Terras)**:
both the exact `k/3 * log(3/4) + 1/9 * log 6` centering (`5 / (2 √(3 π))`) AND the `k/3 * log(3/4)`
centering (`√(3 / π)`) for `log(C^k n) - log n` on `[1, X]`! -/
theorem standard_logHeight_berry_esseen_Icc {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 3 / Real.log (4 / 3 : ℝ)) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
      ∀ {X k : ℕ}, 2 ≤ X → 1 ≤ k → k ≤ ⌊c * Real.log (X : ℝ)⌋₊ →
        ∀ x : ℝ,
          |probIcc X (fun n => Real.log (collatzIter k n : ℝ) - Real.log (n : ℝ) ≤
              (k : ℝ) * (Real.log (3 / 4 : ℝ) / 3) + (1 / 9 : ℝ) * Real.log 6 +
                x * (Real.sqrt (2 * (k : ℝ) / 27) * Real.log 6)) -
            gaussianCDF x| ≤
            5 / (2 * Real.sqrt (3 * Real.pi * (k : ℝ))) + C / (k : ℝ) + K * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) ∧
          |probIcc X (fun n => Real.log (collatzIter k n : ℝ) - Real.log (n : ℝ) ≤
              (k : ℝ) * (Real.log (3 / 4 : ℝ) / 3) +
                x * (Real.sqrt (2 * (k : ℝ) / 27) * Real.log 6)) -
            gaussianCDF x| ≤
            Real.sqrt (3 / (Real.pi * (k : ℝ))) + C / (k : ℝ) + K * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
  have hlog6_pos : 0 < Real.log 6 := Real.log_pos (by norm_num)
  have hlog6_eq : Real.log 6 = Real.log 3 + Real.log 2 := by
    rw [show (6 : ℝ) = 3 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hlog34_eq : Real.log (3 / 4 : ℝ) = Real.log 3 - 2 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num,
      Real.log_pow, Nat.cast_ofNat]
  have hc3_lt : c / 3 < 1 / Real.log (4 / 3 : ℝ) := by
    have : 3 / Real.log (4 / 3 : ℝ) = 3 * (1 / Real.log (4 / 3 : ℝ)) := by ring
    linarith only [hclt, this]
  set c_m : ℝ := (c / 3 + 1 / Real.log (4 / 3 : ℝ)) / 2
  have hc3_lt_cm : c / 3 < c_m := by dsimp only [c_m]; linarith only [hc3_lt]
  have hcm_pos : 0 < c_m := by linarith only [hc0, hc3_lt_cm]
  have hcm_lt : c_m < 1 / Real.log (4 / 3 : ℝ) := by dsimp only [c_m]; linarith only [hc3_lt]
  have hc_div_lt3 : c / c_m < 3 := by rw [div_lt_iff₀ hcm_pos]; linarith only [hc3_lt_cm]
  set α' : ℝ := max (1 / 2 : ℝ) ((c / c_m + 1) / 2)
  have hα'_pos : 0 < α' := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hα'_lt2 : α' < 2 := max_lt (by norm_num) (by linarith only [hc_div_lt3])
  have hgap_pos : 0 < (α' + 1) * c_m - c := by
    have h1 : (c / c_m + 1) / 2 ≤ α' := le_max_right _ _
    have h2 : c / c_m < α' + 1 := by linarith only [h1, hc_div_lt3]
    have h3 := (div_lt_iff₀ hcm_pos).mp h2; linarith only [h3]
  set γ_tail : ℝ := ((2 - α') / 4) ^ 2 * (c_m / 2)
  have hγ_tail_pos : 0 < γ_tail := by
    have h2a : 0 < 2 - α' := by linarith only [hα'_lt2]
    dsimp only [γ_tail]; positivity
  obtain ⟨C_cnt, K_cnt, hCcnt, hKcnt, hbe_cnt⟩ := standard_oddCount_berry_esseen_Icc hc0 hclt
  obtain ⟨K_tv, hKtv, htv⟩ := standard_cdf_tv_coupling_Icc hc0 hclt
  obtain ⟨K_orb, hKorb, γ, hγ, horb⟩ := probIcc_min_orbit_ge_be hcm_pos hcm_lt
  -- Need `k / (3 X^γ) ≤ (√(2k/27) * log 6) / k`, i.e. `k^2 ≤ (3 * √(2/27) * log 6) * X^γ`; since `√(2/27) ≥ 1/4`, `3/4 * log 6` suffices!
  set M_rem : ℝ := 4 * c ^ 2 / (3 * Real.log 6) + 1
  obtain ⟨X₀_rem, _, hrem_pow⟩ := exists_const_mul_log_sq_le_rpow_be (M := M_rem) (by dsimp only [M_rem]; positivity) hγ
  set L_req : ℝ := max (2 / c_m) ((α' + 1) / ((α' + 1) * c_m - c))
  set X₁ : ℕ := max X₀_rem (max 2 (Nat.ceil (Real.exp L_req) + 1))
  set K_bad : ℝ := K_orb + K_tv + 2 / γ_tail ^ 2
  set C_small : ℝ := 2 * (Real.log (X₁ : ℝ)) ^ 2
  refine ⟨C_cnt + 1, max (K_cnt + K_bad) (max C_small 1), by positivity,
    lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) (le_max_right _ _)),
    fun {X k} hX hk1 hk x => ?_⟩
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  by_cases hsmall : X < X₁
  · have hlog_le : Real.log (X : ℝ) ≤ Real.log (X₁ : ℝ) :=
      Real.log_le_log hX_pos (by exact_mod_cast le_of_lt hsmall)
    have hpow_le : (Real.log (X : ℝ)) ^ 2 ≤ (Real.log (X₁ : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hlogX_pos) hlog_le 2
    have hrpow : (Real.log (X : ℝ)) ^ (-(2 : ℝ)) = 1 / (Real.log (X : ℝ)) ^ 2 := by
      rw [Real.rpow_neg (le_of_lt hlogX_pos), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, one_div]
    have h2 : (2 : ℝ) ≤ max (K_cnt + K_bad) (max C_small 1) * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
      rw [hrpow]
      have h1 : (2 : ℝ) ≤ C_small * (1 / (Real.log (X : ℝ)) ^ 2) := by
        dsimp only [C_small]; rw [mul_one_div, le_div_iff₀ (pow_pos hlogX_pos 2)]; linarith only [hpow_le]
      have hCge : C_small ≤ max (K_cnt + K_bad) (max C_small 1) := le_trans (le_max_left _ _) (le_max_right _ _)
      have hmon := mul_le_mul_of_nonneg_right hCge (show (0 : ℝ) ≤ 1 / (Real.log (X : ℝ)) ^ 2 by positivity)
      linarith only [h1, hmon]
    have hg := gaussianCDF_pos_and_lt_one x
    have hnn_c : 0 ≤ (C_cnt + 1) / (k : ℝ) := by positivity
    constructor
    · have hp0 := probIcc_nonneg X (fun n => Real.log (collatzIter k n : ℝ) - Real.log (n : ℝ) ≤
        (k : ℝ) * (Real.log (3 / 4 : ℝ) / 3) + (1 / 9 : ℝ) * Real.log 6 + x * (Real.sqrt (2 * (k : ℝ) / 27) * Real.log 6))
      have hp1 := probIcc_le_one X (fun n => Real.log (collatzIter k n : ℝ) - Real.log (n : ℝ) ≤
        (k : ℝ) * (Real.log (3 / 4 : ℝ) / 3) + (1 / 9 : ℝ) * Real.log 6 + x * (Real.sqrt (2 * (k : ℝ) / 27) * Real.log 6))
      have hnn1 : 0 ≤ 5 / (2 * Real.sqrt (3 * Real.pi * (k : ℝ))) := by positivity
      exact abs_le.mpr ⟨by linarith only [hp0, hg.2, h2, hnn1, hnn_c], by linarith only [hp1, hg.1, h2, hnn1, hnn_c]⟩
    · have hp0 := probIcc_nonneg X (fun n => Real.log (collatzIter k n : ℝ) - Real.log (n : ℝ) ≤
        (k : ℝ) * (Real.log (3 / 4 : ℝ) / 3) + x * (Real.sqrt (2 * (k : ℝ) / 27) * Real.log 6))
      have hp1 := probIcc_le_one X (fun n => Real.log (collatzIter k n : ℝ) - Real.log (n : ℝ) ≤
        (k : ℝ) * (Real.log (3 / 4 : ℝ) / 3) + x * (Real.sqrt (2 * (k : ℝ) / 27) * Real.log 6))
      have hnn1 : 0 ≤ Real.sqrt (3 / (Real.pi * (k : ℝ))) := by positivity
      exact abs_le.mpr ⟨by linarith only [hp0, hg.2, h2, hnn1, hnn_c], by linarith only [hp1, hg.1, h2, hnn1, hnn_c]⟩
  · push Not at hsmall
    set m_max : ℕ := ⌊c_m * Real.log (X : ℝ)⌋₊
    set G : ℕ → Prop := fun n =>
      stdOddCount k n ≤ m_max ∧ ¬ (∃ j ≤ m_max, (syracuseIter j (stripTwos n) : ℝ) < (X : ℝ) ^ γ)
    have hbad_le : probIcc X (fun n => ¬ G n) ≤ K_bad * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
      have hsub : probIcc X (fun n => ¬ G n) ≤
          probIcc X (fun n => ¬ (stdOddCount k n ≤ m_max)) +
          probIcc X (fun n => ∃ j ≤ m_max, (syracuseIter j (stripTwos n) : ℝ) < (X : ℝ) ^ γ) := by
        have h1 : probIcc X (fun n => ¬ G n) ≤
            probIcc X (fun n => ¬ (stdOddCount k n ≤ m_max) ∨
              (∃ j ≤ m_max, (syracuseIter j (stripTwos n) : ℝ) < (X : ℝ) ^ γ)) :=
          probIcc_mono X fun n _ hn => by dsimp only [G] at hn; tauto
        exact le_trans h1 (probIcc_or_le_be X _ _)
      have horb_bd := horb hX (le_rfl : m_max ≤ ⌊c_m * Real.log (X : ℝ)⌋₊)
      have htail_prob : probIcc X (fun n => ¬ (stdOddCount k n ≤ m_max)) ≤
          (K_tv + 2 / γ_tail ^ 2) * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
        rw [probIcc_compl_be hX1]
        have htv_mmax := htv hX hk1 hk (m_max : ℝ)
        have hcongr : probIcc X (fun n => (stdOddCount k n : ℝ) ≤ (m_max : ℝ)) =
            probIcc X (fun n => stdOddCount k n ≤ m_max) :=
          probIcc_congr X fun n _ => by exact_mod_cast Iff.rfl
        rw [hcongr, stdOddCDF_eq_filter_be (Nat.cast_nonneg m_max), Nat.floor_natCast] at htv_mmax
        have hlogX_ge : L_req ≤ Real.log (X : ℝ) := by
          have h1 : Real.exp L_req ≤ (X : ℝ) := by
            have hnat : Nat.ceil (Real.exp L_req) ≤ X :=
              le_trans (by omega) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hsmall))
            exact le_trans (Nat.le_ceil _) (by exact_mod_cast hnat)
          have h2 := Real.log_le_log (Real.exp_pos L_req) h1
          rwa [Real.log_exp] at h2
        have hcm_ge2 : 2 ≤ c_m * Real.log (X : ℝ) := by
          have h1 : 2 / c_m ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hlogX_ge
          have h2 := (div_le_iff₀ hcm_pos).mp h1; linarith only [h2]
        have hmmax_ge_half : (c_m / 2) * Real.log (X : ℝ) ≤ (m_max : ℝ) := by
          have h1 : c_m * Real.log (X : ℝ) - 1 < (m_max : ℝ) := Nat.sub_one_lt_floor _
          linarith only [h1, hcm_ge2]
        have hmmax_ge1 : 1 ≤ m_max := by
          have h1 : (1 : ℝ) ≤ (m_max : ℝ) := by linarith only [hmmax_ge_half, hcm_ge2]
          exact_mod_cast h1
        have hksub_le_αm : ((k - m_max : ℕ) : ℝ) ≤ α' * (m_max : ℝ) := by
          by_cases hkm : k ≤ m_max
          · rw [Nat.sub_eq_zero_of_le hkm, Nat.cast_zero]; positivity
          · push Not at hkm
            rw [Nat.cast_sub (le_of_lt hkm)]
            have hkR : (k : ℝ) ≤ c * Real.log (X : ℝ) :=
              le_trans (Nat.cast_le.mpr hk) (Nat.floor_le (by positivity))
            have hreq : (α' + 1) / ((α' + 1) * c_m - c) ≤ Real.log (X : ℝ) := le_trans (le_max_right _ _) hlogX_ge
            have hgap : α' + 1 ≤ ((α' + 1) * c_m - c) * Real.log (X : ℝ) := by
              have := (div_le_iff₀ hgap_pos).mp hreq; linarith only [this]
            have hfl : c_m * Real.log (X : ℝ) - 1 ≤ (m_max : ℝ) := le_of_lt (Nat.sub_one_lt_floor _)
            have hmul := mul_le_mul_of_nonneg_left hfl (show (0 : ℝ) ≤ α' + 1 by positivity)
            linarith only [hkR, hgap, hmul]
        have htail_cdf : 1 - stdOddCDF k m_max ≤ (2 / γ_tail ^ 2) * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
          have hid := sum_std_renewal_cdf_be hk1 m_max
          have h1sub : 1 - stdOddCDF k m_max =
              ∑ v ∈ Finset.range k, (1 / (2 : ℝ) ^ (v + 1)) * syrSumLaw m_max (fun S => v + m_max + S < k) := by
            linarith only [hid]
          rw [h1sub]
          have hle_sum : ∑ v ∈ Finset.range k, (1 / (2 : ℝ) ^ (v + 1)) * syrSumLaw m_max (fun S => v + m_max + S < k) ≤
              syrSumLaw m_max (fun S => S < k - m_max) := by
            calc _ ≤ ∑ v ∈ Finset.range k, (1 / (2 : ℝ) ^ (v + 1)) * syrSumLaw m_max (fun S => S < k - m_max) :=
                  Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
                    (syrSumLaw_mono m_max fun S hS => by omega) (by positivity)
              _ = (1 - 1 / (2 : ℝ) ^ k) * syrSumLaw m_max (fun S => S < k - m_max) := by
                  rw [← Finset.sum_mul, sum_inv_two_pow_succ_be]
              _ ≤ 1 * syrSumLaw m_max (fun S => S < k - m_max) :=
                  mul_le_mul_of_nonneg_right (by linarith only [show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ k by positivity])
                    (syrSumLaw_nonneg m_max _)
              _ = syrSumLaw m_max (fun S => S < k - m_max) := one_mul _
          have hexp := syrSumLaw_lower_tail_exp hα'_pos hα'_lt2 hmmax_ge1 hksub_le_αm
          have hexp2 : Real.exp (-(((2 - α') / 4) ^ 2 * (m_max : ℝ))) ≤
              Real.exp (-(γ_tail * Real.log (X : ℝ))) := by
            apply Real.exp_le_exp.mpr
            have hmul := mul_le_mul_of_nonneg_left hmmax_ge_half (show (0 : ℝ) ≤ ((2 - α') / 4) ^ 2 by positivity)
            dsimp only [γ_tail]; linarith only [hmul]
          exact le_trans hle_sum (le_trans hexp (le_trans hexp2 (exp_neg_mul_le_rpow_neg_two_be hγ_tail_pos hlogX_pos)))
        have habs := (abs_le.mp htv_mmax).1
        have hsum : K_tv * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) + (2 / γ_tail ^ 2) * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) =
            (K_tv + 2 / γ_tail ^ 2) * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by ring
        linarith only [habs, htail_cdf, hsum]
      have hcomb : (K_tv + 2 / γ_tail ^ 2) * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) +
          K_orb * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) = K_bad * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
        dsimp only [K_bad]; ring
      linarith only [hsub, htail_prob, horb_bd, hcomb]
    have hrem_small : (k : ℝ) / (3 * (X : ℝ) ^ γ) ≤ (Real.sqrt (2 * (k : ℝ) / 27) * Real.log 6) / (k : ℝ) := by
      have hrem_bd := hrem_pow X (le_trans (le_max_left _ _) hsmall)
      have hkR : (k : ℝ) ≤ c * Real.log (X : ℝ) :=
        le_trans (Nat.cast_le.mpr hk) (Nat.floor_le (by positivity))
      have hk2_le : (k : ℝ) ^ 2 ≤ c ^ 2 * (Real.log (X : ℝ)) ^ 2 := by
        have := pow_le_pow_left₀ (le_of_lt hk_pos) hkR 2; rwa [mul_pow] at this
      have hσ_ge : (1 / 4 : ℝ) ≤ Real.sqrt (2 * (k : ℝ) / 27) := by
        calc (1 / 4 : ℝ) = Real.sqrt ((1 / 4) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
          _ ≤ Real.sqrt (2 * (k : ℝ) / 27) := Real.sqrt_le_sqrt (by
              have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
              linarith only [this])
      have hXγ_pos : 0 < (X : ℝ) ^ γ := Real.rpow_pos_of_pos hX_pos γ
      have hkey : (k : ℝ) ^ 2 ≤ (3 * Real.log 6 / 4) * (X : ℝ) ^ γ := by
        have h1 : (4 * c ^ 2 / (3 * Real.log 6)) * (Real.log (X : ℝ)) ^ 2 ≤ (X : ℝ) ^ γ :=
          le_trans (mul_le_mul_of_nonneg_right (by dsimp only [M_rem]; linarith only []) (by positivity)) hrem_bd
        have hmul := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 3 * Real.log 6 / 4 by positivity)
        have hsimp : (3 * Real.log 6 / 4) * ((4 * c ^ 2 / (3 * Real.log 6)) * (Real.log (X : ℝ)) ^ 2) =
            c ^ 2 * (Real.log (X : ℝ)) ^ 2 := by field_simp [ne_of_gt hlog6_pos]
        linarith only [hk2_le, hmul, hsimp]
      rw [div_le_div_iff₀ (by positivity) hk_pos]
      nlinarith only [hkey, hσ_ge, hXγ_pos, hlog6_pos]
    -- Helper: unified sandwich for ANY offset `a : ℝ` (`a = 1/9` or `a = 0`)!
    have hsand : ∀ a : ℝ,
        probIcc X (fun n => (stdOddCount k n : ℝ) ≤ ((k : ℝ) / 3 + a) + (x - 1 / (k : ℝ)) * Real.sqrt (2 * (k : ℝ) / 27)) -
          probIcc X (fun n => ¬ G n) ≤
        probIcc X (fun n => Real.log (collatzIter k n : ℝ) - Real.log (n : ℝ) ≤
          (k : ℝ) * (Real.log (3 / 4 : ℝ) / 3) + a * Real.log 6 + x * (Real.sqrt (2 * (k : ℝ) / 27) * Real.log 6)) ∧
        probIcc X (fun n => Real.log (collatzIter k n : ℝ) - Real.log (n : ℝ) ≤
          (k : ℝ) * (Real.log (3 / 4 : ℝ) / 3) + a * Real.log 6 + x * (Real.sqrt (2 * (k : ℝ) / 27) * Real.log 6)) ≤
        probIcc X (fun n => (stdOddCount k n : ℝ) ≤ ((k : ℝ) / 3 + a) + x * Real.sqrt (2 * (k : ℝ) / 27)) := by
      intro a
      constructor
      · refine probIcc_sub_bad_le_be hX1 fun n hn hcnt hG => ?_
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hlog_eq := log_collatzIter_eq (k := k) hn1
        have hmin : ∀ j < stdOddCount k n, (X : ℝ) ^ γ ≤ (syracuseIter j (stripTwos n) : ℝ) := by
          intro j hj
          by_contra hlt
          push Not at hlt
          exact hG.2 ⟨j, le_trans (le_of_lt hj) hG.1, hlt⟩
        have hrem_bd := (sum_log_one_add_inv_three_le_be (Real.rpow_pos_of_pos hX_pos γ) hmin).2
        have hcnt_le_k : (stdOddCount k n : ℝ) ≤ (k : ℝ) := by exact_mod_cast stdOddCount_le_be k n
        have hrem_le : ∑ j ∈ Finset.range (stdOddCount k n),
              Real.log (1 + 1 / (3 * (syracuseIter j (stripTwos n) : ℝ))) ≤
            (Real.sqrt (2 * (k : ℝ) / 27) * Real.log 6) / (k : ℝ) :=
          le_trans hrem_bd (le_trans (div_le_div_of_nonneg_right hcnt_le_k (by positivity)) hrem_small)
        rw [hlog_eq, hlog34_eq]
        have hmul := mul_le_mul_of_nonneg_right hcnt (le_of_lt hlog6_pos)
        have heq : (((k : ℝ) / 3 + a) + (x - 1 / (k : ℝ)) * Real.sqrt (2 * (k : ℝ) / 27)) * Real.log 6 -
            (k : ℝ) * Real.log 2 + (Real.sqrt (2 * (k : ℝ) / 27) * Real.log 6) / (k : ℝ) =
            (k : ℝ) * ((Real.log 3 - 2 * Real.log 2) / 3) + a * Real.log 6 +
              x * (Real.sqrt (2 * (k : ℝ) / 27) * Real.log 6) := by
          have h1 : (k : ℝ) / 3 * Real.log 6 - (k : ℝ) * Real.log 2 = (k : ℝ) * ((Real.log 3 - 2 * Real.log 2) / 3) := by
            rw [hlog6_eq]; ring
          linarith only [h1, show (((k : ℝ) / 3 + a) + (x - 1 / (k : ℝ)) * Real.sqrt (2 * (k : ℝ) / 27)) * Real.log 6 -
              (k : ℝ) * Real.log 2 + (Real.sqrt (2 * (k : ℝ) / 27) * Real.log 6) / (k : ℝ) =
              ((k : ℝ) / 3 * Real.log 6 - (k : ℝ) * Real.log 2) + a * Real.log 6 +
              x * (Real.sqrt (2 * (k : ℝ) / 27) * Real.log 6) by ring]
        linarith only [hmul, hrem_le, heq]
      · refine probIcc_mono X fun n hn hle => ?_
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hlog_eq := log_collatzIter_eq (k := k) hn1
        have hrem_nn : 0 ≤ ∑ j ∈ Finset.range (stdOddCount k n),
            Real.log (1 + 1 / (3 * (syracuseIter j (stripTwos n) : ℝ))) := by
          refine Finset.sum_nonneg fun j _ => Real.log_nonneg ?_
          have hodd : Odd (stripTwos n) := Nat.odd_iff.mpr (stripTwos_mod_two hn1)
          have hs : (0 : ℝ) < (syracuseIter j (stripTwos n) : ℝ) :=
            Nat.cast_pos.mpr (syracuseIter_pos_of_odd hodd)
          have : (0 : ℝ) ≤ 1 / (3 * (syracuseIter j (stripTwos n) : ℝ)) := by positivity
          linarith only [this]
        rw [hlog_eq, hlog34_eq] at hle
        have h1 : (k : ℝ) * ((Real.log 3 - 2 * Real.log 2) / 3) = (k : ℝ) / 3 * Real.log 6 - (k : ℝ) * Real.log 2 := by
          rw [hlog6_eq]; ring
        nlinarith only [hle, hrem_nn, hlog6_pos, h1]
    have hbe_hi := hbe_cnt hX hk1 hk x
    have hbe_lo := hbe_cnt hX hk1 hk (x - 1 / (k : ℝ))
    have hlip := gaussianCDF_sub_le_be x (show (0 : ℝ) ≤ 1 / (k : ℝ) by positivity)
    have hK_ge : K_cnt + K_bad ≤ max (K_cnt + K_bad) (max C_small 1) := le_max_left _ _
    have hmon := mul_le_mul_of_nonneg_right hK_ge (show (0 : ℝ) ≤ (Real.log (X : ℝ)) ^ (-(2 : ℝ)) by positivity)
    have hCsum : C_cnt / (k : ℝ) + 1 / (k : ℝ) = (C_cnt + 1) / (k : ℝ) := by ring
    have hKsum : K_cnt * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) + K_bad * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) =
        (K_cnt + K_bad) * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by ring
    have hlip_lo := (abs_le.mp hlip).1
    have hKbad_nn : 0 ≤ K_bad * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by positivity
    have h1k_nn : 0 ≤ 1 / (k : ℝ) := by positivity
    constructor
    · have hs := hsand (1 / 9 : ℝ)
      have hhi_abs := (abs_le.mp hbe_hi.1).2
      have hlo_abs := (abs_le.mp hbe_lo.1).1
      exact abs_le.mpr ⟨by linarith only [hs.1, hbad_le, hlo_abs, hlip_lo, hCsum, hKsum, hmon],
        by linarith only [hs.2, hhi_abs, hCsum, hKsum, hmon, hKbad_nn, h1k_nn]⟩
    · have hs := hsand 0
      simp only [zero_mul, add_zero] at hs
      have hhi_abs := (abs_le.mp hbe_hi.2).2
      have hlo_abs := (abs_le.mp hbe_lo.2).1
      exact abs_le.mpr ⟨by linarith only [hs.1, hbad_le, hlo_abs, hlip_lo, hCsum, hKsum, hmon],
        by linarith only [hs.2, hhi_abs, hCsum, hKsum, hmon, hKbad_nn, h1k_nn]⟩

end UnconditionalBerryEsseen482x

/-!
## Part 4 — Unconditional `4.82×`-Past-Terras `O(1 / log X)` 1-Term Edgeworth Expansion, Lattice Sharpness, & 3-Way Skewness Asymmetry

Combining the unconditional `O((log X)^(-2))` CDF total-variation couplings of Part 3 with the
pure-Stirling Euler–Maclaurin Edgeworth theorems of Part 2 yields:
1. Unconditional 1-term Edgeworth expansions (both continuity-corrected AND lattice-sawtooth) at
   rate `O(1/k) + O((log X)^(-2))` — and `O(1 / log X)` at `k = ⌊c log X⌋₊` — across ALL 3 Collatz
   maps (`T^k`, `S^k`, `C^k`) up to `4.82×` past Terras.
2. Unconditional `Θ(1/√k)` Berry–Esseen lattice sharpness across ALL 3 maps, proving the raw
   Gaussian rate cannot be improved beyond the exact constants `1/√(2π)`, `1/(2√π)`, `5/(2√(3π))`.
3. Unconditional 3-way Edgeworth skewness asymmetry separating the 3 Collatz maps on `[1, X]`:
   - `T^k` (`γ_3 = 0`): exact `O((log X)^(-2))` tail symmetry for EVERY `t : ℝ`,
   - `S^k` (`γ_3 = +3/√2`): strictly positive `+Θ(1/√k)` right-skewness at `t = 2`,
   - `C^k` (`γ_3 = -√(3/2)`): strictly negative `-Θ(1/√k)` left-skewness at `t = 4`.
-/

section UnconditionalEdgeworthAndAsymmetry

/-- Helper: convert `C / ⌊c log X⌋₊ + K * (log X)^(-2)` into `C_log / log X` for `X ≥ X₀`. -/
private lemma edgeworth_O_inv_log_of_floor_be {c C K : ℝ} (hc0 : 0 < c) (hC : 0 < C) (hK : 0 < K) :
    ∃ X₀ : ℕ, 2 ≤ X₀ ∧ ∃ C_log : ℝ, 0 < C_log ∧ ∀ {X : ℕ}, X₀ ≤ X →
      1 ≤ ⌊c * Real.log (X : ℝ)⌋₊ ∧
      C / (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) + K * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) ≤
        C_log / Real.log (X : ℝ) := by
  set L_req : ℝ := max (2 / c) 1
  set X₀ : ℕ := max 2 (Nat.ceil (Real.exp L_req) + 1)
  set C_log : ℝ := 2 * C / c + K
  refine ⟨X₀, le_max_left _ _, C_log, by positivity, fun {X} hX => ?_⟩
  have hX2 : 2 ≤ X := le_trans (le_max_left _ _) hX
  have hlog_ge : L_req ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp L_req ≤ (X : ℝ) := by
      have hnat : Nat.ceil (Real.exp L_req) ≤ X := le_trans (by omega) (le_trans (le_max_right _ _) hX)
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast hnat)
    have h2 := Real.log_le_log (Real.exp_pos L_req) h1
    rwa [Real.log_exp] at h2
  have hlog1 : (1 : ℝ) ≤ Real.log (X : ℝ) := le_trans (le_max_right _ _) hlog_ge
  have hlog_pos : 0 < Real.log (X : ℝ) := by linarith only [hlog1]
  have hclog2 : 2 ≤ c * Real.log (X : ℝ) := by
    have h1 : 2 / c ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hlog_ge
    have h2 := (div_le_iff₀ hc0).mp h1
    linarith only [h2]
  have hfl_ge : (c / 2) * Real.log (X : ℝ) ≤ (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) := by
    have h1 : c * Real.log (X : ℝ) - 1 < (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) := Nat.sub_one_lt_floor _
    linarith only [h1, hclog2]
  have hk1 : 1 ≤ ⌊c * Real.log (X : ℝ)⌋₊ := by
    have h1 : (1 : ℝ) ≤ (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) := by linarith only [hfl_ge, hclog2]
    exact_mod_cast h1
  refine ⟨hk1, ?_⟩
  have hterm1 : C / (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) ≤ (2 * C / c) / Real.log (X : ℝ) := by
    calc C / (⌊c * Real.log (X : ℝ)⌋₊ : ℝ)
        ≤ C / ((c / 2) * Real.log (X : ℝ)) :=
          div_le_div_of_nonneg_left (le_of_lt hC) (by positivity) hfl_ge
      _ = (2 * C / c) / Real.log (X : ℝ) := by field_simp [ne_of_gt hc0, ne_of_gt hlog_pos]
  have hterm2 : K * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) ≤ K / Real.log (X : ℝ) := by
    rw [Real.rpow_neg (le_of_lt hlog_pos), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      ← div_eq_mul_inv]
    have hsq : Real.log (X : ℝ) ≤ (Real.log (X : ℝ)) ^ 2 := by nlinarith only [hlog1]
    exact div_le_div_of_nonneg_left (le_of_lt hK) hlog_pos hsq
  have hsum : (2 * C / c) / Real.log (X : ℝ) + K / Real.log (X : ℝ) = C_log / Real.log (X : ℝ) := by
    dsimp only [C_log]; ring
  linarith only [hterm1, hterm2, hsum]

/-- **Unconditional 1-Term Edgeworth Expansion for Compressed `T^k` (`4.82×` Past Terras)**:
both continuity-corrected AND lattice-sawtooth Edgeworth at rate `O(1/k) + O((log X)^(-2))`,
specializing to `O(1 / log X)` at `k = ⌊c log X⌋₊` for every `0 < c < 2 / log(4/3)`! -/
theorem compressed_oddCount_edgeworth_Icc {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 2 / Real.log (4 / 3 : ℝ)) :
    (∃ C K : ℝ, 0 < C ∧ 0 < K ∧
      ∀ {X k : ℕ}, 2 ≤ X → 1 ≤ k → k ≤ ⌊c * Real.log (X : ℝ)⌋₊ →
        (∀ m : ℕ, |probIcc X (fun n => compOddCount k n ≤ m) -
            edgeworthContCorrCDF compSkewness k
              (((m : ℝ) + 1 / 2 - (k : ℝ) / 2) / (Real.sqrt (k : ℝ) / 2))| ≤
            C / (k : ℝ) + K * (Real.log (X : ℝ)) ^ (-(2 : ℝ))) ∧
        (∀ x : ℝ, |probIcc X (fun n => (compOddCount k n : ℝ) ≤
              (k : ℝ) / 2 + x * (Real.sqrt (k : ℝ) / 2)) -
            edgeworthCDF ((k : ℝ) / 2) (Real.sqrt (k : ℝ) / 2) compSkewness k x| ≤
            C / (k : ℝ) + K * (Real.log (X : ℝ)) ^ (-(2 : ℝ)))) ∧
    (∃ X₀ : ℕ, 2 ≤ X₀ ∧ ∃ C_log : ℝ, 0 < C_log ∧ ∀ {X : ℕ}, X₀ ≤ X →
      let k : ℕ := ⌊c * Real.log (X : ℝ)⌋₊
      1 ≤ k ∧
      (∀ m : ℕ, |probIcc X (fun n => compOddCount k n ≤ m) -
          edgeworthContCorrCDF compSkewness k
            (((m : ℝ) + 1 / 2 - (k : ℝ) / 2) / (Real.sqrt (k : ℝ) / 2))| ≤
          C_log / Real.log (X : ℝ)) ∧
      (∀ x : ℝ, |probIcc X (fun n => (compOddCount k n : ℝ) ≤
            (k : ℝ) / 2 + x * (Real.sqrt (k : ℝ) / 2)) -
          edgeworthCDF ((k : ℝ) / 2) (Real.sqrt (k : ℝ) / 2) compSkewness k x| ≤
          C_log / Real.log (X : ℝ))) := by
  obtain ⟨K, hK, htv⟩ := compressed_cdf_tv_coupling_Icc hc0 hclt
  obtain ⟨C, hC, hedge⟩ := compOddCDF_edgeworth_exact
  have hmain : ∀ {X k : ℕ}, 2 ≤ X → 1 ≤ k → k ≤ ⌊c * Real.log (X : ℝ)⌋₊ →
      (∀ m : ℕ, |probIcc X (fun n => compOddCount k n ≤ m) -
          edgeworthContCorrCDF compSkewness k
            (((m : ℝ) + 1 / 2 - (k : ℝ) / 2) / (Real.sqrt (k : ℝ) / 2))| ≤
          C / (k : ℝ) + K * (Real.log (X : ℝ)) ^ (-(2 : ℝ))) ∧
      (∀ x : ℝ, |probIcc X (fun n => (compOddCount k n : ℝ) ≤
            (k : ℝ) / 2 + x * (Real.sqrt (k : ℝ) / 2)) -
          edgeworthCDF ((k : ℝ) / 2) (Real.sqrt (k : ℝ) / 2) compSkewness k x| ≤
          C / (k : ℝ) + K * (Real.log (X : ℝ)) ^ (-(2 : ℝ))) := by
    intro X k hX hk1 hk
    refine ⟨fun m => ?_, fun x => ?_⟩
    · have h1 := htv hX hk1 hk (m : ℝ)
      have hcongr : probIcc X (fun n => (compOddCount k n : ℝ) ≤ (m : ℝ)) =
          probIcc X (fun n => compOddCount k n ≤ m) :=
        probIcc_congr X fun n _ => by exact_mod_cast Iff.rfl
      rw [hcongr, compOddCDF_eq_filter_be (Nat.cast_nonneg m), Nat.floor_natCast] at h1
      have h2 := (hedge k hk1).1 m
      have htri := abs_sub_le (probIcc X (fun n => compOddCount k n ≤ m)) (compOddCDF k m)
        (edgeworthContCorrCDF compSkewness k (((m : ℝ) + 1 / 2 - (k : ℝ) / 2) / (Real.sqrt (k : ℝ) / 2)))
      linarith only [htri, h1, h2]
    · have h1 := htv hX hk1 hk ((k : ℝ) / 2 + x * (Real.sqrt (k : ℝ) / 2))
      have h2 := (hedge k hk1).2 x
      have htri := abs_sub_le
        (probIcc X (fun n => (compOddCount k n : ℝ) ≤ (k : ℝ) / 2 + x * (Real.sqrt (k : ℝ) / 2)))
        (∑ j ∈ (Finset.range (k + 1)).filter
          (fun j : ℕ => (j : ℝ) ≤ (k : ℝ) / 2 + x * (Real.sqrt (k : ℝ) / 2)), compOddPMF k j)
        (edgeworthCDF ((k : ℝ) / 2) (Real.sqrt (k : ℝ) / 2) compSkewness k x)
      linarith only [htri, h1, h2]
  refine ⟨⟨C, K, hC, hK, hmain⟩, ?_⟩
  obtain ⟨X₀, hX₀, C_log, hClog, hlog_bd⟩ := edgeworth_O_inv_log_of_floor_be hc0 hC hK
  refine ⟨X₀, hX₀, C_log, hClog, fun {X} hX => ?_⟩
  obtain ⟨hk1, hbd⟩ := hlog_bd hX
  have hX2 : 2 ≤ X := le_trans hX₀ hX
  have hm := hmain hX2 hk1 le_rfl
  exact ⟨hk1, fun m => le_trans (hm.1 m) hbd, fun x => le_trans (hm.2 x) hbd⟩

/-- **Unconditional 1-Term Edgeworth Expansion for Syracuse `S^k` (`4.82×` Past Terras)**:
both continuity-corrected AND lattice-sawtooth Edgeworth at rate `O(1/k) + O((log X)^(-2))`,
specializing to `O(1 / log X)` at `k = ⌊c log X⌋₊` for every `0 < c < 1 / log(4/3)`! -/
theorem syracuse_valSum_edgeworth_Icc {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ)) :
    (∃ C K : ℝ, 0 < C ∧ 0 < K ∧
      ∀ {X k : ℕ}, 2 ≤ X → 1 ≤ k → k ≤ ⌊c * Real.log (X : ℝ)⌋₊ →
        (∀ m : ℕ, |probIcc X (fun n => (syracuseVals k (stripTwos n)).sum ≤ m) -
            edgeworthContCorrCDF syrSkewness k
              (((m : ℝ) + 1 / 2 - 2 * (k : ℝ)) / Real.sqrt (2 * (k : ℝ)))| ≤
            C / (k : ℝ) + K * (Real.log (X : ℝ)) ^ (-(2 : ℝ))) ∧
        (∀ x : ℝ, |probIcc X (fun n => ((syracuseVals k (stripTwos n)).sum : ℝ) ≤
              2 * (k : ℝ) + x * Real.sqrt (2 * (k : ℝ))) -
            edgeworthCDF (2 * (k : ℝ)) (Real.sqrt (2 * (k : ℝ))) syrSkewness k x| ≤
            C / (k : ℝ) + K * (Real.log (X : ℝ)) ^ (-(2 : ℝ)))) ∧
    (∃ X₀ : ℕ, 2 ≤ X₀ ∧ ∃ C_log : ℝ, 0 < C_log ∧ ∀ {X : ℕ}, X₀ ≤ X →
      let k : ℕ := ⌊c * Real.log (X : ℝ)⌋₊
      1 ≤ k ∧
      (∀ m : ℕ, |probIcc X (fun n => (syracuseVals k (stripTwos n)).sum ≤ m) -
          edgeworthContCorrCDF syrSkewness k
            (((m : ℝ) + 1 / 2 - 2 * (k : ℝ)) / Real.sqrt (2 * (k : ℝ)))| ≤
          C_log / Real.log (X : ℝ)) ∧
      (∀ x : ℝ, |probIcc X (fun n => ((syracuseVals k (stripTwos n)).sum : ℝ) ≤
            2 * (k : ℝ) + x * Real.sqrt (2 * (k : ℝ))) -
          edgeworthCDF (2 * (k : ℝ)) (Real.sqrt (2 * (k : ℝ))) syrSkewness k x| ≤
          C_log / Real.log (X : ℝ))) := by
  obtain ⟨K, hK, htv⟩ := syracuse_cdf_tv_coupling_Icc hc0 hclt
  obtain ⟨C, hC, hedge⟩ := syrSumLaw_edgeworth_exact
  have hmain : ∀ {X k : ℕ}, 2 ≤ X → 1 ≤ k → k ≤ ⌊c * Real.log (X : ℝ)⌋₊ →
      (∀ m : ℕ, |probIcc X (fun n => (syracuseVals k (stripTwos n)).sum ≤ m) -
          edgeworthContCorrCDF syrSkewness k
            (((m : ℝ) + 1 / 2 - 2 * (k : ℝ)) / Real.sqrt (2 * (k : ℝ)))| ≤
          C / (k : ℝ) + K * (Real.log (X : ℝ)) ^ (-(2 : ℝ))) ∧
      (∀ x : ℝ, |probIcc X (fun n => ((syracuseVals k (stripTwos n)).sum : ℝ) ≤
            2 * (k : ℝ) + x * Real.sqrt (2 * (k : ℝ))) -
          edgeworthCDF (2 * (k : ℝ)) (Real.sqrt (2 * (k : ℝ))) syrSkewness k x| ≤
          C / (k : ℝ) + K * (Real.log (X : ℝ)) ^ (-(2 : ℝ))) := by
    intro X k hX hk1 hk
    refine ⟨fun m => ?_, fun x => ?_⟩
    · have h1 := htv hX hk1 hk (m : ℝ)
      have hcongr1 : probIcc X (fun n => ((syracuseVals k (stripTwos n)).sum : ℝ) ≤ (m : ℝ)) =
          probIcc X (fun n => (syracuseVals k (stripTwos n)).sum ≤ m) :=
        probIcc_congr X fun n _ => by exact_mod_cast Iff.rfl
      have hcongr2 : syrSumLaw k (fun S => (S : ℝ) ≤ (m : ℝ)) = syrSumLaw k (fun S => S ≤ m) :=
        syrSumLaw_congr k fun S => by exact_mod_cast Iff.rfl
      rw [hcongr1, hcongr2] at h1
      have h2 := (hedge k hk1).1 m
      have htri := abs_sub_le (probIcc X (fun n => (syracuseVals k (stripTwos n)).sum ≤ m))
        (syrSumLaw k (fun S => S ≤ m))
        (edgeworthContCorrCDF syrSkewness k (((m : ℝ) + 1 / 2 - 2 * (k : ℝ)) / Real.sqrt (2 * (k : ℝ))))
      linarith only [htri, h1, h2]
    · have h1 := htv hX hk1 hk (2 * (k : ℝ) + x * Real.sqrt (2 * (k : ℝ)))
      have h2 := (hedge k hk1).2 x
      have htri := abs_sub_le
        (probIcc X (fun n => ((syracuseVals k (stripTwos n)).sum : ℝ) ≤ 2 * (k : ℝ) + x * Real.sqrt (2 * (k : ℝ))))
        (syrSumLaw k (fun S => (S : ℝ) ≤ 2 * (k : ℝ) + x * Real.sqrt (2 * (k : ℝ))))
        (edgeworthCDF (2 * (k : ℝ)) (Real.sqrt (2 * (k : ℝ))) syrSkewness k x)
      linarith only [htri, h1, h2]
  refine ⟨⟨C, K, hC, hK, hmain⟩, ?_⟩
  obtain ⟨X₀, hX₀, C_log, hClog, hlog_bd⟩ := edgeworth_O_inv_log_of_floor_be hc0 hC hK
  refine ⟨X₀, hX₀, C_log, hClog, fun {X} hX => ?_⟩
  obtain ⟨hk1, hbd⟩ := hlog_bd hX
  have hX2 : 2 ≤ X := le_trans hX₀ hX
  have hm := hmain hX2 hk1 le_rfl
  exact ⟨hk1, fun m => le_trans (hm.1 m) hbd, fun x => le_trans (hm.2 x) hbd⟩

/-- **Unconditional 1-Term Edgeworth Expansion for Standard `C^k` (`4.82×` Past Terras)**:
both continuity-corrected AND lattice-sawtooth Edgeworth at rate `O(1/k) + O((log X)^(-2))`,
specializing to `O(1 / log X)` at `k = ⌊c log X⌋₊` for every `0 < c < 3 / log(4/3)`! -/
theorem standard_oddCount_edgeworth_Icc {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 3 / Real.log (4 / 3 : ℝ)) :
    (∃ C K : ℝ, 0 < C ∧ 0 < K ∧
      ∀ {X k : ℕ}, 2 ≤ X → 1 ≤ k → k ≤ ⌊c * Real.log (X : ℝ)⌋₊ →
        (∀ m : ℕ, |probIcc X (fun n => stdOddCount k n ≤ m) -
            edgeworthContCorrCDF stdSkewness k
              (((m : ℝ) + 1 / 2 - ((k : ℝ) / 3 + 1 / 9)) / Real.sqrt (2 * (k : ℝ) / 27))| ≤
            C / (k : ℝ) + K * (Real.log (X : ℝ)) ^ (-(2 : ℝ))) ∧
        (∀ x : ℝ, |probIcc X (fun n => (stdOddCount k n : ℝ) ≤
              ((k : ℝ) / 3 + 1 / 9) + x * Real.sqrt (2 * (k : ℝ) / 27)) -
            edgeworthCDF ((k : ℝ) / 3 + 1 / 9) (Real.sqrt (2 * (k : ℝ) / 27)) stdSkewness k x| ≤
            C / (k : ℝ) + K * (Real.log (X : ℝ)) ^ (-(2 : ℝ)))) ∧
    (∃ X₀ : ℕ, 2 ≤ X₀ ∧ ∃ C_log : ℝ, 0 < C_log ∧ ∀ {X : ℕ}, X₀ ≤ X →
      let k : ℕ := ⌊c * Real.log (X : ℝ)⌋₊
      1 ≤ k ∧
      (∀ m : ℕ, |probIcc X (fun n => stdOddCount k n ≤ m) -
          edgeworthContCorrCDF stdSkewness k
            (((m : ℝ) + 1 / 2 - ((k : ℝ) / 3 + 1 / 9)) / Real.sqrt (2 * (k : ℝ) / 27))| ≤
          C_log / Real.log (X : ℝ)) ∧
      (∀ x : ℝ, |probIcc X (fun n => (stdOddCount k n : ℝ) ≤
            ((k : ℝ) / 3 + 1 / 9) + x * Real.sqrt (2 * (k : ℝ) / 27)) -
          edgeworthCDF ((k : ℝ) / 3 + 1 / 9) (Real.sqrt (2 * (k : ℝ) / 27)) stdSkewness k x| ≤
          C_log / Real.log (X : ℝ))) := by
  obtain ⟨K, hK, htv⟩ := standard_cdf_tv_coupling_Icc hc0 hclt
  obtain ⟨C, hC, hedge⟩ := stdOddCDF_edgeworth_exact
  have hmain : ∀ {X k : ℕ}, 2 ≤ X → 1 ≤ k → k ≤ ⌊c * Real.log (X : ℝ)⌋₊ →
      (∀ m : ℕ, |probIcc X (fun n => stdOddCount k n ≤ m) -
          edgeworthContCorrCDF stdSkewness k
            (((m : ℝ) + 1 / 2 - ((k : ℝ) / 3 + 1 / 9)) / Real.sqrt (2 * (k : ℝ) / 27))| ≤
          C / (k : ℝ) + K * (Real.log (X : ℝ)) ^ (-(2 : ℝ))) ∧
      (∀ x : ℝ, |probIcc X (fun n => (stdOddCount k n : ℝ) ≤
            ((k : ℝ) / 3 + 1 / 9) + x * Real.sqrt (2 * (k : ℝ) / 27)) -
          edgeworthCDF ((k : ℝ) / 3 + 1 / 9) (Real.sqrt (2 * (k : ℝ) / 27)) stdSkewness k x| ≤
          C / (k : ℝ) + K * (Real.log (X : ℝ)) ^ (-(2 : ℝ))) := by
    intro X k hX hk1 hk
    refine ⟨fun m => ?_, fun x => ?_⟩
    · have h1 := htv hX hk1 hk (m : ℝ)
      have hcongr : probIcc X (fun n => (stdOddCount k n : ℝ) ≤ (m : ℝ)) =
          probIcc X (fun n => stdOddCount k n ≤ m) :=
        probIcc_congr X fun n _ => by exact_mod_cast Iff.rfl
      rw [hcongr, stdOddCDF_eq_filter_be (Nat.cast_nonneg m), Nat.floor_natCast] at h1
      have h2 := (hedge k hk1).1 m
      have htri := abs_sub_le (probIcc X (fun n => stdOddCount k n ≤ m)) (stdOddCDF k m)
        (edgeworthContCorrCDF stdSkewness k (((m : ℝ) + 1 / 2 - ((k : ℝ) / 3 + 1 / 9)) / Real.sqrt (2 * (k : ℝ) / 27)))
      linarith only [htri, h1, h2]
    · have h1 := htv hX hk1 hk (((k : ℝ) / 3 + 1 / 9) + x * Real.sqrt (2 * (k : ℝ) / 27))
      have h2 := (hedge k hk1).2 x
      have htri := abs_sub_le
        (probIcc X (fun n => (stdOddCount k n : ℝ) ≤ ((k : ℝ) / 3 + 1 / 9) + x * Real.sqrt (2 * (k : ℝ) / 27)))
        (∑ j ∈ (Finset.range (k + 1)).filter
          (fun j : ℕ => (j : ℝ) ≤ ((k : ℝ) / 3 + 1 / 9) + x * Real.sqrt (2 * (k : ℝ) / 27)), stdOddPMF k j)
        (edgeworthCDF ((k : ℝ) / 3 + 1 / 9) (Real.sqrt (2 * (k : ℝ) / 27)) stdSkewness k x)
      linarith only [htri, h1, h2]
  refine ⟨⟨C, K, hC, hK, hmain⟩, ?_⟩
  obtain ⟨X₀, hX₀, C_log, hClog, hlog_bd⟩ := edgeworth_O_inv_log_of_floor_be hc0 hC hK
  refine ⟨X₀, hX₀, C_log, hClog, fun {X} hX => ?_⟩
  obtain ⟨hk1, hbd⟩ := hlog_bd hX
  have hX2 : 2 ≤ X := le_trans hX₀ hX
  have hm := hmain hX2 hk1 le_rfl
  exact ⟨hk1, fun m => le_trans (hm.1 m) hbd, fun x => le_trans (hm.2 x) hbd⟩

/-- **Unconditional Berry–Esseen Lattice Sharpness Across All 3 Maps (`collatz_berry_esseen_sharpness_Icc`)**:
on `[1, X]` up to `4.82×` past Terras, the raw Gaussian Berry–Esseen error attains the exact sharp
leading constants `1 / √(2 π)`, `1 / (2 √π)`, and `5 / (2 √(3 π))` up to `-O(1/k) - O((log X)^(-2))`,
proving that the `Θ(1 / √(log X))` Gaussian rate is unimprovable without the Edgeworth/lattice term! -/
theorem collatz_berry_esseen_sharpness_Icc {c_T c_S c_C : ℝ}
    (hcT0 : 0 < c_T) (hcT : c_T < 2 / Real.log (4 / 3 : ℝ))
    (hcS0 : 0 < c_S) (hcS : c_S < 1 / Real.log (4 / 3 : ℝ))
    (hcC0 : 0 < c_C) (hcC : c_C < 3 / Real.log (4 / 3 : ℝ)) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ {X : ℕ}, 2 ≤ X →
      (∀ k : ℕ, 2 ≤ k → k ≤ ⌊c_T * Real.log (X : ℝ)⌋₊ →
        ∃ x_T : ℝ, 1 / Real.sqrt (2 * Real.pi * (k : ℝ)) - C / (k : ℝ) - K * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) ≤
          |probIcc X (fun n => (compOddCount k n : ℝ) ≤ (k : ℝ) / 2 + x_T * (Real.sqrt (k : ℝ) / 2)) -
            gaussianCDF x_T|) ∧
      (∀ k : ℕ, 2 ≤ k → k ≤ ⌊c_S * Real.log (X : ℝ)⌋₊ →
        1 / (2 * Real.sqrt (Real.pi * (k : ℝ))) - C / (k : ℝ) - K * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) ≤
          |probIcc X (fun n => ((syracuseVals k (stripTwos n)).sum : ℝ) ≤ 2 * (k : ℝ)) - gaussianCDF 0|) ∧
      (∀ k : ℕ, 2 ≤ k → k ≤ ⌊c_C * Real.log (X : ℝ)⌋₊ →
        ∃ x_C : ℝ, 5 / (2 * Real.sqrt (3 * Real.pi * (k : ℝ))) - C / (k : ℝ) - K * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) ≤
          |probIcc X (fun n => (stdOddCount k n : ℝ) ≤
              ((k : ℝ) / 3 + 1 / 9) + x_C * Real.sqrt (2 * (k : ℝ) / 27)) -
            gaussianCDF x_C|) := by
  obtain ⟨C, hC, hsharp⟩ := ideal_berry_esseen_sharpness_lower
  obtain ⟨K_T, hKT, htv_T⟩ := compressed_cdf_tv_coupling_Icc hcT0 hcT
  obtain ⟨K_S, hKS, htv_S⟩ := syracuse_cdf_tv_coupling_Icc hcS0 hcS
  obtain ⟨K_C, hKC, htv_C⟩ := standard_cdf_tv_coupling_Icc hcC0 hcC
  refine ⟨C, K_T + K_S + K_C, hC, by positivity, fun {X} hX => ⟨?_, ?_, ?_⟩⟩
  · intro k hk2 hk
    obtain ⟨x_T, hlb⟩ := (hsharp k hk2).1
    refine ⟨x_T, ?_⟩
    have htv := htv_T hX (by omega) hk ((k : ℝ) / 2 + x_T * (Real.sqrt (k : ℝ) / 2))
    have htri := abs_sub_le
      (∑ j ∈ (Finset.range (k + 1)).filter
        (fun j : ℕ => (j : ℝ) ≤ (k : ℝ) / 2 + x_T * (Real.sqrt (k : ℝ) / 2)), compOddPMF k j)
      (probIcc X (fun n => (compOddCount k n : ℝ) ≤ (k : ℝ) / 2 + x_T * (Real.sqrt (k : ℝ) / 2)))
      (gaussianCDF x_T)
    rw [abs_sub_comm
      (∑ j ∈ (Finset.range (k + 1)).filter
        (fun j : ℕ => (j : ℝ) ≤ (k : ℝ) / 2 + x_T * (Real.sqrt (k : ℝ) / 2)), compOddPMF k j)
      (probIcc X (fun n => (compOddCount k n : ℝ) ≤ (k : ℝ) / 2 + x_T * (Real.sqrt (k : ℝ) / 2)))] at htri
    have hKge : K_T * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) ≤ (K_T + K_S + K_C) * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith only [hKS, hKC]) (by positivity)
    linarith only [hlb, htv, htri, hKge]
  · intro k hk2 hk
    have hlb := (hsharp k hk2).2.1
    have htv := htv_S hX (by omega) hk (2 * (k : ℝ))
    have htri := abs_sub_le
      (syrSumLaw k (fun S => (S : ℝ) ≤ 2 * (k : ℝ)))
      (probIcc X (fun n => ((syracuseVals k (stripTwos n)).sum : ℝ) ≤ 2 * (k : ℝ)))
      (gaussianCDF 0)
    rw [abs_sub_comm
      (syrSumLaw k (fun S => (S : ℝ) ≤ 2 * (k : ℝ)))
      (probIcc X (fun n => ((syracuseVals k (stripTwos n)).sum : ℝ) ≤ 2 * (k : ℝ)))] at htri
    have hKge : K_S * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) ≤ (K_T + K_S + K_C) * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith only [hKT, hKC]) (by positivity)
    linarith only [hlb, htv, htri, hKge]
  · intro k hk2 hk
    obtain ⟨x_C, hlb⟩ := (hsharp k hk2).2.2
    refine ⟨x_C, ?_⟩
    have htv := htv_C hX (by omega) hk (((k : ℝ) / 3 + 1 / 9) + x_C * Real.sqrt (2 * (k : ℝ) / 27))
    have htri := abs_sub_le
      (∑ j ∈ (Finset.range (k + 1)).filter
        (fun j : ℕ => (j : ℝ) ≤ ((k : ℝ) / 3 + 1 / 9) + x_C * Real.sqrt (2 * (k : ℝ) / 27)), stdOddPMF k j)
      (probIcc X (fun n => (stdOddCount k n : ℝ) ≤ ((k : ℝ) / 3 + 1 / 9) + x_C * Real.sqrt (2 * (k : ℝ) / 27)))
      (gaussianCDF x_C)
    rw [abs_sub_comm
      (∑ j ∈ (Finset.range (k + 1)).filter
        (fun j : ℕ => (j : ℝ) ≤ ((k : ℝ) / 3 + 1 / 9) + x_C * Real.sqrt (2 * (k : ℝ) / 27)), stdOddPMF k j)
      (probIcc X (fun n => (stdOddCount k n : ℝ) ≤ ((k : ℝ) / 3 + 1 / 9) + x_C * Real.sqrt (2 * (k : ℝ) / 27)))] at htri
    have hKge : K_C * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) ≤ (K_T + K_S + K_C) * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith only [hKT, hKS]) (by positivity)
    linarith only [hlb, htv, htri, hKge]

/-- Helper: evenness of `gaussianPDF`. -/
private lemma gaussianPDF_neg_be (t : ℝ) : gaussianPDF (-t) = gaussianPDF t := by
  unfold gaussianPDF; rw [neg_sq]

/-- Helper: `1`-Lipschitz bound on `gaussianPDF`. -/
private lemma gaussianPDF_lipschitz_be (x : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    |gaussianPDF (x - ε) - gaussianPDF x| ≤ ε := by
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · simp
  · have hφd : ∀ s : ℝ, HasDerivAt gaussianPDF (-s * gaussianPDF s) s := by
      intro s; unfold gaussianPDF
      have h1 : HasDerivAt (fun r : ℝ => -(r ^ 2 / 2)) (-s) s := by
        have hsq : HasDerivAt (fun r : ℝ => r ^ 2) (2 * s) s := by
          simpa using (hasDerivAt_pow 2 s)
        have hdiv : HasDerivAt (fun r : ℝ => r ^ 2 / 2) (2 * s / 2) s := hsq.div_const 2
        have hneg : HasDerivAt (fun r : ℝ => -(r ^ 2 / 2)) (-(2 * s / 2)) s := hdiv.neg
        convert hneg using 1; ring
      have h2 := (h1.exp).const_mul (1 / Real.sqrt (2 * Real.pi))
      convert h2 using 1; ring
    have hφ'_bd : ∀ s : ℝ, |-s * gaussianPDF s| ≤ 1 := by
      intro s; unfold gaussianPDF
      rw [abs_mul, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 1 / Real.sqrt (2 * Real.pi)),
        abs_of_pos (Real.exp_pos _)]
      have h1 : 1 / Real.sqrt (2 * Real.pi) ≤ 1 := by
        rw [div_le_one (Real.sqrt_pos.mpr (by positivity))]
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_le_sqrt (by linarith only [Real.pi_gt_three])
      have h2 : |s| * Real.exp (-(s ^ 2 / 2)) ≤ 1 := by
        have hsq : |s| ≤ 1 + s ^ 2 / 2 := by nlinarith only [sq_abs s, sq_nonneg (|s| - 1)]
        have hexp := Real.add_one_le_exp (s ^ 2 / 2)
        have hle : |s| ≤ Real.exp (s ^ 2 / 2) := by linarith only [hsq, hexp]
        have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt (Real.exp_pos (-(s ^ 2 / 2))))
        rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
      calc |s| * (1 / Real.sqrt (2 * Real.pi) * Real.exp (-(s ^ 2 / 2)))
          = (1 / Real.sqrt (2 * Real.pi)) * (|s| * Real.exp (-(s ^ 2 / 2))) := by ring
        _ ≤ 1 * 1 := mul_le_mul h1 h2 (by positivity) zero_le_one
        _ = 1 := one_mul 1
    obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope gaussianPDF (fun s => -s * gaussianPDF s)
      (by linarith only [hε_pos] : x - ε < x)
      (fun s _ => (hφd s).continuousAt.continuousWithinAt) (fun s _ => hφd s)
    rw [show x - (x - ε) = ε by ring, eq_div_iff (ne_of_gt hε_pos)] at hslope
    rw [show gaussianPDF (x - ε) - gaussianPDF x = -(gaussianPDF x - gaussianPDF (x - ε)) by ring,
      abs_neg, ← hslope, abs_mul, abs_of_pos hε_pos]
    have hmul := mul_le_mul_of_nonneg_right (hφ'_bd c) (le_of_lt hε_pos)
    linarith only [hmul]

/-- Helper: `8`-Lipschitz bound on `(s^2 - 1) * gaussianPDF s`. -/
private lemma hermite_gaussianPDF_lipschitz_be (x : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    |(((x - ε) ^ 2 - 1) * gaussianPDF (x - ε)) - ((x ^ 2 - 1) * gaussianPDF x)| ≤ 8 * ε := by
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · simp
  · set H : ℝ → ℝ := fun s => (s ^ 2 - 1) * gaussianPDF s
    set H' : ℝ → ℝ := fun s => (3 * s - s ^ 3) * gaussianPDF s
    have hHd : ∀ s : ℝ, HasDerivAt H (H' s) s := by
      intro s; dsimp only [H, H']
      have hφd : HasDerivAt gaussianPDF (-s * gaussianPDF s) s := by
        unfold gaussianPDF
        have h1 : HasDerivAt (fun r : ℝ => -(r ^ 2 / 2)) (-s) s := by
          have hsq : HasDerivAt (fun r : ℝ => r ^ 2) (2 * s) s := by
            simpa using (hasDerivAt_pow 2 s)
          have hdiv : HasDerivAt (fun r : ℝ => r ^ 2 / 2) (2 * s / 2) s := hsq.div_const 2
          have hneg : HasDerivAt (fun r : ℝ => -(r ^ 2 / 2)) (-(2 * s / 2)) s := hdiv.neg
          convert hneg using 1; ring
        have h2 := (h1.exp).const_mul (1 / Real.sqrt (2 * Real.pi))
        convert h2 using 1; ring
      have hpoly : HasDerivAt (fun r : ℝ => r ^ 2 - 1) (2 * s) s := by
        simpa using (hasDerivAt_pow 2 s).sub_const 1
      convert hpoly.mul hφd using 1; ring
    have hH'_bd : ∀ s : ℝ, |H' s| ≤ 8 := by
      intro s; dsimp only [H']; unfold gaussianPDF
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / Real.sqrt (2 * Real.pi) * Real.exp (-(s ^ 2 / 2)))]
      have h1 : 1 / Real.sqrt (2 * Real.pi) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) (by norm_num)]
        have hsq : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi) := calc
          (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
          _ ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_le_sqrt (by linarith only [Real.pi_gt_three])
        linarith only [hsq]
      set u := s ^ 2 / 2
      have hu_nn : 0 ≤ u := by positivity
      have htri : |3 * s - s ^ 3| ≤ 3 * |s| + |s| ^ 3 := by
        calc |3 * s - s ^ 3| ≤ |3 * s| + |s ^ 3| := abs_sub _ _
          _ = 3 * |s| + |s| ^ 3 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_pow]
      have hs1 : |s| ≤ 1 + u := by dsimp only [u]; nlinarith only [sq_abs s, sq_nonneg (|s| - 1)]
      have hs3 : |s| ^ 3 ≤ 1 + 4 * u ^ 2 := by
        have h4 : |s| ^ 4 = 4 * u ^ 2 := by
          dsimp only [u]; rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs]; ring
        have hle : |s| ^ 3 ≤ 1 + |s| ^ 4 := by
          by_cases h : |s| ≤ 1
          · have h3 : |s| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg s) h
            have h4' : 0 ≤ |s| ^ 4 := by positivity
            linarith only [h3, h4']
          · have h3 := pow_le_pow_right₀ (le_of_lt (lt_of_not_ge h)) (show 3 ≤ 4 by omega)
            linarith only [h3]
        linarith only [hle, h4]
      have hu0 : (1 : ℝ) ≤ Real.exp u := Real.one_le_exp hu_nn
      have hu1 := pow_le_factorial_mul_exp_be hu_nn 1
      have hu2 := pow_le_factorial_mul_exp_be hu_nn 2
      norm_num [Nat.factorial] at hu1 hu2
      have hpoly : |3 * s - s ^ 3| ≤ 16 * Real.exp u := by linarith only [htri, hs1, hs3, hu0, hu1, hu2]
      have hprod : |3 * s - s ^ 3| * Real.exp (-u) ≤ 16 := by
        have hmul := mul_le_mul_of_nonneg_right hpoly (le_of_lt (Real.exp_pos (-u)))
        rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul
      calc |3 * s - s ^ 3| * (1 / Real.sqrt (2 * Real.pi) * Real.exp (-u))
          = (1 / Real.sqrt (2 * Real.pi)) * (|3 * s - s ^ 3| * Real.exp (-u)) := by ring
        _ ≤ (1 / 2) * 16 := mul_le_mul h1 hprod (by positivity) (by norm_num)
        _ = 8 := by norm_num
    obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope H H' (by linarith only [hε_pos] : x - ε < x)
      (fun s _ => (hHd s).continuousAt.continuousWithinAt) (fun s _ => hHd s)
    rw [show x - (x - ε) = ε by ring, eq_div_iff (ne_of_gt hε_pos)] at hslope
    change |H (x - ε) - H x| ≤ 8 * ε
    rw [show H (x - ε) - H x = -(H x - H (x - ε)) by ring, abs_neg, ← hslope, abs_mul, abs_of_pos hε_pos]
    exact mul_le_mul_of_nonneg_right (hH'_bd c) (le_of_lt hε_pos)

/-- Helper: exact Edgeworth tail-asymmetry identity for `(1 - E(t)) - E(-t - ε)` (`0 ≤ ε ≤ 1/k`). -/
private lemma edgeworth_tail_asymmetry_be {μ σ γ₃ c_σ t ε : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hcσ : 0 < c_σ) (hσ_eq : σ = c_σ * Real.sqrt (k : ℝ))
    (hγ : |γ₃| ≤ 4) (hε0 : 0 ≤ ε) (hε_le : ε ≤ 1 / (k : ℝ)) :
    let θ₁ := Int.fract (μ + t * σ)
    let θ₂ := Int.fract (μ + (-t - ε) * σ)
    |((1 - edgeworthCDF μ σ γ₃ k t) - edgeworthCDF μ σ γ₃ k (-t - ε)) -
      (γ₃ / (3 * Real.sqrt (k : ℝ)) * (t ^ 2 - 1) - ((1 / 2 - θ₁) + (1 / 2 - θ₂)) / σ) * gaussianPDF t| ≤
      (7 + 1 / c_σ) / (k : ℝ) := by
  intro θ₁ θ₂
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hrtk_ge1 : (1 : ℝ) ≤ Real.sqrt (k : ℝ) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (k : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hk)
  have hσ_pos : 0 < σ := by rw [hσ_eq]; positivity
  have hneg_cdf := gaussianCDF_neg t
  have hneg_pdf := gaussianPDF_neg_be t
  have hrw : ((1 - edgeworthCDF μ σ γ₃ k t) - edgeworthCDF μ σ γ₃ k (-t - ε)) -
      (γ₃ / (3 * Real.sqrt (k : ℝ)) * (t ^ 2 - 1) - ((1 / 2 - θ₁) + (1 / 2 - θ₂)) / σ) * gaussianPDF t =
      (gaussianCDF (-t) - gaussianCDF (-t - ε)) -
      ((1 / 2 - θ₂) / σ) * (gaussianPDF (-t - ε) - gaussianPDF (-t)) +
      (γ₃ / (6 * Real.sqrt (k : ℝ))) *
        (((-t - ε) ^ 2 - 1) * gaussianPDF (-t - ε) - ((-t) ^ 2 - 1) * gaussianPDF (-t)) := by
    unfold edgeworthCDF
    change ((1 - (gaussianCDF t + ((1 / 2 - θ₁) / σ - γ₃ / (6 * Real.sqrt (k : ℝ)) * (t ^ 2 - 1)) * gaussianPDF t)) -
        (gaussianCDF (-t - ε) + ((1 / 2 - θ₂) / σ - γ₃ / (6 * Real.sqrt (k : ℝ)) * ((-t - ε) ^ 2 - 1)) * gaussianPDF (-t - ε))) -
        (γ₃ / (3 * Real.sqrt (k : ℝ)) * (t ^ 2 - 1) - ((1 / 2 - θ₁) + (1 / 2 - θ₂)) / σ) * gaussianPDF t = _
    rw [hneg_cdf, hneg_pdf]
    ring
  rw [hrw]
  have ht1 : |gaussianCDF (-t) - gaussianCDF (-t - ε)| ≤ 1 / (k : ℝ) := by
    rw [abs_sub_comm]
    exact le_trans (gaussianCDF_sub_le_be (-t) hε0) hε_le
  have ht2 : |((1 / 2 - θ₂) / σ) * (gaussianPDF (-t - ε) - gaussianPDF (-t))| ≤ (1 / c_σ) / (k : ℝ) := by
    rw [abs_mul, abs_div, abs_of_pos hσ_pos]
    have hθ₂0 : 0 ≤ θ₂ := Int.fract_nonneg _
    have hθ₂1 : θ₂ < 1 := Int.fract_lt_one _
    have hhalf : |1 / 2 - θ₂| ≤ 1 := abs_le.mpr ⟨by linarith only [hθ₂1], by linarith only [hθ₂0]⟩
    have h1σ : 1 / σ ≤ 1 / c_σ := by
      rw [hσ_eq]
      exact div_le_div_of_nonneg_left zero_le_one hcσ (by nlinarith only [hcσ, hrtk_ge1])
    calc |1 / 2 - θ₂| / σ * |gaussianPDF (-t - ε) - gaussianPDF (-t)|
        ≤ (1 / σ) * ε := mul_le_mul (div_le_div_of_nonneg_right hhalf (le_of_lt hσ_pos))
          (gaussianPDF_lipschitz_be (-t) hε0) (abs_nonneg _) (by positivity)
      _ ≤ (1 / c_σ) * (1 / (k : ℝ)) := mul_le_mul h1σ hε_le hε0 (by positivity)
      _ = (1 / c_σ) / (k : ℝ) := by ring
  have ht3 : |(γ₃ / (6 * Real.sqrt (k : ℝ))) *
      (((-t - ε) ^ 2 - 1) * gaussianPDF (-t - ε) - ((-t) ^ 2 - 1) * gaussianPDF (-t))| ≤ 6 / (k : ℝ) := by
    rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < 6 * Real.sqrt (k : ℝ))]
    have hγ6 : |γ₃| / (6 * Real.sqrt (k : ℝ)) ≤ 4 / 6 := by
      calc |γ₃| / (6 * Real.sqrt (k : ℝ)) ≤ 4 / (6 * Real.sqrt (k : ℝ)) :=
            div_le_div_of_nonneg_right hγ (by positivity)
        _ ≤ 4 / 6 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [hrtk_ge1])
    calc |γ₃| / (6 * Real.sqrt (k : ℝ)) *
          |((-t - ε) ^ 2 - 1) * gaussianPDF (-t - ε) - ((-t) ^ 2 - 1) * gaussianPDF (-t)|
        ≤ (4 / 6) * (8 * ε) := mul_le_mul hγ6 (hermite_gaussianPDF_lipschitz_be (-t) hε0) (abs_nonneg _) (by positivity)
      _ ≤ (4 / 6) * (8 * (1 / (k : ℝ))) := mul_le_mul_of_nonneg_left (by linarith only [hε_le]) (by positivity)
      _ ≤ 6 / (k : ℝ) := by
          have : (4 / 6 : ℝ) * (8 * (1 / (k : ℝ))) = (16 / 3) / (k : ℝ) := by ring
          rw [this]; exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hk_pos)
  have htri1 := abs_add_le
    ((gaussianCDF (-t) - gaussianCDF (-t - ε)) - ((1 / 2 - θ₂) / σ) * (gaussianPDF (-t - ε) - gaussianPDF (-t)))
    ((γ₃ / (6 * Real.sqrt (k : ℝ))) * (((-t - ε) ^ 2 - 1) * gaussianPDF (-t - ε) - ((-t) ^ 2 - 1) * gaussianPDF (-t)))
  have htri2 := abs_sub
    (gaussianCDF (-t) - gaussianCDF (-t - ε))
    (((1 / 2 - θ₂) / σ) * (gaussianPDF (-t - ε) - gaussianPDF (-t)))
  have hsum : 1 / (k : ℝ) + (1 / c_σ) / (k : ℝ) + 6 / (k : ℝ) = (7 + 1 / c_σ) / (k : ℝ) := by ring
  linarith only [htri1, htri2, ht1, ht2, ht3, hsum]

/-- **Unconditional 3-Way Edgeworth Skewness Asymmetry Across All 3 Collatz Maps (`4.82×` Past Terras)**:
on `[1, X]` up to `4.82×` past Terras, the signed tail asymmetry `ℙ(Z_k > t) - ℙ(Z_k < -t)` cleanly
separates ALL 3 Collatz maps:
1. **Compressed `T^k` (`γ_3 = 0`)**: symmetric to `O((log X)^(-2))` for EVERY `t : ℝ`!
2. **Syracuse `S^k` (`γ_3 = +3/√2 > 0`)**: strictly positive `+Θ(1/√k)` right-tail excess at `t = 2`!
3. **Standard `C^k` (`γ_3 = -√(3/2) < 0`)**: strictly negative `-Θ(1/√k)` left-tail excess at `t = 4`! -/
theorem collatz_edgeworth_skewness_asymmetry_Icc {c_T c_S c_C : ℝ}
    (hcT0 : 0 < c_T) (hcT : c_T < 2 / Real.log (4 / 3 : ℝ))
    (hcS0 : 0 < c_S) (hcS : c_S < 1 / Real.log (4 / 3 : ℝ))
    (hcC0 : 0 < c_C) (hcC : c_C < 3 / Real.log (4 / 3 : ℝ)) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ {X : ℕ}, 2 ≤ X →
      (∀ k : ℕ, 1 ≤ k → k ≤ ⌊c_T * Real.log (X : ℝ)⌋₊ → ∀ t : ℝ,
        |probIcc X (fun n => (k : ℝ) / 2 + t * (Real.sqrt (k : ℝ) / 2) < (compOddCount k n : ℝ)) -
          probIcc X (fun n => (compOddCount k n : ℝ) < (k : ℝ) / 2 - t * (Real.sqrt (k : ℝ) / 2))| ≤
          K * (Real.log (X : ℝ)) ^ (-(2 : ℝ))) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ ⌊c_S * Real.log (X : ℝ)⌋₊ →
        (Real.sqrt 2 * gaussianPDF 2) / Real.sqrt (k : ℝ) - C / (k : ℝ) - K * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) ≤
          probIcc X (fun n => 2 * (k : ℝ) + 2 * Real.sqrt (2 * (k : ℝ)) < ((syracuseVals k (stripTwos n)).sum : ℝ)) -
          probIcc X (fun n => ((syracuseVals k (stripTwos n)).sum : ℝ) < 2 * (k : ℝ) - 2 * Real.sqrt (2 * (k : ℝ)))) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ ⌊c_C * Real.log (X : ℝ)⌋₊ →
        probIcc X (fun n => ((k : ℝ) / 3 + 1 / 9) + 4 * Real.sqrt (2 * (k : ℝ) / 27) < (stdOddCount k n : ℝ)) -
        probIcc X (fun n => (stdOddCount k n : ℝ) < ((k : ℝ) / 3 + 1 / 9) - 4 * Real.sqrt (2 * (k : ℝ) / 27)) ≤
          -(Real.sqrt 6 * gaussianPDF 4) / Real.sqrt (k : ℝ) + C / (k : ℝ) + K * (Real.log (X : ℝ)) ^ (-(2 : ℝ))) := by
  obtain ⟨K_T, hKT, htv_T⟩ := compressed_cdf_tv_coupling_Icc hcT0 hcT
  obtain ⟨⟨C_S, K_S, hCS, hKS, hE_S⟩, _⟩ := syracuse_valSum_edgeworth_Icc hcS0 hcS
  obtain ⟨⟨C_C, K_C, hCC, hKC, hE_C⟩, _⟩ := standard_oddCount_edgeworth_Icc hcC0 hcC
  refine ⟨2 * C_S + 2 * C_C + 20, 2 * K_T + 2 * K_S + 2 * K_C, by positivity, by positivity,
    fun {X} hX => ⟨?_, ?_, ?_⟩⟩
  · -- Map 1 (`T^k`): exact `Bin(k, 1/2)` symmetry gives `O((log X)^(-2))` for ALL `t : ℝ`!
    intro k hk1 hk t
    have hX1 : 1 ≤ X := by omega
    set y₁ : ℝ := (k : ℝ) / 2 + t * (Real.sqrt (k : ℝ) / 2)
    set y₂ : ℝ := (k : ℝ) / 2 - t * (Real.sqrt (k : ℝ) / 2)
    obtain ⟨δ, _, _, hδ_iff⟩ := nat_lt_iff_le_sub_eps_be y₂ (show (0 : ℝ) < 1 by norm_num)
    have hp1 : probIcc X (fun n => y₁ < (compOddCount k n : ℝ)) =
        1 - probIcc X (fun n => (compOddCount k n : ℝ) ≤ y₁) := by
      rw [← probIcc_compl_be hX1]
      exact probIcc_congr X fun n _ => not_le.symm
    have hp2 : probIcc X (fun n => (compOddCount k n : ℝ) < y₂) =
        probIcc X (fun n => (compOddCount k n : ℝ) ≤ y₂ - δ) :=
      probIcc_congr X fun n _ => hδ_iff (compOddCount k n)
    -- Exact ideal symmetry: `1 - ∑_{j ≤ y₁} compOddPMF k j = ∑_{j ≤ y₂ - δ} compOddPMF k j`!
    have hsymm_ideal : 1 - ∑ j ∈ (Finset.range (k + 1)).filter (fun j : ℕ => (j : ℝ) ≤ y₁), compOddPMF k j =
        ∑ j ∈ (Finset.range (k + 1)).filter (fun j : ℕ => (j : ℝ) ≤ y₂ - δ), compOddPMF k j := by
      have hpart : (∑ j ∈ (Finset.range (k + 1)).filter (fun j : ℕ => (j : ℝ) ≤ y₁), compOddPMF k j) +
          (∑ j ∈ (Finset.range (k + 1)).filter (fun j : ℕ => y₁ < (j : ℝ)), compOddPMF k j) = 1 := by
        rw [← Finset.sum_union, show (Finset.range (k + 1)).filter (fun j : ℕ => (j : ℝ) ≤ y₁) ∪
            (Finset.range (k + 1)).filter (fun j : ℕ => y₁ < (j : ℝ)) = Finset.range (k + 1) by
          ext j; simp only [Finset.mem_union, Finset.mem_filter]; exact ⟨fun h => by rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1,
            fun h => by rcases le_or_gt (j : ℝ) y₁ with hle | hgt; exact Or.inl ⟨h, hle⟩; exact Or.inr ⟨h, hgt⟩⟩,
          compOddPMF_sum_eq_one k]
        rw [Finset.disjoint_left]; intro j h1 h2
        have a1 := (Finset.mem_filter.mp h1).2; have a2 := (Finset.mem_filter.mp h2).2
        linarith only [a1, a2]
      have hbij : ∑ j ∈ (Finset.range (k + 1)).filter (fun j : ℕ => y₁ < (j : ℝ)), compOddPMF k j =
          ∑ j ∈ (Finset.range (k + 1)).filter (fun j : ℕ => (j : ℝ) ≤ y₂ - δ), compOddPMF k j := by
        refine Finset.sum_bij (fun j _ => k - j) ?_ ?_ ?_ ?_
        · intro j hj
          rcases Finset.mem_filter.mp hj with ⟨hjr, hgt⟩
          have hjk : j ≤ k := by rw [Finset.mem_range] at hjr; omega
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), (hδ_iff (k - j)).mp ?_⟩
          rw [Nat.cast_sub hjk]; dsimp only [y₁, y₂] at hgt ⊢; linarith only [hgt]
        · intro j₁ hj₁ j₂ hj₂ heq
          have h1 : j₁ ≤ k := by have := Finset.mem_range.mp (Finset.mem_filter.mp hj₁).1; omega
          have h2 : j₂ ≤ k := by have := Finset.mem_range.mp (Finset.mem_filter.mp hj₂).1; omega
          omega
        · intro m hm
          rcases Finset.mem_filter.mp hm with ⟨hmr, hle⟩
          have hmk : m ≤ k := by rw [Finset.mem_range] at hmr; omega
          have hlt := (hδ_iff m).mpr hle
          refine ⟨k - m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
          rw [Nat.cast_sub hmk]; dsimp only [y₁, y₂] at hlt ⊢; linarith only [hlt]
        · intro j hj
          have hjk : j ≤ k := by have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1; omega
          exact (compOddPMF_symm hjk).symm
      linarith only [hpart, hbij]
    rw [hp1, hp2]
    have htv1 := htv_T hX hk1 hk y₁
    have htv2 := htv_T hX hk1 hk (y₂ - δ)
    set p1 := probIcc X (fun n => (compOddCount k n : ℝ) ≤ y₁)
    set p2 := probIcc X (fun n => (compOddCount k n : ℝ) ≤ y₂ - δ)
    set q1 := ∑ j ∈ (Finset.range (k + 1)).filter (fun j : ℕ => (j : ℝ) ≤ y₁), compOddPMF k j
    set q2 := ∑ j ∈ (Finset.range (k + 1)).filter (fun j : ℕ => (j : ℝ) ≤ y₂ - δ), compOddPMF k j
    have hrw : (1 - p1) - p2 = -(p1 - q1) - (p2 - q2) := by linarith only [hsymm_ideal]
    rw [hrw]
    have htri := abs_sub (-(p1 - q1)) (p2 - q2)
    rw [abs_neg] at htri
    have hKge : 2 * K_T * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) ≤
        (2 * K_T + 2 * K_S + 2 * K_C) * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith only [hKS, hKC]) (by positivity)
    linarith only [htri, htv1, htv2, hKge]
  · -- Map 2 (`S^k`): strictly positive `+Θ(1/√k)` right-skewness at `t = 2`!
    intro k hk1 hk
    have hX1 : 1 ≤ X := by omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    set μ : ℝ := 2 * (k : ℝ)
    set σ : ℝ := Real.sqrt (2 * (k : ℝ))
    have hσ_pos : 0 < σ := by dsimp only [σ]; positivity
    have hσ_eq : σ = Real.sqrt 2 * Real.sqrt (k : ℝ) := Real.sqrt_mul (by norm_num) (k : ℝ)
    obtain ⟨δ, hδ_pos, hδ_le, hδ_iff⟩ := nat_lt_iff_le_sub_eps_be (μ - 2 * σ) (show 0 < σ / (k : ℝ) by positivity)
    set ε : ℝ := δ / σ
    have hε0 : 0 ≤ ε := by positivity
    have hε_le : ε ≤ 1 / (k : ℝ) := by
      dsimp only [ε]; rw [div_le_div_iff₀ hσ_pos hk_pos]
      have := (le_div_iff₀ hk_pos).mp hδ_le; linarith only [this]
    have hp1 : probIcc X (fun n => μ + 2 * σ < ((syracuseVals k (stripTwos n)).sum : ℝ)) =
        1 - probIcc X (fun n => ((syracuseVals k (stripTwos n)).sum : ℝ) ≤ μ + 2 * σ) := by
      rw [← probIcc_compl_be hX1]; exact probIcc_congr X fun n _ => not_le.symm
    have hp2 : probIcc X (fun n => ((syracuseVals k (stripTwos n)).sum : ℝ) < μ - 2 * σ) =
        probIcc X (fun n => ((syracuseVals k (stripTwos n)).sum : ℝ) ≤ μ + (-2 - ε) * σ) := by
      refine probIcc_congr X fun n _ => ?_
      rw [hδ_iff]
      have heq : μ + (-2 - ε) * σ = μ - 2 * σ - δ := by dsimp only [ε]; field_simp [ne_of_gt hσ_pos]; ring
      rw [heq]
    rw [hp1, hp2]
    have hE1 := (hE_S hX hk1 hk).2 2
    have hE2 := (hE_S hX hk1 hk).2 (-2 - ε)
    have hγ : |syrSkewness| ≤ 4 := by
      unfold syrSkewness; rw [abs_of_pos (by positivity)]
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by norm_num)
      linarith only [h1]
    have hasym := edgeworth_tail_asymmetry_be (μ := μ) (σ := σ) (γ₃ := syrSkewness) (c_σ := Real.sqrt 2)
      (t := 2) (ε := ε) hk1 (by positivity) hσ_eq hγ hε0 hε_le
    set θ₁ := Int.fract (μ + 2 * σ)
    set θ₂ := Int.fract (μ + (-2 - ε) * σ)
    have hmain_lb : (Real.sqrt 2 * gaussianPDF 2) / Real.sqrt (k : ℝ) ≤
        (syrSkewness / (3 * Real.sqrt (k : ℝ)) * ((2 : ℝ) ^ 2 - 1) - ((1 / 2 - θ₁) + (1 / 2 - θ₂)) / σ) *
          gaussianPDF 2 := by
      have hθ1 : 0 ≤ θ₁ := Int.fract_nonneg _
      have hθ2 : 0 ≤ θ₂ := Int.fract_nonneg _
      have hsum_θ : (1 / 2 - θ₁) + (1 / 2 - θ₂) ≤ 1 := by linarith only [hθ1, hθ2]
      have hskew : syrSkewness / (3 * Real.sqrt (k : ℝ)) * ((2 : ℝ) ^ 2 - 1) = 3 / σ := by
        unfold syrSkewness; rw [hσ_eq]
        have hrt2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
        have hrtk : Real.sqrt (k : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hk_pos)
        field_simp [hrt2, hrtk]; ring
      have h2σ : 2 / σ = Real.sqrt 2 / Real.sqrt (k : ℝ) := by
        rw [hσ_eq]
        have hsq : (2 / (Real.sqrt 2 * Real.sqrt (k : ℝ))) ^ 2 = (Real.sqrt 2 / Real.sqrt (k : ℝ)) ^ 2 := by
          rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (le_of_lt hk_pos)]
          field_simp [ne_of_gt hk_pos]
        nlinarith only [hsq, show 0 < 2 / (Real.sqrt 2 * Real.sqrt (k : ℝ)) by positivity,
          show 0 < Real.sqrt 2 / Real.sqrt (k : ℝ) by positivity]
      have hcoeff : 2 / σ ≤ syrSkewness / (3 * Real.sqrt (k : ℝ)) * ((2 : ℝ) ^ 2 - 1) - ((1 / 2 - θ₁) + (1 / 2 - θ₂)) / σ := by
        rw [hskew]
        have hdiv : ((1 / 2 - θ₁) + (1 / 2 - θ₂)) / σ ≤ 1 / σ := div_le_div_of_nonneg_right hsum_θ (le_of_lt hσ_pos)
        linarith only [hdiv, show (3 : ℝ) / σ - 1 / σ = 2 / σ by ring]
      have hpdf_pos : 0 < gaussianPDF 2 := gaussianPDF_pos 2
      have hmul := mul_le_mul_of_nonneg_right hcoeff (le_of_lt hpdf_pos)
      rw [h2σ] at hmul
      linarith only [hmul, show Real.sqrt 2 / Real.sqrt (k : ℝ) * gaussianPDF 2 =
        (Real.sqrt 2 * gaussianPDF 2) / Real.sqrt (k : ℝ) by ring]
    have hrt2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by norm_num)
    have h71 : (7 + 1 / Real.sqrt 2) / (k : ℝ) ≤ 20 / (k : ℝ) := by
      have h1 : 1 / Real.sqrt 2 ≤ 1 := (div_le_one (by positivity)).mpr hrt2_ge1
      exact div_le_div_of_nonneg_right (by linarith only [h1]) (le_of_lt hk_pos)
    have hCge : (2 * C_S + 20) / (k : ℝ) ≤ (2 * C_S + 2 * C_C + 20) / (k : ℝ) :=
      div_le_div_of_nonneg_right (by linarith only [hCC]) (le_of_lt hk_pos)
    have hKge : 2 * K_S * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) ≤
        (2 * K_T + 2 * K_S + 2 * K_C) * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith only [hKT, hKC]) (by positivity)
    have hE1_hi := (abs_le.mp hE1).2
    have hE2_hi := (abs_le.mp hE2).2
    have ha_lo := (abs_le.mp hasym).1
    have hsumC : C_S / (k : ℝ) + C_S / (k : ℝ) + 20 / (k : ℝ) = (2 * C_S + 20) / (k : ℝ) := by ring
    linarith only [hmain_lb, hE1_hi, hE2_hi, ha_lo, h71, hCge, hKge, hsumC]
  · -- Map 3 (`C^k`): strictly negative `-Θ(1/√k)` left-skewness at `t = 4`!
    intro k hk1 hk
    have hX1 : 1 ≤ X := by omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    set μ : ℝ := (k : ℝ) / 3 + 1 / 9
    set σ : ℝ := Real.sqrt (2 * (k : ℝ) / 27)
    have hσ_pos : 0 < σ := by dsimp only [σ]; positivity
    have hσ_eq : σ = Real.sqrt (2 / 27) * Real.sqrt (k : ℝ) := by
      dsimp only [σ]; rw [show 2 * (k : ℝ) / 27 = (2 / 27) * (k : ℝ) by ring, Real.sqrt_mul (by norm_num)]
    obtain ⟨δ, hδ_pos, hδ_le, hδ_iff⟩ := nat_lt_iff_le_sub_eps_be (μ - 4 * σ) (show 0 < σ / (k : ℝ) by positivity)
    set ε : ℝ := δ / σ
    have hε0 : 0 ≤ ε := by positivity
    have hε_le : ε ≤ 1 / (k : ℝ) := by
      dsimp only [ε]; rw [div_le_div_iff₀ hσ_pos hk_pos]
      have := (le_div_iff₀ hk_pos).mp hδ_le; linarith only [this]
    have hp1 : probIcc X (fun n => μ + 4 * σ < (stdOddCount k n : ℝ)) =
        1 - probIcc X (fun n => (stdOddCount k n : ℝ) ≤ μ + 4 * σ) := by
      rw [← probIcc_compl_be hX1]; exact probIcc_congr X fun n _ => not_le.symm
    have hp2 : probIcc X (fun n => (stdOddCount k n : ℝ) < μ - 4 * σ) =
        probIcc X (fun n => (stdOddCount k n : ℝ) ≤ μ + (-4 - ε) * σ) := by
      refine probIcc_congr X fun n _ => ?_
      rw [hδ_iff]
      have heq : μ + (-4 - ε) * σ = μ - 4 * σ - δ := by dsimp only [ε]; field_simp [ne_of_gt hσ_pos]; ring
      rw [heq]
    rw [hp1, hp2]
    have hE1 := (hE_C hX hk1 hk).2 4
    have hE2 := (hE_C hX hk1 hk).2 (-4 - ε)
    have hγ : |stdSkewness| ≤ 4 := by
      unfold stdSkewness; rw [abs_neg, abs_of_pos (by positivity)]
      calc Real.sqrt (3 / 2) ≤ Real.sqrt (4 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
        _ = 4 := Real.sqrt_sq (by norm_num)
    have hasym := edgeworth_tail_asymmetry_be (μ := μ) (σ := σ) (γ₃ := stdSkewness) (c_σ := Real.sqrt (2 / 27))
      (t := 4) (ε := ε) hk1 (by positivity) hσ_eq hγ hε0 hε_le
    set θ₁ := Int.fract (μ + 4 * σ)
    set θ₂ := Int.fract (μ + (-4 - ε) * σ)
    have hmain_ub :
        (stdSkewness / (3 * Real.sqrt (k : ℝ)) * ((4 : ℝ) ^ 2 - 1) - ((1 / 2 - θ₁) + (1 / 2 - θ₂)) / σ) *
          gaussianPDF 4 ≤ -(Real.sqrt 6 * gaussianPDF 4) / Real.sqrt (k : ℝ) := by
      have hθ1 : θ₁ < 1 := Int.fract_lt_one _
      have hθ2 : θ₂ < 1 := Int.fract_lt_one _
      have hsum_θ : -1 ≤ (1 / 2 - θ₁) + (1 / 2 - θ₂) := by linarith only [hθ1, hθ2]
      have hinv_σ : 1 / σ = 9 / Real.sqrt (6 * (k : ℝ)) := by
        dsimp only [σ]
        have hsq : (1 / Real.sqrt (2 * (k : ℝ) / 27)) ^ 2 = (9 / Real.sqrt (6 * (k : ℝ))) ^ 2 := by
          rw [div_pow, div_pow, one_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          field_simp [ne_of_gt hk_pos]; ring
        nlinarith only [hsq, show 0 < 1 / Real.sqrt (2 * (k : ℝ) / 27) by positivity,
          show 0 < 9 / Real.sqrt (6 * (k : ℝ)) by positivity]
      have hskew : stdSkewness / (3 * Real.sqrt (k : ℝ)) * ((4 : ℝ) ^ 2 - 1) = -15 / Real.sqrt (6 * (k : ℝ)) := by
        unfold stdSkewness
        have hsq : (Real.sqrt (3 / 2) / (3 * Real.sqrt (k : ℝ)) * 15) ^ 2 = (15 / Real.sqrt (6 * (k : ℝ))) ^ 2 := by
          rw [mul_pow, div_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 2),
            Real.sq_sqrt (le_of_lt hk_pos), Real.sq_sqrt (by positivity)]
          field_simp [ne_of_gt hk_pos]; ring
        have heq : Real.sqrt (3 / 2) / (3 * Real.sqrt (k : ℝ)) * 15 = 15 / Real.sqrt (6 * (k : ℝ)) := by
          nlinarith only [hsq, show 0 < Real.sqrt (3 / 2) / (3 * Real.sqrt (k : ℝ)) * 15 by positivity,
            show 0 < 15 / Real.sqrt (6 * (k : ℝ)) by positivity]
        rw [show ((4 : ℝ) ^ 2 - 1) = 15 by norm_num, neg_div, neg_mul, heq, ← neg_div]
      have h6_eq : 6 / Real.sqrt (6 * (k : ℝ)) = Real.sqrt 6 / Real.sqrt (k : ℝ) := by
        have hsq : (6 / Real.sqrt (6 * (k : ℝ))) ^ 2 = (Real.sqrt 6 / Real.sqrt (k : ℝ)) ^ 2 := by
          rw [div_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num), Real.sq_sqrt (le_of_lt hk_pos)]
          field_simp [ne_of_gt hk_pos]
        nlinarith only [hsq, show 0 < 6 / Real.sqrt (6 * (k : ℝ)) by positivity,
          show 0 < Real.sqrt 6 / Real.sqrt (k : ℝ) by positivity]
      have hcoeff : stdSkewness / (3 * Real.sqrt (k : ℝ)) * ((4 : ℝ) ^ 2 - 1) - ((1 / 2 - θ₁) + (1 / 2 - θ₂)) / σ ≤
          -(Real.sqrt 6 / Real.sqrt (k : ℝ)) := by
        rw [hskew, ← h6_eq]
        have hdiv : -1 / σ ≤ ((1 / 2 - θ₁) + (1 / 2 - θ₂)) / σ := div_le_div_of_nonneg_right hsum_θ (le_of_lt hσ_pos)
        rw [neg_div, hinv_σ] at hdiv
        linarith only [hdiv, show -(15 / Real.sqrt (6 * (k : ℝ))) + 9 / Real.sqrt (6 * (k : ℝ)) =
          -(6 / Real.sqrt (6 * (k : ℝ))) by ring, show -15 / Real.sqrt (6 * (k : ℝ)) = -(15 / Real.sqrt (6 * (k : ℝ))) by ring]
      have hpdf_pos : 0 < gaussianPDF 4 := gaussianPDF_pos 4
      have hmul := mul_le_mul_of_nonneg_right hcoeff (le_of_lt hpdf_pos)
      linarith only [hmul, show -(Real.sqrt 6 / Real.sqrt (k : ℝ)) * gaussianPDF 4 =
        -(Real.sqrt 6 * gaussianPDF 4) / Real.sqrt (k : ℝ) by ring]
    have hcσ_ge : (1 / 4 : ℝ) ≤ Real.sqrt (2 / 27) := by
      calc (1 / 4 : ℝ) = Real.sqrt ((1 / 4) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt (2 / 27) := Real.sqrt_le_sqrt (by norm_num)
    have h74 : (7 + 1 / Real.sqrt (2 / 27)) / (k : ℝ) ≤ 20 / (k : ℝ) := by
      have h1 : 1 / Real.sqrt (2 / 27) ≤ 4 := by
        rw [div_le_iff₀ (by positivity)]; linarith only [hcσ_ge]
      exact div_le_div_of_nonneg_right (by linarith only [h1]) (le_of_lt hk_pos)
    have hCge : (2 * C_C + 20) / (k : ℝ) ≤ (2 * C_S + 2 * C_C + 20) / (k : ℝ) :=
      div_le_div_of_nonneg_right (by linarith only [hCS]) (le_of_lt hk_pos)
    have hKge : 2 * K_C * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) ≤
        (2 * K_T + 2 * K_S + 2 * K_C) * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith only [hKT, hKS]) (by positivity)
    have hE1_lo := (abs_le.mp hE1).1
    have hE2_lo := (abs_le.mp hE2).1
    have ha_hi := (abs_le.mp hasym).2
    have hsumC : C_C / (k : ℝ) + C_C / (k : ℝ) + 20 / (k : ℝ) = (2 * C_C + 20) / (k : ℝ) := by ring
    linarith only [hmain_ub, hE1_lo, hE2_lo, ha_hi, h74, hCge, hKge, hsumC]

end UnconditionalEdgeworthAndAsymmetry

/-!
## Part 5 — Master Capstone (`collatz_berry_esseen_and_edgeworth_master`)
-/

/-- **Master Capstone Theorem (`collatz_berry_esseen_and_edgeworth_master`)**:
Unites all five quantitative Berry–Esseen and Edgeworth theorems across ALL 3 Collatz maps
(`T^k`, `S^k`, `C^k`) unconditionally up to `4.82×` past the Terras barrier on `[1, X]`:
1. **Exact Algebraic Skewness & Excess-Kurtosis Trichotomy**:
   `γ_3(C) = -√(3/2) < γ_3(T) = 0 < γ_3(S) = +3/√2`, `|γ_3(S)| = √3 |γ_3(C)|`,
   `κ_4(T) = -2 < κ_4(C) = -1/2 < 0 < κ_4(S) = +13/2`.
2. **Unconditional `4.82×`-Past-Terras Sharp Berry–Esseen (Step Counts & Log Heights)**:
   Exact sharp leading constants `1/√(2π) < 2/5` (`T^k`), `1/(2√π) < 3/10` (`S^k`),
   `5/(2√(3π)) < 5/6` (`C^k` at `k/3 + 1/9`), and `√(3/π) < 1` (`C^k` at `k/3`) for BOTH
   odd-step/valuation counts AND log-height changes!
3. **Unconditional `4.82×`-Past-Terras `O(1 / log X)` 1-Term Edgeworth Expansion**:
   Both continuity-corrected AND lattice-sawtooth 1-term Edgeworth expansions across all 3 maps
   at rate `O(1 / log X)` along `k = ⌊c log X⌋₊` (a full `√(log X)` factor better than Berry–Esseen!).
4. **Unconditional `Θ(1 / √k)` Berry–Esseen Lattice Sharpness**:
   The raw Gaussian error is unimprovably `≥ c_sharp / √k - O(1/k) - O((log X)^(-2))` across all 3 maps.
5. **Unconditional 3-Way Edgeworth Skewness Asymmetry**:
   `O((log X)^(-2))` symmetry for `T^k`, strictly positive `+Θ(1/√k)` right-skewness at `t = 2` for
   `S^k`, and strictly negative `-Θ(1/√k)` left-skewness at `t = 4` for `C^k`. -/
theorem collatz_berry_esseen_and_edgeworth_master {c_T c_S c_C : ℝ}
    (hcT0 : 0 < c_T) (hcT : c_T < 2 / Real.log (4 / 3 : ℝ))
    (hcS0 : 0 < c_S) (hcS : c_S < 1 / Real.log (4 / 3 : ℝ))
    (hcC0 : 0 < c_C) (hcC : c_C < 3 / Real.log (4 / 3 : ℝ)) :
    -- (1) Three-way skewness & excess-kurtosis trichotomy
    (stdSkewness < compSkewness ∧ compSkewness < syrSkewness ∧
      syrSkewness = Real.sqrt 3 * (-stdSkewness) ∧
      compExcessKurtosis < stdExcessKurtosis ∧ stdExcessKurtosis < 0 ∧ 0 < syrExcessKurtosis) ∧
    -- (2) Sharp Berry–Esseen leading-constant bounds
    (1 / Real.sqrt (2 * Real.pi) < 2 / 5 ∧
      1 / (2 * Real.sqrt Real.pi) < 3 / 10 ∧
      5 / (2 * Real.sqrt (3 * Real.pi)) < 5 / 6 ∧
      Real.sqrt (3 / Real.pi) < 1) ∧
    -- (3) Unconditional 4.82×-past-Terras sharp Berry–Esseen on `[1, X]` (counts + log heights)
    ((∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ {X k : ℕ}, 2 ≤ X → 1 ≤ k → k ≤ ⌊c_T * Real.log (X : ℝ)⌋₊ → ∀ x : ℝ,
        |probIcc X (fun n => (compOddCount k n : ℝ) ≤ (k : ℝ) / 2 + x * (Real.sqrt (k : ℝ) / 2)) - gaussianCDF x| ≤
          1 / Real.sqrt (2 * Real.pi * (k : ℝ)) + C / (k : ℝ) + K * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) ∧
        |probIcc X (fun n => Real.log (compIter k n : ℝ) - Real.log (n : ℝ) ≤
            (k : ℝ) * (Real.log (3 / 4 : ℝ) / 2) + x * ((Real.sqrt (k : ℝ) / 2) * Real.log 3)) - gaussianCDF x| ≤
          1 / Real.sqrt (2 * Real.pi * (k : ℝ)) + C / (k : ℝ) + K * (Real.log (X : ℝ)) ^ (-(2 : ℝ))) ∧
     (∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ {X k : ℕ}, 2 ≤ X → 1 ≤ k → k ≤ ⌊c_S * Real.log (X : ℝ)⌋₊ → ∀ x : ℝ,
        |probIcc X (fun n => ((syracuseVals k (stripTwos n)).sum : ℝ) ≤
            2 * (k : ℝ) + x * Real.sqrt (2 * (k : ℝ))) - gaussianCDF x| ≤
          1 / (2 * Real.sqrt (Real.pi * (k : ℝ))) + C / (k : ℝ) + K * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) ∧
        |probIcc X (fun n => Real.log (syracuseIter k (stripTwos n) : ℝ) - Real.log (stripTwos n : ℝ) ≤
            (k : ℝ) * Real.log (3 / 4 : ℝ) + x * (Real.sqrt (2 * (k : ℝ)) * Real.log 2)) - gaussianCDF x| ≤
          1 / (2 * Real.sqrt (Real.pi * (k : ℝ))) + C / (k : ℝ) + K * (Real.log (X : ℝ)) ^ (-(2 : ℝ))) ∧
     (∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ {X k : ℕ}, 2 ≤ X → 1 ≤ k → k ≤ ⌊c_C * Real.log (X : ℝ)⌋₊ → ∀ x : ℝ,
        |probIcc X (fun n => (stdOddCount k n : ℝ) ≤
            ((k : ℝ) / 3 + 1 / 9) + x * Real.sqrt (2 * (k : ℝ) / 27)) - gaussianCDF x| ≤
          5 / (2 * Real.sqrt (3 * Real.pi * (k : ℝ))) + C / (k : ℝ) + K * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) ∧
        |probIcc X (fun n => Real.log (collatzIter k n : ℝ) - Real.log (n : ℝ) ≤
            (k : ℝ) * (Real.log (3 / 4 : ℝ) / 3) + (1 / 9 : ℝ) * Real.log 6 +
              x * (Real.sqrt (2 * (k : ℝ) / 27) * Real.log 6)) - gaussianCDF x| ≤
          5 / (2 * Real.sqrt (3 * Real.pi * (k : ℝ))) + C / (k : ℝ) + K * (Real.log (X : ℝ)) ^ (-(2 : ℝ)))) ∧
    -- (4) Unconditional 4.82×-past-Terras `O(1 / log X)` 1-term Edgeworth across all 3 maps
    ((∃ X₀ : ℕ, 2 ≤ X₀ ∧ ∃ C_log : ℝ, 0 < C_log ∧ ∀ {X : ℕ}, X₀ ≤ X →
        let k : ℕ := ⌊c_T * Real.log (X : ℝ)⌋₊
        1 ≤ k ∧
        ∀ x : ℝ, |probIcc X (fun n => (compOddCount k n : ℝ) ≤ (k : ℝ) / 2 + x * (Real.sqrt (k : ℝ) / 2)) -
          edgeworthCDF ((k : ℝ) / 2) (Real.sqrt (k : ℝ) / 2) compSkewness k x| ≤ C_log / Real.log (X : ℝ)) ∧
     (∃ X₀ : ℕ, 2 ≤ X₀ ∧ ∃ C_log : ℝ, 0 < C_log ∧ ∀ {X : ℕ}, X₀ ≤ X →
        let k : ℕ := ⌊c_S * Real.log (X : ℝ)⌋₊
        1 ≤ k ∧
        ∀ x : ℝ, |probIcc X (fun n => ((syracuseVals k (stripTwos n)).sum : ℝ) ≤
            2 * (k : ℝ) + x * Real.sqrt (2 * (k : ℝ))) -
          edgeworthCDF (2 * (k : ℝ)) (Real.sqrt (2 * (k : ℝ))) syrSkewness k x| ≤ C_log / Real.log (X : ℝ)) ∧
     (∃ X₀ : ℕ, 2 ≤ X₀ ∧ ∃ C_log : ℝ, 0 < C_log ∧ ∀ {X : ℕ}, X₀ ≤ X →
        let k : ℕ := ⌊c_C * Real.log (X : ℝ)⌋₊
        1 ≤ k ∧
        ∀ x : ℝ, |probIcc X (fun n => (stdOddCount k n : ℝ) ≤
            ((k : ℝ) / 3 + 1 / 9) + x * Real.sqrt (2 * (k : ℝ) / 27)) -
          edgeworthCDF ((k : ℝ) / 3 + 1 / 9) (Real.sqrt (2 * (k : ℝ) / 27)) stdSkewness k x| ≤
          C_log / Real.log (X : ℝ))) ∧
    -- (5) Unconditional Berry–Esseen sharpness + 3-way Edgeworth skewness asymmetry
    ((∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ {X : ℕ}, 2 ≤ X →
        (∀ k : ℕ, 2 ≤ k → k ≤ ⌊c_T * Real.log (X : ℝ)⌋₊ →
          ∃ x_T : ℝ, 1 / Real.sqrt (2 * Real.pi * (k : ℝ)) - C / (k : ℝ) - K * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) ≤
            |probIcc X (fun n => (compOddCount k n : ℝ) ≤ (k : ℝ) / 2 + x_T * (Real.sqrt (k : ℝ) / 2)) - gaussianCDF x_T|) ∧
        (∀ k : ℕ, 2 ≤ k → k ≤ ⌊c_S * Real.log (X : ℝ)⌋₊ →
          1 / (2 * Real.sqrt (Real.pi * (k : ℝ))) - C / (k : ℝ) - K * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) ≤
            |probIcc X (fun n => ((syracuseVals k (stripTwos n)).sum : ℝ) ≤ 2 * (k : ℝ)) - gaussianCDF 0|) ∧
        (∀ k : ℕ, 2 ≤ k → k ≤ ⌊c_C * Real.log (X : ℝ)⌋₊ →
          ∃ x_C : ℝ, 5 / (2 * Real.sqrt (3 * Real.pi * (k : ℝ))) - C / (k : ℝ) - K * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) ≤
            |probIcc X (fun n => (stdOddCount k n : ℝ) ≤
                ((k : ℝ) / 3 + 1 / 9) + x_C * Real.sqrt (2 * (k : ℝ) / 27)) - gaussianCDF x_C|)) ∧
     (∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ {X : ℕ}, 2 ≤ X →
        (∀ k : ℕ, 1 ≤ k → k ≤ ⌊c_T * Real.log (X : ℝ)⌋₊ → ∀ t : ℝ,
          |probIcc X (fun n => (k : ℝ) / 2 + t * (Real.sqrt (k : ℝ) / 2) < (compOddCount k n : ℝ)) -
            probIcc X (fun n => (compOddCount k n : ℝ) < (k : ℝ) / 2 - t * (Real.sqrt (k : ℝ) / 2))| ≤
            K * (Real.log (X : ℝ)) ^ (-(2 : ℝ))) ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ ⌊c_S * Real.log (X : ℝ)⌋₊ →
          (Real.sqrt 2 * gaussianPDF 2) / Real.sqrt (k : ℝ) - C / (k : ℝ) - K * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) ≤
            probIcc X (fun n => 2 * (k : ℝ) + 2 * Real.sqrt (2 * (k : ℝ)) < ((syracuseVals k (stripTwos n)).sum : ℝ)) -
            probIcc X (fun n => ((syracuseVals k (stripTwos n)).sum : ℝ) < 2 * (k : ℝ) - 2 * Real.sqrt (2 * (k : ℝ)))) ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ ⌊c_C * Real.log (X : ℝ)⌋₊ →
          probIcc X (fun n => ((k : ℝ) / 3 + 1 / 9) + 4 * Real.sqrt (2 * (k : ℝ) / 27) < (stdOddCount k n : ℝ)) -
          probIcc X (fun n => (stdOddCount k n : ℝ) < ((k : ℝ) / 3 + 1 / 9) - 4 * Real.sqrt (2 * (k : ℝ) / 27)) ≤
            -(Real.sqrt 6 * gaussianPDF 4) / Real.sqrt (k : ℝ) + C / (k : ℝ) + K * (Real.log (X : ℝ)) ^ (-(2 : ℝ))))) := by
  refine ⟨?_,
    ⟨compOddCDF_berry_esseen_sharp.1, syrSumLaw_berry_esseen_sharp.1,
      stdOddCDF_berry_esseen_sharp.1, stdOddCDF_berry_esseen_sharp.2.1⟩,
    ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩,
    ⟨collatz_berry_esseen_sharpness_Icc hcT0 hcT hcS0 hcS hcC0 hcC,
      collatz_edgeworth_skewness_asymmetry_Icc hcT0 hcT hcS0 hcS hcC0 hcC⟩⟩
  · have htri := three_map_skewness_trichotomy
    have hstd_neg : stdSkewness < 0 := by linarith only [htri.1, htri.2.1]
    have hrat : syrSkewness = Real.sqrt 3 * (-stdSkewness) := by
      have hne : -stdSkewness ≠ 0 := ne_of_gt (by linarith only [hstd_neg])
      exact (div_eq_iff hne).mp htri.2.2.2
    refine ⟨htri.1, htri.2.2.1, hrat, ?_, ?_, ?_⟩ <;>
      · dsimp only [compExcessKurtosis, stdExcessKurtosis, syrExcessKurtosis]; norm_num
  · obtain ⟨C₁, K₁, hC₁, hK₁, h1⟩ := compressed_oddCount_berry_esseen_Icc hcT0 hcT
    obtain ⟨C₂, K₂, hC₂, hK₂, h2⟩ := compressed_logHeight_berry_esseen_Icc hcT0 hcT
    refine ⟨C₁ + C₂, K₁ + K₂, by positivity, by positivity, fun {X k} hX hk1 hk x => ?_⟩
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hlog_nn : 0 ≤ (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by positivity
    exact ⟨le_trans (h1 hX hk1 hk x) (by
        have hC := div_le_div_of_nonneg_right (by linarith only [hC₂] : C₁ ≤ C₁ + C₂) (le_of_lt hk_pos)
        have hK := mul_le_mul_of_nonneg_right (by linarith only [hK₂] : K₁ ≤ K₁ + K₂) hlog_nn
        linarith only [hC, hK]),
      le_trans (h2 hX hk1 hk x) (by
        have hC := div_le_div_of_nonneg_right (by linarith only [hC₁] : C₂ ≤ C₁ + C₂) (le_of_lt hk_pos)
        have hK := mul_le_mul_of_nonneg_right (by linarith only [hK₁] : K₂ ≤ K₁ + K₂) hlog_nn
        linarith only [hC, hK])⟩
  · obtain ⟨C₁, K₁, hC₁, hK₁, h1⟩ := syracuse_valSum_berry_esseen_Icc hcS0 hcS
    obtain ⟨C₂, K₂, hC₂, hK₂, h2⟩ := syracuse_logHeight_berry_esseen_Icc hcS0 hcS
    refine ⟨C₁ + C₂, K₁ + K₂, by positivity, by positivity, fun {X k} hX hk1 hk x => ?_⟩
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hlog_nn : 0 ≤ (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by positivity
    exact ⟨le_trans (h1 hX hk1 hk x) (by
        have hC := div_le_div_of_nonneg_right (by linarith only [hC₂] : C₁ ≤ C₁ + C₂) (le_of_lt hk_pos)
        have hK := mul_le_mul_of_nonneg_right (by linarith only [hK₂] : K₁ ≤ K₁ + K₂) hlog_nn
        linarith only [hC, hK]),
      le_trans (h2 hX hk1 hk x) (by
        have hC := div_le_div_of_nonneg_right (by linarith only [hC₁] : C₂ ≤ C₁ + C₂) (le_of_lt hk_pos)
        have hK := mul_le_mul_of_nonneg_right (by linarith only [hK₁] : K₂ ≤ K₁ + K₂) hlog_nn
        linarith only [hC, hK])⟩
  · obtain ⟨C₁, K₁, hC₁, hK₁, h1⟩ := standard_oddCount_berry_esseen_Icc hcC0 hcC
    obtain ⟨C₂, K₂, hC₂, hK₂, h2⟩ := standard_logHeight_berry_esseen_Icc hcC0 hcC
    refine ⟨C₁ + C₂, K₁ + K₂, by positivity, by positivity, fun {X k} hX hk1 hk x => ?_⟩
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hlog_nn : 0 ≤ (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by positivity
    exact ⟨le_trans (h1 hX hk1 hk x).1 (by
        have hC := div_le_div_of_nonneg_right (by linarith only [hC₂] : C₁ ≤ C₁ + C₂) (le_of_lt hk_pos)
        have hK := mul_le_mul_of_nonneg_right (by linarith only [hK₂] : K₁ ≤ K₁ + K₂) hlog_nn
        linarith only [hC, hK]),
      le_trans (h2 hX hk1 hk x).1 (by
        have hC := div_le_div_of_nonneg_right (by linarith only [hC₁] : C₂ ≤ C₁ + C₂) (le_of_lt hk_pos)
        have hK := mul_le_mul_of_nonneg_right (by linarith only [hK₁] : K₂ ≤ K₁ + K₂) hlog_nn
        linarith only [hC, hK])⟩
  · obtain ⟨_, ⟨X₀, hX₀, C_log, hClog, hE⟩⟩ := compressed_oddCount_edgeworth_Icc hcT0 hcT
    exact ⟨X₀, hX₀, C_log, hClog, fun {X} hX => ⟨(hE hX).1, (hE hX).2.2⟩⟩
  · obtain ⟨_, ⟨X₀, hX₀, C_log, hClog, hE⟩⟩ := syracuse_valSum_edgeworth_Icc hcS0 hcS
    exact ⟨X₀, hX₀, C_log, hClog, fun {X} hX => ⟨(hE hX).1, (hE hX).2.2⟩⟩
  · obtain ⟨_, ⟨X₀, hX₀, C_log, hClog, hE⟩⟩ := standard_oddCount_edgeworth_Icc hcC0 hcC
    exact ⟨X₀, hX₀, C_log, hClog, fun {X} hX => ⟨(hE hX).1, (hE hX).2.2⟩⟩

end

